"""QCAL passive acquisition. No output stream or excitation generated."""
import argparse, json, pathlib, hashlib, datetime, time
import numpy as np
from scipy.signal import periodogram, coherence, spectrogram

def analyze(x, fs, target=141.7001, tolerance=.05):
    if x.ndim!=2 or len(x)<32 or not np.isfinite(x).all() or not np.isfinite(fs) or fs<=0: raise ValueError('invalid acquisition')
    f,p=periodogram(x,fs,axis=0,window='hann',detrend='constant',scaling='density')
    valid=(f>=20)&(f<=min(450,fs/2)); idx=np.flatnonzero(valid)
    if not len(idx): raise ValueError('invalid search band')
    peaks=idx[np.argmax(p[idx],axis=0)]
    return f,p,{'search_band_hz':[20,min(450,fs/2)],'target_hz':target,'bin_hz':fs/len(x),'channels':[{'channel':i+1,'strongest_peak_hz':float(f[k]),'within_target_window':bool(abs(f[k]-target)<=tolerance),'peak_psd':float(p[k,i])} for i,k in enumerate(peaks)],'status':'DIAGNOSTIC_ONLY','warning':'Broadband maximum is not a detection test. No p-value or instrumental calibration inferred.'}

def save(out,x,fs,meta):
    out=pathlib.Path(out); out.mkdir(parents=True,exist_ok=False)
    np.save(out/'samples.npy',x,allow_pickle=False)
    f,p,r=analyze(x,fs); np.savez(out/'spectra.npz',f=f,psd=p)
    import matplotlib; matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,ax=plt.subplots(figsize=(10,5)); mask=(f>=20)&(f<=450); ax.plot(f[mask],10*np.log10(np.maximum(p[mask],1e-300))); ax.axvline(141.7001,ls='--',label='QCAL reference'); ax.set(xlabel='Hz',ylabel='PSD (dB ref. input unit²/Hz)',title='Broadband search — '+meta['origin']); ax.legend(); fig.tight_layout()
    for ext in ['svg','png']: fig.savefig(out/f'psd.{ext}',dpi=300)
    plt.close(fig)
    seg=min(4096,len(x)//4); fc=np.array([]); cs=[]; pairs=[]
    for i in range(x.shape[1]):
        for j in range(i+1,x.shape[1]):
            if np.std(x[:,i])==0 or np.std(x[:,j])==0: continue
            fc,c=coherence(x[:,i],x[:,j],fs=fs,nperseg=seg); cs.append(c); pairs.append([i+1,j+1])
    np.savez(out/'coherence.npz',f=fc,pairs=np.asarray(pairs),coherence=np.asarray(cs))
    ft,tt,sp=spectrogram(x[:,0],fs,nperseg=seg)
    np.savez(out/'spectrogram.npz',f=ft,t=tt,psd=sp)
    fig,ax=plt.subplots(figsize=(10,5)); mask=ft<=450; im=ax.pcolormesh(tt,ft[mask],10*np.log10(np.maximum(sp[mask],1e-300)),shading='auto'); ax.set(xlabel='s',ylabel='Hz',title='Spectrogram channel 1 — '+meta['origin']); fig.colorbar(im,ax=ax,label='dB ref. input unit²/Hz'); fig.tight_layout()
    for ext in ['svg','png']: fig.savefig(out/f'spectrogram.{ext}',dpi=300)
    plt.close(fig)
    r.update(meta,fs_nominal_hz=fs,peak_abs_by_channel=np.max(np.abs(x),axis=0).tolist(),clipped_samples_by_channel=np.sum(np.abs(x)>=.999,axis=0).tolist(),created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
    (out/'report.json').write_text(json.dumps(r,indent=2,allow_nan=False))
    (out/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.name+'\n' for p in sorted(out.iterdir()) if p.is_file()))

def main():
    a=argparse.ArgumentParser(); a.add_argument('mode',choices=['list','record','synthetic']); a.add_argument('--device',type=int); a.add_argument('--channels',type=int,default=7); a.add_argument('--fs',type=int,default=48000); a.add_argument('--seconds',type=float,default=10); a.add_argument('--out'); a.add_argument('--condition',choices=['passive','control','injection'],default='passive'); a.add_argument('--calibration-id',default='UNVERIFIED'); args=a.parse_args()
    if args.mode=='list':
        import sounddevice as sd; print(sd.query_devices()); return
    if not args.out or not 1<=args.channels<=7 or not 0<args.seconds or not 1000<=args.fs<=192000: a.error('invalid configuration')
    n=round(args.fs*args.seconds)
    if n*args.channels>200_000_000: a.error('record too large for RAM backend')
    if args.mode=='synthetic':
        t=np.arange(n)/args.fs; x=np.random.default_rng(1417).normal(0,.1,(n,args.channels)); x[:,0]+=.4*np.sin(2*np.pi*141.7001*t); meta={'origin':'SYNTHETIC_INJECTION','condition':'injection','calibration_id':'NONE','seed':1417}
    else:
        import sounddevice as sd
        if args.device is None: a.error('select device explicitly using list')
        sd.check_input_settings(device=args.device,channels=args.channels,samplerate=args.fs,dtype='float32')
        blocks=[]; flags=[]; remaining=n
        with sd.InputStream(device=args.device,channels=args.channels,samplerate=args.fs,dtype='float32') as stream:
            while remaining:
                b,overflow=stream.read(min(remaining,4096)); blocks.append(b.copy()); flags.append(bool(overflow)); remaining-=len(b)
            actual_fs=stream.samplerate
        x=np.concatenate(blocks); meta={'origin':'PHYSICAL_UNVERIFIED','condition_declared':args.condition,'calibration_id':args.calibration_id,'overflow':any(flags),'device':str(sd.query_devices(args.device)),'driver_samplerate_hz':actual_fs,'clock_calibrated':False,'excitation_verified_off':False}
    save(args.out,x,args.fs,meta)
if __name__=='__main__': main()
