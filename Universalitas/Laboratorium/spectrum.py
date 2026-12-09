#!/usr/bin/env python3
"""QCAL v0.3: calibrated-frequency diagnostic, not detection significance."""
import argparse, csv, hashlib, json, math, pathlib, platform
import numpy as np
import scipy
from scipy.signal import periodogram
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
F0=141.7001

def analyze(t,x,band):
    t,x=np.asarray(t,float),np.asarray(x,float)
    if len(t)<32 or len(t)!=len(x) or not np.isfinite(t).all() or not np.isfinite(x).all(): raise ValueError('invalid samples')
    dt=np.diff(t); d=float(np.median(dt))
    if d<=0 or np.max(np.abs(dt-d))>1e-5*d: raise ValueError('uniform increasing timestamps required')
    fs=1/d; lo,hi=band
    if not 0<lo<hi<fs/2: raise ValueError('band outside Nyquist')
    f,p=periodogram(x,fs,window='hann',detrend='constant',scaling='density')
    bins=np.flatnonzero((f>=lo)&(f<=hi))
    if not len(bins): raise ValueError('no bins in band')
    k=bins[np.argmax(p[bins])]; peak=float(f[k])
    if 0<k<len(p)-1 and np.all(p[k-1:k+2]>0):
        a,b,c=np.log(p[k-1:k+2]); den=a-2*b+c
        if den<0: peak+=float(np.clip(.5*(a-c)/den,-.5,.5))*fs/len(x)
    return f,p,dict(n=len(x),fs_hz=fs,record_seconds=len(x)/fs,bin_hz=fs/len(x),peak_bin_hz=float(f[k]),peak_interpolated_hz=peak,band_hz=list(band),status='DIAGNOSTIC_ONLY',warning='Peak selection is not detection; interpolation is not calibrated uncertainty. Clock calibration and independent controls required.')

def plate(out,f,p,r,t,x):
    fig,ax=plt.subplots(2,1,figsize=(10,7),layout='constrained')
    ax[0].plot(t[:min(len(t),int(r['fs_hz']*.12))],x[:min(len(t),int(r['fs_hz']*.12))],lw=.8); ax[0].set(xlabel='Tiempo (s)',ylabel='Amplitud (unidad de entrada)',title='Registro temporal · primeros 120 ms')
    ax[1].plot(f,10*np.log10(np.maximum(p,np.finfo(float).tiny)),lw=.8); ax[1].axvline(F0,ls='--',label='Referencia QCAL'); ax[1].set(xlim=r['band_hz'],xlabel='Frecuencia (Hz)',ylabel='PSD (dB ref. 1 unidad²/Hz)',title='Periodograma Hann · diagnóstico'); ax[1].legend()
    fig.suptitle('LABORATORIUM QCAL · '+r['origin']+' · NO CONFIRMATORIO')
    for ext in ('svg','png'): fig.savefig(out/('espectro.'+ext),dpi=300)
    plt.close(fig)

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--csv'); ap.add_argument('--out',required=True); ap.add_argument('--band',nargs=2,type=float,default=[135,150]); args=ap.parse_args()
    out=pathlib.Path(args.out); out.mkdir(parents=True,exist_ok=False)
    if args.csv:
        raw=pathlib.Path(args.csv).read_bytes(); a=np.genfromtxt(args.csv,delimiter=',',names=True); t,x=a['t_s'],a['amplitud']; origin='ENTRADA NO VERIFICADA'
    else:
        t=np.arange(4096*8)/4096; x=np.sin(2*np.pi*F0*t)+.2*np.random.default_rng(1417).normal(size=len(t)); origin='SINTÉTICO'; raw=b''
    f,p,r=analyze(t,x,args.band); r.update(origin=origin,seed=1417 if not args.csv else None,source_sha256=hashlib.sha256(raw).hexdigest() if args.csv else None,python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__)
    if not args.csv: assert abs(r['peak_interpolated_hz']-F0)<r['bin_hz']; r['synthetic_test']='PASS'
    plate(out,f,p,r,t,x); np.savetxt(out/'psd.csv',np.column_stack((f,p)),delimiter=',',header='frequency_hz,psd',comments=''); (out/'result.json').write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n'); (out/'SHA256SUMS').write_text(''.join(hashlib.sha256(q.read_bytes()).hexdigest()+'  '+q.name+'\n' for q in sorted(out.iterdir()) if q.is_file()))
if __name__=='__main__': main()
