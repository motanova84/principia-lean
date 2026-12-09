"""Predeclared raw-record rank test; no claim of exchangeability or physical discovery."""
import argparse, hashlib, json, math
from pathlib import Path
import numpy as np
from scipy.signal import periodogram

def sha(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''): h.update(b)
    return h.hexdigest()

def freeze(protocol, output):
    raw=Path(protocol).read_bytes(); p=json.loads(raw); validate(p)
    with Path(output).open('x') as f: json.dump({'protocol':p,'protocol_source_sha256':hashlib.sha256(raw).hexdigest(),'canonical_sha256':digest(p),'status':'LOCAL_COMMITMENT_NOT_TRUSTED_TIMESTAMP'},f,indent=2)

def digest(p): return hashlib.sha256(json.dumps(p,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()

def validate(p):
    fs,n,ch,N,m=[p[k] for k in ('fs','samples','channel','controls','family')]
    if any(type(x) is not int or x<1 for x in (fs,n,ch,N,m)) or n<32 or ch>7: raise ValueError('invalid integer protocol fields')
    a,b=p['search_hz']; t=p['target_hz']; r=p['tolerance_hz']; alpha=p['alpha']
    if not all(map(math.isfinite,[a,b,t,r,alpha])) or not 0<a<t-r<t+r<b<fs/2 or not 0<alpha<1: raise ValueError('invalid search/target/alpha')
    if not p.get('null_hypothesis') or not p.get('controls_description'): raise ValueError('missing hypothesis/control specification')
    if not np.any(abs(np.fft.rfftfreq(n,1/fs)-t)<=r): raise ValueError('target band has no Fourier bin: increase duration')

def score(x,p):
    if x.ndim!=2 or len(x)!=p['samples'] or x.shape[1]<p['channel'] or not np.isfinite(x).all(): raise ValueError('mismatched or nonfinite samples')
    v=x[:,p['channel']-1]; f,s=periodogram(v,p['fs'],window='hann',detrend='constant',scaling='density')
    band=(f>=p['search_hz'][0])&(f<=p['search_hz'][1]); target=abs(f-p['target_hz'])<=p['tolerance_hz']; noise=band&~target
    floor=float(np.median(s[noise])); peak=float(np.max(s[target]));
    if not math.isfinite(floor) or floor<=0: raise ValueError('no valid noise floor')
    k=np.flatnonzero(band)[np.argmax(s[band])]
    return {'score':peak/floor,'broadband_peak_hz':float(f[k]),'target_peak_psd':peak,'noise_median_psd':floor}

def load_run(folder,p,condition):
    folder=Path(folder); rp=folder/'report.json'; sp=folder/'samples.npy'; manifest=folder/'SHA256SUMS'
    expected={name:h for h,name in (line.split('  ',1) for line in manifest.read_text().splitlines())}
    for f in (rp,sp):
        if expected.get(f.name)!=sha(f): raise ValueError('raw record integrity failure')
    r=json.loads(rp.read_text()); origin=r.get('origin')
    if origin!='PHYSICAL_UNVERIFIED' or r.get('condition_declared')!=condition or r.get('overflow') is not False or r.get('fs_nominal_hz')!=p['fs'] or any(r.get('clipped_samples_by_channel',[1])): raise ValueError('record fails declared condition/quality gate')
    if r.get('driver_samplerate_hz')!=p['fs']: raise ValueError('driver rate mismatch')
    return dict(score(np.load(sp,allow_pickle=False),p),samples_sha256=sha(sp),report_sha256=sha(rp),origin=origin)

def evaluate(lock,test,controls):
    p=lock['protocol']; validate(p)
    if digest(p)!=lock['canonical_sha256'] or len(controls)!=p['controls']: raise ValueError('protocol mismatch')
    obs=load_run(test,p,'passive'); cs=[load_run(x,p,'control') for x in controls]; hashes=[obs['samples_sha256']]+[x['samples_sha256'] for x in cs]
    if len(set(hashes))!=len(hashes): raise ValueError('duplicate raw recordings')
    rank=(1+sum(x['score']>=obs['score'] for x in cs))/(len(cs)+1); adj=min(1,p['family']*rank)
    return {'protocol_sha256':digest(p),'test':obs,'controls':cs,'p_rank':rank,'p_adjusted':adj,'threshold_pass':adj<=p['alpha'],'min_adjusted_p':min(1,p['family']/(len(cs)+1)),'status':'UNVERIFIED_DIAGNOSTIC','warning':'Requires prospectively fixed protocol, valid exchangeable controls, calibrated clock and independent replication. Hashes do not prove chronological priority or excitation off.'}

if __name__=='__main__':
    ap=argparse.ArgumentParser(); sub=ap.add_subparsers(dest='mode',required=True); a=sub.add_parser('freeze'); a.add_argument('protocol'); a.add_argument('output'); a=sub.add_parser('evaluate'); a.add_argument('lock'); a.add_argument('test'); a.add_argument('control_list'); a.add_argument('output'); a=ap.parse_args()
    if a.mode=='freeze': freeze(a.protocol,a.output)
    else:
        result=evaluate(json.loads(Path(a.lock).read_text()),a.test,json.loads(Path(a.control_list).read_text()))
        with Path(a.output).open('x') as f: json.dump(result,f,indent=2,allow_nan=False)
