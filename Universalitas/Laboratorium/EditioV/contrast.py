"""Predeclared empirical null contrast. Requires exchangeable run scores under null.
Not a certification of independence, calibration, or physical origin."""
import argparse, json, math, hashlib, pathlib
import numpy as np

def evaluate(p, d):
    controls=np.asarray(d['control_scores'],float); score=float(d['test_score']); alpha=float(p['alpha']); family=p['family']
    if type(family)!=int or family<1 or not 0<alpha<1 or controls.ndim!=1 or not len(controls) or not np.isfinite(controls).all() or not math.isfinite(score): raise ValueError('invalid contrast')
    if len(controls)!=p['control_count']: raise ValueError('control count differs from protocol')
    pv=(1+int(np.sum(controls>=score)))/(len(controls)+1)
    f=float(d['frequency_hz']); correction=float(d['clock_relative_correction']); components=[float(d[k]) for k in ['u_fit_hz','u_clock_relative','u_drift_hz','u_reference_hz']]
    if not all(map(math.isfinite,[f,correction,*components])) or min(components)<0 or f<=0 or correction<=-1: raise ValueError('invalid metrology')
    corrected=f*(1+correction); u=math.hypot(components[0]*(1+correction),f*components[1],components[2],components[3]); k=float(p['coverage_factor']); target=float(p['target_hz']); tol=float(p['tolerance_hz'])
    if not all(map(math.isfinite,[k,target,tol])) or k<=0 or target<=0 or tol<0: raise ValueError('invalid window')
    lo,hi=corrected-k*u,corrected+k*u
    window='INCOMPATIBLE' if hi<target-tol or lo>target+tol else 'COMPATIBLE' if lo>=target-tol and hi<=target+tol else 'INDETERMINATE'
    return {'p_rank':pv,'p_bonferroni':min(1,pv*family),'rank_threshold_pass':pv<=alpha/family,'minimum_possible_p':1/(len(controls)+1),'corrected_frequency_hz':corrected,'combined_standard_uncertainty_hz':u,'expanded_uncertainty_hz':k*u,'interval_hz':[lo,hi],'window':window,'status':'UNVERIFIED_DIAGNOSTIC','assumptions':'Exchangeable test/control scores under null, fixed score and sample count; independent standard uncertainty components, linear propagation; coverage factor requires justification. No hardware accreditation or independent discovery inferred.'}
if __name__=='__main__':
    a=argparse.ArgumentParser(); a.add_argument('protocol'); a.add_argument('data'); a.add_argument('output'); args=a.parse_args(); p=pathlib.Path(args.protocol).read_bytes(); d=pathlib.Path(args.data).read_bytes(); r=evaluate(json.loads(p),json.loads(d)); r.update(protocol_sha256=hashlib.sha256(p).hexdigest(),data_sha256=hashlib.sha256(d).hexdigest());
    with open(args.output,'x') as out: json.dump(r,out,indent=2,allow_nan=False)
