"""QCAL: measured edge phases and overlapping Allan deviation. No inferred physical torsion."""
import numpy as np
import math
from itertools import combinations
EDGES=list(combinations(range(7),2))
CYCLES=list(combinations(range(1,7),2))
B=np.zeros((15,21),dtype=int)
for k,(i,j) in enumerate(CYCLES):
    B[k,EDGES.index((0,i))]=1
    B[k,EDGES.index((i,j))]=1
    B[k,EDGES.index((0,j))]=-1

def holonomy(phases):
    """21 independently estimated oriented link phases (rad), not node phases."""
    a=np.asarray(phases,float)
    if a.shape!=(21,) or not np.isfinite(a).all(): raise ValueError('21 finite edge phases required')
    theta=np.angle(np.exp(1j*(B@a)))
    return {'cycles':[[0,i,j,0] for i,j in CYCLES], 'phase_rad':theta.tolist(),
            'defect':float(np.mean(np.sin(theta/2)**2)),
            'psi_cycle':float(1-np.mean(np.sin(theta/2)**2)),
            'status':'LINK_PHASES_UNVERIFIED', 'warning':'Pairwise node phase differences alone yield trivial closure; independent link measurements and calibration required.'}

def allan(y,dt,ms=None):
    """Overlapping Allan deviation of uniformly spaced fractional-frequency averages."""
    y=np.asarray(y,float)
    if y.ndim!=1 or len(y)<4 or not np.isfinite(y).all() or not math.isfinite(dt) or dt<=0: raise ValueError('invalid fractional frequency series')
    if ms is None: ms=np.unique(np.geomspace(1,len(y)//2,30).astype(int))
    z=np.r_[0.,np.cumsum(y)]
    out=[]
    for m in ms:
        if int(m)!=m or not 1<=m<=len(y)//2: raise ValueError('invalid averaging factor')
        m=int(m); d=(z[2*m:]-2*z[m:-m]+z[:-2*m])/m
        out.append({'tau_s':m*dt,'adev':float(np.sqrt(np.mean(d*d)/2)), 'overlapping_terms':len(d)})
    return out

def budget(f,c,terms,cov=None,k=2):
    """First-order propagation. terms=[u_fit Hz,u_clock fractional,u_drift Hz,u_ref Hz]."""
    u=np.asarray(terms,float); j=np.array([1+c,f,1,1])
    if u.shape!=(4,) or not np.isfinite(u).all() or np.any(u<0) or not all(map(math.isfinite,[f,c,k])) or f<=0 or c<=-1 or k<=0: raise ValueError('invalid calibration')
    V=np.diag(u*u) if cov is None else np.asarray(cov,float)
    if V.shape!=(4,4) or not np.isfinite(V).all() or not np.allclose(V,V.T,rtol=1e-10,atol=0) or not np.allclose(np.diag(V),u*u,rtol=1e-10,atol=0): raise ValueError('invalid covariance')
    active=u>0
    if np.any(V[~active,:]!=0): raise ValueError('zero variance with nonzero covariance')
    if active.any() and np.min(np.linalg.eigvalsh(V[np.ix_(active,active)]/np.outer(u[active],u[active]))) < -1e-10: raise ValueError('covariance not PSD')
    uc=math.sqrt(max(0,float(j@V@j)))
    return {'corrected_hz':f*(1+c),'standard_uncertainty_hz':uc,'expanded_uncertainty_hz':k*uc,'coverage_factor':k,'status':'CALCULATION_ONLY'}

def calibrated_links(forward, reference, reverse, reverse_reference, reciprocity_tol_rad):
    """Complex ratios from 21 independently measured directed transfers and reference runs.
    Pairs [real,imag]. Inferred U(1) connection is conditional on the reciprocity model.
    Reciprocal ordinary transfer H_ij=H_ji does not generally imply U_ij=conj(U_ji)."""
    def unit(raw, ref):
        a,b=np.asarray(raw,float),np.asarray(ref,float)
        if a.shape!=(21,2) or b.shape!=(21,2) or not np.isfinite(a).all() or not np.isfinite(b).all(): raise ValueError('21 finite complex pairs per direction and reference required')
        x=a[:,0]+1j*a[:,1]; y=b[:,0]+1j*b[:,1]
        if np.any(abs(x)==0) or np.any(abs(y)==0): raise ValueError('zero transfer or reference')
        return (x/abs(x))*np.conj(y/abs(y))
    if not math.isfinite(reciprocity_tol_rad) or not 0<=reciprocity_tol_rad<math.pi: raise ValueError('invalid reciprocal tolerance')
    z=unit(forward,reference); r=unit(reverse,reverse_reference)
    closure=np.angle(z*r); maximum=float(np.max(abs(closure)))
    result={'max_reciprocity_residual_rad':maximum,'reciprocity_residual_rad':closure.tolist(),'tolerance_rad':reciprocity_tol_rad,'status':'MODEL_INCOMPATIBLE' if maximum>reciprocity_tol_rad else 'CONDITIONAL_LINK_RECONSTRUCTION','warning':'Requires calibrated directed transfer estimates, SNR, independent reference and physically justified inverse-link model. No inference of Cartan torsion.'}
    if maximum<=reciprocity_tol_rad: result['holonomy']=holonomy(np.angle(z))
    return result
