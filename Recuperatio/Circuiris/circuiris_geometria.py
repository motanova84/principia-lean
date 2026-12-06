#!/usr/bin/env python3
"""Circuiris geometric model. Numerical evaluations are not formal proofs."""
from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import argparse

BETA1_DEG = Q("42.2016")
R_FOLD_TARGET = Q("2.31586")
KAPPA_STAR = Q("-0.155834")
THETA_QCAL_DEG = Q("3.005916")
PHI_ENTRADA_DEG = Q("-88.24")
PHI_SALIDA_DEG = Q("91.76")

@dataclass(frozen=True)
class CircuirisModel:
    H_s: float
    y_0: float
    beta1_deg: Q = BETA1_DEG
    kappa_star: Q = KAPPA_STAR
    theta_qcal_deg: Q = THETA_QCAL_DEG

    def __post_init__(self):
        if not (math.isfinite(self.H_s) and math.isfinite(self.y_0)
                and 0 <= self.y_0 < self.H_s and 0 < self.beta1_deg < 90):
            raise ValueError("Require finite heights 0 <= y_0 < H_s and 0 < beta < 90")

    @property
    def beta1_rad(self):
        return math.radians(float(self.beta1_deg))

    @property
    def slope(self):
        return 1/math.tan(self.beta1_rad)

    @property
    def r_fold(self):
        return (self.H_s-self.y_0)*self.slope

    @property
    def s_fold(self):
        return 4*math.pi*(self.H_s-self.y_0)/self.H_s

    def gamma(self,s,phi_rad=0.0):
        if not (math.isfinite(s) and 0 <= s <= 4*math.pi and math.isfinite(phi_rad)):
            raise ValueError("Require s in [0,4*pi] and finite phi")
        z=self.H_s*(s/(4*math.pi))
        r=z*self.slope
        return r*math.cos(s+phi_rad),r*math.sin(s+phi_rad),z

    def buoy_B(self,phi_rad=0.0):
        return self.gamma(4*math.pi,phi_rad)

    def precession_axis_u(self,phi_rad=0.0):
        a=math.radians(float(self.theta_qcal_deg))
        return math.sin(a)*math.cos(phi_rad),math.sin(a)*math.sin(phi_rad),math.cos(a)

def verify_and_export(samples=16,out_json=None,y_0=1.5):
    if isinstance(samples,bool) or not isinstance(samples,int) or samples < 1:
        raise ValueError("samples must be a positive integer")
    if not math.isfinite(y_0) or y_0 < 0:
        raise ValueError("y_0 must be finite and nonnegative")
    delta_h=float(R_FOLD_TARGET)*math.tan(math.radians(float(BETA1_DEG)))
    model=CircuirisModel(y_0+delta_h,y_0)
    width=PHI_SALIDA_DEG-PHI_ENTRADA_DEG
    mid=(PHI_SALIDA_DEG+PHI_ENTRADA_DEG)/2
    if width!=180 or mid!=Q(44,25):
        raise ArithmeticError("Chiral window identity failed")
    phi=math.radians(float(mid))
    points=[]
    max_residual=0.0
    for k in range(samples+1):
        s=4*math.pi*(k/samples)
        x,y,z=model.gamma(s,phi)
        residual=abs(math.hypot(x,y)-z*model.slope)
        max_residual=max(max_residual,residual)
        points.append({"step":k,"s_rad":s,"x":x,"y":y,"z":z})
    xf,yf,zf=model.gamma(model.s_fold,phi)
    axis=model.precession_axis_u(phi)
    report={
        "system":"CIRCUIRIS — geometria pura",
        "doi":"10.5281/zenodo.24908393",
        "parameters_exact":{"beta1_deg":str(BETA1_DEG),"axis_half_angle_deg":str(90-BETA1_DEG),
            "r_fold_target":str(R_FOLD_TARGET),"kappa_star":str(KAPPA_STAR),
            "theta_qcal_deg":str(THETA_QCAL_DEG)},
        "convention":"beta1 measured from horizontal; slope=cot(beta1)",
        "height_constraint":"H_s-y_0=r_fold_target*tan(beta1)",
        "height_choice":"y_0 is a free supplied parameter; 1.5 is the default illustration",
        "height_values_approx":{"H_s":model.H_s,"y_0":model.y_0,"delta_h":delta_h},
        "chirality_exact":{"phi_in_deg":str(PHI_ENTRADA_DEG),"phi_out_deg":str(PHI_SALIDA_DEG),
            "window_deg":str(width),"midpoint_deg":str(mid)},
        "numerical_checks":{"vertex_S":model.gamma(0,phi),"buoy_B":model.buoy_B(phi),
            "axis_u":axis,"axis_norm_squared":sum(a*a for a in axis),
            "fold_z":zf,"fold_r":math.hypot(xf,yf),"fold_radius_error":abs(math.hypot(xf,yf)-float(R_FOLD_TARGET)),
            "max_sampled_radial_residual":max_residual,
            "sampled_tolerance":1e-14,"sampled_tolerance_passed":max_residual<1e-14},
        "trajectory_samples":points,
        "scope":"Two-turn conical curve about the plumb axis, not asserted geodesic. Precession direction is separate; a tilted moving mantle is not modeled here.",
        "formal_certification":"PENDING",
        "numerical_precision":"Binary64 approximations; sampled checks are not universal proofs."}
    report["sha256_seal"]=hashlib.sha256(json.dumps(report,sort_keys=True,separators=(",",":"),ensure_ascii=False,allow_nan=False).encode()).hexdigest()
    if out_json is not None:
        with Path(out_json).open("x",encoding="utf-8") as f:
            json.dump(report,f,indent=2,ensure_ascii=False,allow_nan=False)
            f.write("\n")
    return report

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",nargs="?",type=Path)
    p.add_argument("--samples",type=int,default=16)
    p.add_argument("--y0",type=float,default=1.5)
    a=p.parse_args()
    print(json.dumps(verify_and_export(a.samples,a.output,a.y0),indent=2,ensure_ascii=False,allow_nan=False))

if __name__=="__main__":
    main()
