"""QCAL Universalitas: deterministic model checks, not RH or NS proofs.
Run: python Universalitas/circuiris_lab.py
Only the Python standard library is needed.
"""
import json
import math
from fractions import Fraction

F0 = Fraction(1417001, 10000)
PSI = Fraction(999999, 1000000)
PHI = (1 + math.sqrt(5)) / 2
C = 299792458
H = 6.62607015e-34
KB = 1.380649e-23
E_CHARGE = 1.602176634e-19


def parameters():
    f = float(F0)
    w = 2 * math.pi * f
    gamma = float(1 - PSI) * w
    return dict(f0_hz=f, psi_target=float(PSI), phi=PHI,
                omega_rad_s=w, period_s=1/f, wavelength_m=C/f,
                radius_equivalent_m=C/w, energy_j=H*f,
                energy_ev=H*f/E_CHARGE, mass_equivalent_kg=H*f/C**2,
                temperature_equivalent_k=H*f/KB,
                lower_hz=f/PHI, upper_hz=f*PHI,
                gamma_s_inv=gamma, relaxation_s=1/gamma,
                stiffness_s_inv2=(PHI*w)**2)


def gaussian_mass(a, r):
    if a <= 0 or r < 0:
        raise ValueError("require a>0, r>=0")
    return -math.expm1(-a*r*r), math.exp(-a*r*r)


def orbital_weight(p, k):
    if p < 2 or k < 1:
        raise ValueError("require p>=2, k>=1; caller supplies prime")
    L = k*math.log(p)
    q = math.exp(-L/2)
    exterior = (-math.expm1(-L/2))**2
    return math.log(p)*(q/exterior)*exterior


def nonlinear_coefficient(nu, cs):
    if nu <= 0 or cs <= 0:
        raise ValueError("positive viscosity and Sobolev coefficient required")
    return 27*cs**4/(32*nu**3)


def threshold(nu, cs, K):
    if K <= 0:
        raise ValueError("positive effective damping required")
    return math.sqrt(K/nonlinear_coefficient(nu, cs))


def oscillator(t, z0=1., v0=0.):
    """Exact underdamped model solution, displacement and velocity."""
    if t < 0:
        raise ValueError("nonnegative time required")
    p = parameters()
    g, k = p["gamma_s_inv"], p["stiffness_s_inv2"]
    w = math.sqrt(k-g*g)
    b = (v0+g*z0)/w
    ct, st = math.cos(w*t), math.sin(w*t)
    env = math.exp(-g*t)
    z = env*(z0*ct+b*st)
    v = env*(-z0*w*st+b*w*ct-g*(z0*ct+b*st))
    return z, v


def energy(t):
    z, v = oscillator(t)
    return (v*v+parameters()["stiffness_s_inv2"]*z*z)/2


def viscous_scales(nu):
    if nu <= 0:
        raise ValueError("positive viscosity required")
    rate = PHI*parameters()["omega_rad_s"]
    epsilon = nu*rate**2
    return math.sqrt(nu/rate), (nu**3/epsilon)**.25, epsilon


def arithmetic_defect(real_part):
    return PHI**2*(real_part-.5)**2


def hydro_defect(P, c, D):
    return max(0., P-c*D)


def main():
    report = {"scope": "model calculations only", "parameters": parameters(),
              "gaussian_mass_at_phi_squared_R1": gaussian_mass(PHI**2, 1),
              "prime_orbital_2_1": orbital_weight(2, 1),
              "threshold_nu_cs_K_1": threshold(1,1,1),
              "energy_ratio_t1000": energy(1000)/energy(0),
              "viscous_scales_nu_1e-6": viscous_scales(1e-6)}
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
