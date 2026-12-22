#!/usr/bin/env python3
"""Numerov cross-check of the matched-binding radii in radial_solver.py.

The radial equation is u'' = f u with f = 2M(V - E) + L(L+1)/r^2, for which Numerov reads
    (1 - h^2 f_{n+1}/12) u_{n+1} = 2 (1 + 5 h^2 f_n/12) u_n - (1 - h^2 f_{n-1}/12) u_{n-1}.
The February 2026 version of this file had every f with the opposite sign and therefore
integrated u'' = -f u (issue #6).  `free_test` guards against that: with V = 0 and E < 0
the regular solution is sinh(kappa r).

Run from the repository root:  python3.12 fermion/exact_size_ratio.py   (about 10 s)
"""
import numpy as np
from scipy.optimize import brentq

import radial_solver as rs

STEP, R_MATCH = 0.001, 20.0


def outward(f, step, slope_term):
    """Integrate u'' = f u from u(0) = 0, u'(0) = 1; `slope_term` is lim_{r->0} f u."""
    u = np.empty(len(f) + 1)
    u[0], u[1] = 0.0, step + slope_term*step**2/2
    c = step*step/12
    w_old, w = -c*slope_term, (1 - c*f[0])*u[1]
    for n in range(1, len(f)):
        w_old, w = w, 2*w - w_old + 12*c*f[n - 1]*u[n]
        u[n + 1] = w/(1 - c*f[n])
    return u


def free_test(kappa=0.4, step=0.01, r_max=10.0):
    r = step*np.arange(1, round(r_max/step) + 1)
    u = outward(np.full(len(r), kappa**2), step, 0.0)[1:]
    error = np.max(abs(u/u[-1] - np.sinh(kappa*r)/np.sinh(kappa*r[-1])))
    if error > 1e-9:
        raise ArithmeticError(f"free solution: error {error}")
    return error


def matched_state(v, coulomb, energy):
    """Smallest coupling with a level at `energy`, and its rms radius.

    v(r) >= 0 is tabulated on the grid and `coulomb` is lim r v(r) at the origin.  The
    potential is negligible beyond R_MATCH, where the exact tail exp(-kappa r) takes over.
    """
    r = STEP*np.arange(1, len(v) + 1)
    kappa = np.sqrt(-2*energy)

    def solution(g):
        return outward(kappa**2 - 2*g*v, STEP, -2*g*coulomb)

    def growing(g):
        """Coefficient of exp(+kappa r) at the match point; it vanishes on a bound state."""
        u = solution(g)
        return (u[-1] - np.exp(-kappa*STEP)*u[-2])/np.max(abs(u))

    # From small g upwards the first sign change is the ground state.
    hi = 0.02/coulomb
    while growing(hi) > 0:
        hi *= 1.25
    g = brentq(growing, hi/1.25, hi, xtol=1e-14*hi, rtol=1e-14)
    u = solution(g)
    if np.any(u[1:] <= 0):
        raise ArithmeticError("the matched state has a node")
    r = np.concatenate([[0.0], r])
    simpson = np.full(len(r), 2.0)
    simpson[1::2] = 4.0
    simpson[0] = simpson[-1] = 1.0
    simpson *= STEP/3
    a, k = r[-1], 2*kappa
    norm = simpson @ u**2 + u[-1]**2/k
    second = simpson @ (r*u)**2 + u[-1]**2*(a*a/k + 2*a/k**2 + 2/k**3)
    return g, np.sqrt(second/norm)


def main():
    print(f"free solution sinh(kappa r): largest relative error {free_test():.1e}")
    r = STEP*np.arange(1, round(R_MATCH/STEP) + 1)
    energy = -0.05
    cases = [("Yukawa", rs.yukawa, 4.0)]
    cases += [(f"fermion loop, s_max = {s}", lambda x, s=s: rs.loop(x, rs.rho_fermion, s), np.sqrt(s))
              for s in (200, 500, 2000)]
    reference = None
    for name, potential, q_max in cases:
        tiny = 1e-9
        g, radius = matched_state(potential(r), float(tiny*potential(np.array([tiny]))[0]), energy)
        other = rs.ground_state(potential, energy, q_max)
        reference = reference or radius
        print(f"{name:28s} g = {g:.6f}  R = {radius:.6f}  R/R_Y = {radius/reference:.6f}"
              f"  (spectral elements {other.g:.6f}, {other.radius:.6f})")
        if abs(radius/other.radius - 1) > 1e-6 or abs(g/other.g - 1) > 1e-6:
            raise ArithmeticError(f"{name}: the two solvers disagree")
    print("Numerov and spectral-element solvers agree to 1e-6")


if __name__ == "__main__":
    main()
