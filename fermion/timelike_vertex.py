"""Numbers of 2026-12-22-timelike-baryon-vertex.md.

Run from the repository root:  python3.12 fermion/timelike_vertex.py      (a few seconds)
Units of the bound states: mediator mass m = 1, reduced mass M = 1, hbar = 1, as in matched_binding.py.
"""
import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np

import radial_solver as rs
from matched_binding import HBARC, R_MUON, S_MAX, YUKAWA, fermion, scalar

M_N = 0.93956542                                                           # GeV


def timelike(state, s):
    """Overlap factor at q^2 = s > 0 for a spectator that takes the whole recoil (eta = 1)."""
    k = np.sqrt(s)
    if k >= 2*state.kappa:
        raise ValueError("beyond the anomalous threshold (2 kappa)^2")
    r = state.mesh.r
    return state.mesh.integral(state.u**2*np.sinh(k*r)/(k*r))


def main():
    energy, models = -0.05, {"one boson": YUKAWA, "scalar pair": scalar(S_MAX), "fermion pair": fermion(S_MAX)}
    points = (-0.4, -0.2, 0.1, 0.2, 0.3)
    print("bound states at E = -0.05 m^2/M; (2 kappa)^2 = %.2f m^2" % (-8*energy))
    print("%-13s %7s" % ("exchange", "R"), *("s=%5.2f" % s for s in points))
    previous = None
    for name, (potential, q_max) in models.items():
        state = rs.ground_state(potential, energy, q_max)
        assert state.nodes == 0
        values = [timelike(state, s) if s > 0 else state.form_factor(np.sqrt(-s)) for s in points]
        for s, value in zip(points, values):
            if s > 0:
                assert value >= 1 + s*state.radius**2/6 >= 1 + s/(12*state.kappa**2) - 1e-9
        assert previous is None or state.radius < previous
        previous = state.radius
        print("%-13s %7.4f" % (name, state.radius), *("%7.4f" % v for v in values))

    print("composite muon below the L3 radius: s R^2/6 at the neutron pole at most %.1e" % ((M_N*1e3*R_MUON/HBARC)**2/6))


if __name__ == "__main__":
    main()
