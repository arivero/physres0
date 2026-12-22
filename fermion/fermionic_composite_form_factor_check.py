"""
Fermion-pair exchange — threshold exponents and position-space tails.

Verifies:
1. Spectral function threshold exponents:
   - scalar coupling (3P0, L=1): alpha = 3/2
   - pseudoscalar coupling (1S0, L=0): alpha = 1/2
   - scalar loop comparison: alpha = 1/2
2. Position-space tail from the spectral integral at large r

Bound states at matched binding energy are computed in matched_binding.py.

See: fermion/2026-02-13-fermionic-composite-form-factor-suppression.md
"""

import numpy as np

import radial_solver as rs

# ── Physical parameters (natural units, m_f = 1) ─────────────────────

m_f = 1.0
g = 1.0
threshold = 4 * m_f**2

checks = {}

print("=" * 70)
print("Fermionic Composite Form Factor Suppression — Numerical Checks")
print("=" * 70)

# ═══════════════════════════════════════════════════════════════════════
# PART 1: Spectral function threshold exponents
# ═══════════════════════════════════════════════════════════════════════

print("\n[Part 1] Spectral function threshold behavior")


def rho_fermion(s):
    """Im Pi for fermion loop: ~ (s - 4m^2)^{3/2} / s^{1/2}."""
    if s <= threshold:
        return 0.0
    delta = s - threshold
    return (g**2 / (24 * np.pi)) * delta**1.5 / np.sqrt(s)


def rho_fermion_ps(s):
    """Im Pi for fermion loop with PSEUDOSCALAR coupling (1S0, L=0): s*beta/(24 pi).
    Sum over spins |u-bar i gamma5 v|^2 = 2 s, against 2 (s - 4 m^2) for the scalar.
    Does NOT vanish at threshold -> rho ~ delta^{1/2} (S-wave)."""
    if s <= threshold:
        return 0.0
    return (g**2 / (24 * np.pi)) * np.sqrt(s * (s - threshold))


def rho_scalar(s):
    """Im Pi for scalar loop: ~ (s - 4m^2)^{1/2}."""
    if s <= threshold:
        return 0.0
    delta = s - threshold
    return (g**2 / (16 * np.pi)) * np.sqrt(delta / s)


# Verify exponents by log-log fit near threshold
deltas = np.logspace(-6, -1, 100)
s_vals = threshold + deltas

rho_F_vals = np.array([rho_fermion(s) for s in s_vals])
rho_PS_vals = np.array([rho_fermion_ps(s) for s in s_vals])
rho_S_vals = np.array([rho_scalar(s) for s in s_vals])

# Fit log(rho) = alpha * log(delta) + const
mask_F = rho_F_vals > 0
mask_PS = rho_PS_vals > 0
mask_S = rho_S_vals > 0

alpha_F = np.polyfit(np.log(deltas[mask_F]), np.log(rho_F_vals[mask_F]), 1)[0]
alpha_PS = np.polyfit(np.log(deltas[mask_PS]), np.log(rho_PS_vals[mask_PS]), 1)[0]
alpha_S = np.polyfit(np.log(deltas[mask_S]), np.log(rho_S_vals[mask_S]), 1)[0]

print(f"  Fermion scalar coupling (3P0): rho ~ delta^{alpha_F:.4f} (expected 1.5)")
print(f"  Fermion pseudoscalar   (1S0):  rho ~ delta^{alpha_PS:.4f} (expected 0.5)")
print(f"  Scalar loop:                   rho ~ delta^{alpha_S:.4f} (expected 0.5)")

checks["fermion_scalar_exponent"] = abs(alpha_F - 1.5) < 0.01
checks["fermion_ps_exponent"] = abs(alpha_PS - 0.5) < 0.01
checks["scalar_exponent"] = abs(alpha_S - 0.5) < 0.01
checks["parity_forced_barrier"] = alpha_F > alpha_PS + 0.5  # scalar coupling has extra barrier
checks["ps_matches_scalar_loop"] = abs(alpha_PS - alpha_S) < 0.05  # both S-wave

# ═══════════════════════════════════════════════════════════════════════
# PART 2: Position-space tail from spectral integral
# ═══════════════════════════════════════════════════════════════════════

print("\n[Part 2] Position-space tail V(r)")

TAILS = {   # name: (spectral function, expected power)
    "fermion, scalar coupling (3P0)": (np.vectorize(rho_fermion), 3.5),
    "fermion, pseudoscalar (1S0)": (np.vectorize(rho_fermion_ps), 2.5),
    "scalar loop": (np.vectorize(rho_scalar), 2.5),
}


def local_power(rho, r):
    """p(r) = -d ln(|V| exp(2 m r)) / d ln r, central difference."""
    h = 1e-3
    pair = np.array([r * (1 - h), r * (1 + h)])
    y = np.log(rs.loop(pair, rho, 200.0)) + 2 * m_f * pair
    return -(y[1] - y[0]) / np.log((1 + h) / (1 - h))


print("  V ~ exp(-2mr)/r^p, local power p(r), and its limit from p(r) = p + c/r:")
radii = (5.0, 20.0, 80.0, 160.0)
print(f"  {'':32s}" + "".join(f"{'r = %g' % r:>10}" for r in radii) + "   r -> inf  expected")
for name, (rho, expected) in TAILS.items():
    p = [local_power(rho, r) for r in radii]
    limit = 2 * p[-1] - p[-2]
    print(f"  {name:32s}" + "".join(f"{x:10.4f}" for x in p) + f"{limit:11.4f}  {expected}")
    checks[f"tail power, {name}"] = abs(limit - expected) < 0.002

# ═══════════════════════════════════════════════════════════════════════
# Summary
# ═══════════════════════════════════════════════════════════════════════

print("\n" + "=" * 70)
print("Summary:")
for name, passed in checks.items():
    status = "PASS" if passed else "FAIL"
    print(f"  {name}: {status}")

all_checks_pass = all(checks.values())
print(f"\nall_checks_pass = {all_checks_pass}")
print("=" * 70)
