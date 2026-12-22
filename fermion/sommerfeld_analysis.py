"""
Sommerfeld enhancement/suppression of the spectral function.

When the fermion-antifermion pair in the loop interacts via a long-range
potential (Coulomb or Yukawa), the near-threshold spectral function is
modified by the Sommerfeld factor.

For S-wave: rho ~ beta * S_0(beta)
For P-wave: rho ~ beta^3 * S_1(beta)

The Sommerfeld factors can dramatically enhance or suppress the spectral
function near threshold, depending on whether the potential is attractive
or repulsive.

For our scalar coupling (3P0 channel), the ff_bar pair is in P-wave.
If the pair interacts via an attractive Coulomb-like potential (e.g.,
from gluon exchange in SUSY QCD), the Sommerfeld factor can create
bound states and resonances.

See: Beneke, Binder, Garny, arXiv:2208.13309 (P-wave Sommerfeld)
     Beneke, Binder, De Ros, Garny, arXiv:2403.07108 (super-resonances)
"""

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

import radial_solver as rs

# ── Parameters ────────────────────────────────────────────────────────
m_f = 1.0
threshold = 4 * m_f**2
S_MAX = 200.0
E_target = -0.05

# ══════════════════════════════════════════════════════════════════════
# Sommerfeld factors: beta is the centre-of-mass velocity of each fermion
# ══════════════════════════════════════════════════════════════════════

def sommerfeld_S0_coulomb(beta, alpha_eff):
    """S-wave factor 2 pi eta/(1 - exp(-2 pi eta)), eta = alpha_eff/(2 beta)."""
    x = np.pi * alpha_eff / np.asarray(beta, dtype=float)
    if alpha_eff == 0:
        return np.ones_like(x)
    return x / -np.expm1(-x)

def sommerfeld_S1_coulomb(beta, alpha_eff):
    """P-wave factor S_0 (1 + eta^2) = S_0 (1 + alpha_eff^2/(4 beta^2))."""
    eta = alpha_eff / (2 * np.asarray(beta, dtype=float))
    return sommerfeld_S0_coulomb(beta, alpha_eff) * (1 + eta**2)

def velocity(s):
    return np.sqrt(1 - threshold / s)

def rho_fermion_sommerfeld(s, alpha_eff):
    return rs.rho_fermion(s) * sommerfeld_S1_coulomb(velocity(s), alpha_eff)

def rho_scalar_sommerfeld(s, alpha_eff):
    return rs.rho_scalar(s) * sommerfeld_S0_coulomb(velocity(s), alpha_eff)

def potential(rho, alpha_eff):
    return lambda r: rs.loop(r, lambda s: rho(s, alpha_eff), S_MAX)

def solve(rho, alpha_eff):
    return rs.ground_state(potential(rho, alpha_eff), E_target, np.sqrt(S_MAX))

print("=" * 70)
print("Sommerfeld correction to spectral function")
print("=" * 70)

# ── Results ──────────────────────────────────────────────────────────

alpha_eff_values = [0.0, 0.1, 0.3, 0.5]
yukawa = rs.ground_state(rs.yukawa, E_target)
R_yuk = yukawa.radius
R_min = 1 / (np.sqrt(2) * np.sqrt(-2 * E_target))

print(f"\nBound-state properties at E = {E_target}")
print(f"\n  {'alpha_eff':>10}  {'Potential':>10}  {'g':>10}  {'R_rms':>8}  {'R/R_yuk':>8}")
print(f"  {'--':>10}  {'Yukawa':>10}  {yukawa.g:>10.4f}  {R_yuk:>8.4f}  {1.0:>8.5f}")

ratios = {}
for alpha_eff in alpha_eff_values:
    for name, rho in (("Fermion", rho_fermion_sommerfeld),
                      ("Scalar", rho_scalar_sommerfeld)):
        state = solve(rho, alpha_eff)
        ratios[(alpha_eff, name)] = state.radius / R_yuk
        print(f"  {alpha_eff:>10.1f}  {name:>10}  {state.g:>10.4f}  "
              f"{state.radius:>8.4f}  {state.radius / R_yuk:>8.5f}")

# ══════════════════════════════════════════════════════════════════════
# FIGURE: Sommerfeld effects
# ══════════════════════════════════════════════════════════════════════

print(f"\n{'='*70}")
print("Generating Sommerfeld figure...")

fig, axes = plt.subplots(2, 2, figsize=(12, 10))

# Panel 1: Sommerfeld factors vs beta
ax = axes[0, 0]
betas = np.logspace(-3, 0, 200)
for alpha_eff, color in [(0.1, 'blue'), (0.3, 'red'), (0.5, 'green')]:
    ax.loglog(betas, sommerfeld_S0_coulomb(betas, alpha_eff), ls='--', lw=1.5,
              color=color, label=f'$S_0$ ($\\alpha={alpha_eff}$)')
    ax.loglog(betas, sommerfeld_S1_coulomb(betas, alpha_eff), ls='-', lw=2,
              color=color, label=f'$S_1$ ($\\alpha={alpha_eff}$)')

ax.set_xlabel('$\\beta$ (velocity)')
ax.set_ylabel('Sommerfeld factor')
ax.set_title('Sommerfeld factors: S-wave (dashed) vs P-wave (solid)')
ax.legend(fontsize=8, ncol=2)
ax.grid(True, alpha=0.3, which='both')

# Panel 2: Modified spectral functions
ax = axes[0, 1]
deltas_plot = np.logspace(-4, 2, 300)
s_plot = threshold + deltas_plot
ax.loglog(deltas_plot, rs.rho_fermion(s_plot), 'k-', lw=2,
          label='Bare ($\\alpha_{\\rm eff}=0$)')
for alpha_eff, color in [(0.1, 'blue'), (0.3, 'red'), (0.5, 'green')]:
    ax.loglog(deltas_plot, rho_fermion_sommerfeld(s_plot, alpha_eff),
              color=color, lw=1.5, label=f'$\\alpha_{{\\rm eff}}={alpha_eff}$')

ax.set_xlabel('$\\delta = s - 4m_f^2$')
ax.set_ylabel('$\\rho_F(s)$')
ax.set_title('Fermion spectral function with Sommerfeld')
ax.legend(fontsize=9)
ax.grid(True, alpha=0.3, which='both')

# Panel 3: Modified potentials
ax = axes[1, 0]
r_plot = np.linspace(0.05, 10.0, 400)
ax.semilogy(r_plot, rs.yukawa(r_plot), 'b-', lw=2, label='Yukawa')
ax.semilogy(r_plot, potential(rho_fermion_sommerfeld, 0.0)(r_plot), 'k-', lw=2,
            label='Fermion (bare)')
for alpha_eff, color in [(0.1, 'orange'), (0.3, 'red'), (0.5, 'darkred')]:
    ax.semilogy(r_plot, potential(rho_fermion_sommerfeld, alpha_eff)(r_plot),
                color=color, lw=1.5, label=f'Fermion ($\\alpha={alpha_eff}$)')

ax.set_xlabel('r (units of 1/m_f)')
ax.set_ylabel('|V(r)| (unit coupling)')
ax.set_title('Potentials with Sommerfeld corrections')
ax.set_xlim(0, 10)
ax.set_ylim(1e-10, 1e2)
ax.legend(fontsize=8)
ax.grid(True, alpha=0.3)

# Panel 4: Size ratio vs Sommerfeld coupling
ax = axes[1, 1]
alpha_range = np.linspace(0, 0.5, 20)
ratios_fer = [solve(rho_fermion_sommerfeld, a).radius / R_yuk for a in alpha_range]
ratios_scl = [solve(rho_scalar_sommerfeld, a).radius / R_yuk for a in alpha_range]

ax.plot(alpha_range, ratios_fer, 'r-o', lw=2, ms=4,
        label='$R_{\\rm fer}/R_{\\rm Yuk}$')
ax.plot(alpha_range, ratios_scl, 'g--s', lw=2, ms=4,
        label='$R_{\\rm scl}/R_{\\rm Yuk}$')
ax.axhline(R_min / R_yuk, color='k', ls=':', lw=1,
           label='$R_{\\rm min}/R_{\\rm Yuk}$ (zero range)')
ax.set_xlabel('$\\alpha_{\\rm eff}$ (ff_bar interaction strength)')
ax.set_ylabel('$R/R_{\\rm Yukawa}$')
ax.set_title('Size ratio vs Sommerfeld coupling')
ax.legend()
ax.grid(True, alpha=0.3)
ax.set_ylim(0.7, 0.9)

fig.suptitle('Sommerfeld enhancement of fermionic exchange',
             fontsize=14, fontweight='bold')
fig.tight_layout()
fig.savefig('fermion/fig_sommerfeld.pdf')
plt.close()
print("  -> fig_sommerfeld.pdf")

# ══════════════════════════════════════════════════════════════════════
# SUMMARY
# ══════════════════════════════════════════════════════════════════════

change = {name: max(abs(ratios[(a, name)] / ratios[(0.0, name)] - 1)
                    for a in alpha_eff_values)
          for name in ("Fermion", "Scalar")}

print(f"\n{'='*70}")
print("Summary:")
print(f"{'='*70}")
print(f"""
Attraction between the exchanged pair (alpha_eff > 0) enhances the spectral
function near threshold: S_0 ~ pi*alpha/beta and
S_1 ~ pi*alpha^3/(4*beta^3) as beta -> 0.

At fixed binding energy E = {E_target} the size barely responds.  For alpha_eff
from 0 to 0.5, R_fer/R_yuk moves by {100*change['Fermion']:.3f} per cent and
R_scl/R_yuk by {100*change['Scalar']:.3f} per cent.  The size is set by the binding
energy; the zero-range value is R_min/R_yuk = {R_min/R_yuk:.4f}.
""")

checks = {
    "fermion_ratio_stable": change["Fermion"] < 0.003,
    "scalar_ratio_stable": change["Scalar"] < 0.003,
    "above_zero_range": min(ratios.values()) > R_min / R_yuk,
}
print("Checks:")
for name, val in checks.items():
    print(f"  {name}: {'PASS' if val else 'FAIL'}")

all_pass = all(checks.values())
print(f"\nall_checks_pass = {all_pass}")
print("=" * 70)
