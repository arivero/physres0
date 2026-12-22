"""
Generate publication-quality plots for the fermionic composite paper.

Produces:
  fig_potentials.pdf   — lambda v(r) for Yukawa, scalar loop, fermion loop at matched E
  fig_formfactor.pdf   — exact form factors F(q) at matched E, with the zero-range limit
  fig_scaling.pdf      — R_rms vs mediator mass with the muon radius limit and the 8 TeV contact length
  fig_spectral.pdf     — Spectral functions near threshold
  fig_binding_scan.pdf — size ratios vs binding energy, with the smallest allowed radius
  fig_cutoff.pdf       — size ratio and onset of the 2s level vs spectral cutoff

Bound states come from radial_solver.py: for a given E it returns the coupling g
and the ground-state wavefunction.  Run from the repository root.

See: fermion/paper.tex
"""

import numpy as np
import matplotlib
matplotlib.use('Agg')  # non-interactive backend
import matplotlib.pyplot as plt

import radial_solver as rs

# Style
plt.rcParams.update({
    'font.size': 11,
    'axes.labelsize': 13,
    'legend.fontsize': 10,
    'figure.figsize': (6, 4.5),
    'figure.dpi': 150,
    'savefig.bbox': 'tight',
    'savefig.pad_inches': 0.1,
})

# ── Parameters ────────────────────────────────────────────────────────
m_f = 1.0
threshold = 4 * m_f**2
hbar_c = 197.3269804  # MeV fm
r_pi = 0.659          # fm
R_MUON = 2.4e-4       # fm, 95% limit on the muon charge radius (L3, hep-ex/0005028)
CONTACT = 8.0e6       # MeV (8 TeV contact scale)
S_MAX = 200.0
E_REF = -0.05

# ── Spectral functions (figure 4) ─────────────────────────────────────

def rho_fermion(s):
    if s <= threshold: return 0.0
    delta = s - threshold
    return delta**1.5 / (24 * np.pi * np.sqrt(s))

def rho_scalar(s):
    if s <= threshold: return 0.0
    return np.sqrt((s - threshold) / s) / (16 * np.pi)

# ── Potentials and bound states ───────────────────────────────────────

def loop(rho):
    return lambda r: rs.loop(r, rho, S_MAX)

# name: (potential, largest exchanged mass, line style, legend label)
MODELS = {
    'yuk': (rs.yukawa, 4.0, 'b-', 'Yukawa'),
    'scl': (loop(rs.rho_scalar), np.sqrt(S_MAX), 'g--', 'Scalar loop'),
    'fer': (loop(rs.rho_fermion), np.sqrt(S_MAX), 'r-.', 'Fermion loop'),
}

def solve(name, energy):
    potential, q_max = MODELS[name][:2]
    return rs.ground_state(potential, energy, q_max)

print("Solving for the reference states...")
ref = {name: solve(name, E_REF) for name in MODELS}
for name, state in ref.items():
    print(f"  {name}: g = {state.g:.4f}, R = {state.radius:.4f}")

# ══════════════════════════════════════════════════════════════════════
# FIGURE 1: Potentials
# ══════════════════════════════════════════════════════════════════════

print("Figure 1: Potentials")
fig, ax = plt.subplots()
r_plot = np.linspace(0.1, 10.0, 400)
for name, (potential, _, style, label) in MODELS.items():
    g = ref[name].g
    ax.semilogy(r_plot, g * potential(r_plot), style, lw=2,
                label=f'{label} ($\\lambda={g:.4g}$)')
ax.set_xlabel('$r$ (units of $1/m_f$)')
ax.set_ylabel('$|V(r)| = \\lambda\\,v(r)$')
ax.set_title('Binding potentials at matched $E = -0.05$')
ax.set_xlim(0.1, 10)
ax.set_ylim(1e-9, 1e2)
ax.legend()
ax.grid(True, alpha=0.3)
fig.savefig('fermion/fig_potentials.pdf')
plt.close()
print("  -> fig_potentials.pdf")

# ══════════════════════════════════════════════════════════════════════
# FIGURE 2: Form factors
# ══════════════════════════════════════════════════════════════════════

print("Figure 2: Form factors")
fig, ax = plt.subplots()
q_vals = np.linspace(0, 3, 300)
for name, (_, _, style, label) in MODELS.items():
    state = ref[name]
    ax.plot(q_vals, [state.form_factor(q) for q in q_vals], style, lw=2,
            label=f'{label} ($R={state.radius:.3f}$)')
kappa = np.sqrt(-2 * E_REF)
x = np.maximum(q_vals, 1e-9) / (2 * kappa)
ax.plot(q_vals, np.arctan(x) / x, color='gray', lw=1, label='Zero-range limit')
ax.set_xlabel('$q$ (units of $m_f$)')
ax.set_ylabel('$F(q)$')
ax.set_title('Form factors at matched binding energy $E = -0.05$')
ax.set_xlim(0, 3)
ax.set_ylim(0, 1.02)
ax.legend(loc='upper right')
ax.grid(True, alpha=0.3)
fig.savefig('fermion/fig_formfactor.pdf')
plt.close()
print("  -> fig_formfactor.pdf")

# ══════════════════════════════════════════════════════════════════════
# FIGURE 3: Charge radius vs mediator mass
# ══════════════════════════════════════════════════════════════════════

print("Figure 3: Scaling with mediator mass")
fig, ax = plt.subplots()
m_range = np.logspace(np.log10(200), np.log10(2.0e8), 200)  # MeV
# for any cutoff the fermion-loop radius lies between 1/(sqrt(2) kappa) and that of a boson of mass 2 m_f
R_low = 1 / np.sqrt(-4 * E_REF)
R_high = rs.ground_state(lambda r: rs.yukawa(r, 2.0), E_REF, 8.0).radius
ax.loglog(m_range / 1000, ref['yuk'].radius * hbar_c / m_range, 'b-', lw=2, label='Yukawa')
ax.fill_between(m_range / 1000, R_low * hbar_c / m_range, R_high * hbar_c / m_range,
                color='r', alpha=0.45, lw=0, label='Fermion loop, any cutoff')
ax.axhline(R_MUON, color='k', ls='-', lw=1, label='Muon radius limit')
ax.axhline(hbar_c / CONTACT, color='k', ls=(0, (6, 4)), lw=0.8, label='$\\hbar c/(8$ TeV)')

m_pion = ref['yuk'].radius * hbar_c / r_pi         # MeV
m_cross = [R * hbar_c / R_MUON for R in (R_low, R_high)]     # MeV
for mass, text in ((m_pion, f'$m_f={m_pion/1000:.3f}$ GeV\n(pion cal.)'),
                   (m_cross[0], f'${m_cross[0]/1e6:.2f}$ to ${m_cross[1]/1e6:.2f}$ TeV\n(fermion loop\nat limit)')):
    ax.axvline(mass / 1000, color='gray', ls=':')
    side = 'left' if mass == m_pion else 'right'
    ax.text(mass / 1000 * (1.2 if side == 'left' else 1/1.2), 4e-3 if side == 'left' else 2e-6, text,
            fontsize=8, color="0.3", ha=side)

ax.set_xlabel('Mediator mass $m_f$ (GeV)')
ax.set_ylabel('$R_{\\mathrm{rms}}$ (fm)')
ax.set_title('Composite size vs mediator mass')
ax.set_xlim(0.2, 2.0e5)
ax.set_ylim(1e-6, 5)
ax.legend(loc='upper right')
ax.grid(True, alpha=0.3, which='both')
fig.savefig('fermion/fig_scaling.pdf')
plt.close()
print("  -> fig_scaling.pdf")

# ══════════════════════════════════════════════════════════════════════
# FIGURE 4: Spectral functions near threshold
# ══════════════════════════════════════════════════════════════════════

print("Figure 4: Spectral functions")
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 4.5))

deltas = np.logspace(-4, 1, 200)
s_vals = threshold + deltas

rho_F = np.array([rho_fermion(s) for s in s_vals])
rho_S = np.array([rho_scalar(s) for s in s_vals])

# Log-log plot
ax1.loglog(deltas, rho_F, 'r-', lw=2, label='Fermion (scalar cpg, ${}^3P_0$)')
ax1.loglog(deltas, rho_S, 'g--', lw=2, label='Scalar loop')
# Reference lines
ax1.loglog(deltas, 0.01 * deltas**1.5, 'r:', alpha=0.5, label='$\\delta^{3/2}$')
ax1.loglog(deltas, 0.05 * deltas**0.5, 'g:', alpha=0.5, label='$\\delta^{1/2}$')
ax1.set_xlabel('$\\delta = s - 4m_f^2$')
ax1.set_ylabel('$\\rho(s)$')
ax1.set_title('Spectral functions')
ax1.legend(fontsize=9)
ax1.grid(True, alpha=0.3, which='both')

# Ratio plot
ratio = rho_F / np.where(rho_S > 0, rho_S, 1e-300)
ax2.loglog(deltas[rho_S > 0], ratio[rho_S > 0], 'k-', lw=2)
ax2.loglog(deltas, 0.6 * deltas**1.0, 'k:', alpha=0.5,
           label='$\\propto \\delta$ (one extra power)')
ax2.set_xlabel('$\\delta = s - 4m_f^2$')
ax2.set_ylabel('$\\rho_F / \\rho_S$')
ax2.set_title('Ratio: parity barrier effect')
ax2.legend(fontsize=9)
ax2.grid(True, alpha=0.3, which='both')

fig.tight_layout()
fig.savefig('fermion/fig_spectral.pdf')
plt.close()
print("  -> fig_spectral.pdf")

# ══════════════════════════════════════════════════════════════════════
# FIGURE 5: Binding energy scan — size ratios
# ══════════════════════════════════════════════════════════════════════

print("Figure 5: Size ratios vs binding energy")
fig, ax = plt.subplots()
binding = np.logspace(np.log10(0.005), np.log10(2.0), 30)
radius = {name: np.array([solve(name, -e).radius for e in binding])
          for name in MODELS}
r_min = 1 / (np.sqrt(2) * np.sqrt(2 * binding))

ax.semilogx(binding, radius['fer'] / radius['yuk'], 'b-o', lw=2, ms=3,
            label='$R_{\\mathrm{fer}} / R_{\\mathrm{Yuk}}$')
ax.semilogx(binding, radius['fer'] / radius['scl'], 'g--s', lw=2, ms=3,
            label='$R_{\\mathrm{fer}} / R_{\\mathrm{scl}}$')
ax.semilogx(binding, radius['fer'] / r_min, 'r-.', lw=2,
            label='$R_{\\mathrm{fer}} / R_{\\mathrm{min}}$')
ax.semilogx(binding, radius['yuk'] / r_min, 'k:', lw=2,
            label='$R_{\\mathrm{Yuk}} / R_{\\mathrm{min}}$')
ax.set_xlabel('$|E_{\\mathrm{bind}}|$ (natural units)')
ax.set_ylabel('Size ratio')
ax.set_title('Size ratios vs binding energy, $R_{\\mathrm{min}}=1/(\\sqrt{2}\\,\\kappa)$')
ax.legend()
ax.grid(True, alpha=0.3, which='both')
ax.set_xlim(0.005, 2)
ax.set_ylim(0, 2)
fig.savefig('fermion/fig_binding_scan.pdf')
plt.close()
print("  -> fig_binding_scan.pdf")


# ══════════════════════════════════════════════════════════════════════
# FIGURE 6: Spectral cutoff — size ratio and onset of the 2s level
# ══════════════════════════════════════════════════════════════════════
print("Figure 6: Spectral cutoff")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 4.2))
LOOPS = (('Scalar loop', rs.rho_scalar, 'g--'), ('Fermion loop', rs.rho_fermion, 'r-.'))
R_single = rs.ground_state(rs.yukawa, E_REF).radius
R_pair = rs.ground_state(lambda r: rs.yukawa(r, 2.0), E_REF, 8.0).radius
R_floor = 1 / np.sqrt(-4 * E_REF)

cutoffs = np.logspace(np.log10(4.05), 6, 25)
for label, rho, style in LOOPS:
    ratio = [rs.ground_state(lambda r: rs.loop(r, rho, s), E_REF, np.sqrt(s)).radius / R_single
             for s in cutoffs]
    ax1.semilogx(cutoffs, ratio, style, lw=2, label=label)
ax1.axhline(1.0, color='b', lw=2, label='Yukawa, mass $m_f$')
ax1.axhline(R_pair / R_single, color='0.35', lw=1, ls=':')
ax1.text(1e6, R_pair / R_single + 0.004, 'Yukawa, mass $2m_f$', ha='right', va='bottom', fontsize=10)
ax1.axhline(R_floor / R_single, color='0.35', lw=1)
ax1.text(4.2, R_floor / R_single - 0.004, r'minimum $1/(\sqrt{2}\,\kappa)$', ha='left', va='top', fontsize=10)
ax1.set_ylim(0.75, 1.02)
ax1.set_xlabel(r'$s_{\max}/m_f^2$')
ax1.set_ylabel(r'$R/R_{\rm Yuk}$')
ax1.set_title('Radius at $E=-0.05\\,m_f^2/M$')
ax1.legend(loc='center right', bbox_to_anchor=(1.0, 0.78))
ax1.grid(True, alpha=0.3)

cutoffs = np.logspace(np.log10(4.05), 4, 14)
for label, rho, style in LOOPS:
    onset = []
    for s in cutoffs:
        potential = lambda r: rs.loop(r, rho, s)
        onset.append(-rs.energy_at(potential, rs.onset(potential, 0, 2, np.sqrt(s))[0], np.sqrt(s)))
    ax2.loglog(cutoffs, onset, style, lw=2, label=label)
single = -rs.energy_at(rs.yukawa, rs.onset(rs.yukawa, 0, 2)[0])
ax2.axhline(single, color='b', lw=2, label='Yukawa, mass $m_f$')
ax2.axhline(4 * single, color='0.35', lw=1, ls=':')
ax2.text(1e4, 4 * single * 1.08, 'Yukawa, mass $2m_f$', ha='right', va='bottom', fontsize=10)
ax2.set_ylim(1, 3e4)
ax2.set_xlabel(r'$s_{\max}/m_f^2$')
ax2.set_ylabel(r'$|E|$ at the 2s onset ($m_f^2/M$)')
ax2.set_title('Onset of the first excited state')
ax2.legend(loc='upper left')
ax2.grid(True, alpha=0.3)

fig.savefig('fermion/fig_cutoff.pdf')
plt.close()
print("  -> fig_cutoff.pdf")

print("\nAll figures generated.")
