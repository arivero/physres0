"""
SUSY QCD connection: mapping our model to physical parameters.

Questions:
1. What gluino mass makes the sBootstrap work?
   (i.e., puts the composite below the current size limit)
2. How does the Brodsky-de Teramond kappa relate to our mediator mass?
3. Which partial wave does the exchanged gluino pair occupy, given its
   chiral vertices and Majorana symmetry?

See: fermion/paper.tex, Section 11
"""

import json
from pathlib import Path

import numpy as np

import radial_solver as rs

# ── Physical constants ────────────────────────────────────────────────
hbar_c = 197.3269804  # MeV fm
alpha_s = 0.118       # strong coupling at M_Z

# Hadron masses (MeV)
m_pi = 139.57039
m_rho = 775.26
m_proton = 938.272
m_muon = 105.6584

# Charge radii (fm)
r_pi = 0.659
r_proton = 0.841
r_muon_limit = 2.4e-4  # charge radius, 95% CL (L3, hep-ex/0005028, Table 5)

# Brodsky-de Teramond universal mass scale
kappa_BdT = 523.0  # MeV (from M^2 = 4*kappa^2*(n+L+S/2))
# Check: m_rho^2 ~ 4*kappa^2*(0+0+1/2) = 2*kappa^2
# => kappa = m_rho/sqrt(2) = 548 MeV
kappa_from_rho = m_rho / np.sqrt(2)

print("=" * 70)
print("SUSY QCD Connection")
print("=" * 70)

print(f"\n  Physical constants:")
print(f"    alpha_s(M_Z) = {alpha_s}")
print(f"    hbar*c = {hbar_c:.4f} MeV fm")
print(f"    kappa (BdT) ~ {kappa_BdT} MeV")
print(f"    kappa from rho: m_rho/sqrt(2) = {kappa_from_rho:.0f} MeV")
print(f"    muon limit: r < {r_muon_limit:.3e} fm")

# ══════════════════════════════════════════════════════════════════════
# Part 1: Gluino mass that puts the composite at the size limit
# ══════════════════════════════════════════════════════════════════════

print(f"\n{'='*70}")
print("Part 1: Required gluino mass")
print("=" * 70)

# Radii at matched binding E = -0.05, from matched_binding.py (natural units).
# Physical size: r = R_nat * hbar_c / m; the limit is r < r_muon_limit.
reference = json.loads((Path(__file__).with_name("results")
                        / "matched-binding.json").read_text())["reference"]
R_fer_nat = reference["fermion"]["R"]
R_yuk_nat = reference["yukawa"]["R"]
ratio_R = R_fer_nat / R_yuk_nat

print(f"\n  Exact radii at E = -0.05 (natural units):")
print(f"    R_fer = {R_fer_nat:.4f}")
print(f"    R_yuk = {R_yuk_nat:.4f}")
print(f"    Ratio: {ratio_R:.4f}")

# Any spectral cutoff: from the zero-range state to a boson of mass 2 m_f (Corollary and Theorem of Section 6).
R_any = (1 / np.sqrt(4 * 0.05), rs.ground_state(lambda r: rs.yukawa(r, 2.0), -0.05, 8.0).radius)
m_f_critical = [R * hbar_c / r_muon_limit for R in R_any]
print(f"\n  Minimum mediator mass (r_fer = r_limit = {r_muon_limit:.3e} fm, M = m_f, any cutoff):")
print(f"    m_f = {m_f_critical[0]/1e6:.2f} to {m_f_critical[1]/1e6:.2f} TeV")

m_f_pion = R_yuk_nat * hbar_c / r_pi
r_fer_pion = R_fer_nat * hbar_c / m_f_pion
print(f"\n  Pion-calibrated mediator mass:")
print(f"    m_f(pion) = {m_f_pion:.0f} MeV")
print(f"    r_fer(pion cal.) = {r_fer_pion:.3f} fm")
print(f"    Above the limit: {r_fer_pion > r_muon_limit}")

# ══════════════════════════════════════════════════════════════════════
# Part 2: Connection to Brodsky-de Teramond
# ══════════════════════════════════════════════════════════════════════

print(f"\n{'='*70}")
print("Part 2: Brodsky-de Teramond connection")
print("=" * 70)

# BdT mass formula: M^2 = 4*kappa^2*(n + L + S/2)
# The confining potential: U(zeta) = kappa^4 * zeta^2
# zeta is the light-front separation variable
#
# If we identify our mediator mass with 2*kappa (the mass scale
# of the lightest exchange), then:
#   m_f ~ 2*kappa ~ 1046 MeV
#
# But this is the QCD scale. For SUSY, the relevant mass is the
# gluino mass, which is NOT set by kappa but by SUSY breaking.

print("""
The BdT framework gives:
  M^2 = 4*kappa^2*(n + L + S/2)
  kappa ~ 523 MeV (universal mass scale)

Our model parameters:
  m_f = mediator (fermion) mass
  R = composite size, set by the binding energy

The connection depends on what we identify as the mediator:

Case 1: Gluon exchange (bosonic, tree-level)
  => m_f = m_gluon = 0 (massless in QCD) or m_gluon ~ kappa (effective)
  => Yukawa-type composite, R ~ r_pi ~ 0.66 fm

Case 2: Gluino exchange (fermionic, one-loop)
  => m_f = m_gluino (set by SUSY breaking, unknown)
  => Fermion-type composite, R ~ 0.81 * r_Yukawa at E = -0.05
""")

# What if the binding scale is set by kappa?
# The "effective gluon mass" in the BdT confining potential
# can be identified with 2*kappa
m_eff_gluon = 2 * kappa_BdT
r_yuk_kappa = R_yuk_nat * hbar_c / m_eff_gluon
r_fer_kappa = R_fer_nat * hbar_c / m_eff_gluon

print(f"  If m_eff = 2*kappa = {m_eff_gluon:.0f} MeV:")
print(f"    r_Yukawa = {r_yuk_kappa:.4f} fm (cf pion: {r_pi} fm)")
print(f"    r_fermion = {r_fer_kappa:.4f} fm")
print(f"    r_limit = {r_muon_limit:.3e} fm")
print(f"    Fermion composite above the limit: {r_fer_kappa > r_muon_limit}")

# For various gluino masses, what is the composite size?
print(f"\n  Composite size vs gluino mass:")
print(f"  {'m_gluino (TeV)':>16}  {'r_fer (fm), any cutoff':>26}  {'r/r_limit':>16}")
for m_g_TeV in [0.1, 1.0, 2.3, 10.0, 100.0]:
    r = [R * hbar_c / (m_g_TeV * 1e6) for R in R_any]
    print(f"  {m_g_TeV:>16.2f}  {r[0]:>12.3e} - {r[1]:.3e}  {r[0]/r_muon_limit:>8.3f} - {r[1]/r_muon_limit:.3f}")

# Width of a squark heavier than the gluino, squark -> quark + gluino, against the binding energy assumed.
alpha_heavy = 0.09
M_sq = 2.0                                       # equal squark masses with reduced mass m_gluino
width = 2 / 3 * alpha_heavy * M_sq * (1 - 1 / M_sq**2)**2
print(f"\n  squark width at M_sq = 2 m_gluino, alpha_s = {alpha_heavy}: {width:.3f} m_gluino (|E| = 0.05 m_gluino)")

# ══════════════════════════════════════════════════════════════════════
# Part 3: Partial wave of the exchanged gluino pair
# ══════════════════════════════════════════════════════════════════════

print(f"\n{'='*70}")
print("Part 3: Partial wave of the exchanged gluino pair")
print("=" * 70)

print("""
Two vertices are compared.

  Linear chiral coupling, phi psi-bar P_L psi + h.c.:
    P_L = (1 - gamma5)/2 contains a scalar part (pair in 3P0) and a pseudoscalar
    part (pair in 1S0).  The 1S0 part opens as delta^(1/2).

  Supersymmetric vertex, squark-quark-gluino twice on each squark line:
    for heavy squarks the quark line contracts to a point and the squark current
    (P + P')_mu couples to gluino-bar gamma^mu P_R gluino.  The current is
    conserved, so only the transverse components act.  The Majorana condition
    makes the vector bilinear antisymmetric and the axial bilinear symmetric in
    the two gluino colours.
""")

SIGMA = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1.0, -1.0])]
ONE = np.eye(4)
G = [np.kron(np.diag([1.0, -1.0]), np.eye(2))] + [np.kron(np.array([[0, 1], [-1, 0]]), x) for x in SIGMA]
G5 = 1j * G[0] @ G[1] @ G[2] @ G[3]


def pair_spectrum(vertices, delta):
    """beta times the angular average of sum_spins |u-bar Gamma v|^2 at s = 4 + delta, m = 1.

    The pair is at rest, so the space components of a current are its transverse part.
    """
    s = 4.0 + delta
    energy, p = np.sqrt(s) / 2, np.sqrt(delta) / 2
    total = 0.0
    for c, w in zip(*np.polynomial.legendre.leggauss(8)):
        n = np.array([np.sqrt(1 - c * c), 0.0, c])
        slash = lambda sign: energy * G[0] - sign * p * sum(x * g for x, g in zip(n, G[1:]))
        for v in vertices:
            bar = G[0] @ v.conj().T @ G[0]
            total += w / 2 * np.trace((slash(1) + ONE) @ v @ (slash(-1) - ONE) @ bar).real
    return np.sqrt(delta / s) * total


VERTICES = {   # name: (matrices, closed form, threshold exponent)
    "scalar 3P0": ([ONE], lambda s: 2 * (s - 4), 1.5),
    "pseudoscalar 1S0": ([1j * G5], lambda s: 2 * s, 0.5),
    "linear chiral 3P0+1S0": ([(ONE - G5) / 2], lambda s: s - 2, 0.5),
    "transverse vector 3S1": (G[1:], lambda s: 4 * (s + 2), 0.5),
    "transverse axial 3P1": ([g @ G5 for g in G[1:]], lambda s: 4 * (s - 4), 1.5),
}
vertex_checks = {}
print("  Threshold exponents from explicit Dirac traces (delta = 1e-7 ... 1e-5):")
deltas = np.logspace(-7, -5, 9)
for name, (matrices, closed, expected) in VERTICES.items():
    values = [pair_spectrum(matrices, d) for d in deltas]
    exponent = np.polyfit(np.log(deltas), np.log(values), 1)[0]
    exact = max(abs(pair_spectrum(matrices, d) / (np.sqrt(d / (4 + d)) * closed(4 + d)) - 1)
                for d in (0.1, 1.0, 30.0))
    vertex_checks[name] = abs(exponent - expected) < 1e-3 and exact < 1e-12
    print(f"    {name:24s} {exponent:.4f} (expected {expected}), closed form to {exact:.0e}")

# Majorana bilinears a-bar M b = sign * b-bar M a: sign +1 if C M is antisymmetric, -1 if symmetric.
C = 1j * G[2] @ G[0]
flip = lambda m: [s for s in (1, -1) if np.allclose((C @ m).T, -s * (C @ m))][0]
vertex_checks["vector antisymmetric in colour"] = all(flip(g) == -1 for g in G)
vertex_checks["axial symmetric in colour"] = all(flip(g @ G5) == 1 for g in G)
print("""
  The vector bilinear changes sign when the two gluinos are exchanged and the axial
  one keeps it.  A colour-symmetric pair is therefore in 3P1 with delta^(3/2), and
  its spectral function is s beta^3, the same as for the scalar coupling.  A
  colour-antisymmetric octet pair is in 3S1 with delta^(1/2).""")

vertices = json.loads((Path(__file__).with_name("results")
                       / "matched-binding.json").read_text())["vertices"]
print("\n  Radius at E = -0.05 for each pair spectrum:")
for v in vertices:
    print(f"    s_max = {v['s_max']:6g}  {v['rho']:36s} R/R_yuk = {v['F_over_Y']:.4f}, "
          f"R/R_min = {v['F_over_minimum']:.4f}")

# ══════════════════════════════════════════════════════════════════════
# Part 4: Physical predictions
# ══════════════════════════════════════════════════════════════════════

print(f"\n{'='*70}")
print("Part 4: Physical predictions for the sBootstrap")
print("=" * 70)

# pion: bound by gluon exchange; muon: bound by gluino exchange with r_mu below the limit.
ratio_needed = r_muon_limit / r_pi
m_gluino_sboot = ratio_R / ratio_needed * m_eff_gluon

print(f"""
sBootstrap prediction: pion <-> muon SUSY pair
  Pion: bound by gluon exchange, r_pi = {r_pi} fm
  Muon: bound by gluino exchange, r_mu < {r_muon_limit:.3e} fm

Required ratio: r_mu/r_pi < {ratio_needed:.2e}

At the same mediator mass and binding energy R_fer/R_yuk = {ratio_R:.4f}, so the
suppression has to come from the mass ratio:
  r_mu = R_fer * hbar_c / m_gluino
  r_pi ~ R_yuk * hbar_c / m_eff_gluon
  r_mu/r_pi ~ {ratio_R:.4f} * (m_eff_gluon/m_gluino)
""")

factor = [R / R_yuk_nat for R in R_any] + [1.0]          # pair exchange (any cutoff), tree-level exchange
m_gluino_sboot = [c / ratio_needed * m_eff_gluon for c in factor]     # MeV
print(f"  Required gluino mass (for r_mu/r_pi < {ratio_needed:.2e}):")
for c, m in zip(factor, m_gluino_sboot):
    print(f"    factor {c:.3f}: m_gluino > {m/1e6:.2f} TeV")

# Current LHC gluino mass limit
m_gluino_LHC = 2.3e6  # MeV
r_mu_LHC = [R * hbar_c / m_gluino_LHC for R in R_any]
print(f"\n  At m_gluino = 2.3 TeV (LHC limit):")
print(f"    r_mu = {r_mu_LHC[0]:.3e} to {r_mu_LHC[1]:.3e} fm")
print(f"    Radius over the muon limit: {r_mu_LHC[0]/r_muon_limit:.2f} to {r_mu_LHC[1]/r_muon_limit:.2f}")

# ══════════════════════════════════════════════════════════════════════
# Summary
# ══════════════════════════════════════════════════════════════════════

print(f"\n{'='*70}")
print("Summary: Key numbers for the sBootstrap")
print("=" * 70)
print(f"""
  Threshold behaviour: rho ~ delta^{{3/2}} (fermion) vs delta^{{1/2}} (scalar)
  Size ratio at same mass and binding: R_fer/R_yuk = {ratio_R:.4f}

  Minimum mediator mass at E = -0.05, M = m_f, any cutoff:
    Direct: {m_f_critical[0]/1e6:.2f} to {m_f_critical[1]/1e6:.2f} TeV
    sBootstrap context: {m_gluino_sboot[0]/1e6:.1f} to {m_gluino_sboot[1]/1e6:.1f} TeV (pairs), {m_gluino_sboot[2]/1e6:.1f} TeV (tree level)

  At the LHC gluino limit (2.3 TeV): {r_mu_LHC[0]/r_muon_limit:.2f} to {r_mu_LHC[1]/r_muon_limit:.2f} times the muon limit
""")

checks = {
    "ratio_correct": abs(ratio_R - 0.807) < 0.001,
    **vertex_checks,
    "minimum_mass_1.84_to_2.12_TeV": np.allclose(np.array(m_f_critical) / 1e6, [1.8385, 2.1235], atol=2e-3),
    "radius_at_LHC_gluino_limit": np.allclose(np.array(r_mu_LHC) / r_muon_limit, [0.799, 0.923], atol=2e-3),
    "sbootstrap_masses": np.allclose(np.array(m_gluino_sboot) / 1e6, [2.243, 2.591, 2.872], atol=5e-3),
}

print("Checks:")
for name, val in checks.items():
    print(f"  {name}: {'PASS' if val else 'FAIL'}")

all_pass = all(checks.values())
print(f"\nall_checks_pass = {all_pass}")
print("=" * 70)
if not all_pass:
    raise SystemExit(1)
