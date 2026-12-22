"""Every matched-binding number quoted in fermion/paper.tex.

Run from the repository root:  python3.12 fermion/matched_binding.py
Writes fermion/results/matched-binding.json.  Takes a few seconds.

Units: mediator mass m = 1, reduced mass M = 1, hbar = 1.  Energies are then in m^2/M.
The run stops with an error if a state violates 1/sqrt(2) <= kappa R (every attractive
central potential) or kappa R <= sqrt(3) (no P-wave bound state), or if the radii at equal
energy are out of the order proved in Corollary "Superpositions of Yukawa potentials".
"""
import json
import os
from pathlib import Path

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")   # small matrices: threads only add waiting

import numpy as np
from scipy.optimize import minimize_scalar

import radial_solver as rs

HBARC = 197.3269804          # MeV fm
R_PION = 0.659               # fm
R_MUON = 2.4e-4              # fm, 95% limit on the muon charge radius (L3, hep-ex/0005028, Table 5)
CONTACT = 8.0e6              # MeV, contact scale read as 1/r (second reading in the text)
KAPPA_LF = 523.0             # MeV, light-front holographic mass scale
M_MUON = 105.6583755         # MeV
S_MAX = 200.0


def fermion(s_max):
    return (lambda r: rs.loop(r, rs.rho_fermion, s_max)), np.sqrt(s_max)


def scalar(s_max):
    return (lambda r: rs.loop(r, rs.rho_scalar, s_max)), np.sqrt(s_max)


YUKAWA = (rs.yukawa, 4.0)
YUKAWA_2M = ((lambda r: rs.yukawa(r, 2.0)), 8.0)      # single exchange at the pair threshold


def row(model, energy):
    state = rs.ground_state(model[0], energy, model[1])
    x = state.kappa*state.radius
    if state.nodes or not (1/np.sqrt(2) - 1e-9 <= x <= np.sqrt(3) + 1e-9):
        raise ArithmeticError(f"bound violated: nodes {state.nodes}, kappa R = {x}")
    if not x*x <= state.tail/2 + 1e-7:
        raise ArithmeticError("asymptotic-normalisation bound violated")
    return {key: float(value) for key, value in
            {"g": state.g, "R": state.radius, "r2": state.radius**2, "q1": state.q1,
             "kappaR": x, "R_over_minimum": x*np.sqrt(2), "bargmann": state.bargmann,
             "tail_A2_over_2kappa": state.tail}.items()}


def sommerfeld(alpha, wave):
    """Coulomb factor of the pair at centre-of-mass velocity beta: eta = alpha/(2 beta)."""
    def factor(s):
        eta = alpha/(2*np.sqrt(1 - 4/s))
        s0 = 2*np.pi*eta/-np.expm1(-2*np.pi*eta) if alpha else 1.0
        return s0*(1 + eta**2) if wave else s0
    return factor


def ansatz_coupling(s_max, energy):
    """Smallest coupling at which u ~ r exp(-a r) has mean energy `energy` in the fermion-loop potential.

    <v> = a^3/(2 pi^2) * integral of rho(s) ds/(sqrt(s) + 2a)^2.  Returns (coupling, a).
    """
    x, w = np.polynomial.legendre.leggauss(400)
    half = (np.sqrt(s_max) - 2)/2
    q = 2 + half*(x + 1)
    weight = half*w*2*q*rs.rho_fermion(q*q)
    fit = minimize_scalar(lambda a: (a*a/2 - energy)/(a**3/(2*np.pi**2)*np.sum(weight/(q + 2*a)**2)),
                          bounds=(1.0, 50.0), method="bounded", options={"xatol": 1e-10})
    return fit.fun, fit.x


def main():
    out = {"units": "mediator mass = reduced mass = hbar = 1", "s_max": S_MAX,
           "solver_checks": rs.self_test()}

    print("\nE = -0.05, s_max = 200")
    ref = {name: row(model, -0.05) for name, model in
           (("yukawa", YUKAWA), ("scalar", scalar(S_MAX)), ("fermion", fermion(S_MAX)))}
    out["reference"] = ref
    for name, v in ref.items():
        print(f"  {name:8s} g={v['g']:.4f} R={v['R']:.5f} <r2>={v['r2']:.4f} q1={v['q1']:.5f} "
              f"R/Rmin={v['R_over_minimum']:.4f}")

    print("\nbinding-energy scan")
    out["scan"] = []
    for e in (-0.01, -0.05, -0.10, -0.50, -2.0):
        y, s, f, top = (row(m, e) for m in (YUKAWA, scalar(S_MAX), fermion(S_MAX), YUKAWA_2M))
        item = {"E": e, "F_over_Y": f["R"]/y["R"], "r2_ratio": f["r2"]/y["r2"],
                "q1_ratio": f["q1"]/y["q1"], "F_over_S": f["R"]/s["R"],
                "F_over_minimum": f["R_over_minimum"], "Y_over_minimum": y["R_over_minimum"],
                "F_over_Y_all_cutoffs": [1/y["R_over_minimum"], top["R"]/y["R"]]}
        out["scan"].append(item)
        print("  " + "  ".join(f"{k}={v:.4f}" for k, v in item.items() if np.isscalar(v)),
              " all cutoffs: %.4f to %.4f" % tuple(item["F_over_Y_all_cutoffs"]))

    print("\ncutoff scan at E = -0.05")
    out["cutoff"] = []
    for s_max in (5, 10, 20, 50, 200, 500, 2000, 1e4, 1e5, 1e6):
        f, s = row(fermion(s_max), -0.05), row(scalar(s_max), -0.05)
        item = {"s_max": s_max, "g": f["g"], "R": f["R"], "F_over_Y": f["R"]/ref["yukawa"]["R"],
                "F_over_minimum": f["R_over_minimum"], "tail": f["tail_A2_over_2kappa"],
                "S_over_minimum": s["R_over_minimum"], "S_over_Y": s["R"]/ref["yukawa"]["R"]}
        out["cutoff"].append(item)
        print("  " + "  ".join(f"{k}={v:.6g}" for k, v in item.items()))

    print("\norder of the radii at equal energy")
    energies, cutoffs, eps = (-0.002, -0.05, -0.5, -5.0, -50.0), (4.5, 6, 10, 20, 50, 200, 2000, 2e4), 1e-9
    for e in energies:
        single, pair = row(YUKAWA, e)["R"], row(YUKAWA_2M, e)["R"]
        above = (pair, pair)
        for s_max in cutoffs:
            f, s = row(fermion(s_max), e)["R"], row(scalar(s_max), e)["R"]
            if not (f <= s*(1 + eps) and s <= pair*(1 + eps) and pair <= single
                    and f <= above[0]*(1 + eps) and s <= above[1]*(1 + eps)):
                raise ArithmeticError(f"radii out of order at E = {e}, s_max = {s_max}")
            above = (f, s)
    out["ordering"] = {"statement": "R_fer <= R_scl <= R_Yuk(2m) <= R_Yuk(m); R_fer, R_scl decrease with s_max",
                       "energies": energies, "cutoffs": cutoffs, "violations": 0}
    print(f"   {out['ordering']['statement']}: holds at {len(energies)*len(cutoffs)} points")

    print("\nfactorisation of the size ratio at E = -0.05")
    heavy = row(YUKAWA_2M, -0.05)
    out["factors"] = {"pair_threshold": heavy["R"]/ref["yukawa"]["R"],
                      "loop_smearing": ref["scalar"]["R"]/heavy["R"],
                      "parity_barrier": ref["fermion"]["R"]/ref["scalar"]["R"]}
    print("  ", out["factors"])

    print("\nexact energy at the couplings the one-exponential ansatz assigns to E = -0.05")
    out["ansatz"] = {}
    g_exact, a = ansatz_coupling(S_MAX, -0.05)
    for name, g in (("exact integrals", g_exact), ("February 2026, coarse grid", 3.772)):
        e = rs.energy_at(fermion(S_MAX)[0], g, fermion(S_MAX)[1])
        out["ansatz"][name] = {"g": g, "exact_energy": e}
        print(f"  {name}: g={g:.4f}: E0={e:.4f}")
    # the Yukawa case in closed form: <v> = a^3/(pi (2a + 1)^2)
    b = minimize_scalar(lambda a: (a*a/2 + 0.05)*np.pi*(2*a + 1)**2/a**3,
                        bounds=(0.1, 10), method="bounded", options={"xatol": 1e-10}).x
    out["ansatz"]["size_ratio"] = b/a
    print(f"  size ratio of the two trial states: {b/a:.4f}")

    print("\nminimum of R_fer/R_Yuk over the binding energy, s_max = 200")
    ratio = {e: row(fermion(S_MAX), -e)["R"]/row(YUKAWA, -e)["R"] for e in (2.0, 3.0, 4.0, 5.0, 10.0, 100.0)}
    out["ratio_minimum"] = {str(e): v for e, v in ratio.items()}
    print("  " + "  ".join(f"|E|={e:g}: {v:.4f}" for e, v in ratio.items()))

    print("\nform factor against the zero-range form pi kappa/q, E = -0.05, s_max = 200")
    state = rs.ground_state(fermion(S_MAX)[0], -0.05, fermion(S_MAX)[1])
    q = np.geomspace(0.3, 30, 200)
    window = np.array([state.form_factor(k)*k/(np.pi*state.kappa) for k in q])
    out["zero_range_window"] = {"peak": window.max(), "at_q": q[window.argmax()]}
    print(f"  q F1/(pi kappa) peaks at {window.max():.3f}, q = {q[window.argmax()]:.2f}")

    print("\nonset of excited states")
    out["onset"] = []
    for name, model, scale in [("yukawa", YUKAWA, 1.0), ("yukawa, mass 2", YUKAWA_2M, 1.0),
                               ("scalar", scalar(200), 200.0)] + [
                               ("fermion", fermion(s), float(s)) for s in
                               (5, 10, 20, 50, 100, 200, 500, 2000, 10000)]:
        item = {"exchange": name, "scale": scale}
        for label, L, n in (("2s", 0, 2), ("1p", 1, 1)):
            g, mesh = rs.onset(model[0], L, n, model[1])
            item[label] = {"g": g, "bargmann": 2*g*mesh.integral(mesh.r*model[0](mesh.r)),
                           "ground_energy": rs.energy_at(model[0], g, model[1])}
        out["onset"].append(item)
        print(f"  {name} ({scale:g}): 2s at E0={item['2s']['ground_energy']:.4g} "
              f"(I={item['2s']['bargmann']:.3f}); 1p at E0={item['1p']['ground_energy']:.4g} "
              f"(I={item['1p']['bargmann']:.3f}); 2s in units of scale {item['2s']['ground_energy']/scale:.4f}")

    print("\nBargmann integrals at matched binding, s_max = 500")
    out["bargmann"] = []
    for e in (-0.01, -0.05, -0.5, -2.0, -5.0, -10.0, -20.0):
        y = rs.ground_state(*YUKAWA[:1], e, YUKAWA[1])
        f = rs.ground_state(fermion(500)[0], e, fermion(500)[1])
        out["bargmann"].append({"E": e, "I_Y": y.bargmann, "I_F": f.bargmann})
        print(f"  E={e}: I_Y={y.bargmann:.3f} I_F={f.bargmann:.3f} ratio={f.bargmann/y.bargmann:.3f}")

    print("\nSommerfeld factor of the exchanged pair, E = -0.05, s_max = 200")
    out["sommerfeld"] = []
    for alpha in (0.0, 0.1, 0.3, 0.5):
        cf, cs = sommerfeld(alpha, 1), sommerfeld(alpha, 0)
        f = row(((lambda r: rs.loop(r, lambda s: rs.rho_fermion(s)*cf(s), S_MAX)), np.sqrt(S_MAX)), -0.05)
        s = row(((lambda r: rs.loop(r, lambda t: rs.rho_scalar(t)*cs(t), S_MAX)), np.sqrt(S_MAX)), -0.05)
        out["sommerfeld"].append({"alpha": alpha, "F_over_Y": f["R"]/ref["yukawa"]["R"],
                                  "S_over_Y": s["R"]/ref["yukawa"]["R"]})
        print("  ", out["sommerfeld"][-1])

    print("\nother fermion-pair vertices, E = -0.05")
    out["vertices"] = []
    for s_max in (S_MAX, 2000.0):
        for name, rho in (("scalar or transverse axial, s beta^3", rs.rho_fermion),
                          ("vector, beta (s + 2 m^2)", rs.rho_vector),
                          ("linear chiral, beta (s - 2 m^2)", rs.rho_chiral)):
            f = row(((lambda r: rs.loop(r, rho, s_max)), np.sqrt(s_max)), -0.05)
            out["vertices"].append({"rho": name, "s_max": s_max, "R": f["R"],
                                    "F_over_Y": f["R"]/ref["yukawa"]["R"],
                                    "F_over_minimum": f["R_over_minimum"]})
            print("  ", out["vertices"][-1])

    print("\nphysical scales")
    ry, rf = ref["yukawa"]["R"], ref["fermion"]["R"]
    m_pion = ry*HBARC/R_PION
    # for any cutoff the radius lies between 1/(sqrt(2) kappa) and that of a boson of mass 2 m_f
    span = {e: (1/np.sqrt(-4*e), row(YUKAWA_2M, e)["R"]) for e in (-0.05, -0.5, -2.0)}
    lo, hi = span[-0.05]
    out["physical"] = {
        "pion_calibrated_mass_MeV": m_pion, "fermion_radius_fm": rf*HBARC/m_pion,
        "q1_yukawa_MeV": ref["yukawa"]["q1"]*m_pion, "q1_fermion_MeV": ref["fermion"]["q1"]*m_pion}
    for name, limit in (("charge_radius", R_MUON), ("contact_length", HBARC/CONTACT)):
        scale = HBARC/limit/1e6                      # hbar c / limit in TeV
        out["physical"][name] = {
            "limit_fm": limit, "sqrt_M_E_TeV": scale/2, "coulomb_kappa_TeV": np.sqrt(3)*scale,
            "minimum_mass_any_cutoff_TeV": {str(e): [r*scale for r in pair] for e, pair in span.items()},
            "radius_over_limit_any_cutoff": {f"{m:g} GeV": [lo*scale*1e3/m, hi*scale*1e3/m]
                                             for m in (100, 1e3, 2300, 1e4, 1e5)},
            "pion_calibrated_radius_over_limit": rf*HBARC/m_pion/limit,
            "sbootstrap_mass_TeV": {f"factor {c:.4f}": c*2*KAPPA_LF/1e6*R_PION/limit
                                    for c in (lo/ry, hi/ry, 1.0)},
            "delta_a_mu": (M_MUON*limit/HBARC)**2/3}
    for key, value in out["physical"].items():
        print(f"  {key}: {value}")

    path = Path(__file__).with_name("results")
    path.mkdir(exist_ok=True)
    (path/"matched-binding.json").write_text(json.dumps(out, indent=2, default=float) + "\n")
    print("\nall bounds hold; wrote fermion/results/matched-binding.json")


if __name__ == "__main__":
    main()
