#!/usr/bin/env python3
"""Checks for the indefinite Gaussian: signature phase, regulator bounds, oscillator phase.

Note: research/workspace/notes/theorems/2026-12-22-claim1-indefinite-gaussian-signature-phase.md
Needs NumPy only. Exits with status 1 if a check fails.
"""
import math
import sys

import numpy as np

HBAR = 0.9
rng = np.random.default_rng(20261222)
failures = []


def check(name, ok, detail):
    print(f"{'PASS' if ok else 'FAIL'}  {name}: {detail}")
    if not ok:
        failures.append(name)


def eig(H, j):
    lam, Q = np.linalg.eigh(H)
    return lam, Q.T @ j


def I0(H, j, phase=True):
    """Formula (5). phase=False keeps the determinant and the source only."""
    lam, q = eig(H, j)
    sig = np.sign(lam).sum() if phase else 0.0
    return np.exp(1j * np.pi * sig / 4 - 1j * np.sum(q * q / lam) / (2 * HBAR)) / np.sqrt(
        np.prod(np.abs(lam)))


def Irho(H, j, rho):
    """Formula (4), one principal square root per eigenvalue."""
    lam, q = eig(H, j)
    a = rho - 1j * lam
    return np.prod(1 / np.sqrt(a)) * np.exp(-np.sum(q * q / a) / (2 * HBAR))


def W(H, j, rho):
    """Formula (7)."""
    lam, q = eig(H, j)
    return np.exp(-1j * np.sum(q * q / (lam + 1j * rho)) / (2 * HBAR))


def random_symmetric(n):
    Q, _ = np.linalg.qr(rng.normal(size=(n, n)))
    lam = rng.uniform(0.4, 3.0, size=n) * rng.choice([-1, 1], size=n)
    return Q @ np.diag(lam) @ Q.T


# 1. Schur elimination (6) with the phase, and the bounds (1), (8).
tested = 0
worst6 = worst1 = worst8 = 0.0
dropped_wrong = dropped_total = 0
for n in range(2, 9):
    for _ in range(40):
        H, j = random_symmetric(n), rng.normal(size=n)
        p = n // 2
        A, B, D = H[:p, :p], H[:p, p:], H[p:, p:]
        if np.abs(np.linalg.eigvalsh(A)).min() < 0.05:
            continue
        S = D - B.T @ np.linalg.solve(A, B)
        u, v = j[:p], j[p:]
        w = v - B.T @ np.linalg.solve(A, u)
        exact = I0(H, j)
        worst6 = max(worst6, abs(I0(A, u) * I0(S, w) / exact - 1))
        # Negative test: determinant-only factors against the integral.
        sig = np.sign(np.linalg.eigvalsh(H)).sum()
        if sig % 8 != 0:
            dropped_total += 1
            bare = I0(A, u, phase=False) * I0(S, w, phase=False)
            dropped_wrong += abs(bare / exact - 1) > 0.5
        lam = np.linalg.eigvalsh(H)
        r = np.linalg.norm(np.linalg.solve(H, j)) ** 2
        for rho in (1e-5, 3e-3, 0.2, 5.0):
            b1 = rho * r / (2 * HBAR)
            worst1 = max(worst1, abs(W(H, j, rho) - W(H, j, 0)) / b1)
            b8 = rho / 2 * (np.sum(1 / np.abs(lam)) + r / HBAR)
            worst8 = max(worst8, abs(Irho(H, j, rho) / exact - 1) / b8)
        tested += 1
check("Schur elimination with phase (6)", worst6 < 1e-10, f"{tested} matrices, max rel. error {worst6:.2e}")
check("normalized bound (1)", worst1 <= 1 + 1e-7, f"max ratio {worst1:.6f}")
check("amplitude bound (8)", worst8 <= 1 + 1e-7, f"max ratio {worst8:.6f}")
check("negative test, signature factor dropped", dropped_total > 0 and dropped_wrong == dropped_total,
      f"determinant-only product misses the integral in {dropped_wrong}/{dropped_total} cases")

# 2. Formula (4) against direct two-dimensional quadrature (trapezoid on a Gaussian-damped grid).
H = np.array([[2.0, 1.0], [1.0, -3.0]])
j = np.array([0.7, -0.4])
rho = 0.8
grid = np.linspace(-9, 9, 1201)
h = grid[1] - grid[0]
X, Y = np.meshgrid(grid, grid)
action = 0.5 * (H[0, 0] * X * X + 2 * H[0, 1] * X * Y + H[1, 1] * Y * Y) + j[0] * X + j[1] * Y
quad = np.exp((1j * action - 0.5 * rho * (X * X + Y * Y)) / HBAR).sum() * h * h / (2 * np.pi * HBAR)
err = abs(quad - Irho(H, j, rho))
check("formula (4) against quadrature", err < 1e-8, f"abs. error {err:.2e}")

# 3. The family (11) as a regression.
zeta6 = math.pi ** 6 / 945
s_inf = 2 - 7 * math.pi ** 4 / 720
J = 1.3
ok_exact = ok_sig = ok_norm = ok_bound = True
worst2 = 0.0
logs = []
for N in (1, 2, 3, 4, 7, 8, 16, 31, 32, 64):
    k = np.arange(1, N + 1, dtype=float)
    d = (-1.0) ** (k + 1) * k * k
    H = np.diag(np.concatenate(([2.0], d)))
    H[0, 1:] = H[1:, 0] = 1 / k
    src = np.zeros(N + 1)
    src[0] = J
    sN = 2 - np.sum((-1.0) ** (k + 1) / k ** 4)
    x = np.linalg.solve(H, src)
    ok_exact &= bool(abs(src @ x - J * J / sN) < 1e-10
                     and abs(x @ x - J * J * (1 + np.sum(k ** -6)) / sN ** 2) < 1e-10
                     and 1 <= sN <= 17 / 16 and abs(sN - s_inf) <= (N + 1) ** -4)
    lam = np.linalg.eigvalsh(H)
    ok_sig &= int(np.sign(lam).sum()) == 1 + N % 2
    logdet = np.linalg.slogdet(H)[1]
    ok_exact &= bool(abs(logdet - 2 * math.lgamma(N + 1) - math.log(sN)) < 1e-8)
    logs.append(-0.5 * logdet)
    ok_norm &= bool(np.abs(lam).min() >= 1 / (2 + zeta6))
    target = np.exp(-1j * J * J / (2 * HBAR * s_inf))
    for rho in (0.0, 1e-4, 0.05, 2.0):
        bound = J * J / (2 * HBAR) * (rho * (1 + zeta6) + (N + 1) ** -4)
        ratio = abs(W(H, src, rho) - target) / bound
        worst2 = max(worst2, ratio)
    ok_bound &= bool(worst2 <= 1 + 1e-6)
check("family (11) block inverse and determinant (12)", ok_exact, "N = 1 ... 64")
check("family (11) signature alternates", ok_sig, "sig H_N = 1 + (N mod 2)")
check("family (11) normalization vanishes", all(a > b for a, b in zip(logs, logs[1:])) and logs[-1] < -200,
      f"log|I_0| at N=64 is {logs[-1]:.1f}")
check("family (11) inverse uniformly bounded", ok_norm, "min |eigenvalue| >= 1/(2+zeta(6))")
check("family (11) joint bound (2)", ok_bound, f"max ratio {worst2:.6f}")


# 4. Harmonic oscillator (13), with m = omega = 1.
def pref(t, maslov=True):
    index = math.floor(t / math.pi) if maslov else 0
    return np.exp(-1j * math.pi / 4 - 1j * math.pi * index / 2) / math.sqrt(
        2 * math.pi * HBAR * abs(math.sin(t)))


def composed(s, t, x, y, maslov):
    """Intermediate integral of K_t(x,z) K_s(z,y), done with formula (5)."""
    Hz = 1 / math.tan(s) + 1 / math.tan(t)
    jz = -(x / math.sin(t) + y / math.sin(s))
    outer = np.exp(1j * (x * x / math.tan(t) + y * y / math.tan(s)) / (2 * HBAR))
    integral = math.sqrt(2 * math.pi * HBAR) * I0(np.array([[Hz]]), np.array([jz]))
    return pref(t, maslov) * pref(s, maslov) * outer * integral


def kernel(t, x, y, maslov=True):
    return pref(t, maslov) * np.exp(
        1j * ((x * x + y * y) * math.cos(t) - 2 * x * y) / (2 * HBAR * math.sin(t)))


pairs = ((0.4, 0.7), (2.0, 2.0), (3.6, 0.7), (4.0, 4.0), (5.0, 5.0), (2.5, 2.9), (-1.0, 3.0))
worst13 = max(abs(composed(s, t, 0.3, -0.8, True) / kernel(s + t, 0.3, -0.8) - 1) for s, t in pairs)
check("oscillator composition (13)", worst13 < 1e-10, f"crosses pi, max rel. error {worst13:.2e}")

# Without the Maslov index the composition holds below pi and fails across it.
below = abs(composed(0.4, 0.7, 0.3, -0.8, False) / kernel(1.1, 0.3, -0.8, False) - 1)
across = abs(composed(2.0, 2.0, 0.3, -0.8, False) / kernel(4.0, 0.3, -0.8, False) - 1)
check("negative test, Maslov index dropped", below < 1e-10 and across > 0.5,
      f"error {below:.2e} below pi, {across:.3f} across pi")

# The branch, fixed independently: K_t applied to the first two eigenstates, by quadrature.
z = np.linspace(-12, 12, 6001)
dz = z[1] - z[0]
worstU = 0.0
for t in (0.7, 2.5, 3.6, 5.5, 7.0, 10.0):
    for level, psi in ((0, lambda u: np.exp(-u * u / (2 * HBAR))),
                       (1, lambda u: u * np.exp(-u * u / (2 * HBAR)))):
        x0 = 0.6
        value = np.sum(kernel(t, x0, z) * psi(z)) * dz
        worstU = max(worstU, abs(value - np.exp(-1j * (level + 0.5) * t) * psi(x0)))
check("oscillator branch against eigenstates", worstU < 1e-9, f"max abs. error {worstU:.2e}")

if failures:
    print("FAILED:", ", ".join(failures))
    sys.exit(1)
print("all checks passed")
