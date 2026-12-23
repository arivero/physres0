#!/usr/bin/env python3
"""Checks for notes/theorems/2026-12-23-claim1-mergers-with-many-slices.md (numpy, scipy; under one minute, no random input)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar
from scipy.special import airy, gamma, jv

PI = np.pi
V = lambda x: -0.5 / np.cosh(x) ** 2
dV = lambda x: np.tanh(x) / np.cosh(x) ** 2
d2V = lambda x: (1 - 3 * np.tanh(x) ** 2) / np.cosh(x) ** 2


def polygon(v, n, t, f=dV, g=d2V):
    """End point, its derivative, final momentum and its derivative; m = 1, a = 0."""
    h, x, dx = t / n, 0.0 * v, 0.0 * v
    p, dp = v - 0.5 * h * f(x), 1.0 - 0.5 * h * g(x) * dx
    for j in range(n):
        x, dx = x + h * p, dx + h * dp
        w = h if j < n - 1 else 0.5 * h
        p, dp = p - w * f(x), dp - w * g(x) * dx
    return x, dx, p, dp


def curve(v, t):
    w = np.sqrt(1 - v * v + 0j)
    return np.arcsinh((v * np.sin(w * t) / w).real)


def step(q):
    q = np.clip(q, 1e-9, 1 - 1e-9)
    return 1 / (1 + np.exp(np.clip(1 / q - 1 / (1 - q), -700, 700)))


def propagate(n, t, eps, window, length=14.0):
    """N slices applied to a point source at 0 whose momenta pass a smooth window."""
    size = 1
    while size < 1.9 * length / (PI * eps):
        size *= 2
    dx = length / size
    x = (np.arange(size) - size // 2) * dx
    k = 2 * PI * np.fft.fftfreq(size, dx)
    p, shift, h = eps * k, np.exp(1j * k * (size // 2) * dx), t / n
    free, kick = np.exp(-1j * h * p * p / (2 * eps)), np.exp(-1j * h * V(x) / eps)
    psi = window(p) / np.sqrt(2 * PI * eps) + 0j
    for j in range(n):
        psi = psi * free
        if j < n - 1:
            psi = np.fft.fft(np.fft.ifft(psi * np.conj(shift)) * kick) * shift
    at = lambda b: np.sum(psi * np.exp(1j * p * b / eps)) * (2 * PI * eps / length) / np.sqrt(2 * PI * eps)
    return at, x, np.fft.ifft(psi * np.conj(shift)) * size * (2 * PI * eps / length) / np.sqrt(2 * PI * eps)


def bessel_form(tau):
    if tau == 0:
        return gamma(0.25) / np.sqrt(2)
    z = tau * tau / 8
    return PI / 2 * np.sqrt(abs(tau)) * (np.exp(1j * PI / 8) * jv(-0.25, z) + np.sign(tau) * np.exp(-1j * PI / 8) * jv(0.25, z))


wide = lambda p: step((1.35 - np.abs(p)) / 0.4)
one_side = lambda p: step((p - 0.15) / 0.12) * step((0.97 - p) / 0.06)

# formula (5) and second-order convergence of the end point and its derivative
for v0 in (0.3, 0.8, 1.2):
    sol = solve_ivp(lambda s, y: [y[1], -dV(y[0])], (0, 4), [0, v0], rtol=1e-11, atol=1e-12)
    assert abs(sol.y[0, -1] - curve(v0, 4.0)) < 1e-8
    err = [abs(polygon(np.float64(v0), n, 4.0)[0] - curve(v0, 4.0)) * n * n for n in (200, 400)]
    assert abs(err[0] / err[1] - 1) < 0.01

# the example at T = pi: three polygons for every N, one path of the curve
for n in (2, 3, 4, 8, 64, 512):
    h = PI / n
    th = 2 * np.arcsin(h / 2)
    slope = polygon(np.float64(0), n, PI)[1]
    assert abs(slope - h * np.sin(n * th) / np.sin(th)) < 1e-9 and slope < 0
    grid = np.linspace(-4, 4, 160001) + 1.3e-6
    assert np.count_nonzero(np.diff(np.sign(polygon(grid, n, PI)[0]))) == 3
root = brentq(lambda u: polygon(np.float64(u), 512, PI)[0], 1e-4, 0.1)
assert abs(root * 512 * np.sqrt(12) / PI - 1) < 1e-3
weight = 1 / abs(polygon(np.float64(0), 512, PI)[1]) + 2 / abs(polygon(np.float64(root), 512, PI)[1])
assert abs(weight * PI ** 3 / (48 * 512 ** 2) - 1) < 1e-3

# cusp: propagator against (4)
print("cusp, T = pi, eps^(3/4)|K_N(0,0)|: eps, N, tau, propagator, formula")
for eps in (1e-3, 1e-4):
    for n in (8, 16, 32, 128):
        _, dx, _, dp = polygon(np.array([0.0, 1e-3, -1e-3]), n, PI)
        q = (dx[1] - 2 * dx[0] + dx[2]) / 1e-6 / (6 * dp[0] ** 3)
        tau = -np.sign(q) * dx[0] / (dp[0] * np.sqrt(abs(q) * eps))
        num = abs(propagate(n, PI, eps, wide)[0](0.0)) * eps ** 0.75
        form = abs(dp[0]) ** -0.5 * abs(q) ** -0.25 / (2 * PI) * abs(bessel_form(tau))
        print(f"  {eps:.0e} {n:4d} {tau:8.4f} {num:.5f} {form:.5f}")
        assert abs(num - form) < 0.12 * eps ** 0.25
print("  refinement first:", round(gamma(0.25) / (2 * PI) ** 1.25, 5))

# fold at T = 4: propagator against (3) at the merger of the curve
T = 4.0
r = minimize_scalar(lambda v: float(curve(v, T)), bounds=(0.2, 0.95), method="bounded", options={"xatol": 1e-12})
print(f"fold, T = 4: v_c = {r.x:.5f}, b_c = {r.fun:.6f}; eps, N, N^2(b_N - b_c), zeta, propagator, formula")
for eps in (1e-4, 1e-5):
    for n in (16, 32, 64, 128):
        slope = lambda u: polygon(np.float64(u), n, T)[1]
        vn = brentq(slope, 0.2, 0.95, xtol=1e-13)
        bn, _, _, dp = polygon(np.float64(vn), n, T)
        dd = (slope(vn + 1e-4) - slope(vn - 1e-4)) / 2e-4
        zeta = -np.sign(dd) * (2 * dp ** 2 / abs(dd)) ** (1 / 3) * (r.fun - bn) / eps ** (2 / 3)
        num = abs(propagate(n, T, eps, one_side)[0](r.fun)) * eps ** (2 / 3)
        form = (2 * abs(dp) ** 0.5 / abs(dd)) ** (1 / 3) * abs(airy(zeta)[0])
        print(f"  {eps:.0e} {n:4d} {(bn - r.fun) * n * n:9.5f} {zeta:8.4f} {num:.5f} {form:.5f}")
        assert abs(num - form) < 0.12 * eps ** (1 / 3)

# average over the end point: squared amplitude against the density in v
phi = lambda b: np.exp(-4 * (b - 0.2) ** 2)
grid = np.linspace(-1.5, 1.5, 60001)
for n in (4, 16):
    _, x, psi = propagate(n, PI, 1e-3, wide)
    left = 2 * PI * 1e-3 * np.sum(phi(x) * np.abs(psi) ** 2) * (x[1] - x[0])
    right = np.sum(phi(polygon(grid, n, PI)[0]) * wide(grid) ** 2) * (grid[1] - grid[0])
    assert abs(left / right - 1) < 1e-3

# linear attraction and quartic well
for n in (4, 9):
    lin = polygon(np.float64(0.7), n, PI, lambda x: x, lambda x: 1.0)
    th = 2 * np.arcsin(PI / n / 2)
    assert abs(lin[1] - PI / n * np.sin(n * th) / np.sin(th)) < 1e-12
with np.errstate(all="ignore"):  # only the sign of the end point is used
    for n in range(1, 6):
        assert np.sign(polygon(np.float64(100.0 * n), n, 1.0, lambda x: x ** 3, lambda x: 3 * x * x)[0]) == (-1) ** (n - 1)
print("all checks passed")
