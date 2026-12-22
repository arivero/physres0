#!/usr/bin/env python3
"""Checks for notes/theorems/2026-12-22-claim1-weights-at-a-merger.md (mpmath, numpy; a few seconds)."""
import mpmath as mp
import numpy as np

mp.mp.dps = 20
rng = np.random.default_rng(7)

# 1. amplitude weight, its modulus and its squared phase, for random symmetric Hessians
for n in range(1, 6):
    for _ in range(40):
        m = rng.normal(size=(n, n))
        lam = np.linalg.eigvalsh(m + m.T)
        a = np.prod([complex(0, -x) ** -0.5 for x in lam])
        det, neg = np.prod(lam), int((lam < 0).sum())
        assert abs(a - np.exp(1j * np.pi * np.sign(lam).sum() / 4) / np.sqrt(abs(det))) < 1e-9 * abs(a)
        assert abs(abs(a) ** 2 * abs(det) - 1) < 1e-9
        assert abs(1j ** (-n) * a ** 2 / abs(a) ** 2 - (-1) ** neg) < 1e-9

# 2. one refinement multiplies the weights by 1/|k|, sgn k and (-ik)^(-1/2)
for _ in range(60):
    m = rng.normal(size=(3, 3))
    h, c, k = m + m.T, rng.normal(size=3), rng.normal() * 3
    big = np.block([[h + k * np.outer(c, c), -k * c[:, None]], [-k * c[None, :], np.array([[k]])]])
    lam, new = np.linalg.eigvalsh(h), np.linalg.eigvalsh(big)
    weight = lambda v: np.prod([complex(0, -x) ** -0.5 for x in v])
    assert abs(weight(new) / weight(lam) - complex(0, -k) ** -0.5) < 1e-8 * abs(k) ** -0.5
    assert abs(np.prod(new) / np.prod(lam) - k) < 1e-8 * abs(k)

# 3. closed form (4) against the integral on a rotated contour
def by_contour(tau):
    w = mp.e ** (1j * mp.pi / 8)
    f = lambda u: w * mp.e ** (1j * ((w * u) ** 4 / 4 - tau * (w * u) ** 2 / 2))
    return mp.quad(f, [-9, -4, -2, 0, 2, 4, 9])


def closed(tau):
    if tau == 0:
        return mp.gamma(mp.mpf(1) / 4) / mp.sqrt(2) * mp.e ** (1j * mp.pi / 8)
    z = mp.mpf(tau) ** 2 / 8
    return (mp.pi / 2 * mp.sqrt(abs(tau)) * mp.e ** (-1j * z)
            * (mp.e ** (1j * mp.pi / 8) * mp.besselj(-0.25, z) + mp.sign(tau) * mp.e ** (-1j * mp.pi / 8) * mp.besselj(0.25, z)))


for tau in (-5, -2, -0.5, 0, 0.5, 2, 5):
    assert abs(by_contour(tau) - closed(tau)) < 1e-10, tau

# 4. critical-point sums at large |tau| and the average (2)
for tau in (-60, 60):
    p = closed(tau) / mp.sqrt(2 * mp.pi)
    e = lambda x: mp.e ** (1j * mp.mpf(x))
    s = (abs(tau) ** -0.5 * e(mp.pi / 4) if tau < 0
         else tau ** -0.5 * (e(-mp.pi / 4) + mp.sqrt(2) * e(mp.pi / 4 - mp.mpf(tau) ** 2 / 4)))
    assert abs(p - s) < 2 * abs(tau) ** -2.5
phases = np.exp(1j * np.linspace(0, 2 * np.pi, 400, endpoint=False))
mean = np.mean(abs(np.exp(-1j * np.pi / 4) + np.sqrt(2) * np.exp(1j * np.pi / 4) * phases) ** 2)
assert abs(mean - 3) < 1e-12

# 5. regulated delta and degree
rho = lambda f, eta: mp.e ** (-(f / eta) ** 2 / 2) / (eta * mp.sqrt(2 * mp.pi))
for t in (-1, 0, 1):
    for eta in (0.1, 0.4):
        deg = mp.quad(lambda x: rho(x ** 3 - t * x, eta) * (3 * x ** 2 - t), [-4, -2, -1.2, -0.6, 0, 0.6, 1.2, 2, 4])
        assert abs(deg - 1) < 1e-8
value = [mp.quad(lambda x: rho(x ** 3, eta), [-3, -1, 0, 1, 3]) for eta in (0.01, 0.08)]
assert abs(mp.log(value[0] / value[1]) / mp.log(mp.mpf(1) / 8) + mp.mpf(2) / 3) < 1e-6
print("weights, refinement, closed form, critical sums, average 3/t and regulated degree: all checks pass")
