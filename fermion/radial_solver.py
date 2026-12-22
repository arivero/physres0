"""Radial bound states at a prescribed binding energy.

Units hbar = 1.  For an attractive potential V = -g v(r), v >= 0, and reduced mass M,

    -u''/(2M) + L(L+1) u/(2M r^2) - g v(r) u = E u,        u(0) = 0,

is linear in the coupling g once E <= 0 is fixed.  A Galerkin discretisation with
piecewise polynomials gives the symmetric problem A u = g W u with A positive definite.
Its smallest g belongs to the nodeless state, so no scan over energies or couplings
is needed and an excited state cannot be mistaken for the ground state.

Checks against exact solutions (Coulomb, Hulthen) are run by `python3.12 radial_solver.py`.
See fermion/paper.tex, Section "Bound-State Properties".
"""
from dataclasses import dataclass

import numpy as np
from numpy.polynomial import legendre
from scipy.linalg import eigh
from scipy.optimize import brentq


# ---------------------------------------------------------------- potentials

def rho_fermion(s):
    """Fermion loop, scalar coupling (3P0): beta^3 threshold."""
    return (s - 4)**1.5 / (24*np.pi*np.sqrt(s))


def rho_scalar(s):
    """Scalar loop: beta threshold."""
    return np.sqrt((s - 4)/s) / (16*np.pi)


def rho_vector(s):
    """Fermion loop between conserved vector currents (3S1), times s: beta threshold."""
    return np.sqrt((s - 4)/s)*(s + 2) / (24*np.pi)


def rho_chiral(s):
    """Fermion loop, linear coupling to psi-bar P_L psi (3P0 and 1S0): beta threshold."""
    return np.sqrt((s - 4)/s)*(s - 2) / (24*np.pi)


def yukawa(r, m=1.0):
    return np.exp(-m*r)/(4*np.pi*r)


def loop(r, rho, s_max, nodes=400):
    """v(r) = (1/4 pi r) int_4^{s_max} ds/(2 pi) rho(s) exp(-sqrt(s) r), mediator mass 1.

    The substitution sqrt(s) = 2 + Q x^2 makes the integrand smooth at threshold.
    """
    x, w = legendre.leggauss(nodes)
    x, w = (x + 1)/2, w/2
    width = np.sqrt(s_max) - 2
    q = 2 + width*x*x
    weight = 2*q*rho(q*q)*2*width*x*w/(8*np.pi**2)
    return np.exp(-np.outer(r, q)) @ weight / r


# ---------------------------------------------------------------- discretisation

def _basis(degree, points):
    """Values and derivatives at `points` of the Lagrange basis on Lobatto nodes."""
    top = np.zeros(degree + 1)
    top[degree] = 1
    nodes = np.concatenate([[-1.0], np.sort(legendre.legroots(legendre.legder(top)).real), [1.0]])
    vander = legendre.legvander(nodes, degree)
    values = np.linalg.solve(vander.T, legendre.legvander(points, degree).T).T
    slopes = np.array([legendre.legval(points, legendre.legder(row)) if k else 0*points
                       for k, row in enumerate(np.eye(degree + 1))])
    return values, np.linalg.solve(vander.T, slopes).T


class Mesh:
    """Spectral elements on [0, r_max], geometrically graded from 0.05/q_max."""

    def __init__(self, q_max, r_max, degree=14, ratio=1.7):
        edges = [0.0, 0.05/q_max]
        while edges[-1] < r_max:
            edges.append(min(r_max, ratio*edges[-1]))
        x, w = legendre.leggauss(degree + 8)
        values, slopes = _basis(degree, x)
        cells, per = len(edges) - 1, len(x)
        self.phi = np.zeros((cells*per, cells*degree + 1))
        self.dphi = np.zeros_like(self.phi)
        radii, weights = [], []
        for e, (a, b) in enumerate(zip(edges, edges[1:])):
            half = (b - a)/2
            rows, cols = slice(e*per, (e + 1)*per), slice(e*degree, (e + 1)*degree + 1)
            self.phi[rows, cols] += values
            self.dphi[rows, cols] += slopes/half
            radii.append(a + half*(x + 1))
            weights.append(half*w)
        self.r, self.w = np.concatenate(radii), np.concatenate(weights)
        self.stiffness = (self.dphi*self.w[:, None]).T @ self.dphi

    def form(self, f):
        return (self.phi*(self.w*f)[:, None]).T @ self.phi

    def integral(self, f):
        return float(self.w @ f)

    def couplings(self, v, energy, L=0, states=1, M=1.0):
        """The `states` smallest couplings binding a level at `energy`, and their u(r).

        The exterior solution is imposed at r_max through u'/u = -kappa, or u'/u = -L/r
        at zero energy, so the box does not truncate the tail.
        """
        kappa = np.sqrt(-2*M*energy)
        a = self.stiffness + self.form(kappa**2 + L*(L + 1)/self.r**2)
        a[-1, -1] += kappa if kappa > 0 else L/self.r[-1]
        b = self.form(2*M*v)
        n = len(a) - 1
        inverse, vectors = eigh(b[1:, 1:], a[1:, 1:], subset_by_index=[n - states, n - 1])
        u = self.phi[:, 1:] @ vectors[:, ::-1]
        return 1/inverse[::-1], u


@dataclass
class State:
    """Ground state at a prescribed energy.  Lengths in 1/m, energies in m^2/M with M = m = 1."""
    energy: float
    g: float
    radius: float            # rms relative separation
    q1: float                # momentum where the form factor has dropped by 1 per cent
    bargmann: float          # I = 2M int r |V| dr
    tail: float              # A^2/(2 kappa), A = lim u exp(kappa r) for normalised u
    nodes: int
    mesh: Mesh
    u: np.ndarray

    @property
    def kappa(self):
        return np.sqrt(-2*self.energy)

    def form_factor(self, q):
        return self.mesh.integral(self.u**2*np.sinc(q*self.mesh.r/np.pi))


def ground_state(potential, energy, q_max=4.0):
    """`potential` maps radii to v(r) >= 0; `q_max` is the largest exchanged mass in it."""
    kappa = np.sqrt(-2*energy)
    mesh = Mesh(max(q_max, kappa, 4.0), 45/kappa + 10)
    v = potential(mesh.r)
    g, u = mesh.couplings(v, energy)
    u = u[:, 0]/np.sqrt(mesh.integral(u[:, 0]**2))
    u *= np.sign(u[np.argmax(abs(u))])
    seen = u[abs(u) > 1e-8*abs(u).max()]
    # u exp(kappa r) is constant once V is negligible; r = 20 is far outside exp(-r) here.
    far = np.argmin(abs(mesh.r - min(max(20.0, 5/kappa), 15/kappa + 5)))
    state = State(energy, float(g[0]), np.sqrt(mesh.integral(u**2*mesh.r**2)), 0.0,
                  2*float(g[0])*mesh.integral(mesh.r*v),
                  (u[far]*np.exp(kappa*mesh.r[far]))**2/(2*kappa),
                  int(np.sum(np.diff(np.sign(seen)) != 0)), mesh, u)
    state.q1 = brentq(lambda q: state.form_factor(q) - 0.99, 1e-6, 100.0)
    return state


def energy_at(potential, g, q_max=4.0, L=0):
    """Ground-state energy at coupling g."""
    def miss(x):
        energy = -np.exp(x)
        kappa = np.sqrt(-2*energy)
        mesh = Mesh(max(q_max, kappa, 4.0), 45/kappa + 10)
        return mesh.couplings(potential(mesh.r), energy, L)[0][0] - g
    return -np.exp(brentq(miss, np.log(1e-4), np.log(1e8), xtol=1e-11))


def onset(potential, L, n, q_max=4.0):
    """Coupling at which the n-th state (n = 1, 2, ...) of partial wave L appears at zero energy."""
    mesh = Mesh(max(q_max, 4.0), 400.0)
    return mesh.couplings(potential(mesh.r), 0.0, L, states=n)[0][n - 1], mesh


def self_test():
    mesh = Mesh(1.0, 60.0)
    g, u = mesh.couplings(1/mesh.r, -0.5)
    size = np.sqrt(mesh.integral(u[:, 0]**2*mesh.r**2)/mesh.integral(u[:, 0]**2))
    errors = {"Coulomb 1s coupling": g[0] - 1, "Coulomb 1s radius": size - np.sqrt(3),
              "Coulomb 2p coupling": mesh.couplings(1/mesh.r, -0.125, L=1)[0][0] - 1}
    mesh = Mesh(4.0, 200.0)
    hulthen = np.exp(-mesh.r)/-np.expm1(-mesh.r)
    errors["Hulthen coupling"] = (mesh.couplings(hulthen, -0.05)[0][0]
                                  - (2*np.sqrt(0.1) + 1)/2)
    for name, error in errors.items():
        print(f"  {name}: error {error:.1e}")
        if abs(error) > 1e-9:
            raise ArithmeticError(name)
    return {name: float(error) for name, error in errors.items()}


if __name__ == "__main__":
    self_test()
