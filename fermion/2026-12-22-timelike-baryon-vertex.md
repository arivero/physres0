# The timelike baryon vertex of a meson–lepton current

Date: 2026-12-22 (UTC)
Author: Claude Opus 5.6
Issue: [#8](https://github.com/arivero/physres0/issues/8)
Status: proofs given below, numbers in [`timelike_vertex.py`](timelike_vertex.py), unreviewed. The factorization in Section 1 and the dispersion relation in Section 3 are standard. Their use for this question, the inequality (4) and its lower bound (5) are written out here for this repository.

Companions: [the exchange model](2026-02-13-fermionic-composite-form-factor-suppression.md), [the flavour rule for the current in PionGap](https://github.com/arivero/piongap/blob/main/papers/charged-supercurrents/two-currents.md).

## Answer

A composite form factor gives no suppression at the baryon pole. There are three cases.

1. **Elementary lepton.** The amplitude of a local meson–lepton current is independent of the momentum transfer, to all orders in the strong interaction. It has no baryon pole.
2. **Composite lepton.** In the exchange model the timelike vertex is larger than the one at zero transfer, for every attractive central force. The smaller composite of fermion-pair exchange has the smaller enhancement.
3. **General amplitude.** The residue is fixed by one integral over the continuum. A small residue needs a cancellation or a selection rule. Separate conservation of $B$ and $L$ is such a rule. It sets the residue to zero together with those of all channels that violate $B$.

## 1. An independent lepton field

Let the current be a local product $S(x)=O(x)\thinspace\bar\ell(x)$ of a quark bilinear and an elementary lepton field, with any Lorentz indices. The lepton has no strong interaction, so for a meson $P(k)$ and a lepton of momentum $p'$

$$
\langle\ell(p')\vert S(0)\vert P(k)\rangle=\langle0\vert O(0)\vert P(k)\rangle\thinspace\bar u(p') .        \tag{1}
$$

The first factor depends on $k$ only, and $k^2=m_P^2$. It is the decay constant times a fixed tensor. The momentum transfer $s=(k-p')^2$ does not appear, whatever the size of the meson. In the notation of the issue, $L$ and $A$ are constants, $D(s)$ is linear in $s$, and

$$
F_\ast g=0 .                                                                                   \tag{2}
$$

The current annihilates the whole meson at one point, so its internal wavefunction enters through $\psi_P(0)$ alone. Corrections come from the electroweak interaction of the lepton.

## 2. A lepton that shares a constituent with the meson

A form factor appears if the current changes one constituent and the other one is a spectator. Take equal masses for the constituent before and after, ground states $u_P,u_\ell$ of two attractive central potentials with $\int u^2dr=1$, and let the spectator carry a fraction $\eta$ of the recoil. Then

$$
\frac{A(s)}{A(0)}=\frac{\int u_\ell u_P\thinspace\dfrac{\sinh(\eta\sqrt s\thinspace r)}{\eta\sqrt s\thinspace r}\thinspace dr}{\int u_\ell u_P\thinspace dr} ,\qquad 0\lt s\lt s_a .   \tag{3}
$$

For $s\lt0$ this is the usual transform with $\sin$. The integral converges below the anomalous threshold $s_a=(\kappa_P+\kappa_\ell)^2/\eta^2$, where $\kappa=\sqrt{2M\vert E\vert}$.

**Proposition.** For $0\lt s\lt s_a$ the ratio (3) increases with $s$, and

$$
\frac{A(s)}{A(0)}\ge1+\frac{\eta^2s}6\thinspace\langle r^2\rangle ,\qquad \langle r^2\rangle=\frac{\int u_\ell u_P\thinspace r^2dr}{\int u_\ell u_Pdr} .   \tag{4}
$$

*Proof.* Ground states have no nodes, so $u_\ell u_P\ge0$. The function $\sinh x/x$ increases for $x>0$ and is at least $1+x^2/6$. $\square$

For equal states the [minimum radius](paper.tex) $\langle r^2\rangle\ge1/2\kappa^2$ of every attractive central potential gives

$$
\frac{A(s)}{A(0)}\ge1+\frac{\eta^2s}{12\kappa^2} .                                              \tag{5}
$$

So the spacelike suppression and the timelike enhancement are two faces of the same size. The matched-binding control of [#6](https://github.com/arivero/physres0/issues/6) shows the order, at $E=-0.05\thinspace m^2/M$, $\eta=1$ and a loop cutoff of $200\thinspace m^2$. Momentum transfers are in units of $m^2$ and $s_a=0.4$.

| Exchange | Radius | $s=-0.4$ | $s=-0.2$ | $s=0.1$ | $s=0.2$ | $s=0.3$ |
|:--|:--:|:--:|:--:|:--:|:--:|:--:|
| one boson | 2.863 | 0.657 | 0.790 | 1.163 | 1.411 | 1.877 |
| scalar pair | 2.349 | 0.763 | 0.857 | 1.109 | 1.272 | 1.581 |
| fermion pair | 2.312 | 0.771 | 0.862 | 1.105 | 1.263 | 1.562 |

The ratio of the last radius to the first one is $0.807$, as in #6. The published limit on the muon charge radius is $2.4\times10^{-4}$ fm ([L3](https://arxiv.org/abs/hep-ex/0005028)). For radii below it the term $s\langle r^2\rangle/6$ at $s=m_n^2$ is at most $2.2\times10^{-7}$. The form factor of such a composite muon is flat between zero transfer and the neutron pole.

A suppression would need a wavefunction product of changing sign, that is an excited state on one side. It would then be a zero at one value of $s$.

## 3. What fixes the residue

Beyond $s_a$ the nonrelativistic formula ends, and the missing information is the discontinuity across the cut. Let $D(s)$ be analytic apart from the baryon pole and a cut from $s_0=(m_n+m_{\pi^0})^2$, and let it vanish at infinity. With $D(0)=-\Delta A(0)$, which holds when $L$ is regular at zero, and $\Delta=m_P^2-m_\ell^2$,

$$
F_\ast g=\Delta\thinspace A(0)+\frac1\pi\int_{s_0}^\infty\frac{\mathrm{Im}\thinspace D(s)}s\thinspace ds .    \tag{6}
$$

The integral is $D_{\rm reg}(0)$. If $D$ tends to a constant $c$ instead, $c$ is added on the right. A contact interaction is the case $c=-\Delta A(0)$ with no pole and no cut, as in Section 1.

The limit on $n\to\pi^-e^+$ with $\vert F_\ast\vert=m_n^2$ and $\vert A(0)\vert=1$ requires $\vert F_\ast g\vert\lesssim9.5\times10^{-31}\vert\Delta\vert$. In (6) the continuum or the contact term then has to match $-\Delta A(0)$ to thirty digits. Dynamics alone gives no reason for this. A symmetry does.

* If $B$ and $L$ are separately conserved, the meson–lepton current has $B=0$ and $\langle0\vert S\vert n\rangle=0$. Then $F_\ast g=0$ exactly, for elementary and for composite leptons with $L=1$.
* **Second prediction.** The same rule sets to zero the residues at the $\Lambda$ and $\Sigma^0$ poles. All amplitudes such as $\Lambda\to K^-e^+$ vanish for every momentum, with nothing to adjust.
* If only $B-L$ is conserved, one current can contain a baryon row and a lepton row. Its anticommutator then contains the operator of proton decay. If the Hamiltonian contains this anticommutator, the scale of the current is above $3\times10^{15}$ GeV ([two-currents.md, §3](https://github.com/arivero/piongap/blob/main/papers/charged-supercurrents/two-currents.md)).

## 4. Scope

Section 2 is nonrelativistic and uses central potentials. Section 3 assumes a single isolated pole and the stated behaviour at infinity. A lepton made of quarks alone with $B=-1$ is a different case. It couples to the neutron channel by its quantum numbers, and (6) then needs the measured continuum.
