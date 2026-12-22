# Fermionic Composite Form Factor Suppression

Date: 2026-02-13 (US). Revised 2026-12-22.
Depends on:
- `research/workspace/notes/theorems/2026-02-11-theme2-fermionic-mediation-contact-crosscheck.md`

## Revision of 2026-12-22

At equal reduced mass $M$, binding energy $E$ and mediator mass, fermion-pair exchange
gives a smaller composite than scalar-pair exchange, and both give a smaller one than a
single boson, for every spectral cutoff common to the two loops. The factor is modest. At
$\vert E\vert=0.05\thinspace m_f^2/M$ the radius is 0.81 times the Yukawa radius for a cutoff of
$200\thinspace m_f^2$, and between 0.78 and 0.90 times for any cutoff.

The factor of about 6 derived in February from this note's argument used a
one-exponential trial function, which misplaces the ground state of the loop
potential. Sections IV and V are rewritten with the exact results. The parity rule
at the end of Section II and the sign and factor of $\mathrm{Im}\thinspace\Pi_F$ in
Section III are corrected. Proofs and numbers are in Section 6 of
[`paper.tex`](paper.tex) and in [`matched_binding.py`](matched_binding.py).

## Motivation

SUSY-like pairing between a composite boson (e.g. pion, $\bar{q}q$)
and a fermion (e.g. muon) predicts, by compositeness transfer, that
the fermion is also composite.  Yet the muon is structureless in all
scattering experiments.

**Thesis**: among the exchanges compared, at equal mediator mass, the fermion pair has the
shortest range. It gives the smallest composite for a given binding energy, so the
absence of visible structure becomes a statement about the binding scale.

## I. The Angular-Momentum Argument (Qualitative)

### Bosonic exchange (spin-0 or spin-1 mediator)

The standard virtual-exchange argument:

1. A virtual boson of mass $m$ is emitted, violating energy conservation
   by $\Delta E \sim mc^2$.
2. Energy-time uncertainty: $\Delta E \cdot \Delta t \gtrsim \hbar$
   gives $\Delta t \sim \hbar/(mc^2)$.
3. The virtual particle propagates distance $R \sim c\Delta t = \hbar/(mc)$.
4. Since both $E$ and $t$ are **unbounded** variables, the only constraint
   on the range is the mass of the mediator.
5. Result: **Yukawa range** $R \sim 1/m$.

### Fermionic exchange (spin-1/2 mediator)

A fermion carries half-integer angular momentum.  The relevant
uncertainty relation involves action (angular momentum) and angle:

$$\Delta J \cdot \Delta\varphi \gtrsim \hbar$$

Key difference: **the angle $\varphi$ is compact**, $0\le\varphi\lt 2\pi$,
so $\Delta\varphi$ is bounded.  Consequences:

1. **Single-fermion exchange between scalar sources is forbidden.**
   A scalar source has $J = 0$.  Emitting a spin-1/2 particle would
   require $\Delta J = 1/2$ at the vertex, but no orbital quantum number
   $\ell$ can compensate (you cannot get $j_{\text{total}} = 0$ from
   spin-1/2 alone).  This is the selection rule proved in Theme 2.

2. **Fermion-pair exchange is required** (one-loop, minimum).  The pair
   has mass threshold $2m_f$, immediately halving the range compared to
   a single boson of the same mass.

3. **The pair's spin structure adds an angular-momentum cost** that
   further suppresses the long-distance tail.  At threshold the $\not{k}$
   term of the Dirac trace equals $-m_f^2$ and cancels the mass term, which
   forces the spectral weight to zero faster than for scalar pairs.

### The action-angle distinction

| Exchange type | Conjugate pair | Unbounded variable | Range |
|---|---|---|---|
| Bosonic (energy-time) | $\Delta E \cdot \Delta t \sim \hbar$ | $t$ unbounded | $R \sim 1/m$ |
| Bosonic (momentum-position) | $\Delta p \cdot \Delta x \sim \hbar$ | $x$ unbounded | $R \sim 1/m$ |
| Fermionic (action-angle) | $\Delta J \cdot \Delta\varphi \sim \hbar$ | $\varphi$ **compact** | $R \sim 1/(2m_f)$ + extra suppression |

The compact angle makes the conjugate action discrete. Parity then excludes $L=0$
for a scalar vertex, and the pair starts with the centrifugal energy of $L=1$.

## II. The Partial-Wave Theorem (Rigorous)

The qualitative argument of Section I becomes a theorem via partial-wave
analysis of the fermion-antifermion pair.

### Quantum numbers of a fermion-antifermion pair

A $\bar\psi\psi$ pair with relative orbital angular momentum $L$ and
total spin $S$ has:

$$P = (-1)^{L+1}, \qquad C = (-1)^{L+S}, \qquad J \in \{|L-S|,\ldots,L+S\}.$$

The orbital motion contributes $(-1)^L$.  The remaining factor $-1$ is the intrinsic
parity of the pair: by the Dirac equation, fermion and antifermion have opposite
intrinsic parities.

### Threshold behavior for partial waves

Near the pair-production threshold ($\beta = \sqrt{1 - 4m_f^2/s} \to 0$),
the partial-wave spectral function behaves as:

$$\rho_J(s) \sim \beta^{2L+1}$$

where $L$ is the orbital angular momentum.  This is the centrifugal
barrier suppression: higher $L$ means the pair must overcome a steeper
barrier, giving more powers of $\beta$ near threshold.

### Theorem (Parity-forced centrifugal barrier)

**Statement**: Let a source of spin 0 couple to a fermion-antifermion pair
through a vertex that conserves parity.  The minimum orbital angular momentum of
the pair, and hence the threshold behavior, depends on the Lorentz
structure of the coupling:

| Coupling | Bilinear $J^{PC}$ | Pair state | $L_{\min}$ | Threshold $\rho$ |
|---|---|---|---|---|
| $g\phi\bar\psi\psi$ (scalar) | $0^{++}$ | ${}^3P_0$ | 1 | $\sim\delta^{3/2}$ |
| $g\phi\bar\psi\gamma^5\psi$ (pseudoscalar) | $0^{-+}$ | ${}^1S_0$ | 0 | $\sim\delta^{1/2}$ |

**Proof**:

*Case 1 (scalar coupling)*:
The pair must have $J^{PC} = 0^{++}$.  From $P = (-1)^{L+1} = +1$,
we need $L$ odd.  The minimum is $L = 1$.  For $J = 0$ with $L = 1$:
$S = 1$ (spin triplet).  The pair state is ${}^3P_0$.

The threshold behavior is $\rho \sim \beta^{2 \cdot 1 + 1} = \beta^3$.
Since $\beta^2 = (s - 4m_f^2)/s$, this gives $\rho \sim \delta^{3/2}$.

*Case 2 (pseudoscalar coupling)*:
The pair must have $J^{PC} = 0^{-+}$.  From $P = (-1)^{L+1} = -1$,
we need $L$ even.  The minimum is $L = 0$.  For $J = 0$ with $L = 0$:
$S = 0$ (spin singlet).  The pair state is ${}^1S_0$.

The threshold behavior is $\rho \sim \beta^{2 \cdot 0 + 1} = \beta$.
This gives $\rho \sim \delta^{1/2}$.  $\square$

### Corollary (Parity-forced range suppression)

For scalar coupling to a fermion pair, the centrifugal barrier from
$L = 1$ adds one full power of $\delta$ to the spectral function
compared to S-wave.  By the Laplace-transform argument
(Proposition 3 below), this translates to one extra power of $1/r$ in
the position-space potential tail:

| Coupling | $L$ | $\alpha$ | Tail |
|---|---|---|---|
| Scalar $\bar\psi\psi$ | 1 | 3/2 | $e^{-2m_f r}/r^{7/2}$ |
| Pseudoscalar $\bar\psi\gamma^5\psi$ | 0 | 1/2 | $e^{-2m_f r}/r^{5/2}$ |
| Scalar pair $\vert\chi\vert^2$ | 0 | 1/2 | $e^{-2mr}/r^{5/2}$ |

**The extra suppression for scalar coupling is a direct consequence of
the intrinsic parity of the fermion-antifermion system, which forces
the pair into P-wave ($L = 1$), creating a centrifugal barrier absent
for scalar pairs.**

### Extension to vector and axial couplings

The same analysis extends to other Lorentz structures:

| Coupling | $J^{PC}$ | $L_{\min}$ | Pair state | Threshold |
|---|---|---|---|---|
| $\bar\psi\psi$ (scalar) | $0^{++}$ | 1 | ${}^3P_0$ | $\delta^{3/2}$ |
| $\bar\psi\gamma^5\psi$ (pseudoscalar) | $0^{-+}$ | 0 | ${}^1S_0$ | $\delta^{1/2}$ |
| $\bar\psi\gamma^\mu\psi$ (vector) | $1^{--}$ | 0 | ${}^3S_1$ | $\delta^{1/2}$ |
| $\bar\psi\gamma^\mu\gamma^5\psi$ (axial) | $1^{++}$ | 1 | ${}^3P_1$ | $\delta^{3/2}$ |

The pattern follows from $P=(-1)^{L+1}$: a coupling of **positive parity** (scalar,
axial) needs odd $L$, hence a P wave or higher; a coupling of **negative parity**
(pseudoscalar, vector) allows the S wave. The February version stated the rule in
terms of natural parity, which fails for the two spin-one rows.

A chiral coupling $\phi\bar\psi P_L\psi$ of a complex field contains the pseudoscalar and
opens as $\delta^{1/2}$ between a $\phi$ and a $\phi^\dagger$ vertex. For the squark–quark–gluino vertex see Section 11.4 of the paper.

### Connection to the action-angle argument

The partial-wave theorem gives the rigorous content behind the
qualitative action-angle argument of Section I:

1. The "compactness of the angle variable" → the pair's orbital angular
   momentum $L$ is quantized and constrained by parity.
2. The "angular-momentum cost" → the centrifugal barrier $\beta^{2L+1}$
   at threshold.
3. The "extra suppression" → the additional power of $1/r$ in the
   position-space tail.

The key physical input is that **the parity of the fermion-antifermion pair is
$(-1)^{L+1}$**, against $(-1)^L$ for a pair of spinless bosons. The extra sign is a
direct consequence of the Dirac equation.

## III. The Spectral Function Verification (Quantitative)

### Setup

Consider the Yukawa model $\mathcal{L} \supset g\thinspace \phi\thinspace \bar\psi\psi$
with scalar source $\phi$ and Dirac fermion $\psi$ of mass $m_f$.

The static potential between two $\phi$ sources comes from the one-loop
vacuum polarization $\Pi(q^2)$.  The spectral (Kallen-Lehmann)
representation gives:

$$V(r) = -\frac{1}{4\pi r}\int_{4m_f^2}^{\infty} \frac{ds}{2\pi}\thinspace 
\rho(s)\thinspace e^{-\sqrt{s}\thinspace r},$$

where $\rho(s) = 2\thinspace \mathrm{Im}\thinspace \Pi(s)$ is the spectral function.

### Proposition 1 (Fermion loop spectral function near threshold)

For the $g\phi\bar\psi\psi$ coupling, the spectral function near the
$2m_f$ threshold ($s = 4m_f^2 + \delta$, $\delta \to 0^+$) is:

$$\rho_F(\delta) \propto \delta^{3/2}.$$

### Proof

The imaginary part of the one-loop $\phi$ self-energy from a fermion loop is:

$$\mathrm{Im}\thinspace \Pi_F(s) = \frac{g^2}{8\pi}\thinspace 
\frac{(s - 4m_f^2)^{3/2}}{s^{1/2}}=\frac{g^2}{8\pi}\thinspace s\thinspace \beta^3.$$

**Derivation**: The Dirac trace is

$$\mathrm{Tr}\left[(\not{k}+m_f)(\not{k}+\not{q}+m_f)\right] = 4\left(k\cdot(k+q)+m_f^2\right).$$

After Feynman parameterization, the spectral function in the physical
region $s > 4m_f^2$ is:

$$\mathrm{Im}\thinspace \Pi_F(s) = -\frac{3g^2}{4\pi}
\int_{x_-}^{x_+} dx\thinspace [m_f^2 - x(1-x)s],$$

where $x_\pm = (1 \pm \beta)/2$, $\beta = \sqrt{1 - 4m_f^2/s}$.
Evaluating the integral with $x_+ - x_- = \beta$,
$x_+x_- = m_f^2/s$:

$$\int_{x_-}^{x_+} dx\thinspace [m_f^2 - x(1-x)s]
= -\frac{\beta(s - 4m_f^2)}{6}.$$

Since $\beta = \sqrt{(s-4m_f^2)/s}$, we get
$\mathrm{Im}\thinspace \Pi_F \propto (s-4m_f^2)^{3/2}$.

The exponent rises from $1/2$ to $3/2$ because the Dirac trace factor
$[m_f^2 - x(1-x)s]$ vanishes at threshold ($s = 4m_f^2$), contributing
an extra power of $(s - 4m_f^2)$ beyond the phase-space factor
$\beta \sim (s-4m_f^2)^{1/2}$.  $\square$

### Proposition 2 (Scalar loop spectral function — comparison)

For a scalar mediator loop ($g_s\thinspace \phi\thinspace |\chi|^2$ with complex scalar
$\chi$ of mass $m$), the spectral function near threshold is:

$$\rho_S(\delta) \propto \delta^{1/2}.$$

### Proof

The scalar loop has no Dirac numerator structure.  The imaginary part
from two-body phase space alone gives
$\mathrm{Im}\thinspace \Pi_S(s) \propto \sqrt{s - 4m^2} = \delta^{1/2}$.  $\square$

### Proposition 3 (Long-distance tail)

Near threshold, set $s = 4m^2 + \delta$ with
$\sqrt{s} \approx 2m + \delta/(4m)$.  The potential becomes:

$$V(r) \sim -\frac{e^{-2mr}}{4\pi r}\int_0^{\infty}
\frac{d\delta}{2\pi}\thinspace \rho(\delta)\thinspace e^{-\delta r/(4m)}.$$

If $\rho(\delta) \sim \delta^{\alpha}$, the Laplace transform gives:

$$\int_0^{\infty}\delta^{\alpha}\thinspace e^{-\delta r/(4m)}\thinspace d\delta
= \Gamma(\alpha+1)\thinspace \left(\frac{4m}{r}\right)^{\alpha+1}.$$

Including the $1/(4\pi r)$ kernel:

| Loop type | Threshold $\alpha$ | Tail behavior |
|---|---|---|
| Scalar ($\chi$) | $1/2$ | $V \sim e^{-2mr}/r^{5/2}$ |
| **Fermion ($\psi$)** | **3/2** | $V \sim e^{-2mr}/r^{7/2}$ |

**The fermion loop tail falls off one full power of $r$ faster than the
scalar loop tail, at the same mass.**  This extra power comes directly
from the spin-1/2 Dirac trace structure.  $\square$

### Remark: correction to Theme 2

Theme 2 stated the tail as $e^{-2m_f r}/r^5$.  The spectral-function
calculation gives $e^{-2m_f r}/r^{7/2}$.  The qualitative conclusion
(fermionic tail is steeper than bosonic) is unchanged; the quantitative
exponent is corrected here.

## IV. Size of the Composite at Fixed Binding Energy

Let $\kappa=\sqrt{2M\vert E\vert}$ and let $R$ be the root-mean-square separation of the
constituents in the s-wave ground state.

1. **Order.** Let two potentials bind at the same $M$ and $E$ and let
   $V_1-V_2$ change sign once, from negative at small $r$ to positive at large $r$. The Wronskian
   of the two ground states then has one sign, and every moment of $r$ is smaller in the first
   state. This comparison is known (A. Martin, in Avron, Herbst and Simon 1981;
   [Wang et al. 2026](https://arxiv.org/abs/2610.39136), Theorem 3). For superpositions of Yukawa potentials this happens whenever $\rho_1/\rho_2$ is
   nondecreasing in $s$. Hence, for every cutoff and binding energy,

$$R_{\rm fermion\ pair}\le R_{\rm scalar\ pair}\le R_{\rm Yukawa}(2m_f)\le R_{\rm Yukawa}(m_f).$$

2. **Minimum.** For every attractive central potential, also with a repulsive core,
   $u\thinspace e^{\kappa r}$ is nondecreasing, so
   $R\ge 1/(\sqrt2\kappa)$, with equality for zero range. Known for smaller classes of
   potentials (Lassaut, Keriaki and Lombard 1998; Brau 2004). Fermion exchange reaches the minimum when
   its spectral cutoff is removed at fixed $E$.

3. **Numbers** at $E=-0.05\thinspace m_f^2/M$ and $s_{\max}=200\thinspace m_f^2$, in units of $1/m_f$:

| Exchange | $R$ | $R/R_{\min}$ |
|---|---|---|
| Single boson, mass $m_f$ | 2.863 | 1.281 |
| Scalar pair | 2.349 | 1.050 |
| Fermion pair | 2.311 | 1.034 |

4. **Excited states.** The first one appears when the ground state is bound by about
   $1.4\thinspace s_{\max}/M$ for fermion-pair exchange and by $2.61\thinspace m^2/M$ for a single boson.
   A long-range attraction between the constituents, such as gluon exchange, brings back a tower.

## V. What It Means for the Muon

A separation below $r$ requires $\sqrt{M\vert E\vert}\ge\hbar c/(2r)$ for every attractive
central exchange. The published limit on the muon charge radius is
$2.4\times10^{-4}$ fm ([L3, hep-ex/0005028](https://arxiv.org/abs/hep-ex/0005028), Table 5).
With the charge on the lighter constituent it gives 0.41 TeV, and for equal masses half of that.
With $M=m_f$ and $\vert E\vert=0.05\thinspace m_f$ fermion-pair exchange needs a mediator of 1.84 to
2.12 TeV, the range that covers every cutoff. Reading a contact scale of 8 TeV as an
inverse length would raise these numbers tenfold.

A composite muon is therefore compatible with the scattering data only if its binding scale
$\sqrt{M\vert E\vert}$ is at least 0.41 TeV. Two points stay open: which symmetry keeps the muon mass far
below that scale, and the tree-level exchange of a single fermion, which a spin-1/2 composite of a
boson and a fermion allows.

## Validation Contract

### Assumptions

1. Perturbative one-loop exchange (weak coupling).
2. Static limit (no recoil).
3. Dirac fermion with a scalar vertex (chiral and Majorana cases: paper, Section 11.4).
4. Non-relativistic Schrodinger equation for the bound state (valid when the
   binding energy is much smaller than the constituent mass).
5. Attractive exchange; its strength is fixed by the binding energy.
6. The cutoff $s_{\max}$ is at most of order $M^2$, so the numbers at $200\thinspace m_f^2$ describe
   constituents with $M\gtrsim 14\thinspace m_f$. For $M=m_f$ only the range for any cutoff is quoted.

### Units and dimensions check

1. In 4D the Yukawa coupling is dimensionless and $\Pi(s)$ has dimension mass squared.
2. Each static source carries a strength of dimension $\mathrm{mass}^{-2}$, so $V(r)$ has the
   dimension of an energy.
3. Threshold exponents ($\alpha = 1/2, 3/2$) are dimensionless.
4. $\kappa R$ is dimensionless; $E$ is in units of $m_f^2/M$ and $R$ in units of $1/m_f$.

### Symmetry/conservation checks

1. $J$ conservation at vertices: single fermion exchange between scalar
   sources forbidden (requires $\Delta J = 1/2$, impossible).
2. Spectral function positivity ($\rho > 0$ for $s > 4m_f^2$): unitarity.
3. Fermion number conservation: even number of fermion lines in loop.

### Independent cross-check path

Run:

```bash
python3.12 fermion/fermionic_composite_form_factor_check.py   # thresholds and tails
python3.12 fermion/matched_binding.py                        # bound states, order, minimum
python3.12 fermion/exact_size_ratio.py                       # independent Numerov solution
```

### Confidence statement

High confidence on Propositions 1-3 (standard one-loop QFT, Feynman
parameterization, Laplace asymptotics).

High confidence on Section IV: short proofs, checked at 40 combinations of
energy and cutoff, and two independent solvers that agree to $10^{-6}$ on the reference radii.

Medium confidence on the qualitative action-angle argument (Section I),
which supplies intuition. The proofs are in Sections II and III.

### Reproducibility metadata

1. Python 3.12.15, numpy 2.5.5, scipy 1.18.1, sympy 1.14.0; no random numbers.
2. Date anchors: 2026-02-13 (US), revised 2026-12-22.
3. Numbers: `fermion/results/matched-binding.json`.
