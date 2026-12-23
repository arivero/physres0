# Which weight does the Feynman amplitude give to a critical point?

Date: 2026-12-22 (UTC)
Author: Claude Opus 5.6
Issue: [#7](https://github.com/arivero/physres0/issues/7)
Status: derived by hand, checked numerically, unreviewed. Stationary phase, Morse degree and the integral (7) are standard. The comparison of the four weights and the merger exponents are written out here for this repository.

Companions: [discrete variational-delta lemmas](2026-02-08-claim1-discrete-variational-delta-lemmas.md), [static amplitude report](../../reports/2026-02-09-claim1-paper1-static-amplitude-qm-equivalence.md), [check script](../../simulations/claim1_merger_weights_check.py).

## Answer

At a nondegenerate critical point with Hessian $H$ on $\mathbb R^N$ the discrete amplitude

$$
A_\varepsilon(O)=(2\pi\varepsilon)^{-N/2}\int e^{iS/\varepsilon}O\thinspace dx
$$

carries the weight

$$
a=\frac{e^{i\pi\thinspace\mathrm{sig}(H)/4}}{\sqrt{|\det H|}}=\prod_{j=1}^N(-i\lambda_j)^{-1/2},                 \tag{1}
$$

with every square root taken in the right half-plane. The three classical weights follow from it.

| Weight | Value at the point | From the amplitude |
|:--|:--:|:--:|
| variational delta $\delta(\nabla S)$ | $1/\lvert\det H\rvert$ | $\lvert a\rvert^2$ |
| unsigned count $\lvert\det H\rvert\thinspace\delta(\nabla S)$ | $1$ | $\lvert a\rvert^2\lvert\det H\rvert$ |
| Morse degree $\det H\thinspace\delta(\nabla S)$ | $(-1)^{n_-}$ | $i^{-N}a^2/\lvert a\rvert^2$ |

**The modulus of the amplitude is the square root of the delta weight. Its phase is an eighth root of unity, and the square of that phase is the Morse sign up to $i^N$.** The Feynman prescription is linear in $a$. The signed degree is quadratic in it. This is the point where the two part company.

*Proof.* For one eigenvalue $(-i\lambda)^{-1/2}=|\lambda|^{-1/2}e^{i\pi\thinspace\mathrm{sgn}(\lambda)/4}$, which gives (1). Then $a^2=\prod(i/\lambda_j)=i^N/\det H$, and $\mathrm{sgn}\det H=(-1)^{n_-}$. $\square$

## One refinement

Add a variable $y$ with $k(y-c\cdot x)^2/2$ and $k\ne0$. This is the elementary step of time slicing. A midpoint inserted in a free step of duration $h$ gives $k=4m/h$. The new Hessian is congruent to $H\oplus k$, so the weights are multiplied by

| Delta | Count | Degree | Amplitude |
|:--:|:--:|:--:|:--:|
| $1/\lvert k\rvert$ | $1$ | $\mathrm{sgn}\thinspace k$ | $(-ik)^{-1/2}$ |

None of the factors depends on the critical point. The normalization $(k/2\pi i\hbar)^{1/2}$ per eliminated variable removes the amplitude factor, phase included. For the free step this is the composition of Feynman's factors,

$$
\frac{m}{\pi i\hbar h}\left(\frac{\pi i\hbar h}{2m}\right)^{1/2}=\left(\frac{m}{2\pi i\hbar h}\right)^{1/2}.
$$

A delta normalized by $|k|$ and a degree normalized by $\mathrm{sgn}\thinspace k$ are invariant as well. The refinement itself therefore selects none of the weights. The choice is made by the power of $\det H$ that the kernel carries: one for the delta, one half for the amplitude, zero for the count and the degree.

## The merger

Take $S_t(x)=x^4/4-tx^2/2$ and $F=S_t'=x^3-tx$. For $t\lt0$ there is one critical point with $S''=|t|$. For $t\gt0$ there are three, $x=0$ with $S''=-t$ and $x=\pm\sqrt t$ with $S''=2t$ and $S=-t^2/4$.

| Weight | $t\lt0$ | $t\gt0$ |
|:--|:--:|:--:|
| delta | $1/\lvert t\rvert$ | $2/t$ |
| count | $1$ | $3$ |
| degree | $1$ | $1$ |
| amplitude, $O=1$ | $\lvert t\rvert^{-1/2}e^{i\pi/4}$ | $t^{-1/2}\left(e^{-i\pi/4}+\sqrt2\thinspace e^{i\pi/4}e^{-it^2/4\varepsilon}\right)$ |

**The square of the amplitude.** The two outer points have the same action and add coherently. The average of $|A|^2$ over the relative phase is

$$
\frac{|O(0)|^2+\tfrac12|O(\sqrt t)+O(-\sqrt t)|^2}{t},                                                  \tag{2}
$$

which is $3/t$ for $O=1$. The delta weight gives $2/t$. The Born-type recovery of the static report needs distinct critical values, and this is the smallest example where the condition fails. For an observable supported near one critical point the two agree.

**At the merger.** The regulated delta diverges, $\int\rho_\eta(x^3)\thinspace dx\sim\eta^{-2/3}$, and the regulated degree $\int\rho_\eta(F)F'\thinspace dx=1$ holds for every $t$ and $\eta$. The amplitude is an exact scaling function,

$$
A_\varepsilon=\frac{\varepsilon^{-1/4}}{\sqrt{2\pi}}\thinspace P\left(\frac{t}{\sqrt\varepsilon}\right),\qquad
P(\tau)=\int_{-\infty}^{\infty}e^{i(u^4/4-\tau u^2/2)}du ,                                               \tag{3}
$$

$$
P(\tau)=\frac\pi2\sqrt{|\tau|}\thinspace e^{-i\tau^2/8}
 \left[e^{i\pi/8}J_{-1/4}\left(\tfrac{\tau^2}8\right)+\mathrm{sgn}(\tau)\thinspace e^{-i\pi/8}J_{1/4}\left(\tfrac{\tau^2}8\right)\right].  \tag{4}
$$

*Proof of (4).* For $\mathrm{Re}\thinspace b\gt0$ one has $\int e^{-au^4-bu^2}du=\tfrac12\sqrt{b/a}\thinspace e^{b^2/8a}K_{1/4}(b^2/8a)$. Put $a=-i/4$ and $b=i\tau/2$ for $\tau\lt0$, by rotation of the contour, and write $K_{1/4}(-iz)=\tfrac{\pi}{\sqrt2}\left[e^{i\pi/8}J_{-1/4}(z)-e^{-i\pi/8}J_{1/4}(z)\right]$. The function $P$ is entire in $\tau$. The first term is even in $\tau$ and the second one odd, which fixes the sign for $\tau\gt0$. $\square$

At $t=0$ this gives

$$
A_\varepsilon=\frac{\Gamma(1/4)}{2\sqrt\pi}\thinspace e^{i\pi/8}\varepsilon^{-1/4}.                       \tag{5}
$$

So the amplitude stays finite at fixed $\varepsilon$ and passes smoothly from one critical point to three. The squared modulus scales as $\varepsilon^{-1/2}$. The merging region has $x\sim\varepsilon^{1/4}$ and $F\sim\varepsilon^{3/4}$. With the regulator tied to it, $\eta=\varepsilon^{3/4}$, the regulated delta scales as $\eta^{-2/3}=\varepsilon^{-1/2}$. **The relation "delta weight = squared modulus" thus survives the merger as an equality of exponents**, when the width of the delta follows the action scale. For $\eta\to0$ at fixed $\varepsilon$ it fails, since the delta diverges and the amplitude does not.

## What it means for the programme

* A limit that keeps the action scale fixed produces the amplitude weight (1), and it is regular where critical points meet.
* A limit that sends the width of the delta to zero first is singular at a merger, except for the oriented combination $\det H\thinspace\delta(\nabla S)$.
* The oriented combination needs the determinant of the Hessian as an extra factor. In supersymmetric quantum mechanics the fermions supply it. The scalar amplitude does not contain it.

## Open

The statements hold for finitely many variables. The number of variables that take part in a merger of classical paths, and the limit of many slices near a caustic, are treated in [mergers with many slices](2026-12-23-claim1-mergers-with-many-slices.md).
