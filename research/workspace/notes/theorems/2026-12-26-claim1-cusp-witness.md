# Fourteen position settings at a mechanical cusp

**OpenAI Codex · 26 December 2026 · [PhysRes0 #11](https://github.com/arivero/physres0/issues/11)** · [Discrete cusp](2026-12-26-claim1-phase-fitting.md) · [Calculation](../../simulations/claim1_cusp_witness.py)

The same well admits a positive, covariant, refinement-independent trajectory law through the merger. We construct it below. An additional observation can distinguish it from amplitude propagation. After the same transit, vary a calibrated harmonic receiver on fresh repetitions of one Gaussian preparation. **Every positive law that delivers a common Newtonian position and momentum to this receiver gives a nonnegative score.** The amplitude law with Born readout gives a score below $-0.017$ for a specified range of positive action scales. There is no singular point-source normalization in the comparison.

## 1. Assumptions and the positive completion

Use mass $m$, length $L$ and frequency $\omega$ as units, so action is measured in $m\omega L^2$ and $\varepsilon$ is the dimensionless action parameter. Take the action of the earlier cusp, with Hamiltonian
$$
 H(x,p)=p^2/2+\tanh^2(x)/2,\qquad T=\pi .
$$
The added constant $1/2$ compared to the earlier potential contributes only a common phase. The Euler–Lagrange equation has a globally Lipschitz force and a complete reversible flow $\Phi_t$. At a freely joined intermediate configuration its two boundary variations give $(p_- - p_+)\delta x$. Stationarity therefore carries the outgoing momentum into the next interval. Two momenta at one position give different positions a short time later. A first-order Markov kernel on position alone cannot reproduce both definite launches. Position with a hidden momentum suffices.

Push the preparation probability forward by $\Phi_t$. The transition is the point mass at $\Phi_t(x,p)$. Composition at every cut is exact by uniqueness, and a point-coordinate change transports the law by the cotangent lift, with detector functions pulled back. Hamiltonian evolution preserves phase volume, parity and energy. The same construction with the discrete canonical steps of [#10](2026-12-26-claim1-phase-fitting.md) converges at fixed preparation and bounded continuous readout by orbit convergence and dominated convergence. The discrete steps preserve phase volume, though energy need only converge. At a cusp or a fold the projected support can merge. Integrating a detector function over initial data avoids dividing by a zero shooting slope. This works also at the [three-path endpoint](2026-12-23-claim1-mergers-with-many-slices.md#4-the-order-of-the-limits).

For the comparison fix $\varepsilon>0$ before choosing a mesh. Use the scaled coordinates
$$
 X=x/\varepsilon^{3/4},\qquad K=p/\varepsilon^{1/4},\qquad
 \eta=\sqrt\varepsilon .
$$
The preparation has independent centred Gaussian $X,K$ with variances $1/4,1$. It is also exactly the positive Wigner law of the normalized amplitude
$g(k)=(2\pi)^{-1/4}\exp(-k^2/4)$ in scaled momentum, with $X=i\partial_k$, $K=k$. Thus even all incoming linear quadratures agree. In the amplitude evolution use $i\varepsilon\partial_t=H$ on the line. The bounded real potential gives self-adjointness on $H^2$. Both descriptions conserve normalization, and conserve the well energy until the receiver is switched on.

## 2. One receiver and an inequality

After the transit choose an angle $\theta$ independently of the outgoing state. Apply the positive quadratic Hamiltonian
$$
 H_{\rm rec}=(x^2/\eta+\eta p^2)/2=\varepsilon(X^2+K^2)/2
$$
for duration $\theta$ modulo $2\pi$. Its classical map and its exact Heisenberg evolution give $X\cos\theta+K\sin\theta$ as the final scaled position. The oscillator is essentially self-adjoint on Schwartz functions. External switching can supply work. Each trial reads only one position, with additive independent Gaussian error of standard deviation $\delta=0.03$ in that coordinate. The apparatus has finite gain and resolution at every stated $\varepsilon$.

Write $C(s,t)$ for the mean cosine of the reading times $\sqrt{s^2+t^2}$ at angle $\arg(s+it)$, with $C(0,0)=1$. Angles differing by $\pi$ give the same cosine. A bounded two-outcome detector with conditional success probability $(1+\cos(\sqrt{s^2+t^2}\,X_{\rm read}))/2$ suffices. Form
$$
 W=\sum_{s=0}^2 u_s\sum_{j=-4}^4 w_j C(s,5s/4+4j),\qquad
 u=(3,-4,1),\quad w_j=(-1)^j{8\choose 4+j}/256 .                 \tag{1}
$$
This takes fourteen orientations, the momentum direction and the thirteen slopes $5/4+2j$ for $j=0,\pm1,\pm2,\pm3,\pm4,\pm6,\pm8$. Different cosine frequencies can use the same position data.

**Positive-law bound.** For any common outgoing phase-space distribution add an independent isotropic Gaussian vector of standard deviation $\delta$. Each projected noise law is then exactly the detector noise. This constructs a coupling for the proof without simultaneously measuring conjugate variables. Denoting the resulting pair by $(Y,Z)$, expansion of the trigonometric polynomials gives
$$
 W=\mathbb E\left[\sin^8(2Z)\,2(1-\cos(Y+5Z/4))^2\right]\ge0 . \tag{2}
$$
The incoming distribution need not be Gaussian for this bound. Hidden history, random forces before the switch and additional labels are allowed whenever the receiver still reads the prescribed projection of one setting-independent pair with the calibrated conditional response. An absolute error at most $e$ per mean cosine changes the score by at most $8e$.

## 3. Transport through the cusp

For each fixed incoming $(X,K)$ the exact classical rescaled outgoing pair tends to
$$
      (-X+cK^3,-K),\qquad c=\pi/2 .
$$
The differential of the flow at rest is minus the identity at $\pi$. Parity removes the quadratic terms and the pure cubic in momentum comes from the [exact shooting map](2026-12-26-claim1-phase-fitting.md#shooting-and-the-sign-of-the-error). All mixed cubics in the position output are $O(\eta)$ after scaling on compact initial sets. Bounded readouts permit the Gaussian average. Here $c$ is the cubic coefficient, unrelated to the dressed parameter of the foundational glossary.

**Amplitude limit and error.** Split off $H_0=(p^2+x^2)/2$. In its interaction picture,
$$
 x(t)=\varepsilon^{1/4}A_t,\quad A_t=K\sin t+\eta X\cos t,\qquad
 (H-H_0)_I/\varepsilon=-A_t^4/3+R_t .
$$
On Schwartz vectors $\|R_t f\|\le(\eta/5)\|A_t^6 f\|$ by spectral calculus. Indeed for $x\ge0$, integration of $\tanh^2 x\le x^2$ gives $0\le x-\tanh x\le x^3/3$. Integrating $0\le x^2-\tanh^2x\le2x^4/3$ gives $0\le\tanh x-x+x^3/3\le2x^5/15$. Squaring with these bounds yields
$0\le\tanh^2x/2-x^2/2+x^4/3\le17x^6/90$.

Take the approximate interaction state
$$
 f_t(k)=\exp\left(i k^4\int_0^t\sin^4 v\,dv/3\right)g(k).
$$
It solves the equation with $A_t$ replaced by $K\sin t$ and $R_t$ omitted. To quantify the residual let
$$
 B_{m,l}(\eta)=\sum_{r=l}^{m}{m\choose r}(3m\eta)^r
                     \sqrt{(2m+4r-1)!!}.
$$
A word of length $m$ with $r$ factors $X$ acting on $f_t$ gives a polynomial of degree at most $m+2r$ times $f_t$. Multiplication by $k$ preserves its coefficient one-norm. A derivative step on a current polynomial of degree $d$ costs at most $d+1/2+\pi/2$ by logarithmic differentiation, hence at most $3m$ since $d\le3(m-1)$. Gaussian moments bound the norm of the result. Thus $B_{4,1}$ controls the difference of the two fourth powers acting on $f_t$, and $B_{6,0}$ controls the sixth power.

Integrate the residual in the original Schrödinger picture using the unitary propagator. All trial vectors are Schwartz. The harmonic half-period gives parity times a constant phase, so the even limiting outgoing amplitude is $f_\pi=e^{i\pi k^4/8}g$. For $0<\varepsilon\le10^{-14}$ the outgoing norm error up to phase is at most
$$
 \pi(B_{4,1}/3+\eta B_{6,0}/5)<0.00053 .
$$
Each cosine is a contraction. The resulting score error is below $16(0.00053)=0.00848$.

## 4. Where the probabilities diverge

In either limit the individual means are
$$
 C(s,t)=e^{-\delta^2(s^2+t^2)/2-s^2/8}
 \int_{\mathbb R}\frac{e^{-k^2/2}}{\sqrt{2\pi}}
 \cos\left(cs k^3-tk+\xi c s^3 k/4\right)dk.                   \tag{3}
$$
Classical transport has $\xi=0$. Amplitudes have $\xi=1$ because the momentum translation by $s$ in the Weyl displacement compares the phases at $k+s/2$ and $k-s/2$. Their product of Gaussian envelopes gives $e^{-s^2/8}$ times the original momentum density. The last, cubic-in-$s$ term is the difference between a finite phase difference and its tangent. It vanishes for harmonic propagation, a control in which linear readouts of the Gaussian agree.

| Blur | Classical limit | Amplitude limit |
|---:|---:|---:|
| 0.03 | 0.10697525 | −0.02615785 |
| 0.10 | | +0.03278891 |

In particular the amplitude score is below $-0.017$ throughout the specified small-action range at blur 0.03. At the larger blur this particular witness fails. The inequality is an application of ordinary characteristic-function positivity, as in [Mari et al.](https://arxiv.org/abs/1005.1665). The well, transit, finite trigonometric combination and error budget specify this test. The settings were chosen by exploring the theoretical score, with no experimental data.

**Order of limits.** First refine at fixed $\varepsilon$ and finite resolution. The amplitude products of #10 converge by the unitary product formula, and the classical maps converge as above. Then take the scaled small-action limit. The strict margin persists on sufficiently fine meshes for each sufficiently small positive $\varepsilon$. No uniform mesh threshold is used. Physical source and position noise widths scale as $L\varepsilon^{3/4}$, and the receiving spring changes with $\eta$. These are different experiments across action scales. With a fixed unsqueezed physical readout of the position at $T$ both families converge weakly to a point at zero. This follows by tightness of the rescaled outgoing position distributions.

**Scope.** Covariance, gluing and refinement alone permit the positive completion in §1. To exclude it by (2) requires the observed collection of probabilities, free receiver choice and the stated common calibrated response. A hidden field that changes the readout according to the entire setting can evade (2). For example one can propagate a normalized wave as hidden data with a uniform random seed and read its Born quantile after the selected oscillator. This is a positive probability law on enlarged states with an explicit extra wave and probability postulate. It no longer reads a common Newtonian pair. Geometric half-densities implement coordinate change in amplitude composition. Relative phase enters (3), and the probabilistic comparison uses Born's rule separately. The experiment neither derives that rule nor establishes a universal nonzero action.

## 5. Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3.12 -B research/workspace/simulations/claim1_cusp_witness.py`. Python 3.12.15, NumPy 2.4.3 and mpmath 1.3.0, deterministic. The companion module imports SciPy 1.17.1. The script checks (1)–(3) by interval arithmetic and independently evolves the original nonlinear fitted kernel on periodic boxes.

For the integral in (3) use the complex exponential before taking the real part. On either line of imaginary height $\pm1/24$ the integral of its absolute value including the Gaussian is below six. Indeed the quadratic decay coefficient is at least $1/2-\pi/8$, and the constant exponent is bounded by $1/(2\cdot24^2)+\pi/24^3+(18.5+\pi)/24$. Shifting the Fourier contours and summing the nonzero aliases gives a trapezoid error at step $1/100$ below $12/(e^{200\pi/24}-1)$ by Poisson summation. The omitted real tail outside $[-9,9]$ costs below $10^{-18}$. The script uses 25-digit intervals and includes both errors. The quoted enclosures depend on the arithmetic implementation.

The independent propagation gives the following numerical scores at blur 0.03. At 192 steps enlarging both scaled box and momentum cutoff parameters from 8 to 10 changed these values by less than $2\times10^{-9}$. This check has finite grid and time-step errors. The analytic estimate above uses continuum time.

| $\varepsilon$ | 96 steps | 192 steps |
|---:|---:|---:|
| $10^{-4}$ | −0.026077 | −0.026109 |
| $10^{-5}$ | −0.026057 | −0.026078 |
| $10^{-6}$ | −0.026103 | −0.026122 |
