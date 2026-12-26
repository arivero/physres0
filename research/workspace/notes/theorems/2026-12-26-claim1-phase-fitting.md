# Removing the extra paths at a discrete cusp

**26 December 2026 · [PhysRes0 #10](https://github.com/arivero/physres0/issues/10)** · [Companion calculation](2026-12-23-claim1-mergers-with-many-slices.md) · [Reproduction](../../simulations/claim1_phase_fit.py)

Both replacements of the reference rule leave exactly one path from zero to zero at time $\pi$ for every $N\ge2$. The phase-fitted path is a triple root. The fourth-order path is a simple root. Thus matching the number of paths leaves two different small-action limits. The joint parameter changes from $N^2\sqrt\varepsilon$ to $N^4\sqrt\varepsilon$ for the fourth-order rule and disappears from the leading fitted result.

## Model and action

Use the dimensionless mass and well scales of the [earlier example](2026-12-23-claim1-mergers-with-many-slices.md#4-the-order-of-the-limits). The mass is one, $V=-\operatorname{sech}^2(x)/2$, $T=\pi$, $h=\pi/N$. The symbol $h$ denotes time spacing. For one step with endpoints $a,b$ use
$$
 S_h(a,b)=\frac{(b-a)^2}{2h}-\frac{\lambda}{2h}[V(a)+V(b)] .
$$
Verlet has $\lambda=h^2$ and the fitted rule has $\lambda=4\sin^2(h/2)$. The action variation gives $x_{j+1}-2x_j+x_{j-1}=-\lambda V'(x_j)$. Use initial momentum $v=-\partial_a S_h$ and terminal momentum $\partial_b S_h$. Thus $x_1=hv$ at the origin in both cases. Each free drift of length $l$ contributes $(2\pi i\varepsilon l)^{-1/2}$ and its kinetic phase. Every kick contributes its potential phase with the displayed weight.

The symmetric fourth-order comparison uses two drifts of length $h/2$, the two outer kicks of weight $h/6$ each and a central kick of weight $2h/3$ with
$$
 \widetilde V=V-\frac{h^2}{48}(V')^2.
$$
This specifies the action with an additional midpoint integrated at each step. See [Chin and Chen, (6)–(7)](https://arxiv.org/pdf/physics/0012017#page=3) and [Dehnen and Hernandez, (17)–(20)](https://arxiv.org/pdf/1609.09375#page=3). One check on the order is to put $(a,b,c,d)=(V',V'',V''',V'''')$ at launch. Expanding one step gives
$$
 \begin{aligned}
 \Delta x&=hp-h^2a/2-h^3bp/6+h^4(ab-cp^2)/24+O(h^5),\\
 \Delta p&=-ha-h^2bp/2+h^3(ab-cp^2)/6+
 h^4(3acp+b^2p-dp^3)/24+O(h^5),
 \end{aligned}
$$
as in the exact flow. The fit itself remains second order away from the linear regime. All three are reversible products of canonical shears with parity symmetry. They conserve phase volume and need not conserve the continuous energy. On $L^2(\mathbb R)$ the kinetic operator has domain $H^2$, the real potential factors are bounded generators, and all substeps are unitary. In dimensional units the gradient term has a further inverse mass and the drift prefactor a square root of mass. Every term in the exponent is an action divided by an action. A constant change of the potential changes a common phase only. We compare moduli.

## Shooting and the sign of the error

Let $E_N(v),P_N(v)$ be terminal position and momentum. For the limiting orbit use $\sinh x$ to obtain $E(v)=\operatorname{arsinh}(v\sin(\pi\sqrt{1-v^2})/\sqrt{1-v^2})$, with its real continuation above unit speed. It has only the zero at rest. By oddness and consistency,
$$
 E_N(v)=b_N v+c_Nv^3+O(v^5),\quad c_N\to\pi/2,\quad P_N'(0)\to-1 .
$$
The remainder and its first derivative (of order $v^4$) are uniform on a fixed small interval. Each one-step map is identity plus $O(h)$ in every fixed derivative order on a compact flow tube. The differentiated recursions bound the first derivative by a product of $1+Ch$ factors and each higher derivative by the same product with a bounded $O(h)$ inhomogeneity from lower orders. Induction and the differentiated local truncation error give convergence in each fixed order. Bounded forces give a uniform bound on $|E_N(v)-\pi v|$ even for large $v$. Compact convergence therefore excludes distant roots for sufficiently fine meshes.

For a reversible linearized step with upper right entry $B$ and half trace $\cos\theta$, $b_N=B\sin(N\theta)/\sin\theta$. For the first two rules $B=h$ and $\cos\theta=1-\lambda/2$. For the fourth-order composition multiplication gives
$$
 B=h-h^3/6+h^5/144,\qquad
 \cos\theta=1-h^2/2+h^4/24-h^6/864 .
$$
Consequently
$$
 b_N=
 \begin{cases}
 -\pi^3/(24N^2)+O(N^{-4}) & \text{Verlet},\\
 0 & \text{fitted},\\
 +\pi^5/(4320N^4)+O(N^{-6}) & \text{fourth order}.
 \end{cases}
$$
For the fit, put $u_j=h\sin(jh)/\sin h$. The cubic recurrence has forcing $(4/3)\lambda u_j^3$. Its sine Green function and $\sum_{j=1}^{N-1}\sin^4(jh)=3N/8$ give $c_N=N\lambda h^3/(2\sin^4 h)$ for $N\ge3$. At $N=2$ the recurrence gives $4\lambda h^3/3$.

The quotient $E_N(v)/v$ increases strictly with $v^2$ near zero since its derivative tends uniformly to a positive constant as $v$ and $1/N$ decrease. A negative slope produces exactly two additional zeros $\pm\sqrt{-b_N/c_N}(1+O(|b_N|))$, including the pair $\pm\pi/(\sqrt{12}N)$ to leading order for Verlet. Their local degrees are $+1$ and the central degree is $-1$. A positive slope gives one simple root of degree $+1$. Zero slope gives one triple root of degree $+1$. The inverse-slope sum is asymptotic to $2/|b_N|$ for the three roots, equals $1/b_N$ for the single regular root and is undefined at the fitted multiple root. An endpoint average or other regularization is then needed.

## Global comparison for every $N\ge2$

The reference rule has **exactly three simple solutions** even on the coarsest meshes in this range. Let $A$ be the Dirichlet tridiagonal matrix with diagonal 2 and neighbours $-1$. Put $p(x)=V'(x)/x$ with $p(0)=1$. This even function decreases strictly for $x>0$ since both $\tanh(x)/x$ and $\operatorname{sech}^2 x$ do. The action is coercive. Its Hessian at zero has one negative eigenvalue because $4\sin^2(h/2)<h^2$, and for $N\ge3$ the second eigenvalue of $A$ is $4\sin^2 h>h^2$. Thus a nonzero minimizer exists.

Every nonzero solution lies in the kernel of $A-h^2\operatorname{diag}p(x_j)$. The second eigenvalue is positive whenever present. The zero eigenvector is therefore a ground vector of one strict sign by irreducibility. For two positive solutions $x,y$ put $t=\max_j x_j/y_j$. At a maximizing vertex $(Ax)_j\ge t(Ay)_j$. If $t>1$ the force gives the opposite strict inequality by decrease of $p$. Interchange $x,y$ to get equality. At this minimum and its reflection, $V''(x_j)<p(x_j)$ makes the Hessian positive definite. The one-site case uses the same argument with no second eigenvalue. The determinant identity in the companion note gives the claimed degrees.

For the fit, summation by parts with zero boundary data gives
$$
 \sum(\Delta x_j)^2=\lambda\sum x_jV'(x_j)<\lambda\sum x_j^2
$$
for any nonzero solution, contradicting the first Dirichlet eigenvalue $4\sin^2(\pi/(2N))=\lambda$.

For the fourth-order rule put $p=V'(x)/x$ with the continuous value at zero and $z=\tanh^2 x$. Then $0<p\le1-z$, $1-V''=4z-3z^2$ and $1-pV''\le5(1-p)$. For $h\le\pi/2$ this gives
$x\widetilde V'(x)\le(1-h^2/24)x^2$, strictly at nonzero $x$. It suffices to prove positivity of the harmonic Dirichlet Hessian. Multiply by $h/2$. Full interior vertices have diagonal $A=2-h^2/6$, midpoints $D=2(1-h^2/12)^2$, adjacent entries $-1$. Eliminate the midpoints. The Schur complement has first eigenvalue $2(\cos\theta-\cos h)/D>0$, since $AD-2=2\cos\theta$ and
$$
 \cos\theta-\cos h\ge h^6(1/4320-h^2/40320)>0.
$$
The action derivative paired with a nonzero Dirichlet vector is therefore strictly positive. These global exclusions rely on the particular well.

## Localized propagator

Use smooth initial and terminal momentum cutoffs equal to one around zero with sufficiently small fixed supports. The point source at zero starts with momentum amplitude $(2\pi\varepsilon)^{-1/2}$ times the initial cutoff. The following argument gives uniformity for the alternating fourth-order weights as well.

Remove this initial constant. Propagate a Lagrangian graph in momentum coordinates up to the nearest full step to $\pi/4$, position coordinates through the step nearest $3\pi/4$, and momentum coordinates thereafter. On a sufficiently small fixed velocity interval the projection derivatives stay separated from zero on their respective blocks, including the substeps, by convergence to the central variational flow $(\sin t,\cos t)$. At switches both projections are regular. Transport the phase by the action and the amplitude by the inverse square root of the projection Jacobian.

For clarity, the residual of this construction is $O(\varepsilon)$ in norm after unitary propagation. In the position chart the kicks act exactly, and in a drift the residual in the Schrödinger equation is the second amplitude derivative times $-\varepsilon^2/2$. In the momentum chart the drifts are exact. A kick generator $V(i\varepsilon\partial_p)$ acts by a Fourier integral of translations $p\mapsto p-\varepsilon k$. Expanding the amplitude and the phase difference through first order gives the eikonal and transport terms with velocity $-V'(-G')$ for momentum phase $G$. The remaining norm is bounded by $C\varepsilon^2$ times the integral of $(1+|k|^4)$ against the absolute Fourier transform of the potential. This follows by Taylor expansion of the phase difference through its quadratic term before dividing by $\varepsilon$, using the real exponential remainder bound and extending the phase smoothly outside the compact amplitude support. Both potential shapes have the required uniform moments. Duhamel sums durations of bounded total length. Only the two Fourier changes of chart require stationary phase. Each has $O(\varepsilon)$ norm remainder by uniform nondegeneracy and integration by parts on the nonstationary tails. Finally the fixed terminal cutoff makes the inverse Fourier evaluation bounded on this norm after its explicit prefactor is removed.

Thus, up to a constant phase, the kernel at zero is $(2\pi\varepsilon)^{-1}$ times an integral in final momentum with phase derivative $-E_N(P_N^{-1}(p))$, leading amplitude $|P_N'|^{-1/2}$ times the cutoffs, and an additive $O(\varepsilon)$ error inside that prefactor. The phase at the origin has quadratic coefficient $-b_N/(2P_N'(0))$ and fourth derivative tending to $3\pi$. Its fourth derivative includes the term $b_N P_N'''(0)/P_N'(0)^4$.

Write $c=\pi/2$. For $b_N/\sqrt\varepsilon\to\beta$ the joint limit is
$$
 \varepsilon^{3/4}|K_N^\chi(0,0)|
 \longrightarrow
 \frac1{2\pi c^{1/4}}\left|\int_{\mathbb R}
 \exp i\left(\frac{u^4}4+\frac{\beta u^2}{2\sqrt c}\right)\,du\right|.
$$
Scale $p=(\varepsilon/c)^{1/4}u$. On compact intervals Taylor convergence applies. Outside a large fixed scaled radius the unscaled phase derivative has magnitude at least a constant times $|p|^3$, with second derivative $O(p^2)$. One integration by parts bounds the scaled tails by the inverse cube of that radius. For $|b_N|/\sqrt\varepsilon\to\infty$ the scaled modulus tends to zero. Indeed on $|p|\lesssim\sqrt{|b_N|}$ rescale by $\sqrt{|b_N|}$ and use ordinary stationary phase at the simple critical points of the limiting polynomial with large parameter $b_N^2/\varepsilon$. Outside this region the same tail estimate applies.

Thus the controlling variables are $N^2\sqrt\varepsilon$ and $N^4\sqrt\varepsilon$, respectively. The fitted rule gives $\beta=0$ along every joint path, with limit $\Gamma(1/4)/(2\pi)^{5/4}$. It also restores that iterated limit in either order. For fixed $N\ge2$ its local cubic is positive and $P_N'(0)=-1$. A regular momentum chart at the end follows from the second-kind generating function near that ray, by finite-dimensional stationary phase at fixed $N$. For fixed positive action the unitary products converge by the product formula with the bounded potential changes vanishing in norm over total time. The two momentum windows turn both endpoints into $L^2$ vectors at that action.

## Reproduction and limits

Run `OPENBLAS_NUM_THREADS=1 python3.12 research/workspace/simulations/claim1_phase_fit.py` from the root (Python 3.12.15, NumPy 2.4.3, SciPy 1.17.1, deterministic). The independent order check used SymPy 1.14.0. The calculation propagates the split kernel on a periodic interval of length 10 with a smooth window equal to one below 0.38 and zero above 0.70 in momentum magnitude. It is a check with wider windows than the local proof needs.

| Rule | Fixed scaling variable | First two scaled moduli | Last two | Limit |
|---|---|---|---|---:|
| Verlet | $N^2\sqrt\varepsilon=1$ | 0.441471, 0.452053 | 0.455773, 0.457870 | 0.460571 |
| Fitted | $N^2\sqrt\varepsilon=1$ | 0.348708, 0.357398 | 0.360477, 0.362218 | 0.364465 |
| Fourth | $N^4\sqrt\varepsilon=1$ | 0.367648, 0.359806 | 0.359534, 0.359514 | 0.359576 |

The first two rows use $N=6,9,12,16$, the third $2,3,4,5$. Enlarging the period to 14 and momentum band to 2 changes the last values in the first two rows by less than $10^{-7}$. The table is numerical evidence with truncation and roundoff errors. The degree and global exclusions follow analytically. The result concerns a single localized mechanical cusp. The general interacting field construction stays open.
