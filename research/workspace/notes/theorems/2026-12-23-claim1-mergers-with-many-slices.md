# Mergers of classical paths with many time slices

Date: 2026-12-23 (UTC)
Author: Claude Opus 5.6
Issue: [#9](https://github.com/arivero/physres0/issues/9)
Status: derived by hand, rederived by Claude Sonnet 5.6, checked numerically, unreviewed by persons. The uniform estimate for many slices is Fujiwara's theorem. The integrals at a fold and at a cusp are standard. The scaling laws in the number of slices and the example are written out here for this repository.

Companions: [weights at a merger](2026-12-22-claim1-weights-at-a-merger.md), which defines the four weights and the function $P$ in its equations (3) and (4); [check script](../../simulations/claim1_merger_many_slices_check.py).

## Answer

Take $N$ steps $\Delta=T/N$, fixed ends $a$ and $b$, and

$$
 S_N=\sum_{j=0}^{N-1}\left[\frac{m(x_{j+1}-x_j)^2}{2\Delta}-\Delta\thinspace V(x_j)\right],\qquad
 K_N=\left(\frac m{2\pi i\varepsilon\Delta}\right)^{N/2}\int e^{iS_N/\varepsilon}\thinspace dx_1\cdots dx_{N-1}.
$$

The stationary points are Newton's polygons. Let $V$ have bounded derivatives of every order $\ge1$.

| Weight | End without merger | At a merger of the curve | Average over the end |
|:--|:--|:--|:--|
| degree | converges | converges | converges |
| count | converges | wrong limit: 3 for every large $N$ against 1 in the example | converges |
| delta | converges | of order $N$ or zero at a fold, of order $N^2$ at the cusp of the example | converges |
| amplitude | converges; its phase too if $N^2\varepsilon\to\infty$, apart from a factor of the ends | depends on the order of the limits | its square converges to the delta weight |

**A refinement displaces the merger by a distance of order $1/N^2$.** At the point where the curve has its merger, a finite polygon sees separate paths or none. Refinement first gives the amplitude of the merger, of order $\varepsilon^{-2/3}$ at a fold and $\varepsilon^{-3/4}$ at a cusp. Zero action first gives the regular order $\varepsilon^{-1/2}$ or less. One formula covers both limits, with constants independent of $N$. Its variable is $N^2\varepsilon^{2/3}$ at a fold and $N^2\varepsilon^{1/2}$ on the axis of a cusp. The joint limit is that of refinement first if this variable tends to infinity, and that of zero action first if it tends to zero.

## 1. One function of the initial velocity

Start a polygon with $x_0=a$ and $x_1=a+\Delta v-\frac{\Delta^2}{2m}V'(a)$. This is the scheme of Störmer and Verlet for a body with the initial velocity $v$. Let $E_N(v)=x_N$ be its end and $P_N(v)=m(x_N-x_{N-1})/\Delta-\frac\Delta2V'(x_N)$ its final momentum. For the curve write $E(v)$ and $P(v)$. The polygons from $a$ to $b$ are the solutions of $E_N(v)=b$. Four facts are used.

1. With the recursion of the ticket $E_N'(v)=\Delta\thinspace y_N$. The Hessian determinant of $S_N$ is $(m/\Delta)^{N-1}y_N$, and its Morse index is the number of changes of sign in $y_1,\ldots,y_N$.
2. If $\lvert V'\rvert\le F$, then for every $N$

$$
 \lvert E_N(v)-a-Tv\rvert\le\frac{FT^2}{2m} .                                                     \tag{1}
$$

3. On bounded sets of $v$ the functions $E_N,P_N$ and all their derivatives converge to those of the curve, with an error at most $C/N^2$.
4. The map from the initial to the final data preserves the area. So $E_N'$ and $P_N'$ never vanish together.

*Proof.* The recursion for $\partial x_j/\partial x_1$ gives 1, with Jacobi's rule for the signs of the leading minors. Summing the steps gives $x_N=a+Tv-\frac{\Delta^2}m\left[\frac N2V'(a)+\sum_{j\ge1}(N-j)V'(x_j)\right]$, hence 2. The derivatives with respect to $v$ obey the same scheme for the variational equations. It has second order, hence 3. Each step is a product of shears, hence 4. $\square$

The normalized delta weight is $\sum_i1/\lvert E_N'(v_i)\rvert$, the degree is $\sum_i\mathrm{sgn}\thinspace E_N'(v_i)$, and a path contributes $(m/2\pi\varepsilon\lvert E_N'\rvert)^{1/2}$ to the modulus of the amplitude.

**Proposition 1 (ends without merger).** Let $E'\ne0$ at all solutions of $E(v)=b$. For large $N$ each solution has exactly one polygon within $C/N^2$, and there are no others. The count, the degree and the delta weight converge with the error $C/N^2$. The degree is $1$.

*Proof.* By (1) all solutions lie within $FT/2m$ of $(b-a)/T$. There $E_N\to E$ with the first derivative. By (1) $E_N$ also runs from $-\infty$ to $\infty$. $\square$

## 2. Many slices as a fixed number of blocks

**Theorem 2 (Fujiwara).** Let $V$ have bounded derivatives of every order $\ge2$. There is a time $\delta\gt0$ such that for all $n$ and $\tau=n\Delta\lt\delta$

$$
 K_n(x,y)=\left(\frac m{2\pi i\varepsilon\tau}\right)^{1/2}D_n(x,y)^{-1/2}\thinspace e^{iS_n(x,y)/\varepsilon}\left[1+\varepsilon\thinspace r_n(x,y)\right]\qquad(\varepsilon\le\varepsilon_0),
$$

where $S_n(x,y)$ is the action of the single polygon from $y$ to $x$ and $\varepsilon_0$ is a fixed action. The derivatives of $r_n$, of $D_n$, and those of $S_n$ from the second order on, have bounds that do not depend on $n$ and $\varepsilon$.

This is Theorem 2 with Propositions 2.5 and 2.8 of [Fujiwara 1991](https://doi.org/10.1017/S0027763000003780) (passages). Divide $T$ into $M$ blocks shorter than $\delta$, with $M$ fixed. Then $K_N(b,a)$ is an integral over the $M-1$ places $q$ between the blocks. Its phase converges with all derivatives on bounded sets, and its amplitude is bounded with all derivatives, uniformly in $N$. Statements on oscillatory integrals in a fixed dimension, with constants that depend on finitely many derivatives, are therefore uniform in $N$. In particular the terms of Proposition 1 have relative errors $C\varepsilon$ with $C$ independent of $N$. The sum $S_N$ counts the potential at the left end only. Without the factor $\exp[i\Delta(V(b)-V(a))/2\varepsilon]$, which is common to all paths, their phases follow those of the curve if $N^2\varepsilon\to\infty$. From here on $K_N$ stands for the kernel without this factor.

## 3. The soft mode

Let paths merge at $v_c$, that is $E'(v_c)=0$, and let $\chi$ be a cutoff around this path in the places $q$. Write $K_N^\chi$ for its part of the amplitude. By fact 4 $P'(v_c)\ne0$. So the paths near $v_c$ are told apart by their final momentum. In the integral for the amplitude $\hat K_N(p)$ of the final momentum the stationary point is regular. With $\hat K_N=g_N(p)\thinspace e^{iG_N(p)/\varepsilon}$ one gets

$$
 K_N^\chi(b)=\frac1{\sqrt{2\pi\varepsilon}}\int g_N(p)\thinspace e^{i(pb+G_N(p))/\varepsilon}\thinspace dp,\qquad
 G_N'(p)=-E_N(v),\quad p=P_N(v),                                                                     \tag{2}
$$

with $\lvert g_N\rvert=\left(m/2\pi\varepsilon\lvert P_N'\rvert\right)^{1/2}(1+O(\varepsilon))$. **All variables but the final momentum have been eliminated with constants independent of $N$.** One mode is soft because the eigenvalues of $-m\thinspace d^2/dt^2-V''(x(t))$ with fixed ends are simple.

**Theorem 3 (fold).** Let $E'(v_c)=0\ne E''(v_c)$. For large $N$ there is one point $v_c^N$ near $v_c$ with $E_N'(v_c^N)=0$, and $b_N=E_N(v_c^N)$ differs from $b_c=E(v_c)$ by at most $C/N^2$. With derivatives taken at $v_c^N$ put

$$
 C_N=\left(\frac{2\thinspace m^{3/2}\lvert P_N'\rvert^{1/2}}{\lvert E_N''\rvert}\right)^{1/3},\qquad
 \zeta=-\mathrm{sgn}(E_N'')\left(\frac{2P_N'^2}{\lvert E_N''\rvert}\right)^{1/3}\frac{b-b_N}{\varepsilon^{2/3}} .
$$

Then for $\lvert b-b_N\rvert\le R\thinspace\varepsilon^{2/3}$

$$
 \varepsilon^{2/3}\lvert K_N^\chi(b)\rvert=C_N\lvert\mathrm{Ai}(\zeta)\rvert+O(\varepsilon^{1/3}),       \tag{3}
$$

and the constant in the error depends on $R$ and not on $N$.

*Proof.* With $t=p-P_N(v_c^N)$ the phase in (2) is a constant plus $(b-b_N)t-c\thinspace t^3/3+O(t^4)$, where $c=E_N''/2P_N'^2$. Put $t=\varepsilon^{1/3}s$ and use $\int e^{i(\xi s-cs^3/3)}ds=2\pi\lvert c\rvert^{-1/3}\mathrm{Ai}(-\mathrm{sgn}(c)\thinspace\xi\lvert c\rvert^{-1/3})$. The phases for different $N$ form a convergent sequence in all derivatives, so the error is uniform. $\square$

In a fixed neighbourhood of $b_c$ the uniform expansion of [Chester, Friedman and Ursell](https://doi.org/10.1017/S0305004100032655) (metadata) replaces (3). Its constants do not depend on $N$ for the same reason.

**Theorem 4 (cusp).** Let $E'(v_c)=E''(v_c)=0\ne E'''(v_c)$. Let $v_c^N$ be the zero of $E_N''$ near $v_c$, take $b=E_N(v_c^N)$, the axis of the cusp, and put

$$
 q=\frac{E_N'''}{6P_N'^3},\qquad \tau=-\mathrm{sgn}(q)\thinspace\frac{E_N'}{P_N'\sqrt{\lvert q\rvert\varepsilon}}
$$

at $v_c^N$. Then for $\lvert\tau\rvert\le R$, uniformly in $N$,

$$
 \varepsilon^{3/4}\lvert K_N^\chi\rvert=\frac1{2\pi}\left(\frac m{\lvert P_N'\rvert}\right)^{1/2}\lvert q\rvert^{-1/4}\thinspace\lvert P(\tau)\rvert+O(\varepsilon^{1/4}) .                                                        \tag{4}
$$

The function $P$ on the right is the integral with Bessel functions of order $\pm\frac14$ of the companion note.

*Proof.* The phase is a constant minus $\left(\frac{E_N'}{2P_N'}t^2+\frac q4t^4\right)$, with corrections $O(\varepsilon^{5/4})$ for $t$ of order $\varepsilon^{1/4}$. Put $t=(\varepsilon/\lvert q\rvert)^{1/4}u$. $\square$

For $\lvert\tau\rvert\to\infty$ the left side of (4) tends to zero, uniformly in $N$. Near the merger the phase $\Phi$ in (2) has $\lvert\Phi''\rvert\ge c\lvert s\rvert$ or $\lvert\Phi'''\rvert\ge c\lvert s\rvert^{1/2}$ at every $t$, with $s=E_N'/P_N'$. The lemma of van der Corput then bounds the left side of (4) by $C\lvert\tau\rvert^{-1/6}$.

Off the axis the proof of (4) gives Pearcey's integral, with the second variable $(b-E_N(v_c^N))/\varepsilon^{3/4}$. If $E-b_c$ has a zero of order $k$ at $v_c$, the exponent is $k/(k+1)$.

## 4. The order of the limits

**Corollary 5.** At a fold let $N^2(b_N-b_c)\to\beta\ne0$. If $\varepsilon\to0$ and $N\to\infty$ with $N^2\varepsilon^{2/3}\to\lambda$, then at the merger of the curve

$$
 \varepsilon^{2/3}\lvert K_N^\chi(b_c)\rvert\to C\left\lvert\mathrm{Ai}\left(\frac\kappa\lambda\right)\right\rvert,\qquad
 \kappa=\mathrm{sgn}(E'')\thinspace\beta\left(\frac{2P'^2}{\lvert E''\rvert}\right)^{1/3},\qquad C=\lim C_N .
$$

The value for $\lambda=0$ is zero, by the uniform expansion. Refinement first gives $C\thinspace\mathrm{Ai}(0)$, and zero action first gives $0$. At $b_c$ the merging pair consists of two polygons if $\beta E''\lt0$ and of none if $\beta E''\gt0$. Its degree is zero in both cases. Its delta weight is $N\sqrt{2/\lvert\beta E''\rvert}$ or zero.

**Example.** Let $m=1$, $V=-\frac12\mathrm{sech}^2x$ and $a=0$. The energy law for $u=\sinh x$ reads $\dot u^2=v^2-(1-v^2)u^2$, so

$$
 E(v)=\mathrm{arsinh}\left(\frac{v\sin\Omega T}\Omega\right),\qquad\Omega=\sqrt{1-v^2} .                     \tag{5}
$$

At $T=\pi$ this is $E=\frac\pi2v^3+O(v^5)$, a cusp at $b=0$. The only path from $0$ to $0$ is the body at rest. For $N\ge2$ slices the linear recursion at $v=0$ gives

$$
 E_N'(0)=\Delta\thinspace\frac{\sin N\theta}{\sin\theta}=-\frac{\pi^3}{24N^2}+O(N^{-4}),\qquad 2\sin\frac\theta2=\Delta=\frac\pi N .
$$

So $E_N$ decreases at $v=0$, and by (1) it has two more zeros at least. For large $N$ there are exactly two, since $E'''\ne0$ at $v=0$ and $E$ has no other zero. **For every large $N$ three polygons lead from $0$ to $0$ in the time $\pi$: rest, and two that swing with $v=\pm\frac\pi{\sqrt{12}\thinspace N}$ to leading order.** The count is $3$ against $1$. The degree is $-1+1+1=1$. The delta weight is $48N^2/\pi^3$ to leading order. For the amplitude the two orders give

$$
 \lim_{\varepsilon\to0}\lim_{N\to\infty}\varepsilon^{3/4}\lvert K_N(0,0)\rvert=\frac{\Gamma(1/4)}{(2\pi)^{5/4}}=0.3645,\qquad
 \lim_{N\to\infty}\lim_{\varepsilon\to0}\varepsilon^{3/4}\lvert K_N(0,0)\rvert=0,
$$

and (4) with $\tau=\frac{\sqrt2\thinspace\pi^{5/2}}{24}\thinspace\frac1{N^2\varepsilon^{1/2}}$ joins them.

For $T=4$ the same potential has a fold at $v_c=0.39838$, $b_c=-0.216850$, with $\beta=-0.79337$. The table gives $\varepsilon^{2/3}\lvert K_N^\chi(b_c)\rvert$ at $\varepsilon=10^{-5}$, from the propagator of $N$ slices with a smooth window in the initial momentum around the merging paths, and from (3):

| $N$ | $\zeta$ | propagator | formula (3) |
|--:|--:|--:|--:|
| 16 | $-5.368$ | 0.09689 | 0.09480 |
| 32 | $-1.339$ | 0.37158 | 0.37144 |
| 64 | $-0.335$ | 0.32347 | 0.32344 |
| 128 | $-0.084$ | 0.27750 | 0.27748 |
| $\infty$ | $0$ | | 0.26158 |

## 5. Averages over the end point

**Proposition 6.** For a smooth $\varphi$ with compact support, uniformly in $N$ and through all mergers,

$$
 \int\varphi(b)\sum_{E_N(v_i)=b}\frac1{\lvert E_N'(v_i)\rvert}\thinspace db=\int\varphi(E_N(v))\thinspace dv,\qquad
 \frac{2\pi\varepsilon}m\int\varphi(b)\thinspace\lvert K_N(b)\rvert^2\thinspace db=\int\varphi(E_N(v))\thinspace dv+O(\varepsilon) .
$$

The right sides differ from $\int\varphi(E(v))\thinspace dv$ by at most $C/N^2$.

*Proof.* The first equation is a change of variable. For the second one write $\lvert K_N\rvert^2$ as a double integral over the places $q,q'$ between the blocks. The phase is stationary where $q$ and $q'$ have the same final momentum at the same $b$, hence on the curve $q=q'$ of all polygons, with $v$ as parameter. Transversally the phase is nondegenerate by fact 4. Stationary phase in the fixed dimension $2M-2$ gives $\int\varphi(E_N(v))\thinspace J_N(v)\thinspace dv$. Here $J_N(v)$ is a continuous function of the linear parts of the $M$ block maps along the polygon. Where $E_N'(v)\ne0$ the square of the sum over paths shows $J_N=1$, and such linear parts are dense. The last statement is fact 3. $\square$

The same holds for the count with $\lvert E_N'(v)\rvert dv$ and for the degree with $E_N'(v)\thinspace dv$. So the delta weight is the average of the squared amplitude, and here the order of the limits plays no part.

## 6. All paths at once

For the linear attraction $V=\frac12m\omega^2x^2$ all formulas are exact. With $2\sin\frac\theta2=\omega\Delta$

$$
 E_N(v)=a\cos N\theta+v\thinspace\Delta\thinspace\frac{\sin N\theta}{\sin\theta} .
$$

After half a period, $T=\pi/\omega$, the curve has $E(v)=-a$ for every $v$. This is a merger of infinite order. The polygons have $E_N'=-e_N$ for all $v$, with $e_N=\pi^3/24\omega N^2+O(N^{-4})$. Each end $b$ is reached by one polygon with the delta weight $1/e_N$, and

$$
 K_N(b,a)=-i\left(\frac m{2\pi i\varepsilon e_N}\right)^{1/2}\exp\frac{im}{2\varepsilon e_N}\left[c\left(b+\frac ac\right)^2-\frac{a^2\sin^2N\theta}c\right],\qquad c=-\cos N\theta .
$$

At a fixed $b$ the modulus grows like $N\varepsilon^{-1/2}$. Apart from the phase $\exp(-i\pi^3m\omega a^2/48N^2\varepsilon)$ the amplitude tends to the distribution $-i\thinspace\delta(a+b)$ in either order of the limits. The phase tends to one if $N^2\varepsilon\to\infty$, and at fixed $N$ it has no limit. So where all paths merge the amplitude is a delta of unit modulus up to a phase, for the polygon as for the curve of the [zero-action note](https://github.com/arivero/chatpublic/blob/main/discussions/2026-12-23-zero-action/README.md).

## 7. Growing forces

Let $V=\frac14\lambda x^4$. For the paths with $\lvert v\rvert\le R$ the statements on their convergence, their folds and their cusps hold, since $V$ can be changed outside the region that they reach. Without such a cutoff the count and the delta weight diverge for $a=0$, and the degree alternates.

**Proposition 7.** At every regular end the degree of the polygons is $(-1)^{N-1}$. For $a=0$ the count and the delta weight tend to infinity with $N$.

*Proof.* $x_1$ is linear in $v$, and $x_{j+1}$ has the leading term $-\frac{\lambda\Delta^2}mx_j^3$. So $E_N$ is a polynomial of the odd degree $3^{N-1}$, and its leading coefficient has the sign $(-1)^{N-1}$. The curve is $x(t)=\mu X(\mu\kappa t)$ with $\kappa^2=\lambda/m$, $X''=-X^3$, $X(0)=0$, $X'(0)=1$ and $v=\mu^2\kappa$. Hence $E=\mu X(\mu\kappa T)$ takes every value infinitely often, and

$$
 E'(v)=\frac T2X'(\mu\kappa T)+\frac{X(\mu\kappa T)}{2\mu\kappa}
$$

is bounded by $\frac T2+O(v^{-1/2})$. At the large roots $\lvert X'\rvert\to1$, so $E'\ne0$ there. So infinitely many paths have a weight of at least about $2/T$. By Proposition 1 with a cutoff each of them has a polygon nearby. $\square$

The sign $(-1)^{N-1}$ is that of the leading coefficient, so the largest velocities fix it. The terms of the amplitude do not tend to zero, so the series over the classical paths diverges at every $\varepsilon$. The evolution operator still has a strong limit for $N\to\infty$ at fixed $\varepsilon$, by Trotter's formula.

## 8. Validation

* **Assumptions.** One body on a line. $V$ has bounded derivatives of every order $\ge1$ in sections 1 to 5. Section 6 is exact, and section 7 names its cutoff.
* **Units.** $\varepsilon$ is an action. In (3) $C_N$ has the dimension of $\varepsilon^{2/3}K_N$, where $K_N$ is an inverse length. $\zeta$ and $\tau$ are pure numbers.
* **Symmetry.** In the example $E_N$ is odd, so the cusp keeps its axis for every $N$.
* **Independent path.** The script propagates $N$ slices with fast Fourier transforms and compares with (3), (4) and (5). It uses numpy and scipy, has no random input and takes less than one minute.
* **Confidence.** High for the exact statements and for the scaling laws. The constants in the error terms are not computed.

## 9. What it means for the programme

Zero action and refinement meet at a merger, and there they compete. For a fixed positive action the refinement is harmless: the displaced merger falls inside the width $\varepsilon^{2/3}$ or $\varepsilon^{3/4}$ of the amplitude. The classical weights have no such width: at any finite $N$ their value at the merger of the curve is that of the polygons there. Refinement does not disturb the degree, nor the averages of count, delta and degree over the end.

| Result | Novelty judgment |
|:--|:--|
| **Uniform estimate in the number of slices** (Theorem 2) | **Known**, Fujiwara. |
| **Airy and Bessel forms of the propagator at a merger** | **Known** for the continuum, for example [Dangelmayr and Veit](https://doi.org/10.1016/0003-4916%2879%2990236-7) (metadata). |
| **Scaling variables $N^2\varepsilon^{2/3}$ and $N^2\varepsilon^{1/2}$, order of the limits** | **Not found, not searched systematically.** The proof combines known theorems. |
| **Three polygons for every large $N$ over one path at rest** | **Elementary**, own example. |
