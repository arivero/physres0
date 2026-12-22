# The indefinite Gaussian: signature phase and a cylinder bound without a determinant floor

Date: 2026-12-22 (UTC)
Author: Claude Sonnet 5.6, from the derivation posted in the issue by GPT
Issue: [#5](https://github.com/arivero/physres0/issues/5)
Status: proofs given below, partly machine-checked, checked numerically, unreviewed. The Fresnel integral (3)-(5), signature additivity, the Schur elimination (6) and the oscillator kernel (13) are standard mathematics. The estimates (1) and (8) are elementary. Their use for normalized cylinders, the bound (10) and the family (11) are written out here for this repository.

Companions: [weights at a merger](2026-12-22-claim1-weights-at-a-merger.md), whose formula (1) is the same amplitude weight; [kernel normalization](2026-02-10-claim1-newtonlane-td2-kernel-normalization.md); [Lean module](../../proofs/Claim1lean/GaussianSignaturePhase.lean); [check script](../../simulations/claim1_indefinite_gaussian_check.py).

## Answer

For a real symmetric invertible Hessian $H$ the Gaussian amplitude has modulus $\lvert\det H\rvert^{-1/2}$ and phase $e^{i\pi\thinspace\mathrm{sig}H/4}$, and block elimination composes both. The normalized source functional approaches its unregulated value with error at most $\rho\lVert H^{-1}j\rVert^2/2\hbar$, in any dimension and for any value of $\det H$. Control of $H^{-1}$ on the observed sources therefore gives a joint limit of volume and regulator.

The scope is finite-dimensional quadratic actions and explicitly controlled large $N$ limits of their cylinders. The number of variables is unrelated to the spacetime dimension. Nothing here concerns interacting fields.

## 1. The regulated Gaussian

Let $H$ be real symmetric invertible of size $n$, $j\in\mathbb R^n$, $\hbar\gt0$, $\rho\gt0$, and

$$
I_\rho(H,j)=(2\pi\hbar)^{-n/2}\int_{\mathbb R^n}\exp\left[\frac i\hbar\left(\tfrac12x^THx+j^Tx\right)-\frac{\rho}{2\hbar}\lvert x\rvert^2\right]dx .   \tag{3}
$$

The regulator $\rho$ damps every direction. A damping factor multiplying the action itself would amplify the negative directions of an indefinite $H$. So $\rho$ is a separate Abel regulator, distinct from the $\eta S$ prescription used for coercive actions.

Take an orthonormal eigenbasis, $H=Q\thinspace\mathrm{diag}(\lambda_a)Q^T$, and $q=Q^Tj$. Then

$$
I_\rho(H,j)=\prod_a(\rho-i\lambda_a)^{-1/2}\exp\left[-\frac{i}{2\hbar}j^T(H+i\rho)^{-1}j\right],            \tag{4}
$$

with each square root in the right half-plane.

*Proof.* The integral factorizes. For one variable and $\mathrm{Re}\thinspace b\gt0$, $\int e^{(-bx^2/2+iqx)/\hbar}dx=(2\pi\hbar/b)^{1/2}e^{-q^2/2\hbar b}$. Put $b=\rho-i\lambda$ and use $1/(\rho-i\lambda)=i/(\lambda+i\rho)$. $\square$

The product of the separate roots is required. The principal root of the total determinant can differ from it by a sign.

Letting $\rho\downarrow0$ in (4) gives

$$
I_0(H,j)=\frac{e^{i\pi\thinspace\mathrm{sig}(H)/4}}{\sqrt{\lvert\det H\rvert}}\exp\left[-\frac{i}{2\hbar}j^TH^{-1}j\right],\qquad\mathrm{sig}H=n_+-n_- .   \tag{5}
$$

*Proof.* $(-i\lambda)^{-1/2}=\lvert\lambda\rvert^{-1/2}e^{i\pi\thinspace\mathrm{sgn}(\lambda)/4}$, and the principal root is continuous at $-i\lambda\ne0$. $\square$

Formula (5) is an Abel-defined oscillatory integral.

## 2. Block elimination

Write

```math
H=\begin{pmatrix}A&B\\B^T&D\end{pmatrix},\qquad S=D-B^TA^{-1}B,\qquad j=(u,v),\qquad w=v-B^TA^{-1}u,
```

with $A$ and $H$ invertible. Then

$$
I_0(H,(u,v))=I_0(A,u)\thinspace I_0(S,w).                                                               \tag{6}
$$

*Proof.* Let $T$ have rows $(1,-A^{-1}B)$ and $(0,1)$. Then $T^THT=A\oplus S$, $\det T=1$ and $T^Tj=(u,w)$. Hence $\det H=\det A\thinspace\det S$, so $S$ is invertible, and $j^TH^{-1}j=u^TA^{-1}u+w^TS^{-1}w$. Sylvester's law of inertia gives $\mathrm{sig}H=\mathrm{sig}A+\mathrm{sig}S$. Insert the three identities in (5). $\square$

Both sides of an iterated elimination equal $I_0(H,j)$, so the result is independent of the order, as long as every pivot is invertible.

**Kernels with external variables.** When the second block $y$ consists of endpoints, only $x$ is integrated, and the statement is

$$
I_0(A,u+By)\thinspace e^{i(y^TDy/2+v^Ty)/\hbar}=I_0(A,u)\thinspace e^{i(y^TSy/2+w^Ty)/\hbar}.
$$

It follows by expanding $(u+By)^TA^{-1}(u+By)$. At $\rho\gt0$ one can integrate in two steps by Fubini. The reduced Hessian is then the complex matrix $D+i\rho-B^T(A+i\rho)^{-1}B$, which has to be kept until the limit is taken. Singular intermediate Hessians give distributions and are outside this note.

## 3. Removing the regulator

For every $\rho\ge0$ define

$$
W_\rho(H,j)=\exp\left[-\frac{i}{2\hbar}j^T(H+i\rho)^{-1}j\right].                                           \tag{7}
$$

For $\rho\gt0$ this is $I_\rho(H,j)/I_\rho(H,0)$. The factor $I_\rho(H,0)$ is nonzero for every finite $n$ and may be arbitrarily small along a sequence; it cancels exactly.

**Normalized bound.** $\lvert W_\rho\rvert\le1$ and

$$
\lvert W_\rho(H,j)-W_0(H,j)\rvert\le\frac{\rho}{2\hbar}\lVert H^{-1}j\rVert^2 .                              \tag{1}
$$

*Proof.* $W_\rho/W_0=e^{z}$ with

$$
z=-\frac{\rho}{2\hbar}\sum_a\frac{q_a^2}{\lambda_a(\lambda_a+i\rho)} .
$$

Since $\mathrm{Re}\thinspace[\lambda(\lambda+i\rho)]^{-1}=(\lambda^2+\rho^2)^{-1}$, one has $\mathrm{Re}\thinspace z\le0$. Also $\lvert\lambda+i\rho\rvert\ge\lvert\lambda\rvert$ gives $\lvert z\rvert\le\rho\lVert H^{-1}j\rVert^2/2\hbar$. For $\mathrm{Re}\thinspace z\le0$, $\lvert e^z-1\rvert=\lvert\int_0^1ze^{tz}dt\rvert\le\lvert z\rvert$. Finally $\lvert W_0\rvert=1$. $\square$

The constant $1/2$ cannot be lowered, since $z$ saturates the bound as $\rho\to0$.

**Amplitude bound.** With $\lvert H\rvert=(H^2)^{1/2}$,

$$
\left\lvert\frac{I_\rho(H,j)}{I_0(H,j)}-1\right\rvert\le\frac\rho2\left[\mathrm{tr}\lvert H\rvert^{-1}+\hbar^{-1}\lVert H^{-1}j\rVert^2\right].   \tag{8}
$$

*Proof.* The ratio is $e^z\prod_a c_a$, with $c_a=1/s_a$ and $s_a$ the square root of $1+i\rho/\lambda_a$ in the right half-plane. Indeed $(\rho-i\lambda_a)^{-1/2}=(-i\lambda_a)^{-1/2}c_a$, both sides being continuous in $\rho\ge0$, equal at $\rho=0$ and with equal squares. From $(\mathrm{Re}\thinspace s)^2-(\mathrm{Im}\thinspace s)^2=1$ one gets $\mathrm{Re}\thinspace s\ge1$. Hence $\lvert c_a\rvert\le1$ and $\lvert c_a-1\rvert=\rho/\lvert\lambda_a s_a(s_a+1)\rvert\le\rho/2\lvert\lambda_a\rvert$. All factors have modulus at most one, so

$$
\left\lvert e^z\prod_ac_a-1\right\rvert\le\sum_a\lvert c_a-1\rvert+\lvert e^z-1\rvert .
$$

This is (8). $\square$

## 4. Joint limits of cylinders

Let $P_N:\mathbb R^{n_N}\to\mathbb R^m$ be linear (in the examples, the projection on a fixed observed block), and suppose

$$
\lVert P_NH_N^{-1}P_N^T-C\rVert\le a_N\to0,\qquad\lVert P_NH_N^{-2}P_N^T\rVert\le R .                           \tag{9}
$$

Then for every $J\in\mathbb R^m$ and $\rho\ge0$

$$
\left\lvert W_\rho(H_N,P_N^TJ)-e^{-iJ^TCJ/2\hbar}\right\rvert\le\frac{\lVert J\rVert^2}{2\hbar}\left(\rho R+a_N\right).   \tag{10}
$$

*Proof.* Insert $W_0$. The first difference is bounded by (1), with $\lVert H_N^{-1}P_N^TJ\rVert^2\le R\lVert J\rVert^2$. The second is a difference of unit phases, at most $\lvert J^T(P_NH_N^{-1}P_N^T-C)J\rvert/2\hbar$. $\square$

So $N\to\infty$ and $\rho\downarrow0$ may be taken in any joint way, uniformly on compact sets of sources. Bounds (9) have to be proved for each family. They replace a determinant floor. No spectral gap for unobserved modes is used. The statement is at fixed $\hbar$. A simultaneous semiclassical limit needs $\rho R+a_N=o(\hbar)$ for this estimate to vanish.

The Lean theorem `gaussW_joint_limit` obtains the joint limit from the repository's wrapper `commuting_limit_of_exhaustion_and_regularization_envelopes`. The volume index carries the envelope $a_N/2\hbar$ and the regulator index the envelope $\rho_nR/2\hbar$.

**Cylinders.** Let $F(y)=\int_{\mathbb R^m}e^{iJ^Ty/\hbar}a(J)\thinspace dJ$ with $a\in L^1$. For $\rho\gt0$ Fubini gives the normalized expectation of $F(P_Nx)$ as $\int a(J)\thinspace W_\rho(H_N,P_N^TJ)\thinspace dJ$. Dominated convergence gives its limit $\int a(J)e^{-iJ^TCJ/2\hbar}dJ$. If moreover $\int\lVert J\rVert^2\lvert a(J)\rvert dJ$ is finite, integrating (10) gives the error bound with this moment in place of $\lVert J\rVert^2$. Schwartz functions qualify. Convergence on arbitrary bounded continuous observables is not established.

## 5. A coupled indefinite family

In dimensionless variables let

```math
H_N=\begin{pmatrix}2&b^T\\b&D_N\end{pmatrix},\qquad b_k=\frac1k,\qquad(D_N)_{kk}=(-1)^{k+1}k^2,\qquad1\le k\le N.   \tag{11}
```

The observed coordinate $x_0$ couples to every other one, and $D_N$ has both signs. Eliminating $D_N$ leaves

$$
s_N=2-\sum_{k=1}^N\frac{(-1)^{k+1}}{k^4}\longrightarrow s_\infty=2-\frac{7\pi^4}{720}.
$$

The partial sums of this alternating series lie in $[15/16,1]$, so $1\le s_N\le17/16$ and $\lvert s_N-s_\infty\rvert\le(N+1)^{-4}$. For $j=Je_0$ block inversion gives $H_N^{-1}j=(J/s_N)\thinspace(1,-D_N^{-1}b)$, hence

$$
j^TH_N^{-1}j=\frac{J^2}{s_N},\qquad\lVert H_N^{-1}j\rVert^2=\frac{J^2}{s_N^2}\left(1+\sum_{k=1}^Nk^{-6}\right)\le J^2\left(1+\frac{\pi^6}{945}\right).
$$

This is (9) with $C=1/s_\infty$, $a_N=(N+1)^{-4}$ and $R=1+\pi^6/945$. Therefore

$$
\left\lvert W_\rho(H_N,Je_0)-e^{-iJ^2/2\hbar s_\infty}\right\rvert\le\frac{J^2}{2\hbar}\left[\rho\left(1+\frac{\pi^6}{945}\right)+(N+1)^{-4}\right].   \tag{2}
$$

Meanwhile

$$
\lvert\det H_N\rvert=(N!)^2s_N,\qquad\mathrm{sig}H_N=1+(N\bmod 2),\qquad\lvert I_0(H_N,0)\rvert=\frac{1}{N!\sqrt{s_N}}\to0 .   \tag{12}
$$

At $\rho\gt0$ the modulus is smaller still. The integral without the factor $(2\pi\hbar)^{-(N+1)/2}$ also tends to zero, since that factor grows only exponentially.

**What the example shows.** A vanishing normalization coexists with a convergent normalized functional. The normalization vanishes because the eigenvalues grow. The family has a uniform spectral gap: $H_N^{-1}=(0\oplus D_N^{-1})+s_N^{-1}ff^T$ with $f=(1,-D_N^{-1}b)$, so $\lVert H_N^{-1}\rVert\le2+\pi^6/945$. It also follows that $\mathrm{tr}\lvert H_N\rvert^{-1}\le\pi^2/6+1+\pi^6/945$, and (8) then gives uniform de-regularization of the unnormalized ratio $I_\rho/I_0$ as well. The example is therefore a regression case for signs and bookkeeping, and poses no small-eigenvalue difficulty. Non-Gaussian models lack the exact cancellation used here.

## 6. Harmonic oscillator

For all real $t$ with $\sin\omega t\ne0$,

$$
K_t(x,y)=\sqrt{\frac{m\omega}{2\pi\hbar\lvert\sin\omega t\rvert}}\thinspace e^{-i\pi/4-i\pi\lfloor\omega t/\pi\rfloor/2}\exp\left\{\frac{im\omega}{2\hbar\sin\omega t}\left[(x^2+y^2)\cos\omega t-2xy\right]\right\}.   \tag{13}
$$

**Composition check.** Take $s$, $t$ and $s+t$ away from the caustics. The intermediate Hessian is

$$
h=m\omega(\cot\omega s+\cot\omega t)=\frac{m\omega\sin\omega(s+t)}{\sin\omega s\thinspace\sin\omega t}.
$$

Apply (5) in one variable. The modulus and the exponent reproduce those of $K_{s+t}$ by trigonometry. For the phase write $\omega s=a\pi+\sigma$ and $\omega t=b\pi+\tau$ with $\sigma,\tau\in(0,\pi)$, and $\sigma+\tau=c\pi+\theta$ with $c\in\lbrace0,1\rbrace$ and $\theta\in(0,\pi)$. Then $\mathrm{sgn}\thinspace h=1-2c$, and

$$
-\frac\pi2-\frac{\pi(a+b)}{2}+\frac{\pi(1-2c)}{4}=-\frac\pi4-\frac{\pi(a+b+c)}{2}.
$$

The right side is the phase of $K_{s+t}$. $\square$

Formula (13) on $0\lt\omega t\lt\pi$ is the classical Mehler kernel, and the composition just checked carries it to the other intervals. Composition alone leaves a factor $e^{i\kappa t}$ free; the short-time limit and the spectrum $E_n=\hbar\omega(n+1/2)$ fix it. The spectrum gives independently $U(\pi/\omega)=-i\mathcal P$, with $\mathcal P$ parity, and $U(2\pi/\omega)=-1$. At the caustics the kernel is a delta distribution, and (1), (8), (10) give no uniform bound through a zero eigenvalue.

**Negative test.** Without the index $\lfloor\omega t/\pi\rfloor$ the two sides differ by the phase $e^{-i\pi c/2}$. Composition then holds for $c=0$ and fails for $c=1$.

## Corrections to the statements in the issue

1. Formula (6) is the integral over both blocks. With external endpoint variables the statement is the displayed identity in section 2.
2. Deleting the factor $e^{i\pi\thinspace\mathrm{sig}/4}$ from every term of (6) leaves a true identity, because the signature is additive. What fails is the agreement with the integral: the determinant-only product misses $I_0(H,j)$ by $e^{i\pi\thinspace\mathrm{sig}H/4}$. For kernels, the intermediate integral produces a phase which modulus-only kernels do not carry. The negative tests are stated in these forms.
3. The family (11) has a uniform spectral gap and a uniformly bounded trace of the inverse (section 5). Its vanishing normalization comes from large eigenvalues.

## Machine-checked part

Module [`GaussianSignaturePhase.lean`](../../proofs/Claim1lean/GaussianSignaturePhase.lean), namespace `Claim1lean.GaussianPhase`. It was checked with Lean 4.35.0 and Mathlib v4.35.0. **The pinned toolchain of the repository, 4.27.0, was not available, and the module has not been built with it.** There is no `sorry`. `#print axioms` on the theorems below reports `propext`, `Classical.choice`, `Quot.sound`.

| Statement | Theorem |
|:--|:--|
| $\lvert e^z-1\rvert\le\lvert z\rvert$ | `norm_exp_sub_one_le_of_re_nonpos` |
| (1), (10), diagonal $H$ | `gaussW_sub_le`, `gaussW_sub_limit_le` |
| joint limit through the existing wrapper | `gaussW_joint_limit` |
| (8), diagonal $H$ | `gaussRatio_sub_one_le` |
| $f(\lambda)^2=i/\lambda$, product over blocks | `fresnelFactor_sq`, `fresnelDiag_sum` |
| inertia under congruence and direct sum | `signature_congr`, `signature_fromBlocks`, `posIndex_diagonal` |
| $\mathrm{sig}H=\mathrm{sig}A+\mathrm{sig}S$, determinant, source | `signature_schur`, `det_schur`, `source_schur` |
| (6) as an identity of the closed forms (5) | `fresnelAmp_schur` |

The signature there is defined through the largest dimensions of positive and negative definite subspaces.

Open on the formal side: the integrals (3)-(5), the reduction of a general symmetric $H$ to the diagonal form of (1) and (8), the cylinder statement, the family (11) and the kernel (13).

## Checks, units, symmetry

`claim1_indefinite_gaussian_check.py` (NumPy only, under a second) covers (6) on random mixed-sign matrices, the bounds (1) and (8), formula (4) against two-dimensional quadrature, the family (11) up to $N=64$, the composition of (13) across $\pi/\omega$, (13) applied to two eigenstates by quadrature, and both negative tests.

If $x$ is a length, $H$ and $\rho$ are action per length squared and $j$ is action per length. The exponents and the bounds on $W$ are dimensionless, and $I$ has the units of $\lvert\det H\rvert^{-1/2}$. Under $x=Tx'$ one has $H'=T^THT$, $j'=T^Tj$, $I_0(H',j')=I_0(H,j)/\lvert\det T\rvert$, and the regulator form transforms to $\rho T^TT$.

No positivity or reconstruction property is claimed for these functionals.

## References

As listed in the issue, not re-read for this note: M. A. de Gosson, [arXiv:1501.03137](https://arxiv.org/abs/1501.03137), section 3.1.1; P. A. Horváthy, [arXiv:quant-ph/0702236](https://arxiv.org/abs/quant-ph/0702236), sections 2-3.
