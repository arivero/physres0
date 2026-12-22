# Claim 1 Phase AU: Lean Formalization Status and Priority Rule

Date: 2026-02-10 (US)

## Goal

Record the first machine-checked Lean formalization artifacts and lock validation priority.

## Lean Workspace

- Root: `research/workspace/proofs/`
- Toolchain:
  - `/Users/arivero/.elan/bin/lean`
  - `/Users/arivero/.elan/bin/lake`
- Dependency:
  - `mathlib` configured and fetched via `lake update`.

## Machine-Checked Modules (Current)

1. `Claim1lean/CInvariant.lean`
   - defines `Params`, `cParam`, and `tau`,
   - proves exact \(c\)-invariance under nonzero `tau` scaling,
   - proves `tau` composition and inverse structure,
   - proves observable invariance when observable depends only on `cParam`.
2. `Claim1lean/SmallKappaLipschitz.lean`
   - proves derivative-bound implies \(O(\kappa)\) increment on \([0,\kappa]\),
   - provides unit-interval specialization.
3. `Claim1lean/CovarianceDerivative.lean`
   - proves quotient-derivative identity in covariance form for \(\omega=N/Z\),
   - gives both expanded and factored forms used in AN-5 reasoning.
4. `Claim1lean/FiniteCovarianceBound.lean`
   - proves finite-support centered-product covariance bounds for uniform averages,
   - provides machine-checked inequality templates feeding small-\(\kappa\) control.
5. `Claim1lean/RatioStateDerivativeBound.lean`
   - combines quotient-derivative covariance identity with centered-product bound,
   - yields an abstract machine-checked `|∂ω|` control template.
6. `Claim1lean/RatioStateIncrementBound.lean`
   - lifts pointwise derivative control to interval increment bounds,
   - provides the machine-checked B5-shape \(|\omega(\kappa)-\omega(0)|\lesssim C\kappa\) bridge,
   - includes interior `derivWithin = deriv`,
   - includes one-sided boundary bridge `Icc`↔`Ici` at \(0\) for \(\kappa>0\).
7. `Claim1lean/FiniteExponentialFamilyDeriv.lean`
   - formalizes a concrete finite-sum exponential-family model class,
   - proves `HasDerivAt` bridges `N'=-A` and `Z'=-B` in that class,
   - discharges the AN-7 derivative-shape assumptions from explicit model data.
8. `Claim1lean/FiniteExponentialRepresentation.lean`
   - formalizes a centered representation bridge for the same finite exponential family,
   - rewrites \((A/Z)-\omega(B/Z)\) as weighted centered sums (raw and normalized-weight forms),
   - discharges the AN-13 missing representation ingredient in concrete finite models.
9. `Claim1lean/FiniteExponentialDerivativeBound.lean`
   - combines AN-14 derivative bridge and AN-15 centered representation in a concrete model class,
   - proves model-internal \(|\omega'|\) bounds (general weighted-absolute and centered-\(K\) forms).
10. `Claim1lean/FiniteExponentialIncrementBound.lean`
   - combines AN-16 derivative control with AN-10 interval machinery,
   - proves finite exponential-family `Cκ` interval-increment control under explicit uniform interval assumptions.
11. `Claim1lean/FiniteExponentialRegularity.lean`
   - proves automatic finite-model regularity facts for the same class:
     `Zsum > 0`, `Zsum ≠ 0`, global differentiability of `Nsum/Zsum`,
   - provides a reusable interval bridge `derivWithin = deriv` on `Icc(0,κ)` for `κ>0`.
12. `Claim1lean/FiniteExponentialIncrementBound.lean` (AN-18 wrapper)
   - adds `omegaExp_increment_bound_of_uniform_centered_control_auto`,
   - discharges BF regularity side-assumptions (`hDiff`, `hwithin`, `hZ`) from intrinsic finite-model structure,
   - reduces hypotheses to nonnegativity plus centered and moment controls.
13. `Claim1lean/FiniteExponentialIncrementBound.lean` (AN-22 wrapper)
    - adds `omegaExp_increment_bound_of_uniform_centered_control_auto_renormalizedScale`,
    - injects \(a^3\)-rescaled (renormalized) moment channels directly into the AN-18 increment shape,
    - keeps the increment theorem form unchanged while moving scaling choices into the `s`-channel map.
14. `Claim1lean/WeightedLocalGraphDecay.lean` (AN-32L/AN-33L/AN-34L support closure)
    - formalizes weighted-local seminorms (`weightedL1`, `weightedTailL1`) and truncation tail control under uniform local bounds,
    - proves a graph-decay weighted operator inequality from column-decay hypotheses for finite nonlocal channels,
    - proves denominator-rate bookkeeping bounds for ratio-state perturbations (`|1/D-1/D'|` and resulting ratio-difference estimates),
    - adds shell-tail-to-limit wrappers (`abs_sub_le_of_tail_to_limit`, `ratio_diff_bound_of_limit_tail_rates`) that convert one-sided first-principles tail envelopes into pairwise ratio-rate bounds,
    - adds exhaustion-indexed transfer wrappers (`pairwise_tail_rate_of_exhaustion_envelope`, `pairwise_add_rate_of_exhaustion_envelopes`, `pairwise_ratio_rate_of_exhaustion_envelopes`) for AN-31-style projective bookkeeping,
    - adds AN-33L-B transfer lemmas (`projective_defect_transfer_of_regularization`, `pairwise_transfer_bound_of_regularization`, `pairwise_transfer_bound_between_regularizations`) to propagate projective/pairwise rates across regularization channels.
    - adds AN-33L-C commuting-limit wrapper `commuting_limit_of_exhaustion_and_regularization_envelopes` packaging exhaustion tail envelopes plus regularization proxy Cauchy envelopes into a single joint convergence lemma.
15. `Claim1lean/SemigroupGenerator.lean` (Newton-limit paradox support lane)
    - formalizes a minimal semigroup→generator lemma:
      right-derivative at `0` + semigroup composition implies a beta-function generator
      and a right-derivative ODE for orbits (`orbit_hasDerivWithinAt_Ici`).
16. `Claim1lean/SchurComplementDeterminant.lean` (Van Vleck / Schur-complement template)
    - wraps mathlib block-matrix determinant identities:
      `det [A B; C D] = det A * det(D - C A⁻¹ B)` and the `D`-pivot analogue,
    - includes invertibility ↔ Schur-complement invertibility wrappers.
17. `Claim1lean/GaussianSemigroupNormalization.lean` (Gaussian semigroup + prefactor anchor)
    - proves the mean-zero Gaussian convolution semigroup (variance adds),
    - records the 1D diagonal prefactor `1/sqrt(2*pi*v)` in the mathlib normalization.
18. `Claim1lean/GaussianSemigroupScalingRigidity.lean` (dimension-indexed rigidity lane)
    - formalizes additive-semigroup multiplicativity rigidity on `ℕ`:
      `F(0)=1`, `F(d₁+d₂)=F(d₁)F(d₂)` implies `F(d)=F(1)^d`,
    - applies this to the Gaussian diagonal seed to get a unique
      dimension-indexed prefactor family and explicit sqrt-form `v^{-d/2}` formulas,
    - includes an explicit non-uniqueness counterexample when the `d=1` seed is not fixed.
19. `Claim1lean/VanVleckPrefactorBridge.lean` (determinant-prefactor bridge)
    - defines an algebraic `|det|^{-1/2}` prefactor proxy on finite real matrices,
    - proves scalar `sqrt(|xy|)^{-1}` product splitting,
    - proves Schur-complement-induced prefactor factorizations for both 11- and 22-pivot block eliminations.

## Relation to Current Claim 1 Queue

These formalizations support:

1. the \(c\)-invariance backbone used in AL/AP/AQ notes,
2. the AN-5 B5-prototype inequality pattern (small-\(\kappa\) Lipschitz step),
3. the AN-14 finite-dimensional derivative-under-sum bridge from concrete model assumptions to AN-7 hypotheses,
4. the AN-15 finite-dimensional centered-representation bridge from concrete model assumptions to AN-9 representation side,
5. the AN-16 model-internal derivative-bound corollary for the finite exponential family,
6. the AN-17 model-internal interval-increment `Cκ` corollary for the finite exponential family,
7. the AN-18 automatic-regularity collapse from BF hypotheses to minimal model-data bounds,
8. the AN-32 weighted-local truncation and denominator-rate bookkeeping lane needed before AN-33 nonlocal graph-decay uplift,
9. the AN-34A first-principles tail-rate transmutation lane (shell envelopes \(\Rightarrow\) pairwise ratio bounds) in the same weighted-local finite surrogate,
10. the AN-33L bridge from finite wrappers to exhaustion-indexed pairwise rates feeding AN-31 projective/tail bookkeeping,
11. the AN-33L-B projective-defect/de-regularization transfer lane with explicit mismatch penalties.
12. the AN-33L-C commuting-limit wrapper lane (exhaustion + de-regularization) packaging envelopes into joint convergence.
13. the Schur-complement determinant prefactor template needed for the Van Vleck / Gaussian-elimination normalization lane.
14. the Gaussian semigroup + prefactor anchor needed for the `t^{-d/2}` normalization lane.
15. a dimension-indexed rigidity closure for the Gaussian prefactor exponent lane.
16. an explicit determinant-prefactor (Van Vleck proxy) factorization bridge aligned with Schur elimination.

## Next Lean Target (Queued)

Next Lean target: move from algebraic prefactor factorization/rigidity to a kernel-level lane:

1. package a finite-dimensional Gaussian kernel composition statement with explicit determinant
   prefactor tracking,
2. connect that package to the AN-33L/AN-34L commuting-limit wrapper interfaces (envelope-form
   hypotheses/outputs),
3. isolate the minimum hypotheses needed for an oscillatory `i0`-compatible prefactor statement.

## Addition, 2026-12-22 (UTC): signature phase and regulator bounds

`Claim1lean/GaussianSignaturePhase.lean` (issue [#5](https://github.com/arivero/physres0/issues/5), [note](2026-12-22-claim1-indefinite-gaussian-signature-phase.md)) adds:

- additivity of the signature under Schur elimination and composition of the closed-form amplitude, including determinant, phase and source (`fresnelAmp_schur`),
- the dimension-free regulator bound for normalized sources in diagonal form (`gaussW_sub_le`) and the companion amplitude bound (`gaussRatio_sub_one_le`),
- the joint volume and regulator limit through `commuting_limit_of_exhaustion_and_regularization_envelopes` (`gaussW_joint_limit`).

It was checked with Lean 4.35.0 and Mathlib v4.35.0, and has not been built with the pinned 4.27.0.

For the queued target: items 1 and 2 are covered at the level of closed forms, and item 3 is answered for quadratic actions by the positive regulator $\rho$. The Gaussian kernel integral itself is still to be formalized.

## Validation Priority (Locked)

For new Claim 1 theorem upgrades:

1. attempt Lean formalization first when scope is compatible,
2. use symbolic derivations next,
3. use numeric scripts as complementary diagnostics.

## Build Commands

```bash
cd research/workspace/proofs
/Users/arivero/.elan/bin/lake build Claim1lean.CInvariant
/Users/arivero/.elan/bin/lake build Claim1lean.SmallKappaLipschitz
/Users/arivero/.elan/bin/lake build Claim1lean.CovarianceDerivative
/Users/arivero/.elan/bin/lake build Claim1lean.FiniteCovarianceBound
/Users/arivero/.elan/bin/lake build Claim1lean.RatioStateDerivativeBound
/Users/arivero/.elan/bin/lake build Claim1lean.RatioStateIncrementBound
/Users/arivero/.elan/bin/lake build Claim1lean.FiniteExponentialFamilyDeriv
/Users/arivero/.elan/bin/lake build Claim1lean.FiniteExponentialRepresentation
/Users/arivero/.elan/bin/lake build Claim1lean.FiniteExponentialDerivativeBound
/Users/arivero/.elan/bin/lake build Claim1lean.FiniteExponentialRegularity
/Users/arivero/.elan/bin/lake build Claim1lean.FiniteExponentialIncrementBound
/Users/arivero/.elan/bin/lake build Claim1lean.WeightedLocalGraphDecay
/Users/arivero/.elan/bin/lake build Claim1lean.SemigroupGenerator
/Users/arivero/.elan/bin/lake build Claim1lean.SchurComplementDeterminant
/Users/arivero/.elan/bin/lake build Claim1lean.GaussianSemigroupNormalization
/Users/arivero/.elan/bin/lake build Claim1lean.GaussianSemigroupScalingRigidity
/Users/arivero/.elan/bin/lake build Claim1lean.VanVleckPrefactorBridge
/Users/arivero/.elan/bin/lake build Claim1lean.GaussianSignaturePhase
```
