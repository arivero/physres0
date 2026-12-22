import Mathlib
import Claim1lean.VanVleckPrefactorBridge
import Claim1lean.WeightedLocalGraphDecay

/-!
Signature phase of the indefinite Gaussian, and the regulator bound for normalized sources.

Note: `research/workspace/notes/theorems/2026-12-22-claim1-indefinite-gaussian-signature-phase.md`.

This file is algebra and elementary complex analysis on the closed forms. The Fresnel integral that
produces those closed forms is not formalized here.

Checked with Lean 4.35.0 and Mathlib v4.35.0. The repository pins Lean 4.27.0 and Mathlib v4.27.0,
and this file has not been built with that toolchain.

Contents:
* `norm_exp_sub_one_le_of_re_nonpos`: `‖exp z - 1‖ ≤ ‖z‖` for `z.re ≤ 0`.
* `gaussW_sub_le`: the dimension-free regulator bound, diagonal Hessian.
* `gaussW_sub_limit_le`: the same with a limiting quadratic form.
* `gaussW_joint_limit`: joint volume and regulator limit, obtained from
  `commuting_limit_of_exhaustion_and_regularization_envelopes` with the envelopes of this problem.
* `gaussRatio_sub_one_le`: the companion bound for the unnormalized amplitude.
* `fresnelFactor_sq`, `fresnelDiag_sum`: the one-variable factor and its block product.
* `signature_fromBlocks`, `signature_schur`: additivity of the signature.
* `fresnelAmp_schur`: block elimination of amplitude, determinant, phase and source together.
-/

namespace Claim1lean

namespace GaussianPhase

open Matrix Complex

/-! ## The exponential estimate -/

lemma norm_exp_sub_one_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  have hconv : Convex ℝ {w : ℂ | w.re ≤ 0} := convex_halfSpace_re_le 0
  have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (C := 1) (x := 0) (y := z)
    (fun w _ => Complex.differentiable_exp w)
    (fun w hw => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hw)
    (by simp) hz
  simpa using h

/-! ## Diagonal Hessian: the regulated normalized functional -/

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- `W_ρ = exp(-(i / 2ħ) Σ q² / (λ + iρ))`, the normalized source functional in an eigenbasis. -/
noncomputable def gaussW (lam q : ι → ℝ) (hbar ρ : ℝ) : ℂ :=
  Complex.exp (-(I / (2 * hbar)) * ∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) + ρ * I))

/-- The exponent of `W_ρ / W_0`. -/
noncomputable def gaussZ (lam q : ι → ℝ) (hbar ρ : ℝ) : ℂ :=
  -((ρ : ℂ) / (2 * hbar)) * ∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) * ((lam a : ℂ) + ρ * I))

private lemma shift_ne_zero {x ρ : ℝ} (hx : x ≠ 0) : (x : ℂ) + ρ * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hx this

lemma gaussW_eq_mul (lam q : ι → ℝ) (hlam : ∀ a, lam a ≠ 0) (hbar ρ : ℝ) :
    gaussW lam q hbar ρ = gaussW lam q hbar 0 * Complex.exp (gaussZ lam q hbar ρ) := by
  unfold gaussW gaussZ
  rw [← Complex.exp_add]
  congr 1
  have hsum : (∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) + ρ * I)) =
      (∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) + ((0 : ℝ) : ℂ) * I)) -
        ρ * I * ∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) * ((lam a : ℂ) + ρ * I)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (lam a : ℂ) ≠ 0 := by exact_mod_cast hlam a
    have h2 := shift_ne_zero (ρ := ρ) (hlam a)
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    field_simp
    ring
  rw [hsum]
  linear_combination
    ((ρ : ℂ) * (∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) * ((lam a : ℂ) + ρ * I))) / (2 * hbar)) *
      Complex.I_sq

lemma gaussZ_re_nonpos (lam q : ι → ℝ) {hbar ρ : ℝ} (hbar0 : 0 < hbar) (hρ : 0 ≤ ρ) :
    (gaussZ lam q hbar ρ).re ≤ 0 := by
  have hsum : 0 ≤ (∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) * ((lam a : ℂ) + ρ * I))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg (fun a _ => ?_)
    rcases eq_or_ne (lam a) 0 with h | h
    · simp [h]
    have e : (q a : ℂ) ^ 2 / ((lam a : ℂ) * ((lam a : ℂ) + ρ * I)) =
        ((q a ^ 2 / lam a : ℝ) : ℂ) * ((lam a : ℂ) + ρ * I)⁻¹ := by
      have h1 : (lam a : ℂ) ≠ 0 := by exact_mod_cast h
      have h2 := shift_ne_zero (ρ := ρ) h
      push_cast
      field_simp
    have hre : ((lam a : ℂ) + ρ * I).re = lam a := by simp
    rw [e, Complex.re_ofReal_mul, Complex.inv_re, hre, ← mul_div_assoc,
      div_mul_cancel₀ (q a ^ 2) h]
    exact div_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have hc : -((ρ : ℂ) / (2 * hbar)) = ((-(ρ / (2 * hbar)) : ℝ) : ℂ) := by push_cast; ring
  unfold gaussZ
  rw [hc, Complex.re_ofReal_mul]
  have : 0 ≤ ρ / (2 * hbar) := by positivity
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum

lemma norm_gaussZ_le (lam q : ι → ℝ) (hlam : ∀ a, lam a ≠ 0) {hbar ρ : ℝ}
    (hbar0 : 0 < hbar) (hρ : 0 ≤ ρ) :
    ‖gaussZ lam q hbar ρ‖ ≤ ρ / (2 * hbar) * ∑ a, (q a / lam a) ^ 2 := by
  unfold gaussZ
  have hc : ‖-((ρ : ℂ) / (2 * hbar))‖ = ρ / (2 * hbar) := by
    have : -((ρ : ℂ) / (2 * hbar)) = ((-(ρ / (2 * hbar)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  have hpos : 0 < |lam a| := abs_pos.mpr (hlam a)
  have hre : |lam a| ≤ ‖(lam a : ℂ) + ρ * I‖ := by
    simpa using Complex.abs_re_le_norm ((lam a : ℂ) + ρ * I)
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs]
  have e : (q a / lam a) ^ 2 = q a ^ 2 / (|lam a| * |lam a|) := by
    rw [abs_mul_abs_self, div_pow, sq (lam a)]
  rw [e]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hpos hpos)
    (mul_le_mul_of_nonneg_left hre hpos.le)

lemma norm_gaussW_zero (lam q : ι → ℝ) (hbar : ℝ) : ‖gaussW lam q hbar 0‖ = 1 := by
  have h : -(I / (2 * (hbar : ℂ))) * (∑ a, (q a : ℂ) ^ 2 / ((lam a : ℂ) + ((0 : ℝ) : ℂ) * I))
      = ((-(∑ a, q a ^ 2 / lam a) / (2 * hbar) : ℝ) : ℂ) * I := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    push_cast
    ring
  unfold gaussW
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Formula (1): the regulator error of the normalized functional, with no determinant floor. -/
theorem gaussW_sub_le (lam q : ι → ℝ) (hlam : ∀ a, lam a ≠ 0) {hbar ρ : ℝ}
    (hbar0 : 0 < hbar) (hρ : 0 ≤ ρ) :
    ‖gaussW lam q hbar ρ - gaussW lam q hbar 0‖ ≤ ρ / (2 * hbar) * ∑ a, (q a / lam a) ^ 2 := by
  have e : gaussW lam q hbar ρ - gaussW lam q hbar 0 =
      gaussW lam q hbar 0 * (Complex.exp (gaussZ lam q hbar ρ) - 1) := by
    rw [gaussW_eq_mul lam q hlam hbar ρ]; ring
  rw [e, norm_mul, norm_gaussW_zero, one_mul]
  exact (norm_exp_sub_one_le_of_re_nonpos (gaussZ_re_nonpos lam q hbar0 hρ)).trans
    (norm_gaussZ_le lam q hlam hbar0 hρ)

/-- Formula (10): joint bound against a limiting value `c` of the quadratic form. -/
theorem gaussW_sub_limit_le (lam q : ι → ℝ) (hlam : ∀ a, lam a ≠ 0) {hbar ρ R a c : ℝ}
    (hbar0 : 0 < hbar) (hρ : 0 ≤ ρ) (hR : ∑ i, (q i / lam i) ^ 2 ≤ R)
    (ha : |(∑ i, q i ^ 2 / lam i) - c| ≤ a) :
    ‖gaussW lam q hbar ρ - Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I)‖
      ≤ (ρ * R + a) / (2 * hbar) := by
  set s : ℝ := ∑ i, q i ^ 2 / lam i with hs
  have h0 : gaussW lam q hbar 0 = Complex.exp (((-s / (2 * hbar) : ℝ) : ℂ) * I) := by
    unfold gaussW
    congr 1
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hs]
    push_cast
    ring
  have h1 : ‖gaussW lam q hbar 0 - Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I)‖
      ≤ a / (2 * hbar) := by
    have e : gaussW lam q hbar 0 - Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I)
        = Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I) *
          (Complex.exp (I * (((c - s) / (2 * hbar) : ℝ) : ℂ)) - 1) := by
      rw [h0, mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * hbar), abs_sub_comm]
    exact div_le_div_of_nonneg_right ha (by positivity)
  have h2 := gaussW_sub_le lam q hlam hbar0 hρ
  have h3 : ρ / (2 * hbar) * ∑ i, (q i / lam i) ^ 2 ≤ ρ / (2 * hbar) * R :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  calc ‖gaussW lam q hbar ρ - Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I)‖
      ≤ ‖gaussW lam q hbar ρ - gaussW lam q hbar 0‖
        + ‖gaussW lam q hbar 0 - Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ρ / (2 * hbar) * R + a / (2 * hbar) := add_le_add (h2.trans h3) h1
    _ = (ρ * R + a) / (2 * hbar) := by ring

/-! ## Joint limit through the commuting-limit wrapper -/

open Filter in
/-- Formulas (9)-(10) fed into the existing wrapper. The volume index is `N` and the regulator index
is `n`. The projected bounds on the inverse Hessian supply both envelopes, `R / 2ħ * ρ n` uniformly
in `N` and `a N / 2ħ` between volumes. No determinant bound is assumed. -/
theorem gaussW_joint_limit {κ : ℕ → Type*} [∀ N, Fintype (κ N)] (lam q : ∀ N, κ N → ℝ)
    (hlam : ∀ N i, lam N i ≠ 0) {hbar R c : ℝ} (hbar0 : 0 < hbar) (ρ a : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) (hρ0 : Tendsto ρ atTop (nhds 0)) (ha0 : Tendsto a atTop (nhds 0))
    (hR : ∀ N, ∑ i, (q N i / lam N i) ^ 2 ≤ R)
    (ha : ∀ N, |(∑ i, q N i ^ 2 / lam N i) - c| ≤ a N) :
    Tendsto (fun p : ℕ × ℕ => gaussW (lam p.1) (q p.1) hbar (ρ p.2)) atTop
      (nhds (Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I))) := by
  set E : ℂ := Complex.exp (((-c / (2 * hbar) : ℝ) : ℂ) * I) with hE
  have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hR 0)
  have ha_nonneg : ∀ N, 0 ≤ a N := fun N => le_trans (abs_nonneg _) (ha N)
  have htail : ∀ N n, ‖gaussW (lam N) (q N) hbar (ρ n) - gaussW (lam N) (q N) hbar 0‖
      ≤ R / (2 * hbar) * ρ n := by
    intro N n
    refine (gaussW_sub_le (lam N) (q N) (hlam N) hbar0 (hρ n)).trans ?_
    have h := mul_le_mul_of_nonneg_left (hR N)
      (show 0 ≤ ρ n / (2 * hbar) from div_nonneg (hρ n) (by positivity))
    exact h.trans_eq (by ring)
  have hlim : ∀ N, ‖gaussW (lam N) (q N) hbar 0 - E‖ ≤ 1 / (2 * hbar) * a N := by
    intro N
    have h := gaussW_sub_limit_le (lam N) (q N) (hlam N) (ρ := 0) hbar0 le_rfl (hR N) (ha N)
    rw [zero_mul, zero_add] at h
    exact h.trans_eq (by ring)
  have part : ∀ f : ℂ →L[ℝ] ℝ, (∀ z, |f z| ≤ ‖z‖) →
      Tendsto (fun p : ℕ × ℕ => f (gaussW (lam p.1) (q p.1) hbar (ρ p.2))) atTop (nhds (f E)) := by
    intro f hf
    have hdist : ∀ x y : ℂ, |f x - f y| ≤ ‖x - y‖ := fun x y => by
      rw [← map_sub]; exact hf _
    obtain ⟨L, hL, hjoint⟩ := commuting_limit_of_exhaustion_and_regularization_envelopes
      (u := fun N n => f (gaussW (lam N) (q N) hbar (ρ n)))
      (Lk := fun N => f (gaussW (lam N) (q N) hbar 0)) (t := ρ) (e := a)
      (A := R / (2 * hbar)) (B := 1 / (2 * hbar))
      (div_nonneg hR0 (by positivity)) (by positivity) hρ0 ha0 hρ ha_nonneg
      (fun N n => (hdist _ _).trans (htail N n))
      (fun N M => by
        have h1 := (hdist _ _).trans (hlim N)
        have h2 := (hdist _ _).trans (hlim M)
        rw [abs_sub_comm] at h2
        rw [mul_add]
        exact (abs_sub_le _ (f E) _).trans (add_le_add h1 h2))
    have hLE : Tendsto (fun N => f (gaussW (lam N) (q N) hbar 0)) atTop (nhds (f E)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => (hdist _ _).trans (hlim N)) ?_
      simpa using ha0.const_mul (1 / (2 * hbar))
    rwa [tendsto_nhds_unique hL hLE] at hjoint
  have hre := part Complex.reCLM (fun z => Complex.abs_re_le_norm z)
  have him := part Complex.imCLM (fun z => Complex.abs_im_le_norm z)
  have h := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const I)
  simpa [Function.comp_def, Complex.re_add_im] using h

/-! ## The unnormalized amplitude -/

/-- A square root of `1 + i t` in the right half-plane is within `|t| / 2` of `1` after
inversion. -/
lemma norm_inv_sqrt_one_add_sub_one_le {w : ℂ} {t : ℝ} (hw : w ^ 2 = 1 + t * I)
    (hre : 0 ≤ w.re) : ‖w⁻¹ - 1‖ ≤ |t| / 2 ∧ ‖w⁻¹‖ ≤ 1 := by
  have h1 : w.re ^ 2 - w.im ^ 2 = 1 := by
    have := congrArg Complex.re hw
    simpa [sq, Complex.mul_re] using this
  have hre1 : 1 ≤ w.re := by nlinarith [sq_nonneg w.im]
  have hw1 : 1 ≤ ‖w‖ := hre1.trans (Complex.re_le_norm w)
  have hw2 : 2 ≤ ‖w + 1‖ := by
    have : (2:ℝ) ≤ (w + 1).re := by simp; linarith
    exact this.trans (Complex.re_le_norm _)
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw1; norm_num at hw1
  refine ⟨?_, by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1⟩
  have hprod : ‖w - 1‖ * ‖w + 1‖ = |t| := by
    rw [← norm_mul]
    have : (w - 1) * (w + 1) = (t : ℂ) * I := by linear_combination hw
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have e : w⁻¹ - 1 = -(w - 1) / w := by field_simp; ring
  rw [e, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  have h3 : ‖w - 1‖ * 2 ≤ |t| := by
    rw [← hprod]; exact mul_le_mul_of_nonneg_left hw2 (norm_nonneg _)
  nlinarith [abs_nonneg t]

omit [Fintype ι] in
lemma norm_prod_sub_one_le (s : Finset ι) (c : ι → ℂ) (hc : ∀ a ∈ s, ‖c a‖ ≤ 1) :
    ‖∏ a ∈ s, c a - 1‖ ≤ ∑ a ∈ s, ‖c a - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    have e : c b * ∏ a ∈ s, c a - 1 = c b * (∏ a ∈ s, c a - 1) + (c b - 1) := by ring
    rw [e, add_comm ‖c b - 1‖]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc b (Finset.mem_insert_self _ _))).trans ?_
    exact ih (fun a ha => hc a (Finset.mem_insert_of_mem ha))

/-- Formula (8). `w a` is the square root of `1 + i ρ / λ_a` in the right half-plane, so that
`(∏ a, (w a)⁻¹) * exp z` is the ratio `I_ρ / I_0`. -/
theorem gaussRatio_sub_one_le (lam q : ι → ℝ) (hlam : ∀ a, lam a ≠ 0) {hbar ρ : ℝ}
    (hbar0 : 0 < hbar) (hρ : 0 ≤ ρ) (w : ι → ℂ)
    (hw : ∀ a, w a ^ 2 = 1 + ((ρ / lam a : ℝ) : ℂ) * I) (hre : ∀ a, 0 ≤ (w a).re) :
    ‖(∏ a, (w a)⁻¹) * Complex.exp (gaussZ lam q hbar ρ) - 1‖
      ≤ ρ / 2 * ((∑ a, |lam a|⁻¹) + hbar⁻¹ * ∑ a, (q a / lam a) ^ 2) := by
  have hc := fun a => norm_inv_sqrt_one_add_sub_one_le (hw a) (hre a)
  have hz := gaussZ_re_nonpos lam q hbar0 hρ
  have hez : ‖Complex.exp (gaussZ lam q hbar ρ)‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz
  have hsum : ‖∏ a, (w a)⁻¹ - 1‖ ≤ ∑ a, ρ / 2 * |lam a|⁻¹ := by
    refine (norm_prod_sub_one_le Finset.univ _ (fun a _ => (hc a).2)).trans
      (Finset.sum_le_sum (fun a _ => ?_))
    refine (hc a).1.trans_eq ?_
    rw [abs_div, abs_of_nonneg hρ]; ring
  have hexp := (norm_exp_sub_one_le_of_re_nonpos hz).trans (norm_gaussZ_le lam q hlam hbar0 hρ)
  have e : (∏ a, (w a)⁻¹) * Complex.exp (gaussZ lam q hbar ρ) - 1
      = (∏ a, (w a)⁻¹ - 1) * Complex.exp (gaussZ lam q hbar ρ)
        + (Complex.exp (gaussZ lam q hbar ρ) - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hez).trans hsum) hexp).trans_eq ?_
  rw [← Finset.mul_sum]
  have : hbar ≠ 0 := hbar0.ne'
  field_simp

end Diagonal

/-! ## The one-variable factor -/

/-- `f(λ) = |λ|^{-1/2} exp(i π sign(λ) / 4)`. -/
noncomputable def fresnelFactor (x : ℝ) : ℂ :=
  ((Real.sqrt |x|)⁻¹ : ℝ) * Complex.exp (I * Real.pi * (Real.sign x : ℂ) / 4)

theorem fresnelFactor_sq {x : ℝ} (hx : x ≠ 0) : fresnelFactor x ^ 2 = I / x := by
  have h1 : (((Real.sqrt |x|)⁻¹ : ℝ) : ℂ) ^ 2 = ((|x|⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (abs_nonneg x)]
  unfold fresnelFactor
  rw [mul_pow, h1, ← Complex.exp_nat_mul]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    have e : ((2:ℕ):ℂ) * (I * Real.pi * ((-1 : ℝ) : ℂ) / 4) = -(Real.pi / 2 * I) := by
      push_cast; ring
    rw [e, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    push_cast
    have : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    field_simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    have e : ((2:ℕ):ℂ) * (I * Real.pi * ((1 : ℝ) : ℂ) / 4) = Real.pi / 2 * I := by
      push_cast; ring
    rw [e, Complex.exp_pi_div_two_mul_I]
    push_cast
    rw [inv_mul_eq_div]

/-- The amplitude of a diagonal quadratic form. -/
noncomputable def fresnelDiag {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℂ :=
  ∏ a, fresnelFactor (lam a)

/-- Block composition for diagonal forms. -/
theorem fresnelDiag_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (l₁ : ι → ℝ) (l₂ : κ → ℝ) :
    fresnelDiag (Sum.elim l₁ l₂) = fresnelDiag l₁ * fresnelDiag l₂ := by
  simp [fresnelDiag, Fintype.prod_sum_type]

/-! ## Signature of a real matrix through definite subspaces -/

section Signature

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The set of dimensions of subspaces on which `x ↦ xᵀ M x` is positive definite. -/
def posDims (M : Matrix n n ℝ) : Set ℕ :=
  {k | ∃ W : Submodule ℝ (n → ℝ), Module.finrank ℝ W = k ∧ ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x}

noncomputable def posIndex (M : Matrix n n ℝ) : ℕ := sSup (posDims M)

/-- Sylvester signature `n₊ - n₋`. -/
noncomputable def signature (M : Matrix n n ℝ) : ℤ := (posIndex M : ℤ) - posIndex (-M)

omit [DecidableEq n] in
lemma posDims_bddAbove (M : Matrix n n ℝ) : BddAbove (posDims M) := by
  refine ⟨Fintype.card n, ?_⟩
  rintro k ⟨W, rfl, _⟩
  simpa using Submodule.finrank_le W

omit [DecidableEq n] in
lemma le_posIndex (M : Matrix n n ℝ) (W : Submodule ℝ (n → ℝ))
    (h : ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) : Module.finrank ℝ W ≤ posIndex M :=
  le_csSup (posDims_bddAbove M) ⟨W, rfl, h⟩

omit [DecidableEq n] in
lemma exists_posIndex (M : Matrix n n ℝ) :
    ∃ W : Submodule ℝ (n → ℝ), Module.finrank ℝ W = posIndex M ∧
      ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x := by
  have h0 : (posDims M).Nonempty := ⟨0, ⊥, by simp, fun x hx hx0 => absurd (by simpa using hx) hx0⟩
  exact Nat.sSup_mem h0 (posDims_bddAbove M)

omit [DecidableEq n] in
lemma posIndex_add_neg_le (M : Matrix n n ℝ) :
    posIndex M + posIndex (-M) ≤ Fintype.card n := by
  obtain ⟨W₁, h₁, p₁⟩ := exists_posIndex M
  obtain ⟨W₂, h₂, p₂⟩ := exists_posIndex (-M)
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    by_contra hx0
    have a := p₁ x hx1 hx0
    have b := p₂ x hx2 hx0
    rw [neg_mulVec, dotProduct_neg] at b
    linarith
  have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hinf, finrank_bot, add_zero, h₁, h₂] at h
  rw [← h]
  simpa using Submodule.finrank_le (W₁ ⊔ W₂)

omit [DecidableEq n] [DecidableEq m] in
private lemma form_congr (M : Matrix n n ℝ) (T : Matrix n m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (Tᵀ * M * T) *ᵥ x = (T *ᵥ x) ⬝ᵥ M *ᵥ (T *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma posIndex_le_congr (M T : Matrix n n ℝ) (hT : IsUnit T.det) :
    posIndex M ≤ posIndex (Tᵀ * M * T) := by
  obtain ⟨W, hW, p⟩ := exists_posIndex M
  have hinj : Function.Injective (Matrix.mulVecLin T⁻¹) := by
    intro a b hab
    have := congrArg (fun v => T *ᵥ v) hab
    simpa [mulVec_mulVec, mul_nonsing_inv _ hT] using this
  have hfr : Module.finrank ℝ (W.map (Matrix.mulVecLin T⁻¹)) = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
  rw [← hW, ← hfr]
  refine le_posIndex _ _ ?_
  rintro y hy hy0
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hTx : T *ᵥ (T⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
  have hx0 : x ≠ 0 := by
    intro h; apply hy0; simp [h]
  rw [form_congr, Matrix.mulVecLin_apply, hTx]
  exact p x hx hx0

lemma posIndex_congr (M T : Matrix n n ℝ) (hT : IsUnit T.det) :
    posIndex (Tᵀ * M * T) = posIndex M := by
  refine le_antisymm ?_ (posIndex_le_congr M T hT)
  have hTi : IsUnit (T⁻¹).det := isUnit_nonsing_inv_det T hT
  have h := posIndex_le_congr (Tᵀ * M * T) T⁻¹ hTi
  have e : (T⁻¹)ᵀ * (Tᵀ * M * T) * T⁻¹ = M := by
    have h1 : (T⁻¹)ᵀ * Tᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv _ hT, transpose_one]
    calc (T⁻¹)ᵀ * (Tᵀ * M * T) * T⁻¹ = ((T⁻¹)ᵀ * Tᵀ) * M * (T * T⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [h1, mul_nonsing_inv _ hT, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at h

theorem signature_congr (M T : Matrix n n ℝ) (hT : IsUnit T.det) :
    signature (Tᵀ * M * T) = signature M := by
  have e : -(Tᵀ * M * T) = Tᵀ * (-M) * T := by rw [Matrix.mul_neg, Matrix.neg_mul]
  unfold signature
  rw [e, posIndex_congr M T hT, posIndex_congr (-M) T hT]

lemma card_pos_le_posIndex (d : n → ℝ) :
    Fintype.card {i // 0 < d i} ≤ posIndex (diagonal d) := by
  let f : ({i // 0 < d i} → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun v i => if h : 0 < d i then v ⟨i, h⟩ else 0
      map_add' := fun a b => by
        funext i; by_cases h : 0 < d i <;> simp [h]
      map_smul' := fun c a => by
        funext i; by_cases h : 0 < d i <;> simp [h] }
  have happ : ∀ (v : {i // 0 < d i} → ℝ) (j : {i // 0 < d i}), f v j.1 = v j := by
    intro v j
    exact dif_pos j.2
  have hinj : Function.Injective f := by
    intro a b hab
    funext j
    rw [← happ a j, ← happ b j, hab]
  have hfr : Module.finrank ℝ (LinearMap.range f) = Fintype.card {i // 0 < d i} := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  rw [← hfr]
  refine le_posIndex _ _ ?_
  rintro x ⟨v, rfl⟩ hx0
  have hzero : ∀ i, ¬ 0 < d i → f v i = 0 := fun i hi => dif_neg hi
  have hterm : ∀ i, f v i * (diagonal d *ᵥ f v) i = d i * f v i ^ 2 := by
    intro i; rw [mulVec_diagonal]; ring
  simp only [dotProduct, hterm]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hdi : 0 < d i := by
    by_contra h; exact hi (by simpa using hzero i h)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · by_cases hj : 0 < d j
    · exact mul_nonneg hj.le (sq_nonneg _)
    · rw [hzero j hj]; simp
  · have : f v i ≠ 0 := by simpa using hi
    positivity

/-- A diagonal form with nonzero entries: the index counts the positive entries. -/
theorem posIndex_diagonal (d : n → ℝ) (hd : ∀ i, d i ≠ 0) :
    posIndex (diagonal d) = Fintype.card {i // 0 < d i} ∧
      posIndex (-diagonal d) = Fintype.card {i // ¬ 0 < d i} := by
  have h1 := card_pos_le_posIndex d
  have h2 := card_pos_le_posIndex (fun i => -d i)
  rw [← diagonal_neg] at h2
  have e : Fintype.card {i // 0 < -d i} = Fintype.card {i // ¬ 0 < d i} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
    rw [neg_pos, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hd i)⟩
  rw [e] at h2
  have h3 := posIndex_add_neg_le (diagonal d)
  have h4 : Fintype.card {i // ¬ 0 < d i} = Fintype.card n - Fintype.card {i // 0 < d i} :=
    Fintype.card_subtype_compl _
  have h5 := Fintype.card_subtype_le (fun i => 0 < d i)
  omega

/-- A real symmetric matrix with nonzero determinant is congruent to a nonsingular diagonal one. -/
lemma exists_congr_diagonal (M : Matrix n n ℝ) (hM : Mᵀ = M) (hdet : M.det ≠ 0) :
    ∃ (T : Matrix n n ℝ) (d : n → ℝ), IsUnit T.det ∧ Tᵀ * M * T = diagonal d ∧ ∀ i, d i ≠ 0 := by
  have hB : LinearMap.IsSymm (Matrix.toBilin' M) := by
    refine ⟨fun x y => ?_⟩
    rw [RingHom.id_apply, toBilin'_apply', toBilin'_apply', dotProduct_mulVec,
      ← mulVec_transpose, hM, dotProduct_comm]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hcard : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_fintype_fun_eq_card ℝ
  set e : Fin (Module.finrank ℝ (n → ℝ)) ≃ n := (finCongr hcard).trans (Fintype.equivFin n).symm
  set b : Module.Basis n ℝ (n → ℝ) := v.reindex e with hbdef
  set T : Matrix n n ℝ := (Pi.basisFun ℝ n).toMatrix b with hTdef
  have hentry : ∀ i j, (Tᵀ * M * T) i j = Matrix.toBilin' M (b i) (b j) := by
    intro i j
    have hcol : ∀ k, T *ᵥ Pi.single k 1 = b k := by
      intro k; funext l
      simp [hTdef, Module.Basis.toMatrix_apply]
    have h : (Tᵀ * M * T) i j = Pi.single i 1 ⬝ᵥ (Tᵀ * M * T) *ᵥ Pi.single j 1 := by
      rw [mulVec_single_one, single_one_dotProduct, col_apply]
    rw [h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hcol, hcol,
      toBilin'_apply']
  have hdiag : Tᵀ * M * T = diagonal (fun i => (Tᵀ * M * T) i i) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [diagonal_apply_ne _ hij, hentry, hbdef, Module.Basis.reindex_apply,
        Module.Basis.reindex_apply]
      exact hv (fun h => hij (e.symm.injective h))
  have hTu : IsUnit T.det := by
    have h : T * b.toMatrix (Pi.basisFun ℝ n) = 1 := by
      rw [hTdef, Module.Basis.toMatrix_mul_toMatrix_flip]
    exact IsUnit.of_mul_eq_one _ (by rw [← det_mul, h, det_one])
  refine ⟨T, _, hTu, hdiag, fun i hi => ?_⟩
  have h := congrArg det hdiag
  rw [det_mul, det_mul, det_transpose, det_diagonal] at h
  have h0 : (∏ k, (Tᵀ * M * T) k k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [h0] at h
  exact mul_ne_zero (mul_ne_zero hTu.ne_zero hdet) hTu.ne_zero h

/-- For a nonsingular symmetric matrix the two indices exhaust the dimension. -/
theorem posIndex_add_neg (M : Matrix n n ℝ) (hM : Mᵀ = M) (hdet : M.det ≠ 0) :
    posIndex M + posIndex (-M) = Fintype.card n := by
  obtain ⟨T, d, hT, h, hd⟩ := exists_congr_diagonal M hM hdet
  have e : -(Tᵀ * M * T) = Tᵀ * (-M) * T := by rw [Matrix.mul_neg, Matrix.neg_mul]
  have h1 := posIndex_congr M T hT
  have h2 := posIndex_congr (-M) T hT
  rw [← e, h] at h2
  rw [h] at h1
  rw [← h1, ← h2, (posIndex_diagonal d hd).1, (posIndex_diagonal d hd).2,
    Fintype.card_subtype_compl]
  have h5 := Fintype.card_subtype_le (fun i => 0 < d i)
  omega

omit [DecidableEq n] [DecidableEq m] in
lemma posIndex_fromBlocks_ge (A : Matrix n n ℝ) (D : Matrix m m ℝ) :
    posIndex A + posIndex D ≤ posIndex (fromBlocks A 0 0 D) := by
  obtain ⟨W₁, h₁, p₁⟩ := exists_posIndex A
  obtain ⟨W₂, h₂, p₂⟩ := exists_posIndex D
  set f : (W₁ × W₂) →ₗ[ℝ] (n ⊕ m → ℝ) :=
    ((LinearEquiv.sumArrowLequivProdArrow n m ℝ ℝ).symm.toLinearMap).comp
      (W₁.subtype.prodMap W₂.subtype) with hf
  have happ : ∀ w : W₁ × W₂, f w = Sum.elim (w.1 : n → ℝ) (w.2 : m → ℝ) := by
    intro w; funext i; cases i <;> rfl
  have hinj : Function.Injective f := by
    intro a b hab
    rw [happ, happ] at hab
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
    · simpa using congrFun hab (Sum.inl i)
    · simpa using congrFun hab (Sum.inr i)
  have hfr : Module.finrank ℝ (LinearMap.range f) = posIndex A + posIndex D := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, h₁, h₂]
  rw [← hfr]
  refine le_posIndex _ _ ?_
  rintro x ⟨w, rfl⟩ hx0
  have hform : f w ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ f w
      = (w.1 : n → ℝ) ⬝ᵥ A *ᵥ (w.1 : n → ℝ) + (w.2 : m → ℝ) ⬝ᵥ D *ᵥ (w.2 : m → ℝ) := by
    rw [happ, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp
  rw [hform]
  have q1 : 0 ≤ (w.1 : n → ℝ) ⬝ᵥ A *ᵥ (w.1 : n → ℝ) := by
    rcases eq_or_ne (w.1 : n → ℝ) 0 with h | h
    · simp [h]
    · exact (p₁ _ w.1.2 h).le
  have q2 : 0 ≤ (w.2 : m → ℝ) ⬝ᵥ D *ᵥ (w.2 : m → ℝ) := by
    rcases eq_or_ne (w.2 : m → ℝ) 0 with h | h
    · simp [h]
    · exact (p₂ _ w.2.2 h).le
  rcases eq_or_ne (w.1 : n → ℝ) 0 with h | h
  · rcases eq_or_ne (w.2 : m → ℝ) 0 with h' | h'
    · exact absurd (by rw [happ, h, h']; funext i; cases i <;> rfl) hx0
    · exact add_pos_of_nonneg_of_pos q1 (p₂ _ w.2.2 h')
  · exact add_pos_of_pos_of_nonneg (p₁ _ w.1.2 h) q2

theorem signature_fromBlocks (A : Matrix n n ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A) (hD : Dᵀ = D)
    (hAd : A.det ≠ 0) (hDd : D.det ≠ 0) :
    signature (fromBlocks A 0 0 D) = signature A + signature D := by
  have hneg : -(fromBlocks A 0 0 D) = fromBlocks (-A) 0 0 (-D) := by
    rw [fromBlocks_neg, neg_zero, neg_zero]
  have h1 := posIndex_fromBlocks_ge A D
  have h2 := posIndex_fromBlocks_ge (-A) (-D)
  rw [← hneg] at h2
  have h3 := posIndex_add_neg_le (fromBlocks A 0 0 D)
  rw [Fintype.card_sum] at h3
  have h4 := posIndex_add_neg A hA hAd
  have h5 := posIndex_add_neg D hD hDd
  unfold signature
  omega

/-! ## Block elimination -/

/-- The triangular change of variables `[[1, -A⁻¹B], [0, 1]]`. -/
noncomputable def elimT (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks 1 (-(A⁻¹ * B)) 0 1

/-- Schur complement of the first block of a symmetric block matrix. -/
noncomputable def schur (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) : Matrix m m ℝ :=
  D - Bᵀ * A⁻¹ * B

lemma elimT_det (A : Matrix n n ℝ) (B : Matrix n m ℝ) : (elimT A B).det = 1 := by
  simp [elimT]

lemma elimT_congr (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A)
    (hAd : A.det ≠ 0) :
    (elimT A B)ᵀ * fromBlocks A B Bᵀ D * elimT A B = fromBlocks A 0 0 (schur A B D) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAd
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hA]
  have h1 : A * (A⁻¹ * B) = B := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have h2 : Bᵀ * A⁻¹ * A = Bᵀ := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hT : (elimT A B)ᵀ = fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1 := by
    rw [elimT, fromBlocks_transpose, transpose_neg, transpose_mul, hAinv]
    simp
  rw [hT, elimT, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp
  · simp [h1]
  · simp [h2, Matrix.neg_mul]
  · simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg,
      h2, neg_add_cancel, neg_zero, zero_add, schur]
    rw [Matrix.mul_assoc]
    abel

lemma det_schur (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A)
    (hAd : A.det ≠ 0) :
    (fromBlocks A B Bᵀ D).det = A.det * (schur A B D).det := by
  have h := congrArg det (elimT_congr A B D hA hAd)
  rwa [det_mul, det_mul, det_transpose, elimT_det, one_mul, mul_one, det_fromBlocks_zero₂₁] at h

omit [Fintype m] [DecidableEq m] in
lemma schur_transpose (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A)
    (hD : Dᵀ = D) : (schur A B D)ᵀ = schur A B D := by
  unfold schur
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    hA, hD, Matrix.mul_assoc]

theorem signature_schur (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A)
    (hD : Dᵀ = D) (hAd : A.det ≠ 0) (hHd : (fromBlocks A B Bᵀ D).det ≠ 0) :
    signature (fromBlocks A B Bᵀ D) = signature A + signature (schur A B D) := by
  have hSd : (schur A B D).det ≠ 0 := by
    intro h
    rw [det_schur A B D hA hAd, h, mul_zero] at hHd
    exact hHd rfl
  have hu : IsUnit (elimT A B).det := by rw [elimT_det]; exact isUnit_one
  rw [← signature_congr _ _ hu, elimT_congr A B D hA hAd]
  exact signature_fromBlocks _ _ hA (schur_transpose A B D hA hD) hAd hSd

/-- The source splits as `jᵀH⁻¹j = uᵀA⁻¹u + wᵀS⁻¹w`, with `w = v - BᵀA⁻¹u`. -/
theorem source_schur (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A)
    (hAd : A.det ≠ 0) (hHd : (fromBlocks A B Bᵀ D).det ≠ 0) (u : n → ℝ) (v : m → ℝ) :
    Sum.elim u v ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim u v =
      u ⬝ᵥ A⁻¹ *ᵥ u +
        (v - (Bᵀ * A⁻¹) *ᵥ u) ⬝ᵥ (schur A B D)⁻¹ *ᵥ (v - (Bᵀ * A⁻¹) *ᵥ u) := by
  set H := fromBlocks A B Bᵀ D with hH
  set T := elimT A B with hTdef
  have hSd : (schur A B D).det ≠ 0 := by
    intro h
    rw [hH, det_schur A B D hA hAd, h, mul_zero] at hHd
    exact hHd rfl
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAd
  have hSu : IsUnit (schur A B D).det := isUnit_iff_ne_zero.mpr hSd
  have hcongr : Tᵀ * H * T = fromBlocks A 0 0 (schur A B D) := elimT_congr A B D hA hAd
  have hblockinv : (fromBlocks A 0 0 (schur A B D))⁻¹
      = fromBlocks A⁻¹ 0 0 (schur A B D)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [fromBlocks_multiply]
    simp [mul_nonsing_inv _ hAu, mul_nonsing_inv _ hSu, fromBlocks_one]
  have hinv : H⁻¹ = T * fromBlocks A⁻¹ 0 0 (schur A B D)⁻¹ * Tᵀ := by
    rw [← hblockinv, ← hcongr, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    have hTu : IsUnit T.det := by rw [hTdef, elimT_det]; exact isUnit_one
    have hTtu : IsUnit Tᵀ.det := by rwa [det_transpose]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul _ hTtu, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hTu,
      Matrix.one_mul]
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hA]
  have hTj : Tᵀ *ᵥ Sum.elim u v = Sum.elim u (v - (Bᵀ * A⁻¹) *ᵥ u) := by
    have hT : Tᵀ = fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1 := by
      rw [hTdef, elimT, fromBlocks_transpose, transpose_neg, transpose_mul, hAinv]
      simp
    rw [hT, fromBlocks_mulVec]
    congr 1
    · simp
    · simp [neg_mulVec, sub_eq_add_neg, add_comm]
  have hform := form_congr (fromBlocks A⁻¹ 0 0 (schur A B D)⁻¹) Tᵀ (Sum.elim u v)
  rw [transpose_transpose, ← hinv, hTj] at hform
  rw [hform, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp

end Signature

/-! ## The amplitude -/

/-- `exp(i π sig M / 4) |det M|^{-1/2} exp(-(i / 2ħ) jᵀ M⁻¹ j)`. -/
noncomputable def fresnelAmp {k : Type*} [Fintype k] [DecidableEq k] (hbar : ℝ)
    (M : Matrix k k ℝ) (j : k → ℝ) : ℂ :=
  (VanVleck.detPrefactor M : ℂ) * Complex.exp (I * Real.pi * (signature M : ℂ) / 4) *
    Complex.exp (-(I / (2 * hbar)) * ((j ⬝ᵥ M⁻¹ *ᵥ j : ℝ) : ℂ))

/-- Formula (6): block elimination of determinant, signature phase and source. -/
theorem fresnelAmp_schur {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (hbar : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : Aᵀ = A)
    (hD : Dᵀ = D) (hAd : A.det ≠ 0) (hHd : (fromBlocks A B Bᵀ D).det ≠ 0)
    (u : n → ℝ) (v : m → ℝ) :
    fresnelAmp hbar (fromBlocks A B Bᵀ D) (Sum.elim u v) =
      fresnelAmp hbar A u * fresnelAmp hbar (schur A B D) (v - (Bᵀ * A⁻¹) *ᵥ u) := by
  have hdet : VanVleck.detPrefactor (fromBlocks A B Bᵀ D)
      = VanVleck.detPrefactor A * VanVleck.detPrefactor (schur A B D) := by
    unfold VanVleck.detPrefactor
    rw [det_schur A B D hA hAd]
    exact VanVleck.inv_sqrt_abs_mul _ _
  unfold fresnelAmp
  rw [hdet, signature_schur A B D hA hD hAd hHd, source_schur A B D hA hAd hHd]
  have h1 : Complex.exp (I * Real.pi * ((signature A + signature (schur A B D) : ℤ) : ℂ) / 4)
      = Complex.exp (I * Real.pi * (signature A : ℂ) / 4) *
        Complex.exp (I * Real.pi * (signature (schur A B D) : ℂ) / 4) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, Complex.ofReal_add, mul_add, Complex.exp_add]
  push_cast
  ring

end GaussianPhase

end Claim1lean
