module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2208_08980.AlphaEstimation
public import Papers.arxiv_2208_08980.BlockCircIndices
public import Papers.arxiv_2208_08980.Examples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Analysis of the Second Iterate of the Ricker Map ($r = 2.7$)

This module formalizes Example `\label{ex:Ricker2}` (`r = 27 / 10`) from Section 4 and Remark
`\label{rem:stoch}` from Appendix 6.3.4 of Elena Braverman and Alexandra Rodkina, *Stabilizing
multiple equilibria and cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms:

1. **Symmetry and exact uniqueness of period-2 equilibria**: For any $r > 0$ and $x > 0$,
   `Function.IsFixedPt (rickerMap r)^[2] x` implies `rickerMap r x = 2 - x`. Analyzing
   $h(x) = r(1 - x) - \ln(2 - x) + \ln x$ on $(0, 2)$ for $r > 2$ yields uniqueness of the
   nontrivial equilibria `ricker27K₁` $\in (213/1000, 215/1000)$ and `ricker27K₃` $= 2 - K_1 \in
   (1785/1000, 1787/1000)$, exact fixed-point characterization on $(0, \infty)$, and alternating
   displacement signs on $(0, K_1)$, $(K_1, 1)$, $(1, K_3)$, and $(K_3, \infty)$.
2. **One-sided Lipschitz and circulation-block bounds**: Proof of `IsFourEquilibriaMap` with
   $L = 17/10$ and $\delta = 0$, and `IsStochCirculationBlock` with $m = 0, r = 2$,
   $L^- = (30, 17/10)$, $L^+ = (17/10, 10)$, together with strict separation $L_1^+ < L_1^-$ and
   $L_3^- < L_3^+$ and exact evaluation $\beta_0 = \beta_1 = 17/27$.
3. **Deterministic stabilization**: Exact evaluation `underAlpha = 17/27` (`kZero = 1` for all
   $\beta \in (17/27, 1)$) and global convergence to $\{K_1, 1, K_3\}$ for all $x_0 > 0$ and
   controls above $17/27$.
4. **Source discrepancy disproofs**: Formal refutations of printed numerical claims in
   `\label{ex:Ricker2}`: $g(1/r) < 13/100$ (actual $\approx 0.1265$ vs. printed $0.142$),
   positive derivative of $G(249/1000, \cdot)$ at $3387/10000$, and non-membership of $249/1000$
   in `firstTrapSet` (with $249/1000 < \underline{\alpha}_0 \le \underline{\alpha}$) for every
   admissible $(L, \delta)$.

## Main declarations

* `Papers.«arxiv-2208.08980».rickerMap_of_isFixedPt_sq`,
  `Papers.«arxiv-2208.08980».ricker27K₁`, `Papers.«arxiv-2208.08980».ricker27K₃`,
  `Papers.«arxiv-2208.08980».isFixedPt_ricker27_sq_iff`.
* `Papers.«arxiv-2208.08980».ricker27_isFourEquilibriaMap`,
  `Papers.«arxiv-2208.08980».ricker27_isStochCirculationBlock`,
  `Papers.«arxiv-2208.08980».ricker27_oneSidedLip_strict_separation`.
* `Papers.«arxiv-2208.08980».ricker27_underAlpha_eq`,
  `Papers.«arxiv-2208.08980».ricker27_tendsto_isFixedPt_of_gt`.
* `Papers.«arxiv-2208.08980».ricker27_errata_false_claims`.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{ex:Ricker2}` (lines 690--738): `ricker27K₁`, `ricker27K₃`,
    `isFixedPt_ricker27_sq_iff`, `ricker27_isFourEquilibriaMap`, `ricker27_underAlpha_eq`,
    `ricker27_tendsto_isFixedPt_of_gt`, `ricker27_errata_false_claims`.
  * `\label{rem:stoch}` (line 1517): `ricker27_isStochCirculationBlock`.

## Formalization notes

* In Example 1 (lines 700--718), `arXiv:2208.08980v1` reports $g(1/r) \approx 0.142$
  (whereas $g(10/27) < 13/100$), places $x_{\min, 0.249} \approx 0.3387$ (whereas $G'(0.249,
  0.3387) > 0$), and claims $\beta = 0.249$ lies in the right-hand side of `\eqref{def:alpha0}`
  and satisfies $\beta > \underline{\alpha}$ (whereas $0.249 \notin \text{firstTrapSet}$ and
  $0.249 < \underline{\alpha}_0 \le \underline{\alpha}$ for every admissible $(L, \delta)$),
  formalized in `ricker27_errata_false_claims`.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Certified Rational `Real.exp` Helpers and `rickerMap` Calculus -/

private noncomputable def expTaylor8 (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 + t ^ 7 / 5040

private lemma expTaylor8_eq_sum (t : ℝ) :
    expTaylor8 t = ∑ i ∈ Finset.range 8, t ^ i / (Nat.factorial i : ℝ) := by
  simp only [expTaylor8, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial]
  push_cast
  ring

private lemma exp_ge_of_nonneg {x L : ℝ} (hx0 : 0 ≤ x)
    (hL : L ≤ (expTaylor8 (x / 16)) ^ 16) : L ≤ Real.exp x := by
  have hx16 : 0 ≤ x / 16 := by linarith
  have hsum : expTaylor8 (x / 16) ≤ Real.exp (x / 16) := by
    rw [expTaylor8_eq_sum]; exact Real.sum_le_exp_of_nonneg hx16 8
  have h0 : 0 ≤ expTaylor8 (x / 16) := by
    rw [expTaylor8_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ by positivity
  have hexp : Real.exp x = Real.exp (x / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  exact le_trans hL (pow_le_pow_left₀ h0 hsum 16)

private lemma exp_gt_of_nonneg {x L : ℝ} (hx0 : 0 ≤ x)
    (hL : L < (expTaylor8 (x / 16)) ^ 16) : L < Real.exp x :=
  lt_of_lt_of_le hL (exp_ge_of_nonneg hx0 le_rfl)

private lemma exp_le_of_nonneg {x U : ℝ} (hx0 : 0 ≤ x) (hx16 : x ≤ 16)
    (hU : (expTaylor8 (x / 16) + (x / 16) ^ 8 / 35840) ^ 16 ≤ U) : Real.exp x ≤ U := by
  have h0 : 0 ≤ x / 16 := by linarith
  have h1 : x / 16 ≤ 1 := by linarith
  have hbd := Real.exp_bound' h0 h1 (n := 8) (by omega)
  have hfac : (x / 16) ^ 8 * ((8 : ℕ) + 1 : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) =
      (x / 16) ^ 8 / 35840 := by
    have : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [this]; ring
  rw [← expTaylor8_eq_sum, hfac] at hbd
  have hexp : Real.exp x = Real.exp (x / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hbd 16) hU

private lemma exp_lt_of_nonneg {x U : ℝ} (hx0 : 0 ≤ x) (hx16 : x ≤ 16)
    (hU : (expTaylor8 (x / 16) + (x / 16) ^ 8 / 35840) ^ 16 < U) : Real.exp x < U :=
  lt_of_le_of_lt (exp_le_of_nonneg hx0 hx16 le_rfl) hU

private lemma exp_gt_of_nonpos {x L : ℝ} (hx16 : -16 ≤ x) (hx0 : x ≤ 0) (hL0 : 0 ≤ L)
    (hLU : L * (expTaylor8 (-x / 16) + (-x / 16) ^ 8 / 35840) ^ 16 < 1) : L < Real.exp x := by
  have hle := exp_le_of_nonneg (x := -x) (by linarith) (by linarith) le_rfl
  rw [← neg_neg x, Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hL0) hLU

private lemma exp_lt_of_nonpos {x U : ℝ} (hx0 : x ≤ 0) (hU0 : 0 < U)
    (hUL : 1 < U * (expTaylor8 (-x / 16)) ^ 16) : Real.exp x < U := by
  have hge := exp_ge_of_nonneg (x := -x) (by linarith) le_rfl
  rw [← neg_neg x, Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_lt_of_le hUL (mul_le_mul_of_nonneg_left hge hU0.le)

/-- Strict monotonicity of `rickerMap r` on $[0, 1/r]$ for $r > 0$. -/
theorem strictMonoOn_rickerMap {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (rickerMap r) (Set.Icc 0 (1 / r)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_rickerMap r).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rickerMap r x).deriv]
  exact mul_pos (sub_pos.mpr ((lt_div_iff₀' hr).mp hx.2)) (Real.exp_pos _)

/-- Strict antitonicity of `rickerMap r` on $[1/r, \infty)$ for $r > 0$. -/
theorem strictAntiOn_rickerMap {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (rickerMap r) (Set.Ici (1 / r)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_rickerMap r).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_rickerMap r x).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_iff₀' hr).mp hx)) (Real.exp_pos _)

/-- Exact derivative of the second iterate `(rickerMap r)^[2]` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_rickerMap_sq (r x : ℝ) :
    HasDerivAt (rickerMap r)^[2]
      ((1 - r * rickerMap r x) * Real.exp (r * (1 - rickerMap r x)) *
        ((1 - r * x) * Real.exp (r * (1 - x)))) x := by
  change HasDerivAt ((rickerMap r) ∘ (rickerMap r)) _ x
  exact (hasDerivAt_rickerMap r (rickerMap r x)).comp x (hasDerivAt_rickerMap r x)

private lemma abs_deriv_rickerMap_le_of_ge {r y : ℝ} (hr : 0 < r) (hy : 1 / r ≤ y) :
    |(1 - r * y) * Real.exp (r * (1 - y))| ≤ Real.exp (r - 2) := by
  set t : ℝ := r * y - 1
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [(div_le_iff₀' hr).mp hy]
  have habs : |(1 - r * y) * Real.exp (r * (1 - y))| =
      Real.exp (r - 2) * (t * Real.exp (1 - t)) := by
    rw [abs_mul, abs_of_nonpos (by dsimp [t] at ht0; linarith),
      abs_of_pos (Real.exp_pos _), show -(1 - r * y) = t by dsimp [t]; ring,
      show r * (1 - y) = (r - 2) + (1 - t) by dsimp [t]; ring, Real.exp_add]
    ring
  have hte : t * Real.exp (1 - t) ≤ 1 := by
    have h1 := Real.add_one_le_exp (t - 1)
    have h2 : t * Real.exp (1 - t) ≤ Real.exp (t - 1) * Real.exp (1 - t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, show t - 1 + (1 - t) = 0 by ring, Real.exp_zero] at h2
    exact h2
  rw [habs]
  simpa using mul_le_mul_of_nonneg_left hte (Real.exp_pos _).le

/-! ### 2. Symmetry Lemma, Uniqueness, Localization, and Alternating Signs -/

/-- Symmetry of positive period-2 equilibria of `rickerMap r`: for any $r > 0$ and $x > 0$,
`Function.IsFixedPt (rickerMap r)^[2] x` implies `rickerMap r x = 2 - x`. -/
theorem rickerMap_of_isFixedPt_sq {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hfix : Function.IsFixedPt (rickerMap r)^[2] x) : rickerMap r x = 2 - x := by
  set y := rickerMap r x
  have hxy : rickerMap r y = x := hfix.eq
  have hprod : x * Real.exp (r * (2 - x - y)) = x := by
    calc x * Real.exp (r * (2 - x - y))
        = (x * Real.exp (r * (1 - x))) * Real.exp (r * (1 - y)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = y * Real.exp (r * (1 - y)) := by dsimp [y]; rw [rickerMap_apply]
      _ = rickerMap r y := (rickerMap_apply r y).symm
      _ = x := hxy
  have hexp : Real.exp (r * (2 - x - y)) = Real.exp 0 := by
    rw [Real.exp_zero]; exact mul_left_cancel₀ hx.ne' (by linarith [hprod])
  rcases mul_eq_zero.mp (Real.exp_injective hexp) with hr0 | h2xy
  · exact absurd hr0 hr.ne'
  · linarith

private noncomputable def rickerLogEq (r x : ℝ) : ℝ :=
  r * (1 - x) - Real.log (2 - x) + Real.log x

private lemma rickerLogEq_continuousOn (r : ℝ) :
    ContinuousOn (rickerLogEq r) (Set.Ioo 0 2) := by
  refine ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.sub ?_).add ?_
  · exact Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun x hx ↦ sub_ne_zero.mpr hx.2.ne'
  · exact Real.continuousOn_log.comp continuousOn_id fun x hx ↦ hx.1.ne'

private lemma rickerLogEq_one (r : ℝ) : rickerLogEq r 1 = 0 := by
  simp [rickerLogEq, show (2 : ℝ) - 1 = 1 by norm_num]

private lemma rickerLogEq_symm (r x : ℝ) : rickerLogEq r (2 - x) = -rickerLogEq r x := by
  simp only [rickerLogEq, show (2 : ℝ) - (2 - x) = x by ring]; ring

private lemma rickerLogEq_lt_zero_iff {r x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    rickerLogEq r x < 0 ↔ rickerMap r x < 2 - x := by
  have hx0 : 0 < x := hx.1
  have hx2 : 0 < 2 - x := sub_pos.mpr hx.2
  rw [rickerMap_apply, ← Real.log_lt_log_iff (mul_pos hx0 (Real.exp_pos _)) hx2,
    Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp, rickerLogEq]
  constructor <;> intro h <;> linarith

private lemma rickerLogEq_gt_zero_iff {r x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    0 < rickerLogEq r x ↔ 2 - x < rickerMap r x := by
  have hx0 : 0 < x := hx.1
  have hx2 : 0 < 2 - x := sub_pos.mpr hx.2
  rw [rickerMap_apply, ← Real.log_lt_log_iff hx2 (mul_pos hx0 (Real.exp_pos _)),
    Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp, rickerLogEq]
  constructor <;> intro h <;> linarith

private lemma rickerLogEq_eq_zero_iff {r x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    rickerLogEq r x = 0 ↔ rickerMap r x = 2 - x := by
  have hx0 : 0 < x := hx.1
  have hx2 : 0 < 2 - x := sub_pos.mpr hx.2
  rw [rickerMap_apply, ← Real.log_injOn_pos.eq_iff (mul_pos hx0 (Real.exp_pos _)) hx2,
    Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp, rickerLogEq]
  constructor <;> intro h <;> linarith

private lemma hasDerivAt_rickerLogEq {r x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    HasDerivAt (rickerLogEq r) (-r + 2 / (x * (2 - x))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ r * (1 - y)) (-r) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul r
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (2 - y)) ((2 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x ((hasDerivAt_id' x).const_sub 2)
  have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.1.ne'
  have hsum := (h1.sub h2).add h3
  have hval : -r - (2 - x)⁻¹ * -1 + x⁻¹ = -r + 2 / (x * (2 - x)) := by
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']; ring
  rwa [hval] at hsum

private lemma rickerLogEq_deriv_factor {r x : ℝ} (hr : r ≠ 0) (hx : x ∈ Set.Ioo 0 2) :
    -r + 2 / (x * (2 - x)) = r * ((1 - x) ^ 2 - (1 - 2 / r)) / (x * (2 - x)) := by
  field_simp [hr, hx.1.ne', (sub_pos.mpr hx.2).ne']; ring

private lemma rickerLogEq_unique_zero_Ioo {r : ℝ} (hr : 2 < r) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo 0 1) (hx₂ : x₂ ∈ Set.Ioo 0 1)
    (hz₁ : rickerLogEq r x₁ = 0) (hz₂ : rickerLogEq r x₂ = 0) : x₁ = x₂ := by
  set s : ℝ := Real.sqrt (1 - 2 / r)
  have h12r : 0 < 1 - 2 / r := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h12r
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h12r.le (by linarith [div_pos zero_lt_two (by linarith : 0 < r)])
  have hs_sq : s ^ 2 = 1 - 2 / r := Real.sq_sqrt h12r.le
  have hanti : StrictAntiOn (rickerLogEq r) (Set.Icc (1 - s) (1 + s)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((rickerLogEq_continuousOn r).mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hy02 : y ∈ Set.Ioo 0 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [(hasDerivAt_rickerLogEq hy02).deriv, rickerLogEq_deriv_factor (by linarith) hy02]
    have hsq_lt : (1 - y) ^ 2 < s ^ 2 := by
      have habs : |1 - y| < s := abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (1 - y)]) habs
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by linarith) (by linarith [hs_sq]))
      (mul_pos hy02.1 (sub_pos.mpr hy02.2))
  have hmono : StrictMonoOn (rickerLogEq r) (Set.Ioc 0 (1 - s)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      ((rickerLogEq_continuousOn r).mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
      fun y hy ↦ ?_
    rw [interior_Ioc] at hy
    have hy02 : y ∈ Set.Ioo 0 2 := ⟨hy.1, by linarith [hy.2]⟩
    rw [(hasDerivAt_rickerLogEq hy02).deriv, rickerLogEq_deriv_factor (by linarith) hy02]
    have hsq_gt : s ^ 2 < (1 - y) ^ 2 := by nlinarith [hy.2]
    exact div_pos (mul_pos (by linarith) (by linarith [hs_sq]))
      (mul_pos hy02.1 (sub_pos.mpr hy02.2))
  have hle_s : ∀ x ∈ Set.Ioo 0 1, rickerLogEq r x = 0 → x ∈ Set.Ioc 0 (1 - s) := by
    intro x hx hzx
    refine ⟨hx.1, not_lt.mp fun hgt ↦ ?_⟩
    have hpos := hanti ⟨hgt.le, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2
    rw [rickerLogEq_one, hzx] at hpos; exact lt_irrefl 0 hpos
  exact hmono.injOn (hle_s x₁ hx₁ hz₁) (hle_s x₂ hx₂ hz₂) (hz₁.trans hz₂.symm)

private lemma ricker27_f_213_lt : rickerMap (27 / 10) (213 / 1000) < 2 - 213 / 1000 := by
  rw [rickerMap_apply]
  have hexp : Real.exp ((27 / 10) * (1 - 213 / 1000)) < 8389 / 1000 :=
    exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
  linarith

private lemma ricker27_f_215_gt : 2 - 215 / 1000 < rickerMap (27 / 10) (215 / 1000) := by
  rw [rickerMap_apply]
  have hexp : (8303 / 1000 : ℝ) < Real.exp ((27 / 10) * (1 - 215 / 1000)) :=
    exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)
  linarith

private lemma exists_ricker27K₁ :
    ∃ x ∈ Set.Ioo (213 / 1000 : ℝ) (215 / 1000), rickerLogEq (27 / 10) x = 0 := by
  have h1 : rickerLogEq (27 / 10) (213 / 1000) < 0 :=
    (rickerLogEq_lt_zero_iff ⟨by norm_num, by norm_num⟩).mpr ricker27_f_213_lt
  have h2 : 0 < rickerLogEq (27 / 10) (215 / 1000) :=
    (rickerLogEq_gt_zero_iff ⟨by norm_num, by norm_num⟩).mpr ricker27_f_215_gt
  have hcont : ContinuousOn (rickerLogEq (27 / 10)) (Set.Icc (213 / 1000) (215 / 1000)) :=
    (rickerLogEq_continuousOn (27 / 10)).mono fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc (by norm_num : (213 / 1000 : ℝ) ≤ 215 / 1000)
    hcont ⟨h1.le, h2.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun heq ↦ by linarith [heq ▸ hzx],
    lt_of_le_of_ne hx.2 fun heq ↦ by linarith [heq ▸ hzx]⟩, hzx⟩

/-- Unique equilibrium $K_1 \in (0, 1)$ of `(rickerMap (27 / 10))^[2]`. -/
noncomputable def ricker27K₁ : ℝ := Classical.choose exists_ricker27K₁

/-- Unique equilibrium $K_3 = 2 - K_1 \in (1, 2)$ of `(rickerMap (27 / 10))^[2]`. -/
noncomputable def ricker27K₃ : ℝ := 2 - ricker27K₁

/-- Definitional unfolding of `ricker27K₃`. -/
lemma ricker27K₃_def : ricker27K₃ = 2 - ricker27K₁ := by rfl

private lemma rickerLogEq_ricker27K₁ : rickerLogEq (27 / 10) ricker27K₁ = 0 :=
  (Classical.choose_spec exists_ricker27K₁).2

/-- Enclosure $213 / 1000 < K_1 < 215 / 1000$. -/
theorem ricker27K₁_bounds : 213 / 1000 < ricker27K₁ ∧ ricker27K₁ < 215 / 1000 :=
  (Classical.choose_spec exists_ricker27K₁).1

/-- Enclosure $1785 / 1000 < K_3 < 1787 / 1000$. -/
theorem ricker27K₃_bounds : 1785 / 1000 < ricker27K₃ ∧ ricker27K₃ < 1787 / 1000 := by
  rw [ricker27K₃_def]; obtain ⟨h1, h2⟩ := ricker27K₁_bounds; exact ⟨by linarith, by linarith⟩

/-- Period-2 exchange identity $f_{2.7}(K_1) = K_3$ and $f_{2.7}(K_3) = K_1$. -/
theorem ricker27_symm :
    rickerMap (27 / 10) ricker27K₁ = ricker27K₃ ∧
    rickerMap (27 / 10) ricker27K₃ = ricker27K₁ := by
  obtain ⟨h1, h2⟩ := ricker27K₁_bounds
  have hf1 : rickerMap (27 / 10) ricker27K₁ = ricker27K₃ := by
    rw [ricker27K₃_def]
    exact (rickerLogEq_eq_zero_iff ⟨by linarith, by linarith⟩).mp rickerLogEq_ricker27K₁
  have hf3 : rickerMap (27 / 10) ricker27K₃ = ricker27K₁ := by
    have hs : rickerLogEq (27 / 10) (2 - ricker27K₁) = 0 := by
      rw [rickerLogEq_symm, rickerLogEq_ricker27K₁, neg_zero]
    rw [ricker27K₃_def]
    have h := (rickerLogEq_eq_zero_iff ⟨by linarith, by linarith⟩).mp hs
    linarith
  exact ⟨hf1, hf3⟩

/-- Exact characterization of all positive fixed points of `(rickerMap (27 / 10))^[2]`:
`Function.IsFixedPt (rickerMap (27 / 10))^[2] x ↔ x = ricker27K₁ ∨ x = 1 ∨ x = ricker27K₃`. -/
theorem isFixedPt_ricker27_sq_iff {x : ℝ} (hx : 0 < x) :
    Function.IsFixedPt (rickerMap (27 / 10))^[2] x ↔
      x = ricker27K₁ ∨ x = 1 ∨ x = ricker27K₃ := by
  constructor
  · intro hfix
    have hsym := rickerMap_of_isFixedPt_sq (by norm_num) hx hfix
    have hx2 : x < 2 := by linarith [rickerMap_pos (27 / 10) hx]
    have hzx := (rickerLogEq_eq_zero_iff ⟨hx, hx2⟩).mpr hsym
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · left
      exact rickerLogEq_unique_zero_Ioo (by norm_num) ⟨hx, hx1⟩
        ⟨by linarith [ricker27K₁_bounds.1], by linarith [ricker27K₁_bounds.2]⟩ hzx
        rickerLogEq_ricker27K₁
    · exact Or.inr (Or.inl rfl)
    · right; right
      have h2x : 2 - x ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
      have hsym_eq : rickerLogEq (27 / 10) (2 - x) = 0 := by
        rw [rickerLogEq_symm, hzx, neg_zero]
      have heq := rickerLogEq_unique_zero_Ioo (by norm_num) h2x
        ⟨by linarith [ricker27K₁_bounds.1], by linarith [ricker27K₁_bounds.2]⟩ hsym_eq
        rickerLogEq_ricker27K₁
      rw [ricker27K₃_def]; linarith
  · rintro (rfl | rfl | rfl)
    · change rickerMap (27 / 10) (rickerMap (27 / 10) ricker27K₁) = ricker27K₁
      rw [ricker27_symm.1, ricker27_symm.2]
    · simp [Function.IsFixedPt]
    · change rickerMap (27 / 10) (rickerMap (27 / 10) ricker27K₃) = ricker27K₃
      rw [ricker27_symm.2, ricker27_symm.1]

/-- Exact characterization of all nonnegative fixed points of `(rickerMap (27 / 10))^[2]`. -/
theorem isFixedPt_ricker27_sq_iff_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Function.IsFixedPt (rickerMap (27 / 10))^[2] x ↔
      x = 0 ∨ x = ricker27K₁ ∨ x = 1 ∨ x = ricker27K₃ := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Function.IsFixedPt]
  · rw [isFixedPt_ricker27_sq_iff hpos]; simp [hpos.ne']

private lemma ricker27_exp_17_bounds :
    (547 / 100 : ℝ) < Real.exp (17 / 10) ∧ Real.exp (17 / 10) < 548 / 100 :=
  ⟨exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num),
    exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)⟩

/-- Global upper bound `(rickerMap (27 / 10))^[2] x ≤ 203 / 100`. -/
theorem ricker27_sq_le (x : ℝ) : (rickerMap (27 / 10))^[2] x ≤ 203 / 100 := by
  have h1 := rickerMap_sq_le_max (r := 27 / 10) (by norm_num) x
  have h2 : Real.exp ((27 / 10 : ℝ) - 1) / (27 / 10) < 203 / 100 := by
    have hlt := ricker27_exp_17_bounds.2
    rw [show (27 / 10 : ℝ) - 1 = 17 / 10 by norm_num]; linarith
  exact le_trans h1 h2.le

private lemma ricker27_sq_at_inv_bounds :
    12 / 100 < (rickerMap (27 / 10))^[2] (10 / 27) ∧
    (rickerMap (27 / 10))^[2] (10 / 27) < 13 / 100 := by
  change 12 / 100 < rickerMap (27 / 10) (rickerMap (27 / 10) (10 / 27)) ∧
    rickerMap (27 / 10) (rickerMap (27 / 10) (10 / 27)) < 13 / 100
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hf_eq : rickerMap (27 / 10) (10 / 27) = (10 / 27) * Real.exp (17 / 10) := by
    rw [rickerMap_apply]; ring_nf
  have hf_lo : (81 / 40 : ℝ) < rickerMap (27 / 10) (10 / 27) := by
    rw [hf_eq]; linarith [ricker27_exp_17_bounds.1]
  have hf_hi : rickerMap (27 / 10) (10 / 27) < 203 / 100 := by
    rw [hf_eq]; linarith [ricker27_exp_17_bounds.2]
  have hanti := strictAntiOn_rickerMap (r := 27 / 10) (by norm_num)
  have hge : rickerMap (27 / 10) (203 / 100) <
      rickerMap (27 / 10) (rickerMap (27 / 10) (10 / 27)) :=
    hanti (by rw [Set.mem_Ici, h1r]; linarith) (by rw [Set.mem_Ici, h1r]; norm_num) hf_hi
  have hle : rickerMap (27 / 10) (rickerMap (27 / 10) (10 / 27)) <
      rickerMap (27 / 10) (81 / 40) :=
    hanti (by rw [Set.mem_Ici, h1r]; norm_num) (by rw [Set.mem_Ici, h1r]; linarith) hf_lo
  have hl : 12 / 100 < rickerMap (27 / 10) (203 / 100) := by
    rw [rickerMap_apply]
    have hexp : (60 / 1000 : ℝ) < Real.exp ((27 / 10) * (1 - 203 / 100)) :=
      exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hu : rickerMap (27 / 10) (81 / 40) < 13 / 100 := by
    rw [rickerMap_apply]
    have hexp : Real.exp ((27 / 10) * (1 - 81 / 40)) < 64 / 1000 :=
      exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  exact ⟨lt_trans hl hge, lt_trans hle hu⟩

private lemma ricker27_sq_at_tenth_gt : (78 / 100 : ℝ) < (rickerMap (27 / 10))^[2] (1 / 10) := by
  change 78 / 100 < rickerMap (27 / 10) (rickerMap (27 / 10) (1 / 10))
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hf_hi : rickerMap (27 / 10) (1 / 10) < 114 / 100 := by
    rw [rickerMap_apply]
    have hexp : Real.exp ((27 / 10) * (1 - 1 / 10)) < 114 / 10 :=
      exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hf_lo : (10 / 27 : ℝ) < rickerMap (27 / 10) (1 / 10) := by
    rw [rickerMap_apply]
    have hexp : (113 / 10 : ℝ) < Real.exp ((27 / 10) * (1 - 1 / 10)) :=
      exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hge := (strictAntiOn_rickerMap (r := 27 / 10) (by norm_num))
    (by rw [Set.mem_Ici, h1r]; linarith) (by rw [Set.mem_Ici, h1r]; norm_num) hf_hi
  have hl : (78 / 100 : ℝ) < rickerMap (27 / 10) (114 / 100) := by
    rw [rickerMap_apply]
    have hexp : (685 / 1000 : ℝ) < Real.exp ((27 / 10) * (1 - 114 / 100)) :=
      exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  exact lt_trans hl hge

private lemma ricker27_sq_at_151_gt :
    (2026 / 1000 : ℝ) < (rickerMap (27 / 10))^[2] (151 / 100) := by
  change 2026 / 1000 < rickerMap (27 / 10) (rickerMap (27 / 10) (151 / 100))
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hf_lo : (10 / 27 : ℝ) < rickerMap (27 / 10) (151 / 100) := by
    rw [rickerMap_apply]
    have hexp : (246 / 1000 : ℝ) < Real.exp ((27 / 10) * (1 - 151 / 100)) :=
      exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hf_hi : rickerMap (27 / 10) (151 / 100) < 382 / 1000 := by
    rw [rickerMap_apply]
    have hexp : Real.exp ((27 / 10) * (1 - 151 / 100)) < 2529 / 10000 :=
      exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hge := (strictAntiOn_rickerMap (r := 27 / 10) (by norm_num))
    (by rw [Set.mem_Ici, h1r]; linarith) (by rw [Set.mem_Ici, h1r]; norm_num) hf_hi
  have hl : (2026 / 1000 : ℝ) < rickerMap (27 / 10) (382 / 1000) := by
    rw [rickerMap_apply]
    have hexp : (5304 / 1000 : ℝ) < Real.exp ((27 / 10) * (1 - 382 / 1000)) :=
      exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  exact lt_trans hl hge

private lemma ricker27_sq_at_eleven_fifths_lt :
    (rickerMap (27 / 10))^[2] (11 / 5) < 102 / 100 := by
  change rickerMap (27 / 10) (rickerMap (27 / 10) (11 / 5)) < 102 / 100
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hf_pos : 0 ≤ rickerMap (27 / 10) (11 / 5) := rickerMap_nonneg _ (by norm_num)
  have hf_hi : rickerMap (27 / 10) (11 / 5) < 863 / 10000 := by
    rw [rickerMap_apply]
    have hexp : Real.exp ((27 / 10) * (1 - 11 / 5)) < 392 / 10000 :=
      exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hle := (strictMonoOn_rickerMap (r := 27 / 10) (by norm_num))
    ⟨hf_pos, by rw [h1r]; linarith⟩ ⟨by norm_num, by rw [h1r]; norm_num⟩ hf_hi
  have hu : rickerMap (27 / 10) (863 / 10000) < 102 / 100 := by
    rw [rickerMap_apply]
    have hexp : Real.exp ((27 / 10) * (1 - 863 / 10000)) < 1179 / 100 :=
      exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  exact lt_trans hle hu

private lemma sign_const_of_ne_zero {F : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hcont : ContinuousOn F s) (hne : ∀ x ∈ s, F x ≠ 0) {a : ℝ} (ha : a ∈ s) :
    (0 < F a → ∀ x ∈ s, 0 < F x) ∧ (F a < 0 → ∀ x ∈ s, F x < 0) := by
  constructor
  · intro hpos x hx
    by_contra hle; push Not at hle
    have h0 : (0 : ℝ) ∈ Set.Icc (F x) (F a) := ⟨hle, hpos.le⟩
    obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hx ha hcont h0
    exact hne z hz hz0
  · intro hneg x hx
    by_contra hge; push Not at hge
    have h0 : (0 : ℝ) ∈ Set.Icc (F a) (F x) := ⟨hneg.le, hge⟩
    obtain ⟨z, hz, hz0⟩ := hs.intermediate_value ha hx hcont h0
    exact hne z hz hz0

private lemma continuous_ricker27_sq : Continuous (rickerMap (27 / 10))^[2] :=
  (continuous_rickerMap (27 / 10)).comp (continuous_rickerMap (27 / 10))

private lemma differentiable_ricker27_sq : Differentiable ℝ (rickerMap (27 / 10))^[2] :=
  fun x ↦ (hasDerivAt_rickerMap_sq (27 / 10) x).differentiableAt

/-- Positive displacement `0 < (rickerMap (27 / 10))^[2] x - x` on `(0, ricker27K₁)`. -/
theorem ricker27_sq_sub_pos_Ioo_zero_K₁ {x : ℝ} (hx : x ∈ Set.Ioo 0 ricker27K₁) :
    0 < (rickerMap (27 / 10))^[2] x - x := by
  refine (sign_const_of_ne_zero (F := fun y ↦ (rickerMap (27 / 10))^[2] y - y) isPreconnected_Ioo
    (continuous_ricker27_sq.sub continuous_id).continuousOn
    (fun y hy h0 ↦ ?_) (a := 1 / 10) ⟨by norm_num, by linarith [ricker27K₁_bounds.1]⟩).1
    (by linarith [ricker27_sq_at_tenth_gt]) x hx
  rcases (isFixedPt_ricker27_sq_iff hy.1).mp (sub_eq_zero.mp h0) with h | h | h
  · exact hy.2.ne h
  · linarith [hy.2, ricker27K₁_bounds.2, h]
  · linarith [hy.2, ricker27K₁_bounds.2, ricker27K₃_bounds.1, h]

/-- Negative displacement `(rickerMap (27 / 10))^[2] x - x < 0` on `(ricker27K₁, 1)`. -/
theorem ricker27_sq_sub_neg_Ioo_K₁_one {x : ℝ} (hx : x ∈ Set.Ioo ricker27K₁ 1) :
    (rickerMap (27 / 10))^[2] x - x < 0 := by
  refine (sign_const_of_ne_zero (F := fun y ↦ (rickerMap (27 / 10))^[2] y - y) isPreconnected_Ioo
    (continuous_ricker27_sq.sub continuous_id).continuousOn
    (fun y hy h0 ↦ ?_) (a := 10 / 27)
    ⟨by linarith [ricker27K₁_bounds.2], by norm_num⟩).2
    (by linarith [ricker27_sq_at_inv_bounds.2]) x hx
  have hy0 : 0 < y := lt_trans (by linarith [ricker27K₁_bounds.1]) hy.1
  rcases (isFixedPt_ricker27_sq_iff hy0).mp (sub_eq_zero.mp h0) with h | h | h
  · exact hy.1.ne' h
  · exact hy.2.ne h
  · linarith [hy.2, ricker27K₃_bounds.1, h]

/-- Positive displacement `0 < (rickerMap (27 / 10))^[2] x - x` on `(1, ricker27K₃)`. -/
theorem ricker27_sq_sub_pos_Ioo_one_K₃ {x : ℝ} (hx : x ∈ Set.Ioo 1 ricker27K₃) :
    0 < (rickerMap (27 / 10))^[2] x - x := by
  refine (sign_const_of_ne_zero (F := fun y ↦ (rickerMap (27 / 10))^[2] y - y) isPreconnected_Ioo
    (continuous_ricker27_sq.sub continuous_id).continuousOn
    (fun y hy h0 ↦ ?_) (a := 151 / 100)
    ⟨by norm_num, by linarith [ricker27K₃_bounds.1]⟩).1
    (by linarith [ricker27_sq_at_151_gt]) x hx
  have hy0 : 0 < y := lt_trans zero_lt_one hy.1
  rcases (isFixedPt_ricker27_sq_iff hy0).mp (sub_eq_zero.mp h0) with h | h | h
  · linarith [hy.1, ricker27K₁_bounds.2, h]
  · exact hy.1.ne' h
  · exact hy.2.ne h

/-- Negative displacement `(rickerMap (27 / 10))^[2] x - x < 0` on `(ricker27K₃, ∞)`. -/
theorem ricker27_sq_sub_neg_Ioi_K₃ {x : ℝ} (hx : x ∈ Set.Ioi ricker27K₃) :
    (rickerMap (27 / 10))^[2] x - x < 0 := by
  refine (sign_const_of_ne_zero (F := fun y ↦ (rickerMap (27 / 10))^[2] y - y) isPreconnected_Ioi
    (continuous_ricker27_sq.sub continuous_id).continuousOn
    (fun y hy h0 ↦ ?_) (a := 3) (Set.mem_Ioi.mpr (by linarith [ricker27K₃_bounds.2]))).2
    (by linarith [ricker27_sq_le 3]) x hx
  have hy_gt : ricker27K₃ < y := Set.mem_Ioi.mp hy
  have hy0 : 0 < y := lt_trans (by linarith [ricker27K₃_bounds.1]) hy_gt
  rcases (isFixedPt_ricker27_sq_iff hy0).mp (sub_eq_zero.mp h0) with h | h | h
  · linarith [hy_gt, ricker27K₁_bounds.2, ricker27K₃_bounds.1, h]
  · linarith [hy_gt, ricker27K₃_bounds.1, h]
  · exact hy_gt.ne' h

/-! ### 3. Derivative & One-Sided Lipschitz Bounds (`IsFourEquilibriaMap` & Block) -/

private lemma ricker27_deriv_ge_neg_of_Icc_left {a b Lfa Ufb Uea Uefa : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb : b ≤ 10 / 27) (hLfa1 : 1 ≤ Lfa)
    (hfa : Lfa ≤ rickerMap (27 / 10) a) (hfb : rickerMap (27 / 10) b ≤ Ufb)
    (hefa : Real.exp ((27 / 10) * (1 - Lfa)) ≤ Uefa)
    (hea : Real.exp ((27 / 10) * (1 - a)) ≤ Uea)
    (hprod : ((27 / 10) * Ufb - 1) * Uefa * ((1 - (27 / 10) * a) * Uea) ≤ 17 / 10)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    -(17 / 10 : ℝ) ≤ deriv (rickerMap (27 / 10))^[2] x := by
  rw [(hasDerivAt_rickerMap_sq (27 / 10) x).deriv]
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hmono := strictMonoOn_rickerMap (r := 27 / 10) (by norm_num)
  have hfx_lo : Lfa ≤ rickerMap (27 / 10) x := le_trans hfa
    (hmono.monotoneOn ⟨ha0.le, by rw [h1r]; linarith⟩
      ⟨le_trans ha0.le hx.1, by rw [h1r]; linarith [hx.2]⟩ hx.1)
  have hfx_hi : rickerMap (27 / 10) x ≤ Ufb := le_trans
    (hmono.monotoneOn ⟨le_trans ha0.le hx.1, by rw [h1r]; linarith [hx.2]⟩
      ⟨le_trans ha0.le hab, by rw [h1r]; linarith⟩ hx.2) hfb
  have h2 : (27 / 10 : ℝ) * rickerMap (27 / 10) x - 1 ≤ (27 / 10) * Ufb - 1 := by linarith
  have h3 : Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) ≤ Uefa :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hefa
  have h4 : 0 ≤ 1 - (27 / 10 : ℝ) * x := by linarith [hx.2]
  have h5 : 1 - (27 / 10 : ℝ) * x ≤ 1 - (27 / 10) * a := by linarith [hx.1]
  have h6 : Real.exp ((27 / 10) * (1 - x)) ≤ Uea :=
    le_trans (Real.exp_le_exp.mpr (by linarith [hx.1])) hea
  have hA : ((27 / 10) * rickerMap (27 / 10) x - 1) *
      Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) ≤ ((27 / 10) * Ufb - 1) * Uefa :=
    mul_le_mul h2 h3 (Real.exp_pos _).le (by linarith)
  have hB : (1 - (27 / 10 : ℝ) * x) * Real.exp ((27 / 10) * (1 - x)) ≤
      (1 - (27 / 10) * a) * Uea :=
    mul_le_mul h5 h6 (Real.exp_pos _).le (by linarith)
  have hAB := mul_le_mul hA hB (mul_nonneg h4 (Real.exp_pos _).le)
    (mul_nonneg (by linarith) (le_trans (Real.exp_pos _).le hefa))
  have hid : (1 - (27 / 10) * rickerMap (27 / 10) x) *
      Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) *
        ((1 - (27 / 10) * x) * Real.exp ((27 / 10) * (1 - x))) =
      -(((27 / 10) * rickerMap (27 / 10) x - 1) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) *
          ((1 - (27 / 10) * x) * Real.exp ((27 / 10) * (1 - x)))) := by ring
  rw [hid]; linarith

private lemma ricker27_f_164_lt : rickerMap (27 / 10) (164 / 100) < 10 / 27 := by
  rw [rickerMap_apply]
  have hexp : Real.exp ((27 / 10) * (1 - 164 / 100)) < 178 / 1000 :=
    exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
  linarith

private lemma ricker27_deriv_ge_neg_of_Icc_right {a b Lfb Uefb Uea : ℝ}
    (ha : 164 / 100 ≤ a) (hab : a ≤ b)
    (hfb : Lfb ≤ rickerMap (27 / 10) b)
    (hefb : Real.exp ((27 / 10) * (1 - Lfb)) ≤ Uefb)
    (hea : Real.exp ((27 / 10) * (1 - a)) ≤ Uea)
    (hprod : ((1 - (27 / 10) * Lfb) * Uefb) * (((27 / 10) * b - 1) * Uea) ≤ 17 / 10)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    -(17 / 10 : ℝ) ≤ deriv (rickerMap (27 / 10))^[2] x := by
  rw [(hasDerivAt_rickerMap_sq (27 / 10) x).deriv]
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hanti := strictAntiOn_rickerMap (r := 27 / 10) (by norm_num)
  have hfx_lo : Lfb ≤ rickerMap (27 / 10) x := le_trans hfb
    (hanti.antitoneOn (by rw [Set.mem_Ici, h1r]; linarith [hx.1])
      (by rw [Set.mem_Ici, h1r]; linarith [hx.1, hx.2]) hx.2)
  have hfx_hi : rickerMap (27 / 10) x ≤ 10 / 27 := le_trans
    (hanti.antitoneOn (by rw [Set.mem_Ici, h1r]; norm_num)
      (by rw [Set.mem_Ici, h1r]; linarith [hx.1]) (le_trans ha hx.1))
    ricker27_f_164_lt.le
  have h1 : 0 ≤ 1 - (27 / 10 : ℝ) * rickerMap (27 / 10) x := by linarith
  have h2 : 1 - (27 / 10 : ℝ) * rickerMap (27 / 10) x ≤ 1 - (27 / 10) * Lfb := by linarith
  have h3 : Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) ≤ Uefb :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hefb
  have h4 : 0 ≤ (27 / 10 : ℝ) * x - 1 := by linarith [hx.1]
  have h5 : (27 / 10 : ℝ) * x - 1 ≤ (27 / 10) * b - 1 := by linarith [hx.2]
  have h6 : Real.exp ((27 / 10) * (1 - x)) ≤ Uea :=
    le_trans (Real.exp_le_exp.mpr (by linarith [hx.1])) hea
  have hA : (1 - (27 / 10 : ℝ) * rickerMap (27 / 10) x) *
      Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) ≤ (1 - (27 / 10) * Lfb) * Uefb :=
    mul_le_mul h2 h3 (Real.exp_pos _).le (by linarith [h1])
  have hB : ((27 / 10 : ℝ) * x - 1) * Real.exp ((27 / 10) * (1 - x)) ≤
      ((27 / 10) * b - 1) * Uea :=
    mul_le_mul h5 h6 (Real.exp_pos _).le (by linarith [h4])
  have hAB := mul_le_mul hA hB (mul_nonneg h4 (Real.exp_pos _).le)
    (mul_nonneg (by linarith [h1]) (le_trans (Real.exp_pos _).le hefb))
  have hid : (1 - (27 / 10) * rickerMap (27 / 10) x) *
      Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) *
        ((1 - (27 / 10) * x) * Real.exp ((27 / 10) * (1 - x))) =
      -((1 - (27 / 10) * rickerMap (27 / 10) x) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x)) *
          (((27 / 10) * x - 1) * Real.exp ((27 / 10) * (1 - x)))) := by ring
  rw [hid]; linarith

private lemma ricker27_deriv_ge_neg_left_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (213 / 1000) (10 / 27)) :
    -(17 / 10 : ℝ) ≤ deriv (rickerMap (27 / 10))^[2] x := by
  have he_213_lo : (8371 / 1000 : ℝ) ≤ Real.exp ((27 / 10) * (1 - 213 / 1000)) :=
    (exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
  have he_213_hi : Real.exp ((27 / 10) * (1 - 213 / 1000)) ≤ 8373 / 1000 :=
    (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
  have he_22_lo : (8214 / 1000 : ℝ) ≤ Real.exp ((27 / 10) * (1 - 22 / 100)) :=
    (exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
  have he_22_hi : Real.exp ((27 / 10) * (1 - 22 / 100)) ≤ 8216 / 1000 :=
    (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
  have he_25_lo : (7576 / 1000 : ℝ) ≤ Real.exp ((27 / 10) * (1 - 25 / 100)) :=
    (exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
  have he_25_hi : Real.exp ((27 / 10) * (1 - 25 / 100)) ≤ 7577 / 1000 :=
    (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
  rcases le_or_gt x (22 / 100) with h22 | h22
  · exact ricker27_deriv_ge_neg_of_Icc_left (a := 213 / 1000) (b := 22 / 100)
      (Lfa := 1783 / 1000) (Ufb := 1808 / 1000) (Uea := 8373 / 1000) (Uefa := 121 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [rickerMap_apply]; linarith) (by rw [rickerMap_apply]; linarith)
      (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
      he_213_hi (by norm_num) ⟨hx.1.le, h22⟩
  · rcases le_or_gt x (25 / 100) with h25 | h25
    · exact ricker27_deriv_ge_neg_of_Icc_left (a := 22 / 100) (b := 25 / 100)
        (Lfa := 1807 / 1000) (Ufb := 1895 / 1000) (Uea := 8216 / 1000) (Uefa := 114 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [rickerMap_apply]; linarith) (by rw [rickerMap_apply]; linarith)
        (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
        he_22_hi (by norm_num) ⟨h22.le, h25⟩
    · exact ricker27_deriv_ge_neg_of_Icc_left (a := 25 / 100) (b := 10 / 27)
        (Lfa := 1894 / 1000) (Ufb := 203 / 100) (Uea := 7577 / 1000) (Uefa := 90 / 1000)
        (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by rw [rickerMap_apply]; linarith)
        (le_trans (rickerMap_le_max (r := 27 / 10) (by norm_num) _)
          (by rw [show (27 / 10 : ℝ) - 1 = 17 / 10 by norm_num]
              linarith [ricker27_exp_17_bounds.2]))
        (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
        he_25_hi (by norm_num) ⟨h25.le, hx.2.le⟩

private lemma ricker27_deriv_ge_neg_right_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (164 / 100) (1787 / 1000)) :
    -(17 / 10 : ℝ) ≤ deriv (rickerMap (27 / 10))^[2] x := by
  rcases le_or_gt x (170 / 100) with h170 | h170
  · exact ricker27_deriv_ge_neg_of_Icc_right (a := 164 / 100) (b := 170 / 100)
      (Lfb := 2568 / 10000) (Uefb := 7439 / 1000) (Uea := 1777 / 10000)
      le_rfl (by norm_num)
      (by rw [rickerMap_apply]
          have h := exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num)
            (by dsimp [expTaylor8]; norm_num :
              (15107 / 100000 : ℝ) * (expTaylor8 (-((27 / 10) * (1 - 170 / 100)) / 16) +
                (-((27 / 10) * (1 - 170 / 100)) / 16) ^ 8 / 35840) ^ 16 < 1)
          linarith)
      (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
      (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
      (by norm_num) ⟨hx.1.le, h170⟩
  · rcases le_or_gt x (174 / 100) with h174 | h174
    · exact ricker27_deriv_ge_neg_of_Icc_right (a := 170 / 100) (b := 174 / 100)
        (Lfb := 2359 / 10000) (Uefb := 7871 / 1000) (Uea := 1511 / 10000)
        (by norm_num) (by norm_num)
        (by rw [rickerMap_apply]
            have h := exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num)
              (by dsimp [expTaylor8]; norm_num :
                (1356 / 10000 : ℝ) * (expTaylor8 (-((27 / 10) * (1 - 174 / 100)) / 16) +
                  (-((27 / 10) * (1 - 174 / 100)) / 16) ^ 8 / 35840) ^ 16 < 1)
            linarith)
        (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
        (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
        (by norm_num) ⟨h170.le, h174⟩
    · rcases le_or_gt x (177 / 100) with h177 | h177
      · exact ricker27_deriv_ge_neg_of_Icc_right (a := 174 / 100) (b := 177 / 100)
          (Lfb := 2213 / 10000) (Uefb := 8187 / 1000) (Uea := 1357 / 10000)
          (by norm_num) (by norm_num)
          (by rw [rickerMap_apply]
              have h := exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num)
                (by dsimp [expTaylor8]; norm_num :
                  (12505 / 100000 : ℝ) * (expTaylor8 (-((27 / 10) * (1 - 177 / 100)) / 16) +
                    (-((27 / 10) * (1 - 177 / 100)) / 16) ^ 8 / 35840) ^ 16 < 1)
              linarith)
          (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
          (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
          (by norm_num) ⟨h174.le, h177⟩
      · rcases le_or_gt x (178 / 100) with h178 | h178
        · exact ricker27_deriv_ge_neg_of_Icc_right (a := 177 / 100) (b := 178 / 100)
            (Lfb := 2166 / 10000) (Uefb := 8292 / 1000) (Uea := 1251 / 10000)
            (by norm_num) (by norm_num)
            (by rw [rickerMap_apply]
                have h := exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num)
                  (by dsimp [expTaylor8]; norm_num :
                    (1217 / 10000 : ℝ) * (expTaylor8 (-((27 / 10) * (1 - 178 / 100)) / 16) +
                      (-((27 / 10) * (1 - 178 / 100)) / 16) ^ 8 / 35840) ^ 16 < 1)
                linarith)
            (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
            (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
            (by norm_num) ⟨h177.le, h178⟩
        · exact ricker27_deriv_ge_neg_of_Icc_right (a := 178 / 100) (b := 1787 / 1000)
            (Lfb := 2134 / 10000) (Uefb := 8364 / 1000) (Uea := 1218 / 10000)
            (by norm_num) (by norm_num)
            (by rw [rickerMap_apply]
                have h := exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num)
                  (by dsimp [expTaylor8]; norm_num :
                    (11942 / 100000 : ℝ) * (expTaylor8 (-((27 / 10) * (1 - 1787 / 1000)) / 16) +
                      (-((27 / 10) * (1 - 1787 / 1000)) / 16) ^ 8 / 35840) ^ 16 < 1)
                linarith)
            (exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
            (exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)).le
            (by norm_num) ⟨h178.le, hx.2.le⟩

private lemma ricker27_K₁_sub_sq_le {x : ℝ} (hx : x ∈ Set.Ioo ricker27K₁ 1) :
    ricker27K₁ - (rickerMap (27 / 10))^[2] x ≤ (17 / 10) * (x - ricker27K₁) := by
  obtain ⟨hK₁_lo, hK₁_hi⟩ := ricker27K₁_bounds
  rcases le_or_gt x (10 / 27) with h10 | h10
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (rickerMap (27 / 10))^[2] hx.1
      continuous_ricker27_sq.continuousOn differentiable_ricker27_sq.differentiableOn
    have hderiv := ricker27_deriv_ge_neg_left_Ioo
      ⟨lt_trans hK₁_lo hξ.1, lt_of_lt_of_le hξ.2 h10⟩
    have hgK₁ : (rickerMap (27 / 10))^[2] ricker27K₁ = ricker27K₁ :=
      (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inl rfl)
    rw [hslope, le_div_iff₀ (sub_pos.mpr hx.1), hgK₁] at hderiv
    linarith
  · have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
    have hanti := strictAntiOn_rickerMap (r := 27 / 10) (by norm_num)
    have hfx1 : 1 ≤ rickerMap (27 / 10) x := by
      have h := hanti.antitoneOn (by rw [Set.mem_Ici, h1r]; exact h10.le)
        (by rw [Set.mem_Ici, h1r]; norm_num) hx.2.le
      rwa [rickerMap_one] at h
    have hfx_top : rickerMap (27 / 10) x ≤ rickerMap (27 / 10) (10 / 27) :=
      hanti.antitoneOn (by rw [Set.mem_Ici, h1r])
        (by rw [Set.mem_Ici, h1r]; exact h10.le) h10.le
    have hgx_ge : (rickerMap (27 / 10))^[2] (10 / 27) ≤ (rickerMap (27 / 10))^[2] x :=
      hanti.antitoneOn (by rw [Set.mem_Ici, h1r]; linarith)
        (by rw [Set.mem_Ici, h1r]; linarith) hfx_top
    linarith [ricker27_sq_at_inv_bounds.1]

private lemma ricker27_sq_sub_K₃_le {x : ℝ} (hx : x ∈ Set.Ioo 1 ricker27K₃) :
    (rickerMap (27 / 10))^[2] x - ricker27K₃ ≤ (17 / 10) * (ricker27K₃ - x) := by
  obtain ⟨hK₃_lo, hK₃_hi⟩ := ricker27K₃_bounds
  rcases le_or_gt x (164 / 100) with h164 | h164
  · linarith [ricker27_sq_le x]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (rickerMap (27 / 10))^[2] hx.2
      continuous_ricker27_sq.continuousOn differentiable_ricker27_sq.differentiableOn
    have hderiv := ricker27_deriv_ge_neg_right_Ioo
      ⟨lt_trans h164 hξ.1, lt_trans hξ.2 hK₃_hi⟩
    rw [hslope, le_div_iff₀ (sub_pos.mpr hx.2)] at hderiv
    have hgK₃ : (rickerMap (27 / 10))^[2] ricker27K₃ = ricker27K₃ :=
      (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inr (Or.inr rfl))
    rw [hgK₃] at hderiv; linarith

/-- `IsFourEquilibriaMap` for `(rickerMap (27 / 10))^[2]` with $K_0 = 0, K_1, K_2 = 1, K_3,
K_4 = \top$, $L = 17 / 10$, and $\delta = 0$. -/
theorem ricker27_isFourEquilibriaMap :
    IsFourEquilibriaMap (rickerMap (27 / 10))^[2] 0 ricker27K₁ 1 ricker27K₃ ⊤ (17 / 10) 0 := by
  obtain ⟨hK₁_lo, hK₁_hi⟩ := ricker27K₁_bounds
  obtain ⟨hK₃_lo, hK₃_hi⟩ := ricker27K₃_bounds
  rw [isFourEquilibriaMap_iff]
  refine ⟨continuous_ricker27_sq, ?_, ⟨by linarith, by linarith, by linarith, WithTop.coe_lt_top _⟩,
    ?_, ?_, ⟨fun x hx ↦ ricker27_sq_sub_pos_Ioo_zero_K₁ hx,
      fun x hx ↦ ricker27_sq_sub_neg_Ioo_K₁_one hx, fun x hx ↦ ricker27_sq_sub_pos_Ioo_one_K₃ hx,
      fun x hx ↦ ricker27_sq_sub_neg_Ioi_K₃ (by rwa [upperIoo_top] at hx)⟩,
    by norm_num, ⟨le_rfl, by linarith, by linarith, by linarith, WithTop.coe_lt_top _⟩,
    ⟨?_, ?_⟩⟩
  · intro x hx; rw [upperIco_top] at hx ⊢
    exact rickerMap_nonneg _ (rickerMap_nonneg _ hx)
  · refine ⟨by simp, ?_, by simp, ?_⟩
    · exact (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inl rfl)
    · exact (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inr (Or.inr rfl))
  · intro x hx; rw [upperIoo_top] at hx
    exact rickerMap_pos _ (rickerMap_pos _ hx)
  · intro x hx; rw [sub_zero] at hx
    rw [abs_sub_comm ricker27K₁ x, abs_of_pos (sub_pos.mpr hx.1), abs_le]
    have h1 := ricker27_K₁_sub_sq_le hx
    have h2 := ricker27_sq_sub_neg_Ioo_K₁_one hx
    exact ⟨by linarith, by linarith [hx.1]⟩
  · intro x hx; rw [add_zero] at hx
    rw [abs_of_neg (sub_neg.mpr hx.2), neg_sub, abs_le]
    have h1 := ricker27_sq_sub_K₃_le hx
    have h2 := ricker27_sq_sub_pos_Ioo_one_K₃ hx
    exact ⟨by linarith [hx.2], by linarith⟩

private lemma ricker27_sq_sub_K₁_le {x : ℝ} (hx : x ∈ Set.Ioo 0 ricker27K₁) :
    (rickerMap (27 / 10))^[2] x - ricker27K₁ ≤ 30 * (ricker27K₁ - x) := by
  obtain ⟨hK₁_lo, hK₁_hi⟩ := ricker27K₁_bounds
  rcases le_or_gt x (2 / 100) with h02 | h02
  · linarith [ricker27_sq_le x]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (rickerMap (27 / 10))^[2] hx.2
      continuous_ricker27_sq.continuousOn differentiable_ricker27_sq.differentiableOn
    have hξ_mem : ξ ∈ Set.Icc (2 / 100 : ℝ) (215 / 1000) :=
      ⟨(lt_trans h02 hξ.1).le, (lt_trans hξ.2 hK₁_hi).le⟩
    have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
    have hf_02_lo : (28 / 100 : ℝ) ≤ rickerMap (27 / 10) (2 / 100) := by
      rw [rickerMap_apply]
      have hexp : (14 : ℝ) < Real.exp ((27 / 10) * (1 - 2 / 100)) :=
        exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)
      linarith
    have hf_lo : (28 / 100 : ℝ) ≤ rickerMap (27 / 10) ξ := le_trans hf_02_lo
      ((strictMonoOn_rickerMap (r := 27 / 10) (by norm_num)).monotoneOn
        ⟨by norm_num, by rw [h1r]; norm_num⟩
        ⟨by linarith [hξ_mem.1], by rw [h1r]; linarith [hξ_mem.2]⟩ hξ_mem.1)
    have hf'_y : |(1 - (27 / 10) * rickerMap (27 / 10) ξ) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) ξ))| ≤ 202 / 100 := by
      rcases le_or_gt (10 / 27) (rickerMap (27 / 10) ξ) with hy | hy
      · have hle := abs_deriv_rickerMap_le_of_ge (r := 27 / 10) (y := rickerMap (27 / 10) ξ)
          (by norm_num) (by rw [h1r]; exact hy)
        have hexp : Real.exp ((27 / 10 : ℝ) - 2) < 202 / 100 :=
          exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
        exact le_trans hle hexp.le
      · rw [abs_of_pos (mul_pos (by linarith) (Real.exp_pos _))]
        have h1 : 1 - (27 / 10 : ℝ) * rickerMap (27 / 10) ξ ≤ 1 - (27 / 10) * (28 / 100) := by
          linarith
        have h2 : Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) ξ)) ≤
            Real.exp ((27 / 10) * (1 - 28 / 100)) := Real.exp_le_exp.mpr (by linarith)
        have hexp : Real.exp ((27 / 10) * (1 - 28 / 100)) < 7 :=
          exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
        nlinarith [Real.exp_pos ((27 / 10) * (1 - rickerMap (27 / 10) ξ))]
    have hf'_x : |(1 - (27 / 10) * ξ) * Real.exp ((27 / 10) * (1 - ξ))| ≤ 134 / 10 := by
      rw [abs_of_pos (mul_pos (by linarith [hξ_mem.2]) (Real.exp_pos _))]
      have h1 : 1 - (27 / 10 : ℝ) * ξ ≤ 1 - (27 / 10) * (2 / 100) := by linarith [hξ_mem.1]
      have h2 : Real.exp ((27 / 10) * (1 - ξ)) ≤ Real.exp ((27 / 10) * (1 - 2 / 100)) :=
        Real.exp_le_exp.mpr (by linarith [hξ_mem.1])
      have hexp : Real.exp ((27 / 10) * (1 - 2 / 100)) < 141 / 10 :=
        exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
      nlinarith [Real.exp_pos ((27 / 10) * (1 - ξ))]
    have hderiv_bd : |deriv (rickerMap (27 / 10))^[2] ξ| ≤ 30 := by
      rw [(hasDerivAt_rickerMap_sq (27 / 10) ξ).deriv, abs_mul]
      nlinarith [abs_nonneg ((1 - (27 / 10) * rickerMap (27 / 10) ξ) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) ξ))), abs_nonneg ((1 - (27 / 10) * ξ) *
          Real.exp ((27 / 10) * (1 - ξ)))]
    have hgK₁ : (rickerMap (27 / 10))^[2] ricker27K₁ = ricker27K₁ :=
      (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inl rfl)
    rw [hslope, hgK₁] at hderiv_bd
    have hneg := (abs_le.mp hderiv_bd).1
    rw [le_div_iff₀ (sub_pos.mpr hx.2)] at hneg
    linarith

private lemma ricker27_K₃_sub_sq_le {x : ℝ} (hx : x ∈ Set.Ioi ricker27K₃) :
    ricker27K₃ - (rickerMap (27 / 10))^[2] x ≤ 10 * (x - ricker27K₃) := by
  obtain ⟨hK₃_lo, hK₃_hi⟩ := ricker27K₃_bounds
  rcases le_or_gt 2 x with hx2 | hx2
  · have hg0 : 0 ≤ (rickerMap (27 / 10))^[2] x :=
      rickerMap_nonneg _ (rickerMap_nonneg _ (by linarith))
    linarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (rickerMap (27 / 10))^[2] hx
      continuous_ricker27_sq.continuousOn differentiable_ricker27_sq.differentiableOn
    have hξ_mem : ξ ∈ Set.Icc (1785 / 1000 : ℝ) 2 :=
      ⟨(lt_trans hK₃_lo hξ.1).le, (lt_trans hξ.2 hx2).le⟩
    have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
    have hf_pos : 0 ≤ rickerMap (27 / 10) ξ := rickerMap_nonneg _ (by linarith [hξ_mem.1])
    have hf_le : rickerMap (27 / 10) ξ ≤ 10 / 27 := le_trans
      ((strictAntiOn_rickerMap (r := 27 / 10) (by norm_num)).antitoneOn
        (by rw [Set.mem_Ici, h1r]; norm_num)
        (by rw [Set.mem_Ici, h1r]; linarith [hξ_mem.1]) (by linarith [hξ_mem.1]))
      ricker27_f_164_lt.le
    have hf'_y : |(1 - (27 / 10) * rickerMap (27 / 10) ξ) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) ξ))| ≤ 15 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      have h2 : Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) ξ)) ≤ Real.exp (27 / 10) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp : Real.exp (27 / 10 : ℝ) < 15 :=
        exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
      nlinarith [Real.exp_pos ((27 / 10) * (1 - rickerMap (27 / 10) ξ))]
    have hf'_x : |(1 - (27 / 10) * ξ) * Real.exp ((27 / 10) * (1 - ξ))| ≤ 58 / 100 := by
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [hξ_mem.1])
        (Real.exp_pos _).le)]
      have h1 : (27 / 10 : ℝ) * ξ - 1 ≤ (27 / 10) * 2 - 1 := by linarith [hξ_mem.2]
      have h2 : Real.exp ((27 / 10) * (1 - ξ)) ≤ Real.exp ((27 / 10) * (1 - 1785 / 1000)) :=
        Real.exp_le_exp.mpr (by linarith [hξ_mem.1])
      have hexp : Real.exp ((27 / 10) * (1 - 1785 / 1000)) < 13 / 100 :=
        exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
      nlinarith [Real.exp_pos ((27 / 10) * (1 - ξ))]
    have hderiv_bd : |deriv (rickerMap (27 / 10))^[2] ξ| ≤ 10 := by
      rw [(hasDerivAt_rickerMap_sq (27 / 10) ξ).deriv, abs_mul]
      nlinarith [abs_nonneg ((1 - (27 / 10) * rickerMap (27 / 10) ξ) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) ξ))), abs_nonneg ((1 - (27 / 10) * ξ) *
          Real.exp ((27 / 10) * (1 - ξ)))]
    have hgK₃ : (rickerMap (27 / 10))^[2] ricker27K₃ = ricker27K₃ :=
      (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inr (Or.inr rfl))
    rw [hslope, hgK₃] at hderiv_bd
    have hneg := (abs_le.mp hderiv_bd).1
    rw [le_div_iff₀ (sub_pos.mpr hx)] at hneg
    linarith

/-- Equilibrium grid `ricker27K = (0, K₁, 1, K₃)` for `(rickerMap (27 / 10))^[2]`. -/
noncomputable def ricker27K (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then ricker27K₁ else if j = 2 then 1 else ricker27K₃

/-- Unapplied definitional unfolding of `ricker27K`. -/
lemma ricker27K_def :
    ricker27K = fun j : ℕ ↦
      if j = 0 then 0 else if j = 1 then ricker27K₁ else if j = 2 then 1 else ricker27K₃ := by
  rfl

@[simp, grind =]
lemma ricker27K_apply (j : ℕ) :
    ricker27K j =
      if j = 0 then 0 else if j = 1 then ricker27K₁ else if j = 2 then 1 else ricker27K₃ := by
  rfl

/-- Left one-sided Lipschitz constants `(30, 17/10)` at `(K₁, K₃)`. -/
noncomputable def ricker27Lminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ((30 : ℝ) : WithTop ℝ) else ((17 / 10 : ℝ) : WithTop ℝ)

/-- Unapplied definitional unfolding of `ricker27Lminus`. -/
lemma ricker27Lminus_def :
    ricker27Lminus = fun i : ℕ ↦
      if i = 0 then ((30 : ℝ) : WithTop ℝ) else ((17 / 10 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =]
lemma ricker27Lminus_apply (i : ℕ) :
    ricker27Lminus i = if i = 0 then ((30 : ℝ) : WithTop ℝ) else ((17 / 10 : ℝ) : WithTop ℝ) := by
  rfl

/-- Right one-sided Lipschitz constants `(17/10, 10)` at `(K₁, K₃)`. -/
noncomputable def ricker27Lplus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ((17 / 10 : ℝ) : WithTop ℝ) else ((10 : ℝ) : WithTop ℝ)

/-- Unapplied definitional unfolding of `ricker27Lplus`. -/
lemma ricker27Lplus_def :
    ricker27Lplus = fun i : ℕ ↦
      if i = 0 then ((17 / 10 : ℝ) : WithTop ℝ) else ((10 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =]
lemma ricker27Lplus_apply (i : ℕ) :
    ricker27Lplus i = if i = 0 then ((17 / 10 : ℝ) : WithTop ℝ) else ((10 : ℝ) : WithTop ℝ) := by
  rfl

/-- Genuine one-sided Lipschitz separation witnessing $L_1^+ < L_1^-$ and $L_3^- < L_3^+$:
at $x = 1/10$ the left difference quotient exceeds $17/10$, and at $x = 11/5$ the right
difference quotient exceeds $17/10$. -/
theorem ricker27_oneSidedLip_strict_separation :
    17 / 10 < ((rickerMap (27 / 10))^[2] (1 / 10) - ricker27K₁) / (ricker27K₁ - 1 / 10) ∧
    17 / 10 < (ricker27K₃ - (rickerMap (27 / 10))^[2] (11 / 5)) / (11 / 5 - ricker27K₃) := by
  obtain ⟨hK₁_lo, hK₁_hi⟩ := ricker27K₁_bounds
  obtain ⟨hK₃_lo, hK₃_hi⟩ := ricker27K₃_bounds
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith [ricker27_sq_at_tenth_gt]
  · rw [lt_div_iff₀ (by linarith)]
    linarith [ricker27_sq_at_eleven_fifths_lt]

/-- On $[0, \infty)$, `(rickerMap (27 / 10))^[2]` satisfies `IsStochCirculationBlock` with
$m = 0, r = 2$, $0 \in I^+$, and $1 \in I^-$ (cited in `\label{rem:stoch}` at `tex:1517`). -/
theorem ricker27_isStochCirculationBlock :
    IsStochCirculationBlock (rickerMap (27 / 10))^[2] 0 2 ricker27K ⊤
      ricker27Lminus ricker27Lplus := by
  obtain ⟨hK₁_lo, hK₁_hi⟩ := ricker27K₁_bounds
  obtain ⟨hK₃_lo, hK₃_hi⟩ := ricker27K₃_bounds
  have hgK₁ : (rickerMap (27 / 10))^[2] ricker27K₁ = ricker27K₁ :=
    (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inl rfl)
  have hgK₃ : (rickerMap (27 / 10))^[2] ricker27K₃ = ricker27K₃ :=
    (isFixedPt_ricker27_sq_iff (by linarith)).mpr (Or.inr (Or.inr rfl))
  refine isStochCirculationBlock_iff.mpr ⟨?_, fun p hp x hx ↦ ?_⟩
  · refine isCirculationBlock_iff.mpr ⟨le_rfl,
      isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
        isArbOneSidedLip_iff.mpr ?_, ?_, Or.inl ⟨2, rfl⟩⟩,
      fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · refine ⟨by omega, continuous_ricker27_sq,
        ⟨fun j hj ↦ ?_, WithTop.coe_lt_top _⟩,
        ⟨fun j hj ↦ ?_, fun _ htop ↦ (WithTop.top_ne_coe htop).elim⟩,
        fun p hp ↦ ?_, fun _ ↦ ⟨⟨2, rfl⟩, 0, fun x hx ↦ ?_⟩⟩
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          (dsimp [ricker27K]; linarith)
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · simp [ricker27K]
        · exact hgK₁
        · simp [ricker27K]
        · exact hgK₃
      · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
        · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
          rw [segIoo_of_add_one_lt (by omega)] at hx
          exact (ricker27_sq_sub_pos_Ioo_zero_K₁ hx).le
        · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
          rw [segIoo_of_add_one_lt (by omega)] at hx
          exact (ricker27_sq_sub_neg_Ioo_K₁_one hx).le
        · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
          rw [segIoo_of_add_one_lt (by omega)] at hx
          exact (ricker27_sq_sub_pos_Ioo_one_K₃ hx).le
        · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
          rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
          exact (ricker27_sq_sub_neg_Ioi_K₃ hx).le
      · refine ⟨rickerMap_nonneg _ (rickerMap_nonneg _ (by dsimp [ricker27K] at hx; linarith)),
          ?_⟩
        exact le_of_sub_nonpos
          (ricker27_sq_sub_neg_Ioi_K₃ (by dsimp [ricker27K] at hx; exact hx)).le
    · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · refine ⟨WithTop.coe_lt_coe.mpr (by norm_num), fun L hL x hx ↦ ?_⟩
          have hL_eq : L = 17 / 10 :=
            WithTop.coe_inj.mp (by simpa [ricker27Lplus] using hL.symm)
          subst hL_eq
          rw [segIoo_of_add_one_lt (by omega)] at hx
          exact ricker27_K₁_sub_sq_le hx
        · refine ⟨WithTop.coe_lt_coe.mpr (by norm_num), fun L hL x hx ↦ ?_⟩
          have hL_eq : L = 10 :=
            WithTop.coe_inj.mp (by simpa [ricker27Lplus] using hL.symm)
          subst hL_eq
          rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
          exact ricker27_K₃_sub_sq_le hx
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · refine ⟨WithTop.coe_lt_coe.mpr (by norm_num), fun L k hL hk x hx ↦ ?_⟩
          have hL_eq : L = 30 :=
            WithTop.coe_inj.mp (by simpa [ricker27Lminus] using hL.symm)
          rw [equilAt_of_lt (by omega)] at hk
          have hk_eq : k = ricker27K₁ :=
            WithTop.coe_inj.mp (by simpa [ricker27K] using hk.symm)
          subst hL_eq hk_eq
          exact ricker27_sq_sub_K₁_le hx
        · refine ⟨WithTop.coe_lt_coe.mpr (by norm_num), fun L k hL hk x hx ↦ ?_⟩
          have hL_eq : L = 17 / 10 :=
            WithTop.coe_inj.mp (by simpa [ricker27Lminus] using hL.symm)
          rw [equilAt_of_lt (by omega)] at hk
          have hk_eq : k = ricker27K₃ :=
            WithTop.coe_inj.mp (by simpa [ricker27K] using hk.symm)
          subst hL_eq hk_eq
          exact ricker27_sq_sub_K₃_le hx
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [ricker27Lminus, ricker27Lplus, WithTop.coe_lt_top]
    · have hi0 : i = 0 := by omega
      subst hi0
      refine mem_iPlusSet.mpr ⟨by omega, ?_⟩
      simp only [ricker27Lplus_apply, ricker27Lminus_apply, ↓reduceIte]
      rw [WithTop.coe_le_coe]; norm_num
    · have hi1 : i = 1 := by omega
      subst hi1
      refine mem_iMinusSet.mpr ⟨by omega, ?_⟩
      simp only [ricker27Lplus_apply, ricker27Lminus_apply, one_ne_zero, ↓reduceIte]
      rw [WithTop.coe_lt_coe]; norm_num
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact sub_ne_zero.mp (ricker27_sq_sub_pos_Ioo_zero_K₁ hx).ne'
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact sub_ne_zero.mp (ricker27_sq_sub_neg_Ioo_K₁_one hx).ne
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact sub_ne_zero.mp (ricker27_sq_sub_pos_Ioo_one_K₃ hx).ne'
    · rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
      exact sub_ne_zero.mp (ricker27_sq_sub_neg_Ioi_K₃ hx).ne

/-- Exact block parameters $\bar{L} = 17/10$, $\beta_0 = 17/27$, no two-sided block
circulation (`¬ HasBlockCirculation`), and $\beta_1 = 17/27$ for
`ricker27_isStochCirculationBlock`. -/
theorem ricker27_blockBetaZero_and_blockBetaOne :
    barL (rickerMap (27 / 10))^[2] 4 ricker27K ⊤ ricker27Lminus ricker27Lplus = 17 / 10 ∧
    blockBetaZero (rickerMap (27 / 10))^[2] 0 2 ricker27K ⊤ ricker27Lminus ricker27Lplus =
      17 / 27 ∧
    ¬ HasBlockCirculation (rickerMap (27 / 10))^[2] 0 2 ricker27K ⊤
      ricker27Lminus ricker27Lplus ∧
    blockBetaOne (rickerMap (27 / 10))^[2] 0 2 ricker27K ⊤ ricker27Lminus ricker27Lplus =
      17 / 27 := by
  have hblk := ricker27_isStochCirculationBlock.toCirculationBlock
  have hleft : leftBoundLip (rickerMap (27 / 10))^[2] (ricker27K 0) ⊤ = 1 := by
    rw [leftBoundLip_apply, upperIoo_top]
    refine max_eq_left (csSup_le ⟨(0 - (rickerMap (27 / 10))^[2] 1) / (1 - 0), 1,
      by simp only [ricker27K_apply, ↓reduceIte]; norm_num, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := by simpa [ricker27K_apply] using hx
    have hgx : 0 < (rickerMap (27 / 10))^[2] x := rickerMap_pos _ (rickerMap_pos _ hx0)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (by simp only [ricker27K_apply, ↓reduceIte]; linarith)
      (by simp only [ricker27K_apply, ↓reduceIte]; linarith)) zero_le_one
  have hm0 : minLip ricker27Lminus ricker27Lplus 0 = 17 / 10 := by
    rw [minLip_apply, ricker27Lminus_apply, ricker27Lplus_apply]
    simp only [↓reduceIte]
    rw [min_eq_right (WithTop.coe_le_coe.mpr (by norm_num)), WithTop.untopD_coe]
  have hm1 : minLip ricker27Lminus ricker27Lplus 1 = 17 / 10 := by
    rw [minLip_apply, ricker27Lminus_apply, ricker27Lplus_apply]
    simp only [one_ne_zero, ↓reduceIte]
    rw [min_eq_left (WithTop.coe_le_coe.mpr (by norm_num)), WithTop.untopD_coe]
  have hbar : barL (rickerMap (27 / 10))^[2] 4 ricker27K ⊤ ricker27Lminus ricker27Lplus =
      17 / 10 := by
    rw [barL_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.max'_le_iff]
      intro y hy; simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
      rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
      · rw [hleft]; norm_num
      · rw [rightBoundLip_top]; norm_num
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · linarith
        · linarith
    · refine le_trans hm0.ge (Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨0, mem_oddPairIdxSet.mpr (by omega), rfl⟩))))
  have hβ₀ : blockBetaZero (rickerMap (27 / 10))^[2] 0 2 ricker27K ⊤
      ricker27Lminus ricker27Lplus = 17 / 27 := by
    rw [hblk.blockBetaZero_eq, show 2 * (0 + 2) = 4 by norm_num, hbar]; norm_num
  have hnot : ¬ HasBlockCirculation (rickerMap (27 / 10))^[2] 0 2 ricker27K ⊤
      ricker27Lminus ricker27Lplus := by
    rw [hasBlockCirculation_iff]; rintro ⟨hgt, _⟩
    rw [hβ₀] at hgt
    have hκ := (blockLowerKappa_spec hblk (17 / 27)).1
    have hg_le : (rickerMap (27 / 10))^[2] (blockLowerKappa (rickerMap (27 / 10))^[2] 0
        ricker27K (17 / 27)) ≤ 203 / 100 := ricker27_sq_le _
    have hκ_le : blockLowerKappa (rickerMap (27 / 10))^[2] 0 ricker27K (17 / 27) ≤
        215 / 1000 := le_trans (by simpa [ricker27K] using hκ.2) ricker27K₁_bounds.2.le
    rw [pbcMap_apply] at hgt
    have hK₃_gt : (1785 / 1000 : ℝ) < ricker27K (2 * 0 + 3) := by
      simpa [ricker27K] using ricker27K₃_bounds.1
    nlinarith
  have hβ₁ := (blockBetaOne_eq_blockBetaZero_of_not_hasBlockCirculation hblk hnot).trans hβ₀
  exact ⟨hbar, hβ₀, hnot, hβ₁⟩

/-! ### 4. Deterministic Stabilization Above $\underline{\alpha} = 17 / 27$ -/

/-- Exact value $\underline{\alpha}_0 = 17 / 27$ for `(rickerMap (27 / 10))^[2]` with
$L = 17 / 10$ and $\delta = 0$. -/
theorem ricker27_alphaZero_eq :
    alphaZero (rickerMap (27 / 10))^[2] ricker27K₁ 1 ricker27K₃ (17 / 10) 0 = 17 / 27 := by
  rw [alphaZero_def]; norm_num

/-- For every $\beta \in (17 / 27, 1)$, the attracting-interval construction stops immediately at
$k_0(\beta) = 1$. -/
theorem ricker27_kZero_eq_one_of_gt {β : ℝ} (hβ : β ∈ Set.Ioo (17 / 27 : ℝ) 1) :
    kZero (rickerMap (27 / 10))^[2] 0 ricker27K₁ ricker27K₃ 0 β = 1 := by
  have hd_eq : ∀ k : ℕ, dSeq (rickerMap (27 / 10))^[2] 0 ricker27K₁ ricker27K₃ 0 β k =
      ricker27K₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (IsFourEquilibriaMap.dSeq_succ_eq_self_of_forall_le
        (rickerMap (27 / 10))^[2] 0 ricker27K₁ ricker27K₃ 0 β (k := k) fun y hy ↦ ?_).trans ih
      rw [ih] at hy
      have hle_c := (ricker27_isFourEquilibriaMap.add_delta_le_cSeq
        (by rw [ricker27_alphaZero_eq]; exact hβ) k)
      have h1 : pbcMap (rickerMap (27 / 10))^[2] β y ≤ 203 / 100 * (1 - β) +
          215 / 1000 * β := by
        rw [pbcMap_apply]
        nlinarith [ricker27_sq_le y, le_trans hy.2 ricker27K₁_bounds.2.le, hβ.1, hβ.2]
      have h2 : (203 / 100 : ℝ) * (1 - β) + 215 / 1000 * β < 1785 / 1000 := by
        nlinarith [hβ.1]
      linarith [ricker27K₃_bounds.1, hle_c]
  have h1_mem : (1 : ℕ) ∈ stopSet (rickerMap (27 / 10))^[2] 0 ricker27K₁ ricker27K₃ 0 β :=
    mem_stopSet_iff.mpr ⟨le_rfl, Or.inl ((hd_eq 1).trans (hd_eq 2).symm)⟩
  rw [kZero_def]
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ h1_mem))
    (le_csInf ⟨_, Set.mem_image_of_mem _ h1_mem⟩ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact Nat.cast_le.mpr (mem_stopSet_iff.mp hm).1

/-- Exact deterministic critical threshold $\underline{\alpha} = 17 / 27$ for
`(rickerMap (27 / 10))^[2]`. -/
theorem ricker27_underAlpha_eq :
    underAlpha (rickerMap (27 / 10))^[2] 0 ricker27K₁ 1 ricker27K₃ (17 / 10) 0 = 17 / 27 := by
  have heq := ricker27_isFourEquilibriaMap.alphaZero_eq_underAlpha_iff_forall_kZero_lt_top.mpr
    fun α hα ↦ by
      rw [ricker27_alphaZero_eq] at hα
      rw [ricker27_kZero_eq_one_of_gt hα]
      exact ENat.natCast_lt_top 1
  exact heq.symm.trans ricker27_alphaZero_eq

/-- Global deterministic stabilization (`\label{thm:detcd}`): for every $\alpha_* \in (17 / 27, 1)$,
$\alpha^* \in (\alpha_*, 1)$, control sequence $\alpha_n \in [\alpha_*, \alpha^*]$, and initial
state $x_0 > 0$, the PBC trajectory of `(rickerMap (27 / 10))^[2]` converges to one of the
positive equilibria $\{K_1, 1, K_3\}$. -/
theorem ricker27_tendsto_isFixedPt_of_gt {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (17 / 27 : ℝ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution (rickerMap (27 / 10))^[2] αSeq x) (hx0 : 0 < x 0) :
    ∃ xLim : ℝ, Function.IsFixedPt (rickerMap (27 / 10))^[2] xLim ∧
      (xLim = ricker27K₁ ∨ xLim = 1 ∨ xLim = ricker27K₃) ∧
      Filter.Tendsto x Filter.atTop (nhds xLim) := by
  have hα' : αStar ∈ Set.Ioo
      (underAlpha (rickerMap (27 / 10))^[2] 0 ricker27K₁ 1 ricker27K₃ (17 / 10) 0) 1 := by
    rwa [ricker27_underAlpha_eq]
  obtain ⟨xLim, hfix, hlim⟩ :=
    ricker27_isFourEquilibriaMap.tendsto_isFixedPt_of_gt_underAlpha_top hα' hαTop hαSeq hx
      (Set.mem_Ioi.mpr hx0)
  rcases ricker27_isFourEquilibriaMap.tendsto_K₁_or_K₃_or_hit_K₂_of_gt_underAlpha hα'
      ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx (by simpa [upperIoo_top] using hx0) with
    h1 | h3 | ⟨_, _, h2⟩
  · exact ⟨ricker27K₁, ricker27_isFourEquilibriaMap.isFixedPt_K₁, Or.inl rfl, h1⟩
  · exact ⟨ricker27K₃, ricker27_isFourEquilibriaMap.isFixedPt_K₃, Or.inr (Or.inr rfl), h3⟩
  · exact ⟨1, ricker27_isFourEquilibriaMap.isFixedPt_K₂, Or.inr (Or.inl rfl), h2⟩

/-! ### 5. Disproofs for False Printed Claims in `\label{ex:Ricker2}` -/

private lemma ricker27_sq_at_twelve_hundredths_gt :
    (58 / 100 : ℝ) < (rickerMap (27 / 10))^[2] (12 / 100) := by
  change 58 / 100 < rickerMap (27 / 10) (rickerMap (27 / 10) (12 / 100))
  have h1r : (1 : ℝ) / (27 / 10) = 10 / 27 := by norm_num
  have hf_lo : (10 / 27 : ℝ) < rickerMap (27 / 10) (12 / 100) := by
    rw [rickerMap_apply]
    have hexp : (1076 / 100 : ℝ) < Real.exp ((27 / 10) * (1 - 12 / 100)) :=
      exp_gt_of_nonneg (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hf_hi : rickerMap (27 / 10) (12 / 100) < 12924 / 10000 := by
    rw [rickerMap_apply]
    have hexp : Real.exp ((27 / 10) * (1 - 12 / 100)) < 1077 / 100 :=
      exp_lt_of_nonneg (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  have hge := (strictAntiOn_rickerMap (r := 27 / 10) (by norm_num))
    (by rw [Set.mem_Ici, h1r]; linarith) (by rw [Set.mem_Ici, h1r]; norm_num) hf_hi
  have hl : (58 / 100 : ℝ) < rickerMap (27 / 10) (12924 / 10000) := by
    rw [rickerMap_apply]
    have hexp : (453 / 1000 : ℝ) < Real.exp ((27 / 10) * (1 - 12924 / 10000)) :=
      exp_gt_of_nonpos (by norm_num) (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
    linarith
  exact lt_trans hl hge

/-- Formal disproofs of three false printed numerical claims in `\label{ex:Ricker2}`
(`tex:700-718`):
(a) $g(1/r) < 13/100$ (actual $\approx 0.1265$, refuting printed $0.142$);
(b) `pbcMap g (249/1000)` has strictly positive derivative at $3387/10000$ (refuting
$x_{\min, 0.249} \approx 0.3387$);
(c) for every admissible $(L, \delta)$ satisfying `IsFourEquilibriaMap`, $\beta = 249/1000$ does not
belong to `firstTrapSet`, and satisfies $249/1000 < \underline{\alpha}_0 \le \underline{\alpha}$.
-/
theorem ricker27_errata_false_claims :
    (rickerMap (27 / 10))^[2] (1 / (27 / 10)) < 13 / 100 ∧
    (∃ d : ℝ, HasDerivAt (pbcMap (rickerMap (27 / 10))^[2] (249 / 1000)) d (3387 / 10000) ∧
      0 < d) ∧
    ∀ L δ : ℝ,
      IsFourEquilibriaMap (rickerMap (27 / 10))^[2] 0 ricker27K₁ 1 ricker27K₃ ⊤ L δ →
        249 / 1000 ∉ firstTrapSet (rickerMap (27 / 10))^[2] ricker27K₁ 1 ricker27K₃ L δ ∧
        249 / 1000 < alphaZero (rickerMap (27 / 10))^[2] ricker27K₁ 1 ricker27K₃ L δ ∧
        249 / 1000 < underAlpha (rickerMap (27 / 10))^[2] 0 ricker27K₁ 1 ricker27K₃ L δ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [show (1 : ℝ) / (27 / 10) = 10 / 27 by norm_num] using ricker27_sq_at_inv_bounds.2
  · set x₀ : ℝ := 3387 / 10000
    set dg : ℝ :=
      (1 - (27 / 10) * rickerMap (27 / 10) x₀) *
        Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x₀)) *
        ((1 - (27 / 10) * x₀) * Real.exp ((27 / 10) * (1 - x₀)))
    refine ⟨(1 - 249 / 1000 : ℝ) * dg + 249 / 1000, ?_, ?_⟩
    · rw [pbcMap_def]
      have hid := (hasDerivAt_id' x₀).const_mul (249 / 1000 : ℝ)
      rw [mul_one] at hid
      exact ((hasDerivAt_rickerMap_sq (27 / 10) x₀).const_mul (1 - 249 / 1000 : ℝ)).add hid
    · have hexp_lo : (596 / 100 : ℝ) < Real.exp ((27 / 10) * (1 - x₀)) :=
        exp_gt_of_nonneg (by dsimp [x₀]; norm_num) (by dsimp [x₀, expTaylor8]; norm_num)
      have hexp_hi : Real.exp ((27 / 10) * (1 - x₀)) < 6 :=
        exp_lt_of_nonneg (by dsimp [x₀]; norm_num) (by dsimp [x₀]; norm_num)
          (by dsimp [x₀, expTaylor8]; norm_num)
      have hfx_lo : (2018 / 1000 : ℝ) < rickerMap (27 / 10) x₀ := by
        rw [rickerMap_apply]; dsimp [x₀] at hexp_lo ⊢; linarith
      have hfx_hi : rickerMap (27 / 10) x₀ ≤ 203 / 100 := by
        have h1 := rickerMap_le_max (r := 27 / 10) (by norm_num) x₀
        have h2 : Real.exp ((27 / 10 : ℝ) - 1) / (27 / 10) < 203 / 100 := by
          rw [show (27 / 10 : ℝ) - 1 = 17 / 10 by norm_num]; linarith [ricker27_exp_17_bounds.2]
        exact le_trans h1 h2.le
      have hexp_y_hi : Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x₀)) < 7 / 100 := by
        have h1 : Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x₀)) ≤
            Real.exp ((27 / 10) * (1 - 2018 / 1000)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp ((27 / 10) * (1 - 2018 / 1000)) < 7 / 100 :=
          exp_lt_of_nonpos (by norm_num) (by norm_num) (by dsimp [expTaylor8]; norm_num)
        exact lt_of_le_of_lt h1 h2
      have hAy : -((27 / 10 : ℝ) * (203 / 100) - 1) * (7 / 100) ≤
          (1 - (27 / 10) * rickerMap (27 / 10) x₀) *
            Real.exp ((27 / 10) * (1 - rickerMap (27 / 10) x₀)) := by
        have hpos_e := (Real.exp_pos ((27 / 10) * (1 - rickerMap (27 / 10) x₀))).le
        have hneg_c : (1 - (27 / 10) * rickerMap (27 / 10) x₀) ≤ 0 := by linarith
        nlinarith
      have hBx : 0 ≤ (1 - (27 / 10) * x₀) * Real.exp ((27 / 10) * (1 - x₀)) :=
        mul_nonneg (by dsimp [x₀]; norm_num) (Real.exp_pos _).le
      have hBx_hi : (1 - (27 / 10) * x₀) * Real.exp ((27 / 10) * (1 - x₀)) ≤
          (1 - (27 / 10) * x₀) * 6 := by
        exact mul_le_mul_of_nonneg_left hexp_hi.le (by dsimp [x₀]; norm_num)
      have hdg_lo : -((27 / 10 * (203 / 100) - 1) * (7 / 100)) * ((1 - 27 / 10 * x₀) * 6) ≤
          dg := by
        dsimp [dg]
        nlinarith
      dsimp [x₀] at hdg_lo
      linarith
  · intro L δ h
    suffices hmain :
        249 / 1000 ∉ firstTrapSet (rickerMap (27 / 10))^[2] ricker27K₁ 1 ricker27K₃ L δ ∧
        249 / 1000 < alphaZero (rickerMap (27 / 10))^[2] ricker27K₁ 1 ricker27K₃ L δ from
      ⟨hmain.1, hmain.2, lt_of_lt_of_le hmain.2 h.alphaZero_le_underAlpha⟩
    obtain ⟨hK₁_lo, hK₁_hi⟩ := ricker27K₁_bounds
    obtain ⟨hK₃_lo, hK₃_hi⟩ := ricker27K₃_bounds
    rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
    · refine ⟨fun hmem ↦ ?_, ?_⟩
      · rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hmem
        have hlt := hmem.2.1 ricker27K₁ ⟨by linarith, h.lt_K₂.le⟩
        rw [pbcMap_of_isFixedPt h.isFixedPt_K₁] at hlt
        linarith
      · rw [alphaZero_def, ← hδ0]
        simp only [↓reduceIte]
        have hL := h.one_lt_L
        have hhalf : (1 / 2 : ℝ) < L / (L + 1) := by
          rw [lt_div_iff₀ (by linarith)]; linarith
        linarith
    · rcases le_or_gt δ (1 / 10) with hδ_le | hδ_gt
      · have hnot_mem : ∀ β : ℝ, β ≤ 1 / 4 →
            β ∉ firstTrapSet (rickerMap (27 / 10))^[2] ricker27K₁ 1 ricker27K₃ L δ := by
          intro β hβ_le hmem
          rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hmem
          have hβ_pos : 0 < β :=
            lt_trans (div_pos (by linarith [h.one_lt_L]) (by linarith [h.one_lt_L])) hmem.1.1
          have h151_mem : (151 / 100 : ℝ) ∈ Set.Icc 1 (ricker27K₃ + δ) :=
            ⟨by norm_num, by linarith⟩
          have hlt := hmem.2.2 (151 / 100) h151_mem
          rw [pbcMap_apply] at hlt
          have h151 := ricker27_sq_at_151_gt
          nlinarith
        refine ⟨hnot_mem (249 / 1000) (by norm_num), ?_⟩
        rw [alphaZero_def, ite_eq_right_iff.mpr fun heq ↦ absurd heq hδ.ne']
        refine lt_of_lt_of_le (by norm_num : (249 / 1000 : ℝ) < 1 / 4)
          (le_csInf (h.nonempty_firstTrapSet hδ) fun β hβ ↦ ?_)
        by_contra! hlt
        exact hnot_mem β hlt.le hβ
      · have h12_mem : (12 / 100 : ℝ) ∈ Set.Ioo (ricker27K₁ - δ) 1 :=
          ⟨by linarith, by norm_num⟩
        have hlip := h.abs_map_sub_K₁_le h12_mem
        have hg12 := ricker27_sq_at_twelve_hundredths_gt
        have hL_gt : (73 / 19 : ℝ) < L := by
          have habs1 : (365 / 1000 : ℝ) < |(rickerMap (27 / 10))^[2] (12 / 100) - ricker27K₁| :=
            lt_of_lt_of_le (by linarith) (le_abs_self _)
          have habs2 : |ricker27K₁ - 12 / 100| < 95 / 1000 := by
            rw [abs_of_pos (by linarith)]; linarith
          have hmul := lt_of_lt_of_le habs1
            (le_trans hlip (mul_le_mul_of_nonneg_left habs2.le (by linarith [h.one_lt_L])))
          linarith
        have hdiv_gt : (249 / 1000 : ℝ) < (L - 1) / (L + 1) := by
          rw [lt_div_iff₀ (by linarith [h.one_lt_L])]; linarith
        refine ⟨fun hmem ↦ ?_, lt_of_lt_of_le hdiv_gt h.div_sub_one_le_alphaZero⟩
        have h1 := (mem_firstTrapSet_iff.mp hmem).1.1
        linarith

end Papers.arxiv_2208_08980
