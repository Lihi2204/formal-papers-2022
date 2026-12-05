module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
public import Papers.arxiv_2206_01697.CurveLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-! # Univalence Domain for Fold-Symmetric Real Trinomials

Characterization of the univalence domain $U_T$ of $T$-fold symmetric normalized real trinomials
$F(z) = z + a z^{1+T} + b z^{1+2T}$ ($T \ge 1$) in $(a, b)$, with axial symmetry, compactness,
interior/frontier decomposition, and $(-2 \cos(T \varphi), 1) \notin U_T$.

## Main declarations
- `univalenceCurveA`, `univalenceCurveB`, `univalenceRegion`, `mem_univalenceRegion_iff`,
  `univalenceRegion_neg_fst`, `zero_mem_univalenceRegion`, `isCompact_univalenceRegion`,
  `not_mem_univalenceRegion_neg_two_cos_one`, `mem_univalenceRegion_of_gamma1`,
  `mem_univalenceRegion_of_gamma2Plus`, `mem_univalenceRegion_of_gamma2Minus`,
  `mem_univalenceRegion_of_gamma3Plus`, `mem_univalenceRegion_of_gamma3Minus`,
  `univalenceRegionInterior`, `isOpen_univalenceRegionInterior`, `interior_univalenceRegion_eq`,
  `mem_boundary_curves_of_mem_univalenceRegion_notMem_interior`,
  `mem_boundary_curves_of_mem_frontier_univalenceRegion`, `isSchlicht_trinomial_neg_a_iff`,
  `mem_univalenceRegion_of_isSchlicht_trinomial`, `isSchlicht_trinomial_of_mem_univalenceRegion`,
  `isSchlicht_trinomial_iff_mem_univalenceRegion`.

## Source correspondence
- Section 2 and Section 3.2 of `koebe.tex`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Papers.arxiv_2206_01697

/-! ### Curve extensions and the closed univalence region -/

/-- Continuous extension of the first parametric coordinate `A(α, t)` of `Γ₃⁺` at `t = 0`. -/
@[expose] def univalenceCurveA (α t : ℝ) : ℝ := if t = 0 then 4 * α / (3 - α) else
  (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
    ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))

/-- Definitional formula for `univalenceCurveA`. -/
theorem univalenceCurveA_def (α t : ℝ) : univalenceCurveA α t = if t = 0 then 4 * α / (3 - α) else
    (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) := rfl

/-- Continuous extension of the second parametric coordinate `B(α, t)` of `Γ₃⁺` at `t = 0`. -/
@[expose] def univalenceCurveB (α t : ℝ) : ℝ := if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
  ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
    ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))

/-- Definitional formula for `univalenceCurveB`. -/
theorem univalenceCurveB_def (α t : ℝ) : univalenceCurveB α t = if t = 0 then
    (4 * α / (3 - α) - α) / (2 - α) else ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) *
      Real.sin ((1 + α) * t)) / ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) *
        Real.sin ((3 - α) * t)) := rfl

private lemma alpha_mem_Ioc {T : ℕ} (hT : 1 ≤ T) : 1 / (1 + (T : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
  ⟨by positivity, one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ 1 + T))⟩

private lemma alpha_mem_Ioo {T : ℕ} (hT : 1 ≤ T) : 1 / (1 + (T : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(alpha_mem_Ioc hT).1, (alpha_mem_Ioc hT).2.trans_lt (by norm_num)⟩

/-- Continuity of `univalenceCurveA α` on `[0, π / 2]` for `α ∈ (0, 1)`. -/
theorem continuousOn_univalenceCurveA {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (univalenceCurveA α) (Set.Icc 0 (Real.pi / 2)) := continuousOn_curveACont hα

/-- Continuity of `univalenceCurveB α` on `[0, π / 2]` for `α ∈ (0, 1)`. -/
theorem continuousOn_univalenceCurveB {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (univalenceCurveB α) (Set.Icc 0 (Real.pi / 2)) := continuousOn_curveBCont hα

/-- Strict monotonicity of `univalenceCurveA α` on `[0, π / 2]` for `α ∈ (0, 1)`. -/
theorem strictMonoOn_univalenceCurveA {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (univalenceCurveA α) (Set.Icc 0 (Real.pi / 2)) := strictMonoOn_curveACont hα

/-- Strict monotonicity of `univalenceCurveB α` on `[0, π / 2]` for `α ∈ (0, 1)`. -/
theorem strictMonoOn_univalenceCurveB {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (univalenceCurveB α) (Set.Icc 0 (Real.pi / 2)) := strictMonoOn_curveBCont hα

/-- Value of `univalenceCurveA α 0`. -/
@[simp, grind =] theorem univalenceCurveA_zero (α : ℝ) :
    univalenceCurveA α 0 = 4 * α / (3 - α) := by simp [univalenceCurveA]

/-- Value of `univalenceCurveB α 0`. -/
@[simp, grind =] theorem univalenceCurveB_zero (α : ℝ) :
    univalenceCurveB α 0 = (4 * α / (3 - α) - α) / (2 - α) := by simp [univalenceCurveB]

/-- Value of `univalenceCurveA α (π / 2)` for `α ∈ (0, 1)`. -/
theorem univalenceCurveA_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : univalenceCurveA α
    (Real.pi / 2) = 2 / (2 - α) * Real.sin (Real.pi * α / 2) := by
  simpa [univalenceCurveA, (by positivity : (Real.pi / 2 : ℝ) ≠ 0)] using
    curveU_div_curveW_pi_div_two hα

/-- Value of `univalenceCurveB α (π / 2)` for `α ∈ (0, 1)`. -/
theorem univalenceCurveB_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    univalenceCurveB α (Real.pi / 2) = α / (2 - α) := by simpa [univalenceCurveB, (by positivity :
  (Real.pi / 2 : ℝ) ≠ 0)] using curveV_div_curveW_pi_div_two hα

/-- Positivity of `univalenceCurveA α t` on `[0, π / 2]` for `α ∈ (0, 1)`. -/
theorem univalenceCurveA_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    0 < univalenceCurveA α t := by
  have h0 : 0 < univalenceCurveA α 0 := by
    rw [univalenceCurveA_zero]; exact div_pos (mul_pos four_pos hα.1) (by linarith [hα.2])
  rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;>
    [exact h0; exact h0.trans ((strictMonoOn_univalenceCurveA hα) ⟨le_rfl, by positivity⟩ ht ht0)]

/-- Positivity of `univalenceCurveB α t` on `[0, π / 2]` for `α ∈ (0, 1)`. -/
theorem univalenceCurveB_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    0 < univalenceCurveB α t := by
  have h0 : 0 < univalenceCurveB α 0 := by
    rw [univalenceCurveB_zero, curveB_zero_eq (by linarith [hα.2])]
    exact div_pos (mul_pos hα.1 (by linarith [hα.1]))
      (mul_pos (by linarith [hα.2]) (by linarith [hα.2]))
  rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;>
    [exact h0; exact h0.trans ((strictMonoOn_univalenceCurveB hα) ⟨le_rfl, by positivity⟩ ht ht0)]

/-- Closed coefficient region bounded by `Γ₁`, `Γ₂⁺`, `Γ₂⁻`, `Γ₃⁺`, `Γ₃⁻`. -/
@[expose] def univalenceRegion (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | let α : ℝ := 1 / (1 + (T : ℝ)); -1 / (1 + 2 * (T : ℝ)) ≤ p.2 ∧
    p.2 ≤ 1 / (1 + 2 * (T : ℝ)) ∧ (1 + (T : ℝ)) * |p.1| - (1 + 2 * (T : ℝ)) * p.2 ≤ 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), univalenceCurveB α t = p.2 → |p.1| ≤ univalenceCurveA α t}

/-- Definitional formula for `univalenceRegion`. -/
theorem univalenceRegion_def (T : ℕ) : univalenceRegion T = {p : ℝ × ℝ | let α : ℝ := 1 / (1 +
    (T : ℝ)); -1 / (1 + 2 * (T : ℝ)) ≤ p.2 ∧ p.2 ≤ 1 / (1 + 2 * (T : ℝ)) ∧ (1 + (T : ℝ)) * |p.1| -
      (1 + 2 * (T : ℝ)) * p.2 ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        univalenceCurveB α t = p.2 → |p.1| ≤ univalenceCurveA α t} := rfl

/-- Membership characterization for `univalenceRegion`. -/
@[simp, grind =] theorem mem_univalenceRegion_iff {T : ℕ} {p : ℝ × ℝ} : p ∈ univalenceRegion T ↔
    let α : ℝ := 1 / (1 + (T : ℝ)); -1 / (1 + 2 * (T : ℝ)) ≤ p.2 ∧ p.2 ≤ 1 / (1 + 2 * (T : ℝ)) ∧
      (1 + (T : ℝ)) * |p.1| - (1 + 2 * (T : ℝ)) * p.2 ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        univalenceCurveB α t = p.2 → |p.1| ≤ univalenceCurveA α t := Iff.rfl

/-- Axial symmetry of `univalenceRegion T` under `(a, b) ↦ (-a, b)`. -/
theorem univalenceRegion_neg_fst (T : ℕ) (a b : ℝ) : (-a, b) ∈ univalenceRegion T ↔
    (a, b) ∈ univalenceRegion T := by simp only [mem_univalenceRegion_iff, abs_neg]

/-- The origin `(0, 0)` (corresponding to `z ↦ z`) belongs to `univalenceRegion T`. -/
theorem zero_mem_univalenceRegion (T : ℕ) : (0, 0) ∈ univalenceRegion T := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity), by positivity, by simp,
    fun t ht _ ↦ ?_⟩
  rw [abs_zero]
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hTpos
  · by_cases ht0 : t = 0 <;> simp [univalenceCurveA, ht0]; norm_num
  · exact (univalenceCurveA_pos (alpha_mem_Ioo hTpos) ht).le

/-- Non-membership of `(-2 * cos (T * φ), 1)` in `univalenceRegion T` for `1 ≤ T`. -/
theorem not_mem_univalenceRegion_neg_two_cos_one {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) :
    (-2 * Real.cos ((T : ℝ) * φ), (1 : ℝ)) ∉ univalenceRegion T := fun hmem ↦ by
  have h12T : (1 : ℝ) < 1 + 2 * (T : ℝ) := by have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT; linarith
  linarith [(mem_univalenceRegion_iff.mp hmem).2.1, (div_lt_one (by linarith)).mpr h12T]

/-! ### Trigonometric and parametric curve helpers -/

private lemma two_sub_alpha_eq (T : ℕ) : 2 - 1 / (1 + (T : ℝ)) = (1 + 2 * (T : ℝ)) /
    (1 + (T : ℝ)) := by
  rw [eq_div_iff (by positivity : (1 : ℝ) + T ≠ 0), sub_mul, one_div_mul_cancel (by positivity)]
  ring

private lemma alpha_div_one_add_two_T (T : ℕ) : (1 / (1 + (T : ℝ))) / (2 - 1 / (1 + (T : ℝ))) =
    1 / (1 + 2 * (T : ℝ)) := by rw [two_sub_alpha_eq, div_div_div_cancel_right₀ (by positivity :
  (1 : ℝ) + T ≠ 0)]

private lemma one_add_two_T_eq_alpha (T : ℕ) : 1 + 2 * (T : ℝ) = (2 - 1 / (1 + (T : ℝ))) /
    (1 / (1 + (T : ℝ))) := by rw [two_sub_alpha_eq, div_div_div_cancel_right₀ (by positivity :
  (1 : ℝ) + T ≠ 0), div_one]

private lemma abs_sin_nat_mul_le :
    ∀ (k : ℕ) {x : ℝ}, x ∈ Set.Icc 0 Real.pi → |Real.sin ((k : ℝ) * x)| ≤ (k : ℝ) * Real.sin x
  | 0, _, _ => by simp
  | k + 1, x, hx => by
    have hsin0 := Real.sin_nonneg_of_mem_Icc hx
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    exact (abs_add_le _ _).trans (by simpa [abs_mul, abs_of_nonneg hsin0] using (add_le_add
      (mul_le_mul (abs_sin_nat_mul_le k hx) (Real.abs_cos_le_one x) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg k) hsin0))
      (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin0)).trans_eq (by ring))

private lemma abs_mul_pow_sin_lt {T : ℕ} {b r ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 Real.pi)
    (hsin_pos : 0 < Real.sin ψ) (hr_nonneg : 0 ≤ r) (hpow_lt : r < 1) (hb : (1 + 2 * (T : ℝ)) *
      |b| ≤ 1) : |b * r * Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ)| < Real.sin ψ := by
  rw [abs_mul, abs_mul, abs_of_nonneg hr_nonneg]
  calc |b| * r * |Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ)| ≤ ((1 + 2 * (T : ℝ)) * |b|) * (r *
        Real.sin ψ) := by
        have := mul_le_mul_of_nonneg_left (abs_sin_nat_mul_le (1 + 2 * T) hψ)
          (mul_nonneg (abs_nonneg b) hr_nonneg)
        push_cast at this ⊢; linarith
    _ ≤ 1 * (r * Real.sin ψ) := mul_le_mul_of_nonneg_right hb (mul_nonneg hr_nonneg hsin_pos.le)
    _ < Real.sin ψ := by rw [one_mul]; exact mul_lt_of_lt_one_left hsin_pos hpow_lt

private lemma tendsto_sinc_mul (c : ℝ) : Tendsto (fun s : ℝ ↦ Real.sinc (c * s)) (𝓝[>] 0)
    (𝓝 1) := by
  have hc : Continuous fun s : ℝ ↦ Real.sinc (c * s) := Real.continuous_sinc.comp (by fun_prop)
  simpa [mul_zero, Real.sinc_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left
    nhdsWithin_le_nhds

private lemma beta_div_two_sub_lt_sin_div_sin {α β t : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    β / (2 - α) < Real.sin (β * t) / Real.sin ((2 - α) * t) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hmono : StrictMonoOn (fun s ↦ Real.sin (β * s) / Real.sin ((2 - α) * s))
      (Set.Ioo 0 (Real.pi / (2 - α))) := sin_div_sin_strictMonoOn hβ0 (by linarith [hα.2, hβ1])
  have hlim : Tendsto (fun s ↦ Real.sin (β * s) / Real.sin ((2 - α) * s))
      (𝓝[>] 0) (𝓝 (β / (2 - α))) := by
    have hsinc : Tendsto (fun s ↦ β / (2 - α) * (Real.sinc (β * s) / Real.sinc ((2 - α) * s)))
        (𝓝[>] 0) (𝓝 (β / (2 - α))) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_sinc_mul β).div (tendsto_sinc_mul (2 - α)) one_ne_zero)
    refine hsinc.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s hs; have hs0 := ne_of_gt hs
    rw [Real.sinc_of_ne_zero (mul_ne_zero hβ0.ne' hs0), Real.sinc_of_ne_zero
      (mul_ne_zero h2α.ne' hs0)]; field_simp [hβ0.ne', h2α.ne', hs0]
  have hlt : Real.pi / 2 < Real.pi / (2 - α) := div_lt_div_of_pos_left Real.pi_pos h2α
    (by linarith [hα.1])
  have ht2 : t / 2 ∈ Set.Ioo 0 (Real.pi / (2 - α)) :=
    ⟨half_pos ht.1, (half_lt_self ht.1).trans (ht.2.trans_lt hlt)⟩
  exact (le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT ht2.1] with s hs; exact
    (hmono ⟨hs.1, hs.2.trans ht2.2⟩ ht2 hs.2).le)).trans_lt
      (hmono ht2 ⟨ht.1, ht.2.trans_lt hlt⟩ (half_lt_self ht.1))

private lemma hasDerivAt_univalenceCurveA {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) : HasDerivAt (univalenceCurveA α) (2 * (1 - α) * curveG α t /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) ^ 2 *
        Real.sin ((2 - α) * t)) t := (hasDerivAt_curveU_div_curveW (curveW_pos hα ⟨ht.1,
  ht.2.trans (by linarith [Real.pi_pos])⟩).ne').congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs; simp [univalenceCurveA, ne_of_gt hs])

private lemma hasDerivAt_univalenceCurveB {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) : HasDerivAt (univalenceCurveB α) (2 * (1 - α) * curveG α t /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) ^ 2 *
        Real.sin t) t := (hasDerivAt_curveV_div_curveW (curveW_pos hα ⟨ht.1,
  ht.2.trans (by linarith [Real.pi_pos])⟩).ne').congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs; simp [univalenceCurveB, ne_of_gt hs])

private lemma curveA_mul_sin_sub_curveB_mul_sin {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) : univalenceCurveA α t * Real.sin t -
      univalenceCurveB α t * Real.sin ((2 - α) * t) = Real.sin (α * t) := by
  simp only [univalenceCurveA, univalenceCurveB, ht.1.ne', ↓reduceIte]
  exact curveU_div_curveW_mul_sin_sub_curveV_div_curveW_mul_sin
    (curveW_pos hα ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩).ne'

private lemma curveB_div_curveA_sq_strictMonoOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun t ↦ univalenceCurveB α t / univalenceCurveA α t ^ 2)
      (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) ((continuousOn_univalenceCurveB
    hα).div ((continuousOn_univalenceCurveA hα).pow 2) fun t ht ↦
      pow_ne_zero 2 (univalenceCurveA_pos hα ht).ne') fun s hs ↦ ?_
  rw [interior_Icc] at hs; have hsm : s ∈ Set.Ioc 0 (Real.pi / 2) := ⟨hs.1, hs.2.le⟩
  have hA_pos := univalenceCurveA_pos hα ⟨hs.1.le, hs.2.le⟩; have h2α : 0 < 2 - α := by
    linarith [hα.2]
  have hW := (curveW_pos hα ⟨hs.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  rw [((hasDerivAt_univalenceCurveB hα hsm).fun_div ((hasDerivAt_univalenceCurveA hα hsm).fun_pow 2)
    (pow_ne_zero 2 hA_pos.ne')).deriv]
  have hB_sin_lt : univalenceCurveB α s * Real.sin ((2 - α) * s) < Real.sin (α * s) :=
    (lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) (by nlinarith [hα.1, hs.2,
      Real.pi_pos]))).mp (((univalenceCurveB_pi_div_two hα ▸ ((strictMonoOn_univalenceCurveB hα)
        ⟨hs.1.le, hs.2.le⟩ ⟨by positivity, le_rfl⟩ hs.2).le)).trans_lt
          (beta_div_two_sub_lt_sin_div_sin hα hα.1 hα.2.le hsm))
  have hid := curveA_mul_sin_sub_curveB_mul_sin hα hsm
  let c : ℝ := 2 * (1 - α) * curveG α s / ((3 - α) * Real.sin ((1 - α) * s) -
    (1 - α) * Real.sin ((3 - α) * s)) ^ 2
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos two_pos (by linarith [hα.2]))
    (curveG_pos hα hsm)) (sq_pos_of_ne_zero hW)
  change 0 < (c * Real.sin s * univalenceCurveA α s ^ 2 - univalenceCurveB α s *
    (↑2 * univalenceCurveA α s ^ (2 - 1) * (c * Real.sin ((2 - α) * s)))) /
    (univalenceCurveA α s ^ 2) ^ 2
  rw [show (c * Real.sin s * univalenceCurveA α s ^ 2 - univalenceCurveB α s *
      (↑2 * univalenceCurveA α s ^ (2 - 1) * (c * Real.sin ((2 - α) * s)))) /
      (univalenceCurveA α s ^ 2) ^ 2 = c * univalenceCurveA α s * (univalenceCurveA α s *
        Real.sin s - 2 * univalenceCurveB α s * Real.sin ((2 - α) * s)) /
        (univalenceCurveA α s ^ 2) ^ 2 by push_cast; norm_num; ring]
  exact div_pos (mul_pos (mul_pos hc_pos hA_pos) (by linarith)) (pow_pos (sq_pos_of_pos hA_pos) 2)

private lemma curve_linear_comb_strictAntiOn {T : ℕ} (hT : 1 ≤ T) :
    StrictAntiOn (fun t ↦ (1 + (T : ℝ)) * univalenceCurveA (1 / (1 + (T : ℝ))) t -
      (1 + 2 * (T : ℝ)) * univalenceCurveB (1 / (1 + (T : ℝ))) t) (Set.Icc 0 (Real.pi / 2)) := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    ((continuousOn_const.mul (continuousOn_univalenceCurveA hα)).sub
      (continuousOn_const.mul (continuousOn_univalenceCurveB hα))) fun s hs ↦ ?_
  rw [interior_Icc] at hs; have hsm : s ∈ Set.Ioc 0 (Real.pi / 2) := ⟨hs.1, hs.2.le⟩
  rw [(((hasDerivAt_univalenceCurveA hα hsm).const_mul (1 + (T : ℝ))).fun_sub
    ((hasDerivAt_univalenceCurveB hα hsm).const_mul (1 + 2 * (T : ℝ)))).deriv]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hW := (curveW_pos hα ⟨hs.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  have hsin_ineq : Real.sin ((2 - α) * s) < (2 - α) * Real.sin s := by
    have h1 := beta_div_two_sub_lt_sin_div_sin hα one_pos le_rfl hsm
    rw [one_mul, div_lt_div_iff₀ h2α (Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1)
      (by nlinarith [hα.1, hs.2, Real.pi_pos]))] at h1; linarith
  let c : ℝ := 2 * (1 - α) * curveG α s /
    ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s)) ^ 2
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos two_pos (by linarith [hα.2]))
    (curveG_pos hα hsm)) (sq_pos_of_ne_zero hW)
  change (1 + (T : ℝ)) * (c * Real.sin ((2 - α) * s)) - (1 + 2 * (T : ℝ)) * (c * Real.sin s) < 0
  rw [show (1 : ℝ) + T = 1 / α from (one_div_one_div _).symm, one_add_two_T_eq_alpha T,
    show (1 / α) * (c * Real.sin ((2 - α) * s)) - ((2 - α) / α) * (c * Real.sin s) =
      c / α * (Real.sin ((2 - α) * s) - (2 - α) * Real.sin s) by ring]
  exact mul_neg_of_pos_of_neg (div_pos hc_pos hα.1) (sub_neg.mpr hsin_ineq)

private lemma curve_linear_comb_at_zero (T : ℕ) : (1 + (T : ℝ)) *
    univalenceCurveA (1 / (1 + (T : ℝ))) 0 - (1 + 2 * (T : ℝ)) *
      univalenceCurveB (1 / (1 + (T : ℝ))) 0 = 1 := by
  rw [univalenceCurveA_zero, univalenceCurveB_zero, show 2 - 1 / (1 + (T : ℝ)) =
      (1 + 2 * (T : ℝ)) / (1 + (T : ℝ)) by field_simp [show (1 : ℝ) + T ≠ 0 by positivity]; ring,
    show 3 - 1 / (1 + (T : ℝ)) = (3 * (T : ℝ) + 2) / (1 + (T : ℝ)) by
      field_simp [show (1 : ℝ) + T ≠ 0 by positivity]; ring]
  field_simp [show (1 : ℝ) + T ≠ 0 by positivity, show (1 : ℝ) + 2 * T ≠ 0 by positivity,
    show (3 : ℝ) * T + 2 ≠ 0 by positivity]; ring

private lemma curve_linear_comb_le_one {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : (1 + (T : ℝ)) * univalenceCurveA (1 / (1 + (T : ℝ))) t -
      (1 + 2 * (T : ℝ)) * univalenceCurveB (1 / (1 + (T : ℝ))) t ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> [exact (curve_linear_comb_at_zero T).le;
    linarith [curve_linear_comb_at_zero T, (curve_linear_comb_strictAntiOn hT)
      ⟨le_rfl, by positivity⟩ ht ht0]]

private lemma curve_linear_comb_lt_one {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) : (1 + (T : ℝ)) * univalenceCurveA (1 / (1 + (T : ℝ))) t -
      (1 + 2 * (T : ℝ)) * univalenceCurveB (1 / (1 + (T : ℝ))) t < 1 := by
  linarith [curve_linear_comb_at_zero T, (curve_linear_comb_strictAntiOn hT) ⟨le_rfl, by positivity⟩
    ⟨ht.1.le, ht.2⟩ ht.1]

private lemma exists_curveB_eq_of_mem_Icc {α b : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hb0 : univalenceCurveB α 0 ≤ b) (hb1 : b ≤ α / (2 - α)) :
    ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), univalenceCurveB α t = b :=
  intermediate_value_Icc (by positivity) (continuousOn_univalenceCurveB hα)
    ⟨hb0, hb1.trans_eq (univalenceCurveB_pi_div_two hα).symm⟩

/-! ### Boundary membership, compactness, and interior/frontier decomposition -/

/-- Every point on `Γ₁` belongs to `univalenceRegion T` for `1 ≤ T`. -/
theorem mem_univalenceRegion_of_gamma1 {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (ha : |a| ≤ 2 / (2 - 1 / (1 + (T : ℝ))) * Real.sin (Real.pi * (1 / (1 + (T : ℝ))) / 2))
    (hb : b = (1 / (1 + (T : ℝ))) / (2 - 1 / (1 + (T : ℝ)))) : (a, b) ∈ univalenceRegion T := by
  have hα := alpha_mem_Ioo hT; have hBpi := univalenceCurveB_pi_div_two hα
  have hApi := univalenceCurveA_pi_div_two hα
  have h1 := curve_linear_comb_le_one hT ⟨by positivity, le_refl (Real.pi / 2)⟩
  rw [hApi, hBpi, ← hb] at h1
  have hb_eq : b = 1 / (1 + 2 * (T : ℝ)) := by rw [hb, alpha_div_one_add_two_T]
  refine ⟨by rw [hb_eq, neg_div]; linarith [show (0 : ℝ) < 1 / (1 + 2 * (T : ℝ)) by positivity],
    hb_eq.le, by nlinarith [show (0 : ℝ) < 1 + T by positivity], fun t ht hBt ↦ ?_⟩
  rw [show t = Real.pi / 2 by
      by_contra hne
      linarith [(strictMonoOn_univalenceCurveB hα) ht ⟨by positivity, le_rfl⟩
        (lt_of_le_of_ne ht.2 hne), hBpi, hBt, hb],
    hApi]
  exact ha

/-- Every point on `Γ₂⁺` belongs to `univalenceRegion T` for `1 ≤ T`. -/
theorem mem_univalenceRegion_of_gamma2Plus {T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (4 * (1 / (1 + (T : ℝ))) / (3 - 1 / (1 + (T : ℝ))))) :
    (s, (s - 1 / (1 + (T : ℝ))) / (2 - 1 / (1 + (T : ℝ)))) ∈ univalenceRegion T := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT; have h2α : 0 < 2 - α := by
    linarith [hα.2]
  have hlin : (1 + (T : ℝ)) * |s| - (1 + 2 * (T : ℝ)) * ((s - α) / (2 - α)) = 1 := by
    rw [abs_of_nonneg hs.1, show (1 : ℝ) + T = 1 / α from (one_div_one_div _).symm,
      one_add_two_T_eq_alpha T]
    calc (1 / α) * s - ((2 - α) / α) * ((s - α) / (2 - α)) = (s - (s - α)) / α := by
          field_simp [h2α.ne']
      _ = 1 := by rw [sub_sub_cancel, div_self hα.1.ne']
  have hb_hi0 : (s - α) / (2 - α) ≤ univalenceCurveB α 0 := by
    rw [univalenceCurveB_zero]; exact div_le_div_of_nonneg_right (by linarith [hs.2]) h2α.le
  refine ⟨by
      rw [show (-1 : ℝ) / (1 + 2 * (T : ℝ)) = (-α) / (2 - α) by
        rw [neg_div, neg_div, ← alpha_div_one_add_two_T T]]
      exact div_le_div_of_nonneg_right (by linarith [hs.1]) h2α.le,
    by
      rw [← alpha_div_one_add_two_T T, ← univalenceCurveB_pi_div_two hα]
      exact hb_hi0.trans ((strictMonoOn_univalenceCurveB hα).monotoneOn
        ⟨le_rfl, (by positivity)⟩ ⟨(by positivity), le_rfl⟩ (by positivity)),
    hlin.le, fun t ht hBt ↦ ?_⟩
  rw [show t = 0 by
      by_contra hne
      linarith [(strictMonoOn_univalenceCurveB hα) ⟨le_rfl, by positivity⟩ ht
        (lt_of_le_of_ne ht.1 (Ne.symm hne)), hb_hi0, hBt],
    univalenceCurveA_zero, abs_of_nonneg hs.1]
  exact hs.2

/-- Every point on `Γ₂⁻` belongs to `univalenceRegion T` for `1 ≤ T`. -/
theorem mem_univalenceRegion_of_gamma2Minus {T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (4 * (1 / (1 + (T : ℝ))) / (3 - 1 / (1 + (T : ℝ))))) : (-s, (s - 1 /
      (1 + (T : ℝ))) / (2 - 1 / (1 + (T : ℝ)))) ∈ univalenceRegion T :=
  (univalenceRegion_neg_fst T s _).mpr (mem_univalenceRegion_of_gamma2Plus hT hs)

/-- Every point on `Γ₃⁺` belongs to `univalenceRegion T` for `1 ≤ T`. -/
theorem mem_univalenceRegion_of_gamma3Plus {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    (univalenceCurveA (1 / (1 + (T : ℝ))) t, univalenceCurveB (1 / (1 + (T : ℝ))) t) ∈
      univalenceRegion T := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT
  have hA_pos := univalenceCurveA_pos hα ht
  refine ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans
      (univalenceCurveB_pos hα ht).le,
    by rw [← alpha_div_one_add_two_T T, ← univalenceCurveB_pi_div_two hα]; exact
      (strictMonoOn_univalenceCurveB hα).monotoneOn ht ⟨(by positivity), le_rfl⟩ ht.2,
    by rw [abs_of_pos hA_pos]; exact curve_linear_comb_le_one hT ht, fun s hs hBs ↦ ?_⟩
  rw [(strictMonoOn_univalenceCurveB hα).injOn hs ht hBs, abs_of_pos hA_pos]

/-- Every point on `Γ₃⁻` belongs to `univalenceRegion T` for `1 ≤ T`. -/
theorem mem_univalenceRegion_of_gamma3Minus {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : (-univalenceCurveA (1 / (1 + (T : ℝ))) t,
      univalenceCurveB (1 / (1 + (T : ℝ))) t) ∈ univalenceRegion T :=
  (univalenceRegion_neg_fst T _ _).mpr (mem_univalenceRegion_of_gamma3Plus hT ht)

private lemma curve_subseq_limit {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {p : ℕ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hlim : Tendsto p atTop (𝓝 p₀)) {s : ℕ → ℝ} (hs : ∀ m, s m ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hBs : ∀ m, univalenceCurveB α (s m) = (p m).2) : ∃ t' ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      univalenceCurveB α t' = p₀.2 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ univalenceCurveA α
        (s (φ m))) atTop (𝓝 (univalenceCurveA α t')) := by
  obtain ⟨t', ht', φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs
  have hwithin : Tendsto (fun m ↦ s (φ m)) atTop (𝓝[Set.Icc 0 (Real.pi / 2)] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Eventually.of_forall fun m ↦
      hs (φ m))
  exact ⟨t', ht', tendsto_nhds_unique ((continuousOn_univalenceCurveB hα t' ht').tendsto.comp
    hwithin) ((continuous_snd.continuousAt.tendsto.comp (hlim.comp hφ.tendsto_atTop)).congr
      fun m ↦ (hBs (φ m)).symm), φ, hφ, (continuousOn_univalenceCurveA hα t' ht').tendsto.comp
    hwithin⟩

private lemma isClosed_univalenceRegion {T : ℕ} (hT : 1 ≤ T) : IsClosed (univalenceRegion T) := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT
  refine IsSeqClosed.isClosed fun p p₀ hp hlim ↦ ?_
  have h3 : (1 + (T : ℝ)) * |p₀.1| - (1 + 2 * (T : ℝ)) * p₀.2 ≤ 1 := le_of_tendsto
    (((continuous_const.mul (continuous_abs.comp continuous_fst)).sub
      (continuous_const.mul continuous_snd)).continuousAt.tendsto.comp hlim)
    (Eventually.of_forall fun n ↦ (hp n).2.2.1)
  refine ⟨ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n ↦ (hp n).1),
    le_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n ↦ (hp n).2.1), h3, fun t ht hBt ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [← hBt] at h3; nlinarith [curve_linear_comb_at_zero T, show (0 : ℝ) < 1 + T by positivity]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((continuous_snd.continuousAt.tendsto.comp hlim)
      (Ioi_mem_nhds (hBt ▸ (strictMonoOn_univalenceCurveB hα) ⟨le_rfl, by positivity⟩ ht ht0)))
    have hex (m : ℕ) : ∃ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        univalenceCurveB α s = (p (m + N)).2 ∧ |(p (m + N)).1| ≤ univalenceCurveA α s :=
      match exists_curveB_eq_of_mem_Icc hα (hN (m + N) (Nat.le_add_left N m)).le
        ((hp (m + N)).2.1.trans_eq (alpha_div_one_add_two_T T).symm) with
      | ⟨s, hs, hBs⟩ => ⟨s, hs, hBs, (hp (m + N)).2.2.2 s hs hBs⟩
    choose s hs_mem hBs hAs using hex; have hlimN := hlim.comp (tendsto_add_atTop_nat N)
    obtain ⟨t', ht', hBt', φ, hφ, hA_lim⟩ := curve_subseq_limit hα hlimN hs_mem hBs
    rw [← (strictMonoOn_univalenceCurveB hα).injOn ht' ht (hBt'.trans hBt.symm)]
    exact le_of_tendsto_of_tendsto ((continuous_abs.comp continuous_fst).continuousAt.tendsto.comp
      (hlimN.comp hφ.tendsto_atTop)) hA_lim (Eventually.of_forall fun m ↦ hAs (φ m))

/-- Compactness of `univalenceRegion T` for `1 ≤ T`. -/
theorem isCompact_univalenceRegion {T : ℕ} (hT : 1 ≤ T) : IsCompact (univalenceRegion T) := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_univalenceRegion hT) fun p hp ↦ ?_
  have h12T : (1 : ℝ) ≤ 1 + 2 * (T : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have h2T : (2 : ℝ) ≤ 1 + (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ 1 + T)
  have hmul2 : (1 + 2 * (T : ℝ)) * p.2 ≤ 1 := (le_div_iff₀' (by positivity)).mp hp.2.1
  exact ⟨abs_le.mp (by nlinarith [hp.2.2.1, abs_nonneg p.1]), ⟨(show (-1 : ℝ) ≤ -1 / (1 + 2 *
    (T : ℝ)) by rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ h12T (by positivity)).trans
      hp.1, hp.2.1.trans (div_le_one_of_le₀ h12T (by positivity))⟩⟩

/-- Strict interior of `univalenceRegion T`. -/
@[expose] def univalenceRegionInterior (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | let α : ℝ := 1 / (1 + (T : ℝ)); -1 / (1 + 2 * (T : ℝ)) < p.2 ∧
    p.2 < 1 / (1 + 2 * (T : ℝ)) ∧ (1 + (T : ℝ)) * |p.1| - (1 + 2 * (T : ℝ)) * p.2 < 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), univalenceCurveB α t = p.2 → |p.1| < univalenceCurveA α t}

/-- Definitional formula for `univalenceRegionInterior`. -/
theorem univalenceRegionInterior_def (T : ℕ) : univalenceRegionInterior T = {p : ℝ × ℝ |
    let α : ℝ := 1 / (1 + (T : ℝ)); -1 / (1 + 2 * (T : ℝ)) < p.2 ∧ p.2 < 1 / (1 + 2 * (T : ℝ)) ∧
      (1 + (T : ℝ)) * |p.1| - (1 + 2 * (T : ℝ)) * p.2 < 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        univalenceCurveB α t = p.2 → |p.1| < univalenceCurveA α t} := rfl

/-- Membership characterization for `univalenceRegionInterior`. -/
@[simp, grind =] theorem mem_univalenceRegionInterior_iff {T : ℕ} {p : ℝ × ℝ} :
    p ∈ univalenceRegionInterior T ↔ let α : ℝ := 1 / (1 + (T : ℝ)); -1 / (1 + 2 * (T : ℝ)) < p.2 ∧
      p.2 < 1 / (1 + 2 * (T : ℝ)) ∧ (1 + (T : ℝ)) * |p.1| - (1 + 2 * (T : ℝ)) * p.2 < 1 ∧ ∀ t ∈
        Set.Icc (0 : ℝ) (Real.pi / 2), univalenceCurveB α t = p.2 → |p.1| < univalenceCurveA α t :=
  Iff.rfl

private lemma univalenceRegionInterior_subset (T : ℕ) : univalenceRegionInterior T ⊆
    univalenceRegion T :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, fun t ht h ↦ (hp.2.2.2 t ht h).le⟩

/-- Openness of `univalenceRegionInterior T` for `1 ≤ T`. -/
theorem isOpen_univalenceRegionInterior {T : ℕ} (hT : 1 ≤ T) :
    IsOpen (univalenceRegionInterior T) := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT; rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun p p₀ hp hlim hp₀ ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.inter_mem ((continuous_snd.continuousAt.tendsto.comp
    hlim) (Ioi_mem_nhds hp₀.1)) (Filter.inter_mem ((continuous_snd.continuousAt.tendsto.comp hlim)
      (Iio_mem_nhds hp₀.2.1)) ((((continuous_const.mul (continuous_abs.comp continuous_fst)).sub
        (continuous_const.mul continuous_snd)).continuousAt.tendsto.comp hlim)
          (Iio_mem_nhds hp₀.2.2.1))))
  have hex (m : ℕ) : ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), univalenceCurveB α t = (p (m + N)).2 ∧
      univalenceCurveA α t ≤ |(p (m + N)).1| := by
    obtain ⟨h1m, h2m, h3m⟩ := hN (m + N) (Nat.le_add_left N m); by_contra! h
    exact hp (m + N) ⟨h1m, h2m, h3m, h⟩
  choose s hs_mem hBs hAs using hex; have hlimN := hlim.comp (tendsto_add_atTop_nat N)
  obtain ⟨t', ht', hBt', φ, hφ, hA_lim⟩ := curve_subseq_limit hα hlimN hs_mem hBs
  exact absurd (hp₀.2.2.2 t' ht' hBt') (not_lt_of_ge (le_of_tendsto_of_tendsto hA_lim
    ((continuous_abs.comp continuous_fst).continuousAt.tendsto.comp (hlimN.comp hφ.tendsto_atTop))
    (Eventually.of_forall fun m ↦ hAs (φ m))))

/-- Exact identification `interior (univalenceRegion T) = univalenceRegionInterior T` (`1 ≤ T`). -/
theorem interior_univalenceRegion_eq {T : ℕ} (hT : 1 ≤ T) :
    interior (univalenceRegion T) = univalenceRegionInterior T := by
  refine subset_antisymm ?_ (interior_maximal (univalenceRegionInterior_subset T)
    (isOpen_univalenceRegionInterior hT))
  intro p hp; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hp_mem : p ∈ univalenceRegion T := interior_subset hp
  have hsub (x y : ℝ) (hx : |x| < r) (hy : |y| < r) : (p.1 + x, p.2 + y) ∈ univalenceRegion T :=
    interior_subset (hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simpa [add_sub_cancel_left] using max_lt hx hy))
  have hr2 : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have hnr2 : |-(r / 2)| < r := by rw [abs_neg]; exact hr2
  refine ⟨lt_of_le_of_ne hp_mem.1 (fun _ ↦ by linarith [(hsub 0 (-(r / 2)) (by simpa using hr)
      hnr2).1]), lt_of_le_of_ne hp_mem.2.1 (fun _ ↦ by linarith [(hsub 0 (r / 2) (by simpa using hr)
      hr2).2.1]), lt_of_le_of_ne hp_mem.2.2.1 (fun _ ↦ by
        have hq := hsub 0 (-(r / 2)) (by simpa using hr) hnr2; simp only [add_zero] at hq
        have h12T : (0 : ℝ) < 1 + 2 * T := by positivity
        nlinarith [hq.2.2.1]),
    fun t ht hBt ↦ lt_of_le_of_ne (hp_mem.2.2.2 t ht hBt) fun heq ↦ ?_⟩
  rcases le_or_gt 0 p.1 with hp1 | hp1
  · have hq := hsub (r / 2) 0 hr2 (by simpa using hr); simp only [add_zero] at hq
    have hle := hq.2.2.2 t ht hBt; rw [abs_of_nonneg hp1] at heq; rw [abs_of_nonneg (by linarith)]
      at hle; linarith
  · have hq := hsub (-(r / 2)) 0 hnr2 (by simpa using hr); simp only [add_zero] at hq
    have hle := hq.2.2.2 t ht hBt; rw [abs_of_neg hp1] at heq; rw [abs_of_neg (by linarith)]
      at hle; linarith

/-- Boundary decomposition: every point `(a, b) ∈ univalenceRegion T \ univalenceRegionInterior T`
has `(|a|, b)` on `Γ₁ ∪ Γ₂⁺ ∪ Γ₃⁺`. -/
theorem mem_boundary_curves_of_mem_univalenceRegion_notMem_interior {T : ℕ} (hT : 1 ≤ T)
    {a b : ℝ} (hab : (a, b) ∈ univalenceRegion T) (hnot : (a, b) ∉ univalenceRegionInterior T) :
    let α : ℝ := 1 / (1 + (T : ℝ));
    (|a| ≤ 2 / (2 - α) * Real.sin (Real.pi * α / 2) ∧ b = α / (2 - α)) ∨
      (|a| ∈ Set.Icc 0 (4 * α / (3 - α)) ∧ b = (|a| - α) / (2 - α)) ∨
      (∃ t ∈ Set.Icc 0 (Real.pi / 2), |a| = univalenceCurveA α t ∧ b = univalenceCurveB α t) := by
  intro α; have hα := alpha_mem_Ioo hT; have h2α : 0 < 2 - α := by linarith [hα.2]
  by_cases hb1 : b = 1 / (1 + 2 * (T : ℝ))
  · exact Or.inl ⟨(univalenceCurveA_pi_div_two hα ▸ hab.2.2.2 (Real.pi / 2) ⟨by positivity, le_rfl⟩
      (by rw [univalenceCurveB_pi_div_two hα, hb1, alpha_div_one_add_two_T])),
      hb1.trans (alpha_div_one_add_two_T T).symm⟩
  · by_cases hb0 : b = -1 / (1 + 2 * (T : ℝ))
    · have ha0 : |a| = 0 := by
        have hprod : (1 + 2 * (T : ℝ)) * b = -1 := by
          rw [hb0, mul_div_assoc', mul_neg_one, neg_div, div_self (by positivity)]
        have h1T : (0 : ℝ) < 1 + T := by positivity
        nlinarith [hab.2.2.1, abs_nonneg a]
      exact Or.inr (Or.inl ⟨⟨abs_nonneg a, by
          rw [ha0]; exact div_nonneg (mul_nonneg four_pos.le hα.1.le) (by linarith [hα.2])⟩,
        by rw [ha0, zero_sub, hb0, neg_div, neg_div, ← alpha_div_one_add_two_T T]⟩)
    · by_cases hlin : (1 + (T : ℝ)) * |a| - (1 + 2 * (T : ℝ)) * b = 1
      · have hb_eq : b = (|a| - α) / (2 - α) := by
          have hmul := congrArg (· * α) hlin
          rw [sub_mul, mul_right_comm, mul_right_comm _ _ α, show (1 : ℝ) + T = 1 / α from
            (one_div_one_div _).symm, one_add_two_T_eq_alpha T, one_div_mul_cancel hα.1.ne',
            div_mul_cancel₀ _ hα.1.ne', one_mul] at hmul
          rw [eq_div_iff h2α.ne']; linarith
        refine Or.inr (Or.inl ⟨⟨abs_nonneg a, by
          by_contra hgt; push Not at hgt
          obtain ⟨t, ht, hBt⟩ := exists_curveB_eq_of_mem_Icc hα (by
            rw [univalenceCurveB_zero, hb_eq]; exact (div_lt_div_of_pos_right (by linarith) h2α).le)
            (hab.2.1.trans_eq (alpha_div_one_add_two_T T).symm)
          have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun heq ↦ by
            rw [← heq, univalenceCurveB_zero, hb_eq] at hBt
            linarith [(div_lt_div_of_pos_right (by linarith) h2α :
              (4 * α / (3 - α) - α) / (2 - α) < (|a| - α) / (2 - α))]
          have ha_leA := hab.2.2.2 t ht hBt; have hstrict := curve_linear_comb_lt_one hT ⟨ht0, ht.2⟩
          nlinarith [show (0 : ℝ) < 1 + T by positivity]⟩, hb_eq⟩)
      · have h4 : ¬ ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), univalenceCurveB α t = b → |a| <
            univalenceCurveA α t := fun h4 ↦ hnot ⟨lt_of_le_of_ne hab.1 (Ne.symm hb0),
          lt_of_le_of_ne hab.2.1 hb1, lt_of_le_of_ne hab.2.2.1 hlin, h4⟩
        push Not at h4; obtain ⟨t, ht, hBt, hAt⟩ := h4
        exact Or.inr (Or.inr ⟨t, ht, le_antisymm (hab.2.2.2 t ht hBt) hAt, hBt.symm⟩)

/-- Every point `(a, b) ∈ frontier (univalenceRegion T)` (`1 ≤ T`) has `(|a|, b)` on
`Γ₁ ∪ Γ₂⁺ ∪ Γ₃⁺`. -/
theorem mem_boundary_curves_of_mem_frontier_univalenceRegion {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hf : (a, b) ∈ frontier (univalenceRegion T)) : let α : ℝ := 1 / (1 + (T : ℝ));
    (|a| ≤ 2 / (2 - α) * Real.sin (Real.pi * α / 2) ∧ b = α / (2 - α)) ∨
      (|a| ∈ Set.Icc 0 (4 * α / (3 - α)) ∧ b = (|a| - α) / (2 - α)) ∨
      (∃ t ∈ Set.Icc 0 (Real.pi / 2), |a| = univalenceCurveA α t ∧ b = univalenceCurveB α t) :=
  mem_boundary_curves_of_mem_univalenceRegion_notMem_interior hT
    ((isClosed_univalenceRegion hT).closure_eq ▸ hf.1) ((interior_univalenceRegion_eq hT) ▸ hf.2)

/-! ### Axial symmetry and necessity (`IsSchlicht → univalenceRegion`) -/

private lemma trinomial_neg_a_conj {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) (z : ℂ) :
    (Complex.exp (Real.pi * Complex.I / (T : ℂ)))⁻¹ * (Complex.exp (Real.pi * Complex.I /
      (T : ℂ)) * z + (a : ℂ) * (Complex.exp (Real.pi * Complex.I / (T : ℂ)) * z) ^ (1 + T) +
        (b : ℂ) * (Complex.exp (Real.pi * Complex.I / (T : ℂ)) * z) ^ (1 + 2 * T)) =
      z + ((-a : ℝ) : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T) := by
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (T : ℂ))
  have hζT : ζ ^ T = -1 := by dsimp [ζ]; rw [← Complex.exp_nat_mul, show (T : ℂ) * (Real.pi *
    Complex.I / (T : ℂ)) = Real.pi * Complex.I by field_simp [Nat.cast_ne_zero.mpr (by omega :
      T ≠ 0)], Complex.exp_pi_mul_I]
  change ζ⁻¹ * (ζ * z + (a : ℂ) * (ζ * z) ^ (1 + T) + (b : ℂ) * (ζ * z) ^ (1 + 2 * T)) = _
  rw [mul_pow, mul_pow, pow_add ζ 1 T, pow_add ζ 1 (2 * T), pow_one, hζT, show ζ ^ (2 * T) = 1
    by rw [mul_comm, pow_mul, hζT]; norm_num]
  push_cast; field_simp [show ζ ≠ 0 from Complex.exp_ne_zero _]

/-- Axial symmetry of `Complex.IsSchlicht` for fold-symmetric trinomials under `a ↦ -a`. -/
theorem isSchlicht_trinomial_neg_a_iff {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) :
    Complex.IsSchlicht (fun z : ℂ ↦ z + ((-a : ℝ) : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)) ↔
      Complex.IsSchlicht (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)) := by
  have symm_imp (a₀ : ℝ) (hS : Complex.IsSchlicht (fun z : ℂ ↦ z + (a₀ : ℂ) * z ^ (1 + T) +
      (b : ℂ) * z ^ (1 + 2 * T))) : Complex.IsSchlicht (fun z : ℂ ↦ z + ((-a₀ : ℝ) : ℂ) *
        z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)) := by
    let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (T : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ]; rw [show Real.pi * Complex.I / (T : ℂ) =
      ((Real.pi / (T : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hd_term (k : ℕ) (hk : 2 ≤ k) (c : ℂ) : HasDerivAt (fun z : ℂ ↦ c * z ^ k) 0 0 := by
      convert (hasDerivAt_pow k (0 : ℂ)).const_mul c using 1; rw [zero_pow (by omega)]; ring
    refine Complex.isSchlicht_iff.mpr ⟨by fun_prop, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, by simp, by
      simpa using (((hasDerivAt_id 0).fun_add (hd_term (1 + T) (by omega)
        ((-a₀ : ℝ) : ℂ))).fun_add (hd_term (1 + 2 * T) (by omega) (b : ℂ))).deriv⟩
    dsimp only at heq
    rw [← trinomial_neg_a_conj hT a₀ b z₁, ← trinomial_neg_a_conj hT a₀ b z₂] at heq
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hS.injOn
      (by rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]; exact mem_ball_zero_iff.mp hz₁)
      (by rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]; exact mem_ball_zero_iff.mp hz₂)
      (mul_left_cancel₀ (inv_ne_zero (Complex.exp_ne_zero _)) heq))
  exact ⟨fun h ↦ by simpa using symm_imp (-a) h, symm_imp a⟩

private lemma exists_pow_eq_of_mem_ball {T : ℕ} (hT : 1 ≤ T) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : ∃ z ∈ Metric.ball (0 : ℂ) 1, z ^ T = w := by
  by_cases hw0 : w = 0
  · subst hw0; exact ⟨0, Metric.mem_ball_self one_pos, zero_pow (by omega)⟩
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    let r : ℝ := ‖w‖ ^ (1 / (T : ℝ))
    refine ⟨(r : ℂ) * Complex.exp (((Complex.arg w / (T : ℝ) : ℝ) : ℂ) * Complex.I), by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
        (Real.rpow_pos_of_pos hnorm_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Real.rpow_lt_one hnorm_pos.le (mem_ball_zero_iff.mp hw) (by positivity), ?_⟩
    simp only [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    rw [show r ^ T = ‖w‖ by dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le,
        one_div_mul_cancel hTpos.ne', Real.rpow_one],
      show (T : ℂ) * (((Complex.arg w / (T : ℝ) : ℝ) : ℂ) * Complex.I) = (Complex.arg w : ℂ) *
        Complex.I by push_cast; field_simp [show (T : ℂ) ≠ 0 by exact_mod_cast hTpos.ne'],
      Complex.norm_mul_exp_arg_mul_I]

private lemma deriv_trinomial_apply {T : ℕ} (a b : ℝ) (z : ℂ) :
    deriv (fun w : ℂ ↦ w + (a : ℂ) * w ^ (1 + T) + (b : ℂ) * w ^ (1 + 2 * T)) z =
      1 + ((1 + (T : ℝ)) * a : ℂ) * z ^ T + ((1 + 2 * (T : ℝ)) * b : ℂ) * z ^ (2 * T) := by
  have d1 : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have d2 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w ^ (1 + T))
      ((a : ℂ) * ((1 + T : ℕ) : ℂ) * z ^ T) z := by
    convert ((hasDerivAt_pow (1 + T) z).const_mul (a : ℂ)) using 1
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]; ring
  have d3 : HasDerivAt (fun w : ℂ ↦ (b : ℂ) * w ^ (1 + 2 * T))
      ((b : ℂ) * ((1 + 2 * T : ℕ) : ℂ) * z ^ (2 * T)) z := by
    convert ((hasDerivAt_pow (1 + 2 * T) z).const_mul (b : ℂ)) using 1
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [((d1.fun_add d2).fun_add d3).deriv]; push_cast; ring

private lemma quad_root_in_ball_of_one_lt {c₁ c₂ : ℝ} (hc₂ : 1 < c₂) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, 1 + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 = 0 := by
  have hc₂0 : (c₂ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hc₂).ne'
  let d : ℂ := if 0 ≤ c₁ ^ 2 - 4 * c₂ then (Real.sqrt (c₁ ^ 2 - 4 * c₂) : ℂ)
    else (Real.sqrt (4 * c₂ - c₁ ^ 2) : ℂ) * Complex.I
  have hd_sq : d ^ 2 = (c₁ : ℂ) ^ 2 - 4 * (c₂ : ℂ) := by
    dsimp [d]; split_ifs with h
    · rw [← Complex.ofReal_pow, Real.sq_sqrt h]; push_cast; ring
    · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  let w₁ : ℂ := (-(c₁ : ℂ) + d) / (2 * (c₂ : ℂ)); let w₂ : ℂ := (-(c₁ : ℂ) - d) / (2 * (c₂ : ℂ))
  have hw₁ : 1 + (c₁ : ℂ) * w₁ + (c₂ : ℂ) * w₁ ^ 2 = 0 := by
    dsimp [w₁]; field_simp [hc₂0]; linear_combination hd_sq
  have hw₂ : 1 + (c₁ : ℂ) * w₂ + (c₂ : ℂ) * w₂ ^ 2 = 0 := by
    dsimp [w₂]; field_simp [hc₂0]; linear_combination hd_sq
  have hnorm_prod : ‖w₁‖ * ‖w₂‖ < 1 := by
    rw [← norm_mul, show w₁ * w₂ = 1 / (c₂ : ℂ) by
      dsimp [w₁, w₂]; field_simp [hc₂0]; linear_combination -hd_sq,
      one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_lt_one_of_one_lt₀ hc₂
  by_cases h1 : ‖w₁‖ < 1 <;> [exact ⟨w₁, mem_ball_zero_iff.mpr h1, hw₁⟩;
    exact ⟨w₂, mem_ball_zero_iff.mpr (by nlinarith [not_lt.mp h1, norm_nonneg w₂]), hw₂⟩]

private lemma abs_mul_le_one_of_bounds {T : ℕ} {b : ℝ} (hb_lo : -1 / (1 + 2 * (T : ℝ)) ≤ b)
    (hb_hi : b ≤ 1 / (1 + 2 * (T : ℝ))) : (1 + 2 * (T : ℝ)) * |b| ≤ 1 := by
  have h1 := (le_div_iff₀' (by positivity : (0 : ℝ) < 1 + 2 * T)).mp hb_hi
  have h2 := (div_le_iff₀' (by positivity : (0 : ℝ) < 1 + 2 * T)).mp hb_lo
  rcases le_or_gt 0 b with hb | hb <;> [rw [abs_of_nonneg hb]; rw [abs_of_neg hb]] <;> linarith

private lemma trinomial_mem_univalenceRegion_of_isSchlicht_of_nonneg {T : ℕ} (hT : 1 ≤ T)
    {a b : ℝ} (ha : 0 ≤ a)
    (hS : Complex.IsSchlicht (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T))) :
    (a, b) ∈ univalenceRegion T := by
  let F : ℂ → ℂ := fun z ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)
  have hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      1 + ((1 + (T : ℝ)) * a : ℂ) * w + ((1 + 2 * (T : ℝ)) * b : ℂ) * w ^ 2 ≠ 0 := by
    intro w hw hzero; obtain ⟨z, hz, rfl⟩ := exists_pow_eq_of_mem_ball hT hw
    have hd := TauCeti.deriv_ne_zero_of_injOn hS.differentiableOn Metric.isOpen_ball hS.injOn hz
    rw [deriv_trinomial_apply, show z ^ (2 * T) = (z ^ T) ^ 2 by rw [mul_comm, pow_mul]] at hd
    exact hd hzero
  have hb_hi : b ≤ 1 / (1 + 2 * (T : ℝ)) := by
    by_contra hgt; push Not at hgt
    obtain ⟨w, hw, hzero⟩ := quad_root_in_ball_of_one_lt (c₁ := (1 + (T : ℝ)) * a) (by
      have h12T : (0 : ℝ) < 1 + 2 * T := by positivity
      exact (mul_one_div_cancel h12T.ne').symm.trans_lt (mul_lt_mul_of_pos_left hgt h12T))
    exact hderiv_ne w hw (by push_cast at hzero ⊢; exact hzero)
  have hlin : (1 + (T : ℝ)) * |a| - (1 + 2 * (T : ℝ)) * b ≤ 1 := by
    rw [abs_of_nonneg ha]; by_contra hgt; push Not at hgt
    let g : ℝ → ℝ := fun r ↦ 1 - (1 + (T : ℝ)) * a * r + (1 + 2 * (T : ℝ)) * b * r ^ 2
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' zero_le_one
      (by dsimp [g]; fun_prop : ContinuousOn g (Set.Icc 0 1))
      (⟨by dsimp [g]; linarith, by dsimp [g]; norm_num⟩ : (0 : ℝ) ∈ Set.Icc (g 1) (g 0))
    have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (fun h0 ↦ by dsimp [g] at hgr; simp [← h0] at hgr)
    have hr_lt : r < 1 := lt_of_le_of_ne hr.2 (fun h1 ↦ by
      dsimp [g] at hgr; rw [h1] at hgr; linarith)
    refine hderiv_ne ((-r : ℝ) : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos]; exact hr_lt) ?_
    rw [show 1 + ((1 + (T : ℝ)) * a : ℂ) * ((-r : ℝ) : ℂ) + ((1 + 2 * (T : ℝ)) * b : ℂ) *
      ((-r : ℝ) : ℂ) ^ 2 = (g r : ℂ) by dsimp [g]; push_cast; ring, hgr, Complex.ofReal_zero]
  have hb_lo : -1 / (1 + 2 * (T : ℝ)) ≤ b := (div_le_iff₀' (by positivity : (0 : ℝ) <
    1 + 2 * T)).mpr (by nlinarith [abs_of_nonneg ha, show (0 : ℝ) < 1 + T by positivity])
  refine ⟨hb_lo, hb_hi, hlin, fun t ht hBt ↦ ?_⟩
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT; rw [abs_of_nonneg ha]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [abs_of_nonneg ha] at hlin
    nlinarith [curve_linear_comb_at_zero T, show (0 : ℝ) < 1 + T by positivity, hBt]
  · by_contra ha_gt; push Not at ha_gt
    let s : ℝ := α * t; let s₁ : ℝ := Real.pi / (1 + (T : ℝ))
    have hs_pos : 0 < s := mul_pos hα.1 ht0
    have hs_lt_s₁ : s < s₁ := by
      dsimp [s, s₁, α]; rw [one_div_mul_eq_div]
      exact div_lt_div_of_pos_right (ht.2.trans_lt (half_lt_self Real.pi_pos)) (by positivity)
    have hs₁_lt_pi : s₁ < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 1 + T))
    let K : ℝ → ℝ → ℝ := fun r φ ↦ Real.sin φ - a * r ^ T * Real.sin (((1 + T : ℕ) : ℝ) * φ) +
      b * r ^ (2 * T) * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ)
    have hK1 : K 1 s < 0 := by
      have hid := curveA_mul_sin_sub_curveB_mul_sin hα ⟨ht0, ht.2⟩
      change univalenceCurveB α t = b at hBt; rw [hBt] at hid
      have h1T : (1 + (T : ℝ)) * s = t := by
        dsimp [s, α]; field_simp [show (1 : ℝ) + T ≠ 0 by positivity]
      have h12T : (1 + 2 * (T : ℝ)) * s = (2 - α) * t := by
        rw [show (1 + 2 * (T : ℝ)) * s = ((1 + 2 * (T : ℝ)) * α) * t by dsimp [s]; ring,
          one_add_two_T_eq_alpha T, div_mul_cancel₀ _ hα.1.ne']
      rw [show K 1 s = (univalenceCurveA α t - a) * Real.sin t by
        dsimp [K]; push_cast; rw [one_pow, one_pow, mul_one, mul_one, h1T, h12T]; linarith]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr ha_gt)
        (Real.sin_pos_of_pos_of_lt_pi ht0 (ht.2.trans_lt (half_lt_self Real.pi_pos)))
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (by dsimp [K]; fun_prop : ContinuousAt
      (fun r : ℝ ↦ K r s) 1) (-(K 1 s) / 2) (by linarith)
    let r : ℝ := max (1 / 2) (1 - min (δ / 2) (1 / 2))
    have hr_pos : 0 < r := lt_max_iff.mpr (Or.inl (by norm_num))
    have hr_lt_one : r < 1 :=
      max_lt (by norm_num) (by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)])
    have hK_s_neg : K r s < 0 := by
      have hge : 1 - δ / 2 ≤ r := (by linarith [min_le_left (δ / 2) (1 / 2)] :
        1 - δ / 2 ≤ 1 - min (δ / 2) (1 / 2)).trans (le_max_right _ _)
      have := hδ_ball (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hK_s₁_pos : 0 < K r s₁ := by
      have hterm := abs_mul_pow_sin_lt ⟨(hs_pos.trans hs_lt_s₁).le, hs₁_lt_pi.le⟩
        (Real.sin_pos_of_pos_of_lt_pi (hs_pos.trans hs_lt_s₁) hs₁_lt_pi)
        (pow_nonneg hr_pos.le (2 * T)) (pow_lt_one₀ hr_pos.le hr_lt_one (by omega))
        (abs_mul_le_one_of_bounds hb_lo hb_hi)
      dsimp [K]
      rw [show (((1 + T : ℕ) : ℝ) * s₁) = Real.pi by
          dsimp [s₁]; push_cast; exact mul_div_cancel₀ _ (by positivity),
        Real.sin_pi, mul_zero, sub_zero]
      linarith [(abs_lt.mp hterm).1]
    obtain ⟨ψ, hψ_mem, hK_ψ⟩ := intermediate_value_Icc hs_lt_s₁.le
      (by dsimp [K]; fun_prop : ContinuousOn (K r) (Set.Icc s s₁)) ⟨hK_s_neg.le, hK_s₁_pos.le⟩
    let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (T : ℂ))
    let w : ℂ := (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ]; rw [show Real.pi * Complex.I / (T : ℂ) =
      ((Real.pi / (T : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    let G : ℂ → ℂ := fun u ↦ u + ((-a : ℝ) : ℂ) * u ^ (1 + T) + (b : ℂ) * u ^ (1 + 2 * T)
    have hGw_im : (G w).im = 0 := by
      rw [show (G w).im = r * K r ψ by
        dsimp [G, w, K]; simp only [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        rw [show ((1 + T : ℕ) : ℂ) * ((ψ : ℂ) * Complex.I) = ((((1 + T : ℕ) : ℝ) * ψ : ℝ) : ℂ) *
            Complex.I by push_cast; ring, show ((1 + 2 * T : ℕ) : ℂ) * ((ψ : ℂ) * Complex.I) =
            ((((1 + 2 * T : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_mul, add_zero]
        rw [pow_add r 1 T, pow_add r 1 (2 * T), pow_one]; ring, hK_ψ, mul_zero]
    have hF_conj (u : ℂ) : F (ζ * u) = ζ * G u := by
      have h := trinomial_neg_a_conj hT a b u; change ζ⁻¹ * F (ζ * u) = G u at h
      rw [← h, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    have hz_ne : ζ * w ≠ ζ * starRingEnd ℂ w := fun heq ↦ by
      have him := congrArg Complex.im (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
      simp only [Complex.conj_im, w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
      exact (Real.sin_pos_of_pos_of_lt_pi (hs_pos.trans_le hψ_mem.1)
        (hψ_mem.2.trans_lt hs₁_lt_pi)).ne' (by nlinarith)
    exact hz_ne (hS.injOn
      (by rw [mem_ball_zero_iff]; simp [w, hζ_norm, abs_of_pos hr_pos, hr_lt_one])
      (by rw [mem_ball_zero_iff]; simp [w, hζ_norm, abs_of_pos hr_pos, hr_lt_one])
      (by change F (ζ * w) = F (ζ * starRingEnd ℂ w); rw [hF_conj w, hF_conj (starRingEnd ℂ w),
        show G (starRingEnd ℂ w) = starRingEnd ℂ (G w) by dsimp [G]; simp,
        Complex.conj_eq_iff_im.mpr hGw_im]))

/-- Necessity: if `z + a z^{1+T} + b z^{1+2T}` is normalized schlicht on the open unit disc
(`1 ≤ T`), then `(a, b) ∈ univalenceRegion T`. -/
theorem mem_univalenceRegion_of_isSchlicht_trinomial {T : ℕ} (hT : 1 ≤ T) (a b : ℝ)
    (hS : Complex.IsSchlicht (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T))) :
    (a, b) ∈ univalenceRegion T := by
  rcases le_or_gt 0 a with ha | ha <;>
    [exact trinomial_mem_univalenceRegion_of_isSchlicht_of_nonneg hT ha hS;
    exact (univalenceRegion_neg_fst T a b).mp
      (trinomial_mem_univalenceRegion_of_isSchlicht_of_nonneg hT (by linarith)
        ((isSchlicht_trinomial_neg_a_iff hT a b).mpr hS))]

/-! ### Sufficiency (`univalenceRegion → IsSchlicht`) via Dieudonné's criterion -/

private lemma quad_ne_zero_in_ball {c₁ c₂ : ℝ} (hc₂ : c₂ ≤ 1) (hc₁ : |c₁| ≤ 1 + c₂)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : 1 + (c₁ : ℂ) * ζ + (c₂ : ℂ) * ζ ^ 2 ≠ 0 := by
  have hnorm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ; intro hzero
  by_cases hc₂0 : c₂ = 0
  · rw [hc₂0, Complex.ofReal_zero, zero_mul, add_zero] at hzero
    have hn : ‖(c₁ : ℂ) * ζ‖ = 1 := by rw [eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    rw [hc₂0, add_zero] at hc₁; nlinarith [abs_nonneg c₁, norm_nonneg ζ]
  · have h1 : (2 * (c₂ : ℂ) * ζ + (c₁ : ℂ)) ^ 2 = ((c₁ ^ 2 - 4 * c₂ : ℝ) : ℂ) := by
      push_cast; linear_combination 4 * (c₂ : ℂ) * hzero
    have him := congrArg Complex.im h1; have hre := congrArg Complex.re h1
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero,
      sub_zero, add_zero] at him hre
    by_cases hdisc : c₁ ^ 2 < 4 * c₂
    · have hc₂_pos : 0 < c₂ := by nlinarith [sq_nonneg c₁]
      have hre0 : 2 * c₂ * ζ.re + c₁ = 0 := by
        by_contra hne; have him0 := (mul_eq_zero.mp (by linarith :
          (2 * c₂ * ζ.re + c₁) * (2 * c₂ * ζ.im) = 0)).resolve_left hne
        rw [him0] at hre; nlinarith [sq_nonneg (2 * c₂ * ζ.re + c₁)]
      rw [hre0] at hre
      have hnorm_lt : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
        have hn2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hn2
      have h1_sq : (2 * c₂ * ζ.re) ^ 2 = c₁ ^ 2 := by
        rw [show 2 * c₂ * ζ.re = -c₁ by linarith, neg_sq]
      nlinarith [sq_pos_of_pos hc₂_pos]
    · push Not at hdisc
      have him0 : 2 * c₂ * ζ.im = 0 := by
        by_contra hne
        have hre0 := (mul_eq_zero.mp (by linarith :
          (2 * c₂ * ζ.re + c₁) * (2 * c₂ * ζ.im) = 0)).resolve_right hne
        rw [hre0] at hre; nlinarith [sq_pos_of_ne_zero hne]
      have hζ_im : ζ.im = 0 := (mul_eq_zero.mp him0).resolve_left (mul_ne_zero two_ne_zero hc₂0)
      have hx_bd := (Complex.abs_re_le_norm ζ).trans_lt hnorm
      have hx_gt := (abs_lt.mp hx_bd).1; have hx_lt := (abs_lt.mp hx_bd).2
      have hreal : 1 + c₁ * ζ.re + c₂ * ζ.re ^ 2 = 0 := by
        have hre0 := congrArg Complex.re hzero
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.zero_re, Complex.ofReal_im, zero_mul, sub_zero, sq, hζ_im, mul_zero] at hre0
        linarith
      have hc_p : 0 ≤ 1 + c₁ + c₂ := by linarith [(abs_le.mp hc₁).1]
      have hc_m : 0 ≤ 1 - c₁ + c₂ := by linarith [(abs_le.mp hc₁).2]
      rcases lt_or_gt_of_ne hc₂0 with hc₂_neg | hc₂_pos
      · rw [show 1 + c₁ * ζ.re + c₂ * ζ.re ^ 2 = ((1 + ζ.re) / 2) * (1 + c₁ + c₂) +
            ((1 - ζ.re) / 2) * (1 - c₁ + c₂) - c₂ * (1 - ζ.re ^ 2) by ring] at hreal
        nlinarith [mul_nonneg (show 0 ≤ (1 + ζ.re) / 2 by linarith) hc_p,
          mul_nonneg (show 0 ≤ (1 - ζ.re) / 2 by linarith) hc_m,
          mul_pos (neg_pos.mpr hc₂_neg) (show 0 < 1 - ζ.re ^ 2 by nlinarith)]
      · have h2c_le : 2 * c₂ ≤ |c₁| := by
          have : (2 * c₂) ^ 2 ≤ |c₁| ^ 2 := by rw [sq_abs]; nlinarith
          nlinarith [abs_nonneg c₁]
        rcases le_or_gt 0 c₁ with hc₁0 | hc₁0
        · rw [abs_of_nonneg hc₁0] at h2c_le; rw [show 1 + c₁ * ζ.re + c₂ * ζ.re ^ 2 = (1 - c₁ + c₂)
            + (1 + ζ.re) * (c₁ - c₂ * (1 - ζ.re)) by ring] at hreal
          nlinarith [show 0 < c₁ - c₂ * (1 - ζ.re) by nlinarith]
        · rw [abs_of_neg hc₁0] at h2c_le; rw [show 1 + c₁ * ζ.re + c₂ * ζ.re ^ 2 = (1 + c₁ + c₂) +
            (1 - ζ.re) * (-c₁ - c₂ * (1 + ζ.re)) by ring] at hreal
          nlinarith [show 0 < -c₁ - c₂ * (1 + ζ.re) by nlinarith]

private lemma deriv_trinomial_ne_zero_of_mem_univalenceRegion {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceRegion T) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)) w ≠ 0 := by
  have hc₁ : |(1 + (T : ℝ)) * a| ≤ 1 + (1 + 2 * (T : ℝ)) * b := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 + T by positivity)]; linarith [hab.2.2.1]
  have hne := quad_ne_zero_in_ball ((le_div_iff₀' (by positivity)).mp hab.2.1) hc₁ (by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg w)
      (mem_ball_zero_iff.mp hw) (by omega) : w ^ T ∈ Metric.ball 0 1)
  rw [deriv_trinomial_apply, show w ^ (2 * T) = (w ^ T) ^ 2 by rw [mul_comm, pow_mul]]
  push_cast at hne ⊢; exact hne

private lemma scaled_mem_univalenceRegionInterior {T : ℕ} (hT : 1 ≤ T) {a b r : ℝ}
    (ha : 0 ≤ a) (hab : (a, b) ∈ univalenceRegion T) (hr0 : 0 < r) (hr1 : r < 1) :
    (a * r ^ T, b * r ^ (2 * T)) ∈ univalenceRegionInterior T := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT; have hrT_pos := pow_pos hr0 T
  have hrT_lt := pow_lt_one₀ hr0.le hr1 (by omega : T ≠ 0)
  have hr2T_eq : r ^ (2 * T) = (r ^ T) ^ 2 := by rw [mul_comm, pow_mul]
  have h12T : (0 : ℝ) < 1 + 2 * T := by positivity
  have hlin : (1 + (T : ℝ)) * |a * r ^ T| - (1 + 2 * (T : ℝ)) * (b * r ^ (2 * T)) < 1 := by
    rw [abs_of_nonneg (mul_nonneg ha hrT_pos.le), hr2T_eq]
    have hC2 := (le_div_iff₀' h12T).mp hab.2.1
    have hC1 : (1 + (T : ℝ)) * a - (1 + 2 * (T : ℝ)) * b ≤ 1 := by
      simpa [abs_of_nonneg ha] using hab.2.2.1
    rcases le_or_gt b 0 with hb | hb
    · have hsq_le : (r ^ T) ^ 2 < r ^ T := by nlinarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h12T.le hb,
        show (0 : ℝ) ≤ (1 + (T : ℝ)) * a by positivity]
    · have hC2_pos := mul_pos h12T hb
      have h1 := mul_pos (sub_pos.mpr hrT_lt) (by nlinarith : 0 < 1 - (1 + 2 * (T : ℝ)) * b * r ^ T)
      nlinarith
  refine ⟨by have hmul := (div_le_iff₀' h12T).mp hab.1; rw [div_lt_iff₀' h12T]; nlinarith,
    by have hmul := (le_div_iff₀' h12T).mp hab.2.1; rw [lt_div_iff₀' h12T]; nlinarith,
    hlin, fun t ht hBt ↦ ?_⟩
  change univalenceCurveB α t = b * r ^ (2 * T) at hBt
  have hb_pos : 0 < b := by by_contra hle; linarith [univalenceCurveB_pos hα ht,
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (pow_pos hr0 (2 * T)).le]
  have hlt_b : b * r ^ (2 * T) < b :=
    mul_lt_of_lt_one_right hb_pos (pow_lt_one₀ hr0.le hr1 (by omega : 2 * T ≠ 0))
  obtain ⟨tb, htb, hBtb⟩ := exists_curveB_eq_of_mem_Icc hα (((strictMonoOn_univalenceCurveB
    hα).monotoneOn ⟨le_rfl, by positivity⟩ ht ht.1).trans_lt (hBt ▸ hlt_b)).le
      (hab.2.1.trans_eq (alpha_div_one_add_two_T T).symm)
  have httb : t < tb := by
    by_contra hle
    linarith [(strictMonoOn_univalenceCurveB hα).monotoneOn htb ht (not_lt.mp hle), hBt, hBtb,
      hlt_b]
  have hmul := (div_lt_div_iff₀ (sq_pos_of_pos (univalenceCurveA_pos hα ht)) (sq_pos_of_pos
    (univalenceCurveA_pos hα htb))).mp ((curveB_div_curveA_sq_strictMonoOn hα) ht htb httb)
  rw [hBt, hBtb] at hmul
  have hr_mul : univalenceCurveA α tb * r ^ T < univalenceCurveA α t := by
    have hsq : (univalenceCurveA α tb * r ^ T) ^ 2 < univalenceCurveA α t ^ 2 := by
      rw [mul_pow, ← hr2T_eq]; nlinarith [mul_comm b (r ^ (2 * T)), hmul]
    nlinarith [univalenceCurveA_pos hα ht, univalenceCurveA_pos hα htb]
  have ha_le : a ≤ univalenceCurveA α tb := by
    have := hab.2.2.2 tb htb hBtb; rwa [abs_of_nonneg ha] at this
  rw [abs_of_nonneg (mul_nonneg ha hrT_pos.le)]
  exact (mul_le_mul_of_nonneg_right ha_le hrT_pos.le).trans_lt hr_mul

private lemma deriv_const_mul_sin (c k s : ℝ) : HasDerivAt (fun x ↦ c * Real.sin (k * x))
    (c * k * Real.cos (k * s)) s := (((Real.hasDerivAt_sin (k * s)).comp s
  (by simpa using (hasDerivAt_id s).const_mul k)).const_mul c).congr_deriv (by ring)

private lemma curve_regime2_denom_nonneg {α u : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2))
    (hu : u ∈ Set.Icc (Real.pi / 2) Real.pi) :
    0 ≤ (2 - α) * ((1 + α) * Real.sin ((1 - α) * u) - (1 - α) * Real.sin ((1 + α) * u)) -
      α * ((3 - α) * Real.sin ((1 - α) * u) - (1 - α) * Real.sin ((3 - α) * u)) := by
  let H : ℝ → ℝ := fun s ↦ 2 * Real.sin ((1 - α) * s) - (2 - α) * Real.sin ((1 + α) * s) +
    α * Real.sin ((3 - α) * s)
  rw [show (2 - α) * ((1 + α) * Real.sin ((1 - α) * u) - (1 - α) * Real.sin ((1 + α) * u)) -
      α * ((3 - α) * Real.sin ((1 - α) * u) - (1 - α) * Real.sin ((3 - α) * u)) = (1 - α) * H u
    by dsimp [H]; ring]
  refine mul_nonneg (by linarith [hα.2]) ?_
  rw [← show H (Real.pi / 2) = 0 by
    dsimp [H]; rw [show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
      Real.sin_pi_div_two_sub, show (1 + α) * (Real.pi / 2) = Real.pi * α / 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, show (3 - α) * (Real.pi / 2) = (Real.pi / 2 - Real.pi * α / 2) +
      Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two_sub]; ring]
  refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.pi / 2) Real.pi) (by dsimp [H]; fun_prop)
    (by dsimp [H]; fun_prop) (fun s hs ↦ ?_) ⟨le_rfl, half_le_self Real.pi_pos.le⟩ hu hu.1
  rw [interior_Icc] at hs
  have hc1 := Real.cos_sub s (α * s); rw [show s - α * s = (1 - α) * s by ring] at hc1
  have hc2 := Real.cos_add s (α * s); rw [show s + α * s = (1 + α) * s by ring] at hc2
  have hc3 := Real.cos_sub (2 * s) ((1 - α) * s)
  rw [show 2 * s - (1 - α) * s = (1 + α) * s by ring] at hc3
  have hc4 := Real.cos_add (2 * s) ((1 - α) * s)
  rw [show 2 * s + (1 - α) * s = (3 - α) * s by ring] at hc4
  rw [(((deriv_const_mul_sin 2 (1 - α) s).fun_sub (deriv_const_mul_sin (2 - α) (1 + α) s)).fun_add
      (deriv_const_mul_sin α (3 - α) s)).deriv,
    show 2 * (1 - α) * Real.cos ((1 - α) * s) - (2 - α) * (1 + α) * Real.cos ((1 + α) * s) +
      α * (3 - α) * Real.cos ((3 - α) * s) = 2 * (1 - α) * (Real.cos ((1 - α) * s) -
        Real.cos ((1 + α) * s)) + α * (3 - α) * (Real.cos ((3 - α) * s) -
          Real.cos ((1 + α) * s)) by ring,
    show Real.cos ((1 - α) * s) - Real.cos ((1 + α) * s) = 2 * Real.sin s * Real.sin (α * s) by
      linarith,
    show Real.cos ((3 - α) * s) - Real.cos ((1 + α) * s) = -(2 * Real.sin (2 * s) *
      Real.sin ((1 - α) * s)) by linarith]
  have hs1 : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩
  have hs2 : 0 ≤ Real.sin (α * s) := Real.sin_nonneg_of_mem_Icc
    ⟨by nlinarith [hα.1, hs.1, Real.pi_pos], by nlinarith [hα.1, hα.2, hs.1, hs.2, Real.pi_pos]⟩
  have hs3 : Real.sin (2 * s) ≤ 0 := by
    have hp := Real.sin_nonneg_of_mem_Icc (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
      2 * s - Real.pi ∈ Set.Icc 0 Real.pi)
    rw [Real.sin_sub_pi] at hp; linarith
  have hs4 : 0 ≤ Real.sin ((1 - α) * s) := Real.sin_nonneg_of_mem_Icc
    ⟨by nlinarith [hα.2, hs.1, Real.pi_pos], by nlinarith [hα.1, hα.2, hs.1, hs.2, Real.pi_pos]⟩
  nlinarith [mul_nonneg (show 0 ≤ 2 * (1 - α) by linarith [hα.2]) (mul_nonneg hs1 hs2),
    mul_nonneg (mul_nonneg hα.1.le (by linarith [hα.2] : 0 ≤ 3 - α))
      (mul_nonneg (neg_nonneg.mpr hs3) hs4)]

private lemma sin_pi_alpha_gt_bound {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 3)) :
    2 / (2 - α) * Real.sin (Real.pi * α / 2) + α / (2 - α) < Real.sin (Real.pi * α) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hpi_lt : Real.pi * α / 2 ≤ Real.pi / 6 := by nlinarith [hα.2, Real.pi_pos]
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi * α / 2) := by
    rw [← Real.cos_pi_div_six]; exact Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith [hα.1, Real.pi_pos], hpi_lt.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hpi_lt
  have hsin_ge : 3 / 2 * α ≤ Real.sin (Real.pi * α / 2) := by
    rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · rw [show Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num
    · have hconc := _root_.strictConcaveOn_sin_Icc.2 ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : (0 : ℝ) ≠
          Real.pi / 6) (sub_pos.mpr (by linarith : 3 * α < 1)) (by linarith [hα.1] : 0 < 3 * α)
        (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_six] at hconc
      rw [show 3 * α * (Real.pi / 6) = Real.pi * α / 2 by ring] at hconc; linarith
  have h1 : α < (2 * (2 - α) * Real.cos (Real.pi * α / 2) - 2) * Real.sin (Real.pi * α / 2) := by
    have : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have : (5 / 6 : ℝ) < 2 * (2 - α) * Real.cos (Real.pi * α / 2) - 2 := by nlinarith [hα.2]
    nlinarith [hα.1]
  rw [show Real.sin (Real.pi * α) = 2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) by
      simpa [show 2 * (Real.pi * α / 2) = Real.pi * α by ring] using
        Real.sin_two_mul (Real.pi * α / 2),
    ← sub_pos, show 2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) - (2 / (2 - α) *
      Real.sin (Real.pi * α / 2) + α / (2 - α)) = ((2 * (2 - α) * Real.cos (Real.pi * α / 2) - 2) *
        Real.sin (Real.pi * α / 2) - α) / (2 - α) by field_simp [h2α.ne']; ring]
  exact div_pos (sub_pos.mpr h1) h2α

private lemma kernel_ratio_gt {α a b u : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) (hb_lt : b < α / (2 - α))
    (hlin : (1 / α) * a - ((2 - α) / α) * b < 1)
    (hcurve : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      univalenceCurveB α t = b → a < univalenceCurveA α t) (hu : u ∈ Set.Ioo 0 Real.pi) :
    a * Real.sin u < Real.sin (α * u) + b * Real.sin ((2 - α) * u) := by
  have hα' : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have h2α : 0 < 2 - α := by linarith [hα.2]
  let f : ℝ → ℝ := fun s ↦ (Real.sin (α * s) + b * Real.sin ((2 - α) * s)) / Real.sin s
  have hf_cont : ContinuousOn f (Set.Ioo 0 Real.pi) := ContinuousOn.div (by fun_prop) (by fun_prop)
    fun s hs ↦ (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  have hB_def {s : ℝ} (hs : s ≠ 0) : univalenceCurveB α s = ((1 + α) * Real.sin ((1 - α) * s) -
      (1 - α) * Real.sin ((1 + α) * s)) / ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) *
        Real.sin ((3 - α) * s)) := by simp [univalenceCurveB, hs]
  have hf_deriv (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi) : HasDerivAt f
      ((((1 + α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((1 + α) * s)) -
        b * ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s))) /
          (2 * Real.sin s ^ 2)) s := by
    have hsin_s := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
    have hsum : HasDerivAt (fun x ↦ Real.sin (α * x) + b * Real.sin ((2 - α) * x))
        (1 * α * Real.cos (α * s) + b * (2 - α) * Real.cos ((2 - α) * s)) s :=
      ((deriv_const_mul_sin 1 α s).fun_add (deriv_const_mul_sin b (2 - α) s)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp)
    refine (hsum.fun_div (Real.hasDerivAt_sin s) hsin_s).congr_deriv ?_
    have h1a := Real.sin_add s (α * s); rw [show s + α * s = (1 + α) * s by ring] at h1a
    have h1s := Real.sin_sub s (α * s); rw [show s - α * s = (1 - α) * s by ring] at h1s
    have h2a := Real.sin_add ((2 - α) * s) s; rw [show (2 - α) * s + s = (3 - α) * s by ring] at h2a
    have h2s := Real.sin_sub ((2 - α) * s) s; rw [show (2 - α) * s - s = (1 - α) * s by ring] at h2s
    have htrig1 : 2 * (α * Real.cos (α * s) * Real.sin s - Real.sin (α * s) * Real.cos s) =
        (1 + α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((1 + α) * s) := by
      rw [h1a, h1s]; ring
    have htrig2 : 2 * ((2 - α) * Real.cos ((2 - α) * s) * Real.sin s -
        Real.sin ((2 - α) * s) * Real.cos s) =
        -((3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s)) := by
      rw [h2a, h2s]; ring
    rw [← show 2 * ((1 * α * Real.cos (α * s) + b * (2 - α) * Real.cos ((2 - α) * s)) *
        Real.sin s - (Real.sin (α * s) + b * Real.sin ((2 - α) * s)) * Real.cos s) =
        ((1 + α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((1 + α) * s)) -
          b * ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s)) by
      linear_combination htrig1 + b * htrig2]; field_simp [hsin_s]
  have hlim0 : Tendsto f (𝓝[>] 0) (𝓝 (α + (2 - α) * b)) := by
    have hq : Tendsto (fun s ↦ (α * Real.sinc (α * s) + b * (2 - α) * Real.sinc ((2 - α) * s)) /
        Real.sinc s) (𝓝[>] 0) (𝓝 (α + (2 - α) * b)) := by
      convert (((tendsto_sinc_mul α).const_mul α).add
        ((tendsto_sinc_mul (2 - α)).const_mul (b * (2 - α)))).div (tendsto_sinc_mul 1)
          one_ne_zero using 2 <;> simp [mul_comm]
    refine hq.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s hs; have hs0 := ne_of_gt hs
    rw [Real.sinc_of_ne_zero (mul_ne_zero hα.1.ne' hs0), Real.sinc_of_ne_zero
      (mul_ne_zero h2α.ne' hs0), Real.sinc_of_ne_zero hs0]
    dsimp [f]; field_simp [hs0, hα.1.ne', h2α.ne']
  have h_num_pos (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi) (hbs : s ≤ Real.pi / 2 →
      b < univalenceCurveB α s) : 0 < (((1 + α) * Real.sin ((1 - α) * s) - (1 - α) *
        Real.sin ((1 + α) * s)) - b * ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) *
          Real.sin ((3 - α) * s))) := by
    have hW_pos := curveW_pos hα' ⟨hs.1, hs.2.le⟩
    rcases le_or_gt s (Real.pi / 2) with hs2 | hs2
    · have hlt := hbs hs2; rw [hB_def hs.1.ne', lt_div_iff₀ hW_pos] at hlt; linarith
    · have hge := curve_regime2_denom_nonneg hα ⟨hs2.le, hs.2.le⟩
      have h2αb : b * (2 - α) < α := (lt_div_iff₀ h2α).mp hb_lt; nlinarith
  have h_gt : a < f u := by
    rcases le_or_gt b (univalenceCurveB α 0) with hb0 | hb0
    · have hf_mono : StrictMonoOn f (Set.Ioo 0 Real.pi) := strictMonoOn_of_deriv_pos
          (convex_Ioo 0 Real.pi) hf_cont fun s hs ↦ by
        rw [interior_Ioo] at hs; rw [(hf_deriv s hs).deriv]
        exact div_pos (h_num_pos s hs fun hs2 ↦ hb0.trans_lt ((strictMonoOn_univalenceCurveB hα')
          ⟨le_rfl, by positivity⟩ ⟨hs.1.le, hs2⟩ hs.1)) (mul_pos two_pos (sq_pos_of_pos
            (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)))
      have hu2 : u / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos hu.1, (half_lt_self hu.1).trans hu.2⟩
      have ha_lim : a < α + (2 - α) * b := by
        have hlt1 : (a - (2 - α) * b) / α < 1 := by
          linarith [show (a - (2 - α) * b) / α = (1 / α) * a - ((2 - α) / α) * b by ring]
        rw [div_lt_one hα.1] at hlt1; linarith
      exact lt_trans ha_lim (lt_of_le_of_lt (le_of_tendsto hlim0 (by
        filter_upwards [Ioo_mem_nhdsGT hu2.1] with s hs
        exact (hf_mono ⟨hs.1, hs.2.trans hu2.2⟩ hu2 hs.2).le)) (hf_mono hu2 hu
          (half_lt_self hu.1)))
    · obtain ⟨tb, htb, hBtb⟩ := exists_curveB_eq_of_mem_Icc hα' hb0.le hb_lt.le
      have htb0 : 0 < tb := lt_of_le_of_ne htb.1 fun h0 ↦ by rw [← h0] at hBtb; linarith
      have htb_pi := (lt_of_le_of_ne htb.2 fun h2 ↦ by
        rw [h2, univalenceCurveB_pi_div_two hα'] at hBtb; exact hb_lt.ne hBtb.symm).trans
        (half_lt_self Real.pi_pos)
      have hf_anti : StrictAntiOn f (Set.Ioc 0 tb) := strictAntiOn_of_deriv_neg (convex_Ioc 0 tb)
          (hf_cont.mono (Set.Ioc_subset_Ioo_right htb_pi)) fun s hs ↦ by
        rw [interior_Ioc] at hs; have hs_Ioo : s ∈ Set.Ioo 0 Real.pi := ⟨hs.1, hs.2.trans htb_pi⟩
        rw [(hf_deriv s hs_Ioo).deriv]
        have hBs := (strictMonoOn_univalenceCurveB hα') ⟨hs.1.le, hs.2.le.trans htb.2⟩ htb hs.2
        rw [hBtb, hB_def hs.1.ne', div_lt_iff₀ (curveW_pos hα' ⟨hs.1, hs_Ioo.2.le⟩)] at hBs
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos (sq_pos_of_pos
          (Real.sin_pos_of_pos_of_lt_pi hs.1 hs_Ioo.2)))
      have hf_mono : StrictMonoOn f (Set.Ico tb Real.pi) := strictMonoOn_of_deriv_pos
          (convex_Ico tb Real.pi) (hf_cont.mono (Set.Ico_subset_Ioo_left htb0)) fun s hs ↦ by
        rw [interior_Ico] at hs; have hs0 : 0 < s := htb0.trans hs.1
        rw [(hf_deriv s ⟨hs0, hs.2⟩).deriv]
        exact div_pos (h_num_pos s ⟨hs0, hs.2⟩ fun hs2 ↦ hBtb ▸ (strictMonoOn_univalenceCurveB hα')
          htb ⟨hs0.le, hs2⟩ hs.1) (mul_pos two_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hs0
            hs.2)))
      have hatb : a < f tb := by
        have hid := curveA_mul_sin_sub_curveB_mul_sin hα' ⟨htb0, htb.2⟩; rw [hBtb] at hid
        rw [show f tb = univalenceCurveA α tb by dsimp [f]; rw [div_eq_iff
          (Real.sin_pos_of_pos_of_lt_pi htb0 htb_pi).ne']; linarith]
        exact hcurve tb htb hBtb
      rcases le_or_gt u tb with hutb | hutb <;>
        [exact hatb.trans_le (hf_anti.antitoneOn ⟨hu.1, hutb⟩ ⟨htb0, le_rfl⟩ hutb);
        exact hatb.trans (hf_mono ⟨le_rfl, htb_pi⟩ ⟨hutb.le, hu.2⟩ hutb)]
  exact (lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)).mp h_gt

private lemma trig_kernel_pos_of_mem_interior {T : ℕ} (hT : 1 ≤ T) {a b : ℝ} (ha : 0 ≤ a)
    (hab : (a, b) ∈ univalenceRegionInterior T) {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < Real.sin φ - a * Real.sin (((1 + T : ℕ) : ℝ) * φ) +
        b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ) ∧
      0 < Real.sin φ + a * Real.sin (((1 + T : ℕ) : ℝ) * φ) +
        b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ) := by
  let α : ℝ := 1 / (1 + (T : ℝ)); have hα := alpha_mem_Ioo hT; have hα_Ioc := alpha_mem_Ioc hT
  have half_case : ∀ φ₀ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
      0 < Real.sin φ₀ - a * Real.sin (((1 + T : ℕ) : ℝ) * φ₀) +
          b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ₀) ∧
        0 < Real.sin φ₀ + a * Real.sin (((1 + T : ℕ) : ℝ) * φ₀) +
          b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ₀) := by
    intro φ₀ hφ₀
    have h12T_abs : (1 + 2 * (T : ℝ)) * |b| < 1 := by
      have h1 := (lt_div_iff₀' (by positivity : (0 : ℝ) < 1 + 2 * T)).mp hab.2.1
      have h2 := (div_lt_iff₀' (by positivity : (0 : ℝ) < 1 + 2 * T)).mp hab.1
      rcases le_or_gt 0 b with hb | hb <;> [rw [abs_of_nonneg hb]; rw [abs_of_neg hb]] <;> linarith
    rcases le_or_gt φ₀ (Real.pi / (1 + (T : ℝ))) with hφ_le | hφ_gt
    · let u : ℝ := (1 + (T : ℝ)) * φ₀; have hu_pos : 0 < u := mul_pos (by positivity) hφ₀.1
      have hu_le : u ≤ Real.pi := (le_div_iff₀' (by positivity : (0 : ℝ) < 1 + T)).mp hφ_le
      have hsin_u : 0 ≤ Real.sin (((1 + T : ℕ) : ℝ) * φ₀) := by
        push_cast; exact Real.sin_nonneg_of_mem_Icc ⟨hu_pos.le, hu_le⟩
      have hK_minus : 0 < Real.sin φ₀ - a * Real.sin (((1 + T : ℕ) : ℝ) * φ₀) +
          b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ₀) := by
        rcases eq_or_lt_of_le hu_le with hu_pi | hu_lt
        · have hle : |b| * |Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ₀)| ≤
              ((1 + 2 * (T : ℝ)) * |b|) * Real.sin φ₀ := by
            have h1 := mul_le_mul_of_nonneg_left (abs_sin_nat_mul_le (1 + 2 * T)
              ⟨hφ₀.1.le, hφ₀.2.trans (half_le_self Real.pi_pos.le)⟩) (abs_nonneg b)
            rw [show (((1 + 2 * T : ℕ) : ℝ) * Real.sin φ₀) = (1 + 2 * (T : ℝ)) * Real.sin φ₀ by
              push_cast; ring] at h1
            linarith
          have hterm : |b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ₀)| < Real.sin φ₀ := by
            rw [abs_mul]; exact hle.trans_lt (mul_lt_of_lt_one_left (Real.sin_pos_of_pos_of_lt_pi
              hφ₀.1 (hφ₀.2.trans_lt (half_lt_self Real.pi_pos))) h12T_abs)
          rw [show (((1 + T : ℕ) : ℝ) * φ₀) = u by push_cast; rfl, hu_pi, Real.sin_pi, mul_zero,
            sub_zero]; linarith [(abs_lt.mp hterm).1]
        · have hlin' : (1 / α) * a - ((2 - α) / α) * b < 1 := by
            have h := hab.2.2.1; change (1 + (T : ℝ)) * |a| - (1 + 2 * (T : ℝ)) * b < 1 at h
            rw [abs_of_nonneg ha, show (1 : ℝ) + T = 1 / α from (one_div_one_div _).symm,
              one_add_two_T_eq_alpha T] at h; exact h
          have hkr := kernel_ratio_gt hα_Ioc (hab.2.1.trans_eq (alpha_div_one_add_two_T T).symm)
            hlin' (fun t ht hBt ↦ by simpa [abs_of_nonneg ha] using hab.2.2.2 t ht hBt)
            ⟨hu_pos, hu_lt⟩
          rw [← show φ₀ = α * u by dsimp [u, α]; field_simp [show (1 : ℝ) + T ≠ 0 by positivity],
            ← show (((1 + 2 * T : ℕ) : ℝ) * φ₀) = (2 - α) * u by
              push_cast; rw [one_add_two_T_eq_alpha T]; dsimp [u, α]
              field_simp [hα.1.ne', show (1 : ℝ) + T ≠ 0 by positivity],
            ← show (((1 + T : ℕ) : ℝ) * φ₀) = u by push_cast; rfl] at *
          linarith
      exact ⟨hK_minus, by linarith [mul_nonneg ha hsin_u]⟩
    · have hT2 : 2 ≤ T := Nat.le_of_not_lt fun hlt ↦ by
        rw [show T = 1 by omega] at hφ_gt; norm_num at hφ_gt; linarith [hφ₀.2]
      have hα_third : α ∈ Set.Ioc 0 (1 / 3) :=
        ⟨hα.1, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 1 + T))⟩
      have ha_lt_A : a < univalenceCurveA α (Real.pi / 2) := by
        have hb_lt := hab.2.1.trans_eq (alpha_div_one_add_two_T T).symm
        rcases lt_or_ge b (univalenceCurveB α 0) with hb0 | hb0
        · have hlin := hab.2.2.1; change (1 + (T : ℝ)) * |a| - (1 + 2 * (T : ℝ)) * b < 1 at hlin
          rw [abs_of_nonneg ha, show (1 : ℝ) + T = 1 / α from (one_div_one_div _).symm,
            one_add_two_T_eq_alpha T] at hlin
          have h2 : a < α + (2 - α) * b := by
            have hlt1 : (a - (2 - α) * b) / α < 1 := by
              have h_eq : (a - (2 - α) * b) / α = (1 / α) * a - ((2 - α) / α) * b := by ring
              dsimp only [α] at hlin ⊢; linarith
            rw [div_lt_one hα.1] at hlt1; linarith
          have h3 : α + (2 - α) * univalenceCurveB α 0 = univalenceCurveA α 0 := by
            rw [univalenceCurveB_zero, univalenceCurveA_zero]
            field_simp [show (2 : ℝ) - α ≠ 0 by linarith [hα.2]]; ring
          exact (by nlinarith [show (0 : ℝ) < 2 - α by linarith [hα.2]] :
            a < univalenceCurveA α 0).trans ((strictMonoOn_univalenceCurveA hα)
              ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity))
        · obtain ⟨tb, htb, hBtb⟩ := exists_curveB_eq_of_mem_Icc hα hb0 hb_lt.le
          have h1 := hab.2.2.2 tb htb (by change univalenceCurveB α tb = b; exact hBtb)
          rw [abs_of_nonneg ha] at h1
          exact h1.trans ((strictMonoOn_univalenceCurveA hα) htb ⟨by positivity, le_rfl⟩
            (lt_of_le_of_ne htb.2 fun heq ↦ by
              rw [heq, univalenceCurveB_pi_div_two hα] at hBtb; exact hb_lt.ne hBtb.symm))
      rw [univalenceCurveA_pi_div_two hα] at ha_lt_A
      have hb_lt_bd : |b| < α / (2 - α) := by
        have hlo : -1 / (1 + 2 * (T : ℝ)) < b := hab.1
        rw [neg_div] at hlo; rw [alpha_div_one_add_two_T T, abs_lt]; exact ⟨hlo, hab.2.1⟩
      have hsin_φ₀_ge : Real.sin (Real.pi * α) ≤ Real.sin φ₀ := Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα_Ioc.2, Real.pi_pos]⟩
        ⟨by linarith [hφ₀.1, Real.pi_pos], hφ₀.2⟩
        (by dsimp [α]; rw [mul_one_div]; exact hφ_gt.le)
      have hab_sum : a + |b| < Real.sin φ₀ := by linarith [sin_pi_alpha_gt_bound hα_third]
      have hsin1 : |a * Real.sin (((1 + T : ℕ) : ℝ) * φ₀)| ≤ a := by
        simpa [abs_mul, abs_of_nonneg ha] using mul_le_of_le_one_right ha (Real.abs_sin_le_one _)
      have hsin2 : |b * Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ₀)| ≤ |b| := by
        simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one _)
      exact ⟨by linarith [(abs_le.mp hsin1).2, (abs_le.mp hsin2).1],
        by linarith [(abs_le.mp hsin1).1, (abs_le.mp hsin2).1]⟩
  rcases le_or_gt φ (Real.pi / 2) with hle | hgt
  · exact half_case φ ⟨hφ.1, hle⟩
  · let ψ : ℝ := Real.pi - φ; have ⟨hK1, hK2⟩ := half_case ψ ⟨sub_pos.mpr hφ.2, by linarith⟩
    have hsin0 : Real.sin φ = Real.sin ψ := by dsimp [ψ]; rw [Real.sin_pi_sub]
    have hsin2 : Real.sin (((1 + 2 * T : ℕ) : ℝ) * φ) = Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ) := by
      rw [show (((1 + 2 * T : ℕ) : ℝ) * φ) = (Real.pi - (((1 + 2 * T : ℕ) : ℝ) * ψ)) +
        (T : ℕ) * (2 * Real.pi) by dsimp [ψ]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
    rcases Nat.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hsin0, hsin2, show Real.sin (((1 + T : ℕ) : ℝ) * φ) =
          Real.sin (((1 + T : ℕ) : ℝ) * ψ) by rw [show (((1 + T : ℕ) : ℝ) * φ) =
            (Real.pi - (((1 + T : ℕ) : ℝ) * ψ)) + k * (2 * Real.pi) by
              dsimp [ψ]; subst hk; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]]
      exact ⟨hK1, hK2⟩
    · rw [hsin0, hsin2, show Real.sin (((1 + T : ℕ) : ℝ) * φ) =
          -Real.sin (((1 + T : ℕ) : ℝ) * ψ) by rw [show (((1 + T : ℕ) : ℝ) * φ) =
            -(((1 + T : ℕ) : ℝ) * ψ) + (k + 1 : ℕ) * (2 * Real.pi) by
              dsimp [ψ]; subst hk; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]]
      exact ⟨by linarith, by linarith⟩

private lemma no_equal_norm_collision {T : ℕ} (hT : 1 ≤ T) {a b r θ ψ : ℝ} (ha : 0 ≤ a)
    (hab : (a, b) ∈ univalenceRegion T) (hr0 : 0 < r) (hr1 : r < 1)
    (hψ : ψ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    let F : ℂ → ℂ := fun z ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)
    F ((r : ℂ) * Complex.exp (((θ + ψ : ℝ) : ℂ) * Complex.I)) ≠
      F ((r : ℂ) * Complex.exp (((θ - ψ : ℝ) : ℂ) * Complex.I)) := by
  intro F heq
  obtain ⟨hK_minus, hK_plus⟩ := trig_kernel_pos_of_mem_interior hT
    (mul_nonneg ha (pow_nonneg hr0.le _)) (scaled_mem_univalenceRegionInterior hT ha hab hr0 hr1) hψ
  let ω : ℂ := Complex.exp (((T : ℝ) * θ : ℝ) * Complex.I)
  have hω_sq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (Complex.norm_exp_ofReal_mul_I ((T : ℝ) * θ))
    rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h
  let z₁ : ℂ := (r : ℂ) * Complex.exp (((θ + ψ : ℝ) : ℂ) * Complex.I)
  let z₂ : ℂ := (r : ℂ) * Complex.exp (((θ - ψ : ℝ) : ℂ) * Complex.I)
  have hdiff_exp (k : ℕ) (hk : 1 ≤ k) : z₁ ^ k - z₂ ^ k =
      (2 * Complex.I * (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * ((r : ℂ) ^ (k - 1) *
        Complex.exp (((k - 1 : ℕ) * θ : ℝ) * Complex.I) * (Real.sin ((k : ℝ) * ψ) : ℂ)) := by
    have hk_c : (k : ℂ) = 1 + ((k - 1 : ℕ) : ℂ) := by exact_mod_cast (by omega : k = 1 + (k - 1))
    have harg (s : ℝ) : (k : ℂ) * (((θ + s : ℝ) : ℂ) * Complex.I) = ((θ : ℂ) * Complex.I +
        (((k - 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) + (((k : ℝ) * s : ℝ) : ℂ) * Complex.I := by
      calc (k : ℂ) * (((θ + s : ℝ) : ℂ) * Complex.I) = (1 + ((k - 1 : ℕ) : ℂ)) * (θ : ℂ) *
          Complex.I + (((k : ℝ) * s : ℝ) : ℂ) * Complex.I := by rw [← hk_c]; push_cast; ring
        _ = _ := by push_cast; ring
    dsimp [z₁, z₂]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, harg ψ,
      show (k : ℂ) * (((θ - ψ : ℝ) : ℂ) * Complex.I) = ((θ : ℂ) * Complex.I +
        (((k - 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) + (((-((k : ℝ) * ψ) : ℝ) : ℂ) * Complex.I)
        by simpa [sub_eq_add_neg, neg_mul] using harg (-ψ),
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, ← mul_sub, ← mul_sub,
      show Complex.exp (((k : ℝ) * ψ : ℝ) * Complex.I) - Complex.exp (((-((k : ℝ) * ψ) : ℝ) :
        ℂ) * Complex.I) = 2 * Complex.I * Real.sin ((k : ℝ) * ψ) by
          rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring,
      show (r : ℂ) ^ k = (r : ℂ) * (r : ℂ) ^ (k - 1) by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]]
    ring
  have hd : (z₁ ^ 1 - z₂ ^ 1) + (a : ℂ) * (z₁ ^ (1 + T) - z₂ ^ (1 + T)) +
      (b : ℂ) * (z₁ ^ (1 + 2 * T) - z₂ ^ (1 + 2 * T)) = 0 := by
    rw [pow_one, pow_one]; linear_combination (sub_eq_zero.mpr heq)
  rw [hdiff_exp 1 le_rfl, hdiff_exp (1 + T) (by omega), hdiff_exp (1 + 2 * T) (by omega)] at hd
  simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, Nat.cast_one, one_mul, mul_one, Nat.add_sub_cancel_left] at hd
  have hω2 : Complex.exp (((2 * T : ℕ) * θ : ℝ) * Complex.I) = ω ^ 2 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hfactor : (2 * Complex.I * (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (((Real.sin ψ : ℝ) : ℂ) + (((a * r ^ T * Real.sin (((1 + T : ℕ) : ℝ) * ψ) : ℝ) : ℂ)) * ω +
        (((b * r ^ (2 * T) * Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ) : ℝ) : ℂ)) * ω ^ 2) = 0 := by
    rw [show Complex.exp (((T : ℕ) * θ : ℝ) * Complex.I) = ω from rfl, hω2] at hd
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]; linear_combination hd
  have hvan := (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hr0.ne')) (Complex.exp_ne_zero _))
  have him := congrArg Complex.im hvan; have hre := congrArg Complex.re hvan
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero, sq, Complex.zero_im, Complex.zero_re]
    at him hre
  rcases mul_eq_zero.mp (by linarith : ω.im * (a * r ^ T * Real.sin (((1 + T : ℕ) : ℝ) * ψ) +
      2 * ω.re * (b * r ^ (2 * T) * Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ))) = 0) with hω_im0 | hlin
  · rcases mul_self_eq_one_iff.mp (by rw [sq] at hω_sq; nlinarith : ω.re * ω.re = 1) with
      hω1 | hω1 <;> [rw [hω1, hω_im0] at hre; rw [hω1, hω_im0] at hre] <;> linarith
  · have hsub_eq : a * r ^ T * Real.sin (((1 + T : ℕ) : ℝ) * ψ) =
        -(2 * ω.re * (b * r ^ (2 * T) * Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ))) := by linarith
    have hsin_eq : Real.sin ψ - b * r ^ (2 * T) * Real.sin (((1 + 2 * T : ℕ) : ℝ) * ψ) = 0 := by
      rw [sq] at hω_sq; rw [hsub_eq] at hre; nlinarith [hω_sq]
    linarith [(abs_lt.mp (abs_mul_pow_sin_lt ⟨hψ.1.le, hψ.2.le⟩ (Real.sin_pos_of_pos_of_lt_pi
      hψ.1 hψ.2) (pow_nonneg hr0.le (2 * T)) (pow_lt_one₀ hr0.le hr1 (by omega))
      (abs_mul_le_one_of_bounds hab.1 hab.2.1))).2]

private lemma dieudonne_injOn_ball {T : ℕ} (hT : 1 ≤ T) (a b : ℝ)
    (hderiv : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) +
      (b : ℂ) * z ^ (1 + 2 * T)) w ≠ 0)
    (hcoll : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, ∀ ψ ∈ Set.Ioo (0 : ℝ) Real.pi,
      let F : ℂ → ℂ := fun z ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)
      F ((r : ℂ) * Complex.exp (((θ + ψ : ℝ) : ℂ) * Complex.I)) ≠
        F ((r : ℂ) * Complex.exp (((θ - ψ : ℝ) : ℂ) * Complex.I))) :
    Set.InjOn (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T))
      (Metric.ball (0 : ℂ) 1) := by
  let F : ℂ → ℂ := fun z ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)
  have main : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
      ‖z₁‖ ≤ ‖z₂‖ → F z₁ = F z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hnorm hFz; by_contra hne
    have hz₂0 : z₂ ≠ 0 := fun h0 ↦ hne (by subst h0; rwa [norm_zero, norm_le_zero_iff] at hnorm)
    let P : ℕ → ℂ → ℂ := fun m ζ ↦ ∑ j ∈ Finset.range m, ζ ^ j
    have hgs (m : ℕ) (ζ : ℂ) : (ζ - 1) * P m ζ = ζ ^ m - 1 := by
      dsimp [P]; rw [mul_comm, geom_sum_mul]
    let G : ℂ → ℂ → ℂ := fun w ζ ↦ 1 + (a : ℂ) * P (1 + T) ζ * w ^ T +
      (b : ℂ) * P (1 + 2 * T) ζ * w ^ (2 * T)
    have hG_eq (w ζ : ℂ) : F (ζ * w) - F w = (ζ - 1) * w * G w ζ := by
      have hs1 : (ζ - 1) * P (1 + T) ζ = ζ * ζ ^ T - 1 := by
        simpa [pow_add, pow_one] using hgs (1 + T) ζ
      have hs2 : (ζ - 1) * P (1 + 2 * T) ζ = ζ * ζ ^ (2 * T) - 1 := by
        simpa [pow_add, pow_one] using hgs (1 + 2 * T) ζ
      dsimp [F, G]; rw [mul_pow, mul_pow, pow_add w 1 T, pow_add w 1 (2 * T), pow_add ζ 1 T,
        pow_add ζ 1 (2 * T), pow_one]
      linear_combination -((a : ℂ) * (w * w ^ T) * hs1 + (b : ℂ) * (w * w ^ (2 * T)) * hs2)
    let ζ₀ : ℂ := z₁ / z₂
    have hG_z₂ : G z₂ ζ₀ = 0 := (mul_eq_zero.mp (by
      rw [← hG_eq]; dsimp [ζ₀]; rw [div_mul_cancel₀ z₁ hz₂0, hFz, sub_self])).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr fun h1 ↦ hne (by
          dsimp [ζ₀] at h1; rw [← div_mul_cancel₀ z₁ hz₂0, h1, one_mul])) hz₂0)
    let S : Set ℝ := Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∩
      {p : ℝ × ℂ | G ((p.1 : ℂ) * z₂) p.2 = 0})
    have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨⟨r', z'⟩, ⟨⟨hr', _⟩, _⟩, rfl⟩; exact hr'.1⟩
    have hζ₀_mem : ζ₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div]; exact div_le_one_of_le₀ hnorm (norm_nonneg z₂)
    obtain ⟨⟨rs, ζs⟩, ⟨⟨hrs_mem, hζs_mem⟩, hG_star⟩, hr_eq⟩ := (((isCompact_Icc.prod
      (isCompact_closedBall (0 : ℂ) 1)).inter_right (isClosed_eq (by dsimp [G, P]; fun_prop)
        continuous_const)).image continuous_fst).isClosed.csInf_mem ⟨1, ⟨(1, ζ₀), ⟨⟨⟨zero_le_one,
          le_rfl⟩, hζ₀_mem⟩, by simpa using hG_z₂⟩, rfl⟩⟩ hS_bdd
    change rs = sInf S at hr_eq
    have hrs_pos : 0 < rs := lt_of_le_of_ne hrs_mem.1 fun h0 ↦ by
      have hG0 := hG_star; rw [← h0] at hG0
      simp [G, zero_pow (by omega : T ≠ 0), zero_pow (by omega : 2 * T ≠ 0)] at hG0
    let ws : ℂ := (rs : ℂ) * z₂
    have hws_mem : ws ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrs_pos]
      exact (mul_le_mul_of_nonneg_right hrs_mem.2 (norm_nonneg z₂)).trans_lt
        (by rw [one_mul]; exact mem_ball_zero_iff.mp hz₂)
    have hζs_sph : ζs ∈ Metric.sphere (0 : ℂ) 1 := by
      by_contra hnot
      let rn : ℕ → ℝ := fun n ↦ rs * (1 - 1 / ((n : ℝ) + 2))
      let Fn : ℕ → ℂ → ℂ := fun n ζ ↦ G ((rn n : ℂ) * z₂) ζ
      have hrn_mem (n : ℕ) : rn n ∈ Set.Ioo 0 rs := ⟨mul_pos hrs_pos (sub_pos.mpr ((div_lt_one
        (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))), mul_lt_of_lt_one_right
        hrs_pos (sub_lt_self _ (by positivity))⟩
      have hrn_lim : Tendsto rn atTop (𝓝 rs) := by
        simpa [rn] using (tendsto_const_nhds (x := rs)).mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) :
          Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)))
      have hconv_unif : TendstoUniformlyOn Fn (G ws) atTop (Metric.ball (0 : ℂ) 1) := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        have hpow_lim (m : ℕ) : Tendsto (fun n : ℕ ↦ ((rn n : ℂ) * z₂) ^ m) atTop (𝓝 (ws ^ m)) :=
          ((continuous_pow m).continuousAt.tendsto).comp
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrn_lim).mul tendsto_const_nhds)
        let M : ℝ := (|a| * (1 + (T : ℝ)) + |b| * (1 + 2 * (T : ℝ))) + 1
        have hM : 0 < M := by positivity
        have hbd (c : ℝ) (k : ℕ) (ζ X : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (hX : dist X 0 < ε /
            (2 * M)) : ‖(c : ℂ) * P k ζ * X‖ ≤ |c| * (k : ℝ) * (ε / (2 * M)) := by
          have hP : ‖P k ζ‖ ≤ (k : ℝ) := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
            simpa [norm_pow] using (pow_le_one₀ (norm_nonneg ζ)
              (mem_ball_zero_iff.mp hζ).le : ‖ζ‖ ^ j ≤ 1)).trans (by simp))
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul
            (mul_le_mul_of_nonneg_left hP (abs_nonneg c)) (by simpa [dist_zero_right] using hX.le)
            (norm_nonneg _) (by positivity)
        filter_upwards [(Metric.tendsto_nhds.mp (hpow_lim T)) (ε / (2 * M)) (by positivity),
          (Metric.tendsto_nhds.mp (hpow_lim (2 * T))) (ε / (2 * M)) (by positivity)]
          with n hnT hn2T ζ hζ
        rw [dist_eq_norm, show G ws ζ - Fn n ζ = (a : ℂ) * P (1 + T) ζ * (ws ^ T - ((rn n : ℂ) *
          z₂) ^ T) + (b : ℂ) * P (1 + 2 * T) ζ * (ws ^ (2 * T) - ((rn n : ℂ) * z₂) ^ (2 * T)) by
            dsimp [Fn, G]; ring]
        calc ‖_‖ ≤ _ := norm_add_le _ _
          _ ≤ (|a| * (1 + (T : ℝ)) + |b| * (1 + 2 * (T : ℝ))) * (ε / (2 * M)) := by
            rw [add_mul]; exact add_le_add
              (by simpa using hbd a (1 + T) ζ _ hζ (by simpa [dist_eq_norm, norm_sub_rev] using
                hnT))
              (by simpa using hbd b (1 + 2 * T) ζ _ hζ (by simpa [dist_eq_norm, norm_sub_rev] using
                hn2T))
          _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ < ε := by
            rw [show M * (ε / (2 * M)) = ε / 2 by field_simp [hM.ne']]; exact half_lt_self hε
      have hnc : ¬ ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ws ζ = 0 := fun hall ↦ by
        have hd_term (k : ℕ) (hk : 2 ≤ k) (c : ℂ) : HasDerivAt (fun ζ ↦ c * (ζ ^ k - 1)) 0 0 := by
          convert ((hasDerivAt_pow k (0 : ℂ)).sub_const 1).const_mul c using 1
          simp [zero_pow (by omega : k - 1 ≠ 0)]
        have hd1 : HasDerivAt (fun ζ : ℂ ↦ (ζ - 1) * G ws ζ) 1 0 := by
          rw [show (fun ζ : ℂ ↦ (ζ - 1) * G ws ζ) = fun ζ : ℂ ↦ (ζ - 1) + (a : ℂ) * ws ^ T *
            (ζ ^ (1 + T) - 1) + (b : ℂ) * ws ^ (2 * T) * (ζ ^ (1 + 2 * T) - 1) from funext fun ζ ↦
              by dsimp [G]; linear_combination (a : ℂ) * ws ^ T * hgs (1 + T) ζ + (b : ℂ) *
                ws ^ (2 * T) * hgs (1 + 2 * T) ζ]
          simpa using (((hasDerivAt_id (0 : ℂ)).sub_const 1).fun_add (hd_term (1 + T) (by omega)
            ((a : ℂ) * ws ^ T))).fun_add (hd_term (1 + 2 * T) (by omega) ((b : ℂ) * ws ^ (2 * T)))
        have hev : (fun ζ : ℂ ↦ (ζ - 1) * G ws ζ) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)] with ζ hζ
          rw [hall ζ hζ, mul_zero]
        exact one_ne_zero (hd1.deriv.symm.trans (by rw [hev.deriv_eq, deriv_const]))
      obtain ⟨n, ζ, hζ_mem, hFn_zero⟩ := (TauCeti.hurwitz_eventually_exists_eq_zero
        Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (Eventually.of_forall fun n ↦ by
          dsimp [Fn, G, P]; fun_prop) (TendstoUniformlyOn.tendstoLocallyUniformlyOn hconv_unif) (by
            rw [mem_ball_zero_iff]; exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hζs_mem) (by
              simpa [Metric.mem_sphere, dist_zero_right] using hnot)) hG_star hnc one_pos).exists
      linarith [(hrn_mem n).2, hr_eq ▸ csInf_le hS_bdd ⟨(rn n, ζ), ⟨⟨⟨(hrn_mem n).1.le,
        (hrn_mem n).2.le.trans hrs_mem.2⟩, Metric.ball_subset_closedBall hζ_mem.1⟩, hFn_zero⟩, rfl⟩]
    by_cases hζ_one : ζs = 1
    · have hG1 : G ws 1 = deriv F ws := by
        dsimp [G, P]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [deriv_trinomial_apply, show ws ^ (2 * T) = (ws ^ T) ^ 2 by rw [mul_comm, pow_mul]]
        push_cast; ring
      rw [hζ_one] at hG_star; exact hderiv ws hws_mem (hG1.symm.trans hG_star)
    · have hζs_norm : ‖ζs‖ = 1 := mem_sphere_zero_iff_norm.mp hζs_sph
      have hFw : F (ζs * ws) = F ws := by rw [← sub_eq_zero, hG_eq, hG_star, mul_zero]
      let r₀ : ℝ := ‖ws‖
      have polar_kill (η u v : ℂ) (hη : ‖η‖ = 1) (harg : 0 < Complex.arg η) (hv : ‖v‖ = r₀)
          (hu : u = η * v) (hFuv : F u = F v) : False := by
        let ψ : ℝ := Complex.arg η / 2; let θ : ℝ := Complex.arg v + ψ
        have h1 : Complex.exp ((2 * ψ : ℂ) * Complex.I) = η := by
          rw [show (2 * ψ : ℂ) * Complex.I = ((Complex.arg η : ℝ) : ℂ) * Complex.I by
            dsimp [ψ]; push_cast; ring]; simpa [hη] using Complex.norm_mul_exp_arg_mul_I η
        have h2 : (r₀ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I) = v := by
          rw [← hv]; exact Complex.norm_mul_exp_arg_mul_I v
        exact hcoll r₀ ⟨norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrs_pos.ne')
            hz₂0), mem_ball_zero_iff.mp hws_mem⟩ θ ψ
          ⟨half_pos harg, by dsimp [ψ]; linarith [Complex.arg_le_pi η, Real.pi_pos]⟩
          (by
            rw [← show u = (r₀ : ℂ) * Complex.exp (((θ + ψ : ℝ) : ℂ) * Complex.I) by
                rw [hu, ← h1, ← h2, mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [θ]
                push_cast; ring,
              ← show v = (r₀ : ℂ) * Complex.exp (((θ - ψ : ℝ) : ℂ) * Complex.I) by
                rw [← h2]; congr 2; dsimp [θ]; push_cast; ring]
            exact hFuv)
      rcases lt_or_gt_of_ne (fun (h0 : Complex.arg ζs = 0) ↦ hζ_one (by simpa [hζs_norm, h0] using
          (Complex.norm_mul_exp_arg_mul_I ζs).symm)) with harg_neg | harg_pos
      · exact polar_kill ζs⁻¹ ws (ζs * ws) (by simp [hζs_norm]) (by rw [Complex.arg_inv]; split_ifs
          <;> linarith [Real.pi_pos]) (by simp [hζs_norm, r₀]) (by rw [← mul_assoc, inv_mul_cancel₀
            (fun h0 ↦ by simp [h0] at hζs_norm), one_mul]) hFw.symm
      · exact polar_kill ζs (ζs * ws) ws hζs_norm harg_pos rfl rfl hFw
  exact fun z₁ hz₁ z₂ hz₂ hFz ↦ by
    rcases le_total ‖z₁‖ ‖z₂‖ with h | h <;>
      [exact main z₁ hz₁ z₂ hz₂ h hFz; exact (main z₂ hz₂ z₁ hz₁ h hFz.symm).symm]

/-- Sufficiency: if `(a, b) ∈ univalenceRegion T` (`1 ≤ T`), then `z + a z^{1+T} + b z^{1+2T}` is
normalized schlicht on the open unit disc. -/
theorem isSchlicht_trinomial_of_mem_univalenceRegion {T : ℕ} (hT : 1 ≤ T) (a b : ℝ)
    (hab : (a, b) ∈ univalenceRegion T) : Complex.IsSchlicht (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 +
      T) + (b : ℂ) * z ^ (1 + 2 * T)) := by
  have h_nonneg (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (hab₀ : (a₀, b) ∈ univalenceRegion T) : Complex.IsSchlicht
      (fun z : ℂ ↦ z + (a₀ : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)) :=
    Complex.isSchlicht_iff.mpr ⟨by fun_prop, dieudonne_injOn_ball hT a₀ b (fun w hw ↦
      deriv_trinomial_ne_zero_of_mem_univalenceRegion hT hab₀ hw) (fun r hr θ ψ hψ ↦
        no_equal_norm_collision hT ha₀ hab₀ hr.1 hr.2 hψ), by simp,
      by rw [deriv_trinomial_apply, zero_pow (by omega), zero_pow (by omega)]; simp⟩
  rcases le_or_gt 0 a with ha | ha <;> [exact h_nonneg a ha hab; exact
    (isSchlicht_trinomial_neg_a_iff hT a b).mp (h_nonneg (-a) (by linarith)
      ((univalenceRegion_neg_fst T a b).mpr hab))]

/-- Exact characterization of `U_T` for `z + a z^{1+T} + b z^{1+2T}` (`1 ≤ T`). -/
theorem isSchlicht_trinomial_iff_mem_univalenceRegion {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) :
    Complex.IsSchlicht (fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)) ↔
      (a, b) ∈ univalenceRegion T := ⟨mem_univalenceRegion_of_isSchlicht_trinomial hT a b,
  isSchlicht_trinomial_of_mem_univalenceRegion hT a b⟩

end Papers.arxiv_2206_01697
