module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, S. Esmaeili, A. Ebadian,
   "Essential norm of composition operators Harmonic Bloch spaces", arXiv:2202.04326,
   https://arxiv.org/abs/2202.04326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_04326.Defs
public import PaperLib.Analysis.Complex.HarmonicBloch.CesaroApproximation
public import PaperLib.Analysis.Complex.HarmonicBloch.RadialDilation

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cesàro Radial Operators and Approximation Lemmas on Harmonic Bloch Spaces

Radial dilations `K_r`, 1-indexed Cesàro averages `L_n = (1 / n) ∑_{k = 1}^n K_{r_k}`, guarded
unit-ball supremum functionals, and Lemmas 2.3–2.5 of arXiv:2202.04326v1 (`main.tex:227–353`) on
`HarmonicBlochSpace α` (`HB(α)`) and `LittleHarmonicBlochSpace α` (`HB₀(α)`), proved under
standard Lean axioms.

## Main declarations

* `radialDilationOp`, `littleRadialDilationOp`, `cesaroDilationOp`, `littleCesaroDilationOp`:
  compact radial dilations `K_r` and 1-indexed Cesàro averages `L_n` on `HB(α)` and `HB₀(α)`.
* `wirtingerDiffBallSup`, `littleWirtingerDiffBallSup`, `valDiffBallSup`, `littleValDiffBallSup`,
  `valDiffDiscSup`, `littleValDiffDiscSup`, `logTailDiffSup`, `littleLogTailDiffSup`:
  guarded unit-ball supremum functionals for `I - L_n`.
* `exists_cesaroDilationOp_lt_one`, `exists_cesaroDilationOp_one`,
  `exists_cesaroDilationOp_gt_one`, `exists_cesaroDilationOp_pos`:
  Lemmas 2.3, 2.4 (, exact logarithmic tail limit `1 / 2 ≤ 1`),
  2.5, and unified `α > 0` Cesàro approximation.

## Source correspondence

* Radial dilations and Cesàro averages (`main.tex:227, 230`): `radialDilationOp`,
  `littleRadialDilationOp`, `cesaroDilationOp`, `littleCesaroDilationOp`.
* Lemma 2.3 (, `main.tex:229–296`): `exists_cesaroDilationOp_lt_one`.
* Lemma 2.4 (, `main.tex:299–310`): `exists_cesaroDilationOp_one`,
  `exists_cesaroDilationOp_one_tail_le_one`.
* Lemma 2.5 (, `main.tex:312–353`): `exists_cesaroDilationOp_gt_one`,
  `exists_cesaroDilationOp_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04326

open Complex Complex.HarmonicBlochSpace Metric Set Filter Topology

private lemma limsup_nat_add_one (u : ℕ → ℝ) :
    Filter.limsup (fun m : ℕ ↦ u (m + 1)) atTop = Filter.limsup u atTop := by
  change Filter.limsSup (Filter.map (u ∘ fun m : ℕ ↦ m + 1) atTop) =
    Filter.limsSup (Filter.map u atTop)
  rw [← Filter.map_map, Filter.map_add_atTop_eq_nat 1]

private lemma nestedSup_nonneg {E : Type*} [SeminormedAddCommGroup E] {Φ : E → ℂ → ℝ} {S : Set ℂ}
    (hΦ : ∀ f : E, ‖f‖ ≤ 1 → ∀ z ∈ S, 0 ≤ Φ f z) :
    0 ≤ sSup ((fun f : E ↦ sSup (Φ f '' S)) '' {f : E | ‖f‖ ≤ 1}) :=
  Real.sSup_nonneg fun _ ⟨f, hf, hfeq⟩ ↦
    hfeq ▸ Real.sSup_nonneg fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ hΦ f hf z hz

private lemma nestedSup_le {E : Type*} [SeminormedAddCommGroup E] {Φ : E → ℂ → ℝ} {S : Set ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ f : E, ‖f‖ ≤ 1 → ∀ z ∈ S, Φ f z ≤ c) :
    sSup ((fun f : E ↦ sSup (Φ f '' S)) '' {f : E | ‖f‖ ≤ 1}) ≤ c :=
  Real.sSup_le (fun _ ⟨f, hf, hfeq⟩ ↦
    hfeq ▸ Real.sSup_le (fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ h f hf z hz) hc) hc

private lemma bddAbove_nestedSup {E : Type*} [SeminormedAddCommGroup E] {Φ : E → ℂ → ℝ}
    {S : Set ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ f : E, ‖f‖ ≤ 1 → ∀ z ∈ S, Φ f z ≤ B) :
    BddAbove ((fun f : E ↦ sSup (Φ f '' S)) '' {f : E | ‖f‖ ≤ 1}) :=
  ⟨B, fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ Real.sSup_le (fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ h f hf z hz) hB⟩

private lemma le_nestedSup {E : Type*} [SeminormedAddCommGroup E] {Φ : E → ℂ → ℝ} {S : Set ℂ}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ f : E, ‖f‖ ≤ 1 → ∀ z ∈ S, Φ f z ≤ B) {f : E} (hf : ‖f‖ ≤ 1)
    {z : ℂ} (hz : z ∈ S) :
    Φ f z ≤ sSup ((fun g : E ↦ sSup (Φ g '' S)) '' {g : E | ‖g‖ ≤ 1}) := by
  have h1 : Φ f z ≤ sSup (Φ f '' S) :=
    le_csSup ⟨B, fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ h f hf w hw⟩ ⟨z, hz, rfl⟩
  exact h1.trans (le_csSup (bddAbove_nestedSup hB h) ⟨f, hf, rfl⟩)

private lemma little_nestedSup_le {α : ℝ} {Φ : HarmonicBlochSpace α → ℂ → ℝ}
    {Φ₀ : LittleHarmonicBlochSpace α → ℂ → ℝ} {S : Set ℂ}
    (hcoe : ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ S, Φ₀ f z = Φ (f : HarmonicBlochSpace α) z)
    (hnn : ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ S, 0 ≤ Φ f z) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ S, Φ f z ≤ B) :
    sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup (Φ₀ f '' S)) '' {f | ‖f‖ ≤ 1}) ≤
      sSup ((fun f : HarmonicBlochSpace α ↦ sSup (Φ f '' S)) '' {f | ‖f‖ ≤ 1}) :=
  nestedSup_le (nestedSup_nonneg hnn) fun f hf z hz ↦ by
    rw [hcoe f z hz]; exact le_nestedSup hB h (by rwa [Submodule.norm_coe]) hz

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), F k = ∑ k ∈ Finset.range (m + 1), F (k + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_) (fun b hb ↦ ?_)
    (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at ha hb; omega
  · rw [Finset.mem_range] at hb; exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Icc] at hk; congr 1; omega

/-! ### Section 1: Radial Dilation Operators and 1-Indexed Cesàro Averages -/

/-- Radial dilation operator `K_r f(z) = f(r z)` on `HarmonicBlochSpace α` for `r ∈ (0, 1)`. -/
noncomputable def radialDilationOp {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  radialDilationCLM hα (Set.mem_Ioo.mp hr).1.le (Set.mem_Ioo.mp hr).2

/-- Definitional formula for `radialDilationOp`. -/
lemma radialDilationOp_def {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialDilationOp hα hr = radialDilationCLM hα hr.1.le hr.2 := by rw [radialDilationOp]

/-- Pointwise evaluation of `radialDilationOp` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma radialDilationOp_apply_of_mem {α : ℝ} (hα : 0 ≤ α) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radialDilationOp hα hr f z = f ((r : ℂ) * z) := by
  rw [radialDilationOp_def, radialDilationCLM_apply_of_mem hα hr.1.le hr.2 f hz]

/-- Compactness, contraction bound `‖K_r‖ ≤ 1`, and `‖id - K_r‖ ≤ 2` for `radialDilationOp`. -/
theorem isCompactOperator_and_norm_radialDilationOp {α : ℝ} (hα : 0 < α) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsCompactOperator (radialDilationOp hα.le hr) ∧ ‖radialDilationOp hα.le hr‖ ≤ 1 ∧
      ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - radialDilationOp hα.le hr‖ ≤ 2 := by
  rw [radialDilationOp_def]
  exact ⟨isCompactOperator_radialDilationCLM hα hr.1.le hr.2,
    norm_radialDilationCLM_le_one hα.le hr.1.le hr.2,
    norm_id_sub_radialDilationCLM_le_two hα.le hr.1.le hr.2⟩

/-- Radial dilation operator `K_r` restricted to `LittleHarmonicBlochSpace α` for `0 < α`. -/
noncomputable def littleRadialDilationOp {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
  littleRadialDilationCLM hα (Set.mem_Ioo.mp hr).1.le (Set.mem_Ioo.mp hr).2

/-- Definitional formula for `littleRadialDilationOp`. -/
lemma littleRadialDilationOp_def {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    littleRadialDilationOp hα hr = littleRadialDilationCLM hα hr.1.le hr.2 := by
  rw [littleRadialDilationOp]

/-- Subtype coercion evaluation of `littleRadialDilationOp`. -/
@[simp, grind =] lemma coe_littleRadialDilationOp_apply {α : ℝ} (hα : 0 < α) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (f : LittleHarmonicBlochSpace α) :
    ((littleRadialDilationOp hα hr f : LittleHarmonicBlochSpace α) : HarmonicBlochSpace α) =
      radialDilationOp hα.le hr (f : HarmonicBlochSpace α) := by
  rw [littleRadialDilationOp_def, radialDilationOp_def, coe_littleRadialDilationCLM_apply]

/-- Compactness, contraction bound `‖K_r‖ ≤ 1`, and `‖id - K_r‖ ≤ 2` on `HB₀(α)`. -/
theorem isCompactOperator_and_norm_littleRadialDilationOp {α : ℝ} (hα : 0 < α) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsCompactOperator (littleRadialDilationOp hα hr) ∧ ‖littleRadialDilationOp hα hr‖ ≤ 1 ∧
      ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
        littleRadialDilationOp hα hr‖ ≤ 2 := by
  rw [littleRadialDilationOp_def]
  exact ⟨isCompactOperator_littleRadialDilationCLM hα hr.1.le hr.2,
    norm_littleRadialDilationCLM_le_one hα hr.1.le hr.2,
    norm_id_sub_littleRadialDilationCLM_le_two hα hr.1.le hr.2⟩

/-- 1-indexed Cesàro radial average `L_n = (1 / n) • ∑_{k = 1}^n K_{r_k}` on `HB(α)`. -/
noncomputable def cesaroDilationOp {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
    radialDilationCLM hα (Set.mem_Ioo.mp (hr k)).1.le (Set.mem_Ioo.mp (hr k)).2

/-- Definitional formula for `cesaroDilationOp`. -/
lemma cesaroDilationOp_def {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) : cesaroDilationOp hα r hr n = ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
      radialDilationCLM hα (Set.mem_Ioo.mp (hr k)).1.le (Set.mem_Ioo.mp (hr k)).2 := by
  rw [cesaroDilationOp]

/-- Exact 1-indexed Cesàro average formula for `cesaroDilationOp` when `1 ≤ n`. -/
lemma cesaroDilationOp_eq_sum {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (_hn : 1 ≤ n) : cesaroDilationOp hα r hr n =
      ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n, radialDilationCLM hα (hr k).1.le (hr k).2 :=
  cesaroDilationOp_def hα r hr n

/-- At `n = 0`, `cesaroDilationOp` is `0`. -/
@[simp] lemma cesaroDilationOp_zero {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) : cesaroDilationOp hα r hr 0 = 0 := by
  simp [cesaroDilationOp_def]

private lemma cesaroDilationOp_succ {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    cesaroDilationOp hα r hr (m + 1) = cesaroRadialDilationCLM hα (fun k ↦ r (k + 1))
      (fun k ↦ Set.Ioo_subset_Ico_self (hr (k + 1))) m := by
  rw [cesaroDilationOp_def, cesaroRadialDilationCLM_def, Nat.cast_add, Nat.cast_one]
  exact congrArg _ (sum_Icc_one_succ _ m)

/-- Pointwise evaluation of `cesaroDilationOp` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma cesaroDilationOp_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroDilationOp hα r hr n f z = (n : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f ((r k : ℂ) * z) := by
  rw [cesaroDilationOp_def, _root_.smul_apply, _root_.sum_apply]
  change evalCLM hz (((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
    radialDilationCLM hα (Set.mem_Ioo.mp (hr k)).1.le (Set.mem_Ioo.mp (hr k)).2 f) = _
  rw [map_smul, map_sum, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ radialDilationCLM_apply_of_mem hα _ _ f hz)

/-- For `1 ≤ n`, `cesaroDilationOp` fixes evaluation at `0`. -/
lemma cesaroDilationOp_apply_zero {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (f : HarmonicBlochSpace α) :
    cesaroDilationOp hα r hr n f 0 = f 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cesaroDilationOp_succ]; exact cesaroRadialDilationCLM_apply_zero hα _ _ m f

/-- Contraction bound `‖cesaroDilationOp hα r hr n‖ ≤ 1`. -/
theorem norm_cesaroDilationOp_le_one {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) : ‖cesaroDilationOp hα r hr n‖ ≤ 1 := by
  rcases n with _ | m
  · rw [cesaroDilationOp_zero, norm_zero]; exact zero_le_one
  · rw [cesaroDilationOp_succ]; exact norm_cesaroRadialDilationCLM_le_one hα _ _ m

/-- Compactness of `cesaroDilationOp` on `HarmonicBlochSpace α` for all `n : ℕ` when `0 < α`. -/
theorem isCompactOperator_cesaroDilationOp {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    IsCompactOperator (cesaroDilationOp hα.le r hr n) := by
  rcases n with _ | m
  · rw [cesaroDilationOp_zero]; exact isCompactOperator_zero
  · rw [cesaroDilationOp_succ]; exact isCompactOperator_cesaroRadialDilationCLM hα _ _ m

/-- Boundedness and coboundedness of `‖id - cesaroDilationOp hα r hr n‖` for `Filter.limsup`. -/
theorem isBoundedUnder_and_coboundedUnder_cesaroDilationOp {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - cesaroDilationOp hα r hr n‖) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - cesaroDilationOp hα r hr n‖) :=
  ⟨⟨2, Filter.eventually_map.mpr <| Filter.Eventually.of_forall fun n ↦ (norm_sub_le _ _).trans
      (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := HarmonicBlochSpace α),
        norm_cesaroDilationOp_le_one hα r hr n])⟩,
    Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _⟩

/-- 1-indexed Cesàro radial average `L_n = (1 / n) • ∑_{k = 1}^n K_{r_k}` on `HB₀(α)` (`0 < α`). -/
noncomputable def littleCesaroDilationOp {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
  ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
    littleRadialDilationCLM hα (Set.mem_Ioo.mp (hr k)).1.le (Set.mem_Ioo.mp (hr k)).2

/-- Definitional formula for `littleCesaroDilationOp`. -/
lemma littleCesaroDilationOp_def {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) : littleCesaroDilationOp hα r hr n = ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
      littleRadialDilationCLM hα (Set.mem_Ioo.mp (hr k)).1.le (Set.mem_Ioo.mp (hr k)).2 := by
  rw [littleCesaroDilationOp]

/-- Exact 1-indexed Cesàro average formula for `littleCesaroDilationOp` when `1 ≤ n`. -/
lemma littleCesaroDilationOp_eq_sum {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) {n : ℕ} (_hn : 1 ≤ n) : littleCesaroDilationOp hα r hr n =
      ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 n, littleRadialDilationCLM hα (hr k).1.le (hr k).2 :=
  littleCesaroDilationOp_def hα r hr n

/-- At `n = 0`, `littleCesaroDilationOp` is `0`. -/
@[simp] lemma littleCesaroDilationOp_zero {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) : littleCesaroDilationOp hα r hr 0 = 0 := by
  simp [littleCesaroDilationOp_def]

private lemma littleCesaroDilationOp_succ {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (m : ℕ) : littleCesaroDilationOp hα r hr (m + 1) =
      cesaroLittleRadialDilationCLM hα (fun k ↦ r (k + 1))
        (fun k ↦ Set.Ioo_subset_Ico_self (hr (k + 1))) m := by
  rw [littleCesaroDilationOp_def, cesaroLittleRadialDilationCLM_def, Nat.cast_add, Nat.cast_one]
  exact congrArg _ (sum_Icc_one_succ _ m)

/-- Subtype coercion evaluation of `littleCesaroDilationOp`. -/
@[simp, grind =] lemma coe_littleCesaroDilationOp_apply {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) (f : LittleHarmonicBlochSpace α) :
    ((littleCesaroDilationOp hα r hr n f : LittleHarmonicBlochSpace α) : HarmonicBlochSpace α) =
      cesaroDilationOp hα.le r hr n (f : HarmonicBlochSpace α) := by
  rcases n with _ | m
  · simp
  · rw [littleCesaroDilationOp_succ, cesaroDilationOp_succ, coe_cesaroLittleRadialDilationCLM_apply]

/-- Contraction bound `‖littleCesaroDilationOp hα r hr n‖ ≤ 1`. -/
theorem norm_littleCesaroDilationOp_le_one {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) : ‖littleCesaroDilationOp hα r hr n‖ ≤ 1 := by
  rcases n with _ | m
  · rw [littleCesaroDilationOp_zero, norm_zero]; exact zero_le_one
  · rw [littleCesaroDilationOp_succ]; exact norm_cesaroLittleRadialDilationCLM_le_one hα _ _ m

/-- Compactness of `littleCesaroDilationOp` on `LittleHarmonicBlochSpace α` for all `n : ℕ`. -/
theorem isCompactOperator_littleCesaroDilationOp {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    IsCompactOperator (littleCesaroDilationOp hα r hr n) := by
  rcases n with _ | m
  · rw [littleCesaroDilationOp_zero]; exact isCompactOperator_zero
  · rw [littleCesaroDilationOp_succ]; exact isCompactOperator_cesaroLittleRadialDilationCLM hα _ _ m

/-- Boundedness and coboundedness of `‖id - littleCesaroDilationOp hα r hr n‖`. -/
theorem isBoundedUnder_and_coboundedUnder_littleCesaroDilationOp {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
          littleCesaroDilationOp hα r hr n‖) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
          littleCesaroDilationOp hα r hr n‖) :=
  ⟨⟨2, Filter.eventually_map.mpr <| Filter.Eventually.of_forall fun n ↦ (norm_sub_le _ _).trans
      (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := LittleHarmonicBlochSpace α),
        norm_littleCesaroDilationOp_le_one hα r hr n])⟩,
    Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _⟩

/-! ### Section 2: Supremum Functionals and Non-Vacuity Guards -/

/-- Unit-ball Wirtinger difference supremum on `closedBall 0 t` over `HB(α)`. -/
noncomputable def wirtingerDiffBallSup (α : ℝ)
    (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) (t : ℝ) : ℝ :=
  sSup ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
    ‖planarWirtingerDeriv ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖ +
      ‖planarWirtingerDerivBar ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) ''
    closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1})

/-- Definitional formula for `wirtingerDiffBallSup`. -/
lemma wirtingerDiffBallSup_def (α : ℝ) (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)
    (t : ℝ) : wirtingerDiffBallSup α L t = sSup ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
      ‖planarWirtingerDeriv ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖ +
        ‖planarWirtingerDerivBar ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) ''
      closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) := by rw [wirtingerDiffBallSup]

/-- Unit-ball Wirtinger difference supremum on `closedBall 0 t` over `HB₀(α)`. -/
noncomputable def littleWirtingerDiffBallSup (α : ℝ)
    (L : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α) (t : ℝ) : ℝ :=
  sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
    ‖planarWirtingerDeriv (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
        HarmonicBlochSpace α)) z‖ +
      ‖planarWirtingerDerivBar (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
        HarmonicBlochSpace α)) z‖) '' closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1})

/-- Definitional formula for `littleWirtingerDiffBallSup`. -/
lemma littleWirtingerDiffBallSup_def (α : ℝ)
    (L : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α) (t : ℝ) :
    littleWirtingerDiffBallSup α L t = sSup ((fun f : LittleHarmonicBlochSpace α ↦
      sSup ((fun z : ℂ ↦
        ‖planarWirtingerDeriv (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
            HarmonicBlochSpace α)) z‖ +
          ‖planarWirtingerDerivBar (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
            HarmonicBlochSpace α)) z‖) '' closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) := by
  rw [littleWirtingerDiffBallSup]

/-- Unit-ball value difference supremum over `closedBall 0 t` on `HB(α)`. -/
noncomputable def valDiffBallSup (α : ℝ) (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)
    (t : ℝ) : ℝ :=
  sSup ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
    ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) '' closedBall (0 : ℂ) t)) ''
    {f | ‖f‖ ≤ 1})

/-- Definitional formula for `valDiffBallSup`. -/
lemma valDiffBallSup_def (α : ℝ) (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) (t : ℝ) :
    valDiffBallSup α L t = sSup ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
      ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) '' closedBall (0 : ℂ) t)) ''
      {f | ‖f‖ ≤ 1}) := by rw [valDiffBallSup]

/-- Unit-ball value difference supremum over `closedBall 0 t` on `HB₀(α)`. -/
noncomputable def littleValDiffBallSup (α : ℝ)
    (L : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α) (t : ℝ) : ℝ :=
  sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
    ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
      HarmonicBlochSpace α)) z‖) '' closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1})

/-- Definitional formula for `littleValDiffBallSup`. -/
lemma littleValDiffBallSup_def (α : ℝ)
    (L : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α) (t : ℝ) :
    littleValDiffBallSup α L t = sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
      ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
        HarmonicBlochSpace α)) z‖) '' closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) := by
  rw [littleValDiffBallSup]

/-- Unit-ball value difference supremum over `Metric.ball (0 : ℂ) 1` on `HB(α)`. -/
noncomputable def valDiffDiscSup (α : ℝ)
    (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) : ℝ :=
  sSup ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
    ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) '' ball (0 : ℂ) 1)) ''
    {f | ‖f‖ ≤ 1})

/-- Definitional formula for `valDiffDiscSup`. -/
lemma valDiffDiscSup_def (α : ℝ) (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) :
    valDiffDiscSup α L = sSup ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
      ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) '' ball (0 : ℂ) 1)) ''
      {f | ‖f‖ ≤ 1}) := by rw [valDiffDiscSup]

/-- Unit-ball value difference supremum over `Metric.ball (0 : ℂ) 1` on `HB₀(α)`. -/
noncomputable def littleValDiffDiscSup (α : ℝ)
    (L : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α) : ℝ :=
  sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
    ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
      HarmonicBlochSpace α)) z‖) '' ball (0 : ℂ) 1)) '' {f | ‖f‖ ≤ 1})

/-- Definitional formula for `littleValDiffDiscSup`. -/
lemma littleValDiffDiscSup_def (α : ℝ)
    (L : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α) :
    littleValDiffDiscSup α L = sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
      ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L) f :
        HarmonicBlochSpace α)) z‖) '' ball (0 : ℂ) 1)) '' {f | ‖f‖ ≤ 1}) := by
  rw [littleValDiffDiscSup]

/-- Logarithmic boundary-tail supremum on `HarmonicBlochSpace 1`. -/
noncomputable def logTailDiffSup (L : HarmonicBlochSpace 1 →L[ℂ] HarmonicBlochSpace 1)
    (s : ℝ) : ℝ :=
  sSup ((fun f : HarmonicBlochSpace 1 ↦ sSup ((fun z : ℂ ↦
    ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L) f) z‖ *
      (-Real.log (1 - ‖z‖ ^ 2))⁻¹) '' {z ∈ ball (0 : ℂ) 1 | s < ‖z‖})) '' {f | ‖f‖ ≤ 1})

/-- Definitional formula for `logTailDiffSup`. -/
lemma logTailDiffSup_def (L : HarmonicBlochSpace 1 →L[ℂ] HarmonicBlochSpace 1) (s : ℝ) :
    logTailDiffSup L s = sSup ((fun f : HarmonicBlochSpace 1 ↦ sSup ((fun z : ℂ ↦
      ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L) f) z‖ *
        (-Real.log (1 - ‖z‖ ^ 2))⁻¹) '' {z ∈ ball (0 : ℂ) 1 | s < ‖z‖})) '' {f | ‖f‖ ≤ 1}) := by
  rw [logTailDiffSup]

/-- Logarithmic boundary-tail supremum on `LittleHarmonicBlochSpace 1`. -/
noncomputable def littleLogTailDiffSup
    (L : LittleHarmonicBlochSpace 1 →L[ℂ] LittleHarmonicBlochSpace 1) (s : ℝ) : ℝ :=
  sSup ((fun f : LittleHarmonicBlochSpace 1 ↦ sSup ((fun z : ℂ ↦
    ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) - L) f :
        HarmonicBlochSpace 1)) z‖ *
      (-Real.log (1 - ‖z‖ ^ 2))⁻¹) '' {z ∈ ball (0 : ℂ) 1 | s < ‖z‖})) '' {f | ‖f‖ ≤ 1})

/-- Definitional formula for `littleLogTailDiffSup`. -/
lemma littleLogTailDiffSup_def (L : LittleHarmonicBlochSpace 1 →L[ℂ] LittleHarmonicBlochSpace 1)
    (s : ℝ) : littleLogTailDiffSup L s = sSup ((fun f : LittleHarmonicBlochSpace 1 ↦
      sSup ((fun z : ℂ ↦ ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) - L) f :
          HarmonicBlochSpace 1)) z‖ * (-Real.log (1 - ‖z‖ ^ 2))⁻¹) ''
        {z ∈ ball (0 : ℂ) 1 | s < ‖z‖})) '' {f | ‖f‖ ≤ 1}) := by rw [littleLogTailDiffSup]

private lemma wirtinger_pt_bound (α : ℝ) (g : HarmonicBlochSpace α) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) t) :
    ‖planarWirtingerDeriv g z‖ + ‖planarWirtingerDerivBar g z‖ ≤
      2 * max 1 ((1 - t ^ 2) ^ (-α)) * ‖g‖ := by
  have hzb : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball ht.2 hz
  have hzt : ‖z‖ ≤ t := mem_closedBall_zero_iff.mp hz
  have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsub : 1 - t ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hm : (1 - ‖z‖ ^ 2) ^ (-α) ≤ max 1 ((1 - t ^ 2) ^ (-α)) := by
    rcases le_or_gt 0 α with hα | hα
    · exact (Real.rpow_le_rpow_of_nonpos ht2_pos hsub (neg_nonpos.mpr hα)).trans (le_max_right _ _)
    · exact (Real.rpow_le_one (ht2_pos.le.trans hsub) (by nlinarith [norm_nonneg z])
        (neg_nonneg.mpr hα.le)).trans (le_max_left _ _)
  exact (by linarith [g.norm_planarWirtingerDeriv_le hzb, g.norm_planarWirtingerDerivBar_le hzb] :
      ‖planarWirtingerDeriv g z‖ + ‖planarWirtingerDerivBar g z‖ ≤
        2 * (1 - ‖z‖ ^ 2) ^ (-α) * ‖g‖).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g))

private lemma half_log_ratio_eq_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) =
      Real.log (1 + x) + (1 / 2 : ℝ) * (-Real.log (1 - x ^ 2)) := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := sub_pos.mpr hx1
  have hrat : (1 + x) / (1 - x) = (1 + x) ^ 2 / (1 - x ^ 2) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, sq]; field_simp [h1p.ne', h1m.ne']
  rw [hrat, Real.log_div (sq_pos_of_pos h1p).ne' (by nlinarith : (1 - x ^ 2) ≠ 0), Real.log_pow]
  push_cast; ring

private lemma neg_log_one_sub_sq_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < -Real.log (1 - s ^ 2) :=
  neg_pos.mpr (Real.log_neg (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1]))

private lemma log_tail_pt_bound (g : HarmonicBlochSpace 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ {w ∈ ball (0 : ℂ) 1 | s < ‖w‖}) :
    ‖g z‖ * (-Real.log (1 - ‖z‖ ^ 2))⁻¹ ≤
      ((1 + Real.log 2) * (-Real.log (1 - s ^ 2))⁻¹ + 1 / 2) * ‖g‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hz2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz1]
  have hlogs_pos := neg_log_one_sub_sq_pos hs
  have hlogz_ge : -Real.log (1 - s ^ 2) ≤ -Real.log (1 - ‖z‖ ^ 2) :=
    neg_le_neg (Real.log_le_log hz2_pos (by nlinarith [hs.1, hz.2]))
  set Lz : ℝ := -Real.log (1 - ‖z‖ ^ 2)
  have hLz : 0 < Lz := hlogs_pos.trans_le hlogz_ge
  have hfac : (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * Lz⁻¹ ≤
      (1 + Real.log 2) * (-Real.log (1 - s ^ 2))⁻¹ + 1 / 2 := by
    rw [half_log_ratio_eq_add (norm_nonneg z) hz1]
    change (1 + (Real.log (1 + ‖z‖) + (1 / 2 : ℝ) * Lz)) * Lz⁻¹ ≤ _
    rw [show (1 + (Real.log (1 + ‖z‖) + (1 / 2 : ℝ) * Lz)) * Lz⁻¹ =
      (1 + Real.log (1 + ‖z‖)) * Lz⁻¹ + 1 / 2 by field_simp [hLz.ne']; ring]
    have h1p : Real.log (1 + ‖z‖) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [norm_nonneg z]) (by linarith)
    linarith [mul_le_mul (by linarith : 1 + Real.log (1 + ‖z‖) ≤ 1 + Real.log 2)
      (inv_anti₀ hlogs_pos hlogz_ge) (inv_nonneg.mpr hLz.le)
      (by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)])]
  calc ‖g z‖ * Lz⁻¹
      ≤ ((1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * ‖g‖) * Lz⁻¹ :=
        mul_le_mul_of_nonneg_right (g.norm_apply_le_log_mul_norm hz.1) (inv_nonneg.mpr hLz.le)
    _ = ((1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * Lz⁻¹) * ‖g‖ := by ring
    _ ≤ ((1 + Real.log 2) * (-Real.log (1 - s ^ 2))⁻¹ + 1 / 2) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg g)

private lemma op_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    {f : E} (hf : ‖f‖ ≤ 1) :
    ‖(ContinuousLinearMap.id ℂ E - T) f‖ ≤ ‖ContinuousLinearMap.id ℂ E - T‖ :=
  ((ContinuousLinearMap.id ℂ E - T).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)

private lemma logTail_const_nonneg {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (1 + Real.log 2) * (-Real.log (1 - s ^ 2))⁻¹ + 1 / 2 := by
  have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  have := neg_log_one_sub_sq_pos hs; positivity

/-- Nonemptiness and `BddAbove` guards for `wirtingerDiffBallSup`, `littleWirtingerDiffBallSup`,
`valDiffBallSup`, and `littleValDiffBallSup` on `closedBall (0 : ℂ) t` (`t ∈ [0, 1)`). -/
theorem bddAbove_interior_diffBallSup (α : ℝ)
    (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)
    (L₀ : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (closedBall (0 : ℂ) t).Nonempty ∧
      BddAbove ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
        ‖planarWirtingerDeriv ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖ +
          ‖planarWirtingerDerivBar ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) ''
        closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) ∧
      BddAbove ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
        ‖planarWirtingerDeriv (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀) f :
            HarmonicBlochSpace α)) z‖ +
          ‖planarWirtingerDerivBar
            (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀) f :
              HarmonicBlochSpace α)) z‖) '' closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) ∧
      BddAbove ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
        ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) ''
        closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) ∧
      BddAbove ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
        ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀) f :
          HarmonicBlochSpace α)) z‖) '' closedBall (0 : ℂ) t)) '' {f | ‖f‖ ≤ 1}) := by
  have hm0 : 0 ≤ max 1 ((1 - t ^ 2) ^ (-α)) := zero_le_one.trans (le_max_left _ _)
  let K₁ := 2 * max 1 ((1 - t ^ 2) ^ (-α))
  let K₂ := 1 + t * max 1 ((1 - t ^ 2) ^ (-α))
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := add_nonneg zero_le_one (mul_nonneg ht.1 hm0)
  exact ⟨⟨0, mem_closedBall_self ht.1⟩,
    bddAbove_nestedSup (mul_nonneg hK₁ (norm_nonneg _)) fun _ hf _ hz ↦
      (wirtinger_pt_bound α _ ht hz).trans (mul_le_mul_of_nonneg_left (op_unit_le L hf) hK₁),
    bddAbove_nestedSup (mul_nonneg hK₁ (norm_nonneg _)) fun _ hf _ hz ↦
      (wirtinger_pt_bound α _ ht hz).trans (mul_le_mul_of_nonneg_left
        (by rw [Submodule.norm_coe]; exact op_unit_le L₀ hf) hK₁),
    bddAbove_nestedSup (mul_nonneg hK₂ (norm_nonneg _)) fun _ hf _ hz ↦
      (norm_apply_le_of_mem_closedBall _ ht.1 ht.2 hz).trans
        (mul_le_mul_of_nonneg_left (op_unit_le L hf) hK₂),
    bddAbove_nestedSup (mul_nonneg hK₂ (norm_nonneg _)) fun _ hf _ hz ↦
      (norm_apply_le_of_mem_closedBall _ ht.1 ht.2 hz).trans
        (mul_le_mul_of_nonneg_left (by rw [Submodule.norm_coe]; exact op_unit_le L₀ hf) hK₂)⟩

/-- Nonemptiness and `BddAbove` guards for `valDiffDiscSup`, `littleValDiffDiscSup` (`0 < α < 1`),
`logTailDiffSup`, and `littleLogTailDiffSup` (`α = 1`, `s ∈ (0, 1)`). -/
theorem bddAbove_disc_and_logTail_diffSup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)
    (L₀ : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α)
    (L₁ : HarmonicBlochSpace 1 →L[ℂ] HarmonicBlochSpace 1)
    (L₁₀ : LittleHarmonicBlochSpace 1 →L[ℂ] LittleHarmonicBlochSpace 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (ball (0 : ℂ) 1).Nonempty ∧
      BddAbove ((fun f : HarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
        ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) f) z‖) '' ball (0 : ℂ) 1)) ''
        {f | ‖f‖ ≤ 1}) ∧
      BddAbove ((fun f : LittleHarmonicBlochSpace α ↦ sSup ((fun z : ℂ ↦
        ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀) f :
          HarmonicBlochSpace α)) z‖) '' ball (0 : ℂ) 1)) '' {f | ‖f‖ ≤ 1}) ∧
      {z ∈ ball (0 : ℂ) 1 | s < ‖z‖}.Nonempty ∧
      BddAbove ((fun f : HarmonicBlochSpace 1 ↦ sSup ((fun z : ℂ ↦
        ‖((ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L₁) f) z‖ *
          (-Real.log (1 - ‖z‖ ^ 2))⁻¹) '' {z ∈ ball (0 : ℂ) 1 | s < ‖z‖})) '' {f | ‖f‖ ≤ 1}) ∧
      BddAbove ((fun f : LittleHarmonicBlochSpace 1 ↦ sSup ((fun z : ℂ ↦
        ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) - L₁₀) f :
          HarmonicBlochSpace 1)) z‖ * (-Real.log (1 - ‖z‖ ^ 2))⁻¹) ''
        {z ∈ ball (0 : ℂ) 1 | s < ‖z‖})) '' {f | ‖f‖ ≤ 1}) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  let K₁ := 1 + 1 / (1 - α)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ := logTail_const_nonneg hs
  have hne : {z ∈ ball (0 : ℂ) 1 | s < ‖z‖}.Nonempty := by
    have hnorm : ‖(((s + 1) / 2 : ℝ) : ℂ)‖ = (s + 1) / 2 :=
      Complex.norm_of_nonneg (by linarith [hs.1])
    exact ⟨(((s + 1) / 2 : ℝ) : ℂ), by rw [mem_ball_zero_iff, hnorm]; linarith [hs.2],
      by rw [hnorm]; linarith [hs.2]⟩
  exact ⟨⟨0, mem_ball_self one_pos⟩,
    bddAbove_nestedSup (mul_nonneg hK₁ (norm_nonneg _)) fun _ hf _ hz ↦
      (norm_apply_le_of_lt_one hα0 hα1 _ hz).trans
        (mul_le_mul_of_nonneg_left (op_unit_le L hf) hK₁),
    bddAbove_nestedSup (mul_nonneg hK₁ (norm_nonneg _)) fun _ hf _ hz ↦
      (norm_apply_le_of_lt_one hα0 hα1 _ hz).trans (mul_le_mul_of_nonneg_left
        (by rw [Submodule.norm_coe]; exact op_unit_le L₀ hf) hK₁),
    hne,
    bddAbove_nestedSup (mul_nonneg hK₂ (norm_nonneg _)) fun _ hf _ hz ↦
      (log_tail_pt_bound _ hs hz).trans (mul_le_mul_of_nonneg_left (op_unit_le L₁ hf) hK₂),
    bddAbove_nestedSup (mul_nonneg hK₂ (norm_nonneg _)) fun _ hf _ hz ↦
      (log_tail_pt_bound _ hs hz).trans (mul_le_mul_of_nonneg_left
        (by rw [Submodule.norm_coe]; exact op_unit_le L₁₀ hf) hK₂)⟩

private lemma id_sub_little_coe {α : ℝ} {L : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α}
    {L₀ : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α}
    (hL : ∀ f : LittleHarmonicBlochSpace α,
      ((L₀ f : LittleHarmonicBlochSpace α) : HarmonicBlochSpace α) = L (f : HarmonicBlochSpace α))
    (f : LittleHarmonicBlochSpace α) :
    (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀) f :
        LittleHarmonicBlochSpace α) : HarmonicBlochSpace α) =
      (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L) (f : HarmonicBlochSpace α) := by
  rw [_root_.sub_apply, _root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, AddSubgroupClass.coe_sub, hL]

/-! ### Section 3: Cesàro Approximation Theorems (`0 < α < 1`, `α = 1`, `α > 1`) -/

private lemma half_negLog_norm :
    ‖(2⁻¹ : ℂ) • ofDiskBlochSpace DiskBlochSpace.negLogOneSub‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_two, ofDiskBlochSpace.norm_map]
  have hle2 : ‖DiskBlochSpace.negLogOneSub‖ ≤ 2 := by
    rw [DiskBlochSpace.norm_le_iff]; intro z hz
    have h0 : DiskBlochSpace.negLogOneSub 0 = 0 := by
      rw [DiskBlochSpace.negLogOneSub_apply_of_mem (mem_ball_self one_pos)]; simp
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hslit : 1 - z ∈ Complex.slitPlane :=
      Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; simpa using hz1)
    have hder : deriv (⇑DiskBlochSpace.negLogOneSub) z = (1 - z)⁻¹ := by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
          fun _ hw ↦ DiskBlochSpace.negLogOneSub_apply_of_mem hw⟩)]
      simpa [Function.comp_def] using
        ((Complex.hasDerivAt_log hslit).comp z ((hasDerivAt_id z).const_sub 1)).fun_neg.deriv
    rw [h0, norm_zero, sub_zero, hder, norm_inv, ← div_eq_mul_inv]
    have hden : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) z
    rw [div_le_iff₀ (lt_of_lt_of_le (sub_pos.mpr hz1) hden)]; nlinarith [norm_nonneg z]
  linarith

private lemma half_negLog_ofReal {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ((2⁻¹ : ℂ) • ofDiskBlochSpace DiskBlochSpace.negLogOneSub) (y : ℂ) =
      (((1 / 2 : ℝ) * (-Real.log (1 - y)) : ℝ) : ℂ) := by
  have hy_mem : (y : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hy0]; exact hy1
  rw [HarmonicBlochSpace.smul_apply, ofDiskBlochSpace_apply,
    DiskBlochSpace.negLogOneSub_apply_of_mem hy_mem,
    show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (sub_pos.mpr hy1).le]
  push_cast; ring

private lemma exists_radius_neg_log_gt {s K δ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hK : 0 ≤ K)
    (hδ : 0 < δ) :
    ∃ x ∈ Ioo s 1, 0 < -Real.log (1 - x ^ 2) ∧ K * (-Real.log (1 - x ^ 2))⁻¹ < δ := by
  let η : ℝ := min ((1 - s) / 2) ((1 / 2) * Real.exp (-(K + 1) / δ))
  have hη_pos : 0 < η := lt_min (by linarith [hs.2]) (mul_pos (by norm_num) (Real.exp_pos _))
  have hη_s : η ≤ (1 - s) / 2 := min_le_left _ _
  have hη_e : η ≤ (1 / 2) * Real.exp (-(K + 1) / δ) := min_le_right _ _
  let x : ℝ := 1 - η
  have hx_mem : x ∈ Ioo s 1 := ⟨by dsimp [x]; linarith [hs.2], by dsimp [x]; linarith⟩
  have h1mx2_pos : 0 < 1 - x ^ 2 := by nlinarith [hs.1, hx_mem.1, hx_mem.2]
  have hlt_exp : 1 - x ^ 2 < Real.exp (-(K + 1) / δ) := by
    have : 1 - x ^ 2 < 2 * η := by dsimp [x]; nlinarith
    linarith
  have hlog_gt : (K + 1) / δ < -Real.log (1 - x ^ 2) := by
    have h := Real.log_lt_log h1mx2_pos hlt_exp; rw [Real.log_exp, neg_div] at h
    exact lt_neg_of_lt_neg h
  have hpos : 0 < -Real.log (1 - x ^ 2) := (div_pos (by linarith) hδ).trans hlog_gt
  refine ⟨x, hx_mem, hpos, ?_⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ hpos]; have := (div_lt_iff₀ hδ).mp hlog_gt; linarith

private lemma half_le_littleLogTailDiffSup (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 / 2 ≤ littleLogTailDiffSup (littleCesaroDilationOp one_pos r hr n) s := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hne : (Finset.Icc 1 n).Nonempty := Finset.nonempty_Icc.mpr hn
  let R : ℝ := (Finset.Icc 1 n).sup' hne r
  have hR_lt1 : R < 1 := (Finset.sup'_lt_iff hne).mpr fun k _ ↦ (hr k).2
  have hR_pos : 0 < R := lt_of_lt_of_le (hr 1).1 (Finset.le_sup' r (Finset.left_mem_Icc.mpr hn))
  let M : ℝ := 1 + R * max 1 ((1 - R ^ 2) ^ (-1 : ℝ))
  have hM_nn : 0 ≤ M :=
    add_nonneg zero_le_one (mul_nonneg hR_pos.le (zero_le_one.trans (le_max_left _ _)))
  obtain ⟨x, ⟨hx_gt_s, hx_lt1⟩, hLx_pos, hM_div⟩ := exists_radius_neg_log_gt hs hM_nn hδ
  have hx_pos : 0 < x := hs.1.trans hx_gt_s
  set Lx : ℝ := -Real.log (1 - x ^ 2)
  let gHB : HarmonicBlochSpace 1 := (2⁻¹ : ℂ) • ofDiskBlochSpace DiskBlochSpace.negLogOneSub
  let f₀ : LittleHarmonicBlochSpace 1 :=
    ⟨radialDilationCLM zero_le_one hx_pos.le hx_lt1 gHB,
      radialDilationCLM_mem_littleHarmonicBlochSubmodule one_pos hx_pos.le hx_lt1 gHB⟩
  have hf₀_norm : ‖f₀‖ ≤ 1 := by
    rw [← Submodule.norm_coe]
    have h1 := (radialDilationCLM zero_le_one hx_pos.le hx_lt1).le_of_opNorm_le
      (norm_radialDilationCLM_le_one zero_le_one hx_pos.le hx_lt1) gHB
    rw [one_mul] at h1; exact h1.trans half_negLog_norm
  have hzx_mem : (x : ℂ) ∈ {z ∈ ball (0 : ℂ) 1 | s < ‖z‖} := by
    have hnorm : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg hx_pos.le
    exact ⟨by rw [mem_ball_zero_iff, hnorm]; exact hx_lt1, by rw [hnorm]; exact hx_gt_s⟩
  have hfx_norm : ‖(f₀ : HarmonicBlochSpace 1) (x : ℂ)‖ = (1 / 2 : ℝ) * Lx := by
    have hfx : (f₀ : HarmonicBlochSpace 1) (x : ℂ) = (((1 / 2 : ℝ) * Lx : ℝ) : ℂ) := by
      change radialDilationCLM zero_le_one hx_pos.le hx_lt1 gHB (x : ℂ) = _
      rw [radialDilationCLM_apply_of_mem _ _ _ _ hzx_mem.1,
        show (x : ℂ) * (x : ℂ) = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact half_negLog_ofReal (sq_nonneg x) (by nlinarith)
    rw [hfx, Complex.norm_of_nonneg (by positivity)]
  let L₀ := littleCesaroDilationOp one_pos r hr n
  let L := cesaroDilationOp zero_le_one r hr n
  have hL_le : ‖L (f₀ : HarmonicBlochSpace 1) (x : ℂ)‖ ≤ M := by
    rw [cesaroDilationOp_apply_of_mem _ _ _ _ _ hzx_mem.1, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm : ∀ k ∈ Finset.Icc 1 n, ‖(f₀ : HarmonicBlochSpace 1) ((r k : ℂ) * (x : ℂ))‖ ≤ M :=
      fun k hk ↦ by
        have hmemR : ((r k : ℂ) * (x : ℂ)) ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (hr k).1.le,
            Complex.norm_of_nonneg hx_pos.le]
          exact (mul_le_mul (Finset.le_sup' r hk) hx_lt1.le hx_pos.le hR_pos.le).trans_eq
            (mul_one R)
        exact ((f₀ : HarmonicBlochSpace 1).norm_apply_le_of_mem_closedBall hR_pos.le hR_lt1
          hmemR).trans (mul_le_of_le_one_right hM_nn (by rwa [Submodule.norm_coe]))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 n, (f₀ : HarmonicBlochSpace 1) ((r k : ℂ) * (x : ℂ))‖
        ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.Icc 1 n, M := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (inv_nonneg.mpr hn_pos.le)
      _ = M := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne' M]
  have hdiff_ge : (1 / 2 : ℝ) * Lx - M ≤
      ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) - L₀) f₀ :
        HarmonicBlochSpace 1)) (x : ℂ)‖ := by
    rw [id_sub_little_coe (coe_littleCesaroDilationOp_apply one_pos r hr n), _root_.sub_apply,
      ContinuousLinearMap.id_apply, HarmonicBlochSpace.sub_apply]
    linarith [norm_sub_norm_le ((f₀ : HarmonicBlochSpace 1) (x : ℂ)) (L f₀.1 (x : ℂ)), hfx_norm]
  have hK₂ := logTail_const_nonneg hs
  have hpt_le : ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) - L₀) f₀ :
        HarmonicBlochSpace 1)) (x : ℂ)‖ * (-Real.log (1 - ‖(x : ℂ)‖ ^ 2))⁻¹ ≤
      littleLogTailDiffSup L₀ s := by
    rw [littleLogTailDiffSup_def]
    exact le_nestedSup
      (Φ := fun f z ↦ ‖(((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) - L₀) f :
        HarmonicBlochSpace 1)) z‖ * (-Real.log (1 - ‖z‖ ^ 2))⁻¹)
      (mul_nonneg hK₂ (norm_nonneg (ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L)))
      (fun f hf _ hz ↦ by
        rw [id_sub_little_coe (coe_littleCesaroDilationOp_apply one_pos r hr n)]
        exact (log_tail_pt_bound _ hs hz).trans
          (mul_le_mul_of_nonneg_left (op_unit_le L (by rwa [Submodule.norm_coe])) hK₂))
      hf₀_norm hzx_mem
  rw [Complex.norm_of_nonneg hx_pos.le] at hpt_le
  have hmul : 1 / 2 - M * Lx⁻¹ ≤ littleLogTailDiffSup L₀ s := calc
    1 / 2 - M * Lx⁻¹ = ((1 / 2 : ℝ) * Lx - M) * Lx⁻¹ := by field_simp [hLx_pos.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hdiff_ge (inv_nonneg.mpr hLx_pos.le)).trans hpt_le
  linarith

private lemma tendsto_logTailDiffSup_half (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1)
    (hval : ∀ t ∈ Ico (0 : ℝ) 1,
      Tendsto (fun n ↦ valDiffBallSup 1 (cesaroDilationOp zero_le_one r hr n) t) atTop (𝓝 0))
    (hlim : Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) -
      cesaroDilationOp zero_le_one r hr n‖) atTop ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ logTailDiffSup (cesaroDilationOp zero_le_one r hr n) s) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n ↦ littleLogTailDiffSup (littleCesaroDilationOp one_pos r hr n) s)
        atTop (𝓝 (1 / 2)) := by
  let L := fun n ↦ cesaroDilationOp zero_le_one r hr n
  let L₀ := fun n ↦ littleCesaroDilationOp one_pos r hr n
  have hlogs_pos := neg_log_one_sub_sq_pos hs
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hupper : ∀ ε > 0, ∀ᶠ n in atTop, logTailDiffSup (L n) s < 1 / 2 + ε := fun ε hε ↦ by
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    obtain ⟨t, ⟨ht_gt_s, ht_lt1⟩, hlogt_pos, hlog2_div⟩ :=
      exists_radius_neg_log_gt hs hlog2_nn hδ0
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨(hs.1.trans ht_gt_s).le, ht_lt1⟩
    have hev_norm : ∀ᶠ n in atTop,
        ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L n‖ < 1 + δ :=
      Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (by linarith))
        (isBoundedUnder_and_coboundedUnder_cesaroDilationOp zero_le_one r hr).1
    have hev_val := (tendsto_order.mp (hval t ht_Ico)).2 ((1 / 2 : ℝ) * (-Real.log (1 - s ^ 2)))
      (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 1, hev_norm, hev_val] with n hn hnorm_lt hval_lt
    have hbound : logTailDiffSup (L n) s ≤ (1 / 2 + δ) * (1 + δ) := by
      rw [logTailDiffSup_def]; refine nestedSup_le (by positivity) fun f hf z hz ↦ ?_
      let g := (ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L n) f
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
      have hz2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz1]
      have hlogz_ge_s : -Real.log (1 - s ^ 2) ≤ -Real.log (1 - ‖z‖ ^ 2) :=
        neg_le_neg (Real.log_le_log hz2_pos (by nlinarith [hs.1, hz.2]))
      set Lz : ℝ := -Real.log (1 - ‖z‖ ^ 2)
      have hLz : 0 < Lz := hlogs_pos.trans_le hlogz_ge_s
      rcases le_or_gt ‖z‖ t with hzt | htz
      · let Kₜ := 1 + t * max 1 ((1 - t ^ 2) ^ (-1 : ℝ))
        have hKₜ : 0 ≤ Kₜ :=
          add_nonneg zero_le_one (mul_nonneg ht_Ico.1 (zero_le_one.trans (le_max_left _ _)))
        have hgz : ‖g z‖ ≤ valDiffBallSup 1 (L n) t := by
          rw [valDiffBallSup_def]
          exact le_nestedSup (mul_nonneg hKₜ (norm_nonneg _)) (fun _ hf' _ hw ↦
            (norm_apply_le_of_mem_closedBall _ ht_Ico.1 ht_Ico.2 hw).trans
              (mul_le_mul_of_nonneg_left (op_unit_le (L n) hf') hKₜ))
            hf (mem_closedBall_zero_iff.mpr hzt)
        calc ‖g z‖ * Lz⁻¹
            ≤ ((1 / 2 : ℝ) * (-Real.log (1 - s ^ 2))) * (-Real.log (1 - s ^ 2))⁻¹ :=
              mul_le_mul (hgz.trans hval_lt.le) (inv_anti₀ hlogs_pos hlogz_ge_s)
                (inv_nonneg.mpr hLz.le) (by positivity)
          _ = 1 / 2 := mul_inv_cancel_right₀ hlogs_pos.ne' (1 / 2)
          _ ≤ (1 / 2 + δ) * (1 + δ) := by nlinarith
      · have hg0 : g 0 = 0 := by
          change ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) - L n) f) 0 = 0
          rw [_root_.sub_apply, ContinuousLinearMap.id_apply, HarmonicBlochSpace.sub_apply,
            cesaroDilationOp_apply_zero zero_le_one r hr hn f, sub_self]
        have hg_sem : g.seminorm ≤ 1 + δ := by
          have hsem : g.seminorm ≤ ‖g‖ := by
            rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (g 0)]
          exact hsem.trans ((op_unit_le (L n) hf).trans hnorm_lt.le)
        have hgz := g.norm_sub_zero_le_log_mul_seminorm hz.1; rw [hg0, sub_zero] at hgz
        have hinv_t : Lz⁻¹ ≤ (-Real.log (1 - t ^ 2))⁻¹ :=
          inv_anti₀ hlogt_pos (neg_le_neg (Real.log_le_log hz2_pos (by nlinarith [ht_Ico.1, htz])))
        have h1p : Real.log (1 + ‖z‖) ≤ Real.log 2 :=
          Real.log_le_log (by linarith [norm_nonneg z]) (by linarith)
        have hfac : ((1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * Lz⁻¹ ≤ 1 / 2 + δ := by
          rw [half_log_ratio_eq_add (norm_nonneg z) hz1]
          change (Real.log (1 + ‖z‖) + (1 / 2 : ℝ) * Lz) * Lz⁻¹ ≤ _
          rw [show (Real.log (1 + ‖z‖) + (1 / 2 : ℝ) * Lz) * Lz⁻¹ =
            Real.log (1 + ‖z‖) * Lz⁻¹ + 1 / 2 by field_simp [hLz.ne']]
          linarith [mul_le_mul h1p hinv_t (inv_nonneg.mpr hLz.le) hlog2_nn]
        calc ‖g z‖ * Lz⁻¹
            ≤ ((1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * g.seminorm) * Lz⁻¹ :=
              mul_le_mul_of_nonneg_right hgz (inv_nonneg.mpr hLz.le)
          _ = (((1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * Lz⁻¹) * g.seminorm := by ring
          _ ≤ (1 / 2 + δ) * (1 + δ) := mul_le_mul hfac hg_sem g.seminorm_nonneg (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / 4 := min_le_right _ _
    nlinarith
  have hlow₀ : ∀ᶠ n in atTop, 1 / 2 ≤ littleLogTailDiffSup (L₀ n) s :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ half_le_littleLogTailDiffSup r hr hn hs⟩
  have hK₂ := logTail_const_nonneg hs
  have hcmp : ∀ n, littleLogTailDiffSup (L₀ n) s ≤ logTailDiffSup (L n) s := fun n ↦ by
    rw [littleLogTailDiffSup_def, logTailDiffSup_def]
    exact little_nestedSup_le
      (fun f _ _ ↦ by rw [id_sub_little_coe (coe_littleCesaroDilationOp_apply one_pos r hr n)])
      (fun _ _ z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
        exact mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (neg_nonneg.mpr
          (Real.log_neg (by nlinarith [norm_nonneg z, hz1]) (by nlinarith [hs.1, hz.2])).le)))
      (mul_nonneg hK₂ (norm_nonneg _))
      (fun _ hf _ hz ↦ (log_tail_pt_bound _ hs hz).trans
        (mul_le_mul_of_nonneg_left (op_unit_le (L n) hf) hK₂))
  refine ⟨tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [hlow₀] with n hn using ha.trans_le (hn.trans (hcmp n))
  · filter_upwards [hupper (b - 1 / 2) (sub_pos.mpr hb)] with n hn using by linarith
  · filter_upwards [hlow₀] with n hn using ha.trans_le hn
  · filter_upwards [hupper (b - 1 / 2) (sub_pos.mpr hb)] with n hn using
      (hcmp n).trans_lt (by linarith)

private lemma tendsto_pair_zero {α : ℝ} (Ψ : HarmonicBlochSpace α → ℂ → ℝ) (S : Set ℂ)
    (L : ℕ → HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)
    (L₀ : ℕ → LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α)
    (hL : ∀ n f, ((L₀ n f : LittleHarmonicBlochSpace α) : HarmonicBlochSpace α) = L n f.1)
    (hnn : ∀ g : HarmonicBlochSpace α, ∀ z ∈ S, 0 ≤ Ψ g z)
    {K : ℝ} (hK : 0 ≤ K) (hpt : ∀ g : HarmonicBlochSpace α, ∀ z ∈ S, Ψ g z ≤ K * ‖g‖)
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ S,
      Ψ ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L (m + 1)) f) z < ε) :
    Tendsto (fun n ↦ sSup ((fun f : HarmonicBlochSpace α ↦ sSup
        (Ψ ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n) f) '' S)) '' {f | ‖f‖ ≤ 1}))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sSup ((fun f : LittleHarmonicBlochSpace α ↦ sSup
        (Ψ (((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n) f :
          HarmonicBlochSpace α)) '' S)) '' {f | ‖f‖ ≤ 1})) atTop (𝓝 0) := by
  have hmain : Tendsto (fun n ↦ sSup ((fun f : HarmonicBlochSpace α ↦ sSup
      (Ψ ((ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n) f) '' S)) '' {f | ‖f‖ ≤ 1}))
      atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_order.mpr ⟨fun a ha ↦ ?_,
      fun b hb ↦ ?_⟩)
    · exact Filter.Eventually.of_forall fun _ ↦ ha.trans_le
        (nestedSup_nonneg fun _ _ z hz ↦ hnn _ z hz)
    · obtain ⟨N, hN⟩ := hlim (b / 2) (half_pos hb)
      exact Filter.eventually_atTop.mpr ⟨N, fun m hm ↦
        (nestedSup_le (half_pos hb).le fun f hf z hz ↦ (hN m hm f hf z hz).le).trans_lt
          (half_lt_self hb)⟩
  refine ⟨hmain, squeeze_zero (fun _ ↦ nestedSup_nonneg fun _ _ z hz ↦ hnn _ z hz) (fun k ↦
    little_nestedSup_le (fun f _ _ ↦ by rw [id_sub_little_coe (hL k)])
      (fun _ _ z hz ↦ hnn _ z hz) (mul_nonneg hK (norm_nonneg _))
      (fun _ hf z hz ↦ (hpt _ z hz).trans (mul_le_mul_of_nonneg_left (op_unit_le (L k) hf) hK)))
    hmain⟩

private lemma exists_cesaroDilationOp_core {α : ℝ} (hα : 0 < α) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1, Tendsto r atTop (𝓝 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ wirtingerDiffBallSup α (cesaroDilationOp hα.le r hr n) t) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleWirtingerDiffBallSup α (littleCesaroDilationOp hα r hr n) t)
          atTop (𝓝 0)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ valDiffBallSup α (cesaroDilationOp hα.le r hr n) t) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleValDiffBallSup α (littleCesaroDilationOp hα r hr n) t)
          atTop (𝓝 0)) ∧
      (α < 1 →
        Tendsto (fun n ↦ valDiffDiscSup α (cesaroDilationOp hα.le r hr n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleValDiffDiscSup α (littleCesaroDilationOp hα r hr n)) atTop (𝓝 0)) ∧
      Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) -
        cesaroDilationOp hα.le r hr n‖) atTop ≤ 1 ∧
      Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
        littleCesaroDilationOp hα r hr n‖) atTop ≤ 1 := by
  obtain ⟨r₀, hr₀, hlim₀, hwirt₀, hval₀, hdisc₀, hls, hls₀⟩ :=
    exists_cesaroRadialDilation_approx hα
  let r : ℕ → ℝ := fun k ↦ Nat.casesOn k (r₀ 0) r₀
  have hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by cases k <;> exact hr₀ _
  let L := fun n ↦ cesaroDilationOp hα.le r hr n
  let L₀ := fun n ↦ littleCesaroDilationOp hα r hr n
  have hcoe := coe_littleCesaroDilationOp_apply hα r hr
  refine ⟨r, hr, (Filter.tendsto_add_atTop_iff_nat 1).mp hlim₀, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun hα1 ↦ ?_, ?_, ?_⟩
  · simp only [wirtingerDiffBallSup_def, littleWirtingerDiffBallSup_def]
    have hm0 : 0 ≤ max 1 ((1 - t ^ 2) ^ (-α)) := zero_le_one.trans (le_max_left _ _)
    exact tendsto_pair_zero
      (fun g z ↦ ‖planarWirtingerDeriv g z‖ + ‖planarWirtingerDerivBar g z‖)
      (closedBall (0 : ℂ) t) L L₀ hcoe (fun _ _ _ ↦ by positivity) (by positivity)
      (fun g _ hz ↦ wirtinger_pt_bound α g ht hz) (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hwirt₀ t ht ε hε
        exact ⟨N, fun m hm f hf z hz ↦ by
          rw [_root_.sub_apply, ContinuousLinearMap.id_apply]; dsimp only [L]
          rw [cesaroDilationOp_succ]; exact hN m hm f hf z hz⟩)
  · simp only [valDiffBallSup_def, littleValDiffBallSup_def]
    have hm0 : 0 ≤ max 1 ((1 - t ^ 2) ^ (-α)) := zero_le_one.trans (le_max_left _ _)
    exact tendsto_pair_zero (fun g z ↦ ‖g z‖) (closedBall (0 : ℂ) t) L L₀ hcoe
      (fun _ _ _ ↦ norm_nonneg _) (add_nonneg zero_le_one (mul_nonneg ht.1 hm0))
      (fun g _ hz ↦ g.norm_apply_le_of_mem_closedBall ht.1 ht.2 hz) (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hval₀ t ht ε hε
        exact ⟨N, fun m hm f hf z hz ↦ by
          rw [_root_.sub_apply, ContinuousLinearMap.id_apply]; dsimp only [L]
          rw [cesaroDilationOp_succ]; exact hN m hm f hf z hz⟩)
  · simp only [valDiffDiscSup_def, littleValDiffDiscSup_def]
    have h1mα : 0 < 1 - α := sub_pos.mpr hα1
    exact tendsto_pair_zero (fun g z ↦ ‖g z‖) (ball (0 : ℂ) 1) L L₀ hcoe
      (fun _ _ _ ↦ norm_nonneg _) (by positivity)
      (fun g _ hz ↦ g.norm_apply_le_of_lt_one hα hα1 hz) (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hdisc₀ hα1 ε hε
        exact ⟨N, fun m hm f hf z hz ↦ by
          rw [_root_.sub_apply, ContinuousLinearMap.id_apply]; dsimp only [L]
          rw [cesaroDilationOp_succ]; exact hN m hm f hf z hz⟩)
  · rw [← limsup_nat_add_one]; simpa only [cesaroDilationOp_succ] using hls
  · rw [← limsup_nat_add_one]; simpa only [littleCesaroDilationOp_succ] using hls₀

/-- Unified Cesàro radial approximation theorem for all `0 < α` on `HB(α)` and `HB₀(α)`. -/
theorem exists_cesaroDilationOp_pos {α : ℝ} (hα : 0 < α) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1, Tendsto r atTop (𝓝 1) ∧
      (∀ n, IsCompactOperator (cesaroDilationOp hα.le r hr n) ∧
        IsCompactOperator (littleCesaroDilationOp hα r hr n)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ wirtingerDiffBallSup α (cesaroDilationOp hα.le r hr n) t) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleWirtingerDiffBallSup α (littleCesaroDilationOp hα r hr n) t)
          atTop (𝓝 0)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ valDiffBallSup α (cesaroDilationOp hα.le r hr n) t) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleValDiffBallSup α (littleCesaroDilationOp hα r hr n) t)
          atTop (𝓝 0)) ∧
      (Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) -
          cesaroDilationOp hα.le r hr n‖) atTop ≤ 1 ∧
        Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
          littleCesaroDilationOp hα r hr n‖) atTop ≤ 1) := by
  obtain ⟨r, hr, hlim, hwirt, hval, _, hls, hls₀⟩ := exists_cesaroDilationOp_core hα
  exact ⟨r, hr, hlim, fun n ↦ ⟨isCompactOperator_cesaroDilationOp hα r hr n,
    isCompactOperator_littleCesaroDilationOp hα r hr n⟩, hwirt, hval, ⟨hls, hls₀⟩⟩

/-- Cesàro radial approximation for `0 < α < 1`: compact averages `L_n` satisfy interior Wirtinger
convergence, global uniform convergence on the unit disc, and `limsup ‖I - L_n‖ ≤ 1`. -/
theorem exists_cesaroDilationOp_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1, Tendsto r atTop (𝓝 1) ∧
      (∀ n, IsCompactOperator (cesaroDilationOp hα0.le r hr n) ∧
        IsCompactOperator (littleCesaroDilationOp hα0 r hr n)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ wirtingerDiffBallSup α (cesaroDilationOp hα0.le r hr n) t) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleWirtingerDiffBallSup α (littleCesaroDilationOp hα0 r hr n) t)
          atTop (𝓝 0)) ∧
      (Tendsto (fun n ↦ valDiffDiscSup α (cesaroDilationOp hα0.le r hr n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleValDiffDiscSup α (littleCesaroDilationOp hα0 r hr n)) atTop (𝓝 0)) ∧
      (Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) -
          cesaroDilationOp hα0.le r hr n‖) atTop ≤ 1 ∧
        Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
          littleCesaroDilationOp hα0 r hr n‖) atTop ≤ 1) := by
  obtain ⟨r, hr, hlim, hwirt, _, hdisc, hls, hls₀⟩ := exists_cesaroDilationOp_core hα0
  exact ⟨r, hr, hlim, fun n ↦ ⟨isCompactOperator_cesaroDilationOp hα0 r hr n,
    isCompactOperator_littleCesaroDilationOp hα0 r hr n⟩, hwirt, hdisc hα1, ⟨hls, hls₀⟩⟩

/-- Cesàro radial approximation for `α = 1`: compact averages `L_n` satisfy interior Wirtinger
convergence, exact logarithmic boundary-tail limit `1 / 2` (`≤ 1`) for every `s ∈ (0, 1)`,
interior uniform value convergence, and `limsup ‖I - L_n‖ ≤ 1`. -/
theorem exists_cesaroDilationOp_one :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1, Tendsto r atTop (𝓝 1) ∧
      (∀ n, IsCompactOperator (cesaroDilationOp zero_le_one r hr n) ∧
        IsCompactOperator (littleCesaroDilationOp one_pos r hr n)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ wirtingerDiffBallSup 1 (cesaroDilationOp zero_le_one r hr n) t)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleWirtingerDiffBallSup 1 (littleCesaroDilationOp one_pos r hr n) t)
          atTop (𝓝 0)) ∧
      ((∀ s ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun n ↦ logTailDiffSup (cesaroDilationOp zero_le_one r hr n) s)
            atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun n ↦ littleLogTailDiffSup (littleCesaroDilationOp one_pos r hr n) s)
            atTop (𝓝 (1 / 2))) ∧
        (∀ s ∈ Ico (0 : ℝ) 1,
          Tendsto (fun n ↦ valDiffBallSup 1 (cesaroDilationOp zero_le_one r hr n) s) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ littleValDiffBallSup 1 (littleCesaroDilationOp one_pos r hr n) s)
            atTop (𝓝 0))) ∧
      (Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace 1) -
          cesaroDilationOp zero_le_one r hr n‖) atTop ≤ 1 ∧
        Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace 1) -
          littleCesaroDilationOp one_pos r hr n‖) atTop ≤ 1) := by
  obtain ⟨r, hr, hlim, hwirt, hval, _, hls, hls₀⟩ := exists_cesaroDilationOp_core one_pos
  exact ⟨r, hr, hlim, fun n ↦ ⟨isCompactOperator_cesaroDilationOp one_pos r hr n,
    isCompactOperator_littleCesaroDilationOp one_pos r hr n⟩, hwirt,
    ⟨fun s hs ↦ tendsto_logTailDiffSup_half r hr (fun t ht ↦ (hval t ht).1) hls hs, hval⟩,
    ⟨hls, hls₀⟩⟩

/-- Logarithmic tail limit bound `≤ 1` for `α = 1` on `s ∈ [s₀, 1)` close to `1`. -/
theorem exists_cesaroDilationOp_one_tail_le_one :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1, Tendsto r atTop (𝓝 1) ∧
      ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ico s₀ 1,
        (∃ l ≤ (1 : ℝ),
          Tendsto (fun n ↦ logTailDiffSup (cesaroDilationOp zero_le_one r hr n) s) atTop (𝓝 l)) ∧
        (∃ l₀ ≤ (1 : ℝ),
          Tendsto (fun n ↦ littleLogTailDiffSup (littleCesaroDilationOp one_pos r hr n) s)
            atTop (𝓝 l₀)) := by
  obtain ⟨r, hr, hlim, _, _, ⟨htail, _⟩, _⟩ := exists_cesaroDilationOp_one
  refine ⟨r, hr, hlim, 1 / 2, ⟨by norm_num, by norm_num⟩, fun s hs ↦ ?_⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩
  exact ⟨⟨1 / 2, by norm_num, (htail s hs').1⟩, ⟨1 / 2, by norm_num, (htail s hs').2⟩⟩

/-- Cesàro radial approximation for `1 < α`: compact averages `L_n` satisfy interior Wirtinger
convergence, interior uniform value convergence, and `limsup ‖I - L_n‖ ≤ 1`. -/
theorem exists_cesaroDilationOp_gt_one {α : ℝ} (hα : 1 < α) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1, Tendsto r atTop (𝓝 1) ∧
      (∀ n, IsCompactOperator (cesaroDilationOp (zero_lt_one.trans hα).le r hr n) ∧
        IsCompactOperator (littleCesaroDilationOp (zero_lt_one.trans hα) r hr n)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ wirtingerDiffBallSup α
          (cesaroDilationOp (zero_lt_one.trans hα).le r hr n) s) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleWirtingerDiffBallSup α
          (littleCesaroDilationOp (zero_lt_one.trans hα) r hr n) s) atTop (𝓝 0)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun n ↦ valDiffBallSup α
          (cesaroDilationOp (zero_lt_one.trans hα).le r hr n) t) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ littleValDiffBallSup α
          (littleCesaroDilationOp (zero_lt_one.trans hα) r hr n) t) atTop (𝓝 0)) ∧
      (Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) -
          cesaroDilationOp (zero_lt_one.trans hα).le r hr n‖) atTop ≤ 1 ∧
        Filter.limsup (fun n ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
          littleCesaroDilationOp (zero_lt_one.trans hα) r hr n‖) atTop ≤ 1) :=
  exists_cesaroDilationOp_pos (zero_lt_one.trans hα)

end Papers.arxiv_2202_04326
