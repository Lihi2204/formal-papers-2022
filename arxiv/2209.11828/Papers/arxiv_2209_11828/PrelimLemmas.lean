module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Netillard, "Almost bi-Lipschitz
   embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I.
   Ostrovskii", arXiv:2209.11828, https://arxiv.org/abs/2209.11828. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.MazurFDD
public import Papers.arxiv_2209_11828.Defs

/-!
# Preliminary Lemmas and FDD Block Projections

This module formalizes the two preliminary lemmas in Section 3 of `arXiv:2209.11828` together
with the dyadic threshold sequence `σ(-m)` and the single-block FDD projections `Π_j` and
`Q_{k,n}` used in the proof of Theorem `P872`:

* `lemma_L123` (Lemma 3.1, `main.tex:342-343`): logarithmic dyadic majorization
  `φ(t) ≤ 2^(μ(t))` by a continuous, strictly increasing bijection `μ : (0, ∞) → (-∞, 0)`.
* `gaugeThresh` (`main.tex:400, 478-503`): the dyadic scale sequence `s(m) = μ⁻¹(-m) > 0` for
  `m ≥ 1` and the dyadic interval partition `s(n + 1) ≤ t ≤ s(n)` for `0 < t < s(1)`.
* `lemma_L358` (Lemma 3.2, `main.tex:347-350`): Mazur's finite-dimensional decomposition (FDD)
  extraction with `d_BM(H_j, F_j) ≤ C` and projection norm bounds `‖P_j‖ ≤ 1 + γ`.
* `fddBlockProj` and `indexedBlockProj` (`main.tex:475-487`): the single-block FDD projections
  `Π_j` and `ℤ × ℕ`-indexed coordinate maps `Q_{k,n} = R_{k,n}⁻¹ ∘ Π_{e(k,n)}`.

## Main declarations

* `Papers.arxiv_2209_11828.lemma_L123`
* `Papers.arxiv_2209_11828.gaugeThresh`,
  `Papers.arxiv_2209_11828.gaugeThresh_pos`,
  `Papers.arxiv_2209_11828.apply_gaugeThresh`,
  `Papers.arxiv_2209_11828.exists_gaugeThresh_interval`
* `Papers.arxiv_2209_11828.lemma_L358`
* `Papers.arxiv_2209_11828.fddBlockProj`,
  `Papers.arxiv_2209_11828.indexedBlockProj`

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:342-343` (Lemma 3.1, ): `lemma_L123`.
* `main.tex:347-373` (Lemma 3.2, ): `lemma_L358`.
* `main.tex:400, 475-487`: `gaugeThresh`, `fddBlockProj`, `indexedBlockProj`.

## Formalization Notes

None.
-/

open Filter Set Topology

public section

namespace Papers.arxiv_2209_11828

section GaugeMajorization

/-- Lemma 3.1 (`main.tex:342-343`, ): for any continuous function
`φ : [0, ∞) → [0, 1)` such that `φ 0 = 0` and `φ t > 0` for all `t > 0`, there exists a
continuous, non-decreasing (in fact strictly increasing), surjective function
`μ : (0, ∞) → (-∞, 0)` such that `φ t ≤ 2 ^ (μ t)` for all `t > 0`. -/
theorem lemma_L123 {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ici 0)) (hzero : φ 0 = 0)
    (hpos : ∀ t : ℝ, 0 < t → 0 < φ t ∧ φ t < 1) :
    ∃ μ : ℝ → ℝ,
      ContinuousOn μ (Set.Ioi 0) ∧
      MonotoneOn μ (Set.Ioi 0) ∧
      StrictMonoOn μ (Set.Ioi 0) ∧
      Set.BijOn μ (Set.Ioi 0) (Set.Iio 0) ∧
      Set.SurjOn μ (Set.Ioi 0) (Set.Iio 0) ∧
      ∀ t : ℝ, 0 < t → φ t ≤ (2 : ℝ) ^ (μ t) := by
  have hgauge : Metric.IsAlmostBiLipschitzGauge φ :=
    Metric.isAlmostBiLipschitzGauge_iff.mpr ⟨hcont, hzero, hpos⟩
  obtain ⟨μ, hμ_cont, hμ_strict, hμ_bij, hμ_maj⟩ :=
    Metric.exists_logTwo_majorant_of_isAlmostBiLipschitzGauge hgauge
  exact ⟨μ, hμ_cont, hμ_strict.monotoneOn, hμ_strict, hμ_bij, hμ_bij.surjOn, hμ_maj⟩

/-- Dyadic threshold sequence `s(m) = μ⁻¹(-m) > 0` for `m ≥ 1` (`main.tex:400, 478`). -/
noncomputable def gaugeThresh (μ : ℝ → ℝ) (hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0))
    (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then
    Classical.choose (hμ_bij.surjOn (show (-(m : ℝ)) ∈ Set.Iio 0 by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      simp [Set.mem_Iio, hm_pos]))
  else 1

/-- Boundary value `gaugeThresh μ hμ_bij 0 = 1`. -/
theorem gaugeThresh_zero (μ : ℝ → ℝ) (hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)) :
    gaugeThresh μ hμ_bij 0 = 1 := by
  simp [gaugeThresh]

/-- Positivity of `gaugeThresh μ hμ_bij m` for `m ≥ 1`. -/
theorem gaugeThresh_pos {μ : ℝ → ℝ} {hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)}
    {m : ℕ} (hm : 1 ≤ m) : 0 < gaugeThresh μ hμ_bij m := by
  simp only [gaugeThresh, hm, ↓reduceDIte]
  exact (Classical.choose_spec (hμ_bij.surjOn (show (-(m : ℝ)) ∈ Set.Iio 0 by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp [Set.mem_Iio, hm_pos]))).1

/-- Evaluation `μ (gaugeThresh μ hμ_bij m) = -m` for `m ≥ 1`. -/
theorem apply_gaugeThresh {μ : ℝ → ℝ} {hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)}
    {m : ℕ} (hm : 1 ≤ m) : μ (gaugeThresh μ hμ_bij m) = -(m : ℝ) := by
  simp only [gaugeThresh, hm, ↓reduceDIte]
  exact (Classical.choose_spec (hμ_bij.surjOn (show (-(m : ℝ)) ∈ Set.Iio 0 by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp [Set.mem_Iio, hm_pos]))).2

/-- Monotonicity comparison via `μ`: `gaugeThresh μ hμ_bij m ≤ t` iff `-m ≤ μ t` for `t > 0` and
`m ≥ 1`. -/
theorem gaugeThresh_le_iff {μ : ℝ → ℝ} {hμ_strict : StrictMonoOn μ (Set.Ioi 0)}
    {hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)}
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    gaugeThresh μ hμ_bij m ≤ t ↔ -(m : ℝ) ≤ μ t := by
  have hs_pos : 0 < gaugeThresh μ hμ_bij m := gaugeThresh_pos hm
  rw [← apply_gaugeThresh (hμ_bij := hμ_bij) hm]
  exact (hμ_strict.le_iff_le hs_pos ht).symm

/-- Reversed monotonicity comparison via `μ`: `t ≤ gaugeThresh μ hμ_bij m` iff `μ t ≤ -m` for
`t > 0` and `m ≥ 1`. -/
theorem le_gaugeThresh_iff {μ : ℝ → ℝ} {hμ_strict : StrictMonoOn μ (Set.Ioi 0)}
    {hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)}
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    t ≤ gaugeThresh μ hμ_bij m ↔ μ t ≤ -(m : ℝ) := by
  have hs_pos : 0 < gaugeThresh μ hμ_bij m := gaugeThresh_pos hm
  rw [← apply_gaugeThresh (hμ_bij := hμ_bij) hm]
  exact (hμ_strict.le_iff_le ht hs_pos).symm

/-- Strict comparison via `μ`: `t < gaugeThresh μ hμ_bij m` iff `μ t < -m` for `t > 0` and
`m ≥ 1`. -/
theorem lt_gaugeThresh_iff {μ : ℝ → ℝ} {hμ_strict : StrictMonoOn μ (Set.Ioi 0)}
    {hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)}
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    t < gaugeThresh μ hμ_bij m ↔ μ t < -(m : ℝ) := by
  rw [← not_le, ← not_le]
  exact not_congr (gaugeThresh_le_iff (hμ_strict := hμ_strict) (hμ_bij := hμ_bij) hm ht)

/-- Dyadic interval localization (`main.tex:477-479`): any `t > 0` with `t < gaugeThresh μ hμ_bij 1`
lies in `[gaugeThresh μ hμ_bij (m + 1), gaugeThresh μ hμ_bij m]` for some `m ≥ 1`, equivalently
`-(m + 1) ≤ μ t ≤ -m`. -/
theorem exists_gaugeThresh_interval {μ : ℝ → ℝ} {hμ_strict : StrictMonoOn μ (Set.Ioi 0)}
    {hμ_bij : Set.BijOn μ (Set.Ioi 0) (Set.Iio 0)}
    {t : ℝ} (ht : 0 < t) (ht1 : t < gaugeThresh μ hμ_bij 1) :
    ∃ m : ℕ, 1 ≤ m ∧
      gaugeThresh μ hμ_bij (m + 1) ≤ t ∧ t ≤ gaugeThresh μ hμ_bij m ∧
      -((m + 1 : ℕ) : ℝ) ≤ μ t ∧ μ t ≤ -(m : ℝ) := by
  have hμt_lt : μ t < -(1 : ℝ) := by
    simpa using (lt_gaugeThresh_iff (hμ_strict := hμ_strict) (hμ_bij := hμ_bij) le_rfl ht).mp ht1
  have hpos : 0 < -μ t := by linarith
  let m : ℕ := Nat.floor (-μ t)
  have hm_le : (m : ℝ) ≤ -μ t := Nat.floor_le hpos.le
  have hlt_m1 : -μ t < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (-μ t)
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hlow : -((m + 1 : ℕ) : ℝ) ≤ μ t := by linarith
  have hhigh : μ t ≤ -(m : ℝ) := by linarith
  refine ⟨m, hm_ge1, ?_, ?_, hlow, hhigh⟩
  · exact (gaugeThresh_le_iff (hμ_strict := hμ_strict) (hμ_bij := hμ_bij)
      (Nat.le_add_left 1 m) ht).mpr (by simpa [Nat.add_comm] using hlow)
  · exact (le_gaugeThresh_iff (hμ_strict := hμ_strict) (hμ_bij := hμ_bij) hm_ge1 ht).mpr hhigh

end GaugeMajorization

section MazurFDDLemma

/-- Lemma 3.2 (`main.tex:347-350`, ): if `X` is `C`-crudely finitely representable
in the closed finite-codimensional subspaces of a Banach space `Y`, then for every `γ > 0` and
sequence `(F_j)` of finite-dimensional subspaces of `X`, there exist finite-dimensional subspaces
`(H_j)` of `Y` with `d_BM(H_j, F_j) ≤ C` and linear isomorphisms `R_j : F_j ≃L[ℝ] H_j`
(`‖R_j‖ ≤ 1`, `‖R_j⁻¹‖ < C`) forming an FDD of `Z = (⨆ j, H_j).topologicalClosure` with projections
`P_j` onto `⨆ i ≤ j, H_i` satisfying `‖P_j‖ ≤ 1 + γ`. -/
theorem lemma_L358 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {C : ℝ} (hC : 1 < C)
    (hXY : ∀ Z : Submodule ℝ Y, IsClosed (Z : Set Y) → Z.CoFG →
      IsCrudeFinitelyRepresentableWith ℝ C X Z)
    {γ : ℝ} (hγ : 0 < γ)
    (F : ℕ → Submodule ℝ X) (hF : ∀ j, FiniteDimensional ℝ (F j)) :
    ∃ (H : ℕ → Submodule ℝ Y) (R : ∀ j, F j ≃L[ℝ] H j)
      (Ztail : ℕ → Submodule ℝ Y)
      (P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)),
      (∀ j, FiniteDimensional ℝ (H j)) ∧
      (∀ j, TauCeti.banachMazurDist ℝ (H j) (F j) ≤ C) ∧
      (∀ j, ‖(R j : F j →L[ℝ] H j)‖ ≤ 1 ∧ ‖((R j).symm : H j →L[ℝ] F j)‖ < C) ∧
      (∀ j, IsClosed (Ztail j : Set Y) ∧ (Ztail j).CoFG ∧ H j ≤ Ztail j ∧
        Ztail (j + 1) ≤ Ztail j ∧
        ∀ y ∈ ⨆ i ≤ j, H i, ∀ z ∈ Ztail (j + 1), ‖y‖ ≤ (1 + γ) * ‖y + z‖) ∧
      (∀ j, ‖P j‖ ≤ 1 + γ) ∧
      (∀ j x, x ∈ ⨆ i ≤ j, H i →
        ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩) ∧
      (∀ j (z : (⨆ j, H j).topologicalClosure),
        ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i) ∧
      (∀ j k : ℕ, P j ∘L P k = P (min j k)) ∧
      (∀ j (z : (⨆ j, H j).topologicalClosure),
        P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure) ∧
      (∀ z : (⨆ j, H j).topologicalClosure, Tendsto (fun j ↦ P j z) atTop (𝓝 z)) := by
  obtain ⟨H, R, Ztail, P, hH_fin, hR_bounds, hZtail, hP_norm, hP_fix, hP_ran, hP_comp, hP_ker,
    hP_lim⟩ := NormedSpace.exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof hC hXY hγ F hF
  refine ⟨H, R, Ztail, P, hH_fin, fun j ↦ ?_, hR_bounds, hZtail, hP_norm, hP_fix, hP_ran, hP_comp,
    hP_ker, hP_lim⟩
  have h1 : ‖((R j).symm : H j →L[ℝ] F j)‖ * ‖(R j : F j →L[ℝ] H j)‖ ≤ C * 1 :=
    mul_le_mul (hR_bounds j).2.le (hR_bounds j).1 (norm_nonneg _) (by linarith)
  exact (TauCeti.banachMazurDist_le (R j).symm).trans (by simpa using h1)

/-- Single-block FDD projection `Π_0 = P_0` and `Π_{j+1} = P_{j+1} - P_j` (`main.tex:475`). -/
noncomputable def fddBlockProj {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : ℕ → Z →L[ℝ] Z) : ℕ → Z →L[ℝ] Z
  | 0 => P 0
  | j + 1 => P (j + 1) - P j

/-- Operator norm bound `‖Π_j‖ ≤ 2 * (1 + γ)` for single-block FDD projections. -/
theorem norm_fddBlockProj_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : ℕ → Z →L[ℝ] Z} {γ : ℝ} (hγ : 0 < γ) (hP_norm : ∀ j, ‖P j‖ ≤ 1 + γ) (j : ℕ) :
    ‖fddBlockProj P j‖ ≤ 2 * (1 + γ) := by
  cases j with
  | zero =>
    simp only [fddBlockProj]
    linarith [hP_norm 0]
  | succ k =>
    simp only [fddBlockProj]
    calc ‖P (k + 1) - P k‖ ≤ ‖P (k + 1)‖ + ‖P k‖ := norm_sub_le _ _
      _ ≤ (1 + γ) + (1 + γ) := add_le_add (hP_norm (k + 1)) (hP_norm k)
      _ = 2 * (1 + γ) := by ring

/-- `Π_j` acts as the identity on the `j`-th FDD block `H_j`. -/
theorem fddBlockProj_apply_mem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℕ → Submodule ℝ Y}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    (j : ℕ) {y : Y} (hy : y ∈ H j) (hyZ : y ∈ (⨆ m, H m).topologicalClosure) :
    fddBlockProj P j ⟨y, hyZ⟩ = ⟨y, hyZ⟩ := by
  have hy_le_j : y ∈ ⨆ i ≤ j, H i :=
    Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem le_rfl hy)
  cases j with
  | zero =>
    exact hP_fix 0 y hy_le_j hyZ
  | succ k =>
    simp only [fddBlockProj, sub_apply]
    have h1 : P (k + 1) ⟨y, hyZ⟩ = ⟨y, hyZ⟩ := hP_fix (k + 1) y hy_le_j hyZ
    have h2 : P k ⟨y, hyZ⟩ = 0 := by
      refine (hP_ker k ⟨y, hyZ⟩).mpr ?_
      exact (⨆ i > k, H i).le_topologicalClosure
        (Submodule.mem_iSup_of_mem (k + 1) (Submodule.mem_iSup_of_mem (Nat.lt_succ_self k) hy))
    rw [h1, h2, sub_zero]

/-- `Π_j` annihilates every FDD block `H_i` with `i ≠ j`. -/
theorem fddBlockProj_apply_mem_of_ne {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℕ → Submodule ℝ Y}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    {i j : ℕ} (hij : i ≠ j) {y : Y} (hy : y ∈ H i)
    (hyZ : y ∈ (⨆ m, H m).topologicalClosure) :
    fddBlockProj P j ⟨y, hyZ⟩ = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
    have hik1 : i ≤ k + 1 := hik.trans (Nat.le_succ k)
    simp only [fddBlockProj, sub_apply]
    rw [hP_fix (k + 1) y (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hik1 hy)) hyZ,
      hP_fix k y (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hik hy)) hyZ, sub_self]
  · exact absurd rfl hij
  · have hy_gt_j :
        (⟨y, hyZ⟩ : (⨆ m, H m).topologicalClosure).1 ∈ (⨆ m > j, H m).topologicalClosure :=
      (⨆ m > j, H m).le_topologicalClosure
        (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hgt hy))
    have hPj : P j ⟨y, hyZ⟩ = 0 := (hP_ker j ⟨y, hyZ⟩).mpr hy_gt_j
    cases j with
    | zero => exact hPj
    | succ k =>
      have hgt' : k < i := (Nat.lt_succ_self k).trans hgt
      have hy_gt_k :
          (⟨y, hyZ⟩ : (⨆ m, H m).topologicalClosure).1 ∈ (⨆ m > k, H m).topologicalClosure :=
        (⨆ m > k, H m).le_topologicalClosure
          (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hgt' hy))
      simp only [fddBlockProj, sub_apply, hPj,
        (hP_ker k ⟨y, hyZ⟩).mpr hy_gt_k, sub_self]

/-- The image of `fddBlockProj P j` lands in the single block `H j`. -/
theorem fddBlockProj_mem_block {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℕ → Submodule ℝ Y}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    (j : ℕ) (z : (⨆ m, H m).topologicalClosure) :
    ((fddBlockProj P j z : (⨆ m, H m).topologicalClosure) : Y) ∈ H j := by
  cases j with
  | zero =>
    have h0 : ((P 0 z : (⨆ m, H m).topologicalClosure) : Y) ∈ ⨆ i ≤ 0, H i := hP_ran 0 z
    have hsup0 : (⨆ i ≤ 0, H i) = H 0 :=
      le_antisymm (iSup₂_le fun i hi ↦ by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact le_rfl)
        (le_iSup₂ (f := fun i _ ↦ H i) 0 (le_rfl : 0 ≤ 0))
    exact hsup0 ▸ h0
  | succ k =>
    have h1 : ((P (k + 1) z : (⨆ m, H m).topologicalClosure) : Y) ∈ ⨆ i ≤ k + 1, H i :=
      hP_ran (k + 1) z
    have hsup : (⨆ i ≤ k + 1, H i) = (⨆ i ≤ k, H i) ⊔ H (k + 1) := by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (sup_le (iSup₂_le fun i hi ↦ ?_) ?_)
      · rcases Nat.of_le_succ hi with hik | rfl
        · exact le_sup_of_le_left (le_iSup₂ (f := fun m _ ↦ H m) i hik)
        · exact le_sup_right
      · exact le_iSup₂ (f := fun m _ ↦ H m) i (Nat.le_succ_of_le hi)
      · exact le_iSup₂ (f := fun m _ ↦ H m) (k + 1) (le_rfl : k + 1 ≤ k + 1)
    rw [hsup] at h1
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    have hu_le : (⨆ i ≤ k, H i) ≤ ⨆ m, H m := iSup₂_le fun i _ ↦ le_iSup H i
    have hv_le : H (k + 1) ≤ ⨆ m, H m := le_iSup H (k + 1)
    have huZ : u ∈ (⨆ m, H m).topologicalClosure := (⨆ m, H m).le_topologicalClosure (hu_le hu)
    have hvZ : v ∈ (⨆ m, H m).topologicalClosure := (⨆ m, H m).le_topologicalClosure (hv_le hv)
    have hpz_eq : P (k + 1) z = ⟨u, huZ⟩ + ⟨v, hvZ⟩ := Subtype.ext huv.symm
    have hPk_u : P k ⟨u, huZ⟩ = ⟨u, huZ⟩ := hP_fix k u hu huZ
    have hPk_v : P k ⟨v, hvZ⟩ = 0 := by
      refine (hP_ker k ⟨v, hvZ⟩).mpr ?_
      exact (⨆ i > k, H i).le_topologicalClosure
        (Submodule.mem_iSup_of_mem (k + 1) (Submodule.mem_iSup_of_mem (Nat.lt_succ_self k) hv))
    have hPk_z : P k z = ⟨u, huZ⟩ := by
      have hc := congr_arg (fun T ↦ T z) (hP_comp k (k + 1))
      rw [min_eq_left (Nat.le_succ k)] at hc
      rw [← hc, ContinuousLinearMap.comp_apply, hpz_eq, map_add, hPk_u, hPk_v, add_zero]
    have hdiff : ((fddBlockProj P (k + 1) z : (⨆ m, H m).topologicalClosure) : Y) = v := by
      simp only [fddBlockProj, sub_apply, hpz_eq, hPk_z, add_sub_cancel_left]
    rwa [hdiff]

/-- Canonical bijection `ℤ × ℕ ≃ ℕ` used to index the `(k, n)`-family of FDD subspaces. -/
def pairIndexEquiv : ℤ × ℕ ≃ ℕ :=
  Denumerable.eqv (ℤ × ℕ)

/-- Single-block projection `Z →L[ℝ] H j` obtained by restricting `fddBlockProj P j` to its range
`H j`. -/
noncomputable def fddBlockRangeProj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℕ → Submodule ℝ Y}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    (j : ℕ) : ((⨆ m, H m).topologicalClosure) →L[ℝ] H j :=
  ((⨆ m, H m).topologicalClosure.subtypeL.comp (fddBlockProj P j)).codRestrict (H j)
    fun z ↦ fddBlockProj_mem_block hP_fix hP_ran hP_comp hP_ker j z

/-- Coordinate projection `Q_{k,n} = R_{k,n}⁻¹ ∘ Π_{e(k,n)}` from `Z` onto `F_{k,n}`
(`main.tex:475`). -/
noncomputable def indexedBlockProj {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℤ × ℕ → Submodule ℝ X} {H : ℕ → Submodule ℝ Y}
    (R : ∀ p : ℤ × ℕ, F p ≃L[ℝ] H (pairIndexEquiv p))
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    (p : ℤ × ℕ) : ((⨆ j, H j).topologicalClosure) →L[ℝ] F p :=
  ((R p).symm : H (pairIndexEquiv p) →L[ℝ] F p).comp
    (fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p))

/-- Operator norm bound `‖Q_{k,n}‖ ≤ 2 * C * (1 + γ)` (`main.tex:501`). -/
theorem norm_indexedBlockProj_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℤ × ℕ → Submodule ℝ X} {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, F p ≃L[ℝ] H (pairIndexEquiv p)}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    {C γ : ℝ} (hC : 1 < C) (hγ : 0 < γ)
    (hR_inv : ∀ p, ‖((R p).symm : H (pairIndexEquiv p) →L[ℝ] F p)‖ < C)
    (hP_norm : ∀ j, ‖P j‖ ≤ 1 + γ)
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    (p : ℤ × ℕ) :
    ‖indexedBlockProj R hP_fix hP_ran hP_comp hP_ker p‖ ≤ 2 * C * (1 + γ) := by
  have hγ1 : 0 ≤ 1 + γ := by linarith
  have hrng_norm :
      ‖fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p)‖ ≤ 2 * (1 + γ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    change ‖((fddBlockProj P (pairIndexEquiv p) z : (⨆ j, H j).topologicalClosure) : Y)‖ ≤ _
    rw [Submodule.norm_coe]
    calc ‖fddBlockProj P (pairIndexEquiv p) z‖
        ≤ ‖fddBlockProj P (pairIndexEquiv p)‖ * ‖z‖ := (fddBlockProj P _).le_opNorm z
      _ ≤ (2 * (1 + γ)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (norm_fddBlockProj_le hγ hP_norm _) (norm_nonneg z)
  calc ‖indexedBlockProj R hP_fix hP_ran hP_comp hP_ker p‖
      ≤ ‖((R p).symm : H (pairIndexEquiv p) →L[ℝ] F p)‖ *
          ‖fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * (2 * (1 + γ)) :=
        mul_le_mul (hR_inv p).le hrng_norm (norm_nonneg _) (by linarith)
    _ = 2 * C * (1 + γ) := by ring

/-- `Q_{k,n}` recovers `v` from `R_{k,n} v`. -/
theorem indexedBlockProj_apply_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℤ × ℕ → Submodule ℝ X} {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, F p ≃L[ℝ] H (pairIndexEquiv p)}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    (p : ℤ × ℕ) (v : F p)
    (hvZ : ((R p v : H (pairIndexEquiv p)) : Y) ∈ (⨆ j, H j).topologicalClosure) :
    indexedBlockProj R hP_fix hP_ran hP_comp hP_ker p
      ⟨((R p v : H (pairIndexEquiv p)) : Y), hvZ⟩ = v := by
  have h1 : fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p)
      ⟨((R p v : H (pairIndexEquiv p)) : Y), hvZ⟩ = R p v := by
    apply Subtype.ext
    change ((fddBlockProj P (pairIndexEquiv p)
      ⟨((R p v : H (pairIndexEquiv p)) : Y), hvZ⟩ : (⨆ j, H j).topologicalClosure) : Y) =
      (R p v : Y)
    rw [fddBlockProj_apply_mem hP_fix hP_ker (pairIndexEquiv p) (R p v).2 hvZ]
  change (R p).symm (fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p)
    ⟨((R p v : H (pairIndexEquiv p)) : Y), hvZ⟩) = v
  rw [h1, (R p).symm_apply_apply v]

/-- `Q_{k,n}` annihilates `H_{k',n'}` whenever `(k', n') ≠ (k, n)`. -/
theorem indexedBlockProj_apply_mem_of_ne {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℤ × ℕ → Submodule ℝ X} {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, F p ≃L[ℝ] H (pairIndexEquiv p)}
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    {p q : ℤ × ℕ} (hpq : q ≠ p) {y : Y} (hy : y ∈ H (pairIndexEquiv q))
    (hyZ : y ∈ (⨆ j, H j).topologicalClosure) :
    indexedBlockProj R hP_fix hP_ran hP_comp hP_ker p ⟨y, hyZ⟩ = 0 := by
  have h1 : fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p) ⟨y, hyZ⟩ = 0 := by
    apply Subtype.ext
    change ((fddBlockProj P (pairIndexEquiv p) ⟨y, hyZ⟩ : (⨆ j, H j).topologicalClosure) : Y) = 0
    rw [fddBlockProj_apply_mem_of_ne hP_fix hP_ker (pairIndexEquiv.injective.ne hpq) hy hyZ,
      Submodule.coe_zero]
  change (R p).symm (fddBlockRangeProj hP_fix hP_ran hP_comp hP_ker (pairIndexEquiv p) ⟨y, hyZ⟩) = 0
  rw [h1, map_zero]

end MazurFDDLemma

end Papers.arxiv_2209_11828

end
