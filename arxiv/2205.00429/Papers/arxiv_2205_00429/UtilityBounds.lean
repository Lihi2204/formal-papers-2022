module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Renato L. G. Cavalcante,
   Slawomir Stanczak, Martin Schubert, Ronald Boehnke, Wen Xu, "Closed-form max-min power
   control for some cellular and cell-free massive MIMO networks", arXiv:2205.00429 (v2),
   https://arxiv.org/abs/2205.00429. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00429.MaxMinPowerControl

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound and Asymptotic Tightness for Optimal Max-Min Utility

Formalizes Section II-C (Corollary 1, and
Remark 3) of Miretti, Cavalcante, Stańczak, Schubert, Böhnke, and Xu
(`arXiv:2205.00429v2`, `powercontrol_vtc22.tex:278-308`):

1. **Unscaled polyhedral monotone norm and transition point**:
   - `Papers.arxiv_2205_00429.unscaledConstraintNorm`: `‖p‖ := max_n a_nᵀ |p|`.
   - `Papers.arxiv_2205_00429.transitionPoint`: `p_T := ‖u‖ / ρ(M)` separating the
     noise-limited (`pMax < p_T`) and interference-limited (`pMax ≥ p_T`) regimes.
   - `Papers.arxiv_2205_00429.utilityUpperBound`: the piecewise upper bound
     `if p_T ≤ pMax then (ρ(M))⁻¹ else pMax / ‖u‖`.
2. **Non-asymptotic bounds and monotonicity**:
   - `Papers.arxiv_2205_00429.optimalUtility_le_div_unscaledNorm`: `tStar(pMax) ≤ pMax / ‖u‖`.
   - `Papers.arxiv_2205_00429.optimalUtility_lt_inv_perronRoot`: `tStar(pMax) < (ρ(M))⁻¹`.
   - `Papers.arxiv_2205_00429.optimalUtility_le_utilityUpperBound`: piecewise bound.
   - `Papers.arxiv_2205_00429.optimalUtility_mono`: monotonicity of `pMax ↦ tStar(pMax)` on
     `(0, ∞)`.
3. **Asymptotic tightness (`pMax → 0⁺` and `pMax → ∞`)**:
   - `Papers.arxiv_2205_00429.tendsto_optimalUtility_div_utilityUpperBound_zero` and
     `Papers.arxiv_2205_00429.tendsto_utilityUpperBound_sub_optimalUtility_zero`: both relative
     (`tStar(pMax) / bound(pMax) → 1`) and absolute (`bound(pMax) - tStar(pMax) → 0`) tightness as
     `pMax → 0⁺`.
   - `Papers.arxiv_2205_00429.tendsto_optimalUtility_atTop`,
     `Papers.arxiv_2205_00429.tendsto_optimalUtility_div_utilityUpperBound_atTop`, and
     `Papers.arxiv_2205_00429.tendsto_utilityUpperBound_sub_optimalUtility_atTop`: convergence
     `tStar(pMax) → (ρ(M))⁻¹`, relative tightness, and absolute tightness as `pMax → ∞`.
   - `Papers.arxiv_2205_00429.corollary_maxminbound`: combined Corollary 1 statement.

## Main declarations

* `Papers.arxiv_2205_00429.unscaledConstraintNorm`,
  `Papers.arxiv_2205_00429.transitionPoint`,
  `Papers.arxiv_2205_00429.utilityUpperBound`.
* `Papers.arxiv_2205_00429.optimalUtility_le_div_unscaledNorm`,
  `Papers.arxiv_2205_00429.optimalUtility_lt_inv_perronRoot`,
  `Papers.arxiv_2205_00429.optimalUtility_le_utilityUpperBound`,
  `Papers.arxiv_2205_00429.optimalUtility_mono`.
* `Papers.arxiv_2205_00429.tendsto_optimalUtility_div_utilityUpperBound_zero`,
  `Papers.arxiv_2205_00429.tendsto_utilityUpperBound_sub_optimalUtility_zero`,
  `Papers.arxiv_2205_00429.tendsto_optimalUtility_atTop`,
  `Papers.arxiv_2205_00429.corollary_maxminbound`.

## Source correspondence

Formalizes Section II-C of `arXiv:2205.00429v2` (`powercontrol_vtc22.tex:278-308`):

* Corollary 1, `\label{eq.tmax}` (`powercontrol_vtc22.tex:280-292`):
  `unscaledConstraintNorm`, `transitionPoint`, `utilityUpperBound`,
  `optimalUtility_le_utilityUpperBound`, `tendsto_optimalUtility_div_utilityUpperBound_zero`,
  `tendsto_optimalUtility_atTop`, `corollary_maxminbound`.
* Remark 3, `\label{remark.transition}` (`powercontrol_vtc22.tex:305-308`): `transitionPoint`,
  `utilityUpperBound_eq_min`, `optimalUtility_mono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00429

open Filter Set Topology
open scoped BigOperators Matrix

section UtilityBoundDefs

variable {ι κ : Type*}

/-- The unscaled monotone norm `‖p‖ := max_{n ∈ κ} a_nᵀ |p|` independent of `pMax`. -/
noncomputable def unscaledConstraintNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) : Seminorm ℝ (ι → ℝ) :=
  Optimization.polyhedralMaxSeminorm A hA

/-- Definitional expansion of `unscaledConstraintNorm`. -/
theorem unscaledConstraintNorm_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    unscaledConstraintNorm A hA = Optimization.polyhedralMaxSeminorm A hA := rfl

@[simp, grind =]
theorem unscaledConstraintNorm_apply [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (p : ι → ℝ) :
    unscaledConstraintNorm A hA p = Optimization.polyhedralMaxSeminorm A hA p := rfl

/-- Explicit maximum formula for `unscaledConstraintNorm` on a nonempty constraint index set. -/
theorem unscaledConstraintNorm_eq_sup' [Fintype ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (p : ι → ℝ) :
    unscaledConstraintNorm A hA p =
      Finset.univ.sup' Finset.univ_nonempty (fun n : κ ↦ ∑ k : ι, A k n * |p k|) :=
  Optimization.polyhedralMaxSeminorm_eq_sup' A hA p

/-- Scaling relation `‖p‖_⋆ = pMax⁻¹ * ‖p‖` between `constraintNorm` and
`unscaledConstraintNorm`. -/
theorem constraintNorm_eq_inv_mul_unscaledConstraintNorm [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (hA : ∀ i j, 0 ≤ A i j) {pMax : ℝ} (hpMax : 0 < pMax) (p : ι → ℝ) :
    constraintNorm A hA pMax hpMax p = pMax⁻¹ * unscaledConstraintNorm A hA p := rfl

/-- Under `PowerConstraintAssumption A 1`, `unscaledConstraintNorm A hA` is a monotone norm. -/
theorem isMonotoneNorm_unscaledConstraintNorm [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1) :
    Optimization.IsMonotoneNorm (unscaledConstraintNorm A hA) :=
  Optimization.isMonotoneNorm_polyhedralMaxSeminorm A hA
    ((powerConstraintAssumption_iff_exists_pos_entry hA zero_lt_one).mp hAssump)

/-- Positivity of `unscaledConstraintNorm A hA (scaledNoise b σ)` under
`PowerConstraintAssumption A 1`. -/
theorem unscaledConstraintNorm_scaledNoise_pos [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) :
    0 < unscaledConstraintNorm A hA (scaledNoise b σ) := by
  have hn := isMonotoneNorm_unscaledConstraintNorm hA hAssump
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact hn.apply_pos_of_ne_zero fun h0 ↦ (scaledNoise_pos hb hσ k₀).ne' (congrFun h0 k₀)

/-- Transition point `p_T := ‖u‖ / ρ(M)` between the noise-limited and interference-limited
regimes. -/
noncomputable def transitionPoint [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) : ℝ :=
  unscaledConstraintNorm A hA (scaledNoise b σ) / (scaledMatrix b C).perronRoot

/-- Definitional expansion of `transitionPoint`. -/
theorem transitionPoint_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) :
    transitionPoint A hA b C σ =
      unscaledConstraintNorm A hA (scaledNoise b σ) / (scaledMatrix b C).perronRoot := rfl

/-- Positivity of `transitionPoint` when `ρ(M) > 0` and `PowerConstraintAssumption A 1` holds. -/
theorem transitionPoint_pos [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k)
    (hρ : 0 < (scaledMatrix b C).perronRoot) :
    0 < transitionPoint A hA b C σ :=
  div_pos (unscaledConstraintNorm_scaledNoise_pos hA hAssump hb hσ) hρ

/-- Piecewise upper bound on the optimal max-min utility `tStar(pMax)`:
`1 / ρ(M)` when `pMax ≥ p_T`, and `pMax / ‖u‖` when `pMax < p_T`. -/
noncomputable def utilityUpperBound [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) : ℝ :=
  if transitionPoint A hA b C σ ≤ pMax then
    ((scaledMatrix b C).perronRoot)⁻¹
  else
    pMax / unscaledConstraintNorm A hA (scaledNoise b σ)

/-- Definitional expansion of `utilityUpperBound`. -/
theorem utilityUpperBound_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) :
    utilityUpperBound A hA b C σ pMax =
      if transitionPoint A hA b C σ ≤ pMax then
        ((scaledMatrix b C).perronRoot)⁻¹
      else
        pMax / unscaledConstraintNorm A hA (scaledNoise b σ) := rfl

/-- Equivalence of the piecewise `utilityUpperBound` with `min (ρ(M)⁻¹) (pMax / ‖u‖)`. -/
theorem utilityUpperBound_eq_min [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k)
    (hρ : 0 < (scaledMatrix b C).perronRoot) (pMax : ℝ) :
    utilityUpperBound A hA b C σ pMax =
      min ((scaledMatrix b C).perronRoot)⁻¹
        (pMax / unscaledConstraintNorm A hA (scaledNoise b σ)) := by
  have hu_pos : 0 < unscaledConstraintNorm A hA (scaledNoise b σ) :=
    unscaledConstraintNorm_scaledNoise_pos hA hAssump hb hσ
  rw [utilityUpperBound_def, transitionPoint_def]
  split_ifs with h
  · rw [min_eq_left]
    rw [div_le_iff₀ hρ] at h
    rw [le_div_iff₀ hu_pos]
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hρ.le)
    rw [mul_left_comm, inv_mul_cancel₀ hρ.ne', mul_one] at hmul
    linarith
  · push Not at h
    rw [min_eq_right]
    rw [lt_div_iff₀ hρ] at h
    rw [div_le_iff₀ hu_pos]
    have hmul := mul_le_mul_of_nonneg_left h.le (inv_nonneg.mpr hρ.le)
    rw [mul_left_comm, inv_mul_cancel₀ hρ.ne', mul_one] at hmul
    linarith

end UtilityBoundDefs

section UtilityBoundTheorems

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Noise-limited upper bound: `tStar(pMax) ≤ pMax / ‖u‖` for every `pMax > 0`. -/
theorem optimalUtility_le_div_unscaledNorm
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {pMax : ℝ} (hpMax : 0 < pMax) :
    optimalUtility A b C σ pMax ≤ pMax / unscaledConstraintNorm A hA (scaledNoise b σ) := by
  classical
  have hAssumpP := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hpMax).mp hAssump
  have hmain := existsUnique_isP2Solution_closedForm hA hb hC hσ hpMax hAssumpP
  set tStar := optimalUtility A b C σ pMax
  set pStar := optimalPower A b C σ pMax
  have htStar_pos : 0 < tStar := hmain.2.2.1
  have hpStar_pos : pStar ∈ posOrthant ι := hmain.2.2.2.1
  have hpStar_norm : unscaledConstraintNorm A hA pStar = pMax := by
    have h1 : pMax⁻¹ * unscaledConstraintNorm A hA pStar = 1 := hmain.2.2.2.2.1
    have h2 := congrArg (fun z : ℝ ↦ pMax * z) h1
    rwa [← mul_assoc, mul_inv_cancel₀ hpMax.ne', one_mul, mul_one] at h2
  have hpStar_fixed : pStar = tStar • (scaledMatrix b C *ᵥ pStar + scaledNoise b σ) :=
    hmain.2.1.1.2.2.1
  have hle_vec : ∀ k : ι, (tStar • scaledNoise b σ) k ≤ pStar k := fun k ↦ by
    have hk := congrFun hpStar_fixed k
    rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk
    have hMp : 0 ≤ (scaledMatrix b C *ᵥ pStar) k :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (scaledMatrix_nonneg hb hC k j) (hpStar_pos j).le
    rw [Pi.smul_apply, smul_eq_mul, hk]
    nlinarith
  have hn := isMonotoneNorm_unscaledConstraintNorm hA hAssump
  have hnorm_le : unscaledConstraintNorm A hA (tStar • scaledNoise b σ) ≤
      unscaledConstraintNorm A hA pStar :=
    hn.le_of_forall_le (fun k ↦ mul_nonneg htStar_pos.le (scaledNoise_pos hb hσ k).le)
      (posOrthant_subset_nonnegOrthant ι hpStar_pos) hle_vec
  rw [map_smul_eq_mul, Real.norm_of_nonneg htStar_pos.le, hpStar_norm] at hnorm_le
  exact (le_div_iff₀ (unscaledConstraintNorm_scaledNoise_pos hA hAssump hb hσ)).mpr hnorm_le

/-- Interference-limited strict upper bound: when `ρ(M) > 0`, `tStar(pMax) < (ρ(M))⁻¹` for every
`pMax > 0`. -/
theorem optimalUtility_lt_inv_perronRoot
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot)
    {pMax : ℝ} (hpMax : 0 < pMax) :
    optimalUtility A b C σ pMax < ((scaledMatrix b C).perronRoot)⁻¹ := by
  classical
  have hAssumpP := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hpMax).mp hAssump
  have hmain := existsUnique_isP2Solution_closedForm hA hb hC hσ hpMax hAssumpP
  exact (lt_inv_comm₀ hρ hmain.2.2.1).mp hmain.2.2.2.2.2.1

/-- Piecewise upper bound: when `ρ(M) > 0`, `optimalUtility A b C σ pMax` is bounded above by
`utilityUpperBound A hA b C σ pMax` for every `pMax > 0`. -/
theorem optimalUtility_le_utilityUpperBound
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot)
    {pMax : ℝ} (hpMax : 0 < pMax) :
    optimalUtility A b C σ pMax ≤ utilityUpperBound A hA b C σ pMax := by
  rw [utilityUpperBound_eq_min hA hAssump hb hσ hρ]
  exact le_min (optimalUtility_lt_inv_perronRoot hA hAssump hb hC hσ hρ hpMax).le
    (optimalUtility_le_div_unscaledNorm hA hAssump hb hC hσ hpMax)

/-- Monotonicity of optimal utility with respect to the power budget `pMax > 0`. -/
theorem optimalUtility_mono
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h12 : p₁ ≤ p₂) :
    optimalUtility A b C σ p₁ ≤ optimalUtility A b C σ p₂ := by
  classical
  have hp₂ : 0 < p₂ := hp₁.trans_le h12
  have hA1 := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hp₁).mp hAssump
  have hA2 := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hp₂).mp hAssump
  have hmain1 := existsUnique_isP2Solution_closedForm hA hb hC hσ hp₁ hA1
  have hmain2 := existsUnique_isP2Solution_closedForm hA hb hC hσ hp₂ hA2
  have hfeas2 : IsP2Feasible A hA b C σ p₂ hp₂
      (optimalUtility A b C σ p₁, optimalPower A b C σ p₁) := by
    refine ⟨hmain1.2.1.1.1, hmain1.2.1.1.2.1, hmain1.2.1.1.2.2.1, ?_⟩
    have hnorm1 : unscaledConstraintNorm A hA (optimalPower A b C σ p₁) = p₁ := by
      have h1 : p₁⁻¹ * unscaledConstraintNorm A hA (optimalPower A b C σ p₁) = 1 :=
        hmain1.2.2.2.2.1
      have h2 := congrArg (fun z : ℝ ↦ p₁ * z) h1
      rwa [← mul_assoc, mul_inv_cancel₀ hp₁.ne', one_mul, mul_one] at h2
    rw [constraintNorm_eq_inv_mul_unscaledConstraintNorm, hnorm1, inv_mul_le_iff₀ hp₂, mul_one]
    exact h12
  exact hmain2.2.1.2 _ hfeas2

omit [Nonempty ι] [Nonempty κ] in
private theorem exists_unscaledNorm_mulVec_bound
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    (M : Matrix ι ι ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ OrthantMonotone.nonnegOrthant ι,
      unscaledConstraintNorm A hA (M *ᵥ x) ≤ L * unscaledConstraintNorm A hA x := by
  classical
  have hn := isMonotoneNorm_unscaledConstraintNorm hA hAssump
  have hsingle_pos : ∀ j : ι, 0 < unscaledConstraintNorm A hA (Pi.single j (1 : ℝ)) := fun j ↦
    hn.apply_pos_of_ne_zero fun h0 ↦ by
      have := congrFun h0 j
      simp at this
  let L : ℝ := ∑ j : ι, (unscaledConstraintNorm A hA (Pi.single j (1 : ℝ)))⁻¹ *
    unscaledConstraintNorm A hA (fun i ↦ M i j)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (hsingle_pos j).le) (apply_nonneg _ _)
  have hsum_le : ∀ s : Finset ι, ∀ f : ι → (ι → ℝ),
      unscaledConstraintNorm A hA (∑ j ∈ s, f j) ≤
        ∑ j ∈ s, unscaledConstraintNorm A hA (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add (unscaledConstraintNorm A hA) _ _).trans (add_le_add_right ih _)
  refine ⟨L, hL_nn, fun x hx ↦ ?_⟩
  have hdecomp : M *ᵥ x = ∑ j : ι, x j • (fun i ↦ M i j) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hxj_le : ∀ j : ι,
      x j ≤ (unscaledConstraintNorm A hA (Pi.single j (1 : ℝ)))⁻¹ *
        unscaledConstraintNorm A hA x := fun j ↦ by
    have hle_vec : ∀ k : ι, (x j • Pi.single j (1 : ℝ)) k ≤ x k := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, hx k]
    have horth : x j • Pi.single j (1 : ℝ) ∈ OrthantMonotone.nonnegOrthant ι := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa using hx k
      · simp [hkj]
    have hmul : x j * unscaledConstraintNorm A hA (Pi.single j (1 : ℝ)) ≤
        unscaledConstraintNorm A hA x := by
      calc x j * unscaledConstraintNorm A hA (Pi.single j (1 : ℝ))
          = ‖x j‖ * unscaledConstraintNorm A hA (Pi.single j (1 : ℝ)) := by
              rw [Real.norm_of_nonneg (hx j)]
        _ = unscaledConstraintNorm A hA (x j • Pi.single j (1 : ℝ)) :=
              (map_smul_eq_mul (unscaledConstraintNorm A hA) (x j) _).symm
        _ ≤ unscaledConstraintNorm A hA x := hn.le_of_forall_le horth hx hle_vec
    exact (le_inv_mul_iff₀ (hsingle_pos j)).mpr (by simpa [mul_comm] using hmul)
  calc unscaledConstraintNorm A hA (M *ᵥ x)
      = unscaledConstraintNorm A hA (∑ j : ι, x j • (fun i ↦ M i j)) := by rw [hdecomp]
    _ ≤ ∑ j : ι, unscaledConstraintNorm A hA (x j • (fun i ↦ M i j)) := hsum_le _ _
    _ = ∑ j : ι, x j * unscaledConstraintNorm A hA (fun i ↦ M i j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul_eq_mul, Real.norm_of_nonneg (hx j)]
    _ ≤ ∑ j : ι, ((unscaledConstraintNorm A hA (Pi.single j (1 : ℝ)))⁻¹ *
          unscaledConstraintNorm A hA x) * unscaledConstraintNorm A hA (fun i ↦ M i j) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hxj_le j) (apply_nonneg _ _)
    _ = L * unscaledConstraintNorm A hA x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Asymptotic relative tightness as `pMax → 0⁺`: `tStar(pMax) / utilityUpperBound(pMax) → 1`. -/
theorem tendsto_optimalUtility_div_utilityUpperBound_zero
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot) :
    Tendsto
      (fun pMax ↦ optimalUtility A b C σ pMax / utilityUpperBound A hA b C σ pMax)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  set uNorm : ℝ := unscaledConstraintNorm A hA (scaledNoise b σ)
  have hu_pos : 0 < uNorm := unscaledConstraintNorm_scaledNoise_pos hA hAssump hb hσ
  have hpT_pos : 0 < transitionPoint A hA b C σ := transitionPoint_pos hA hAssump hb hσ hρ
  obtain ⟨L, hL_nn, hL_bound⟩ := exists_unscaledNorm_mulVec_bound hA hAssump (scaledMatrix b C)
  have hlower_tendsto :
      Tendsto (fun pMax : ℝ ↦ uNorm / (L * pMax + uNorm)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun pMax : ℝ ↦ uNorm / (L * pMax + uNorm)) 0 := by
      refine ContinuousAt.div continuousAt_const
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const) ?_
      simp [hu_pos.ne']
    have hval : uNorm / (L * 0 + uNorm) = 1 := by simp [hu_pos.ne']
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ pMax : ℝ in 𝓝[>] (0 : ℝ), 0 < pMax ∧ pMax < transitionPoint A hA b C σ := by
    have h1 : ∀ᶠ pMax : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < pMax := self_mem_nhdsWithin
    have h2 : ∀ᶠ pMax : ℝ in 𝓝[>] (0 : ℝ), pMax < transitionPoint A hA b C σ :=
      (eventually_lt_nhds hpT_pos).filter_mono nhdsWithin_le_nhds
    exact h1.and h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · refine hev_mem.mono fun pMax ⟨hpMax, hlt_pT⟩ ↦ ?_
    have hbd_eq : utilityUpperBound A hA b C σ pMax = pMax / uNorm := by
      simp [utilityUpperBound_def, not_le.mpr hlt_pT, uNorm]
    have hAssumpP := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hpMax).mp hAssump
    have hmain := existsUnique_isP2Solution_closedForm hA hb hC hσ hpMax hAssumpP
    set tStar := optimalUtility A b C σ pMax
    set pStar := optimalPower A b C σ pMax
    have htStar_pos : 0 < tStar := hmain.2.2.1
    have hpStar_norm : unscaledConstraintNorm A hA pStar = pMax := by
      have h1 : pMax⁻¹ * unscaledConstraintNorm A hA pStar = 1 := hmain.2.2.2.2.1
      have h2 := congrArg (fun z : ℝ ↦ pMax * z) h1
      rwa [← mul_assoc, mul_inv_cancel₀ hpMax.ne', one_mul, mul_one] at h2
    have htri : pMax ≤ tStar * (L * pMax + uNorm) := by
      have h1 : pMax = tStar * unscaledConstraintNorm A hA
          (scaledMatrix b C *ᵥ pStar + scaledNoise b σ) := by
        calc pMax = unscaledConstraintNorm A hA pStar := hpStar_norm.symm
          _ = unscaledConstraintNorm A hA
                (tStar • (scaledMatrix b C *ᵥ pStar + scaledNoise b σ)) :=
                congrArg (unscaledConstraintNorm A hA) hmain.2.1.1.2.2.1
          _ = tStar * unscaledConstraintNorm A hA
                (scaledMatrix b C *ᵥ pStar + scaledNoise b σ) := by
                rw [map_smul_eq_mul, Real.norm_of_nonneg htStar_pos.le]
      have h2 : unscaledConstraintNorm A hA (scaledMatrix b C *ᵥ pStar + scaledNoise b σ) ≤
          L * pMax + uNorm := by
        calc unscaledConstraintNorm A hA (scaledMatrix b C *ᵥ pStar + scaledNoise b σ)
            ≤ unscaledConstraintNorm A hA (scaledMatrix b C *ᵥ pStar) + uNorm :=
                map_add_le_add (unscaledConstraintNorm A hA) _ _
          _ ≤ L * unscaledConstraintNorm A hA pStar + uNorm :=
                add_le_add
                  (hL_bound pStar (posOrthant_subset_nonnegOrthant ι hmain.2.2.2.1)) le_rfl
          _ = L * pMax + uNorm := by rw [hpStar_norm]
      calc pMax = tStar * unscaledConstraintNorm A hA
              (scaledMatrix b C *ᵥ pStar + scaledNoise b σ) := h1
        _ ≤ tStar * (L * pMax + uNorm) := mul_le_mul_of_nonneg_left h2 htStar_pos.le
    have hden_pos : 0 < L * pMax + uNorm := by positivity
    rw [hbd_eq, div_div_eq_mul_div, div_le_div_iff₀ hden_pos hpMax]
    nlinarith
  · refine hev_mem.mono fun pMax ⟨hpMax, hlt_pT⟩ ↦ ?_
    have hbd_eq : utilityUpperBound A hA b C σ pMax = pMax / uNorm := by
      simp [utilityUpperBound_def, not_le.mpr hlt_pT, uNorm]
    rw [hbd_eq]
    exact (div_le_one (div_pos hpMax hu_pos)).mpr
      (optimalUtility_le_div_unscaledNorm hA hAssump hb hC hσ hpMax)

/-- Asymptotic absolute tightness as `pMax → 0⁺`: `utilityUpperBound(pMax) - tStar(pMax) → 0`. -/
theorem tendsto_utilityUpperBound_sub_optimalUtility_zero
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot) :
    Tendsto
      (fun pMax ↦ utilityUpperBound A hA b C σ pMax - optimalUtility A b C σ pMax)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  set uNorm : ℝ := unscaledConstraintNorm A hA (scaledNoise b σ)
  have hu_pos : 0 < uNorm := unscaledConstraintNorm_scaledNoise_pos hA hAssump hb hσ
  have hpT_pos : 0 < transitionPoint A hA b C σ := transitionPoint_pos hA hAssump hb hσ hρ
  have hupper_tendsto : Tendsto (fun pMax : ℝ ↦ pMax / uNorm) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun pMax : ℝ ↦ pMax / uNorm) 0 :=
      continuousAt_id.div_const uNorm
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ pMax : ℝ in 𝓝[>] (0 : ℝ), 0 < pMax ∧ pMax < transitionPoint A hA b C σ := by
    have h1 : ∀ᶠ pMax : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < pMax := self_mem_nhdsWithin
    have h2 : ∀ᶠ pMax : ℝ in 𝓝[>] (0 : ℝ), pMax < transitionPoint A hA b C σ :=
      (eventually_lt_nhds hpT_pos).filter_mono nhdsWithin_le_nhds
    exact h1.and h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · refine hev_mem.mono fun pMax ⟨hpMax, _⟩ ↦ ?_
    exact sub_nonneg.mpr (optimalUtility_le_utilityUpperBound hA hAssump hb hC hσ hρ hpMax)
  · refine hev_mem.mono fun pMax ⟨hpMax, hlt_pT⟩ ↦ ?_
    have hbd_eq : utilityUpperBound A hA b C σ pMax = pMax / uNorm := by
      simp [utilityUpperBound_def, not_le.mpr hlt_pT, uNorm]
    have hAssumpP := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hpMax).mp hAssump
    have htStar_pos : 0 < optimalUtility A b C σ pMax :=
      (existsUnique_isP2Solution_closedForm hA hb hC hσ hpMax hAssumpP).2.2.1
    rw [hbd_eq]
    linarith

/-- Asymptotic limit as `pMax → ∞`: `tStar(pMax) → (ρ(M))⁻¹`. -/
theorem tendsto_optimalUtility_atTop
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot) :
    Tendsto (fun pMax ↦ optimalUtility A b C σ pMax) atTop
      (𝓝 ((scaledMatrix b C).perronRoot)⁻¹) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ρ : ℝ := (scaledMatrix b C).perronRoot
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ
  set t : ℝ := max (ρ⁻¹ - ε / 2) (ρ⁻¹ / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have ht_lt : t < ρ⁻¹ := max_lt (by linarith) (by linarith)
  have ht_gt_sub : ρ⁻¹ - ε < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρ_lt_tinv : ρ < t⁻¹ := (lt_inv_comm₀ hρ ht_pos).mpr ht_lt
  have hM_nn : (scaledMatrix b C).IsEntrywiseNonneg := scaledMatrix_nonneg hb hC
  have hunit : IsUnit (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) :=
    Matrix.isUnit_smul_one_sub_of_perronRoot_lt hρ_lt_tinv
  have hinv_nn : (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C)⁻¹.IsEntrywiseNonneg :=
    Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hM_nn hρ_lt_tinv
  set p_t : ι → ℝ := (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C)⁻¹ *ᵥ scaledNoise b σ
  have hp_t_lin : (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) *ᵥ p_t = scaledNoise b σ := by
    have hmul : (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) *
        (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    calc (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) *ᵥ p_t
        = ((t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) *
            (t⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C)⁻¹) *ᵥ scaledNoise b σ := by
              rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix ι ι ℝ) *ᵥ scaledNoise b σ := by rw [hmul]
      _ = scaledNoise b σ := Matrix.one_mulVec _
  have hp_t_fixed : p_t = t • affineInterferenceMap b C σ p_t := by
    ext k
    have hk := congrFun hp_t_lin k
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hk
    rw [Pi.smul_apply, smul_eq_mul, affineInterferenceMap_apply, Pi.add_apply]
    have hmul := congrArg (fun z : ℝ ↦ t * z) hk
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hp_t_nn : ∀ k : ι, 0 ≤ p_t k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv_nn k j) (scaledNoise_pos hb hσ j).le
  have hp_t_pos : p_t ∈ posOrthant ι := fun k ↦ by
    have hk := congrFun hp_t_fixed k
    rw [Pi.smul_apply, smul_eq_mul, affineInterferenceMap_apply, Pi.add_apply] at hk
    have hMp : 0 ≤ (scaledMatrix b C *ᵥ p_t) k :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (scaledMatrix_nonneg hb hC k j) (hp_t_nn j)
    rw [hk]
    exact mul_pos ht_pos (by linarith [scaledNoise_pos hb hσ k])
  set P : ℝ := max (unscaledConstraintNorm A hA p_t) 1
  refine ⟨P, fun pMax hpMax_ge ↦ ?_⟩
  have hpMax_pos : 0 < pMax :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hpMax_ge
  have hAssumpP := (powerConstraintAssumption_iff_of_pos hA zero_lt_one hpMax_pos).mp hAssump
  have hmain := existsUnique_isP2Solution_closedForm hA hb hC hσ hpMax_pos hAssumpP
  have hfeas : IsP2Feasible A hA b C σ pMax hpMax_pos (t, p_t) := by
    refine ⟨ht_pos.le, hp_t_pos, hp_t_fixed, ?_⟩
    rw [constraintNorm_eq_inv_mul_unscaledConstraintNorm, inv_mul_le_iff₀ hpMax_pos, mul_one]
    exact (le_max_left _ _).trans hpMax_ge
  have hge_t : t ≤ optimalUtility A b C σ pMax := hmain.2.1.2 (t, p_t) hfeas
  have hlt_inv : optimalUtility A b C σ pMax < ρ⁻¹ :=
    optimalUtility_lt_inv_perronRoot hA hAssump hb hC hσ hρ hpMax_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Asymptotic relative tightness as `pMax → ∞`: `tStar(pMax) / utilityUpperBound(pMax) → 1`. -/
theorem tendsto_optimalUtility_div_utilityUpperBound_atTop
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot) :
    Tendsto
      (fun pMax ↦ optimalUtility A b C σ pMax / utilityUpperBound A hA b C σ pMax)
      atTop (𝓝 1) := by
  have hlim := tendsto_optimalUtility_atTop hA hAssump hb hC hσ hρ
  have hdiv : Tendsto
      (fun pMax ↦ optimalUtility A b C σ pMax / ((scaledMatrix b C).perronRoot)⁻¹)
      atTop (𝓝 1) := by
    have h1 := hlim.div_const ((scaledMatrix b C).perronRoot)⁻¹
    rwa [div_self (inv_pos.mpr hρ).ne'] at h1
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (transitionPoint A hA b C σ)] with pMax hpMax
  simp [utilityUpperBound_def, hpMax]

/-- Asymptotic absolute tightness as `pMax → ∞`: `utilityUpperBound(pMax) - tStar(pMax) → 0`. -/
theorem tendsto_utilityUpperBound_sub_optimalUtility_atTop
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot) :
    Tendsto
      (fun pMax ↦ utilityUpperBound A hA b C σ pMax - optimalUtility A b C σ pMax)
      atTop (𝓝 0) := by
  have hlim := tendsto_optimalUtility_atTop hA hAssump hb hC hσ hρ
  have hsub : Tendsto
      (fun pMax ↦ ((scaledMatrix b C).perronRoot)⁻¹ - optimalUtility A b C σ pMax)
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ((scaledMatrix b C).perronRoot)⁻¹)).sub hlim
    rwa [sub_self] at h1
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (transitionPoint A hA b C σ)] with pMax hpMax
  simp [utilityUpperBound_def, hpMax]

/-- Assuming `ρ(M) > 0` and `PowerConstraintAssumption A 1`, for every `pMax > 0` the optimal
utility satisfies the piecewise upper bound `utilityUpperBound A hA b C σ pMax`, and this bound is
asymptotically tight (in both ratio and difference) as `pMax → 0⁺` and as `pMax → ∞`. -/
theorem corollary_maxminbound
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAssump : PowerConstraintAssumption A 1)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hρ : 0 < (scaledMatrix b C).perronRoot) :
    (∀ pMax : ℝ, 0 < pMax → optimalUtility A b C σ pMax ≤ utilityUpperBound A hA b C σ pMax) ∧
      Tendsto
        (fun pMax ↦ optimalUtility A b C σ pMax / utilityUpperBound A hA b C σ pMax)
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto
        (fun pMax ↦ utilityUpperBound A hA b C σ pMax - optimalUtility A b C σ pMax)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun pMax ↦ optimalUtility A b C σ pMax) atTop
        (𝓝 ((scaledMatrix b C).perronRoot)⁻¹) ∧
      Tendsto
        (fun pMax ↦ optimalUtility A b C σ pMax / utilityUpperBound A hA b C σ pMax)
        atTop (𝓝 1) :=
  ⟨fun _ hpMax ↦ optimalUtility_le_utilityUpperBound hA hAssump hb hC hσ hρ hpMax,
    tendsto_optimalUtility_div_utilityUpperBound_zero hA hAssump hb hC hσ hρ,
    tendsto_utilityUpperBound_sub_optimalUtility_zero hA hAssump hb hC hσ hρ,
    tendsto_optimalUtility_atTop hA hAssump hb hC hσ hρ,
    tendsto_optimalUtility_div_utilityUpperBound_atTop hA hAssump hb hC hσ hρ⟩

end UtilityBoundTheorems

end Papers.arxiv_2205_00429
