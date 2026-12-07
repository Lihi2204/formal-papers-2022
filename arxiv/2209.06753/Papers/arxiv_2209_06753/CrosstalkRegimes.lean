module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v2, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_06753.CrosstalkExample

/-!
# Benchmark Parameter Regimes and Sixty-Cell Bilayer Verification for Hill Crosstalk

Formalizes the concrete Table 1 benchmark Hill parameter tuple, rational enclosures for the
homogeneous steady state and transfer Jacobian diagonal entries, the Figure 5 unstable and stable
polarity regimes on reduced bilayer quotients, and the sixty-cell (`Fin 30 ⊕ Fin 30`) non-bipartite
semi-regular bilayer graphs of Example 3.2 with laminar spectral minimality, global Jacobian
instability, and contrasting laminar steady-state existence.

## Main declarations

* `Papers.«arxiv-2209.06753».tableOneParams`, `tableOneParams_allPos`.
* `Papers.«arxiv-2209.06753».crosstalkHSSScalar_tableOneParams_mem_Ioo`,
  `crosstalkTransferJacobian_tableOneParams_diag_bounds`.
* `Papers.«arxiv-2209.06753».tableOne_figureFive_inside_laminar`,
  `tableOne_figureFive_outside_hurwitzStable`.
* `Papers.«arxiv-2209.06753».sixtyCellBilayerGraph`, `sixtyCellDiffusionGraph`,
  `sixtyCellContactGraph`, `tableOne_exampleLarge_sixtyCell_laminar`.

## Source correspondence

* `arXiv:2209.06753v2`, Sec. 3.2, Example 3.1 (`\label{example:laminar_existence}`, ll. 767–862).
* `arXiv:2209.06753v2`, Sec. 3.4, Example 3.2 (`\label{example:large_example}`, ll. 1046–1065).
* `arXiv:2209.06753v2`, App. B, Table 1 (`\label{tab:example_io_parameters}`, ll. 1261–1269).
-/

public section

namespace Papers.arxiv_2209_06753

open Matrix Set
open scoped Matrix

/-! ### 1. Benchmark Hill parameter tuple, HSS enclosure, and Figure 5 reduced regime -/

/-- Benchmark Hill parameter tuple `(1/100, 1, 100, 100, 100, 2, 2, 2, 2, 1)`. -/
noncomputable def tableOneParams : HillCrosstalkParams :=
  ⟨1 / 100, 1, 100, 100, 100, 2, 2, 2, 2, 1⟩
theorem tableOneParams_allPos : tableOneParams.AllPos := by simp [tableOneParams]

theorem crosstalkHSSScalar_tableOneParams_mem_Ioo :
    crosstalkHSSScalar tableOneParams ∈ Ioo (1799 / 10000 : ℝ) (1800 / 10000 : ℝ) := by
  have hanti := strictAnti_crosstalkHSSResidual tableOneParams_allPos
  have h0 := crosstalkHSSResidual_crosstalkHSSScalar tableOneParams_allPos
  have heval : ∀ q : ℝ, 0 ≤ q → crosstalkHSSResidual tableOneParams q =
      (1 / (1 + 100 * (q ^ 2 / (1 + q ^ 2)) ^ 2)) * (1 / (1 + 100 * (q ^ 2 / (1 + q ^ 2)) ^ 2)) *
        ((1 / (1 + 100 * q)) ^ 2 / (1 / 100 + (1 / (1 + 100 * q)) ^ 2)) - q := fun q hq ↦ by
    have hf2 : 0 ≤ q ^ 2 / (1 + q ^ 2) := by positivity
    have hg3 : 0 ≤ 1 / (1 + 100 * q) := by positivity
    rw [crosstalkHSSResidual_def]; simp only [tableOneParams, hillAct_of_nonneg hq,
      hillRep_of_nonneg hq, Real.rpow_two, Real.rpow_one, hillRep_of_nonneg hf2,
      hillAct_of_nonneg hg3]
  have hlo : 0 < crosstalkHSSResidual tableOneParams (1799 / 10000) := by
    rw [heval _ (by norm_num)]; norm_num
  have hhi : crosstalkHSSResidual tableOneParams (1800 / 10000) < 0 := by
    rw [heval _ (by norm_num)]; norm_num
  exact ⟨by by_contra! h; linarith [hanti.antitone h],
    by by_contra! h; linarith [hanti.antitone h]⟩

theorem crosstalkTransferJacobian_tableOneParams_diag_bounds :
    let DT := crosstalkTransferJacobian tableOneParams (crosstalkHSSInput tableOneParams);
    -DT 0 0 ∈ Ioo (25 / 100 : ℝ) (26 / 100 : ℝ) ∧
      -DT 1 1 ∈ Ioo (109 / 100 : ℝ) (111 / 100 : ℝ) := by
  let p := tableOneParams; have hp := tableOneParams_allPos
  let s := crosstalkHSSScalar p; let u := crosstalkHSSInput p
  have hs := crosstalkHSSScalar_tableOneParams_mem_Ioo; have hs_pos : 0 < s := by linarith [hs.1]
  have hu0_eq : u 0 = s ^ 2 / (1 + s ^ 2) := by
    dsimp [u]; rw [crosstalkHSSInput_zero, hillAct_of_nonneg hs_pos.le]
    simp only [p, tableOneParams, Real.rpow_two]
  have hu1_eq : u 1 = 1 / (1 + 100 * s) := by
    dsimp [u]; rw [crosstalkHSSInput_one, hillRep_of_nonneg hs_pos.le]
    simp only [p, tableOneParams, Real.rpow_one]
  have hu0_b : u 0 ∈ Ioo (313 / 10000 : ℝ) (314 / 10000 : ℝ) := by
    rw [hu0_eq]; have hd : 0 < 1 + s ^ 2 := by positivity
    exact ⟨(lt_div_iff₀ hd).mpr (by nlinarith [hs.1, hs.2]),
      (div_lt_iff₀ hd).mpr (by nlinarith [hs.1, hs.2])⟩
  have hu1_b : u 1 ∈ Ioo (526 / 10000 : ℝ) (527 / 10000 : ℝ) := by
    rw [hu1_eq]; have hd : 0 < 1 + 100 * s := by linarith [hs.1]
    exact ⟨(lt_div_iff₀ hd).mpr (by linarith [hs.2]), (div_lt_iff₀ hd).mpr (by linarith [hs.1])⟩
  have hs_eq :
      hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) * hillAct p.α₁ p.k₁ (u 1) = s := by
    have h0 := crosstalkHSSResidual_crosstalkHSSScalar hp
    rw [crosstalkHSSResidual_def, sub_eq_zero] at h0
    simpa [u, s] using h0
  let P := 400 * s ^ 2 * u 0 / ((1 + 100 * u 0 ^ 2) * (1 + s ^ 2) ^ 2)
  let Q := 2 * s * u 1 / (1 / 100 + u 1 ^ 2)
  have hP_b : P ∈ Ioo (346 / 1000 : ℝ) (348 / 1000 : ℝ) := by
    dsimp [P]; have hd : 0 < (1 + 100 * u 0 ^ 2) * (1 + s ^ 2) ^ 2 := by positivity
    have hs2 : s ^ 2 ∈ Ioo (32364 / 1000000 : ℝ) (324 / 10000 : ℝ) :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have h1u : 1 + 100 * u 0 ^ 2 < 10986 / 10000 := by nlinarith [hu0_b.1, hu0_b.2]
    have h2u : (1 + s ^ 2) ^ 2 < 10659 / 10000 := by nlinarith [hs2.1, hs2.2]
    have h1l : 10979 / 10000 < 1 + 100 * u 0 ^ 2 := by nlinarith [hu0_b.1, hu0_b.2]
    have h2l : 10657 / 10000 < (1 + s ^ 2) ^ 2 := by nlinarith [hs2.1, hs2.2]
    have hd_hi : (1 + 100 * u 0 ^ 2) * (1 + s ^ 2) ^ 2 < 1171 / 1000 := by
      nlinarith [sq_nonneg (u 0), sq_nonneg (1 + s ^ 2)]
    have hd_lo : 11699 / 10000 < (1 + 100 * u 0 ^ 2) * (1 + s ^ 2) ^ 2 := by nlinarith
    exact ⟨(lt_div_iff₀ hd).mpr (by nlinarith [hs2.1, hu0_b.1]),
      (div_lt_iff₀ hd).mpr (by nlinarith [hs2.2, hu0_b.2])⟩
  have hQ_b : Q ∈ Ioo (1481 / 1000 : ℝ) (1487 / 1000 : ℝ) := by
    dsimp [Q]; have hd : 0 < 1 / 100 + u 1 ^ 2 := by positivity
    exact ⟨(lt_div_iff₀ hd).mpr (by nlinarith [hs.1, hu1_b.1, hu1_b.2]),
      (div_lt_iff₀ hd).mpr (by nlinarith [hs.2, hu1_b.1, hu1_b.2])⟩
  have hu0_nn : 0 ≤ u 0 := by linarith [hu0_b.1]
  have hu1_nn : 0 ≤ u 1 := by linarith [hu1_b.1]
  have hrpow1 : ∀ y : ℝ, y ^ ((2 : ℝ) - 1) = y := fun _ ↦ by norm_num
  have hnum0 : -(hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (u 0) *
      hillActDeriv p.α₂ p.k₂ s * hillRepDeriv p.β₁ p.h₁ (u 0)) = P := by
    have hg1 : hillRep p.β₁ p.h₁ (u 0) = 1 / (1 + 100 * u 0 ^ 2) := by
      rw [hillRep_of_nonneg hu0_nn]; simp only [p, tableOneParams, Real.rpow_two]
    have hdf2 : hillActDeriv p.α₂ p.k₂ s = 2 * s / (1 + s ^ 2) ^ 2 := by
      rw [hillActDeriv_def]; simp only [p, tableOneParams, hrpow1, Real.rpow_two]; ring
    have hdg1 : hillRepDeriv p.β₁ p.h₁ (u 0) = -200 * u 0 / (1 + 100 * u 0 ^ 2) ^ 2 := by
      rw [hillRepDeriv_def]; simp only [p, tableOneParams, hrpow1, Real.rpow_two]; ring
    have key : -(hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (u 0) * hillActDeriv p.α₂ p.k₂ s *
        hillRepDeriv p.β₁ p.h₁ (u 0)) = (hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) *
          hillAct p.α₁ p.k₁ (u 1)) * (200 * u 0 * (2 * s / (1 + s ^ 2) ^ 2) /
          (1 + 100 * u 0 ^ 2)) := by
      rw [hdf2, hdg1, hg1]; field_simp [show 1 + 100 * u 0 ^ 2 ≠ 0 by positivity]
    rw [key, hs_eq]; dsimp [P]
    field_simp [show 1 + 100 * u 0 ^ 2 ≠ 0 by positivity, show 1 + s ^ 2 ≠ 0 by positivity]; ring
  have hnum1 : -(hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) *
      hillActDeriv p.α₁ p.k₁ (u 1) * hillRepDeriv p.β₃ p.h₃ s) = Q := by
    have hf1 : hillAct p.α₁ p.k₁ (u 1) = u 1 ^ 2 / (1 / 100 + u 1 ^ 2) := by
      rw [hillAct_of_nonneg hu1_nn]; simp only [p, tableOneParams, Real.rpow_two]
    have hdf1 : hillActDeriv p.α₁ p.k₁ (u 1) = (2 / 100) * u 1 / (1 / 100 + u 1 ^ 2) ^ 2 := by
      rw [hillActDeriv_def]; simp only [p, tableOneParams, hrpow1, Real.rpow_two]; ring
    have hdg3 : hillRepDeriv p.β₃ p.h₃ s = -100 * u 1 ^ 2 := by
      rw [hillRepDeriv_def, hu1_eq]; norm_num [p, tableOneParams]
      field_simp [show 1 + 100 * s ≠ 0 by linarith [hs.1]]
    have key : -(hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) *
        hillActDeriv p.α₁ p.k₁ (u 1) * hillRepDeriv p.β₃ p.h₃ s) =
        (hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) * hillAct p.α₁ p.k₁ (u 1)) *
          (2 * u 1 / (1 / 100 + u 1 ^ 2)) := by
      rw [hf1, hdf1, hdg3]
      field_simp [show u 1 ≠ 0 by linarith [hu1_b.1], show 1 / 100 + u 1 ^ 2 ≠ 0 by positivity]
    rw [key, hs_eq]; dsimp [Q]; ring
  have hAdet : (crosstalkJacobianA p (crosstalkHSS p) u).det = -(1 + P) := by
    rw [det_crosstalkJacobianA]; simp only [crosstalkHSS_zero, crosstalkHSS_one]
    rw [show hillAct p.α₂ p.k₂ s = u 0 by simp [u, s]]
    change hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (u 0) * hillActDeriv p.α₂ p.k₂ s *
      hillRepDeriv p.β₁ p.h₁ (u 0) - 1 = -(1 + P); linear_combination -hnum0
  have h1P : 0 < 1 + P := by linarith [hP_b.1]
  have hDT00 : -crosstalkTransferJacobian p u 0 0 = P / (1 + P) := by
    rw [crosstalkTransferJacobian_def, crosstalkSteadyMap_crosstalkHSSInput hp, hAdet,
      crosstalkTransferNumer_def]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, crosstalkHSS_zero, crosstalkHSS_one]
    rw [show hillAct p.α₂ p.k₂ s = u 0 by simp [u, s]]
    change -(-(-(1 + P))⁻¹ * (hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (u 0) *
      hillActDeriv p.α₂ p.k₂ s * hillRepDeriv p.β₁ p.h₁ (u 0))) = P / (1 + P)
    rw [show hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (u 0) *
      hillActDeriv p.α₂ p.k₂ s * hillRepDeriv p.β₁ p.h₁ (u 0) = -P by linarith [hnum0]]
    field_simp [h1P.ne']
  have hDT11 : -crosstalkTransferJacobian p u 1 1 = Q / (1 + P) := by
    rw [crosstalkTransferJacobian_def, crosstalkSteadyMap_crosstalkHSSInput hp, hAdet,
      crosstalkTransferNumer_def]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, crosstalkHSS_zero, crosstalkHSS_one]
    rw [show hillAct p.α₂ p.k₂ s = u 0 by simp [u, s]]
    change -(-(-(1 + P))⁻¹ * (hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) *
      hillActDeriv p.α₁ p.k₁ (u 1) * hillRepDeriv p.β₃ p.h₃ s)) = Q / (1 + P)
    rw [show hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (u 0) *
      hillActDeriv p.α₁ p.k₁ (u 1) * hillRepDeriv p.β₃ p.h₃ s = -Q by linarith [hnum1]]
    field_simp [h1P.ne']
  exact ⟨by rw [hDT00]; exact ⟨(lt_div_iff₀ h1P).mpr (by linarith [hP_b.1]),
      (div_lt_iff₀ h1P).mpr (by linarith [hP_b.2])⟩,
    by rw [hDT11]; exact ⟨(lt_div_iff₀ h1P).mpr (by linarith [hQ_b.1, hP_b.2]),
      (div_lt_iff₀ h1P).mpr (by linarith [hQ_b.2, hP_b.1])⟩⟩

theorem tableOne_figureFive_inside_laminar :
    let a : Fin 2 → ℝ := ![polarityFraction 2 4 (3 / 5) 1, polarityFraction 2 2 (1 / 50) 1]
    1 < (laminarDiag a a *
        crosstalkTransferJacobian tableOneParams (crosstalkHSSInput tableOneParams)).trace ∧
      2 * a 0 - 1 ≤ 0 ∧ 2 * a 1 - 1 ≤ 0 ∧ (∀ (x : Fin 2), 0 < a x ∧ a x < 1) ∧
      ∃ xRed : Fin 2 × Fin 3 → ℝ,
        (crosstalkIOSystem tableOneParams).IsSteadyState
          ![crosstalkReducedW₁ (3 / 5) 1, crosstalkReducedW₂ (1 / 50) 1] xRed ∧
          (fun s ↦ xRed (0, s)) ≠ (fun s ↦ xRed (1, s)) := by
  intro a; obtain ⟨h00, h11⟩ := crosstalkTransferJacobian_tableOneParams_diag_bounds
  have htr : 1 < (laminarDiag a a *
      crosstalkTransferJacobian tableOneParams (crosstalkHSSInput tableOneParams)).trace := by
    rw [laminarDiag_def, Matrix.trace_fin_two]; simp only [Matrix.diagonal_mul, a,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      laminarEigenvalue_polarityFraction_two_four (by norm_num : (3 / 5 : ℝ) + 2 * 1 ≠ 0),
      laminarEigenvalue_polarityFraction_two_two (by norm_num : (1 / 50 : ℝ) + 1 ≠ 0)]
    linarith [h00.1, h11.1]
  have ha_Ioo : ∀ k, a k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    fin_cases k <;>
      exact polarityFraction_mem_Ioo (by decide) (by decide) (by norm_num) (by norm_num)
  have ha0 : 2 * a 0 - 1 ≤ 0 :=
    (two_mul_polarityFraction_two_four_sub_one_nonpos_iff (by norm_num)).mpr (by norm_num)
  have ha1 : 2 * a 1 - 1 ≤ 0 :=
    (two_mul_polarityFraction_two_two_sub_one_nonpos_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨_, _, _, _, hss, hne⟩ := exists_contrasting_steadyState_reduced_crosstalk
    tableOneParams_allPos (fun k ↦ Ioo_subset_Icc_self (ha_Ioo k))
    (fun k ↦ Ioo_subset_Icc_self (ha_Ioo k)) htr
  have hW : (fun k ↦ reducedBilayerMatrix (a k) (a k)) =
      ![crosstalkReducedW₁ (3 / 5) 1, crosstalkReducedW₂ (1 / 50) 1] := by
    ext k; fin_cases k
    · simp [a, crosstalkReducedW₁_def]
    · simp [a, crosstalkReducedW₂_def]
  exact ⟨htr, ha0, ha1, ha_Ioo, _, hW ▸ hss, hne⟩

/-! ### 2. Sixty-cell non-bipartite bilayer graphs and Example 3.2 / Figure 5 regimes -/

/-- Parametric sixty-cell (`Fin 30 ⊕ Fin 30`) semi-regular bilayer graph with intralayer cycle
degree `2` and interlayer degree `d`. -/
def sixtyCellBilayerGraph (d : ℕ) : SimpleGraph (Fin 30 ⊕ Fin 30) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => y = x + 1 ∨ x = y + 1
    | Sum.inr x, Sum.inr y => y = x + 1 ∨ x = y + 1
    | Sum.inl x, Sum.inr y => (y - x).val < d
    | Sum.inr y, Sum.inl x => (y - x).val < d
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simpa [or_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl x | inr x => dsimp at h; clear d; revert x h; decide⟩

@[simp] theorem sixtyCellBilayerGraph_inl_inl (d : ℕ) (x y : Fin 30) :
    (sixtyCellBilayerGraph d).Adj (Sum.inl x) (Sum.inl y) ↔ y = x + 1 ∨ x = y + 1 := Iff.rfl
@[simp] theorem sixtyCellBilayerGraph_inr_inr (d : ℕ) (x y : Fin 30) :
    (sixtyCellBilayerGraph d).Adj (Sum.inr x) (Sum.inr y) ↔ y = x + 1 ∨ x = y + 1 := Iff.rfl
@[simp] theorem sixtyCellBilayerGraph_inl_inr (d : ℕ) (x y : Fin 30) :
    (sixtyCellBilayerGraph d).Adj (Sum.inl x) (Sum.inr y) ↔ (y - x).val < d := Iff.rfl
@[simp] theorem sixtyCellBilayerGraph_inr_inl (d : ℕ) (y x : Fin 30) :
    (sixtyCellBilayerGraph d).Adj (Sum.inr y) (Sum.inl x) ↔ (y - x).val < d := Iff.rfl

/-- Decidability of adjacency in `sixtyCellBilayerGraph d`. -/
local instance instDecidableRelSixtyCellBilayerAdj (d : ℕ) :
    DecidableRel (sixtyCellBilayerGraph d).Adj := fun u v ↦ match u, v with
  | Sum.inl x, Sum.inl y => decidable_of_iff _ (sixtyCellBilayerGraph_inl_inl d x y).symm
  | Sum.inr x, Sum.inr y => decidable_of_iff _ (sixtyCellBilayerGraph_inr_inr d x y).symm
  | Sum.inl x, Sum.inr y => decidable_of_iff _ (sixtyCellBilayerGraph_inl_inr d x y).symm
  | Sum.inr y, Sum.inl x => decidable_of_iff _ (sixtyCellBilayerGraph_inr_inl d y x).symm

/-- Sixty-cell (`Fin 30 ⊕ Fin 30`) semi-regular bilayer diffusion graph (`n₁ = 2, n₂ = 4`). -/
def sixtyCellDiffusionGraph : SimpleGraph (Fin 30 ⊕ Fin 30) := sixtyCellBilayerGraph 4
theorem sixtyCellDiffusionGraph_def : sixtyCellDiffusionGraph = sixtyCellBilayerGraph 4 := by rfl

/-- Sixty-cell (`Fin 30 ⊕ Fin 30`) semi-regular bilayer contact graph (`n₁ = 2, n₂ = 2`). -/
def sixtyCellContactGraph : SimpleGraph (Fin 30 ⊕ Fin 30) := sixtyCellBilayerGraph 2
theorem sixtyCellContactGraph_def : sixtyCellContactGraph = sixtyCellBilayerGraph 2 := by rfl

private lemma isEquitablePartition_sixtyCellBilayerGraph {d : ℕ} (hd : d = 4 ∨ d = 2)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (polarityFraction 2 d w₁ w₂) (polarityFraction 2 d w₁ w₂))
      (bilayerAdjMatrix (sixtyCellBilayerGraph d) w₁ w₂) := by
  rcases hd with rfl | rfl <;> exact isEquitablePartition_bilayerAdjMatrix_of_semiRegular _
    (fun x ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; revert x; decide)
    (fun x ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; revert x; decide)
    (fun y ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; revert y; decide)
    (fun y ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; revert y; decide)
    (by positivity) (by positivity)

private def sixtyCellShift : Fin 30 ⊕ Fin 30 ≃ Fin 30 ⊕ Fin 30 where
  toFun u := match u with | Sum.inl x => Sum.inl x | Sum.inr y => Sum.inr (y - 1)
  invFun u := match u with | Sum.inl x => Sum.inl x | Sum.inr y => Sum.inr (y + 1)
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp

private lemma rawBilayerMatrix_sixtyCell_eq {d : ℕ} {w₁ w₂ : ℝ} (u v : Fin 30 ⊕ Fin 30) :
    rawBilayerMatrix (sixtyCellBilayerGraph d) w₁ w₂ u v =
      if (sixtyCellBilayerGraph d).Adj u v then
        if Sum.isLeft u = Sum.isLeft v then w₁ else w₂ else 0 := by
  classical rw [rawBilayerMatrix_def]; simp

private lemma sixtyCell_card_inter_l {d : ℕ} (hd : d = 4 ∨ d = 2) (x : Fin 30) :
    (Finset.univ.filter fun k : Fin 30 ↦ (k - x).val < d).card = d := by
  rcases hd with rfl | rfl <;> revert x <;> decide

private lemma sixtyCell_card_inter_r {d : ℕ} (hd : d = 4 ∨ d = 2) (y : Fin 30) :
    (Finset.univ.filter fun k : Fin 30 ↦ (y - k).val < d).card = d := by
  rcases hd with rfl | rfl <;> revert y <;> decide

private lemma sixtyCell_raw_rowSum {d : ℕ} (hd : d = 4 ∨ d = 2) (w₁ w₂ : ℝ)
    (u : Fin 30 ⊕ Fin 30) :
    (∑ k : Fin 30 ⊕ Fin 30, rawBilayerMatrix (sixtyCellBilayerGraph d) w₁ w₂ u k) =
      2 * w₁ + (d : ℝ) * w₂ := by
  have hint : ∀ z : Fin 30, (∑ k : Fin 30, if k = z + 1 ∨ z = k + 1 then w₁ else 0) = 2 * w₁ :=
    fun z ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ.filter fun k : Fin 30 ↦ k = z + 1 ∨ z = k + 1).card = 2 by
          revert z; decide]; ring
  have hinter : ∀ (p : Fin 30 → Prop) [DecidablePred p], (Finset.univ.filter p).card = d →
      (∑ k : Fin 30, if p k then w₂ else 0) = (d : ℝ) * w₂ := fun p _ hc ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]
  simp_rw [Fintype.sum_sum_type, rawBilayerMatrix_sixtyCell_eq]
  cases u with
  | inl x =>
    have hL : ∀ k : Fin 30,
        (if (sixtyCellBilayerGraph d).Adj (Sum.inl x) (Sum.inl k) then
          if (Sum.inl x : Fin 30 ⊕ Fin 30).isLeft = (Sum.inl k : Fin 30 ⊕ Fin 30).isLeft
          then w₁ else w₂ else 0) = if k = x + 1 ∨ x = k + 1 then w₁ else 0 := fun k ↦ by
      simp
    have hR : ∀ k : Fin 30,
        (if (sixtyCellBilayerGraph d).Adj (Sum.inl x) (Sum.inr k) then
          if (Sum.inl x : Fin 30 ⊕ Fin 30).isLeft = (Sum.inr k : Fin 30 ⊕ Fin 30).isLeft
          then w₁ else w₂ else 0) = if (k - x).val < d then w₂ else 0 := fun k ↦ by simp
    simp_rw [hL, hR]; rw [hint x, hinter _ (sixtyCell_card_inter_l hd x)]
  | inr y =>
    have hL : ∀ k : Fin 30,
        (if (sixtyCellBilayerGraph d).Adj (Sum.inr y) (Sum.inl k) then
          if (Sum.inr y : Fin 30 ⊕ Fin 30).isLeft = (Sum.inl k : Fin 30 ⊕ Fin 30).isLeft
          then w₁ else w₂ else 0) = if (y - k).val < d then w₂ else 0 := fun k ↦ by simp
    have hR : ∀ k : Fin 30,
        (if (sixtyCellBilayerGraph d).Adj (Sum.inr y) (Sum.inr k) then
          if (Sum.inr y : Fin 30 ⊕ Fin 30).isLeft = (Sum.inr k : Fin 30 ⊕ Fin 30).isLeft
          then w₁ else w₂ else 0) = if k = y + 1 ∨ y = k + 1 then w₁ else 0 := fun k ↦ by
      simp
    simp_rw [hL, hR]; rw [hinter _ (sixtyCell_card_inter_r hd y), hint y]; ring

private lemma sixtyCell_cyc_iff (x y : Fin 30) :
    (y = x + 1 ∨ x = y + 1) ↔ ((x.val + 1) % 30 = y.val ∨ (y.val + 1) % 30 = x.val) := by
  revert x y; decide

private lemma sixtyCell_diff_iff (x y : Fin 30) :
    ((y + 1 - x).val < 4) ↔ ((x.val + 30 - 1) % 30 = y.val ∨ y.val = x.val ∨
      (x.val + 1) % 30 = y.val ∨ (x.val + 2) % 30 = y.val) := by
  revert x y; decide

private lemma sixtyCell_cont_iff (x y : Fin 30) :
    ((y - x).val < 2) ↔ (y.val = x.val ∨ (x.val + 1) % 30 = y.val) := by
  revert x y; decide

private lemma sixtyCellDiffusionGraph_reindex {w₁ w₂ : ℝ} :
    Matrix.reindex sixtyCellShift sixtyCellShift
      (bilayerAdjMatrix sixtyCellDiffusionGraph w₁ w₂) = staggeredDiffusiveBilayer 30 w₁ w₂ := by
  have h1 : ∀ x y : Fin 30, ((x + 1 - y).val < 4) ↔ ((y.val + 30 - 1) % 30 = x.val ∨
      x.val = y.val ∨ (y.val + 1) % 30 = x.val ∨ (y.val + 2) % 30 = x.val) :=
    fun x y ↦ sixtyCell_diff_iff y x
  ext (x | x) (y | y) <;> (
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, sixtyCellDiffusionGraph_def,
      bilayerAdjMatrix_apply, sixtyCell_raw_rowSum (Or.inl rfl), rawBilayerMatrix_sixtyCell_eq,
      staggeredDiffusiveBilayer_def]
    simp [sixtyCellShift, sixtyCell_cyc_iff, h1]; split_ifs <;> simp)

private lemma sixtyCellContactGraph_eq {w₁ w₂ : ℝ} :
    bilayerAdjMatrix sixtyCellContactGraph w₁ w₂ = staggeredContactBilayer 30 w₁ w₂ := by
  have h1 : ∀ x y : Fin 30, ((x - y).val < 2) ↔ (x.val = y.val ∨ (y.val + 1) % 30 = x.val) :=
    fun x y ↦ sixtyCell_cont_iff y x
  ext (x | x) (y | y) <;> (
    rw [sixtyCellContactGraph_def, bilayerAdjMatrix_apply, sixtyCell_raw_rowSum (Or.inr rfl),
      rawBilayerMatrix_sixtyCell_eq, staggeredContactBilayer_def]
    simp [sixtyCell_cyc_iff, h1]; split_ifs <;> simp)

private lemma isConnectivityMatrix_of_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {M : Matrix α α ℝ}
    (h : IsConnectivityMatrix (Matrix.reindex e e M)) : IsConnectivityMatrix M := by
  obtain ⟨hst, hsym, hirr⟩ := isConnectivityMatrix_iff.mp h
  rw [isConnectivityMatrix_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_rowStochastic]
    refine ⟨fun u v ↦ by simpa using (Matrix.mem_rowStochastic.mp hst).1 (e u) (e v), ?_⟩
    ext u
    have hr := congr_fun (Matrix.mem_rowStochastic.mp hst).2 (e u)
    rw [Matrix.mulVec, dotProduct] at hr ⊢
    rw [← Equiv.sum_comp e] at hr
    simpa [Matrix.reindex_apply] using hr
  · ext u v
    have hs := congr_fun (congr_fun hsym (e u)) (e v)
    simpa [Matrix.reindex_apply] using hs
  · refine ⟨fun u v ↦ by simpa using hirr.1 (e u) (e v), ?_⟩
    let _ : Quiver α := Matrix.toQuiver M
    let _ : Quiver β := Matrix.toQuiver (Matrix.reindex e e M)
    have liftAny : ∀ {a b : β}, Quiver.Path a b → Nonempty (Quiver.Path (e.symm a) (e.symm b)) := by
      intro a b p
      induction p with
      | nil => exact ⟨Quiver.Path.nil⟩
      | @cons x y _ hadj ih =>
        obtain ⟨q⟩ := ih
        exact ⟨q.cons (PLift.up (by simpa [Matrix.reindex_apply] using hadj.down))⟩
    have liftPos : ∀ {a b : β} (p : Quiver.Path a b),
        0 < p.length → ∃ q : Quiver.Path (e.symm a) (e.symm b), 0 < q.length := by
      intro a b p hp
      cases p with
      | nil => simp at hp
      | @cons x y p' hadj =>
        obtain ⟨q⟩ := liftAny p'
        exact ⟨q.cons (PLift.up (by simpa [Matrix.reindex_apply] using hadj.down)), by simp⟩
    intro u v
    obtain ⟨p, hp⟩ := hirr.2 (e u) (e v)
    have hq := liftPos p hp
    rw [e.symm_apply_apply, e.symm_apply_apply] at hq
    exact hq

theorem tableOne_exampleLarge_sixtyCell_laminar :
    let W : Fin 2 → Matrix (Fin 30 ⊕ Fin 30) (Fin 30 ⊕ Fin 30) ℝ :=
      ![bilayerAdjMatrix sixtyCellDiffusionGraph (2 / 5) 1,
        bilayerAdjMatrix sixtyCellContactGraph (1 / 10) 1]
    let a : Fin 2 → ℝ := ![polarityFraction 2 4 (2 / 5) 1, polarityFraction 2 2 (1 / 10) 1]
    let A := crosstalkJacobianA tableOneParams (crosstalkHSS tableOneParams)
      (crosstalkHSSInput tableOneParams)
    let B := crosstalkJacobianB tableOneParams (crosstalkHSS tableOneParams)
      (crosstalkHSSInput tableOneParams)
    (∀ k, IsConnectivityMatrix (W k)) ∧
      ¬ sixtyCellDiffusionGraph.IsBipartite ∧ ¬ sixtyCellContactGraph.IsBipartite ∧
      (∀ k, IsLeast (spectrum ℝ (W k)) (laminarEigenvalue (a k) (a k))) ∧
      ¬ (globalJacobian W A B crosstalkJacobianC).IsHurwitzStable ∧
      ∃ x : (Fin 30 ⊕ Fin 30) × Fin 3 → ℝ, (crosstalkIOSystem tableOneParams).IsSteadyState W x ∧
        (∀ u₁ u₁' : Fin 30, (fun s ↦ x (Sum.inl u₁, s)) = (fun s ↦ x (Sum.inl u₁', s))) ∧
        (∀ u₂ u₂' : Fin 30, (fun s ↦ x (Sum.inr u₂, s)) = (fun s ↦ x (Sum.inr u₂', s))) ∧
        (∀ (u₁ u₂ : Fin 30), (fun s ↦ x (Sum.inl u₁, s)) ≠ (fun s ↦ x (Sum.inr u₂, s))) := by
  intro W a A B
  have hReind : Matrix.reindex sixtyCellShift sixtyCellShift (W 0) =
      staggeredDiffusiveBilayer 30 (2 / 5) 1 := by simpa [W] using sixtyCellDiffusionGraph_reindex
  have hContEq : W 1 = staggeredContactBilayer 30 (1 / 10) 1 := by
    simpa [W] using sixtyCellContactGraph_eq
  have hConn0 : IsConnectivityMatrix (W 0) :=
    isConnectivityMatrix_of_reindex sixtyCellShift
      (hReind ▸ isConnectivityMatrix_staggeredDiffusiveBilayer (m := 30) (by decide)
        (w₁ := 2 / 5) (w₂ := 1) (by norm_num) (by norm_num))
  have hConn1 : IsConnectivityMatrix (W 1) := hContEq ▸
    isConnectivityMatrix_staggeredContactBilayer (by decide) (by norm_num) (by norm_num)
  have hNonBip0 : ¬ sixtyCellDiffusionGraph.IsBipartite :=
    not_isBipartite_of_triangle (a := (Sum.inl 0 : Fin 30 ⊕ Fin 30)) (b := Sum.inl 1)
      (c := Sum.inr 1) (by rw [sixtyCellDiffusionGraph_def]; simp)
      (by rw [sixtyCellDiffusionGraph_def]; simp)
      (by rw [sixtyCellDiffusionGraph_def]; simp)
  have hNonBip1 : ¬ sixtyCellContactGraph.IsBipartite :=
    not_isBipartite_of_triangle (a := (Sum.inl 0 : Fin 30 ⊕ Fin 30)) (b := Sum.inl 1)
      (c := Sum.inr 1) (by rw [sixtyCellContactGraph_def]; simp)
      (by rw [sixtyCellContactGraph_def]; simp)
      (by rw [sixtyCellContactGraph_def]; simp)
  have hSpec0 : IsLeast (spectrum ℝ (W 0)) (laminarEigenvalue (a 0) (a 0)) := by
    have hspec : spectrum ℝ (W 0) = spectrum ℝ (staggeredDiffusiveBilayer 30 (2 / 5) 1) := by
      ext μ; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hReind, Matrix.charpoly_reindex]
    rw [hspec, show laminarEigenvalue (a 0) (a 0) = ((2 / 5 : ℝ) - 2 * 1) / (2 / 5 + 2 * 1) from
      laminarEigenvalue_polarityFraction_two_four (by norm_num)]
    exact (isLeast_spectrum_staggeredDiffusiveBilayer (by decide) (by norm_num) (by norm_num)).1
  have hSpec1 : IsLeast (spectrum ℝ (W 1)) (laminarEigenvalue (a 1) (a 1)) := by
    rw [hContEq, show laminarEigenvalue (a 1) (a 1) = ((1 / 10 : ℝ) - 1) / (1 / 10 + 1) from
      laminarEigenvalue_polarityFraction_two_two (by norm_num)]
    exact (isLeast_spectrum_staggeredContactBilayer (by decide) (by norm_num) (by norm_num)).1
  have hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (a k) (a k)) (W k) := fun k ↦ by
    fin_cases k
    · simpa [W, a, sixtyCellDiffusionGraph_def] using
        isEquitablePartition_sixtyCellBilayerGraph (Or.inl rfl) (by norm_num) (by norm_num)
    · simpa [W, a, sixtyCellContactGraph_def] using
        isEquitablePartition_sixtyCellBilayerGraph (Or.inr rfl) (by norm_num) (by norm_num)
  obtain ⟨h00, h11⟩ := crosstalkTransferJacobian_tableOneParams_diag_bounds
  have htr : 1 < (laminarDiag a a *
      crosstalkTransferJacobian tableOneParams (crosstalkHSSInput tableOneParams)).trace := by
    rw [laminarDiag_def, Matrix.trace_fin_two]; simp only [Matrix.diagonal_mul, a,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      laminarEigenvalue_polarityFraction_two_four (by norm_num : (2 / 5 : ℝ) + 2 * 1 ≠ 0),
      laminarEigenvalue_polarityFraction_two_two (by norm_num : (1 / 10 : ℝ) + 1 ≠ 0)]
    linarith [h00.1, h11.1]
  have ha : ∀ k, a k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    fin_cases k <;>
      exact Ioo_subset_Icc_self (polarityFraction_mem_Ioo (by decide) (by decide)
        (by norm_num) (by norm_num))
  exact ⟨fun k ↦ by fin_cases k <;> assumption, hNonBip0, hNonBip1,
    fun k ↦ by fin_cases k <;> assumption,
    (exists_pos_eigenvalue_globalJacobian_crosstalk_bilayer tableOneParams_allPos hEq htr).2,
    exists_contrasting_laminar_steadyState_crosstalk tableOneParams_allPos ha ha hEq htr⟩

theorem tableOne_figureFive_outside_hurwitzStable :
    let a : Fin 2 → ℝ := ![polarityFraction 2 4 (3 / 2) 1, polarityFraction 2 2 (3 / 20) 1]
    let x := crosstalkHSS tableOneParams; let u := crosstalkHSSInput tableOneParams
    (laminarDiag a a * crosstalkTransferJacobian tableOneParams u).trace < 1 ∧
      (modePencil (crosstalkJacobianA tableOneParams x u)
        (crosstalkJacobianB tableOneParams x u) crosstalkJacobianC
        (laminarDiag a a)).IsHurwitzStable := by
  intro a x u; obtain ⟨h00, h11⟩ := crosstalkTransferJacobian_tableOneParams_diag_bounds
  have htr : (laminarDiag a a * crosstalkTransferJacobian tableOneParams u).trace < 1 := by
    rw [laminarDiag_def, Matrix.trace_fin_two]; simp only [Matrix.diagonal_mul, a,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      laminarEigenvalue_polarityFraction_two_four (by norm_num : (3 / 2 : ℝ) + 2 * 1 ≠ 0),
      laminarEigenvalue_polarityFraction_two_two (by norm_num : (3 / 20 : ℝ) + 1 ≠ 0)]
    linarith [h00.2, h11.2]
  have hdiag : laminarDiag a a =
      Matrix.diagonal ![laminarEigenvalue (a 0) (a 0), laminarEigenvalue (a 1) (a 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [laminarEigenvalue_def]
  have hx : x = crosstalkSteadyMap tableOneParams u :=
    (crosstalkSteadyMap_crosstalkHSSInput tableOneParams_allPos).symm
  refine ⟨htr, ?_⟩; rw [hdiag, hx]
  exact (isHurwitzStable_modePencil_crosstalk_iff tableOneParams_allPos u _ _).mpr (hdiag ▸ htr)

end Papers.arxiv_2209_06753
