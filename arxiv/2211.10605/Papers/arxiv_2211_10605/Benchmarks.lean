module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v1), https://arxiv.org/abs/2211.10605v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10605.SystemModel
public import Papers.arxiv_2211_10605.ExtendedTarget
public import Papers.arxiv_2211_10605.ExtendedTargetSolution

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2211_10605.ConvexDuality
import Papers.arxiv_2211_10605.ParetoPhenomena
import Papers.arxiv_2211_10605.PointTarget
import Papers.arxiv_2211_10605.PointTargetColocated

/-!
# Benchmark Comparisons: Time Division, EMT-ID, and EMT-Combined (Section VI)

This module formalizes the three benchmark schemes evaluated in Section VI of Yilong Chen, Haocheng
Hua, Jie Xu, and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional Wireless Systems
Integrating Sensing, Communication, and Powering"* (`arXiv:2211.10605v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), proving dominance of $(\mathrm{P}1)$ and
$(\mathrm{P}2)$ as well as strict separation results against Time Division, EMT-ID, and
EMT-Combined.

## Main declarations

* **Time Division**: `tdCov`, `tdRate`, `tdEnergy`, `IsFeasibleTD1`, `IsFeasibleTD2`,
  `td_dominated_by_P1`, `td_dominated_by_P2`, `tdRate_lt_achievableRate_tdCov`.
* **EMT over ID channel**: `IsRightSingularUnitary`, `IsFeasibleEMTID1`, `IsFeasibleEMTID2`,
  `emt_id_dominated_by_P1`, `emt_id_dominated_by_P2`, `optimal_P1_P2_strictly_beat_emt_id`.
* **EMT over combined channels**: `IsFeasibleEMTCombined1`, `IsFeasibleEMTCombined2`,
  `emt_combined_dominated_by_P1`, `emt_combined_dominated_by_P2`,
  `optimal_P1_P2_strictly_beat_emt_combined`.
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Helpers for Benchmark Bounds and Separation -/

private theorem diag_rank1_comm_forces_diagonal {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW₂ : W * Wᴴ = 1) {a : Fin 2 → ℝ}
    (hdiag : Wᴴ * !![(1 : ℂ), 0; 0, 0] * W = Matrix.diagonal (fun i ↦ (a i : ℂ)))
    (d : Fin 2 → ℝ) :
    let S := W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Wᴴ
    S 0 1 = 0 ∧ S 1 0 = 0 := by
  intro S
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let Da : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (a i : ℂ))
  have hAA : A * A = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hDa_sq : Da * Da = Da := by
    calc Da * Da = (Wᴴ * A * W) * (Wᴴ * A * W) := by dsimp [Da]; rw [← hdiag]
      _ = Wᴴ * (A * (W * Wᴴ) * A) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * A * W := by rw [hW₂, Matrix.mul_one, hAA]
      _ = Da := hdiag
  have ha_sq : ∀ i : Fin 2, a i * a i = a i := fun i ↦ by
    have hii := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i i) hDa_sq
    simp only [Da, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
      at hii
    exact Complex.ofReal_inj.mp hii
  have hAW : A * W = W * Da := by
    calc A * W = (W * Wᴴ) * A * W := by rw [hW₂, Matrix.one_mul]
      _ = W * (Wᴴ * A * W) := by simp only [Matrix.mul_assoc]
      _ = W * Da := by rw [hdiag]
  have hcol_zero : ∀ j : Fin 2, W 0 j = 0 ∨ W 1 j = 0 := fun j ↦ by
    have h0j : W 0 j = W 0 j * (a j : ℂ) := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 j) hAW
      simp only [Da, Matrix.mul_diagonal] at h
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h
      exact h
    have h1j : (0 : ℂ) = W 1 j * (a j : ℂ) := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 j) hAW
      simp only [Da, Matrix.mul_diagonal] at h
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, add_zero] at h
      exact h
    have h0_or_1 : a j = 0 ∨ a j = 1 := by
      have : a j * (a j - 1) = 0 := by linarith [ha_sq j]
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h0_or_1 with hj0 | hj1
    · left; simpa [hj0] using h0j
    · right; simpa [hj1] using h1j.symm
  have hS01 : S 0 1 = W 0 0 * (d 0 : ℂ) * star (W 1 0) + W 0 1 * (d 1 : ℂ) * star (W 1 1) := by
    dsimp only [S]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hS10 : S 1 0 = W 1 0 * (d 0 : ℂ) * star (W 0 0) + W 1 1 * (d 1 : ℂ) * star (W 0 1) := by
    dsimp only [S]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  constructor
  · rw [hS01]
    rcases hcol_zero 0 with h0 | h0 <;> rcases hcol_zero 1 with h1 | h1 <;> simp [h0, h1]
  · rw [hS10]
    rcases hcol_zero 0 with h0 | h0 <;> rcases hcol_zero 1 with h1 | h1 <;> simp [h0, h1]

private theorem diag_distinct_comm_forces_diagonal {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW₂ : W * Wᴴ = 1) {a : Fin 2 → ℝ}
    (hdiag : Wᴴ * Matrix.diagonal ![(3 : ℂ), (2 : ℂ)] * W = Matrix.diagonal (fun i ↦ (a i : ℂ)))
    (d : Fin 2 → ℝ) :
    let S := W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Wᴴ
    S 0 1 = 0 ∧ S 1 0 = 0 := by
  intro S
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 : ℂ), (2 : ℂ)]
  let Da : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (a i : ℂ))
  have hAW : A * W = W * Da := by
    calc A * W = (W * Wᴴ) * A * W := by rw [hW₂, Matrix.one_mul]
      _ = W * (Wᴴ * A * W) := by simp only [Matrix.mul_assoc]
      _ = W * Da := by rw [hdiag]
  have hcol_zero : ∀ j : Fin 2, W 0 j = 0 ∨ W 1 j = 0 := fun j ↦ by
    have h0j : (3 : ℂ) * W 0 j = W 0 j * (a j : ℂ) := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 j) hAW
      simp only [Da, Matrix.mul_diagonal] at h
      simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h1j : (2 : ℂ) * W 1 j = W 1 j * (a j : ℂ) := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 j) hAW
      simp only [Da, Matrix.mul_diagonal] at h
      simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using h
    by_cases h0 : W 0 j = 0
    · exact Or.inl h0
    · by_cases h1 : W 1 j = 0
      · exact Or.inr h1
      · exfalso
        have ha3 : ((3 : ℂ) - (a j : ℂ)) * W 0 j = 0 := by linear_combination h0j
        have ha2 : ((2 : ℂ) - (a j : ℂ)) * W 1 j = 0 := by linear_combination h1j
        have h3 : (3 : ℂ) = (a j : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp ha3).resolve_right h0)
        have h2 : (2 : ℂ) = (a j : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp ha2).resolve_right h1)
        have h32 : (3 : ℂ) = 2 := h3.trans h2.symm
        norm_num at h32
  have hS01 : S 0 1 = W 0 0 * (d 0 : ℂ) * star (W 1 0) + W 0 1 * (d 1 : ℂ) * star (W 1 1) := by
    dsimp only [S]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hS10 : S 1 0 = W 1 0 * (d 0 : ℂ) * star (W 0 0) + W 1 1 * (d 1 : ℂ) * star (W 0 1) := by
    dsimp only [S]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  constructor
  · rw [hS01]
    rcases hcol_zero 0 with h0 | h0 <;> rcases hcol_zero 1 with h1 | h1 <;> simp [h0, h1]
  · rw [hS10]
    rcases hcol_zero 0 with h0 | h0 <;> rcases hcol_zero 1 with h1 | h1 <;> simp [h0, h1]

/-! ### Section VI Benchmarks: Time Division, EMT-ID, and EMT-Combined -/

/-- Average transmit covariance matrix of the three-slot time-division benchmark:
$\tau_{\mathrm{ID}}\boldsymbol{S}_{\mathrm{ID}} + \tau_{\mathrm{EH}}\boldsymbol{S}_{\mathrm{EH}}
+ \tau_{\mathrm{S}}\boldsymbol{S}_{\mathrm{S}}$. -/
noncomputable def tdCov {M : ℕ} (τ_ID τ_EH τ_S : ℝ)
    (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  τ_ID • S_ID + τ_EH • S_EH + τ_S • S_S

theorem tdCov_def {M : ℕ} (τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    tdCov τ_ID τ_EH τ_S S_ID S_EH S_S = τ_ID • S_ID + τ_EH • S_EH + τ_S • S_S := by rfl

@[simp, grind =]
theorem tdCov_apply {M : ℕ} (τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ)
    (i j : Fin M) :
    tdCov τ_ID τ_EH τ_S S_ID S_EH S_S i j =
      (τ_ID : ℂ) * S_ID i j + (τ_EH : ℂ) * S_EH i j + (τ_S : ℂ) * S_S i j := by
  simp only [tdCov_def, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

/-- Time-division achievable rate
$R_{\mathrm{TD}} = \tau_{\mathrm{ID}} R(\boldsymbol{S}_{\mathrm{ID}})$. -/
noncomputable def tdRate (τ_ID σ_ID_sq : ℝ) {M N_ID : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (S_ID : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  τ_ID * achievableRate σ_ID_sq H_ID S_ID

theorem tdRate_def (τ_ID σ_ID_sq : ℝ) {M N_ID : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (S_ID : Matrix (Fin M) (Fin M) ℂ) :
    tdRate τ_ID σ_ID_sq H_ID S_ID = τ_ID * achievableRate σ_ID_sq H_ID S_ID := by rfl

@[simp, grind =]
theorem tdRate_apply (τ_ID σ_ID_sq : ℝ) {M N_ID : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (S_ID : Matrix (Fin M) (Fin M) ℂ) :
    tdRate τ_ID σ_ID_sq H_ID S_ID = τ_ID * achievableRate σ_ID_sq H_ID S_ID := by rfl

/-- Time-division harvested energy $E_{\mathrm{TD}}$. -/
noncomputable def tdEnergy (τ_ID τ_EH τ_S : ℝ) {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  τ_ID * harvestedEnergy H_EH S_ID + τ_EH * harvestedEnergy H_EH S_EH +
    τ_S * harvestedEnergy H_EH S_S

theorem tdEnergy_def (τ_ID τ_EH τ_S : ℝ) {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S =
      τ_ID * harvestedEnergy H_EH S_ID + τ_EH * harvestedEnergy H_EH S_EH +
        τ_S * harvestedEnergy H_EH S_S := by rfl

@[simp, grind =]
theorem tdEnergy_apply (τ_ID τ_EH τ_S : ℝ) {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S =
      τ_ID * harvestedEnergy H_EH S_ID + τ_EH * harvestedEnergy H_EH S_EH +
        τ_S * harvestedEnergy H_EH S_S := by rfl

/-- Feasibility predicate for the point-target time-division benchmark. -/
def IsFeasibleTD1 {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  0 ≤ τ_ID ∧ 0 ≤ τ_EH ∧ 0 ≤ τ_S ∧ τ_ID + τ_EH + τ_S = 1 ∧
  S_ID.PosSemidef ∧ S_EH.PosSemidef ∧ S_S.PosSemidef ∧
  Γ_EH ≤ tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S ∧
  0 < crb1Denom A Adot (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ∧
  pointTargetCRB σ_S_sq α L A Adot (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ≤ Γ_S ∧
  RCLike.re (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).trace ≤ P

theorem isFeasibleTD1_def {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleTD1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P τ_ID τ_EH τ_S S_ID S_EH S_S ↔
      0 ≤ τ_ID ∧ 0 ≤ τ_EH ∧ 0 ≤ τ_S ∧ τ_ID + τ_EH + τ_S = 1 ∧
      S_ID.PosSemidef ∧ S_EH.PosSemidef ∧ S_S.PosSemidef ∧
      Γ_EH ≤ tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S ∧
      0 < crb1Denom A Adot (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ∧
      pointTargetCRB σ_S_sq α L A Adot (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ≤ Γ_S ∧
      RCLike.re (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).trace ≤ P := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleTD1_iff {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleTD1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P τ_ID τ_EH τ_S S_ID S_EH S_S ↔
      0 ≤ τ_ID ∧ 0 ≤ τ_EH ∧ 0 ≤ τ_S ∧ τ_ID + τ_EH + τ_S = 1 ∧
      S_ID.PosSemidef ∧ S_EH.PosSemidef ∧ S_S.PosSemidef ∧
      Γ_EH ≤ tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S ∧
      0 < crb1Denom A Adot (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ∧
      pointTargetCRB σ_S_sq α L A Adot (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ≤ Γ_S ∧
      RCLike.re (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).trace ≤ P := by exact Iff.rfl

/-- Feasibility predicate for the extended-target time-division benchmark. -/
def IsFeasibleTD2 {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  0 ≤ τ_ID ∧ 0 ≤ τ_EH ∧ 0 ≤ τ_S ∧ τ_ID + τ_EH + τ_S = 1 ∧
  S_ID.PosSemidef ∧ S_EH.PosSemidef ∧ S_S.PosSemidef ∧
  (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).PosDef ∧
  Γ_EH ≤ tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S ∧
  extendedTargetCRB N_S σ_S_sq L (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ≤ Γ_S ∧
  RCLike.re (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).trace ≤ P

theorem isFeasibleTD2_def {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleTD2 (N_S := N_S) σ_S_sq L H_EH Γ_EH Γ_S P τ_ID τ_EH τ_S S_ID S_EH S_S ↔
      0 ≤ τ_ID ∧ 0 ≤ τ_EH ∧ 0 ≤ τ_S ∧ τ_ID + τ_EH + τ_S = 1 ∧
      S_ID.PosSemidef ∧ S_EH.PosSemidef ∧ S_S.PosSemidef ∧
      (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).PosDef ∧
      Γ_EH ≤ tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S ∧
      extendedTargetCRB N_S σ_S_sq L (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ≤ Γ_S ∧
      RCLike.re (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).trace ≤ P := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleTD2_iff {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleTD2 (N_S := N_S) σ_S_sq L H_EH Γ_EH Γ_S P τ_ID τ_EH τ_S S_ID S_EH S_S ↔
      0 ≤ τ_ID ∧ 0 ≤ τ_EH ∧ 0 ≤ τ_S ∧ τ_ID + τ_EH + τ_S = 1 ∧
      S_ID.PosSemidef ∧ S_EH.PosSemidef ∧ S_S.PosSemidef ∧
      (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).PosDef ∧
      Γ_EH ≤ tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S ∧
      extendedTargetCRB N_S σ_S_sq L (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ≤ Γ_S ∧
      RCLike.re (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).trace ≤ P := by exact Iff.rfl

private theorem tdEnergy_eq_harvestedEnergy {M N_EH : ℕ} (τ_ID τ_EH τ_S : ℝ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ) :
    tdEnergy τ_ID τ_EH τ_S H_EH S_ID S_EH S_S =
      harvestedEnergy H_EH (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) := by
  simp only [tdEnergy_def, tdCov_def, harvestedEnergy_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, map_add,
    RCLike.smul_re]

private theorem tdRate_le_achievableRate_tdCov {M N_ID : ℕ} {σ_ID_sq τ_ID τ_EH τ_S : ℝ}
    (hσ : 0 < σ_ID_sq) (hτ₁ : 0 ≤ τ_ID) (hτ₂ : 0 ≤ τ_EH) (hτ₃ : 0 ≤ τ_S)
    (hsum : τ_ID + τ_EH + τ_S = 1) (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    {S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ}
    (hS₁ : S_ID.PosSemidef) (hS₂ : S_EH.PosSemidef) (hS₃ : S_S.PosSemidef) :
    tdRate τ_ID σ_ID_sq H_ID S_ID ≤
      achievableRate σ_ID_sq H_ID (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) := by
  rw [tdRate_def, tdCov_def]
  rcases eq_or_lt_of_le (add_nonneg hτ₂ hτ₃) with h0 | hpos
  · have h2 : τ_EH = 0 := by linarith
    have h3 : τ_S = 0 := by linarith
    have h1 : τ_ID = 1 := by linarith
    simp [h1, h2, h3]
  · let t : ℝ := τ_EH + τ_S
    let S_rest : Matrix (Fin M) (Fin M) ℂ := (τ_EH / t) • S_EH + (τ_S / t) • S_S
    have hS_rest : S_rest.PosSemidef :=
      (hS₂.smul (div_nonneg hτ₂ hpos.le)).add (hS₃.smul (div_nonneg hτ₃ hpos.le))
    have hcov_eq : τ_ID • S_ID + τ_EH • S_EH + τ_S • S_S = τ_ID • S_ID + t • S_rest := by
      dsimp [S_rest]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', add_assoc]
    have hconc := (concaveOn_achievableRate hσ H_ID).2 hS₁ hS_rest hτ₁ hpos.le (by linarith)
    have hR_nn : 0 ≤ t * achievableRate σ_ID_sq H_ID S_rest :=
      mul_nonneg hpos.le (achievableRate_nonneg H_ID hS_rest hσ)
    rw [hcov_eq]
    rw [smul_eq_mul, smul_eq_mul] at hconc
    linarith

/-- **Time-Division Dominance for $(\mathrm{P}1)$**: every point-target TD strategy induces a
feasible $(\mathrm{P}1)$ covariance matrix `tdCov` with at least the TD rate. -/
theorem td_dominated_by_P1 {M N_S N_ID N_EH L : ℕ} {σ_S_sq σ_ID_sq Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ}
    {α : ℂ} (hσ_ID : 0 < σ_ID_sq) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    {S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleTD1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P τ_ID τ_EH τ_S S_ID S_EH S_S) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ∧
      tdRate τ_ID σ_ID_sq H_ID S_ID ≤
        achievableRate σ_ID_sq H_ID (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) := by
  rw [isFeasibleTD1_def] at hFeas
  rcases hFeas with ⟨hτ₁, hτ₂, hτ₃, hsum, hS₁, hS₂, hS₃, hEH, hDen, hCRB, hTr⟩
  have hcov_psd : (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S).PosSemidef :=
    ((hS₁.smul hτ₁).add (hS₂.smul hτ₂)).add (hS₃.smul hτ₃)
  rw [tdEnergy_eq_harvestedEnergy] at hEH
  rw [isFeasibleP1_def]
  exact ⟨⟨hcov_psd, hEH, hDen, hCRB, hTr⟩,
    tdRate_le_achievableRate_tdCov hσ_ID hτ₁ hτ₂ hτ₃ hsum H_ID hS₁ hS₂ hS₃⟩

/-- **Time-Division Dominance for $(\mathrm{P}2)$**: every extended-target TD strategy induces a
feasible $(\mathrm{P}2)$ covariance matrix `tdCov` with at least the TD rate. -/
theorem td_dominated_by_P2 {M N_S N_ID N_EH L : ℕ} {σ_S_sq σ_ID_sq Γ_EH Γ_S P τ_ID τ_EH τ_S : ℝ}
    (hσ_ID : 0 < σ_ID_sq) (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) {S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleTD2 (N_S := N_S) σ_S_sq L H_EH Γ_EH Γ_S P τ_ID τ_EH τ_S S_ID S_EH S_S) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) ∧
      tdRate τ_ID σ_ID_sq H_ID S_ID ≤
        achievableRate σ_ID_sq H_ID (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) := by
  rw [isFeasibleTD2_def] at hFeas
  rcases hFeas with ⟨hτ₁, hτ₂, hτ₃, hsum, hS₁, hS₂, hS₃, hPD, hEH, hCRB, hTr⟩
  rw [tdEnergy_eq_harvestedEnergy] at hEH
  rw [isFeasibleP2_def]
  exact ⟨⟨hPD, hEH, hCRB, hTr⟩,
    tdRate_le_achievableRate_tdCov hσ_ID hτ₁ hτ₂ hτ₃ hsum H_ID hS₁ hS₂ hS₃⟩

/-- **Strict Time-Division Separation**: whenever $0 < \tau_{\mathrm{ID}} < 1$ and the ID slot
delivers positive signal power ($\boldsymbol{H}_{\mathrm{ID}}\boldsymbol{S}_{\mathrm{ID}}
\boldsymbol{H}_{\mathrm{ID}}^H \neq \boldsymbol{0}$), integrating transmissions achieves a
strictly higher rate than time division at the same average covariance `tdCov`. -/
theorem tdRate_lt_achievableRate_tdCov {M N_ID : ℕ} {σ_ID_sq τ_ID τ_EH τ_S : ℝ}
    (hσ : 0 < σ_ID_sq) (hτ_pos : 0 < τ_ID) (hτ_lt : τ_ID < 1)
    (hτ₂ : 0 ≤ τ_EH) (hτ₃ : 0 ≤ τ_S) (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    {S_ID S_EH S_S : Matrix (Fin M) (Fin M) ℂ}
    (hS₁ : S_ID.PosSemidef) (hS₂ : S_EH.PosSemidef) (hS₃ : S_S.PosSemidef)
    (hSig : H_ID * S_ID * H_IDᴴ ≠ 0) :
    tdRate τ_ID σ_ID_sq H_ID S_ID <
      achievableRate σ_ID_sq H_ID (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) := by
  let Q : Matrix (Fin N_ID) (Fin N_ID) ℂ := ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S_ID * H_IDᴴ)
  let B : Matrix (Fin N_ID) (Fin N_ID) ℂ :=
    ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * (τ_EH • S_EH + τ_S • S_S) * H_IDᴴ)
  have hQ_psd : Q.PosSemidef := (hS₁.mul_mul_conjTranspose_same H_ID).smul (by positivity)
  have hB_psd : B.PosSemidef :=
    (((hS₂.smul hτ₂).add (hS₃.smul hτ₃)).mul_mul_conjTranspose_same H_ID).smul (by positivity)
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hSig <|
    (smul_eq_zero.mp hQ0).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  obtain ⟨hlam_nn, hlam_pos_ex, hdet_fn⟩ := re_det_one_add_smul_posSemidef hQ_psd
  obtain ⟨i₀, hi₀⟩ := hlam_pos_ex hQ_ne
  let lam := hQ_psd.isHermitian.eigenvalues
  have hdet_1 := (hdet_fn zero_le_one).1
  have hdet_τ := (hdet_fn hτ_pos.le).1
  have hpd_τ := (hdet_fn hτ_pos.le).2
  simp only [Complex.ofReal_one, one_smul, one_mul] at hdet_1
  have hlog_step : ∀ i : Fin N_ID,
      τ_ID * Real.log (1 + lam i) ≤ Real.log (1 + τ_ID * lam i) := fun i ↦ by
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (by linarith [hlam_nn i] : 0 < 1 + lam i)
      (zero_lt_one' ℝ) hτ_pos.le (sub_nonneg.mpr hτ_lt.le) (by ring)
    have hmix : τ_ID • (1 + lam i) + (1 - τ_ID) • (1 : ℝ) = 1 + τ_ID * lam i := by
      rw [smul_eq_mul, smul_eq_mul]; ring
    rw [hmix, Real.log_one, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconc
    exact hconc
  have hlog_strict : τ_ID * Real.log (1 + lam i₀) < Real.log (1 + τ_ID * lam i₀) := by
    have hconc := strictConcaveOn_log_Ioi.2 (by linarith [hi₀] : 0 < 1 + lam i₀)
      (zero_lt_one' ℝ) (by linarith : 1 + lam i₀ ≠ 1) hτ_pos (sub_pos.mpr hτ_lt) (by ring)
    have hmix : τ_ID • (1 + lam i₀) + (1 - τ_ID) • (1 : ℝ) = 1 + τ_ID * lam i₀ := by
      rw [smul_eq_mul, smul_eq_mul]; ring
    rw [hmix, Real.log_one, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconc
    exact hconc
  have hsum_lt : ∑ i : Fin N_ID, τ_ID * Real.log (1 + lam i) <
      ∑ i : Fin N_ID, Real.log (1 + τ_ID * lam i) :=
    Finset.sum_lt_sum (fun i _ ↦ hlog_step i) ⟨i₀, Finset.mem_univ _, hlog_strict⟩
  have hlog_prod1 : Real.log (∏ i : Fin N_ID, (1 + lam i)) =
      ∑ i : Fin N_ID, Real.log (1 + lam i) :=
    Real.log_prod fun i _ ↦ (by linarith [hlam_nn i] : 1 + lam i ≠ 0)
  have hlog_prod2 : Real.log (∏ i : Fin N_ID, (1 + τ_ID * lam i)) =
      ∑ i : Fin N_ID, Real.log (1 + τ_ID * lam i) :=
    Real.log_prod fun i _ ↦ (by nlinarith [hlam_nn i, hτ_pos] : 1 + τ_ID * lam i ≠ 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ_lt_base : tdRate τ_ID σ_ID_sq H_ID S_ID <
      Real.logb 2 (RCLike.re (1 + (τ_ID : ℂ) • Q).det) := by
    have hQ1 : ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S_ID * H_IDᴴ) = Q := rfl
    rw [tdRate_def, achievableRate_def, hQ1, hdet_1, hdet_τ, Real.logb, Real.logb,
      hlog_prod1, hlog_prod2, mul_div_assoc', Finset.mul_sum]
    exact div_lt_div_of_pos_right hsum_lt hlog2
  have hsum_mat : 1 + ((1 / σ_ID_sq : ℝ) : ℂ) •
      (H_ID * tdCov τ_ID τ_EH τ_S S_ID S_EH S_S * H_IDᴴ) =
      (1 + (τ_ID : ℂ) • Q) + B := by
    ext i j
    dsimp [Q, B, tdCov]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring
  have hdet_le : RCLike.re (1 + (τ_ID : ℂ) • Q).det ≤
      RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) •
        (H_ID * tdCov τ_ID τ_EH τ_S S_ID S_EH S_S * H_IDᴴ)).det := by
    rw [hsum_mat]
    exact re_det_le_of_posDef_le hpd_τ (by simpa only [add_sub_cancel_left] using hB_psd)
  have hpd_det_pos : 0 < RCLike.re (1 + (τ_ID : ℂ) • Q).det :=
    (Complex.pos_iff.mp hpd_τ.det_pos).1
  have hlogb_le : Real.logb 2 (RCLike.re (1 + (τ_ID : ℂ) • Q).det) ≤
      achievableRate σ_ID_sq H_ID (tdCov τ_ID τ_EH τ_S S_ID S_EH S_S) := by
    rw [achievableRate_def]
    exact Real.logb_le_logb_of_le one_lt_two hpd_det_pos hdet_le
  exact lt_of_lt_of_le hτ_lt_base hlogb_le

/-- Right singular unitary matrix $\boldsymbol{V}$ of
$\boldsymbol{H} = \boldsymbol{U}\boldsymbol{\Lambda}\boldsymbol{V}^H$. -/
def IsRightSingularUnitary {m n : ℕ} (H : Matrix (Fin n) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
  ∃ (U : Matrix (Fin n) (Fin n) ℂ) (σ : Fin (min n m) → ℝ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ k, 0 ≤ σ k) ∧
    H = U * Matrix.of (fun (i : Fin n) (j : Fin m) ↦
      if h : i.1 = j.1 then ((σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ : ℝ) : ℂ) else 0) * Vᴴ

theorem isRightSingularUnitary_def {m n : ℕ} (H : Matrix (Fin n) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin m) ℂ) :
    IsRightSingularUnitary H V ↔ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∃ (U : Matrix (Fin n) (Fin n) ℂ) (σ : Fin (min n m) → ℝ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ k, 0 ≤ σ k) ∧
        H = U * Matrix.of (fun (i : Fin n) (j : Fin m) ↦
          if h : i.1 = j.1 then
            ((σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ : ℝ) : ℂ)
          else 0) * Vᴴ := by
  exact Iff.rfl

@[simp, grind =]
theorem isRightSingularUnitary_iff {m n : ℕ} (H : Matrix (Fin n) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin m) ℂ) :
    IsRightSingularUnitary H V ↔ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∃ (U : Matrix (Fin n) (Fin n) ℂ) (σ : Fin (min n m) → ℝ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ k, 0 ≤ σ k) ∧
        H = U * Matrix.of (fun (i : Fin n) (j : Fin m) ↦
          if h : i.1 = j.1 then
            ((σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ : ℝ) : ℂ)
          else 0) * Vᴴ := by
  exact Iff.rfl

/-- Feasibility predicate for point-target EMT over the ID channel (Section VI, EMT-ID scheme). -/
def IsFeasibleEMTID1 {M N_ID N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (V : Matrix (Fin M) (Fin M) ℂ) (d : Fin M → ℝ),
    IsRightSingularUnitary H_ID V ∧ (∀ i, 0 ≤ d i) ∧
    S = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ ∧
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S

theorem isFeasibleEMTID1_def {M N_ID N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTID1 σ_S_sq α L H_ID A Adot H_EH Γ_EH Γ_S P S ↔
      ∃ (V : Matrix (Fin M) (Fin M) ℂ) (d : Fin M → ℝ),
        IsRightSingularUnitary H_ID V ∧ (∀ i, 0 ≤ d i) ∧
        S = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ ∧
        IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleEMTID1_iff {M N_ID N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTID1 σ_S_sq α L H_ID A Adot H_EH Γ_EH Γ_S P S ↔
      ∃ (V : Matrix (Fin M) (Fin M) ℂ) (d : Fin M → ℝ),
        IsRightSingularUnitary H_ID V ∧ (∀ i, 0 ≤ d i) ∧
        S = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ ∧
        IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S := by exact Iff.rfl

/-- Feasibility predicate for extended-target EMT over the projected ID channel
(Section VI, EMT-ID scheme). -/
def IsFeasibleEMTID2 {M N_ID N_EH N_S : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
    (lam : Fin r → ℝ) (Vt : Matrix (Fin r) (Fin r) ℂ) (p₁ : Fin r → ℝ) (p₀ : ℝ),
    (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
    V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
    (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
      V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
    H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧
    IsRightSingularUnitary (H_ID_tilde H_ID V₁) Vt ∧ (∀ i, 0 ≤ p₁ i) ∧ 0 ≤ p₀ ∧
    S = reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ ∧
    IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
      (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀

theorem isFeasibleEMTID2_def {M N_ID N_EH N_S : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTID2 (N_S := N_S) σ_S_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
        (lam : Fin r → ℝ) (Vt : Matrix (Fin r) (Fin r) ℂ) (p₁ : Fin r → ℝ) (p₀ : ℝ),
        (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
        V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
        (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
          V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
        H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧
        IsRightSingularUnitary (H_ID_tilde H_ID V₁) Vt ∧ (∀ i, 0 ≤ p₁ i) ∧ 0 ≤ p₀ ∧
        S = reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ ∧
        IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
          (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleEMTID2_iff {M N_ID N_EH N_S : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTID2 (N_S := N_S) σ_S_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
        (lam : Fin r → ℝ) (Vt : Matrix (Fin r) (Fin r) ℂ) (p₁ : Fin r → ℝ) (p₀ : ℝ),
        (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
        V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
        (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
          V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
        H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧
        IsRightSingularUnitary (H_ID_tilde H_ID V₁) Vt ∧ (∀ i, 0 ≤ p₁ i) ∧ 0 ≤ p₀ ∧
        S = reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ ∧
        IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
          (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ := by exact Iff.rfl

/-- Dominance of $(\mathrm{P}1)$ over point-target EMT-ID. -/
theorem emt_id_dominated_by_P1 {M N_ID N_S N_EH L : ℕ} {σ_S_sq : ℝ} {α : ℂ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleEMTID1 σ_S_sq α L H_ID A Adot H_EH Γ_EH Γ_S P S) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S := by
  rw [isFeasibleEMTID1_def] at hFeas
  rcases hFeas with ⟨_, _, _, _, _, hP1⟩
  exact hP1

/-- Dominance of $(\mathrm{P}2)$ over extended-target EMT-ID. -/
theorem emt_id_dominated_by_P2 {M N_ID N_EH N_S L : ℕ} {σ_S_sq : ℝ}
    (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleEMTID2 (N_S := N_S) σ_S_sq L H_ID H_EH Γ_EH Γ_S P S) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S := by
  rw [isFeasibleEMTID2_def] at hFeas
  rcases hFeas with ⟨_, _, _, _, _, _, _, _, _, _, h₁₁, h₀₀, h₁₀, h₀₁, hsum, _, hID₀, hEH₀, _, _,
    hp₀, hS_eq, hF22⟩
  rw [hS_eq]
  exact ((prop3_p2_equiv_p2_2 hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hID₀ hEH₀ 1 Γ_EH Γ_S P _
    hp₀).1).mp hF22

/-- Feasibility predicate for point-target EMT over the combined ID and EH channels
(Section VI, EMT-Combined scheme). -/
def IsFeasibleEMTCombined1 {M N_ID N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
    (lam : Fin r → ℝ) (d₁ : Fin r → ℝ),
    (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
    V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
    (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
      V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
    H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧ (∀ i, 0 ≤ d₁ i) ∧
    S = V₁ * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * V₁ᴴ ∧
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S

theorem isFeasibleEMTCombined1_def {M N_ID N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTCombined1 σ_S_sq α L H_ID A Adot H_EH Γ_EH Γ_S P S ↔
      ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
        (lam : Fin r → ℝ) (d₁ : Fin r → ℝ),
        (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
        V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
        (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
          V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
        H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧ (∀ i, 0 ≤ d₁ i) ∧
        S = V₁ * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * V₁ᴴ ∧
        IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleEMTCombined1_iff {M N_ID N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTCombined1 σ_S_sq α L H_ID A Adot H_EH Γ_EH Γ_S P S ↔
      ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
        (lam : Fin r → ℝ) (d₁ : Fin r → ℝ),
        (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
        V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
        (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
          V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
        H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧ (∀ i, 0 ≤ d₁ i) ∧
        S = V₁ * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * V₁ᴴ ∧
        IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S := by exact Iff.rfl

/-- Feasibility predicate for extended-target EMT over the combined projected ID and EH channels
(Section VI, EMT-Combined scheme). -/
def IsFeasibleEMTCombined2 {M N_ID N_EH N_S : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
    (lam : Fin r → ℝ) (Vt : Matrix (Fin r) (Fin r) ℂ) (p₁ : Fin r → ℝ) (p₀ : ℝ),
    (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
    V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
    (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
      V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
    H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧
    IsRightSingularUnitary (combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁)) Vt ∧
    (∀ i, 0 ≤ p₁ i) ∧ 0 ≤ p₀ ∧
    S = reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ ∧
    IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
      (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀

theorem isFeasibleEMTCombined2_def {M N_ID N_EH N_S : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTCombined2 (N_S := N_S) σ_S_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
        (lam : Fin r → ℝ) (Vt : Matrix (Fin r) (Fin r) ℂ) (p₁ : Fin r → ℝ) (p₀ : ℝ),
        (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
        V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
        (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
          V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
        H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧
        IsRightSingularUnitary (combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁)) Vt ∧
        (∀ i, 0 ≤ p₁ i) ∧ 0 ≤ p₀ ∧
        S = reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ ∧
        IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
          (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleEMTCombined2_iff {M N_ID N_EH N_S : ℕ} (σ_S_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleEMTCombined2 (N_S := N_S) σ_S_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
        (lam : Fin r → ℝ) (Vt : Matrix (Fin r) (Fin r) ℂ) (p₁ : Fin r → ℝ) (p₀ : ℝ),
        (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
        V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
        (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
          V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
        H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 ∧
        IsRightSingularUnitary (combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁)) Vt ∧
        (∀ i, 0 ≤ p₁ i) ∧ 0 ≤ p₀ ∧
        S = reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ ∧
        IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
          (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ := by exact Iff.rfl

/-- Dominance of $(\mathrm{P}1)$ over point-target EMT over the combined channels. -/
theorem emt_combined_dominated_by_P1 {M N_ID N_S N_EH L : ℕ} {σ_S_sq : ℝ} {α : ℂ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleEMTCombined1 σ_S_sq α L H_ID A Adot H_EH Γ_EH Γ_S P S) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S := by
  rw [isFeasibleEMTCombined1_def] at hFeas
  rcases hFeas with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP1⟩
  exact hP1

/-- Dominance of $(\mathrm{P}2)$ over extended-target EMT over the combined channels. -/
theorem emt_combined_dominated_by_P2 {M N_ID N_EH N_S L : ℕ} {σ_S_sq : ℝ}
    (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleEMTCombined2 (N_S := N_S) σ_S_sq L H_ID H_EH Γ_EH Γ_S P S) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S := by
  rw [isFeasibleEMTCombined2_def] at hFeas
  rcases hFeas with ⟨_, _, _, _, _, _, _, _, _, _, h₁₁, h₀₀, h₁₀, h₀₁, hsum, _, hID₀, hEH₀, _, _,
    hp₀, hS_eq, hF22⟩
  rw [hS_eq]
  exact ((prop3_p2_equiv_p2_2 hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hID₀ hEH₀ 1 Γ_EH Γ_S P _
    hp₀).1).mp hF22

private theorem hermitian_conjTranspose_mul_eq_zero_d {d : ℕ}
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : IsUnit H.det)
    {V₀ : Matrix (Fin 2) (Fin d) ℂ} (hHV₀ : H * V₀ = 0) (hV₀ : V₀ᴴ * V₀ = 1) : d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  · exfalso
    have hV₀0 : V₀ = 0 := by
      have h1 := congrArg (fun M ↦ H⁻¹ * M) hHV₀
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul H hH, Matrix.one_mul, Matrix.mul_zero] at h1
      exact h1
    have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hV₀
    rw [hV₀0] at h00; simp at h00

private theorem isRightSingularUnitary_sig_mul {m n : ℕ} {H : Matrix (Fin n) (Fin m) ℂ}
    {V : Matrix (Fin m) (Fin m) ℂ} (hV : IsRightSingularUnitary H V) :
    ∃ a : Fin m → ℝ, Vᴴ * (Hᴴ * H) * V = Matrix.diagonal (fun j ↦ (a j : ℂ)) := by
  rw [isRightSingularUnitary_def] at hV
  rcases hV with ⟨hV₁, _, U, σ, hU₁, _, _, hH⟩
  let Smat : Matrix (Fin n) (Fin m) ℂ := Matrix.of (fun (i : Fin n) (j : Fin m) ↦
    if h : i.1 = j.1 then ((σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ : ℝ) : ℂ) else 0)
  have hHH : Vᴴ * (Hᴴ * H) * V = Smatᴴ * Smat := by
    have h1 : Hᴴ * H = V * (Smatᴴ * Smat) * Vᴴ := by
      have hH' : H = U * Smat * Vᴴ := hH
      rw [hH', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul]
    calc Vᴴ * (Hᴴ * H) * V = (Vᴴ * V) * (Smatᴴ * Smat) * (Vᴴ * V) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = Smatᴴ * Smat := by rw [hV₁, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun j ↦ if h : j.1 < min n m then (σ ⟨j.1, h⟩) ^ 2 else 0, ?_⟩
  rw [hHH]; ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Smat, Matrix.of_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [Matrix.diagonal_apply_eq]
    by_cases hlt : j₁.1 < min n m
    · conv_rhs => simp [hlt]
      have hj_n : j₁.1 < n := (Nat.lt_min.mp hlt).1
      rw [Finset.sum_eq_single ⟨j₁.1, hj_n⟩]
      · simp [sq]
      · intro b _ hb
        have hne : b.1 ≠ j₁.1 := fun hval ↦ hb (Fin.ext hval)
        simp [hne]
      · simp
    · conv_rhs => simp [hlt]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b.1 ≠ j₁.1 := fun hval ↦ hlt (Nat.lt_min.mpr ⟨hval ▸ b.2, j₁.2⟩)
      simp [hne]
  · rw [Matrix.diagonal_apply_ne _ hj]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : b.1 = j₁.1
    · have hne : j₁.1 ≠ j₂.1 := fun hval ↦ hj (Fin.ext hval)
      simp [h1, hne]
    · simp [h1]

private theorem conjTranspose_combinedChannel_mul {M N_ID N_EH : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) :
    (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH = H_IDᴴ * H_ID + H_EHᴴ * H_EH := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Equiv.sum_comp finSumFinEquiv (fun k ↦
    star (combinedChannel H_ID H_EH k i) * combinedChannel H_ID H_EH k j)]
  rw [Fintype.sum_sum_type]
  simp [combinedChannel_apply]

/-- **Strict EMT-ID Separation for $(\mathrm{P}1)$ and $(\mathrm{P}2)$**: on $M = 2, N_{\mathrm{S}}
= 3, N_{\mathrm{ID}} = N_{\mathrm{EH}} = 1, P = 12$ with $\boldsymbol{H}_{\mathrm{ID}} = [1, 0]$
and $\boldsymbol{H}_{\mathrm{EH}} = [1, 2]$, EMT-ID is feasible for both $(\mathrm{P}1)$ and
$(\mathrm{P}2)$, every EMT-ID covariance has rate $\le \log_2 3$, and both $(\mathrm{P}1)$ and
$(\mathrm{P}2)$ strictly surpass $\log_2 3$ (achieving $\ge \log_2 7$). -/
theorem optimal_P1_P2_strictly_beat_emt_id :
    let A := pointTargetSteeringMatrix 2 3 0
    let Adot := pointTargetDerivMatrix 2 3 0
    let H_ID : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ := !![1, 2]
    let S_star : Matrix (Fin 2) (Fin 2) ℂ := !![6, 4; 4, 6]
    let S_emt : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 10]
    IsFeasibleEMTID1 1 1 1 H_ID A Adot H_EH 42 6 12 S_emt ∧
    IsFeasibleEMTID2 (N_S := 3) 1 1 H_ID H_EH 42 6 12 S_emt ∧
    IsFeasibleP1 1 1 1 A Adot H_EH 42 6 12 S_star ∧
    IsFeasibleP2 3 1 1 H_EH 42 6 12 S_star ∧
    achievableRate 1 H_ID S_star = Real.logb 2 7 ∧
    Real.logb 2 3 < Real.logb 2 7 ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTID1 1 1 1 H_ID A Adot H_EH 42 6 12 S →
        achievableRate 1 H_ID S ≤ Real.logb 2 3) ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTID2 (N_S := 3) 1 1 H_ID H_EH 42 6 12 S →
        achievableRate 1 H_ID S ≤ Real.logb 2 3) ∧
    (∀ S_opt : Matrix (Fin 2) (Fin 2) ℂ,
      IsOptimalP1 1 1 1 1 A Adot H_ID H_EH 42 6 12 S_opt →
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        IsFeasibleEMTID1 1 1 1 H_ID A Adot H_EH 42 6 12 S →
        achievableRate 1 H_ID S < achievableRate 1 H_ID S_opt) ∧
    (∀ S_opt : Matrix (Fin 2) (Fin 2) ℂ,
      IsOptimalP2 3 1 1 1 H_ID H_EH 42 6 12 S_opt →
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        IsFeasibleEMTID2 (N_S := 3) 1 1 H_ID H_EH 42 6 12 S →
        achievableRate 1 H_ID S < achievableRate 1 H_ID S_opt) := by
  intro A Adot H_ID H_EH S_star S_emt
  have ha0 : ulaSteeringVec 2 0 = ![1, 1] := by ext k; fin_cases k <;> simp [ulaSteeringVec_apply]
  have hcrb1_of : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
      (1 / 2 : ℝ) ≤ RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S *ᵥ star (ulaSteeringVec 2 0))) →
      0 < crb1Denom A Adot S ∧ pointTargetCRB 1 1 1 A Adot S ≤ 6 := fun S hS hq ↦ by
    have hcr : ∑ k : Fin 3, (ulaPhaseOffset 3 k * Real.cos 0) ^ 2 = 2 * Real.pi ^ 2 := by
      simp [Fin.sum_univ_three, ulaPhaseOffset_apply]; ring
    have hthr : ((∑ k : Fin 3, (ulaPhaseOffset 3 k * Real.cos 0) ^ 2) * Γ_S1 1 1 1 6)⁻¹ ≤
        1 / 2 := by
      rw [hcr, Γ_S1_def]; simp only [norm_one, Nat.cast_one]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hden_gt : (2 : ℝ) < 2 * Real.pi ^ 2 * (2 * 1 ^ 2 * 1 / 1 * 6) := by nlinarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) hden_gt.le
    exact crb1_le_of_ula_quad_ge (M := 2) (N_S := 3) (by omega) one_pos one_ne_zero one_pos
      (by norm_num) (by simp) hS (hthr.trans hq)
  have hS_star_pd : S_star.PosDef := by
    rw [show S_star = hermitianTwoByTwo 6 6 4 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_star, hermitianTwoByTwo_apply],
      posDef_hermitianTwoByTwo_iff]
    norm_num
  have hS_star_inv : S_star⁻¹ = ((1 / 20 : ℝ) : ℂ) • !![6, -4; -4, 6] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j
      all_goals
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        simp [S_star]; norm_num
  have hS_star_P1 : IsFeasibleP1 1 1 1 A Adot H_EH 42 6 12 S_star := by
    have hq : RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S_star *ᵥ star (ulaSteeringVec 2 0))) = 20 := by
      rw [ha0]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, mul_one, one_mul]
      simp [S_star]; norm_num
    have hc := hcrb1_of S_star hS_star_pd.posSemidef (by linarith)
    rw [isFeasibleP1_def]
    refine ⟨hS_star_pd.posSemidef, ?_, hc.1, hc.2, ?_⟩
    · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [H_EH, S_star]; norm_num
    · simp [S_star, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hS_star_P2 : IsFeasibleP2 3 1 1 H_EH 42 6 12 S_star := by
    rw [isFeasibleP2_def]
    refine ⟨hS_star_pd, ?_, ?_, ?_⟩
    · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [H_EH, S_star]; norm_num
    · rw [extendedTargetCRB_def, hS_star_inv]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    · simp [S_star, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hR_star : achievableRate 1 H_ID S_star = Real.logb 2 7 := by
    rw [achievableRate_def]
    have hmat : 1 + ((1 / 1 : ℝ) : ℂ) • (H_ID * S_star * H_IDᴴ) = !![(7 : ℂ)] := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      simp [H_ID, S_star]; norm_num
    rw [hmat, Matrix.det_fin_one]; simp
  have hS_emt_P1 : IsFeasibleP1 1 1 1 A Adot H_EH 42 6 12 S_emt := by
    have hpsd : S_emt.PosSemidef := by
      rw [show S_emt = Matrix.diagonal ![(2 : ℂ), (10 : ℂ)] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt], Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> norm_num [Complex.le_def]
    have hq : RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S_emt *ᵥ star (ulaSteeringVec 2 0))) = 12 := by
      rw [ha0]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, mul_one, one_mul]
      simp [S_emt]; norm_num
    have hc := hcrb1_of S_emt hpsd (by linarith)
    rw [isFeasibleP1_def]
    refine ⟨hpsd, ?_, hc.1, hc.2, ?_⟩
    · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [H_EH, S_emt]; norm_num
    · simp [S_emt, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hV_id : IsRightSingularUnitary H_ID (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isRightSingularUnitary_def]
    refine ⟨by simp, by simp, 1, ![1], by simp, by simp,
      fun k ↦ by fin_cases k; exact zero_le_one, ?_⟩
    ext i j; rw [Fin.eq_zero i]; fin_cases j <;> simp [H_ID]
  have hS_emt_EMTID1 : IsFeasibleEMTID1 1 1 1 H_ID A Adot H_EH 42 6 12 S_emt := by
    rw [isFeasibleEMTID1_def]
    refine ⟨1, ![2, 10], hV_id, fun i ↦ by fin_cases i <;> norm_num, ?_, hS_emt_P1⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt]
  have hH_comb_unit : IsUnit (combinedChannel H_ID H_EH).det := by
    have h0 : (finSumFinEquiv.symm (0 : Fin 2) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := by decide
    have h1 : (finSumFinEquiv.symm (1 : Fin 2) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := by decide
    have hmat : combinedChannel H_ID H_EH = !![1, 0; 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [combinedChannel_apply, H_ID, H_EH, h0, h1]
    rw [hmat, Matrix.det_fin_two]; norm_num
  have hS_emt_EMTID2 : IsFeasibleEMTID2 (N_S := 3) 1 1 H_ID H_EH 42 6 12 S_emt := by
    obtain ⟨r, d, hrd, V₁, V₀, lam, hlam, h₁₁, h₀₀, h₁₀, h₀₁, hsum, hHH, hID₀, hEH₀⟩ :=
      exists_combinedChannel_nullspace_partition H_ID H_EH
    have hHV₀ : combinedChannel H_ID H_EH * V₀ = 0 := by
      ext i j
      simp only [Matrix.mul_apply, combinedChannel_apply, Matrix.zero_apply]
      cases h : finSumFinEquiv.symm i with
      | inl i₁ => simpa [Matrix.mul_apply, h] using congrFun (congrFun hID₀ i₁) j
      | inr i₂ => simpa [Matrix.mul_apply, h] using congrFun (congrFun hEH₀ i₂) j
    obtain rfl : d = 0 := hermitian_conjTranspose_mul_eq_zero_d hH_comb_unit hHV₀ h₀₀
    obtain rfl : r = 2 := by omega
    have hV₁₂ : V₁ * V₁ᴴ = 1 := by
      have hV₀0 : V₀ = 0 := by ext i j; exact Fin.elim0 j
      simpa [hV₀0] using hsum
    let Vt : Matrix (Fin 2) (Fin 2) ℂ := V₁ᴴ
    have hVt_rsu : IsRightSingularUnitary (H_ID_tilde H_ID V₁) Vt := by
      rw [isRightSingularUnitary_def]
      refine ⟨by simpa [Vt] using hV₁₂, by simpa [Vt] using h₁₁, 1, ![1], by simp, by simp,
        fun k ↦ by fin_cases k; exact zero_le_one, ?_⟩
      rw [Matrix.one_mul, H_ID_tilde_def, show Vtᴴ = V₁ from by simp [Vt]]
      congr 1; ext i j; rw [Fin.eq_zero i]; fin_cases j <;> simp [H_ID]
    have hcov_eq :
        reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ ((![2, 10] i : ℝ) : ℂ)) * Vtᴴ) 0 =
          S_emt := by
      rw [reconstructP2Cov_def, show ((0 : ℝ) : ℂ) • (V₀ * V₀ᴴ) = 0 by simp]
      rw [add_zero]
      dsimp only [Vt]
      rw [Matrix.conjTranspose_conjTranspose]
      calc V₁ * (V₁ᴴ * Matrix.diagonal (fun i ↦ ((![2, 10] i : ℝ) : ℂ)) * V₁) * V₁ᴴ
          = (V₁ * V₁ᴴ) * Matrix.diagonal (fun i ↦ ((![2, 10] i : ℝ) : ℂ)) * (V₁ * V₁ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = S_emt := by
            rw [hV₁₂, Matrix.one_mul, Matrix.mul_one]
            ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt]
    have hS_emt_P2 : IsFeasibleP2 3 1 1 H_EH 42 6 12 S_emt := by
      have hpd : S_emt.PosDef := by
        rw [show S_emt = Matrix.diagonal ![(2 : ℂ), (10 : ℂ)] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt], Matrix.posDef_diagonal_iff]
        intro i; fin_cases i <;> norm_num [Complex.pos_iff]
      have hinv : S_emt⁻¹ = Matrix.diagonal ![(1 / 2 : ℂ), (1 / 10 : ℂ)] :=
        Matrix.inv_eq_right_inv <| by
          ext i j; fin_cases i <;> fin_cases j
          all_goals
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            simp [S_emt]
      rw [isFeasibleP2_def]
      refine ⟨hpd, ?_, ?_, ?_⟩
      · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
          Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp [H_EH, S_emt]; norm_num
      · rw [extendedTargetCRB_def, hinv]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
      · simp [S_emt, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hF22 := ((prop3_p2_equiv_p2_2 (N_S := 3) (σ_S_sq := 1) (L := 1) (by omega) one_pos one_pos
      h₁₁ h₀₀ h₁₀ h₀₁ hsum hID₀ hEH₀ 1 42 6 12 _ le_rfl).1).mpr (hcov_eq ▸ hS_emt_P2)
    rw [isFeasibleEMTID2_def]
    exact ⟨2, 0, rfl, V₁, V₀, lam, Vt, ![2, 10], 0, hlam, h₁₁, h₀₀, h₁₀, h₀₁, hsum, hHH, hID₀,
      hEH₀, hVt_rsu, fun i ↦ by fin_cases i <;> norm_num, le_rfl, hcov_eq.symm, hF22⟩
  have hdiag_bound : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
      S 0 1 = 0 → S 1 0 = 0 → 42 ≤ harvestedEnergy H_EH S → RCLike.re S.trace ≤ 12 →
      achievableRate 1 H_ID S ≤ Real.logb 2 3 := fun S hS h01 h10 hEH hTr ↦ by
    have hs0_nn : 0 ≤ RCLike.re (S 0 0) := (Complex.le_def.mp (hS.diag_nonneg (i := 0))).1
    have hs1_nn : 0 ≤ RCLike.re (S 1 1) := (Complex.le_def.mp (hS.diag_nonneg (i := 1))).1
    have htr_re : RCLike.re (S 0 0) + RCLike.re (S 1 1) ≤ 12 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hTr
    have hEH_re : 42 ≤ RCLike.re (S 0 0) + 4 * RCLike.re (S 1 1) := by
      simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hEH
      simp [H_EH, h01, h10] at hEH
      simp only [RCLike.re_to_complex]
      linarith
    have hs0_le : RCLike.re (S 0 0) ≤ 2 := by linarith
    have hR_eq : achievableRate 1 H_ID S = Real.logb 2 (1 + RCLike.re (S 0 0)) := by
      rw [achievableRate_def]
      have hmat : 1 + ((1 / 1 : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) =
          !![1 + S 0 0] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        simp [H_ID]
      rw [hmat, Matrix.det_fin_one]; simp
    rw [hR_eq]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hA_eq : H_IDᴴ * H_ID = !![(1 : ℂ), 0; 0, 0] := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [H_ID]
  have hEMTID1_ub : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTID1 1 1 1 H_ID A Adot H_EH 42 6 12 S →
      achievableRate 1 H_ID S ≤ Real.logb 2 3 := by
    intro S hF
    rw [isFeasibleEMTID1_def] at hF
    rcases hF with ⟨V, d, hV, _, rfl, hP1⟩
    rw [isFeasibleP1_def] at hP1
    have hV_unit : V * Vᴴ = 1 := (isRightSingularUnitary_def _ _ |>.mp hV).2.1
    obtain ⟨a, ha⟩ := isRightSingularUnitary_sig_mul hV
    rw [hA_eq] at ha
    have h01 := diag_rank1_comm_forces_diagonal hV_unit ha d
    exact hdiag_bound _ hP1.1 h01.1 h01.2 hP1.2.1 hP1.2.2.2.2
  have hEMTID2_ub : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTID2 (N_S := 3) 1 1 H_ID H_EH 42 6 12 S →
      achievableRate 1 H_ID S ≤ Real.logb 2 3 := fun S hF ↦ by
    have hP2 := emt_id_dominated_by_P2 (N_S := 3) (σ_S_sq := 1) (L := 1) (by omega) one_pos
      one_pos hF
    rw [isFeasibleP2_def] at hP2
    rw [isFeasibleEMTID2_def] at hF
    rcases hF with ⟨r, d, hrd, V₁, V₀, lam, Vt, p₁, p₀, _, h₁₁, h₀₀, _, _, hsum, _, hID₀, hEH₀,
      hVt, _, _, rfl, _⟩
    have hHV₀ : combinedChannel H_ID H_EH * V₀ = 0 := by
      ext i j
      simp only [Matrix.mul_apply, combinedChannel_apply, Matrix.zero_apply]
      cases h : finSumFinEquiv.symm i with
      | inl i₁ => simpa [Matrix.mul_apply, h] using congrFun (congrFun hID₀ i₁) j
      | inr i₂ => simpa [Matrix.mul_apply, h] using congrFun (congrFun hEH₀ i₂) j
    obtain rfl : d = 0 := hermitian_conjTranspose_mul_eq_zero_d hH_comb_unit hHV₀ h₀₀
    obtain rfl : r = 2 := by omega
    have hV₀0 : V₀ = 0 := by ext i j; exact Fin.elim0 j
    have hV₁₂ : V₁ * V₁ᴴ = 1 := by simpa [hV₀0] using hsum
    have hVt_unit : Vt * Vtᴴ = 1 := (isRightSingularUnitary_def _ _ |>.mp hVt).2.1
    let W : Matrix (Fin 2) (Fin 2) ℂ := V₁ * Vt
    have hW₂ : W * Wᴴ = 1 := by
      dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vt Vtᴴ V₁ᴴ, hVt_unit, Matrix.one_mul, hV₁₂]
    obtain ⟨a, ha⟩ := isRightSingularUnitary_sig_mul hVt
    have hdiag : Wᴴ * !![(1 : ℂ), 0; 0, 0] * W = Matrix.diagonal (fun i ↦ (a i : ℂ)) := by
      have hct : Wᴴ * (H_IDᴴ * H_ID) * W =
          Vtᴴ * ((H_ID_tilde H_ID V₁)ᴴ * H_ID_tilde H_ID V₁) * Vt := by
        dsimp only [W]; rw [H_ID_tilde_def]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← hct, hA_eq] at ha
      exact ha
    have h01 := diag_rank1_comm_forces_diagonal hW₂ hdiag p₁
    have hS_eq : reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ =
        W * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Wᴴ := by
      rw [reconstructP2Cov_def, hV₀0, Matrix.zero_mul, smul_zero, add_zero]
      dsimp [W]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hS_eq] at hP2 ⊢
    exact hdiag_bound _ hP2.1.posSemidef h01.1 h01.2 hP2.2.1 hP2.2.2.2
  have hlt : Real.logb 2 3 < Real.logb 2 7 :=
    (Real.strictMonoOn_logb one_lt_two) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hS_emt_EMTID1, hS_emt_EMTID2, hS_star_P1, hS_star_P2, hR_star, hlt, hEMTID1_ub,
    hEMTID2_ub, fun S_opt hOpt S hS ↦ ?_, fun S_opt hOpt S hS ↦ ?_⟩
  · rw [isOptimalP1_def] at hOpt
    exact lt_of_le_of_lt (hEMTID1_ub S hS)
      (lt_of_lt_of_le (hR_star ▸ hlt) (hOpt.2 S_star hS_star_P1))
  · rw [isOptimalP2_def] at hOpt
    exact lt_of_le_of_lt (hEMTID2_ub S hS)
      (lt_of_lt_of_le (hR_star ▸ hlt) (hOpt.2 S_star hS_star_P2))

/-- **Strict EMT-Combined Separation for $(\mathrm{P}1)$ and $(\mathrm{P}2)$**: on $M = 2,
N_{\mathrm{S}} = 3, N_{\mathrm{ID}} = 1, N_{\mathrm{EH}} = 2, P = 10$ with
$\boldsymbol{H}_{\mathrm{ID}} = [1, 1]$ and $\boldsymbol{H}_{\mathrm{EH}} = \begin{bmatrix} 1 & -1
\\ 1 & 0 \end{bmatrix}$, EMT over the combined channels is feasible for both $(\mathrm{P}1)$ and
$(\mathrm{P}2)$ (at $5\boldsymbol{I}_2$), every EMT-Combined covariance achieves rate $\le
\log_2 11$, and both $(\mathrm{P}1)$ and $(\mathrm{P}2)$ strictly surpass $\log_2 11$ (achieving
$\ge \log_2 19$). -/
theorem optimal_P1_P2_strictly_beat_emt_combined :
    let A := pointTargetSteeringMatrix 2 3 0
    let Adot := pointTargetDerivMatrix 2 3 0
    let H_ID : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
    let H_EH : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, 0]
    let S_star : Matrix (Fin 2) (Fin 2) ℂ := !![5, 4; 4, 5]
    let S_emt : Matrix (Fin 2) (Fin 2) ℂ := !![5, 0; 0, 5]
    IsFeasibleEMTCombined1 1 1 1 H_ID A Adot H_EH 7 6 10 S_emt ∧
    IsFeasibleEMTCombined2 (N_S := 3) 1 1 H_ID H_EH 7 6 10 S_emt ∧
    IsFeasibleP1 1 1 1 A Adot H_EH 7 6 10 S_star ∧
    IsFeasibleP2 3 1 1 H_EH 7 6 10 S_star ∧
    achievableRate 1 H_ID S_star = Real.logb 2 19 ∧
    Real.logb 2 11 < Real.logb 2 19 ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTCombined1 1 1 1 H_ID A Adot H_EH 7 6 10 S →
        achievableRate 1 H_ID S ≤ Real.logb 2 11) ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTCombined2 (N_S := 3) 1 1 H_ID H_EH 7 6 10 S →
        achievableRate 1 H_ID S ≤ Real.logb 2 11) ∧
    (∀ S_opt : Matrix (Fin 2) (Fin 2) ℂ,
      IsOptimalP1 1 1 1 1 A Adot H_ID H_EH 7 6 10 S_opt →
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        IsFeasibleEMTCombined1 1 1 1 H_ID A Adot H_EH 7 6 10 S →
        achievableRate 1 H_ID S < achievableRate 1 H_ID S_opt) ∧
    (∀ S_opt : Matrix (Fin 2) (Fin 2) ℂ,
      IsOptimalP2 3 1 1 1 H_ID H_EH 7 6 10 S_opt →
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        IsFeasibleEMTCombined2 (N_S := 3) 1 1 H_ID H_EH 7 6 10 S →
        achievableRate 1 H_ID S < achievableRate 1 H_ID S_opt) := by
  intro A Adot H_ID H_EH S_star S_emt
  have ha0 : ulaSteeringVec 2 0 = ![1, 1] := by ext k; fin_cases k <;> simp [ulaSteeringVec_apply]
  have hcrb1_of : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
      (1 / 2 : ℝ) ≤ RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S *ᵥ star (ulaSteeringVec 2 0))) →
      0 < crb1Denom A Adot S ∧ pointTargetCRB 1 1 1 A Adot S ≤ 6 := fun S hS hq ↦ by
    have hcr : ∑ k : Fin 3, (ulaPhaseOffset 3 k * Real.cos 0) ^ 2 = 2 * Real.pi ^ 2 := by
      simp [Fin.sum_univ_three, ulaPhaseOffset_apply]; ring
    have hthr : ((∑ k : Fin 3, (ulaPhaseOffset 3 k * Real.cos 0) ^ 2) * Γ_S1 1 1 1 6)⁻¹ ≤
        1 / 2 := by
      rw [hcr, Γ_S1_def]; simp only [norm_one, Nat.cast_one]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hden_gt : (2 : ℝ) < 2 * Real.pi ^ 2 * (2 * 1 ^ 2 * 1 / 1 * 6) := by nlinarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) hden_gt.le
    exact crb1_le_of_ula_quad_ge (M := 2) (N_S := 3) (by omega) one_pos one_ne_zero one_pos
      (by norm_num) (by simp) hS (hthr.trans hq)
  have hS_star_pd : S_star.PosDef := by
    rw [show S_star = hermitianTwoByTwo 5 5 4 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_star, hermitianTwoByTwo_apply],
      posDef_hermitianTwoByTwo_iff]
    norm_num
  have hS_star_inv : S_star⁻¹ = ((1 / 9 : ℝ) : ℂ) • !![5, -4; -4, 5] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j
      all_goals
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        simp [S_star]; norm_num
  have hS_star_P1 : IsFeasibleP1 1 1 1 A Adot H_EH 7 6 10 S_star := by
    have hq : RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S_star *ᵥ star (ulaSteeringVec 2 0))) = 18 := by
      rw [ha0]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, mul_one, one_mul]
      simp [S_star]; norm_num
    have hc := hcrb1_of S_star hS_star_pd.posSemidef (by linarith)
    rw [isFeasibleP1_def]
    refine ⟨hS_star_pd.posSemidef, ?_, hc.1, hc.2, ?_⟩
    · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [H_EH, S_star]; norm_num
    · simp [S_star, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hS_star_P2 : IsFeasibleP2 3 1 1 H_EH 7 6 10 S_star := by
    rw [isFeasibleP2_def]
    refine ⟨hS_star_pd, ?_, ?_, ?_⟩
    · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [H_EH, S_star]; norm_num
    · rw [extendedTargetCRB_def, hS_star_inv]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    · simp [S_star, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hR_star : achievableRate 1 H_ID S_star = Real.logb 2 19 := by
    rw [achievableRate_def]
    have hmat : 1 + ((1 / 1 : ℝ) : ℂ) • (H_ID * S_star * H_IDᴴ) = !![(19 : ℂ)] := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      simp [H_ID, S_star]; norm_num
    rw [hmat, Matrix.det_fin_one]; simp
  have hHH : (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
      Matrix.diagonal ![(3 : ℂ), (2 : ℂ)] := by
    rw [conjTranspose_combinedChannel_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [H_ID, H_EH] <;> norm_num
  have hV_unit : ∀ {V₀ : Matrix (Fin 2) (Fin 0) ℂ} (hHV : combinedChannel H_ID H_EH * V₀ = 0),
      V₀ᴴ * V₀ = 1 := fun {V₀} _ ↦ by ext i j; exact Fin.elim0 i
  have hcomb_gram_diag : (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i ↦ ((![Real.sqrt 3, Real.sqrt 2] i) ^ 2 : ℂ)) * 1 =
      Matrix.diagonal ![(3 : ℂ), (2 : ℂ)] := by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.ofReal_pow]
  have hS_emt_P1 : IsFeasibleP1 1 1 1 A Adot H_EH 7 6 10 S_emt := by
    have hpsd : S_emt.PosSemidef := by
      rw [show S_emt = Matrix.diagonal ![(5 : ℂ), (5 : ℂ)] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt], Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> norm_num [Complex.le_def]
    have hq : RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S_emt *ᵥ star (ulaSteeringVec 2 0))) = 10 := by
      rw [ha0]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, mul_one, one_mul]
      simp [S_emt]; norm_num
    have hc := hcrb1_of S_emt hpsd (by linarith)
    rw [isFeasibleP1_def]
    refine ⟨hpsd, ?_, hc.1, hc.2, ?_⟩
    · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [H_EH, S_emt]; norm_num
    · simp [S_emt, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hS_emt_EMTC1 : IsFeasibleEMTCombined1 1 1 1 H_ID A Adot H_EH 7 6 10 S_emt := by
    rw [isFeasibleEMTCombined1_def]
    refine ⟨2, 0, rfl, 1, 0, ![Real.sqrt 3, Real.sqrt 2], ![5, 5],
      fun i ↦ by fin_cases i <;> exact Real.sqrt_pos.mpr (by norm_num),
      by simp, hV_unit (by ext i j; exact Fin.elim0 j), by ext i j; exact Fin.elim0 j,
      by ext i j; exact Fin.elim0 i, by simp,
      by rw [hHH, Matrix.conjTranspose_one, hcomb_gram_diag],
      by ext i j; exact Fin.elim0 j, by ext i j; exact Fin.elim0 j,
      fun i ↦ by fin_cases i <;> norm_num, ?_, hS_emt_P1⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt]
  have hS_emt_EMTC2 : IsFeasibleEMTCombined2 (N_S := 3) 1 1 H_ID H_EH 7 6 10 S_emt := by
    let r3 := (Real.sqrt 3)⁻¹; let r2 := (Real.sqrt 2)⁻¹; let r6 := (Real.sqrt 6)⁻¹
    let U3 : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(r3 : ℂ), (r2 : ℂ), (r6 : ℂ)],
                  ![(r3 : ℂ), -(r2 : ℂ), (r6 : ℂ)],
                  ![(r3 : ℂ), 0, -((2 * r6 : ℝ) : ℂ)]]
    have hr3 : r3 * r3 = 1 / 3 := by
      dsimp [r3]; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hr2 : r2 * r2 = 1 / 2 := by
      dsimp [r2]; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hr6 : r6 * r6 = 1 / 6 := by
      dsimp [r6]; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hU3₁ : U3ᴴ * U3 = 1 := by
      ext i j; apply Complex.ext
      · fin_cases i <;> fin_cases j <;>
          simp [U3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
          nlinarith [hr3, hr2, hr6]
      · fin_cases i <;> fin_cases j <;>
          simp [U3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    have hU3₂ : U3 * U3ᴴ = 1 := by
      ext i j; apply Complex.ext
      · fin_cases i <;> fin_cases j <;>
          simp [U3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
          nlinarith [hr3, hr2, hr6]
      · fin_cases i <;> fin_cases j <;>
          simp [U3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    have hU3_svd : IsRightSingularUnitary
        (combinedChannel (H_ID_tilde H_ID (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (H_EH_tilde H_EH (1 : Matrix (Fin 2) (Fin 2) ℂ))) 1 := by
      rw [isRightSingularUnitary_def]
      refine ⟨by simp, by simp, U3, ![Real.sqrt 3, Real.sqrt 2], hU3₁, hU3₂,
        fun k ↦ by fin_cases k <;> exact Real.sqrt_nonneg _, ?_⟩
      have hsr3 : (r3 : ℂ) * (Real.sqrt 3 : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      have hsr2 : (r2 : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have h0 : (finSumFinEquiv.symm (0 : Fin 3) : Fin 1 ⊕ Fin 2) = Sum.inl 0 := by decide
      have h1 : (finSumFinEquiv.symm (1 : Fin 3) : Fin 1 ⊕ Fin 2) = Sum.inr 0 := by decide
      have h2 : (finSumFinEquiv.symm (2 : Fin 3) : Fin 1 ⊕ Fin 2) = Sum.inr 1 := by decide
      ext i j
      have hLHS : combinedChannel (H_ID_tilde H_ID (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (H_EH_tilde H_EH (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j =
          !![(1 : ℂ), 1; 1, -1; 1, 0] i j := by
        simp only [combinedChannel_apply, H_ID_tilde_def, H_EH_tilde_def, Matrix.mul_one]
        fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, H_ID, H_EH]
      rw [hLHS]; fin_cases i <;> fin_cases j
      all_goals
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply]
        simp [U3, hsr3, hsr2]
    have hS_emt_P2 : IsFeasibleP2 3 1 1 H_EH 7 6 10 S_emt := by
      have hpd : S_emt.PosDef := by
        rw [show S_emt = Matrix.diagonal ![(5 : ℂ), (5 : ℂ)] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt], Matrix.posDef_diagonal_iff]
        intro i; fin_cases i <;> norm_num [Complex.pos_iff]
      have hinv : S_emt⁻¹ = Matrix.diagonal ![(1 / 5 : ℂ), (1 / 5 : ℂ)] :=
        Matrix.inv_eq_right_inv <| by
          ext i j; fin_cases i <;> fin_cases j
          all_goals
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            simp [S_emt]
      rw [isFeasibleP2_def]
      refine ⟨hpd, ?_, ?_, ?_⟩
      · simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp [H_EH, S_emt]; norm_num
      · rw [extendedTargetCRB_def, hinv]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
      · simp [S_emt, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hcov_eq : reconstructP2Cov 1 (0 : Matrix (Fin 2) (Fin 0) ℂ)
        (1 * Matrix.diagonal (fun i ↦ ((![5, 5] i : ℝ) : ℂ)) * 1ᴴ) 0 = S_emt := by
      simp only [reconstructP2Cov_def, Complex.ofReal_zero, zero_smul, add_zero, Matrix.one_mul,
        Matrix.conjTranspose_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_emt]
    have hF22 := ((prop3_p2_equiv_p2_2 (N_S := 3) (σ_S_sq := 1) (L := 1) (H_ID := H_ID)
      (by omega) one_pos one_pos (by simp) (hV_unit (by ext i j; exact Fin.elim0 j))
      (by ext i j; exact Fin.elim0 j) (by ext i j; exact Fin.elim0 i) (by simp)
      (by ext i j; exact Fin.elim0 j) (by ext i j; exact Fin.elim0 j) 1 7 6 10 _ le_rfl).1).mpr
      (hcov_eq ▸ hS_emt_P2)
    rw [isFeasibleEMTCombined2_def]
    exact ⟨2, 0, rfl, 1, 0, ![Real.sqrt 3, Real.sqrt 2], 1, ![5, 5], 0,
      fun i ↦ by fin_cases i <;> exact Real.sqrt_pos.mpr (by norm_num),
      by simp, hV_unit (by ext i j; exact Fin.elim0 j), by ext i j; exact Fin.elim0 j,
      by ext i j; exact Fin.elim0 i, by simp,
      by rw [hHH, Matrix.conjTranspose_one, hcomb_gram_diag],
      by ext i j; exact Fin.elim0 j, by ext i j; exact Fin.elim0 j, hU3_svd,
      fun i ↦ by fin_cases i <;> norm_num, le_rfl, hcov_eq.symm, hF22⟩
  have hdiag_bound : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
      S 0 1 = 0 → S 1 0 = 0 → RCLike.re S.trace ≤ 10 →
      achievableRate 1 H_ID S ≤ Real.logb 2 11 := fun S hS h01 h10 hTr ↦ by
    have hR_eq : achievableRate 1 H_ID S = Real.logb 2 (1 + RCLike.re S.trace) := by
      rw [achievableRate_def]
      have hmat : 1 + ((1 / 1 : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) = !![1 + S.trace] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two]
        simp [H_ID, h01, h10]
      rw [hmat, Matrix.det_fin_one]; simp [RCLike.re_to_complex]
    rw [hR_eq]
    have htr_nn : 0 ≤ RCLike.re S.trace := (Complex.nonneg_iff.mp hS.trace_nonneg).1
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hcomb_unit : IsUnit (Matrix.diagonal ![(3 : ℂ), (2 : ℂ)]).det := by
    rw [Matrix.det_diagonal]; norm_num
  have hEMTC1_ub : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTCombined1 1 1 1 H_ID A Adot H_EH 7 6 10 S →
      achievableRate 1 H_ID S ≤ Real.logb 2 11 := by
    intro S hF
    rw [isFeasibleEMTCombined1_def] at hF
    rcases hF with ⟨r, d, hrd, V₁, V₀, lam, d₁, hlam, h₁₁, h₀₀, h₁₀, h₀₁, hsum, hHH', _, _, _, rfl,
      hP1⟩
    rw [isFeasibleP1_def] at hP1
    have hHV₀ : ((combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH) * V₀ = 0 := by
      rw [hHH', Matrix.mul_assoc, h₁₀, Matrix.mul_zero]
    obtain rfl : d = 0 := hermitian_conjTranspose_mul_eq_zero_d (hHH ▸ hcomb_unit) hHV₀ h₀₀
    obtain rfl : r = 2 := by omega
    have hV₀0 : V₀ = 0 := by ext i j; exact Fin.elim0 j
    have hV₁₂ : V₁ * V₁ᴴ = 1 := by simpa [hV₀0] using hsum
    have hdiag : V₁ᴴ * Matrix.diagonal ![(3 : ℂ), (2 : ℂ)] * V₁ =
        Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) := by
      rw [← hHH, hHH']
      simp only [← Matrix.mul_assoc, h₁₁, Matrix.one_mul]
      rw [Matrix.mul_assoc, h₁₁, Matrix.mul_one]
      simp [Complex.ofReal_pow]
    have h01 := diag_distinct_comm_forces_diagonal hV₁₂ hdiag d₁
    exact hdiag_bound _ hP1.1 h01.1 h01.2 hP1.2.2.2.2
  have hEMTC2_ub : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleEMTCombined2 (N_S := 3) 1 1 H_ID H_EH 7 6 10 S →
      achievableRate 1 H_ID S ≤ Real.logb 2 11 := fun S hF ↦ by
    have hP2 := emt_combined_dominated_by_P2 (N_S := 3) (σ_S_sq := 1) (L := 1) (by omega) one_pos
      one_pos hF
    rw [isFeasibleP2_def] at hP2
    rw [isFeasibleEMTCombined2_def] at hF
    rcases hF with ⟨r, d, hrd, V₁, V₀, lam, Vt, p₁, p₀, hlam, h₁₁, h₀₀, h₁₀, h₀₁, hsum, hHH', _, _,
      hVt, _, _, rfl, _⟩
    have hHV₀ : ((combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH) * V₀ = 0 := by
      rw [hHH', Matrix.mul_assoc, h₁₀, Matrix.mul_zero]
    obtain rfl : d = 0 := hermitian_conjTranspose_mul_eq_zero_d (hHH ▸ hcomb_unit) hHV₀ h₀₀
    obtain rfl : r = 2 := by omega
    have hV₀0 : V₀ = 0 := by ext i j; exact Fin.elim0 j
    have hV₁₂ : V₁ * V₁ᴴ = 1 := by simpa [hV₀0] using hsum
    have hVt_unit : Vt * Vtᴴ = 1 := (isRightSingularUnitary_def _ _ |>.mp hVt).2.1
    let W : Matrix (Fin 2) (Fin 2) ℂ := V₁ * Vt
    have hW₂ : W * Wᴴ = 1 := by
      dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vt Vtᴴ V₁ᴴ, hVt_unit, Matrix.one_mul, hV₁₂]
    obtain ⟨a, ha⟩ := isRightSingularUnitary_sig_mul hVt
    have hct_eq : (combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁))ᴴ *
        combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁) =
        V₁ᴴ * ((combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH) * V₁ := by
      rw [conjTranspose_combinedChannel_mul, conjTranspose_combinedChannel_mul, H_ID_tilde_def,
        H_EH_tilde_def]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hdiag : Wᴴ * Matrix.diagonal ![(3 : ℂ), (2 : ℂ)] * W =
        Matrix.diagonal (fun i ↦ (a i : ℂ)) := by
      rw [← hHH]
      calc Wᴴ * ((combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH) * W
          = Vtᴴ * (V₁ᴴ * ((combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH) * V₁) * Vt := by
            dsimp [W]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Vtᴴ * ((combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁))ᴴ *
            combinedChannel (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁)) * Vt := by rw [hct_eq]
        _ = Matrix.diagonal (fun i ↦ (a i : ℂ)) := ha
    have h01 := diag_distinct_comm_forces_diagonal hW₂ hdiag p₁
    have hS_eq : reconstructP2Cov V₁ V₀ (Vt * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Vtᴴ) p₀ =
        W * Matrix.diagonal (fun i ↦ (p₁ i : ℂ)) * Wᴴ := by
      rw [reconstructP2Cov_def, hV₀0, Matrix.zero_mul, smul_zero, add_zero]
      dsimp [W]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hS_eq] at hP2 ⊢
    exact hdiag_bound _ hP2.1.posSemidef h01.1 h01.2 hP2.2.2.2
  have hlt : Real.logb 2 11 < Real.logb 2 19 :=
    (Real.strictMonoOn_logb one_lt_two) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hS_emt_EMTC1, hS_emt_EMTC2, hS_star_P1, hS_star_P2, hR_star, hlt, hEMTC1_ub,
    hEMTC2_ub, fun S_opt hOpt S hS ↦ ?_, fun S_opt hOpt S hS ↦ ?_⟩
  · rw [isOptimalP1_def] at hOpt
    exact lt_of_le_of_lt (hEMTC1_ub S hS)
      (lt_of_lt_of_le (hR_star ▸ hlt) (hOpt.2 S_star hS_star_P1))
  · rw [isOptimalP2_def] at hOpt
    exact lt_of_le_of_lt (hEMTC2_ub S hS)
      (lt_of_lt_of_le (hR_star ▸ hlt) (hOpt.2 S_star hS_star_P2))

end Papers.arxiv_2211_10605
