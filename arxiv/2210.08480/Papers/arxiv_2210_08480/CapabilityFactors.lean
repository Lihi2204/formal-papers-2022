module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume

import Mathlib.Topology.Algebra.Monoid

/-!
# Control Capability and Shape Factors for Linear Discrete-Time Systems

This module formalizes the analytical control capability and decoding factors from Sections 2.5
and 5 (`\label{eq:e220221}`–`\label{eq:e220225}`, `\label{eq:e220277}`–`\label{eq:e220280}`) of
`arXiv:2210.08480v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Shape factors (`\label{eq:e220221}`–`\label{eq:e220222}`)**:
  `shapeFactor`, `shapeFactor2D`, `shapeFactor_eq_prod_shapeFactor2D`, `unstableEigenvalueSet`,
  `stableEigenvalueSet`, `compl_unstableEigenvalueSet_of_ne_one`, `finiteShapeFactorPos`,
  `finiteShapeFactorNeg`, `finiteShapeFactor`, and `finiteShapeFactor_eq_prod`.
- **Circumscribed rhombohedral side lengths and modal controllability (`\label{eq:e220224}`–
  `\label{eq:e220225}`, `\label{eq:e220279}`–`\label{eq:e220280}`)**: `circumscribedSideLength`,
  `errata_eq79_sideLength_sign_counterexample`, `infiniteCircumscribedSideLength`,
  `tendsto_circumscribedSideLength_atTop`, and `modalControllability`.
- **Unstable-mode dominance**: `abs_upsilonPow_unstable_mul_phiFactor_eq`,
  `tendsto_upsilonPow_div_unstable_atTop`, and `tendsto_analyticalVolumeSum_div_upsilonPow_atTop`.

## Main declarations

- `Papers.arxiv_2210_08480.shapeFactor`, `Papers.arxiv_2210_08480.shapeFactor2D`,
  `Papers.arxiv_2210_08480.shapeFactor_eq_prod_shapeFactor2D`: global and 2-D section shape
  factors (`\label{eq:e220221}`–`\label{eq:e220222}`).
- `Papers.arxiv_2210_08480.unstableEigenvalueSet`,
  `Papers.arxiv_2210_08480.stableEigenvalueSet`,
  `Papers.arxiv_2210_08480.finiteShapeFactorPos`,
  `Papers.arxiv_2210_08480.finiteShapeFactorNeg`,
  `Papers.arxiv_2210_08480.finiteShapeFactor`,
  `Papers.arxiv_2210_08480.finiteShapeFactor_eq_prod`: finite-time shape factors.
- `Papers.arxiv_2210_08480.circumscribedSideLength`,
  `Papers.arxiv_2210_08480.errata_eq79_sideLength_sign_counterexample`,
  `Papers.arxiv_2210_08480.infiniteCircumscribedSideLength`,
  `Papers.arxiv_2210_08480.tendsto_circumscribedSideLength_atTop`,
  `Papers.arxiv_2210_08480.modalControllability`: side lengths and modal controllability
  (`\label{eq:e220224}`–`\label{eq:e220225}`, `\label{eq:e220279}`–`\label{eq:e220280}`).
- `Papers.arxiv_2210_08480.abs_upsilonPow_unstable_mul_phiFactor_eq`,
  `Papers.arxiv_2210_08480.tendsto_upsilonPow_div_unstable_atTop`,
  `Papers.arxiv_2210_08480.tendsto_analyticalVolumeSum_div_upsilonPow_atTop`: asymptotic
  dominance of `P^+ = {i | 1 < λ_i}`.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{eq:e220221}`–`\label{eq:e220225}`: `shapeFactor`, `shapeFactor2D`,
  `shapeFactor_eq_prod_shapeFactor2D`, `infiniteCircumscribedSideLength`, `modalControllability`.
- `\label{eq:e220277}`–`\label{eq:e220280}`: `unstableEigenvalueSet`, `stableEigenvalueSet`,
  `compl_unstableEigenvalueSet_of_ne_one`, `finiteShapeFactorPos`, `finiteShapeFactorNeg`,
  `finiteShapeFactor`, `finiteShapeFactor_eq_prod`, `circumscribedSideLength`,
  `errata_eq79_sideLength_sign_counterexample`, `tendsto_circumscribedSideLength_atTop`,
  `modalControllability`, `abs_upsilonPow_unstable_mul_phiFactor_eq`,
  `tendsto_upsilonPow_div_unstable_atTop`, `tendsto_analyticalVolumeSum_div_upsilonPow_atTop`.
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology

/-! ### 1. Shape factors and eigenvalue partition -/

/-- The global shape factor `F_1 = |∏_{i < j} (λ_j - λ_i) / (1 - λ_i λ_j)|`. -/
noncomputable def shapeFactor {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
    (lam j - lam i) / (1 - lam i * lam j)|

/-- Definitional unfolding of `shapeFactor`. -/
theorem shapeFactor_def {n : ℕ} (lam : Fin n → ℝ) :
    shapeFactor lam = |∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (lam j - lam i) / (1 - lam i * lam j)| := by rfl

/-- The 2-D section shape factor `F_1^{i,j} = |(λ_j - λ_i) / (1 - λ_j λ_i)|`. -/
noncomputable def shapeFactor2D {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) : ℝ :=
  |(lam j - lam i) / (1 - lam j * lam i)|

/-- Definitional unfolding of `shapeFactor2D`. -/
theorem shapeFactor2D_def {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    shapeFactor2D lam i j = |(lam j - lam i) / (1 - lam j * lam i)| := by rfl

/-- Product decomposition of `shapeFactor` into 2-D section shape factors. -/
theorem shapeFactor_eq_prod_shapeFactor2D {n : ℕ} (lam : Fin n → ℝ) :
    shapeFactor lam = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      shapeFactor2D lam i j := by
  rw [shapeFactor_def, Finset.abs_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [shapeFactor2D_def, mul_comm (lam i) (lam j)]

/-- The unstable eigenvalue index set `P^+ = {i | 1 < λ_i}`. -/
noncomputable def unstableEigenvalueSet {n : ℕ} (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ 1 < lam i)

/-- Definitional unfolding of `unstableEigenvalueSet`. -/
theorem unstableEigenvalueSet_def {n : ℕ} (lam : Fin n → ℝ) :
    unstableEigenvalueSet lam = Finset.univ.filter (fun i : Fin n ↦ 1 < lam i) := by rfl

@[simp]
theorem mem_unstableEigenvalueSet_iff {n : ℕ} {lam : Fin n → ℝ} {i : Fin n} :
    i ∈ unstableEigenvalueSet lam ↔ 1 < lam i := by simp [unstableEigenvalueSet_def]

/-- The stable eigenvalue index set `P^- = {i | λ_i < 1}`. -/
noncomputable def stableEigenvalueSet {n : ℕ} (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ lam i < 1)

/-- Definitional unfolding of `stableEigenvalueSet`. -/
theorem stableEigenvalueSet_def {n : ℕ} (lam : Fin n → ℝ) :
    stableEigenvalueSet lam = Finset.univ.filter (fun i : Fin n ↦ lam i < 1) := by rfl

@[simp]
theorem mem_stableEigenvalueSet_iff {n : ℕ} {lam : Fin n → ℝ} {i : Fin n} :
    i ∈ stableEigenvalueSet lam ↔ lam i < 1 := by simp [stableEigenvalueSet_def]

/-- When `λ_i ≠ 1` for all `i`, `(unstableEigenvalueSet lam)ᶜ = stableEigenvalueSet lam`. -/
theorem compl_unstableEigenvalueSet_of_ne_one {n : ℕ} {lam : Fin n → ℝ} (h1 : ∀ i, lam i ≠ 1) :
    (unstableEigenvalueSet lam)ᶜ = stableEigenvalueSet lam := by
  ext i
  simp only [Finset.mem_compl, mem_unstableEigenvalueSet_iff, mem_stableEigenvalueSet_iff, not_lt]
  exact ⟨fun hle ↦ lt_of_le_of_ne hle (h1 i), fun hlt ↦ le_of_lt hlt⟩

/-- The unstable-mode finite-time shape factor `F_1^+`. -/
noncomputable def finiteShapeFactorPos {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ i ∈ unstableEigenvalueSet lam,
    ∏ j ∈ (unstableEigenvalueSet lam).filter (fun j : Fin n ↦ i < j),
      (lam j - lam i) / (1 - lam i * lam j)|

/-- Definitional unfolding of `finiteShapeFactorPos`. -/
theorem finiteShapeFactorPos_def {n : ℕ} (lam : Fin n → ℝ) :
    finiteShapeFactorPos lam = |∏ i ∈ unstableEigenvalueSet lam,
      ∏ j ∈ (unstableEigenvalueSet lam).filter (fun j : Fin n ↦ i < j),
        (lam j - lam i) / (1 - lam i * lam j)| := by rfl

/-- The stable-mode finite-time shape factor `F_1^-`. -/
noncomputable def finiteShapeFactorNeg {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ i ∈ stableEigenvalueSet lam,
    ∏ j ∈ (stableEigenvalueSet lam).filter (fun j : Fin n ↦ i < j),
      (lam j - lam i) / (1 - lam i * lam j)|

/-- Definitional unfolding of `finiteShapeFactorNeg`. -/
theorem finiteShapeFactorNeg_def {n : ℕ} (lam : Fin n → ℝ) :
    finiteShapeFactorNeg lam = |∏ i ∈ stableEigenvalueSet lam,
      ∏ j ∈ (stableEigenvalueSet lam).filter (fun j : Fin n ↦ i < j),
        (lam j - lam i) / (1 - lam i * lam j)| := by rfl

/-- The finite-time shape factor `F_1 = F_1^+ * F_1^-`. -/
noncomputable def finiteShapeFactor {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  finiteShapeFactorPos lam * finiteShapeFactorNeg lam

/-- Definitional unfolding of `finiteShapeFactor`. -/
theorem finiteShapeFactor_def {n : ℕ} (lam : Fin n → ℝ) :
    finiteShapeFactor lam = finiteShapeFactorPos lam * finiteShapeFactorNeg lam := by rfl

/-- Factorization of `finiteShapeFactor` into 2-D section shape factors. -/
theorem finiteShapeFactor_eq_prod {n : ℕ} (lam : Fin n → ℝ) :
    finiteShapeFactor lam =
      (∏ i ∈ unstableEigenvalueSet lam,
        ∏ j ∈ (unstableEigenvalueSet lam).filter (fun j : Fin n ↦ i < j),
          shapeFactor2D lam i j) *
      (∏ i ∈ stableEigenvalueSet lam,
        ∏ j ∈ (stableEigenvalueSet lam).filter (fun j : Fin n ↦ i < j),
          shapeFactor2D lam i j) := by
  rw [finiteShapeFactor_def, finiteShapeFactorPos_def, finiteShapeFactorNeg_def,
    Finset.abs_prod, Finset.abs_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;>
    rw [Finset.abs_prod] <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;>
    rw [shapeFactor2D_def, mul_comm (lam i) (lam j)]

/-! ### 2. Side lengths and modal controllability (`\label{eq:e220224}`–`25`, `79`–`80`) -/

/-- The finite-time circumscribed rhombohedral side length
`F_{2,i} = |q_i b| * |1 - λ_i^N| / |1 - λ_i|`. -/
noncomputable def circumscribedSideLength {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (lam : Fin n → ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  |dotProduct (W.row i) b| * |1 - lam i ^ N| / |1 - lam i|

/-- Definitional unfolding of `circumscribedSideLength`. -/
theorem circumscribedSideLength_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (lam : Fin n → ℝ) (N : ℕ) (i : Fin n) :
    circumscribedSideLength W b lam N i =
      |dotProduct (W.row i) b| * |1 - lam i ^ N| / |1 - lam i| := by rfl

/-- **Reconciliation and counterexample for `\label{eq:e220279}`**: when `0 < λ_i`, `λ_i ≠ 1`,
`circumscribedSideLength` agrees with `(1 - λ_i^N)/(1 - λ_i)`; however, pairing the unmatched
numerator `|` with an unguarded denominator `1 - λ_i` turns negative for `λ_i = 2, N = 1`
(`-1 ≠ 1`), and omitting both `|·|` fails for `λ_i = -2, N = 2` (`-1 ≠ 1`). -/
theorem errata_eq79_sideLength_sign_counterexample :
    (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) {lam : Fin n → ℝ}
        (N : ℕ) (i : Fin n), 0 < lam i → lam i ≠ 1 →
        circumscribedSideLength W b lam N i =
          |dotProduct (W.row i) b| * (1 - lam i ^ N) / (1 - lam i)) ∧
      (let W : Matrix (Fin 1) (Fin 1) ℝ := 1
       let b : Fin 1 → ℝ := ![1]
       let lam : Fin 1 → ℝ := ![2]
       circumscribedSideLength W b lam 1 0 = 1 ∧
         |dotProduct (W.row 0) b| * |1 - lam 0 ^ 1| / (1 - lam 0) = -1 ∧
         circumscribedSideLength W b lam 1 0 ≠
           |dotProduct (W.row 0) b| * |1 - lam 0 ^ 1| / (1 - lam 0)) ∧
      (let W : Matrix (Fin 1) (Fin 1) ℝ := 1
       let b : Fin 1 → ℝ := ![1]
       let lam : Fin 1 → ℝ := ![-2]
       circumscribedSideLength W b lam 2 0 = 1 ∧
         |dotProduct (W.row 0) b| * (1 - lam 0 ^ 2) / (1 - lam 0) = -1 ∧
         circumscribedSideLength W b lam 2 0 ≠
           |dotProduct (W.row 0) b| * (1 - lam 0 ^ 2) / (1 - lam 0)) := by
  refine ⟨fun W b lam N i hpos hne1 ↦ ?_, ?_, ?_⟩
  · rw [circumscribedSideLength_def]
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hp : lam i ^ N ≤ 1 := pow_le_one₀ (le_of_lt hpos) (le_of_lt hlt)
      rw [abs_of_nonneg (sub_nonneg.mpr hp), abs_of_pos (sub_pos.mpr hlt)]
    · have hp : 1 ≤ lam i ^ N := one_le_pow₀ (le_of_lt hgt)
      rw [abs_of_nonpos (sub_nonpos.mpr hp), abs_of_neg (sub_neg.mpr hgt), mul_neg,
        neg_div_neg_eq]
  · dsimp only
    have h1 : circumscribedSideLength 1 ![1] ![2] 1 0 = 1 := by
      rw [circumscribedSideLength_def]; simp [dotProduct]; norm_num
    have h2 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
        |1 - (![2] : Fin 1 → ℝ) 0 ^ 1| / (1 - (![2] : Fin 1 → ℝ) 0) = -1 := by
      simp [dotProduct]; norm_num
    exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩
  · dsimp only
    have h1 : circumscribedSideLength 1 ![1] ![-2] 2 0 = 1 := by
      rw [circumscribedSideLength_def]; simp [dotProduct]; norm_num
    have h2 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
        (1 - (![-2] : Fin 1 → ℝ) 0 ^ 2) / (1 - (![-2] : Fin 1 → ℝ) 0) = -1 := by
      simp [dotProduct]; norm_num
    exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- The infinite-time circumscribed rhombohedral side length
`F_{2,i}^\infty = |q_i b| / (1 - |λ_i|)`. -/
noncomputable def infiniteCircumscribedSideLength {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  |dotProduct (W.row i) b| / (1 - |lam i|)

/-- Definitional unfolding of `infiniteCircumscribedSideLength`. -/
theorem infiniteCircumscribedSideLength_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    infiniteCircumscribedSideLength W b lam i = |dotProduct (W.row i) b| / (1 - |lam i|) := by rfl

/-- For `0 ≤ λ_i < 1`,
`circumscribedSideLength W b lam N i → infiniteCircumscribedSideLength W b lam i` as `N → ∞`. -/
theorem tendsto_circumscribedSideLength_atTop {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) {lam : Fin n → ℝ} (i : Fin n) (hnonneg : 0 ≤ lam i) (hlt : lam i < 1) :
    Tendsto (fun N ↦ circumscribedSideLength W b lam N i) atTop
      (nhds (infiniteCircumscribedSideLength W b lam i)) := by
  have h1 : |1 - lam i| = 1 - |lam i| := by
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
  have h1_sub : Tendsto (fun N ↦ |1 - lam i ^ N|) atTop (nhds 1) := by
    have hsub : Tendsto (fun N ↦ (1 : ℝ) - lam i ^ N) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt)
    simpa using hsub.abs
  rw [infiniteCircumscribedSideLength_def, ← h1, ← mul_one |dotProduct (W.row i) b|]
  exact (h1_sub.const_mul _).div_const _

/-- The modal controllability factor `F_{3,i} = |q_i b|`. -/
noncomputable def modalControllability {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  |dotProduct (W.row i) b|

/-- Definitional unfolding of `modalControllability`. -/
theorem modalControllability_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) :
    modalControllability W b i = |dotProduct (W.row i) b| := by rfl

/-! ### 3. Asymptotic dominance of unstable modes -/

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 :=
          mul_le_mul (h1 a (Finset.mem_insert_self a s))
            (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))
            (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) zero_le_one
      _ = 1 := one_mul 1

/-- Factorization of the dominant unstable-mode term (`\label{eq:e220277}`–`\label{eq:e220278}`):
when `∀ i, lam i ≠ 1`, `|Υ_{P^+}^N Φ_{P^+} Φ_{(P^+)ᶜ}|` factors into `finiteShapeFactor lam`
times the modal magnitude products over `P^+` and `(P^+)ᶜ`. -/
theorem abs_upsilonPow_unstable_mul_phiFactor_eq {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (hne1 : ∀ i, lam i ≠ 1) :
    |upsilonPow lam (unstableEigenvalueSet lam) N *
      phiFactor lam (unstableEigenvalueSet lam) *
      phiFactor lam (unstableEigenvalueSet lam)ᶜ| =
      finiteShapeFactor lam *
        (∏ i ∈ unstableEigenvalueSet lam, |lam i| ^ N / |1 - lam i|) *
        (∏ i ∈ (unstableEigenvalueSet lam)ᶜ, 1 / |1 - lam i|) := by
  set P := unstableEigenvalueSet lam
  have hphi_abs : ∀ S : Finset (Fin n), |phiFactor lam S| =
      |∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)| *
        (∏ i ∈ S, 1 / |1 - lam i|) := fun S ↦ by
    rw [phiFactor_def, abs_mul]; congr 1
    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_div, abs_one]
  have hsn : |∏ i ∈ Pᶜ, ∏ k ∈ Pᶜ.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)| =
      finiteShapeFactorNeg lam := by
    rw [compl_unstableEigenvalueSet_of_ne_one hne1, finiteShapeFactorNeg_def]
  have hups_abs : |upsilonPow lam P N| = ∏ i ∈ P, |lam i| ^ N := by
    rw [upsilonPow_def, Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
  have hpm : (∏ i ∈ P, |lam i| ^ N) * (∏ i ∈ P, 1 / |1 - lam i|) =
      ∏ i ∈ P, |lam i| ^ N / |1 - lam i| := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ mul_one_div _ _
  rw [abs_mul, abs_mul, hups_abs, hphi_abs P, hphi_abs Pᶜ, ← finiteShapeFactorPos_def, hsn,
    finiteShapeFactor_def]
  linear_combination (finiteShapeFactorPos lam * finiteShapeFactorNeg lam *
    (∏ i ∈ Pᶜ, 1 / |1 - lam i|)) * hpm

/-- **Asymptotic dominance of `P^+`** (`\label{eq:e220277}`–`\label{eq:e220278}`): when `0 < λ_i`
and `λ_i ≠ 1` for all `i`, for every `J ≠ unstableEigenvalueSet lam`,
`upsilonPow lam J N / upsilonPow lam P^+ N → 0` as `N → ∞`. -/
theorem tendsto_upsilonPow_div_unstable_atTop {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hne1 : ∀ i, lam i ≠ 1)
    {J : Finset (Fin n)} (hJ : J ≠ unstableEigenvalueSet lam) :
    Tendsto (fun N ↦ upsilonPow lam J N / upsilonPow lam (unstableEigenvalueSet lam) N)
      atTop (nhds 0) := by
  let P := unstableEigenvalueSet lam
  have hP_pos : 0 < upsilonProd lam P := by
    rw [upsilonProd_def]; exact Finset.prod_pos fun i _ ↦ hpos i
  have hJ_pos : 0 < upsilonProd lam J := by
    rw [upsilonProd_def]; exact Finset.prod_pos fun i _ ↦ hpos i
  have hratio_eq : upsilonProd lam J / upsilonProd lam P =
      (∏ i ∈ J \ P, lam i) * (∏ i ∈ P \ J, (lam i)⁻¹) := by
    rw [upsilonProd_def, upsilonProd_def]
    have h1 : (∏ i ∈ J, lam i) = (∏ i ∈ J \ P, lam i) * (∏ i ∈ J ∩ P, lam i) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter J P), Finset.sdiff_union_inter]
    have h2 : (∏ i ∈ P, lam i) = (∏ i ∈ P \ J, lam i) * (∏ i ∈ J ∩ P, lam i) := by
      rw [Finset.inter_comm J P, ← Finset.prod_union (Finset.disjoint_sdiff_inter P J),
        Finset.sdiff_union_inter]
    rw [h1, h2, mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (hpos i)),
      div_eq_mul_inv, Finset.prod_inv_distrib]
  have h1_le : (∏ i ∈ J \ P, lam i) ≤ 1 :=
    prod_le_one_of_nonneg (J \ P) lam (fun i _ ↦ le_of_lt (hpos i)) fun i hi ↦ by
      have hn : i ∉ P := (Finset.mem_sdiff.mp hi).2
      rw [mem_unstableEigenvalueSet_iff, not_lt] at hn; exact hn
  have h2_le : (∏ i ∈ P \ J, (lam i)⁻¹) ≤ 1 :=
    prod_le_one_of_nonneg (P \ J) (fun i ↦ (lam i)⁻¹)
      (fun i _ ↦ inv_nonneg.mpr (le_of_lt (hpos i))) fun i hi ↦
      inv_le_one_of_one_le₀ (le_of_lt (mem_unstableEigenvalueSet_iff.mp (Finset.mem_sdiff.mp hi).1))
  have hratio_lt : upsilonProd lam J / upsilonProd lam P < 1 := by
    rw [hratio_eq]
    by_cases hJP : (J \ P).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hJP
      have hn : i₀ ∉ P := (Finset.mem_sdiff.mp hi₀).2
      rw [mem_unstableEigenvalueSet_iff, not_lt] at hn
      have h1_lt : (∏ i ∈ J \ P, lam i) < 1 := by
        rw [← Finset.mul_prod_erase (J \ P) lam hi₀]
        have hle : (∏ i ∈ (J \ P).erase i₀, lam i) ≤ 1 :=
          prod_le_one_of_nonneg ((J \ P).erase i₀) lam (fun i _ ↦ le_of_lt (hpos i)) fun i hi ↦ by
            have hn' : i ∉ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2
            rw [mem_unstableEigenvalueSet_iff, not_lt] at hn'; exact hn'
        calc lam i₀ * (∏ i ∈ (J \ P).erase i₀, lam i) ≤ lam i₀ * 1 :=
              mul_le_mul_of_nonneg_left hle (le_of_lt (hpos i₀))
          _ < 1 := by simpa using lt_of_le_of_ne hn (hne1 i₀)
      calc (∏ i ∈ J \ P, lam i) * (∏ i ∈ P \ J, (lam i)⁻¹) ≤ (∏ i ∈ J \ P, lam i) * 1 :=
            mul_le_mul_of_nonneg_left h2_le (Finset.prod_nonneg fun i _ ↦ le_of_lt (hpos i))
        _ < 1 := by simpa using h1_lt
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hJP
      obtain ⟨i₀, hi₀⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦ hJ (Finset.Subset.antisymm hJP hsub)
      have h2_lt : (∏ i ∈ P \ J, (lam i)⁻¹) < 1 := by
        rw [← Finset.mul_prod_erase (P \ J) (fun i ↦ (lam i)⁻¹) hi₀]
        have hle : (∏ i ∈ (P \ J).erase i₀, (lam i)⁻¹) ≤ 1 :=
          prod_le_one_of_nonneg ((P \ J).erase i₀) (fun i ↦ (lam i)⁻¹)
            (fun i _ ↦ inv_nonneg.mpr (le_of_lt (hpos i))) fun i hi ↦
            inv_le_one_of_one_le₀ (le_of_lt (mem_unstableEigenvalueSet_iff.mp
              (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1))
        have hinv_lt : (lam i₀)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (mem_unstableEigenvalueSet_iff.mp (Finset.mem_sdiff.mp hi₀).1)
        calc (lam i₀)⁻¹ * (∏ i ∈ (P \ J).erase i₀, (lam i)⁻¹) ≤ (lam i₀)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt (hpos i₀)))
          _ < 1 := by simpa using hinv_lt
      calc (∏ i ∈ J \ P, lam i) * (∏ i ∈ P \ J, (lam i)⁻¹) ≤ 1 * (∏ i ∈ P \ J, (lam i)⁻¹) :=
            mul_le_mul_of_nonneg_right h1_le
              (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (le_of_lt (hpos i)))
        _ < 1 := by simpa using h2_lt
  rw [show (fun N ↦ upsilonPow lam J N / upsilonPow lam P N) =
    (fun N ↦ (upsilonProd lam J / upsilonProd lam P) ^ N) from funext fun N ↦ by
      rw [upsilonPow_eq_upsilonProd_pow, upsilonPow_eq_upsilonProd_pow, div_pow]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (le_of_lt hJ_pos) (le_of_lt hP_pos))
    hratio_lt

/-- **Asymptotic limit of `analyticalVolumeSum` normalized by `Υ_{P^+}^N`**:
when `0 < λ_i` and `λ_i ≠ 1` for all `i`,
`analyticalVolumeSum N lam / upsilonPow lam P^+ N` converges as `N → ∞` to the `P^+`-term
`signCoeff n P^+ * phiFactor lam P^+ * phiFactor lam (P^+)ᶜ`. -/
theorem tendsto_analyticalVolumeSum_div_upsilonPow_atTop {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hne1 : ∀ i, lam i ≠ 1) :
    Tendsto (fun N ↦ analyticalVolumeSum N lam / upsilonPow lam (unstableEigenvalueSet lam) N)
      atTop (nhds (signCoeff n (unstableEigenvalueSet lam) *
        phiFactor lam (unstableEigenvalueSet lam) *
        phiFactor lam (unstableEigenvalueSet lam)ᶜ)) := by
  let P := unstableEigenvalueSet lam
  let L : Finset (Fin n) → ℝ := fun J ↦
    if J = P then signCoeff n P * phiFactor lam P * phiFactor lam Pᶜ else 0
  have hP_pos : ∀ N : ℕ, 0 < upsilonPow lam P N := fun N ↦ by
    rw [upsilonPow_def]; exact Finset.prod_pos fun i _ ↦ pow_pos (hpos i) N
  have hsingle : ∀ J : Finset (Fin n),
      Tendsto (fun N ↦ signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ /
        upsilonPow lam P N) atTop (nhds (L J)) := fun J ↦ by
    by_cases hJ : J = P
    · rw [hJ]; simp only [L, ↓reduceIte]
      rw [show (fun N ↦ signCoeff n P * upsilonPow lam P N * phiFactor lam P * phiFactor lam Pᶜ /
          upsilonPow lam P N) = fun _ ↦ signCoeff n P * phiFactor lam P * phiFactor lam Pᶜ by
        ext N; field_simp [ne_of_gt (hP_pos N)]]
      exact tendsto_const_nhds
    · simp only [L, hJ, ↓reduceIte]
      rw [show (fun N ↦ signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ /
          upsilonPow lam P N) = fun N ↦
          (signCoeff n J * phiFactor lam J * phiFactor lam Jᶜ) *
            (upsilonPow lam J N / upsilonPow lam P N) by ext N; ring]
      simpa using (tendsto_upsilonPow_div_unstable_atTop hpos hne1 hJ).const_mul
        (signCoeff n J * phiFactor lam J * phiFactor lam Jᶜ)
  have hsum_s : ∀ s : Finset (Finset (Fin n)),
      Tendsto (fun N ↦ ∑ J ∈ s, signCoeff n J * upsilonPow lam J N * phiFactor lam J *
        phiFactor lam Jᶜ / upsilonPow lam P N) atTop (nhds (∑ J ∈ s, L J)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hsingle a).add ih
  have hsum := hsum_s Finset.univ
  rw [show (∑ J : Finset (Fin n), L J) = signCoeff n P * phiFactor lam P * phiFactor lam Pᶜ by
    simp only [L]; rw [Finset.sum_ite_eq' Finset.univ P]; simp] at hsum
  rwa [show (fun N ↦ analyticalVolumeSum N lam / upsilonPow lam P N) =
    fun N ↦ ∑ J : Finset (Fin n), signCoeff n J * upsilonPow lam J N * phiFactor lam J *
      phiFactor lam Jᶜ / upsilonPow lam P N by
      ext N; rw [analyticalVolumeSum_def, Finset.sum_div]]

end Papers.arxiv_2210_08480
