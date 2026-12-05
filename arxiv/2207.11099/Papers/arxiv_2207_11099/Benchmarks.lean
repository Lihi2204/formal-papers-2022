module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvin Drent, Poulad Moradi, Joachim Arts,
   "Efficient Emission Reduction Through Dynamic Supply Mode Selection", arXiv:2207.11099,
   https://arxiv.org/abs/2207.11099, DOI: https://doi.org/10.1016/j.ejor.2023.06.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11099.ColumnGeneration
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dynamic Supply Mode Selection: Benchmark Metrics, Gaussian Copula, and Dominance

Formalizes the computational benchmark performance metrics (`%GAP`, `%SMS`, `%BMS`, `%F`), the
emission-reduction-to-cost determinant ratio, the bivariate Gaussian copula Cholesky factorization,
the Blanket Mode Selection `(BMS)` and Static Mode Selection `(SMS)` dominance inequalities, and a
concrete non-degenerate multi-product domain witness from Sections 5.1–5.2 and Appendices B–C of
Melvin Drent, Poulad Moradi, and Joachim Arts, "Efficient Emission Reduction Through Dynamic
Supply Mode Selection" (`arXiv:2207.11099`).

## Main declarations
- `pctGap`, `pctSMS`, `pctBMS`, `fastModeSharePct`, `emissionReductionCostRatio`: Section 5.1
  relative cost gaps (`%GAP`, `%SMS`, `%BMS`), fast-mode order share percentage (`%F`), and
  Section 5.2 emission-reduction-to-cost determinant ratio
  `|e_{j,f} - e_{j,s}| / (c_{j,f} - c_{j,s})`.
- `copulaCholeskyMatrix`, `copulaCorrelationMatrix`, `copulaCholeskyMatrix_mul_transpose`,
  `det_copulaCholeskyMatrix`, `copulaLinearTransform`, `copulaLinearTransform_cov`: Appendix B
  bivariate Gaussian copula lower-triangular Cholesky factor `A`,
  positive determinant `√(1 - ρ²)`, and covariance identity `A * 1 * Aᵀ = Σ_ρ`.
- `IsBMSFeasible`, `bmsFeasible_implies_assortmentFeasible`, `assortmentCost_le_bmsCost`:
  Appendix C Blanket Mode Selection `(BMS)` formulation and
  portfolio-effect dominance `C_P ≤ C^{BMS}_P`.
- `smsTotalCost`, `smsTotalEmission`, `IsSMSFeasible`, `staticFastPolicy_realized`,
  `assortmentCost_le_smsCost`: Appendix C Static Mode Selection
  `(SMS)` formulation, realization of pure fast base-stock control at `Δ = 0`, and dynamic
  flexibility dominance `C_P ≤ C^{SMS}_P`.
- `benchmarkDemandLaw`, `exists_mixedBenchmark_stationarity_and_optimalBaseStock`,
  `exists_joint_domain_witness`: non-degenerate two-product Type 3 assortment witnesses with
  two-point demand law and `Δ = 1` jointly satisfying stationarity, critical-fractile base-stock
  optimality, and emission feasibility.

## Source correspondence
- `main.tex`, Section 5.1 (lines 632–699): `pctGap`, `pctSMS`,
  `pctBMS`, `fastModeSharePct`.
- `main.tex`, Section 5.2 (lines 759–765):
  `emissionReductionCostRatio`.
- `main.tex`, Appendix B (`\label{sec: random_numbers}`, lines
  976–1007): `copulaCholeskyMatrix`, `copulaCorrelationMatrix`,
  `copulaCholeskyMatrix_mul_transpose`, `det_copulaCholeskyMatrix`, `copulaLinearTransform`,
  `copulaLinearTransform_cov`.
- `main.tex`, Appendix C (`\label{sec:BM_approaches}`, lines
  1009–1028): `IsAssortmentFeasible`, `IsBMSFeasible`, `bmsFeasible_implies_assortmentFeasible`,
  `assortmentCost_le_bmsCost`, `smsTotalCost`, `smsTotalEmission`, `IsSMSFeasible`,
  `staticFastPolicy_realized`, `assortmentCost_le_smsCost`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2207_11099

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

public section

/-! ### 1. Section 5.1–5.2 Performance Metrics and Emission Determinant Ratio -/

/-- Relative optimality gap percentage `%GAP = 100 * (C^{UB}_P - C^{LB}_P) / C^{LB}_P`
(Section 5.1, line 633). -/
noncomputable def pctGap (costUB costLB : ℝ) : ℝ :=
  100 * (costUB - costLB) / costLB

theorem pctGap_def (costUB costLB : ℝ) :
    pctGap costUB costLB = 100 * (costUB - costLB) / costLB := by
  unfold pctGap; rfl

@[simp] theorem pctGap_apply (costUB costLB : ℝ) :
    pctGap costUB costLB = 100 * (costUB - costLB) / costLB := by
  rw [pctGap_def]

theorem pctGap_nonneg {costUB costLB : ℝ} (hLB : 0 < costLB) (hle : costLB ≤ costUB) :
    0 ≤ pctGap costUB costLB := by
  rw [pctGap_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (le_of_lt hLB)

theorem pctGap_self (cost : ℝ) : pctGap cost cost = 0 := by
  simp [pctGap_apply]

/-- Relative cost increase percentage `%SMS = 100 * (C^{SMS}_P - C^{UB}_P) / C^{UB}_P` of Static
Mode Selection over Dynamic Mode Selection (Section 5.1, line 638). -/
noncomputable def pctSMS (costSMS costUB : ℝ) : ℝ :=
  100 * (costSMS - costUB) / costUB

theorem pctSMS_def (costSMS costUB : ℝ) :
    pctSMS costSMS costUB = 100 * (costSMS - costUB) / costUB := by
  unfold pctSMS; rfl

@[simp] theorem pctSMS_apply (costSMS costUB : ℝ) :
    pctSMS costSMS costUB = 100 * (costSMS - costUB) / costUB := by
  rw [pctSMS_def]

theorem pctSMS_nonneg {costSMS costUB : ℝ} (hUB : 0 < costUB) (hle : costUB ≤ costSMS) :
    0 ≤ pctSMS costSMS costUB := by
  rw [pctSMS_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (le_of_lt hUB)

theorem pctSMS_self (cost : ℝ) : pctSMS cost cost = 0 := by
  simp [pctSMS_apply]

/-- Relative cost increase percentage `%BMS = 100 * (C^{BMS}_P - C^{UB}_P) / C^{UB}_P` of Blanket
Mode Selection over Dynamic Mode Selection (Section 5.1, line 647). -/
noncomputable def pctBMS (costBMS costUB : ℝ) : ℝ :=
  100 * (costBMS - costUB) / costUB

theorem pctBMS_def (costBMS costUB : ℝ) :
    pctBMS costBMS costUB = 100 * (costBMS - costUB) / costUB := by
  unfold pctBMS; rfl

@[simp] theorem pctBMS_apply (costBMS costUB : ℝ) :
    pctBMS costBMS costUB = 100 * (costBMS - costUB) / costUB := by
  rw [pctBMS_def]

theorem pctBMS_nonneg {costBMS costUB : ℝ} (hUB : 0 < costUB) (hle : costUB ≤ costBMS) :
    0 ≤ pctBMS costBMS costUB := by
  rw [pctBMS_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (le_of_lt hUB)

theorem pctBMS_self (cost : ℝ) : pctBMS cost cost = 0 := by
  simp [pctBMS_apply]

/-- Average fast-mode order share percentage `%F = 100 * (1 / |J|) * ∑_{j ∈ J} q_{j,f} /
(q_{j,f} + q_{j,s})` across an assortment `J` (Section 5.1, line 690). -/
noncomputable def fastModeSharePct {J : Type*} [Fintype J] (qF qS : J → ℝ) : ℝ :=
  100 * (1 / (Fintype.card J : ℝ)) * ∑ j : J, qF j / (qF j + qS j)

theorem fastModeSharePct_def {J : Type*} [Fintype J] (qF qS : J → ℝ) :
    fastModeSharePct qF qS =
      100 * (1 / (Fintype.card J : ℝ)) * ∑ j : J, qF j / (qF j + qS j) := by
  unfold fastModeSharePct; rfl

@[simp] theorem fastModeSharePct_apply {J : Type*} [Fintype J] (qF qS : J → ℝ) :
    fastModeSharePct qF qS =
      100 * (1 / (Fintype.card J : ℝ)) * ∑ j : J, qF j / (qF j + qS j) := by
  rw [fastModeSharePct_def]

theorem fastModeSharePct_nonneg {J : Type*} [Fintype J] {qF qS : J → ℝ}
    (hqF : ∀ j, 0 ≤ qF j) (hqS : ∀ j, 0 ≤ qS j) :
    0 ≤ fastModeSharePct qF qS := by
  rw [fastModeSharePct_apply]
  refine mul_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (hqF j) (add_nonneg (hqF j) (hqS j))

theorem fastModeSharePct_le_hundred {J : Type*} [Fintype J] {qF qS : J → ℝ}
    (hqS : ∀ j, 0 ≤ qS j) (hpos : ∀ j, 0 < qF j + qS j) :
    fastModeSharePct qF qS ≤ 100 := by
  rw [fastModeSharePct_apply]
  have hsum_le : (∑ j : J, qF j / (qF j + qS j)) ≤ (Fintype.card J : ℝ) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset J), qF j / (qF j + qS j) ≤ 1 := fun j _ ↦
      (div_le_one (hpos j)).mpr (le_add_of_nonneg_right (hqS j))
    calc
      (∑ j : J, qF j / (qF j + qS j)) ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (Fintype.card J : ℝ) := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hcard | hcard
  · simp [hcard]
  · have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr hcard
    have havg : (1 / (Fintype.card J : ℝ)) * (∑ j : J, qF j / (qF j + qS j)) ≤ 1 := by
      calc
        (1 / (Fintype.card J : ℝ)) * (∑ j : J, qF j / (qF j + qS j)) ≤
            (1 / (Fintype.card J : ℝ)) * (Fintype.card J : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (le_of_lt hcard_pos))
        _ = 1 := one_div_mul_cancel (ne_of_gt hcard_pos)
    calc
      100 * (1 / (Fintype.card J : ℝ)) * (∑ j : J, qF j / (qF j + qS j)) =
          100 * ((1 / (Fintype.card J : ℝ)) * (∑ j : J, qF j / (qF j + qS j))) := by ring
      _ ≤ 100 * 1 := mul_le_mul_of_nonneg_left havg (by norm_num)
      _ = 100 := mul_one 100

/-- Emission-reduction-to-cost determinant ratio `|e_{j,f} - e_{j,s}| / (c_{j,f} - c_{j,s})`
used to rank items by carbon-abatement potential (Section 5.2, line 763). -/
noncomputable def emissionReductionCostRatio (p : ProductSpec) : ℝ :=
  |p.emissionFast - p.emissionSlow| / (p.costFast - p.costSlow)

theorem emissionReductionCostRatio_def (p : ProductSpec) :
    emissionReductionCostRatio p =
      |p.emissionFast - p.emissionSlow| / (p.costFast - p.costSlow) := by
  unfold emissionReductionCostRatio; rfl

@[simp] theorem emissionReductionCostRatio_apply (p : ProductSpec) :
    emissionReductionCostRatio p =
      |p.emissionFast - p.emissionSlow| / (p.costFast - p.costSlow) := by
  rw [emissionReductionCostRatio_def]

theorem emissionReductionCostRatio_nonneg {p : ProductSpec} (hc : p.costSlow < p.costFast) :
    0 ≤ emissionReductionCostRatio p := by
  rw [emissionReductionCostRatio_apply]
  exact div_nonneg (abs_nonneg _) (le_of_lt (sub_pos.mpr hc))

theorem emissionReductionCostRatio_pos {p : ProductSpec} (hc : p.costSlow < p.costFast)
    (he : p.emissionFast ≠ p.emissionSlow) :
    0 < emissionReductionCostRatio p := by
  rw [emissionReductionCostRatio_apply]
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (sub_pos.mpr hc)

/-! ### 2. Appendix B: Gaussian Copula Cholesky Factor -/

/-- Lower-triangular Cholesky matrix `A = [[1, 0], [ρ, √(1 - ρ²)]]` generating correlated bivariate
normal draws `W = A Z` from independent standard normals `Z` (Appendix B, line 979). -/
noncomputable def copulaCholeskyMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => ρ
    | 1, 1 => Real.sqrt (1 - ρ ^ 2)

theorem copulaCholeskyMatrix_def (ρ : ℝ) :
    copulaCholeskyMatrix ρ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => ρ
        | 1, 1 => Real.sqrt (1 - ρ ^ 2) := by
  unfold copulaCholeskyMatrix; rfl

@[simp] theorem copulaCholeskyMatrix_zero_zero (ρ : ℝ) :
    copulaCholeskyMatrix ρ 0 0 = 1 := by
  rw [copulaCholeskyMatrix_def]; rfl

@[simp] theorem copulaCholeskyMatrix_zero_one (ρ : ℝ) :
    copulaCholeskyMatrix ρ 0 1 = 0 := by
  rw [copulaCholeskyMatrix_def]; rfl

@[simp] theorem copulaCholeskyMatrix_one_zero (ρ : ℝ) :
    copulaCholeskyMatrix ρ 1 0 = ρ := by
  rw [copulaCholeskyMatrix_def]; rfl

@[simp] theorem copulaCholeskyMatrix_one_one (ρ : ℝ) :
    copulaCholeskyMatrix ρ 1 1 = Real.sqrt (1 - ρ ^ 2) := by
  rw [copulaCholeskyMatrix_def]; rfl

/-- Standard bivariate normal correlation matrix `Σ_ρ = [[1, ρ], [ρ, 1]]` (Appendix B, line 986). -/
def copulaCorrelationMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

theorem copulaCorrelationMatrix_def (ρ : ℝ) :
    copulaCorrelationMatrix ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by
  unfold copulaCorrelationMatrix; rfl

@[simp] theorem copulaCorrelationMatrix_apply (ρ : ℝ) (i j : Fin 2) :
    copulaCorrelationMatrix ρ i j = if i = j then 1 else ρ := by
  rw [copulaCorrelationMatrix_def]; rfl

theorem isSymm_copulaCorrelationMatrix (ρ : ℝ) :
    (copulaCorrelationMatrix ρ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Appendix B Cholesky factorization identity**: for `|ρ| ≤ 1`, `A Aᵀ = Σ_ρ`. -/
theorem copulaCholeskyMatrix_mul_transpose {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    copulaCholeskyMatrix ρ * (copulaCholeskyMatrix ρ)ᵀ = copulaCorrelationMatrix ρ := by
  have hnonneg : 0 ≤ 1 - ρ ^ 2 := by
    rcases abs_le.mp hρ with ⟨h1, h2⟩
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt hnonneg]
  ring

/-- Determinant of the Gaussian copula Cholesky factor `A`: `det(A) = √(1 - ρ²)`. -/
theorem det_copulaCholeskyMatrix (ρ : ℝ) :
    (copulaCholeskyMatrix ρ).det = Real.sqrt (1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp

/-- For strict correlation `|ρ| < 1`, the Cholesky factor `A` is nonsingular with `0 < det(A)`. -/
theorem det_copulaCholeskyMatrix_pos {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < (copulaCholeskyMatrix ρ).det := by
  rw [det_copulaCholeskyMatrix]
  refine Real.sqrt_pos.mpr ?_
  rcases abs_lt.mp hρ with ⟨h1, h2⟩
  nlinarith

/-- Linear transformation `W = A Z` mapping independent standard normal draws `Z` to correlated
bivariate normal draws `W` (Appendix B, step 2, line 993). -/
noncomputable def copulaLinearTransform (ρ : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (copulaCholeskyMatrix ρ).mulVec z

theorem copulaLinearTransform_def (ρ : ℝ) (z : Fin 2 → ℝ) :
    copulaLinearTransform ρ z = (copulaCholeskyMatrix ρ).mulVec z := by
  unfold copulaLinearTransform; rfl

@[simp] theorem copulaLinearTransform_zero (ρ : ℝ) (z : Fin 2 → ℝ) :
    copulaLinearTransform ρ z 0 = z 0 := by
  rw [copulaLinearTransform_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp

@[simp] theorem copulaLinearTransform_one (ρ : ℝ) (z : Fin 2 → ℝ) :
    copulaLinearTransform ρ z 1 = ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1 := by
  rw [copulaLinearTransform_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp

/-- **Appendix B bilinear covariance identity**: for independent standard normal covariance
`Σ_I = 1`, the transformed vector `W = A Z` has covariance `A * Σ_I * Aᵀ = Σ_ρ`. -/
theorem copulaLinearTransform_cov {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    copulaCholeskyMatrix ρ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (copulaCholeskyMatrix ρ)ᵀ = copulaCorrelationMatrix ρ := by
  rw [Matrix.mul_one]
  exact copulaCholeskyMatrix_mul_transpose hρ

/-! ### 3. Appendix C: `(BMS)` and `(SMS)` Dominance -/

/-- Itemwise emission feasibility `E_j(S_{j,f}, Δ_j) ≤ E_j^{max}` for all `j ∈ J` in Blanket
Mode Selection Problem `(BMS)` (Appendix C, line 1014). -/
def IsBMSFeasible {J : Type*} (itemCap : J → ℝ) (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) : Prop :=
  ∀ j : J, e j (π j) ≤ itemCap j

theorem IsBMSFeasible_def {J : Type*} (itemCap : J → ℝ) (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) :
    IsBMSFeasible itemCap e π = (∀ j : J, e j (π j) ≤ itemCap j) := by
  unfold IsBMSFeasible; rfl

@[simp] theorem IsBMSFeasible_iff {J : Type*} (itemCap : J → ℝ) (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) :
    IsBMSFeasible itemCap e π ↔ ∀ j : J, e j (π j) ≤ itemCap j := by
  rw [IsBMSFeasible_def]

/-- Whenever the itemized caps satisfy `∑_{j ∈ J} E_j^{max} ≤ E^{max}`, every `(BMS)`-feasible
policy is feasible for Problem `(P)` (Section 5.1, line 644). -/
theorem bmsFeasible_implies_assortmentFeasible {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (itemCap : J → ℝ) (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J)
    (hcap : (∑ j : J, itemCap j) ≤ spec.emissionCap)
    (hbms : IsBMSFeasible itemCap e π) :
    IsAssortmentFeasible spec e π := by
  rw [isAssortmentFeasible_iff, assortmentEmission_apply]
  exact le_trans (Finset.sum_le_sum fun j _ ↦ hbms j) hcap

/-- **Portfolio effect (`C_P ≤ C^{BMS}_P`)**: when `∑_{j ∈ J} E_j^{max} ≤ E^{max}`, the infimum
assortment cost over `(P)`-feasible policies is at most the infimum cost over `(BMS)`-feasible
policies (Section 5.1 & Appendix C). -/
theorem assortmentCost_le_bmsCost {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (itemCap : J → ℝ)
    (c e : J → DualIndexPolicy → ℝ) (hc_nonneg : ∀ j x, 0 ≤ c j x)
    (hcap : (∑ j : J, itemCap j) ≤ spec.emissionCap)
    (hne : {π : AssortmentPolicy J | IsBMSFeasible itemCap e π}.Nonempty) :
    sInf {val : ℝ | ∃ π, IsAssortmentFeasible spec e π ∧ val = ∑ j : J, c j (π j)} ≤
      sInf {val : ℝ | ∃ π, IsBMSFeasible itemCap e π ∧ val = ∑ j : J, c j (π j)} := by
  have hbdd :
      BddBelow {val : ℝ | ∃ π, IsAssortmentFeasible spec e π ∧ val = ∑ j : J, c j (π j)} := by
    refine ⟨0, ?_⟩
    rintro val ⟨π, _, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦ hc_nonneg j (π j)
  obtain ⟨π₀, hπ₀⟩ := hne
  refine le_csInf ⟨∑ j : J, c j (π₀ j), π₀, hπ₀, rfl⟩ ?_
  rintro val ⟨π, hπ, rfl⟩
  exact csInf_le hbdd ⟨π, bmsFeasible_implies_assortmentFeasible spec itemCap e π hcap hπ, rfl⟩

/-- Total static-mode cost `∑_{j ∈ J} (x_{j,f} C_{j,f}(S^*_{j,f}) + x_{j,s} C_{j,s}(S^*_{j,s}))`
in Problem `(SMS)` (Appendix C, line 1020). -/
def smsTotalCost {J : Type*} [Fintype J]
    (staticFastCost staticSlowCost : J → ℝ) (useFast : J → Bool) : ℝ :=
  ∑ j : J, if useFast j then staticFastCost j else staticSlowCost j

theorem smsTotalCost_def {J : Type*} [Fintype J]
    (staticFastCost staticSlowCost : J → ℝ) (useFast : J → Bool) :
    smsTotalCost staticFastCost staticSlowCost useFast =
      ∑ j : J, if useFast j then staticFastCost j else staticSlowCost j := by
  unfold smsTotalCost; rfl

@[simp] theorem smsTotalCost_apply {J : Type*} [Fintype J]
    (staticFastCost staticSlowCost : J → ℝ) (useFast : J → Bool) :
    smsTotalCost staticFastCost staticSlowCost useFast =
      ∑ j : J, if useFast j then staticFastCost j else staticSlowCost j := by
  rw [smsTotalCost_def]

/-- Total static-mode emissions `∑_{j ∈ J} (x_{j,f} E_{j,f} + x_{j,s} E_{j,s})` in Problem `(SMS)`
(Appendix C, line 1021). -/
def smsTotalEmission {J : Type*} [Fintype J]
    (staticFastEmission staticSlowEmission : J → ℝ) (useFast : J → Bool) : ℝ :=
  ∑ j : J, if useFast j then staticFastEmission j else staticSlowEmission j

theorem smsTotalEmission_def {J : Type*} [Fintype J]
    (staticFastEmission staticSlowEmission : J → ℝ) (useFast : J → Bool) :
    smsTotalEmission staticFastEmission staticSlowEmission useFast =
      ∑ j : J, if useFast j then staticFastEmission j else staticSlowEmission j := by
  unfold smsTotalEmission; rfl

@[simp] theorem smsTotalEmission_apply {J : Type*} [Fintype J]
    (staticFastEmission staticSlowEmission : J → ℝ) (useFast : J → Bool) :
    smsTotalEmission staticFastEmission staticSlowEmission useFast =
      ∑ j : J, if useFast j then staticFastEmission j else staticSlowEmission j := by
  rw [smsTotalEmission_def]

/-- Binary mode selection variables `(x_{j,f}, x_{j,s}) ∈ {(1, 0), (0, 1)}` with
`x_{j,s} = 1 - x_{j,f}` in Problem `(SMS)` (Appendix C, line 1022). -/
def smsBinaryIndicator {J : Type*} (useFast : J → Bool) (j : J) : ℝ × ℝ :=
  if useFast j then (1, 0) else (0, 1)

theorem smsBinaryIndicator_def {J : Type*} (useFast : J → Bool) (j : J) :
    smsBinaryIndicator useFast j = if useFast j then (1, 0) else (0, 1) := by
  unfold smsBinaryIndicator; rfl

theorem smsBinaryIndicator_sum_eq_one {J : Type*} (useFast : J → Bool) (j : J) :
    (smsBinaryIndicator useFast j).1 + (smsBinaryIndicator useFast j).2 = 1 := by
  rw [smsBinaryIndicator_def]
  split_ifs <;> norm_num

/-- Feasibility of a binary static mode selection `useFast : J → Bool` under the assortment-wide
emission cap `E^{max}` in Problem `(SMS)` (Appendix C, line 1021). -/
def IsSMSFeasible {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (staticFastEmission staticSlowEmission : J → ℝ)
    (useFast : J → Bool) : Prop :=
  smsTotalEmission staticFastEmission staticSlowEmission useFast ≤ spec.emissionCap

theorem IsSMSFeasible_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (staticFastEmission staticSlowEmission : J → ℝ)
    (useFast : J → Bool) :
    IsSMSFeasible spec staticFastEmission staticSlowEmission useFast =
      (smsTotalEmission staticFastEmission staticSlowEmission useFast ≤ spec.emissionCap) := by
  unfold IsSMSFeasible; rfl

@[simp] theorem IsSMSFeasible_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (staticFastEmission staticSlowEmission : J → ℝ)
    (useFast : J → Bool) :
    IsSMSFeasible spec staticFastEmission staticSlowEmission useFast ↔
      smsTotalEmission staticFastEmission staticSlowEmission useFast ≤ spec.emissionCap := by
  rw [IsSMSFeasible_def]

/-- At `Δ = 0`, every state `y` in `PipelineSimplex l 0` vanishes identically (`y = 0`). -/
theorem pipelineSimplex_zero_eq_zero {l : ℕ} (y : PipelineSimplex l 0) (r : Fin l) :
    y.1 r = 0 :=
  le_antisymm (y.val_le r) (y.val_nonneg r)

/-- At `Δ = 0`, stationary overshoot `O` and slow-mode orders `Q_s` vanish identically while
fast-mode orders equal realized demand `Q_f = D` (Section 5.1, line 636). -/
theorem stationary_zero_diff_orders {l : ℕ} [NeZero l] (z : PipelineSimplex l 0 × ℝ) :
    stationaryOvershoot z = 0 ∧
      (0 ≤ z.2 → stationarySlowOrder z = 0) ∧
      (0 ≤ z.2 → stationaryFastOrder z = z.2) := by
  refine ⟨?_, fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rw [stationaryOvershoot_apply, pipelineSimplex_zero_eq_zero z.1 0]
  · rw [stationarySlowOrder_apply, slowOrderFromState_apply,
      pipelineSimplex_zero_eq_zero z.1 0, pipelineSimplex_zero_eq_zero z.1 (lastStateIdx l),
      add_zero]
    exact min_eq_right hd
  · rw [stationaryFastOrder_apply, fastOrderFromState_apply,
      pipelineSimplex_zero_eq_zero z.1 0, pipelineSimplex_zero_eq_zero z.1 (lastStateIdx l),
      sub_zero, sub_zero]
    exact max_eq_right hd

/-- **Realization of pure fast-mode base-stock control at `Δ = 0`**: setting `Δ = 0` (`S_{j,s} =
S_{j,f}`) on the reduced pipeline simplex `PipelineSimplex (p.leadDiff + 1) 0` under nonnegative
demand `0 ≤ d t` yields zero overshoot `O^t = 0`, zero slow-mode orders `Q^t_s = 0`, fast-mode
orders `Q^t_f = D^t`, and pure fast base-stock net inventory
`I^t = S_{j,f} - ∑_{k=t-l_{j,f}}^{t-1} D^k` for all `t ≥ l_{j,f}` (Section 5.1, line 636). -/
theorem staticFastPolicy_realized (p : ProductSpec) (S_f : ℝ) {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t)
    (y₀ : PipelineSimplex (p.leadDiff + 1) 0) :
    S_f + (0 : ℝ) = S_f ∧
      (∀ t : ℕ, dualIndexOrbit (0 : ℝ) d y₀.1 t 0 = 0) ∧
      (∀ t : ℕ, slowOrderFromState (d t) (dualIndexOrbit (0 : ℝ) d y₀.1 t) = 0) ∧
      (∀ t : ℕ, fastOrderFromState (d t) (dualIndexOrbit (0 : ℝ) d y₀.1 t) = d t) ∧
      (∀ (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
        (t : ℕ), p.leadFast ≤ t →
        overshootSeq p S_f 0 d initPreInv initFast initSlow (t - p.leadFast) = 0 →
        netInventorySeq p S_f 0 d initPreInv initFast initSlow t =
          S_f - ∑ k ∈ Finset.Ico (t - p.leadFast) t, d k) := by
  have horbit_zero : ∀ (t : ℕ) (r : Fin (p.leadDiff + 1)),
      dualIndexOrbit (0 : ℝ) d y₀.1 t r = 0 := by
    intro t r
    refine le_antisymm ?_ ?_
    · exact dualIndexOrbit_le 0 hd y₀.val_nonneg y₀.sum_val_eq t r
    · exact dualIndexOrbit_nonneg 0 hd y₀.val_nonneg t r
  refine ⟨add_zero S_f, fun t ↦ horbit_zero t 0, fun t ↦ ?_, fun t ↦ ?_,
    fun initPreInv initFast initSlow t ht ho ↦ ?_⟩
  · rw [slowOrderFromState_apply, horbit_zero t 0, horbit_zero t _, add_zero]
    exact min_eq_right (hd t)
  · rw [fastOrderFromState_apply, horbit_zero t 0, horbit_zero t _, sub_zero, sub_zero]
    exact max_eq_right (hd t)
  · rw [netInventorySeq_eq_sub p S_f 0 d initPreInv initFast initSlow ht, ho, sub_zero]

/-- **Dynamic flexibility value (`C_P ≤ C^{SMS}_P`)**: whenever each static mode choice `b : Bool`
for product `j` is realized by a dual-index policy `π_static j b : DualIndexPolicy` with matching
cost and emissions, the infimum assortment cost over `(P)`-feasible policies is at most the infimum
cost over `(SMS)`-feasible static mode selections (Section 5.1 & Appendix C). -/
theorem assortmentCost_le_smsCost {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J)
    (staticFastCost staticSlowCost staticFastEmission staticSlowEmission : J → ℝ)
    (c e : J → DualIndexPolicy → ℝ) (hc_nonneg : ∀ j x, 0 ≤ c j x)
    (π_static : J → Bool → DualIndexPolicy)
    (hcost : ∀ j b, c j (π_static j b) = if b then staticFastCost j else staticSlowCost j)
    (hemiss : ∀ j b,
      e j (π_static j b) = if b then staticFastEmission j else staticSlowEmission j)
    (hne : {useFast : J → Bool |
      IsSMSFeasible spec staticFastEmission staticSlowEmission useFast}.Nonempty) :
    sInf {val : ℝ | ∃ π, IsAssortmentFeasible spec e π ∧ val = ∑ j : J, c j (π j)} ≤
      sInf {val : ℝ | ∃ useFast,
        IsSMSFeasible spec staticFastEmission staticSlowEmission useFast ∧
        val = smsTotalCost staticFastCost staticSlowCost useFast} := by
  have hbdd :
      BddBelow {val : ℝ | ∃ π, IsAssortmentFeasible spec e π ∧ val = ∑ j : J, c j (π j)} := by
    refine ⟨0, ?_⟩
    rintro val ⟨π, _, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦ hc_nonneg j (π j)
  obtain ⟨u₀, hu₀⟩ := hne
  refine le_csInf
    ⟨smsTotalCost staticFastCost staticSlowCost u₀, u₀, hu₀, rfl⟩ ?_
  rintro val ⟨useFast, husms, rfl⟩
  refine csInf_le hbdd ⟨fun j ↦ π_static j (useFast j), ?_, ?_⟩
  · rw [isAssortmentFeasible_iff, assortmentEmission_apply]
    simp only [hemiss, ← smsTotalEmission_apply]
    exact (IsSMSFeasible_iff spec staticFastEmission staticSlowEmission useFast).mp husms
  · simp only [hcost, smsTotalCost_apply]

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

/-- Symmetric two-point demand law `(1 / 2) δ_0 + (1 / 2) δ_2` on `ℝ` with mean `1`. -/
noncomputable def benchmarkDemandLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)

theorem benchmarkDemandLaw_def :
    benchmarkDemandLaw =
      (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ) := by
  unfold benchmarkDemandLaw; rfl

theorem isProbabilityMeasure_benchmarkDemandLaw :
    IsProbabilityMeasure benchmarkDemandLaw := by
  rw [benchmarkDemandLaw_def]
  exact ProbabilityTheory.isProbabilityMeasure_two_point_zero_two

instance instIsProbabilityMeasureBenchmarkDemandLaw :
    IsProbabilityMeasure benchmarkDemandLaw :=
  isProbabilityMeasure_benchmarkDemandLaw

theorem integrable_id_benchmarkDemandLaw :
    Integrable id benchmarkDemandLaw := by
  rw [benchmarkDemandLaw_def]
  exact ProbabilityTheory.integrable_id_two_point_zero_two

theorem ae_nonneg_benchmarkDemandLaw :
    ∀ᵐ d ∂benchmarkDemandLaw, 0 ≤ d := by
  rw [ae_iff, benchmarkDemandLaw_def]
  simp

theorem integral_id_benchmarkDemandLaw :
    ∫ d, d ∂benchmarkDemandLaw = 1 := by
  have hint0 : Integrable (fun d : ℝ ↦ d) ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hint2 : Integrable (fun d : ℝ ↦ d) ((1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [benchmarkDemandLaw_def, integral_add_measure hint0 hint2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, NNReal.smul_def,
    NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  push_cast
  norm_num

/-- Stationarity and critical-fractile optimal base-stock witness on `mixedBenchmarkAssortment`
with `benchmarkDemandLaw` and `Δ_j = 1 > 0`. -/
theorem exists_mixedBenchmark_stationarity_and_optimalBaseStock :
    let Δ : Fin 2 → ℝ := fun _ ↦ 1
    IsAssortmentType3 mixedBenchmarkAssortment ∧
      (∀ j : Fin 2, 0 < Δ j) ∧
      ∃ (π : ∀ j : Fin 2,
          Measure (PipelineSimplex ((mixedBenchmarkAssortment.product j).leadDiff + 1) (Δ j)))
        (S_f_star : Fin 2 → ℝ),
        (∀ j : Fin 2,
          IsProbabilityMeasure (π j) ∧
            (dualIndexKernel ((mixedBenchmarkAssortment.product j).leadDiff + 1) zero_le_one
              benchmarkDemandLaw).Invariant (π j)) ∧
        (∀ j : Fin 2,
          IsMinOn (fun S_f ↦
            productCost ((π j).prod benchmarkDemandLaw) (fun z ↦ z.2) stationaryOvershoot
              (mixedBenchmarkAssortment.product j) S_f
              (∫ z, stationaryFastOrder z ∂((π j).prod benchmarkDemandLaw))
              (∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw)))
            Set.univ (S_f_star j)) := by
  refine ⟨isAssortmentType3_mixedBenchmarkAssortment, fun _ ↦ zero_lt_one, ?_⟩
  have hex : ∀ j : Fin 2,
      ∃ πj : Measure (PipelineSimplex ((mixedBenchmarkAssortment.product j).leadDiff + 1) 1),
        IsProbabilityMeasure πj ∧
          (dualIndexKernel ((mixedBenchmarkAssortment.product j).leadDiff + 1) zero_le_one
            benchmarkDemandLaw).Invariant πj := fun j ↦
    exists_stationary_pipelineMeasure zero_le_one benchmarkDemandLaw
  choose π hπ_prob hπ_inv using hex
  have hLO_int : ∀ j : Fin 2,
      let _ := hπ_prob j
      Integrable
        (fun z : PipelineSimplex ((mixedBenchmarkAssortment.product j).leadDiff + 1) 1 × ℝ ↦
          z.2 - stationaryOvershoot z) ((π j).prod benchmarkDemandLaw) := by
    intro j
    have : IsProbabilityMeasure (π j) := hπ_prob j
    exact (integrable_id_benchmarkDemandLaw.comp_snd (π j)).sub
      (integrable_stationaryOvershoot (π j) benchmarkDemandLaw)
  refine ⟨π, fun j ↦
    optimalBaseStockFast ((π j).prod benchmarkDemandLaw)
      (fun z ↦ z.2 - stationaryOvershoot z) (mixedBenchmarkAssortment.product j),
    fun j ↦ ⟨hπ_prob j, hπ_inv j⟩, fun j ↦ ?_⟩
  have : IsProbabilityMeasure (π j) := hπ_prob j
  exact isMinOn_productCost_optimalBaseStockFast (hLO_int j)
    (mixedBenchmarkAssortment.product j) _ _

/-- Explicit two-product Type 3 assortment with Vietnam–Rotterdam apparel and Stuttgart/Shanghai
industrial NTM parameters and carbon cap `E^{max} = 100`. -/
noncomputable def concreteMixedAssortment : AssortmentSpec (Fin 2) where
  product := ![
    { costFast := 6.75
      costSlow := 0
      costFast_nonneg := by norm_num
      costSlow_nonneg := le_rfl
      leadFast := 0
      leadSlow := 3
      leadFast_lt_leadSlow := by decide
      holdingCost := 1
      holdingCost_pos := zero_lt_one
      penaltyCost := 9
      penaltyCost_pos := by norm_num
      emissionFast := airUnitEmission 1 10073
      emissionSlow := seaUnitEmission 1 17798
      emissionFast_nonneg := le_of_lt (airUnitEmission_pos zero_lt_one (by norm_num))
      emissionSlow_nonneg := le_of_lt (seaUnitEmission_pos zero_lt_one (by norm_num)) },
    { costFast := 6.75
      costSlow := 0
      costFast_nonneg := by norm_num
      costSlow_nonneg := le_rfl
      leadFast := 0
      leadSlow := 3
      leadFast_lt_leadSlow := by decide
      holdingCost := 1
      holdingCost_pos := zero_lt_one
      penaltyCost := 9
      penaltyCost_pos := by norm_num
      emissionFast := roadUnitEmission 1 633
      emissionSlow := seaUnitEmission 1 19492
      emissionFast_nonneg := le_of_lt (roadUnitEmission_pos zero_lt_one (by norm_num))
      emissionSlow_nonneg := le_of_lt (seaUnitEmission_pos zero_lt_one (by norm_num)) }]
  emissionCap := 100
  emissionCap_nonneg := by norm_num

theorem concreteMixedAssortment_def :
    concreteMixedAssortment =
      { product := ![
          { costFast := 6.75
            costSlow := 0
            costFast_nonneg := by norm_num
            costSlow_nonneg := le_rfl
            leadFast := 0
            leadSlow := 3
            leadFast_lt_leadSlow := by decide
            holdingCost := 1
            holdingCost_pos := zero_lt_one
            penaltyCost := 9
            penaltyCost_pos := by norm_num
            emissionFast := airUnitEmission 1 10073
            emissionSlow := seaUnitEmission 1 17798
            emissionFast_nonneg := le_of_lt (airUnitEmission_pos zero_lt_one (by norm_num))
            emissionSlow_nonneg := le_of_lt (seaUnitEmission_pos zero_lt_one (by norm_num)) },
          { costFast := 6.75
            costSlow := 0
            costFast_nonneg := by norm_num
            costSlow_nonneg := le_rfl
            leadFast := 0
            leadSlow := 3
            leadFast_lt_leadSlow := by decide
            holdingCost := 1
            holdingCost_pos := zero_lt_one
            penaltyCost := 9
            penaltyCost_pos := by norm_num
            emissionFast := roadUnitEmission 1 633
            emissionSlow := seaUnitEmission 1 19492
            emissionFast_nonneg := le_of_lt (roadUnitEmission_pos zero_lt_one (by norm_num))
            emissionSlow_nonneg := le_of_lt (seaUnitEmission_pos zero_lt_one (by norm_num)) }]
        emissionCap := 100
        emissionCap_nonneg := by norm_num } := by
  unfold concreteMixedAssortment; rfl

theorem isAssortmentType3_concreteMixedAssortment :
    IsAssortmentType3 concreteMixedAssortment := by
  rw [IsAssortmentType3_iff, concreteMixedAssortment_def]
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · exact seaUnitEmission_lt_airUnitEmission_vietnam_rotterdam zero_lt_one
  · exact roadUnitEmission_lt_seaUnitEmission_stuttgart_shanghai zero_lt_one

/-- On `concreteMixedAssortment`, the apparel item (`j = 0`) has a strictly larger
emission-reduction-to-cost ratio than the industrial item (`j = 1`) (Section 5.2). -/
theorem emissionReductionCostRatio_industrial_lt_apparel :
    emissionReductionCostRatio (concreteMixedAssortment.product 1) <
      emissionReductionCostRatio (concreteMixedAssortment.product 0) := by
  rw [emissionReductionCostRatio_apply, emissionReductionCostRatio_apply,
    concreteMixedAssortment_def]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [roadUnitEmission_apply, seaUnitEmission_apply, airUnitEmission_apply, seaUnitEmission_apply]
  rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]
  norm_num

/-- **Joint intended-domain non-vacuity witness**: on the non-degenerate two-product Type 3
assortment `concreteMixedAssortment` with symmetric two-point demand `benchmarkDemandLaw` and
positive base-stock differences `Δ_j = 1 > 0`, stationary invariant pipeline probability measures,
critical-fractile optimal fast base-stock levels `S_{j,f}^*`, and assortment-wide carbon emission
feasibility hold jointly. -/
theorem exists_joint_domain_witness :
    let Δ : Fin 2 → ℝ := fun _ ↦ 1
    IsAssortmentType3 concreteMixedAssortment ∧
      (∀ j : Fin 2, 0 < Δ j) ∧
      ∃ (π : ∀ j : Fin 2,
          Measure (PipelineSimplex ((concreteMixedAssortment.product j).leadDiff + 1) (Δ j)))
        (S_f_star : Fin 2 → ℝ),
        (∀ j : Fin 2,
          IsProbabilityMeasure (π j) ∧
            (dualIndexKernel ((concreteMixedAssortment.product j).leadDiff + 1) zero_le_one
              benchmarkDemandLaw).Invariant (π j)) ∧
        (∀ j : Fin 2,
          IsMinOn (fun S_f ↦
            productCost ((π j).prod benchmarkDemandLaw) (fun z ↦ z.2) stationaryOvershoot
              (concreteMixedAssortment.product j) S_f
              (∫ z, stationaryFastOrder z ∂((π j).prod benchmarkDemandLaw))
              (∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw)))
            Set.univ (S_f_star j)) ∧
        (∑ j : Fin 2,
          productEmission (concreteMixedAssortment.product j)
            (∫ z, stationaryFastOrder z ∂((π j).prod benchmarkDemandLaw))
            (∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw))) ≤
          concreteMixedAssortment.emissionCap := by
  refine ⟨isAssortmentType3_concreteMixedAssortment, fun _ ↦ zero_lt_one, ?_⟩
  have hex : ∀ j : Fin 2,
      ∃ πj : Measure (PipelineSimplex ((concreteMixedAssortment.product j).leadDiff + 1) 1),
        IsProbabilityMeasure πj ∧
          (dualIndexKernel ((concreteMixedAssortment.product j).leadDiff + 1) zero_le_one
            benchmarkDemandLaw).Invariant πj := fun j ↦
    exists_stationary_pipelineMeasure zero_le_one benchmarkDemandLaw
  choose π hπ_prob hπ_inv using hex
  have hLO_int : ∀ j : Fin 2,
      let _ := hπ_prob j
      Integrable
        (fun z : PipelineSimplex ((concreteMixedAssortment.product j).leadDiff + 1) 1 × ℝ ↦
          z.2 - stationaryOvershoot z) ((π j).prod benchmarkDemandLaw) := by
    intro j
    have : IsProbabilityMeasure (π j) := hπ_prob j
    exact (integrable_id_benchmarkDemandLaw.comp_snd (π j)).sub
      (integrable_stationaryOvershoot (π j) benchmarkDemandLaw)
  refine ⟨π, fun j ↦
    optimalBaseStockFast ((π j).prod benchmarkDemandLaw)
      (fun z ↦ z.2 - stationaryOvershoot z) (concreteMixedAssortment.product j),
    fun j ↦ ⟨hπ_prob j, hπ_inv j⟩, fun j ↦ ?_, ?_⟩
  · have : IsProbabilityMeasure (π j) := hπ_prob j
    exact isMinOn_productCost_optimalBaseStockFast (hLO_int j)
      (concreteMixedAssortment.product j) _ _
  · have hbounds : ∀ j : Fin 2,
        0 ≤ (∫ z, stationaryFastOrder z ∂((π j).prod benchmarkDemandLaw)) ∧
        (∫ z, stationaryFastOrder z ∂((π j).prod benchmarkDemandLaw)) ≤ 1 ∧
        0 ≤ (∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw)) ∧
        (∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw)) ≤ 1 := by
      intro j
      have : IsProbabilityMeasure (π j) := hπ_prob j
      have hae_d :
          ∀ᵐ z : PipelineSimplex ((concreteMixedAssortment.product j).leadDiff + 1) 1 × ℝ
            ∂((π j).prod benchmarkDemandLaw), 0 ≤ z.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := π j) (ν := benchmarkDemandLaw)).ae
          ae_nonneg_benchmarkDemandLaw
      have hqs_nonneg : 0 ≤ ∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hae_d] with z hz
        rw [stationarySlowOrder_apply]
        exact slowOrderFromState_nonneg hz (add_nonneg (z.1.val_nonneg 0) (z.1.val_nonneg _))
      have hO_nonneg : 0 ≤ ∫ z, stationaryOvershoot z ∂((π j).prod benchmarkDemandLaw) := by
        refine integral_nonneg fun z ↦ ?_
        rw [stationaryOvershoot_apply]
        exact z.1.val_nonneg 0
      have hqs_rel := stationary_expected_slowOrder_eq
        (concreteMixedAssortment.product j) zero_le_one ae_nonneg_benchmarkDemandLaw (hπ_inv j)
      have hld_ge_one : (1 : ℝ) ≤ ((concreteMixedAssortment.product j).leadDiff : ℝ) := by
        exact_mod_cast (concreteMixedAssortment.product j).one_le_leadDiff
      have hqs_le_one : (∫ z, stationarySlowOrder z ∂((π j).prod benchmarkDemandLaw)) ≤ 1 := by
        nlinarith
      have hqf_rel := stationary_expected_fastOrder_eq
        (concreteMixedAssortment.product j) (π j) benchmarkDemandLaw
        ae_nonneg_benchmarkDemandLaw integrable_id_benchmarkDemandLaw
      rw [integral_id_benchmarkDemandLaw] at hqf_rel
      refine ⟨by linarith, by linarith, hqs_nonneg, hqs_le_one⟩
    obtain ⟨hqf0_0, hqf0_1, hqs0_0, hqs0_1⟩ := hbounds 0
    obtain ⟨hqf1_0, hqf1_1, hqs1_0, hqs1_1⟩ := hbounds 1
    rw [Fin.sum_univ_two, productEmission_apply, productEmission_apply]
    set qf0 := ∫ z, stationaryFastOrder z ∂((π 0).prod benchmarkDemandLaw)
    set qs0 := ∫ z, stationarySlowOrder z ∂((π 0).prod benchmarkDemandLaw)
    set qf1 := ∫ z, stationaryFastOrder z ∂((π 1).prod benchmarkDemandLaw)
    set qs1 := ∫ z, stationarySlowOrder z ∂((π 1).prod benchmarkDemandLaw)
    rw [concreteMixedAssortment_def]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [airUnitEmission_apply, seaUnitEmission_apply, roadUnitEmission_apply, seaUnitEmission_apply]
    nlinarith

end

end Papers.arxiv_2207_11099
