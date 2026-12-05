module

/-
Source paper attribution (adapted work):
- Title: The perturbation bound of the extended vertical linear complementarity problem
- Authors: Shiliang Wu, Wen Li, Hehui Wang
- Source: https://arxiv.org/abs/2210.01268 (arXiv:2210.01268v1)
- Copyright: Copyright © 2022 Shiliang Wu, Wen Li, Hehui Wang. Retained by the authors.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranty under CC BY 4.0 Section 5.
- Modification notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
- Non-endorsement: The authors and licensors do not endorse this adaptation.
-/

public import Papers.arxiv_2210_01268.Defs
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import PaperLib.Optimization.Complementarity.PositivelyBounded

/-!
# Perturbation Framework for EVLCP and VLCP (`arXiv:2210.01268v1`, Sections 1 and 3.1)

Formalizes the Gowda–Sznajder unique solvability characterization for `EVLCP(M, q)`, the general
perturbation framework in Section 3.1 (Theorem 3.1, Remark 3.1, Lemma 3.1, Lemma 3.2, Theorem 3.2,
Theorem 3.3, Remark 3.2), and the classical LCP perturbation bounds in Section 1 (Lemmas 1.1–1.2).
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix Complementarity
open scoped ENNReal NNReal BigOperators

/-! ### Basic Properties of Norms, Diagonal Partitions, and Perturbation Constants -/

section BasicAPI

variable {ι : Type*} [Fintype ι]

theorem vecLpNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : ι → ℝ) :
    vecLpNorm p (x - y) ≤ vecLpNorm p x + vecLpNorm p y := by
  simpa [sub_eq_add_neg] using vecLpNorm_add_le p x (-y)

theorem matLpNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpNorm p (A - B) ≤ matLpNorm p A + matLpNorm p B := by
  simpa [sub_eq_add_neg] using matLpNorm_add_le p A (-B)

theorem matLpNorm_one_le [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    matLpNorm p (1 : Matrix ι ι ℝ) ≤ 1 := by
  rw [← Matrix.diagonal_one]
  exact matLpNorm_diagonal_le_one p fun _ ↦ ⟨zero_le_one, le_rfl⟩

theorem matLpNorm_one [DecidableEq ι] [Nonempty ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    matLpNorm p (1 : Matrix ι ι ℝ) = 1 := by
  rw [matLpNorm_def, matLpLin_one]
  exact ContinuousLinearMap.norm_id

theorem weightedSumMatrix_mulVec {k : ℕ} (M D : Fin (k + 1) → Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedSumMatrix M D *ᵥ x = ∑ i : Fin (k + 1), D i *ᵥ (M i *ᵥ x) := by
  simp [weightedSumMatrix_def, sum_mulVec, mulVec_mulVec]

theorem weightedSumMatrix_continuous {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) :
    Continuous (weightedSumMatrix M) := by
  let S_lin : (Fin (k + 1) → Matrix ι ι ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := weightedSumMatrix M
      map_add' := fun D₁ D₂ ↦ by
        simp only [weightedSumMatrix_def, add_mul, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c D ↦ by
        simp only [weightedSumMatrix_def, smul_mul_assoc, Finset.smul_sum, Pi.smul_apply,
          RingHom.id_apply] }
  exact LinearMap.continuous_of_finiteDimensional S_lin

variable [DecidableEq ι]

omit [Fintype ι] in
theorem diagPartitionSet_sum_eq_one {k : ℕ} {D : Fin (k + 1) → Matrix ι ι ℝ}
    (hD : D ∈ diagPartitionSet ι k) :
    ∑ i : Fin (k + 1), D i = 1 := by
  rw [diagPartitionSet_def] at hD
  exact hD.2

theorem matLpNorm_in_diagPartitionSet_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) (i : Fin (k + 1)) :
    matLpNorm p (D i) ≤ 1 := by
  rw [diagPartitionSet_def] at hD
  obtain ⟨⟨d, hd, hD_eq⟩, _⟩ := hD
  rw [hD_eq i]
  exact matLpNorm_diagonal_le_one p (hd i)

omit [Fintype ι] [DecidableEq ι] in
private lemma weightSimplexSet_isCompact [Finite ι] (k : ℕ) :
    IsCompact (weightSimplexSet ι k) := by
  cases nonempty_fintype ι
  let box : Set (Fin (k + 1) → (ι → ℝ)) := Set.Icc 0 (fun _ _ ↦ 1)
  have hbox_compact : IsCompact box := isCompact_Icc
  let sumFn : (Fin (k + 1) → (ι → ℝ)) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun d s ↦ ∑ i : Fin (k + 1), d i s
      map_add' := fun d₁ d₂ ↦ by ext s; simp [Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by ext s; simp [Finset.mul_sum] }
  have hsum_cont : Continuous sumFn := LinearMap.continuous_of_finiteDimensional sumFn
  have hsub : weightSimplexSet ι k = box ∩ sumFn ⁻¹' {fun _ ↦ 1} := by
    ext d
    simp only [mem_weightSimplexSet_iff, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, box, sumFn,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun i s ↦ (h1 i s).1, fun i s ↦ (h1 i s).2⟩, h2⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨fun i s ↦ ⟨h0 i s, h1 i s⟩, h2⟩⟩
  rw [hsub]
  exact hbox_compact.inter_right (isClosed_singleton.preimage hsum_cont)

omit [Fintype ι] in
theorem diagPartitionSet_isCompact [Finite ι] (k : ℕ) : IsCompact (diagPartitionSet ι k) := by
  cases nonempty_fintype ι
  have heq : diagPartitionSet ι k = diagOfWeights '' weightSimplexSet ι k := by
    ext D
    rw [mem_diagPartitionSet_iff_exists_weights]
    simp [eq_comm]
  rw [heq]
  refine (weightSimplexSet_isCompact k).image ?_
  refine continuous_pi fun i ↦ continuous_matrix fun s t ↦ ?_
  simp only [diagOfWeights_def]
  by_cases hst : s = t
  · subst hst
    simp only [diagonal_apply_eq]
    exact (continuous_apply s).comp (continuous_apply i)
  · simp only [diagonal_apply_ne _ hst]
    exact continuous_const

theorem HasRowWProperty.isUnit {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hM : HasRowWProperty M) {D : Fin (k + 1) → Matrix ι ι ℝ}
    (hD : D ∈ diagPartitionSet ι k) :
    IsUnit (weightedSumMatrix M D) :=
  (lemma_2_2 M).mp hM D hD

theorem HasRowWProperty.det_ne_zero {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hM : HasRowWProperty M) {D : Fin (k + 1) → Matrix ι ι ℝ}
    (hD : D ∈ diagPartitionSet ι k) :
    (weightedSumMatrix M D).det ≠ 0 :=
  Matrix.isUnit_iff_isUnit_det _ |>.mp (hM.isUnit hD) |>.ne_zero

omit [DecidableEq ι] in
private lemma continuous_matLpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (matLpNorm p : Matrix ι ι ℝ → ℝ) := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] (WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ)) :=
    { toFun := matLpLin p
      map_add' := matLpLin_add p
      map_smul' := matLpLin_smul p }
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have heq : (matLpNorm p : Matrix ι ι ℝ → ℝ) = fun A ↦ ‖L A‖ := by
    funext A; exact matLpNorm_def p A
  rw [heq]
  exact continuous_norm.comp hL

private lemma bddAbove_alphaConst_image (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M) (i : Fin (k + 1)) :
    BddAbove ((fun D ↦ matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i)) '' diagPartitionSet ι k) := by
  have hcont_S : Continuous (weightedSumMatrix M) := weightedSumMatrix_continuous M
  let f : (Fin (k + 1) → Matrix ι ι ℝ) → Matrix ι ι ℝ := fun D ↦
    (((weightedSumMatrix M D).det)⁻¹ • (weightedSumMatrix M D).adjugate) * D i
  have hf_cont : ContinuousOn f (diagPartitionSet ι k) := by
    have hdet : ContinuousOn (fun D ↦ ((weightedSumMatrix M D).det)⁻¹) (diagPartitionSet ι k) :=
      (hcont_S.matrix_det.continuousOn).inv₀ fun D hD ↦ hM.det_ne_zero hD
    have hadj : ContinuousOn (fun D ↦ (weightedSumMatrix M D).adjugate) (diagPartitionSet ι k) :=
      hcont_S.matrix_adjugate.continuousOn
    exact (hdet.smul hadj).mul (continuous_apply i).continuousOn
  have h_eq : Set.EqOn (fun D ↦ matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i))
      (fun D ↦ matLpNorm p (f D)) (diagPartitionSet ι k) := by
    intro D _
    dsimp [f]
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hcomp : IsCompact
      ((fun D ↦ matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i)) '' diagPartitionSet ι k) := by
    rw [Set.image_congr h_eq]
    exact (diagPartitionSet_isCompact k).image_of_continuousOn
      ((continuous_matLpNorm p).comp_continuousOn hf_cont)
  exact hcomp.bddAbove

theorem alphaConst_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (i : Fin (k + 1)) :
    0 ≤ alphaConst p M i := by
  rw [alphaConst_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨D, _, rfl⟩
  exact matLpNorm_nonneg p _

theorem le_alphaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) (i : Fin (k + 1)) :
    matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i) ≤ alphaConst p M i := by
  rw [alphaConst_def]
  exact le_csSup (bddAbove_alphaConst_image p hM i) ⟨D, hD, rfl⟩

theorem alphaInftyConst_eq_alphaConst_top {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (i : Fin (k + 1)) :
    alphaInftyConst M i = alphaConst ⊤ M i :=
  alphaInftyConst_def M i

theorem tildeAlphaConst_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (i : Fin k) :
    0 ≤ tildeAlphaConst p M i := by
  rw [tildeAlphaConst_def]
  exact alphaConst_nonneg p (vlcpBlockMatrix M) i.succ

theorem le_tildeAlphaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin k → Matrix ι ι ℝ} (hM : HasRowWProperty (vlcpBlockMatrix M))
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) (i : Fin k) :
    matLpNorm p ((weightedSumMatrix (vlcpBlockMatrix M) D)⁻¹ * D i.succ) ≤
      tildeAlphaConst p M i := by
  rw [tildeAlphaConst_def]
  exact le_alphaConst p hM hD i.succ

theorem tauConst_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) {η : ℝ} (hη : η < 1) (i : Fin (k + 1)) :
    0 ≤ tauConst p M η i := by
  rw [tauConst_def]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hη.le)) (alphaConst_nonneg p M i)

theorem tildeTauConst_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) {η : ℝ} (hη : η < 1) (i : Fin k) :
    0 ≤ tildeTauConst p M η i := by
  rw [tildeTauConst_def]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hη.le)) (tildeAlphaConst_nonneg p M i)

theorem betaConst_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix ι ι ℝ) :
    0 ≤ betaConst p M := by
  rw [betaConst_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨d, _, rfl⟩
  exact matLpNorm_nonneg p _

theorem matLpNorm_inv_weightedSumMatrix_le_sum_alphaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) :
    matLpNorm p (weightedSumMatrix M D)⁻¹ ≤ ∑ i : Fin (k + 1), alphaConst p M i := by
  have hid : (weightedSumMatrix M D)⁻¹ =
      ∑ i : Fin (k + 1), (weightedSumMatrix M D)⁻¹ * D i := by
    rw [← Finset.mul_sum, diagPartitionSet_sum_eq_one hD, Matrix.mul_one]
  rw [hid]
  exact (matLpNorm_sum_le p Finset.univ _).trans
    (Finset.sum_le_sum fun i _ ↦ le_alphaConst p hM hD i)

end BasicAPI

/-! ### Difference Identities for `vecMin` and `evlcpMap` (Equation 3.1) -/

section DifferenceIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Componentwise difference representation for `vecMin`: for any two vector tuples `r₁, r₂`,
there exists `D ∈ diagPartitionSet ι k` such that
`vecMin r₁ - vecMin r₂ = ∑ i, D i *ᵥ (r₁ i - r₂ i)` (`\label{p11}`, L319–336). -/
theorem vecMin_sub_mem_diagPartitionSet (r₁ r₂ : Fin (k + 1) → (ι → ℝ)) :
    ∃ D ∈ diagPartitionSet ι k,
      vecMin r₁ - vecMin r₂ = ∑ i : Fin (k + 1), D i *ᵥ (r₁ i - r₂ i) := by
  have hex : ∀ s : ι, ∃ lam : Fin (k + 1) → ℝ,
      (∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i : Fin (k + 1), lam i = 1 ∧
      vecMin r₁ s - vecMin r₂ s = ∑ i : Fin (k + 1), lam i * (r₁ i s - r₂ i s) := by
    intro s
    simp only [vecMin_apply]
    exact lemma_2_1 (fun i ↦ r₁ i s) (fun i ↦ r₂ i s)
  choose lam hlam_Icc hlam_sum hlam_eq using hex
  let d : Fin (k + 1) → (ι → ℝ) := fun i s ↦ lam s i
  have hd : d ∈ weightSimplexSet ι k := by
    rw [mem_weightSimplexSet_iff]
    exact ⟨fun i s ↦ hlam_Icc s i, fun s ↦ hlam_sum s⟩
  refine ⟨diagOfWeights d, diagOfWeights_mem_diagPartitionSet hd, ?_⟩
  ext s
  simpa [diagOfWeights_def, mulVec_diagonal, d] using hlam_eq s

/-- Difference representation for `evlcpMap` across two general pairs `(M₁, q₁, x₁)` and
`(M₂, q₂, x₂)` (L319–336). -/
theorem evlcpMap_sub_mem_diagPartitionSet
    (M₁ M₂ : Fin (k + 1) → Matrix ι ι ℝ) (q₁ q₂ : Fin (k + 1) → (ι → ℝ)) (x₁ x₂ : ι → ℝ) :
    ∃ D ∈ diagPartitionSet ι k,
      evlcpMap M₁ q₁ x₁ - evlcpMap M₂ q₂ x₂ =
        ∑ i : Fin (k + 1), D i *ᵥ ((M₁ i *ᵥ x₁ + q₁ i) - (M₂ i *ᵥ x₂ + q₂ i)) := by
  rw [evlcpMap_def, evlcpMap_def]
  exact vecMin_sub_mem_diagPartitionSet (fun i ↦ M₁ i *ᵥ x₁ + q₁ i) (fun i ↦ M₂ i *ᵥ x₂ + q₂ i)

/-- Difference representation for `evlcpMap` with the same block matrix `M` and two vectors
`q₁, q₂` and `x₁, x₂`. -/
theorem evlcpMap_sub_same_matrix_mem_diagPartitionSet
    (M : Fin (k + 1) → Matrix ι ι ℝ) (q₁ q₂ : Fin (k + 1) → (ι → ℝ)) (x₁ x₂ : ι → ℝ) :
    ∃ D ∈ diagPartitionSet ι k,
      evlcpMap M q₁ x₁ - evlcpMap M q₂ x₂ =
        weightedSumMatrix M D *ᵥ (x₁ - x₂) + ∑ i : Fin (k + 1), D i *ᵥ (q₁ i - q₂ i) := by
  obtain ⟨D, hD, hEq⟩ := evlcpMap_sub_mem_diagPartitionSet M M q₁ q₂ x₁ x₂
  refine ⟨D, hD, hEq.trans ?_⟩
  rw [weightedSumMatrix_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (M i *ᵥ x₁ + q₁ i) - (M i *ᵥ x₂ + q₂ i) =
      M i *ᵥ (x₁ - x₂) + (q₁ i - q₂ i) := by
    rw [mulVec_sub, add_sub_add_comm]
  rw [hsub, mulVec_add]

/-- Difference representation for `evlcpMap M q` at two points `x₁, x₂`. -/
theorem evlcpMap_sub_same_mem_diagPartitionSet
    (M : Fin (k + 1) → Matrix ι ι ℝ) (q : Fin (k + 1) → (ι → ℝ)) (x₁ x₂ : ι → ℝ) :
    ∃ D ∈ diagPartitionSet ι k,
      evlcpMap M q x₁ - evlcpMap M q x₂ = weightedSumMatrix M D *ᵥ (x₁ - x₂) := by
  obtain ⟨D, hD, hEq⟩ := evlcpMap_sub_same_matrix_mem_diagPartitionSet M q q x₁ x₂
  refine ⟨D, hD, hEq.trans ?_⟩
  simp

end DifferenceIdentities

/-! ### Gowda–Sznajder Theorem 17: Unique Solvability Characterization of EVLCP -/

section GowdaSznajder

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Under the row $\mathcal{W}$-property, the distance $\|x₁ - x₂\|_p$ is bounded by
$(\sum_i \alpha_i(\mathbf{M})) \|F(x₁) - F(x₂)\|_p$. -/
theorem vecLpNorm_sub_le_sum_alphaConst_mul_evlcpMap_sub [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    (q : Fin (k + 1) → (ι → ℝ)) (x₁ x₂ : ι → ℝ) :
    vecLpNorm p (x₁ - x₂) ≤
      (∑ i : Fin (k + 1), alphaConst p M i) *
        vecLpNorm p (evlcpMap M q x₁ - evlcpMap M q x₂) := by
  obtain ⟨D, hD, hEq⟩ := evlcpMap_sub_same_mem_diagPartitionSet M q x₁ x₂
  have hUnit := hM.isUnit hD
  have hinv : x₁ - x₂ = (weightedSumMatrix M D)⁻¹ *ᵥ (evlcpMap M q x₁ - evlcpMap M q x₂) := by
    rw [hEq, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hUnit),
      one_mulVec]
  calc
    vecLpNorm p (x₁ - x₂) =
        vecLpNorm p ((weightedSumMatrix M D)⁻¹ *ᵥ (evlcpMap M q x₁ - evlcpMap M q x₂)) := by
      rw [← hinv]
    _ ≤ matLpNorm p (weightedSumMatrix M D)⁻¹ *
        vecLpNorm p (evlcpMap M q x₁ - evlcpMap M q x₂) :=
      vecLpNorm_mulVec_le p _ _
    _ ≤ (∑ i : Fin (k + 1), alphaConst p M i) *
        vecLpNorm p (evlcpMap M q x₁ - evlcpMap M q x₂) :=
      mul_le_mul_of_nonneg_right (matLpNorm_inv_weightedSumMatrix_le_sum_alphaConst p hM hD)
        (vecLpNorm_nonneg p _)

/-- Residual error bound for any solution `x_star` of `EVLCP(M, q)` and any vector `x`. -/
theorem evlcp_solution_sub_le_sum_alphaConst_mul_evlcpMap [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    {q : Fin (k + 1) → (ι → ℝ)} {x_star : ι → ℝ} (hx : IsEVLCPSolution M q x_star) (x : ι → ℝ) :
    vecLpNorm p (x_star - x) ≤
      (∑ i : Fin (k + 1), alphaConst p M i) * vecLpNorm p (evlcpMap M q x) := by
  have h0 : evlcpMap M q x_star = 0 := (isEVLCPSolution_def M q x_star).mp hx
  simpa [h0] using vecLpNorm_sub_le_sum_alphaConst_mul_evlcpMap_sub p hM q x_star x

omit [Fintype ι] in
private lemma continuous_finset_inf' (t : ι) (s : Finset (Fin (k + 1))) :
    ∀ hs : s.Nonempty, Continuous (fun r : Fin (k + 1) → (ι → ℝ) ↦ s.inf' hs (fun i ↦ r i t)) := by
  induction s using Finset.cons_induction with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    intro hs
    have hproj : Continuous (fun r : Fin (k + 1) → (ι → ℝ) ↦ r a t) :=
      Continuous.comp (g := fun v : ι → ℝ ↦ v t) (f := fun r : Fin (k + 1) → (ι → ℝ) ↦ r a)
        (continuous_apply t) (continuous_apply a)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.cons_empty, Finset.inf'_singleton] using hproj
    · have hcons :
          (fun r : Fin (k + 1) → (ι → ℝ) ↦ (Finset.cons a s ha).inf' hs (fun i ↦ r i t)) =
            fun r ↦ min (r a t) (s.inf' hne (fun i ↦ r i t)) := by
        funext r
        exact Finset.inf'_cons hne _
      rw [hcons]
      exact hproj.min (ih hne)

omit [Fintype ι] in
private lemma continuous_vecMin :
    Continuous (vecMin : (Fin (k + 1) → (ι → ℝ)) → (ι → ℝ)) := by
  refine continuous_pi fun t ↦ ?_
  have heq : (fun r : Fin (k + 1) → (ι → ℝ) ↦ vecMin r t) =
      fun r ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ r i t) := by
    funext r; exact vecMin_apply r t
  rw [heq]
  exact continuous_finset_inf' t Finset.univ Finset.univ_nonempty

private lemma continuous_evlcpMap (M : Fin (k + 1) → Matrix ι ι ℝ)
    (q : Fin (k + 1) → (ι → ℝ)) :
    Continuous (evlcpMap M q) := by
  have heq : evlcpMap M q = fun x ↦ vecMin (fun i ↦ M i *ᵥ x + q i) := by
    funext x; exact evlcpMap_def M q x
  rw [heq]
  refine continuous_vecMin.comp (continuous_pi fun i ↦ ?_)
  exact ((M i).mulVecLin.toContinuousLinearMap.continuous).add continuous_const

/-- **Gowda–Sznajder (1996), Theorem 17 (forward direction)**: if `M` has the row
$\mathcal{W}$-property, then `EVLCP(M, q)` has a unique solution for every `q` (L235–237). -/
theorem HasRowWProperty.existsUnique_isEVLCPSolution
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    (q : Fin (k + 1) → (ι → ℝ)) :
    ∃! x : ι → ℝ, IsEVLCPSolution M q x := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have h0 : IsEVLCPSolution M q 0 := (isEVLCPSolution_def M q 0).mpr (Subsingleton.elim _ _)
    exact ⟨0, h0, fun y _ ↦ Subsingleton.elim y 0⟩
  · let C : ℝ≥0 := ⟨∑ i : Fin (k + 1), alphaConst ⊤ M i,
      Finset.sum_nonneg fun i _ ↦ alphaConst_nonneg ⊤ M i⟩
    have hanti : AntilipschitzWith C (evlcpMap M q) := by
      rw [antilipschitzWith_iff_le_mul_dist]
      intro x₁ x₂
      rw [dist_eq_norm, dist_eq_norm, ← vecLpNorm_top, ← vecLpNorm_top]
      exact vecLpNorm_sub_le_sum_alphaConst_mul_evlcpMap_sub ⊤ hM q x₁ x₂
    have hcont : Continuous (evlcpMap M q) := continuous_evlcpMap M q
    have hclosed : IsClosed (Set.range (evlcpMap M q)) := by
      refine IsSeqClosed.isClosed fun y b hy hb ↦ ?_
      choose x hx using hy
      have hfy : Filter.Tendsto (evlcpMap M q ∘ x) Filter.atTop (nhds b) := by
        simpa [Function.comp_def, hx] using hb
      have hcx : CauchySeq x := by
        refine ⟨inferInstance, le_trans ?_ hanti.comap_uniformity_le⟩
        rw [← Filter.map_le_iff_le_comap, Filter.prod_map_map_eq', Filter.map_map,
          Prod.map_comp_map, ← Filter.prod_map_map_eq']
        exact hfy.cauchySeq.2
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcx
      exact ⟨a, tendsto_nhds_unique ((hcont.tendsto a).comp ha) hfy⟩
    have hopen : IsOpen (Set.range (evlcpMap M q)) :=
      (Continuous.isOpenEmbedding_of_injective (E := ι → ℝ) (F := ι → ℝ)
        hcont hanti.injective rfl).isOpen_range
    have huniv : Set.range (evlcpMap M q) = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨evlcpMap M q 0, 0, rfl⟩
    have hmem : (0 : ι → ℝ) ∈ Set.range (evlcpMap M q) := by rw [huniv]; trivial
    obtain ⟨x, hx⟩ := hmem
    have hx_sol : IsEVLCPSolution M q x := (isEVLCPSolution_def M q x).mpr hx
    refine ⟨x, hx_sol, fun y hy ↦ ?_⟩
    have hy' : evlcpMap M q y = 0 := (isEVLCPSolution_def M q y).mp hy
    exact hanti.injective (hy'.trans hx.symm)

/-- **Gowda–Sznajder (1996), Theorem 17 (reverse direction)**: if `EVLCP(M, q)` has a unique
solution for every `q`, then `M` has the row $\mathcal{W}$-property (L235–237). -/
theorem hasRowWProperty_of_forall_existsUnique_isEVLCPSolution
    {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hsol : ∀ q : Fin (k + 1) → (ι → ℝ), ∃! x : ι → ℝ, IsEVLCPSolution M q x) :
    HasRowWProperty M := by
  classical
  rw [lemma_2_2]
  intro D hD
  obtain ⟨d, hd, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
  rw [mem_weightSimplexSet_iff] at hd
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  set v : ι → ℝ := x - y
  have hSv : weightedSumMatrix M (diagOfWeights d) *ᵥ v = 0 := by
    dsimp [v]; rw [mulVec_sub, hxy, sub_self]
  rw [weightedSumMatrix_mulVec] at hSv
  have hcoord : ∀ s : ι, ∑ i : Fin (k + 1), d i s * (M i *ᵥ v) s = 0 := fun s ↦ by
    have hs := congrFun hSv s
    simp only [Finset.sum_apply, Pi.zero_apply, diagOfWeights_apply, mulVec_diagonal] at hs
    exact hs
  let q : Fin (k + 1) → (ι → ℝ) := fun i s ↦
    if 0 < d i s then max 0 (-(M i *ᵥ v) s) else |(M i *ᵥ v) s| + 1
  have h0_sol : IsEVLCPSolution M q 0 := by
    rw [isEVLCPSolution_iff]
    refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
    · simp only [mulVec_zero, zero_add, q]
      split_ifs
      · exact le_max_left 0 _
      · positivity
    · have hex : ∃ i : Fin (k + 1), 0 < d i s ∧ 0 ≤ (M i *ᵥ v) s := by
        by_contra hno
        push Not at hno
        have hpos_sum : 0 < ∑ i : Fin (k + 1), d i s * (-(M i *ᵥ v) s) := by
          have hex_pos : ∃ i : Fin (k + 1), 0 < d i s := by
            by_contra hall
            push Not at hall
            have h0 : ∑ i : Fin (k + 1), d i s = 0 :=
              Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hd.1 i s).1
            linarith [hd.2 s]
          obtain ⟨i₀, hi₀⟩ := hex_pos
          exact Finset.sum_pos' (fun i _ ↦ by
            rcases eq_or_lt_of_le (hd.1 i s).1 with hzero | hpos
            · rw [← hzero, zero_mul]
            · exact mul_nonneg hpos.le (neg_nonneg.mpr (hno i hpos).le))
            ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (neg_pos.mpr (hno i₀ hi₀))⟩
        have hneg_zero : ∑ i : Fin (k + 1), d i s * (-(M i *ᵥ v) s) = 0 := by
          simp only [mul_neg, Finset.sum_neg_distrib, hcoord s, neg_zero]
        exact hpos_sum.ne' hneg_zero
      obtain ⟨i, hdi, hMiv⟩ := hex
      refine ⟨i, ?_⟩
      simp [q, hdi, max_eq_left (neg_nonpos.mpr hMiv)]
  have hv_sol : IsEVLCPSolution M q v := by
    rw [isEVLCPSolution_iff]
    refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
    · simp only [Pi.add_apply, q]
      split_ifs
      · linarith [le_max_right (0 : ℝ) (-(M i *ᵥ v) s)]
      · linarith [neg_abs_le ((M i *ᵥ v) s)]
    · have hex : ∃ i : Fin (k + 1), 0 < d i s ∧ (M i *ᵥ v) s ≤ 0 := by
        by_contra hno
        push Not at hno
        have hpos_sum : 0 < ∑ i : Fin (k + 1), d i s * (M i *ᵥ v) s := by
          have hex_pos : ∃ i : Fin (k + 1), 0 < d i s := by
            by_contra hall
            push Not at hall
            have h0 : ∑ i : Fin (k + 1), d i s = 0 :=
              Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hd.1 i s).1
            linarith [hd.2 s]
          obtain ⟨i₀, hi₀⟩ := hex_pos
          exact Finset.sum_pos' (fun i _ ↦ by
            rcases eq_or_lt_of_le (hd.1 i s).1 with hzero | hpos
            · rw [← hzero, zero_mul]
            · exact mul_nonneg hpos.le (hno i hpos).le)
            ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hno i₀ hi₀)⟩
        exact hpos_sum.ne' (hcoord s)
      obtain ⟨i, hdi, hMiv⟩ := hex
      refine ⟨i, ?_⟩
      simp only [Pi.add_apply, q, hdi, ↓reduceIte, max_eq_right (neg_nonneg.mpr hMiv),
        add_neg_cancel]
  obtain ⟨z, _, huniq⟩ := hsol q
  have hv0 : v = 0 := (huniq v hv_sol).trans (huniq 0 h0_sol).symm
  exact sub_eq_zero.mp hv0

/-- **Gowda–Sznajder (1996), Theorem 17**: `EVLCP(M, q)` has a unique solution for every `q` if
and only if `M` has the row $\mathcal{W}$-property (L235–237). -/
theorem hasRowWProperty_iff_forall_existsUnique_isEVLCPSolution
    {M : Fin (k + 1) → Matrix ι ι ℝ} :
    HasRowWProperty M ↔ ∀ q : Fin (k + 1) → (ι → ℝ), ∃! x : ι → ℝ, IsEVLCPSolution M q x :=
  ⟨HasRowWProperty.existsUnique_isEVLCPSolution,
    hasRowWProperty_of_forall_existsUnique_isEVLCPSolution⟩

end GowdaSznajder

/-! ### Section 3.1: General Perturbation Bounds for EVLCP (Part 1) -/

section Section3_1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **Equation (3.1)** (`\label{eq:31}`, L347–349): if `x_star` solves `EVLCP(M, q)` and `y_star`
solves `EVLCP(M_tilde, q_tilde)`, then there exists `D ∈ diagPartitionSet ι k` such that
`weightedSumMatrix M D *ᵥ (x_star - y_star) =`
`∑ i, D i *ᵥ ((M_tilde i - M i) *ᵥ y_star + (q_tilde i - q i))`. -/
theorem evlcp_solution_sub_weightedSumMatrix_eq
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {x_star y_star : ι → ℝ}
    (hx : IsEVLCPSolution M q x_star) (hy : IsEVLCPSolution M_tilde q_tilde y_star) :
    ∃ D ∈ diagPartitionSet ι k,
      weightedSumMatrix M D *ᵥ (x_star - y_star) =
        ∑ i : Fin (k + 1), D i *ᵥ ((M_tilde i - M i) *ᵥ y_star + (q_tilde i - q i)) := by
  obtain ⟨D, hD, hEq⟩ := evlcpMap_sub_mem_diagPartitionSet M M_tilde q q_tilde x_star y_star
  have hx0 : evlcpMap M q x_star = 0 := (isEVLCPSolution_def M q x_star).mp hx
  have hy0 : evlcpMap M_tilde q_tilde y_star = 0 :=
    (isEVLCPSolution_def M_tilde q_tilde y_star).mp hy
  rw [hx0, hy0, sub_self] at hEq
  refine ⟨D, hD, ?_⟩
  rw [weightedSumMatrix_mulVec]
  have hsplit :
      ∑ i : Fin (k + 1), D i *ᵥ ((M i *ᵥ x_star + q i) - (M_tilde i *ᵥ y_star + q_tilde i)) =
        (∑ i : Fin (k + 1), D i *ᵥ (M i *ᵥ (x_star - y_star))) -
          ∑ i : Fin (k + 1), D i *ᵥ ((M_tilde i - M i) *ᵥ y_star + (q_tilde i - q i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mulVec_sub]
    congr 1
    ext s
    simp only [Pi.sub_apply, Pi.add_apply, mulVec_sub, sub_mulVec]
    ring
  exact sub_eq_zero.mp (hsplit ▸ hEq.symm)

/-- **Equation (3.2)** (`\label{p2}`, L351–356): under the row $\mathcal{W}$-property for `M`,
if `x_star` solves `EVLCP(M, q)` and `y_star` solves `EVLCP(M_tilde, q_tilde)`, then there exists
`D ∈ diagPartitionSet ι k` such that
`x_star - y_star =`
`∑ i, ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ y_star + (q_tilde i - q i))`. -/
theorem evlcp_solution_sub_eq_sum
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {x_star y_star : ι → ℝ} (hM : HasRowWProperty M)
    (hx : IsEVLCPSolution M q x_star) (hy : IsEVLCPSolution M_tilde q_tilde y_star) :
    ∃ D ∈ diagPartitionSet ι k,
      x_star - y_star =
        ∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ
            ((M_tilde i - M i) *ᵥ y_star + (q_tilde i - q i)) := by
  obtain ⟨D, hD, hEq⟩ := evlcp_solution_sub_weightedSumMatrix_eq hx hy
  have hdet : IsUnit (weightedSumMatrix M D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isUnit hD)
  refine ⟨D, hD, ?_⟩
  have hleft := congrArg ((weightedSumMatrix M D)⁻¹ *ᵥ ·) hEq
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_sum] at hleft
  refine hleft.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_mulVec]

/-- **Equation (3.3)** (`\label{eq:33}`, L368–375): general EVLCP residual perturbation bound
`‖x_star - y_star‖_p ≤ ∑ i, α_i(M) ‖(M_tilde_i - M_i) y_star + (q_tilde_i - q_i)‖_p`. -/
theorem evlcp_solution_sub_bound_eq_33 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {x_star y_star : ι → ℝ} (hM : HasRowWProperty M)
    (hx : IsEVLCPSolution M q x_star) (hy : IsEVLCPSolution M_tilde q_tilde y_star) :
    vecLpNorm p (x_star - y_star) ≤
      ∑ i : Fin (k + 1),
        alphaConst p M i * vecLpNorm p ((M_tilde i - M i) *ᵥ y_star + (q_tilde i - q i)) := by
  obtain ⟨D, hD, hEq⟩ := evlcp_solution_sub_eq_sum hM hx hy
  rw [hEq]
  refine (vecLpNorm_sum_le p Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (vecLpNorm_mulVec_le p _ _).trans
    (mul_le_mul_of_nonneg_right (le_alphaConst p hM hD i) (vecLpNorm_nonneg p _))

/-- **Theorem 3.1** (`\label{eq:34}`, L378–394): if `M` has the row $\mathcal{W}$-property, then
for any `q` and `q_tilde`, `EVLCP(M, q)` and `EVLCP(M, q_tilde)` have unique solutions `x_star`
and `y_star`, and any solutions satisfy
`‖x_star - y_star‖_p ≤ ∑ i, α_i(M) ‖q_tilde_i - q_i‖_p`. -/
theorem theorem_3_1 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    (q q_tilde : Fin (k + 1) → (ι → ℝ)) :
    (∃! x_star : ι → ℝ, IsEVLCPSolution M q x_star) ∧
    (∃! y_star : ι → ℝ, IsEVLCPSolution M q_tilde y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsEVLCPSolution M q x_star → IsEVLCPSolution M q_tilde y_star →
      vecLpNorm p (x_star - y_star) ≤
        ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i) := by
  refine ⟨hM.existsUnique_isEVLCPSolution q, hM.existsUnique_isEVLCPSolution q_tilde, ?_⟩
  intro x_star y_star hx hy
  simpa using evlcp_solution_sub_bound_eq_33 p hM hx hy

/-- **Lemma 3.1(1)** (`\label{3.1}`, L410–413, L422–436): if `M` has the row
$\mathcal{W}$-property, `η < 1`, and `A ∈ perturbationNeighborhood p M η`, then `A` has the row
$\mathcal{W}$-property. -/
theorem lemma_3_1_part1 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A : Fin (k + 1) → Matrix ι ι ℝ} {η : ℝ}
    (hM : HasRowWProperty M) (hη : η < 1) (hA : A ∈ perturbationNeighborhood p M η) :
    HasRowWProperty A := by
  have hsum : ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (A i - M i) < 1 :=
    (mem_perturbationNeighborhood_iff p |>.mp hA).trans_lt hη
  rw [lemma_2_2]
  intro D hD
  have hS : IsUnit (weightedSumMatrix M D) := hM.isUnit hD
  have hdetS : IsUnit (weightedSumMatrix M D).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  rw [← sub_eq_zero]
  set z : ι → ℝ := u - v
  have hz0 : weightedSumMatrix A D *ᵥ z = 0 := by dsimp [z]; rw [mulVec_sub, huv, sub_self]
  have hdecomp : weightedSumMatrix M D *ᵥ z = -∑ i : Fin (k + 1), (D i * (A i - M i)) *ᵥ z := by
    have h1 : weightedSumMatrix M D + ∑ i : Fin (k + 1), D i * (A i - M i) =
        weightedSumMatrix A D := by
      rw [weightedSumMatrix_def, weightedSumMatrix_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_add, add_sub_cancel]
    have h2 : (weightedSumMatrix M D + ∑ i : Fin (k + 1), D i * (A i - M i)) *ᵥ z = 0 := by
      rw [h1, hz0]
    rw [add_mulVec, sum_mulVec] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hz_eq : z = -∑ i : Fin (k + 1),
      (((weightedSumMatrix M D)⁻¹ * D i) * (A i - M i)) *ᵥ z := by
    have hleft := congrArg ((weightedSumMatrix M D)⁻¹ *ᵥ ·) hdecomp
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetS, one_mulVec, mulVec_neg, mulVec_sum] at hleft
    refine hleft.trans (congrArg Neg.neg ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_assoc, mulVec_mulVec]
  have hnorm_le : vecLpNorm p z ≤
      (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (A i - M i)) * vecLpNorm p z := by
    calc
      vecLpNorm p z = vecLpNorm p (∑ i : Fin (k + 1),
          (((weightedSumMatrix M D)⁻¹ * D i) * (A i - M i)) *ᵥ z) := by
        conv_lhs => rw [hz_eq, vecLpNorm_neg]
      _ ≤ ∑ i : Fin (k + 1),
          vecLpNorm p ((((weightedSumMatrix M D)⁻¹ * D i) * (A i - M i)) *ᵥ z) :=
        vecLpNorm_sum_le p Finset.univ _
      _ ≤ ∑ i : Fin (k + 1), (alphaConst p M i * matLpNorm p (A i - M i)) * vecLpNorm p z := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mulVec_mulVec]
        refine (vecLpNorm_mulVec_le p _ _).trans ?_
        refine (mul_le_mul (le_alphaConst p hM hD i) (vecLpNorm_mulVec_le p _ _)
          (vecLpNorm_nonneg p _) (alphaConst_nonneg p M i)).trans_eq (by ring)
      _ = (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (A i - M i)) * vecLpNorm p z :=
        (Finset.sum_mul _ _ _).symm
  have hznn : 0 ≤ vecLpNorm p z := vecLpNorm_nonneg p z
  have hzero : vecLpNorm p z = 0 := by
    by_contra hne
    have hpos : 0 < vecLpNorm p z := lt_of_le_of_ne hznn (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right hsum hpos]
  exact (vecLpNorm_eq_zero_iff p).mp hzero

/-- **Equation (3.6)** (`\label{36}`, L452–454): intermediate matrix norm bound
`‖S_A(D)⁻¹ D_i‖_p ≤ (1 - η)⁻¹ ‖S_M(D)⁻¹ D_i‖_p` for `A ∈ perturbationNeighborhood p M η`
with `η < 1`. -/
theorem lemma_3_1_eq_36 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A : Fin (k + 1) → Matrix ι ι ℝ} {η : ℝ}
    (hM : HasRowWProperty M) (hη : η < 1) (hA : A ∈ perturbationNeighborhood p M η)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) (i : Fin (k + 1)) :
    matLpNorm p ((weightedSumMatrix A D)⁻¹ * D i) ≤
      (1 - η)⁻¹ * matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i) := by
  have hA_W : HasRowWProperty A := lemma_3_1_part1 p hM hη hA
  have hdetM : IsUnit (weightedSumMatrix M D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isUnit hD)
  have hdetA : IsUnit (weightedSumMatrix A D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA_W.isUnit hD)
  set SM := weightedSumMatrix M D
  set SA := weightedSumMatrix A D
  have hSA_sub_SM : SA - SM = ∑ j : Fin (k + 1), D j * (A j - M j) := by
    simp only [SA, SM, weightedSumMatrix_def, ← Finset.sum_sub_distrib, ← mul_sub]
  have hid : SA⁻¹ * D i =
      SM⁻¹ * D i - (∑ j : Fin (k + 1), (SM⁻¹ * D j) * (A j - M j)) * (SA⁻¹ * D i) := by
    have hprod : (SM⁻¹ * (SA - SM)) * (SA⁻¹ * D i) = SM⁻¹ * D i - SA⁻¹ * D i := by
      rw [mul_sub, Matrix.nonsing_inv_mul _ hdetM, sub_mul, Matrix.one_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc SA SA⁻¹ (D i),
        Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mul]
    have hsum_eq : SM⁻¹ * (SA - SM) = ∑ j : Fin (k + 1), (SM⁻¹ * D j) * (A j - M j) := by
      rw [hSA_sub_SM, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_assoc]
    rw [← hsum_eq, hprod, sub_sub_cancel]
  have hsum_norm : matLpNorm p (∑ j : Fin (k + 1), (SM⁻¹ * D j) * (A j - M j)) ≤ η := by
    refine (matLpNorm_sum_le p Finset.univ _).trans (le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
      ((mem_perturbationNeighborhood_iff p).mp hA))
    exact (matLpNorm_mul_le p _ _).trans
      (mul_le_mul_of_nonneg_right (le_alphaConst p hM hD j) (matLpNorm_nonneg p _))
  have hnorm_ineq :
      matLpNorm p (SA⁻¹ * D i) ≤ matLpNorm p (SM⁻¹ * D i) + η * matLpNorm p (SA⁻¹ * D i) := by
    calc
      matLpNorm p (SA⁻¹ * D i)
        ≤ matLpNorm p (SM⁻¹ * D i) +
            matLpNorm p ((∑ j : Fin (k + 1), (SM⁻¹ * D j) * (A j - M j)) * (SA⁻¹ * D i)) := by
        conv_lhs => rw [hid]
        exact matLpNorm_sub_le p _ _
      _ ≤ matLpNorm p (SM⁻¹ * D i) + η * matLpNorm p (SA⁻¹ * D i) := by
        have h1 := matLpNorm_mul_le p (∑ j : Fin (k + 1), (SM⁻¹ * D j) * (A j - M j)) (SA⁻¹ * D i)
        have h2 := mul_le_mul_of_nonneg_right hsum_norm (matLpNorm_nonneg p (SA⁻¹ * D i))
        linarith
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη
  rw [← div_eq_inv_mul, le_div_iff₀' h1η_pos]
  linarith

/-- **Lemma 3.1(2)** (`\label{3.1}`, L414–420): if `M` has the row $\mathcal{W}$-property,
`η < 1`, and `A ∈ perturbationNeighborhood p M η`, then
`alphaConst p A i ≤ tauConst p M η i` for every `i`. -/
theorem lemma_3_1_part2 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A : Fin (k + 1) → Matrix ι ι ℝ} {η : ℝ}
    (hM : HasRowWProperty M) (hη : η < 1) (hA : A ∈ perturbationNeighborhood p M η)
    (i : Fin (k + 1)) :
    alphaConst p A i ≤ tauConst p M η i := by
  rw [alphaConst_def, tauConst_def]
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη
  refine csSup_le ((diagPartitionSet_nonempty k).image _) ?_
  rintro _ ⟨D, hD, rfl⟩
  exact (lemma_3_1_eq_36 p hM hη hA hD i).trans
    (mul_le_mul_of_nonneg_left (le_alphaConst p hM hD i) (inv_nonneg.mpr h1η_pos.le))

/-- **Lemma 3.1** (`\label{3.1}`, L410–456): combined statement of Lemma 3.1(1) and Lemma 3.1(2). -/
theorem lemma_3_1 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A : Fin (k + 1) → Matrix ι ι ℝ} {η : ℝ}
    (hM : HasRowWProperty M) (hη : η < 1) (hA : A ∈ perturbationNeighborhood p M η) :
    HasRowWProperty A ∧ ∀ i : Fin (k + 1), alphaConst p A i ≤ tauConst p M η i :=
  ⟨lemma_3_1_part1 p hM hη hA, lemma_3_1_part2 p hM hη hA⟩

end Section3_1

end Papers.arxiv_2210_01268
