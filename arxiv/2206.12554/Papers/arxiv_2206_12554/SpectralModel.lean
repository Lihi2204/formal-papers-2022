module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import Papers.arxiv_2206_12554.Defs

/-!
# Restricted Singular Values, Subgaussian-Type Random Matrices, and Rate Constants

Uniform restricted squared minimum singular values $\sigma_{\delta, \min}^2(A)$, subgaussian-type
random matrix predicates, and convergence-rate and step-size constants for QuantileRK and
QuantileABK under standard Lean axioms (`arXiv:2206.12554`).

## Main declarations

* **Restricted singular values**: `Papers.«arxiv-2206.12554».restrictedMinSingularValueSq`,
  `Papers.«arxiv-2206.12554».le_restrictedMinSingularValueSq_iff`,
  `Papers.«arxiv-2206.12554».restrictedMinSingularValueSq_eq_inf_card_eq`,
  `Papers.«arxiv-2206.12554».restrictedMinSingularValueSq_le_opNorm_sq`.
* **Subgaussian-type random matrix systems**:
  `Papers.«arxiv-2206.12554».IsSubgaussianTypeLiteral`,
  `Papers.«arxiv-2206.12554».IsSubgaussianType`,
  `Papers.«arxiv-2206.12554».IsSubgaussianType.isSubgaussianTypeLiteral`,
  `Papers.«arxiv-2206.12554».IsSubgaussianType.measureReal_abs_inner_le`,
  `Papers.«arxiv-2206.12554».IsSubgaussianType.one_le_K`.
* **Rate and step-size constants**: `Papers.«arxiv-2206.12554».steinerbergerRate`,
  `Papers.«arxiv-2206.12554».quantileABKC1`, `Papers.«arxiv-2206.12554».quantileABKC2Stmt`,
  `Papers.«arxiv-2206.12554».quantileABKC2Proof`,
  `Papers.«arxiv-2206.12554».quantileABKC2Proof_le_quantileABKC2Stmt`,
  `Papers.«arxiv-2206.12554».quantileABKOptAlphaStmt`,
  `Papers.«arxiv-2206.12554».quantileABKOptAlphaProof`.
* **Preliminary estimates**: `Papers.«arxiv-2206.12554».residualQuantile_le`,
  `Papers.«arxiv-2206.12554».sum_abs_inner_rowLp_le_sigma_max`,
  `Papers.«arxiv-2206.12554».norm_sum_rowLp_sq_le_sigma_max_sq`.

## Source correspondence

Corresponds to `arxiv_new.tex` (`arXiv:2206.12554`):
* `\label{def:subgausstype}`: `IsSubgaussianTypeLiteral`, `IsSubgaussianType`.
* `\label{smin_def}`: `restrictedMinSingularValueSq`, `restrictedMinSingularValueSq_eq_inf_card_eq`.
* `\label{thm:steiner}`: `steinerbergerRate`.
* `\label{thm:mainthm}`, `\label{cor:mainthmcor}`, `\label{alpha}`, `\label{c1}`, `\label{c2}`:
  `quantileABKC1`, `quantileABKC2Stmt`, `quantileABKC2Proof`, `quantileABKOptAlphaStmt`,
  `quantileABKOptAlphaProof`.
* `\label{lem:quantileestimate}`, `\label{lem:innerprodestimate}`, `\label{lem:normsum}`:
  `residualQuantile_le`, `sum_abs_inner_rowLp_le_sigma_max`, `norm_sum_rowLp_sq_le_sigma_max_sq`.

## Formalization notes

1. `\label{thm:mainthm}` prints denominator `q^2 m (1 - q - β)` in the third term of `c_2`, whereas
   `\label{c2}` derives `q^2 m^2 (1 - q - β)`; both `quantileABKC2Stmt` and `quantileABKC2Proof`
   are provided along with `quantileABKC2Proof_le_quantileABKC2Stmt`.
2. `\label{def:subgausstype}` states coordinate density bounds without row independence, whereas
   the cited submatrix spectral bounds require independent rows and uniform 1D directional
   densities; both `IsSubgaussianTypeLiteral` and `IsSubgaussianType` are formalized.
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator ProbabilityTheory

/-! ### 1. Restricted Minimum Singular Value $\sigma_{\delta, \min}^2(A)$ -/

section RestrictedMinSingularValue
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- For `δ ≤ 1`, `{τ : Finset m | δ * |m| ≤ |τ|}` is nonempty. -/
theorem nonempty_powerset_card_ge {δ : ℝ} (hδ : δ ≤ 1) :
    (Finset.univ.filter fun τ : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)).Nonempty :=
  ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [Finset.card_univ]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ⟩⟩

/-- Uniform restricted squared minimum singular value `σ_{δ, min}^2(A)` over `δ * |m| ≤ |τ|`. -/
noncomputable def restrictedMinSingularValueSq (A : Matrix m n ℝ) (δ : ℝ) : ℝ :=
  let F := Finset.univ.filter fun τ : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)
  if hF : F.Nonempty then
    (F.image fun τ : Finset m ↦ (A.finsetRowSubmatrix τ).minSingularValue ^ 2).min' (hF.image _)
  else 0

theorem restrictedMinSingularValueSq_def (A : Matrix m n ℝ) {δ : ℝ} (hδ : δ ≤ 1) :
    restrictedMinSingularValueSq A δ =
      ((Finset.univ.filter fun τ : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)).image
        fun τ : Finset m ↦ (A.finsetRowSubmatrix τ).minSingularValue ^ 2).min'
        ((nonempty_powerset_card_ge (m := m) hδ).image _) := by
  have hF := nonempty_powerset_card_ge (m := m) hδ
  simp only [restrictedMinSingularValueSq, hF, ↓reduceDIte]

theorem restrictedMinSingularValueSq_nonneg (A : Matrix m n ℝ) (δ : ℝ) :
    0 ≤ restrictedMinSingularValueSq A δ := by
  let F := Finset.univ.filter fun τ : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)
  let g : Finset m → ℝ := fun τ ↦ (A.finsetRowSubmatrix τ).minSingularValue ^ 2
  change 0 ≤ if hF : F.Nonempty then (F.image g).min' (hF.image g) else 0
  split_ifs with hF
  · obtain ⟨τ, _, heq⟩ := Finset.mem_image.mp ((F.image g).min'_mem (hF.image g))
    exact heq ▸ sq_nonneg _
  · exact le_rfl

theorem restrictedMinSingularValueSq_le_of_card_ge (A : Matrix m n ℝ) {δ : ℝ} {τ : Finset m}
    (hτ : δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)) :
    restrictedMinSingularValueSq A δ ≤ (A.finsetRowSubmatrix τ).minSingularValue ^ 2 := by
  have hmem : τ ∈ Finset.univ.filter (fun s : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (s.card : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩
  have hF : (Finset.univ.filter
      fun s : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (s.card : ℝ)).Nonempty := ⟨τ, hmem⟩
  simp only [restrictedMinSingularValueSq, hF, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

theorem le_restrictedMinSingularValueSq_iff (A : Matrix m n ℝ) {δ : ℝ} (hδ : δ ≤ 1) {c : ℝ} :
    c ≤ restrictedMinSingularValueSq A δ ↔
      ∀ τ : Finset m, δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ) →
        c ≤ (A.finsetRowSubmatrix τ).minSingularValue ^ 2 := by
  refine ⟨fun hc τ hτ ↦ hc.trans (restrictedMinSingularValueSq_le_of_card_ge A hτ), fun hall ↦ ?_⟩
  rw [restrictedMinSingularValueSq_def A hδ]; refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨τ, hτF, rfl⟩ := Finset.mem_image.mp hy; exact hall τ (Finset.mem_filter.mp hτF).2

theorem exists_finset_eq_restrictedMinSingularValueSq (A : Matrix m n ℝ) {δ : ℝ} (hδ : δ ≤ 1) :
    ∃ τ : Finset m, δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ) ∧
      (A.finsetRowSubmatrix τ).minSingularValue ^ 2 = restrictedMinSingularValueSq A δ := by
  let F := Finset.univ.filter fun τ : Finset m ↦ δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)
  let g : Finset m → ℝ := fun τ ↦ (A.finsetRowSubmatrix τ).minSingularValue ^ 2
  have hF : F.Nonempty := nonempty_powerset_card_ge (m := m) hδ
  rw [restrictedMinSingularValueSq_def A hδ]
  obtain ⟨τ, hτF, heq⟩ := Finset.mem_image.mp ((F.image g).min'_mem (hF.image g))
  exact ⟨τ, (Finset.mem_filter.mp hτF).2, heq⟩

/-- Fixed-cardinality infimum characterization when `(k : ℝ) = δ * |m|` and `k ≤ |m|`. -/
theorem restrictedMinSingularValueSq_eq_inf_card_eq (A : Matrix m n ℝ) {δ : ℝ} {k : ℕ}
    (hk_eq : (k : ℝ) = δ * (Fintype.card m : ℝ)) (hk_le : k ≤ Fintype.card m) :
    let Fk := (Finset.univ : Finset m).powersetCard k
    have hFk : Fk.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk_le)
    restrictedMinSingularValueSq A δ =
      (Fk.image fun τ : Finset m ↦
        (A.finsetRowSubmatrix τ).minSingularValue ^ 2).min' (hFk.image _) := by
  set Fk := (Finset.univ : Finset m).powersetCard k
  have hFk : Fk.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk_le)
  let g : Finset m → ℝ := fun τ ↦ (A.finsetRowSubmatrix τ).minSingularValue ^ 2
  rcases eq_or_ne (Fintype.card m) 0 with hm0 | hm_ne
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    have hk0 : k = 0 := by omega
    subst hk0
    have hF_eq : (Finset.univ.filter fun τ : Finset m ↦
        δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)) = Fk := by
      ext τ; have hτ : τ = ∅ := Finset.eq_empty_of_isEmpty τ; subst hτ
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun _ ↦ ⟨Finset.empty_subset _, Finset.card_empty⟩,
        fun _ ↦ ⟨Finset.mem_univ _, by simp⟩⟩
    simp only [restrictedMinSingularValueSq, hF_eq, hFk, ↓reduceDIte]
    rfl
  · have hpos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    have hle_mul : δ * (Fintype.card m : ℝ) ≤ 1 * (Fintype.card m : ℝ) := by
      rw [one_mul, ← hk_eq]; exact_mod_cast hk_le
    have hδ1 : δ ≤ 1 := le_of_mul_le_mul_right hle_mul hpos
    refine le_antisymm (Finset.le_min' _ _ _ fun y hy ↦ ?_) ?_
    · obtain ⟨τ, hτk, rfl⟩ := Finset.mem_image.mp hy
      exact restrictedMinSingularValueSq_le_of_card_ge A (by
        rw [← hk_eq, (Finset.mem_powersetCard.mp hτk).2])
    · rw [le_restrictedMinSingularValueSq_iff A hδ1]; intro τ hτ
      have hk_τ : k ≤ τ.card := by exact_mod_cast (hk_eq.trans_le hτ)
      obtain ⟨τ₀, hsub, hcard⟩ := Finset.exists_subset_card_eq hk_τ
      have hmem : τ₀ ∈ Fk := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem g hmem)).trans
        (pow_le_pow_left₀ (Matrix.minSingularValue_nonneg _)
          (A.minSingularValue_finsetRowSubmatrix_mono hsub) 2)

/-- `restrictedMinSingularValueSq A δ` never exceeds `‖A‖ ^ 2`. -/
theorem restrictedMinSingularValueSq_le_opNorm_sq (A : Matrix m n ℝ) (δ : ℝ) :
    restrictedMinSingularValueSq A δ ≤ ‖A‖ ^ 2 := by
  let U : Finset m := Finset.univ
  by_cases hδ : δ ≤ 1
  · exact (restrictedMinSingularValueSq_le_of_card_ge A (τ := U) (by
        rw [Finset.card_univ]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)).trans
      ((pow_le_pow_left₀ (Matrix.minSingularValue_nonneg _)
        (Matrix.minSingularValue_le_opNorm _) 2).trans
        (pow_le_pow_left₀ (norm_nonneg _) (A.opNorm_finsetRowSubmatrix_le U) 2))
  · rcases eq_or_ne (Fintype.card m) 0 with hm0 | hm_ne
    · exact (restrictedMinSingularValueSq_le_of_card_ge A (τ := ∅) (by simp [hm0])).trans
        ((pow_le_pow_left₀ (Matrix.minSingularValue_nonneg _)
          (Matrix.minSingularValue_le_opNorm _) 2).trans
          (pow_le_pow_left₀ (norm_nonneg _) (A.opNorm_finsetRowSubmatrix_le ∅) 2))
    · have hpos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
      have hempty : ¬ (Finset.univ.filter fun τ : Finset m ↦
          δ * (Fintype.card m : ℝ) ≤ (τ.card : ℝ)).Nonempty := by
        rintro ⟨τ, hτ⟩
        have h1 : (τ.card : ℝ) ≤ (Fintype.card m : ℝ) := by exact_mod_cast τ.card_le_univ
        linarith [(Finset.mem_filter.mp hτ).2, mul_lt_mul_of_pos_right (not_le.mp hδ) hpos]
      simp only [restrictedMinSingularValueSq, hempty, ↓reduceDIte]; exact sq_nonneg _

end RestrictedMinSingularValue

/-! ### 2. Subgaussian-Type Random Matrix Systems -/

section SubgaussianType

/-- Literal subgaussian-type random matrix predicate with entrywise density bound `D * √n`. -/
structure IsSubgaussianTypeLiteral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} (A : Ω → Matrix (Fin m) (Fin n) ℝ) (K D : ℝ) : Prop where
  /-- Positivity of `K`. -/
  K_pos : 0 < K
  /-- Positivity of `D`. -/
  D_pos : 0 < D
  /-- Entrywise measurability of `A`. -/
  measurable_entry : ∀ (i : Fin m) (j : Fin n), Measurable fun ω ↦ A ω i j
  /-- Unit Euclidean row norms. -/
  norm_rowLp : ∀ (ω : Ω) (i : Fin m), ‖(A ω).rowLp i‖ = 1
  /-- Mean-zero entries. -/
  integral_entry_eq_zero : ∀ (i : Fin m) (j : Fin n), ∫ ω, A ω i j ∂μ = 0
  /-- Isotropy of `√n • (A ω).rowLp i`. -/
  isotropic_rowLp : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)),
    ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2
  /-- Directional `ψ_2`-Orlicz norm bound `K` on the unit sphere. -/
  subgaussian_rowLp : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ = 1 →
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
      (fun ω ↦ ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ) μ ≤ ENNReal.ofReal K
  /-- Entrywise density dominated by `(D * √n) • volume`. -/
  map_entry_le : ∀ (i : Fin m) (j : Fin n),
    Measure.map (fun ω ↦ A ω i j) μ ≤ ENNReal.ofReal (D * Real.sqrt (n : ℝ)) • volume

theorem isSubgaussianTypeLiteral_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} (A : Ω → Matrix (Fin m) (Fin n) ℝ) (K D : ℝ) :
    IsSubgaussianTypeLiteral μ A K D ↔
      0 < K ∧ 0 < D ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
        (∀ ω i, ‖(A ω).rowLp i‖ = 1) ∧ (∀ i j, ∫ ω, A ω i j ∂μ = 0) ∧
        (∀ i x, ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2) ∧
        (∀ i x, ‖x‖ = 1 → MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
          (fun ω ↦ ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ) μ ≤ ENNReal.ofReal K) ∧
        (∀ i j, Measure.map (fun ω ↦ A ω i j) μ ≤
          ENNReal.ofReal (D * Real.sqrt (n : ℝ)) • volume) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Canonical subgaussian-type random matrix predicate with independent rows and uniform 1D
unit-direction projection density bound `D * √n`. -/
structure IsSubgaussianType {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} (A : Ω → Matrix (Fin m) (Fin n) ℝ) (K D : ℝ) : Prop where
  /-- Positivity of `K`. -/
  K_pos : 0 < K
  /-- Positivity of `D`. -/
  D_pos : 0 < D
  /-- Entrywise measurability of `A`. -/
  measurable_entry : ∀ (i : Fin m) (j : Fin n), Measurable fun ω ↦ A ω i j
  /-- Unit Euclidean row norms. -/
  norm_rowLp : ∀ (ω : Ω) (i : Fin m), ‖(A ω).rowLp i‖ = 1
  /-- Mean-zero entries. -/
  integral_entry_eq_zero : ∀ (i : Fin m) (j : Fin n), ∫ ω, A ω i j ∂μ = 0
  /-- Isotropy of `√n • (A ω).rowLp i`. -/
  isotropic_rowLp : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)),
    ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2
  /-- Directional `ψ_2`-Orlicz norm bound `K` on the unit sphere. -/
  subgaussian_rowLp : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ = 1 →
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
      (fun ω ↦ ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ) μ ≤ ENNReal.ofReal K
  /-- Mutual independence of the rows `i ↦ (A ω).rowLp i`. -/
  indep_rowLp : ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : Ω) ↦ (A ω).rowLp i) μ
  /-- Uniform 1D unit-direction marginal density bound `(D * √n) • volume`. -/
  map_inner_le : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ = 1 →
    Measure.map (fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ) μ ≤
      ENNReal.ofReal (D * Real.sqrt (n : ℝ)) • volume

theorem isSubgaussianType_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} (A : Ω → Matrix (Fin m) (Fin n) ℝ) (K D : ℝ) :
    IsSubgaussianType μ A K D ↔
      0 < K ∧ 0 < D ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
        (∀ ω i, ‖(A ω).rowLp i‖ = 1) ∧ (∀ i j, ∫ ω, A ω i j ∂μ = 0) ∧
        (∀ i x, ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2) ∧
        (∀ i x, ‖x‖ = 1 → MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
          (fun ω ↦ ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ) μ ≤ ENNReal.ofReal K) ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ (A ω).rowLp i) μ ∧
        (∀ i x, ‖x‖ = 1 → Measure.map (fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ) μ ≤
          ENNReal.ofReal (D * Real.sqrt (n : ℝ)) • volume) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

private lemma integrable_entry_of_unit_rowLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ A ω i j) (hnorm : ∀ ω i, ‖(A ω).rowLp i‖ = 1)
    (i : Fin m) (j : Fin n) : Integrable (fun ω ↦ A ω i j) μ :=
  Integrable.of_bound (hmeas i j).aestronglyMeasurable 1 <| ae_of_all _ fun ω ↦ by
    simpa [Matrix.rowLp_apply, hnorm ω i] using PiLp.norm_apply_le ((A ω).rowLp i) j

private lemma integrable_mul_entry_of_unit_rowLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ A ω i j) (hnorm : ∀ ω i, ‖(A ω).rowLp i‖ = 1)
    (i : Fin m) (j k : Fin n) :
    Integrable (fun ω ↦ (Real.sqrt (n : ℝ) * A ω i j) * (Real.sqrt (n : ℝ) * A ω i k)) μ :=
  Integrable.of_bound (((hmeas i j).const_mul _).mul ((hmeas i k).const_mul _)).aestronglyMeasurable
    (n : ℝ) <| ae_of_all _ fun ω ↦ by
      have hj : ‖A ω i j‖ ≤ 1 := by
        simpa [Matrix.rowLp_apply, hnorm ω i] using PiLp.norm_apply_le ((A ω).rowLp i) j
      have hk : ‖A ω i k‖ ≤ 1 := by
        simpa [Matrix.rowLp_apply, hnorm ω i] using PiLp.norm_apply_le ((A ω).rowLp i) k
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))
        (by positivity) (by positivity)).trans_eq
        (by rw [mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)])

/-- Equivalence between entrywise mean zero and directional mean zero of `√n • (A ω).rowLp i`. -/
theorem integral_entry_eq_zero_iff_inner_rowLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ A ω i j) (hnorm : ∀ ω i, ‖(A ω).rowLp i‖ = 1) :
    (∀ (i : Fin m) (j : Fin n), ∫ ω, A ω i j ∂μ = 0) ↔
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)),
        ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ∂μ = 0) := by
  refine ⟨fun hentry i x ↦ ?_, fun hinner i j ↦ ?_⟩
  · have hexp (ω : Ω) : ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ =
        ∑ j : Fin n, (Real.sqrt (n : ℝ) * x j) * A ω i j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.rowLp_apply]; ring
    rw [integral_congr_ae (ae_of_all _ hexp), integral_finsetSum _ fun j _ ↦
      (integrable_entry_of_unit_rowLp μ hmeas hnorm i j).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hentry i j, mul_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j))
    have h1 := hinner i (EuclideanSpace.single j 1)
    have hpt (ω : Ω) : ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        Real.sqrt (n : ℝ) * A ω i j := by
      simp [EuclideanSpace.inner_single_right, Matrix.rowLp_apply]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr hn_pos).ne'

/-- Equivalence between quadratic-form isotropy and entrywise covariance `δ_{j, k}`. -/
theorem isotropic_rowLp_iff_integral_mul_entry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ A ω i j) (hnorm : ∀ ω i, ‖(A ω).rowLp i‖ = 1) :
    (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)),
        ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2) ↔
      (∀ (i : Fin m) (j k : Fin n),
        ∫ ω, (Real.sqrt (n : ℝ) * A ω i j) * (Real.sqrt (n : ℝ) * A ω i k) ∂μ =
          if j = k then 1 else 0) := by
  have hint := integrable_mul_entry_of_unit_rowLp μ hmeas hnorm
  have hquad_exp (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
      ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n,
          (x j * x k) * ((Real.sqrt (n : ℝ) * A ω i j) * (Real.sqrt (n : ℝ) * A ω i k)) := by
    rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp [Matrix.rowLp_apply]; ring
  have hquad_int (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
      ∫ ω, ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ =
        ∑ j : Fin n, ∑ k : Fin n, (x j * x k) *
          ∫ ω, (Real.sqrt (n : ℝ) * A ω i j) * (Real.sqrt (n : ℝ) * A ω i k) ∂μ := by
    rw [integral_congr_ae (ae_of_all _ (hquad_exp i x)),
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hint i j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hint i j k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
  refine ⟨fun hiso i j k ↦ ?_, fun hcov i x ↦ ?_⟩
  · have hp (l : Fin n) (ω : Ω) :
        ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, EuclideanSpace.single l (1 : ℝ)⟫_ℝ =
          Real.sqrt (n : ℝ) * A ω i l := by
      simp [EuclideanSpace.inner_single_right, Matrix.rowLp_apply]
    have hdiag (l : Fin n) :
        ∫ ω, (Real.sqrt (n : ℝ) * A ω i l) * (Real.sqrt (n : ℝ) * A ω i l) ∂μ = 1 := by
      have hl := hiso i (EuclideanSpace.single l 1)
      rw [integral_congr_ae (ae_of_all _ fun ω ↦ by rw [hp l ω, sq]), horth.1 l, one_pow] at hl
      exact hl
    rcases eq_or_ne j k with rfl | hne
    · simp [hdiag j]
    · set f1 : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ) * A ω i j) * (Real.sqrt (n : ℝ) * A ω i j)
      set f2 : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ) * A ω i j) * (Real.sqrt (n : ℝ) * A ω i k)
      set f3 : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ) * A ω i k) * (Real.sqrt (n : ℝ) * A ω i k)
      have hf1 : Integrable f1 μ := hint i j j
      have hf2 : Integrable f2 μ := hint i j k
      have hf3 : Integrable f3 μ := hint i k k
      have hjk := hiso i (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)
      have hnorm_sum :
          ‖EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 2 := by
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth.2 hne),
          horth.1 j, horth.1 k]; norm_num
      have hexp_jk (ω : Ω) :
          ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i,
              EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)⟫_ℝ ^ 2 =
            (f1 ω + 2 * f2 ω) + f3 ω := by
        rw [inner_add_right, hp j ω, hp k ω]; dsimp only [f1, f2, f3]; ring
      have hsum_int : ∫ ω, ((f1 ω + 2 * f2 ω) + f3 ω) ∂μ =
          (∫ ω, f1 ω ∂μ + 2 * ∫ ω, f2 ω ∂μ) + ∫ ω, f3 ω ∂μ := by
        rw [integral_add (hf1.fun_add (hf2.const_mul 2)) hf3,
          integral_add hf1 (hf2.const_mul 2), integral_const_mul]
      rw [hnorm_sum, integral_congr_ae (ae_of_all _ hexp_jk), hsum_int,
        show ∫ ω, f1 ω ∂μ = 1 from hdiag j, show ∫ ω, f3 ω ∂μ = 1 from hdiag k] at hjk
      simp only [hne, ↓reduceIte]; linarith
  · rw [hquad_int, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hcov i j, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq]
    simp [Real.norm_eq_abs, sq]

theorem IsSubgaussianType.measurable_rowLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (i : Fin m) : Measurable fun ω ↦ (A ω).rowLp i := by
  simp_rw [Matrix.rowLp_def]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable.comp
    (Measurable.of_eval fun j ↦ h.measurable_entry i j)

theorem IsSubgaussianType.measurable_inner_rowLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ :=
  (continuous_id.inner continuous_const).measurable.comp (h.measurable_rowLp i)

/-- Canonical `IsSubgaussianType` implies `IsSubgaussianTypeLiteral`. -/
theorem IsSubgaussianType.isSubgaussianTypeLiteral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) : IsSubgaussianTypeLiteral μ A K D where
  K_pos := h.K_pos
  D_pos := h.D_pos
  measurable_entry := h.measurable_entry
  norm_rowLp := h.norm_rowLp
  integral_entry_eq_zero := h.integral_entry_eq_zero
  isotropic_rowLp := h.isotropic_rowLp
  subgaussian_rowLp := h.subgaussian_rowLp
  map_entry_le i j := by
    have hpt : (fun ω ↦ A ω i j) =
        (fun ω ↦ ⟪(A ω).rowLp i, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) := by
      ext ω; simp [EuclideanSpace.inner_single_right, Matrix.rowLp_apply]
    rw [hpt]
    exact h.map_inner_le i (EuclideanSpace.single j 1)
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n) |>.1 j)

/-- Small-ball probability bound `μ.real {ω | |⟪(A ω).rowLp i, x⟫_ℝ| ≤ t} ≤ 2 * D * √n * t`. -/
theorem IsSubgaussianType.measureReal_abs_inner_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (i : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | |⟪(A ω).rowLp i, x⟫_ℝ| ≤ t} ≤ 2 * D * Real.sqrt (n : ℝ) * t := by
  have hpre : {ω | |⟪(A ω).rowLp i, x⟫_ℝ| ≤ t} =
      (fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ) ⁻¹' Set.Icc (-t) t := by ext ω; simp [abs_le]
  have hmap : μ {ω | |⟪(A ω).rowLp i, x⟫_ℝ| ≤ t} ≤
      ENNReal.ofReal (2 * D * Real.sqrt (n : ℝ) * t) := by
    rw [hpre, ← Measure.map_apply (h.measurable_inner_rowLp i x) measurableSet_Icc]
    calc (Measure.map (fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ) μ) (Set.Icc (-t) t)
        ≤ (ENNReal.ofReal (D * Real.sqrt (n : ℝ)) • volume) (Set.Icc (-t) t) :=
          h.map_inner_le i x hx (Set.Icc (-t) t)
      _ = ENNReal.ofReal (D * Real.sqrt (n : ℝ)) * ENNReal.ofReal (2 * t) := by
          rw [smul_apply, smul_eq_mul, Real.volume_Icc]; congr 2; ring
      _ = ENNReal.ofReal (2 * D * Real.sqrt (n : ℝ) * t) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg h.D_pos.le (Real.sqrt_nonneg _))]; congr 1; ring
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmap).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h.D_pos.le)
      (Real.sqrt_nonneg _)) ht))

/-- Any nonempty `IsSubgaussianTypeLiteral` matrix has `1 ≤ K` from unit directional variance and
`t ≤ exp t - 1`. -/
theorem IsSubgaussianTypeLiteral.one_le_K {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianTypeLiteral μ A K D) (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ K := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ 1
  have hx₀ : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j₀
  set Z : Ω → ℝ := fun ω ↦ ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i₀, x₀⟫_ℝ
  have hZ_eq (ω : Ω) : Z ω = Real.sqrt (n : ℝ) * A ω i₀ j₀ := by
    simp [Z, x₀, EuclideanSpace.inner_single_right, Matrix.rowLp_apply]
  have hZ_meas : Measurable Z := by
    rw [funext hZ_eq]; exact (h.measurable_entry i₀ j₀).const_mul _
  have hZ_sq_int : Integrable (fun ω ↦ (Z ω) ^ 2) μ := by
    simpa only [hZ_eq, sq] using integrable_mul_entry_of_unit_rowLp μ h.measurable_entry
      h.norm_rowLp i₀ j₀ j₀
  have hiso : ∫ ω, (Z ω) ^ 2 ∂μ = 1 := by simpa [Z, hx₀] using h.isotropic_rowLp i₀ x₀
  set c : NNReal := Real.toNNReal K
  have hc_coe : (c : ℝ) = K := Real.coe_toNNReal K h.K_pos.le
  have horlicz : ∫⁻ ω, ProbabilityTheory.expPowerYoung 2 (‖Z ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff
      (ProbabilityTheory.isYoungFunction_expPowerYoung (by norm_num)) hZ_meas.aestronglyMeasurable
      (Real.toNNReal_pos.2 h.K_pos)).1
      (by simpa [← ENNReal.ofReal_coe_nnreal, hc_coe] using h.subgaussian_rowLp i₀ x₀ hx₀)
  have hpt (ω : Ω) : ENNReal.ofReal ((Z ω) ^ 2 / K ^ 2) ≤
      ProbabilityTheory.expPowerYoung 2 (‖Z ω‖₊ / c) := by
    rw [ProbabilityTheory.expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (|Z ω| / K) ^ (2 : ℝ) = (Z ω) ^ 2 / K ^ 2 := by
      rw [Real.rpow_two, div_pow, sq_abs]
    rw [hsq]
    linarith [Real.add_one_le_exp ((Z ω) ^ 2 / K ^ 2)]
  have hlint : ENNReal.ofReal (1 / K ^ 2) ≤ 1 := by
    have heq : ENNReal.ofReal (1 / K ^ 2) = ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 2 / K ^ 2) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hZ_sq_int.div_const (K ^ 2))
        (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)), integral_div, hiso]
    exact heq.trans_le ((lintegral_mono hpt).trans horlicz)
  have hdiv : 1 / K ^ 2 ≤ 1 :=
    (ENNReal.toReal_ofReal (div_nonneg zero_le_one (sq_nonneg K))).symm.trans_le
      ((ENNReal.toReal_mono ENNReal.one_ne_top hlint).trans_eq ENNReal.toReal_one)
  have hK_sq : 1 ≤ K ^ 2 := (div_le_one (sq_pos_of_pos h.K_pos)).mp hdiv
  nlinarith [h.K_pos]

/-- Any nonempty `IsSubgaussianType` matrix satisfies `1 ≤ K`. -/
theorem IsSubgaussianType.one_le_K {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ K :=
  h.isSubgaussianTypeLiteral.one_le_K hm hn

end SubgaussianType

/-! ### 3. Convergence-Rate and Step-Size Constants -/

section RateConstants
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Per-iteration contraction rate constant `c_{A, β, q}` for Quantile Randomized Kaczmarz. -/
noncomputable def steinerbergerRate (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  (q - β) * (restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ))) -
    (‖A‖ ^ 2 / (q * (Fintype.card m : ℝ))) *
      (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β))

theorem steinerbergerRate_def (A : Matrix m n ℝ) (β q : ℝ) :
    steinerbergerRate A β q =
      (q - β) * (restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ))) -
        (‖A‖ ^ 2 / (q * (Fintype.card m : ℝ))) *
          (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) := by rfl

/-- Linear step-size coefficient `c_1` for Quantile Averaged Block Kaczmarz. -/
noncomputable def quantileABKC1 (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  2 * restrictedMinSingularValueSq A (q - β) / (q * (Fintype.card m : ℝ)) -
    2 * Real.sqrt β * ‖A‖ ^ 2 / (q * (Fintype.card m : ℝ) * Real.sqrt (1 - q - β))

theorem quantileABKC1_def (A : Matrix m n ℝ) (β q : ℝ) :
    quantileABKC1 A β q =
      2 * restrictedMinSingularValueSq A (q - β) / (q * (Fintype.card m : ℝ)) -
        2 * Real.sqrt β * ‖A‖ ^ 2 / (q * (Fintype.card m : ℝ) * Real.sqrt (1 - q - β)) := by rfl

/-- Summary-statement quadratic coefficient `c_2` (third denominator `q^2 * |m| * (1 - q - β)`). -/
noncomputable def quantileABKC2Stmt (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ) ^ 2) -
    2 * Real.sqrt β * ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) /
      (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * Real.sqrt (1 - q - β)) +
    β * ‖A‖ ^ 4 / (q ^ 2 * (Fintype.card m : ℝ) * (1 - q - β))

theorem quantileABKC2Stmt_def (A : Matrix m n ℝ) (β q : ℝ) :
    quantileABKC2Stmt A β q =
      ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ) ^ 2) -
        2 * Real.sqrt β * ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) /
          (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * Real.sqrt (1 - q - β)) +
        β * ‖A‖ ^ 4 / (q ^ 2 * (Fintype.card m : ℝ) * (1 - q - β)) := by rfl

/-- Derivation quadratic coefficient `c_2` (third denominator `q^2 * |m|^2 * (1 - q - β)`). -/
noncomputable def quantileABKC2Proof (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ) ^ 2) -
    2 * Real.sqrt β * ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) /
      (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * Real.sqrt (1 - q - β)) +
    β * ‖A‖ ^ 4 / (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * (1 - q - β))

theorem quantileABKC2Proof_def (A : Matrix m n ℝ) (β q : ℝ) :
    quantileABKC2Proof A β q =
      ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ) ^ 2) -
        2 * Real.sqrt β * ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) /
          (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * Real.sqrt (1 - q - β)) +
        β * ‖A‖ ^ 4 / (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * (1 - q - β)) := by rfl

/-- For `[Nonempty m]`, `0 ≤ β`, and `0 ≤ 1 - q - β`, `quantileABKC2Proof ≤ quantileABKC2Stmt`. -/
theorem quantileABKC2Proof_le_quantileABKC2Stmt [Nonempty m] (A : Matrix m n ℝ) {β q : ℝ}
    (hβ : 0 ≤ β) (hqβ : 0 ≤ 1 - q - β) :
    quantileABKC2Proof A β q ≤ quantileABKC2Stmt A β q := by
  rw [quantileABKC2Proof_def, quantileABKC2Stmt_def]
  rcases eq_or_lt_of_le hqβ with h0 | hpos
  · simp [← h0]
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hm1 : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos
      have hm_sq : (Fintype.card m : ℝ) ≤ (Fintype.card m : ℝ) ^ 2 := by nlinarith
      have hden : q ^ 2 * (Fintype.card m : ℝ) * (1 - q - β) ≤
          q ^ 2 * (Fintype.card m : ℝ) ^ 2 * (1 - q - β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_sq (sq_nonneg q)) hpos.le
      have hthird : β * ‖A‖ ^ 4 / (q ^ 2 * (Fintype.card m : ℝ) ^ 2 * (1 - q - β)) ≤
          β * ‖A‖ ^ 4 / (q ^ 2 * (Fintype.card m : ℝ) * (1 - q - β)) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (mul_pos (sq_pos_of_ne_zero hq0) (by positivity)) hpos) hden
      linarith

/-- Optimal step size `c_1 / (2 * c_{2, stmt})` corresponding to `quantileABKC2Stmt`. -/
noncomputable def quantileABKOptAlphaStmt (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  quantileABKC1 A β q / (2 * quantileABKC2Stmt A β q)

theorem quantileABKOptAlphaStmt_def (A : Matrix m n ℝ) (β q : ℝ) :
    quantileABKOptAlphaStmt A β q = quantileABKC1 A β q / (2 * quantileABKC2Stmt A β q) := by rfl

/-- Optimal step size `c_1 / (2 * c_{2, proof})` corresponding to `quantileABKC2Proof`. -/
noncomputable def quantileABKOptAlphaProof (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  quantileABKC1 A β q / (2 * quantileABKC2Proof A β q)

theorem quantileABKOptAlphaProof_def (A : Matrix m n ℝ) (β q : ℝ) :
    quantileABKOptAlphaProof A β q = quantileABKC1 A β q / (2 * quantileABKC2Proof A β q) := by rfl

end RateConstants

/-! ### 4. Preliminary Residual Quantile and Row-Block Estimates (Lemmas 3.1–3.3) -/

section PreliminaryEstimates
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Residual quantile bound** (`\label{lem:quantileestimate}`, Lemma 3.1): for `[Nonempty m]`,
`corruptionRate A b x_star ≤ β`, `0 < q`, and `q < 1 - β`,
`residualQuantile A b q x ≤
  ‖A‖ / (Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (1 - q - β)) * ‖x - x_star‖`. -/
theorem residualQuantile_le [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x : EuclideanSpace ℝ n) {β q : ℝ} (hβ : corruptionRate A b x_star ≤ β) (hq0 : 0 < q)
    (hqβ : q < 1 - β) :
    residualQuantile A b q x ≤
      ‖A‖ / (Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (1 - q - β)) * ‖x - x_star‖ := by
  classical
  have hβ_nn : 0 ≤ β := (corruptionRate_nonneg A b x_star).trans hβ
  have hq1 : q ≤ 1 := by linarith
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have h1qβ_pos : 0 < 1 - q - β := by linarith
  set Q := residualQuantile A b q x
  have hQ_nn : 0 ≤ Q := residualQuantile_nonneg A b q x
  let G : Finset m := Finset.univ.filter fun i ↦ Q ≤ absResidual A b x i
  let G₁ : Finset m := G.filter fun i ↦ i ∈ uncorruptedRows A b x_star
  let G₂ : Finset m := G.filter fun i ↦ i ∉ uncorruptedRows A b x_star
  have hG_part : (G.card : ℝ) = (G₁.card : ℝ) + (G₂.card : ℝ) := by
    exact_mod_cast
      (G.card_filter_add_card_filter_not (fun i ↦ i ∈ uncorruptedRows A b x_star)).symm
  have hG₂_sub : G₂ ⊆ corruptedRows A b x_star := fun i hi ↦
    mem_corruptedRows_iff.mpr fun heq ↦
      (Finset.mem_filter.mp hi).2 (mem_uncorruptedRows_iff.mpr heq)
  have hG₂_le : (G₂.card : ℝ) ≤ β * (Fintype.card m : ℝ) :=
    calc (G₂.card : ℝ) ≤ ((corruptedRows A b x_star).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hG₂_sub
      _ = corruptionRate A b x_star * (Fintype.card m : ℝ) := card_corruptedRows_eq_mul A b x_star
      _ ≤ β * (Fintype.card m : ℝ) := mul_le_mul_of_nonneg_right hβ hm_pos.le
  have hG_gt : (1 - q) * (Fintype.card m : ℝ) < (G.card : ℝ) :=
    lt_card_ge_residualQuantile A b hq0 hq1 x
  have hG₁_gt : (1 - q - β) * (Fintype.card m : ℝ) < (G₁.card : ℝ) := by linarith
  have hG₁_sub : G₁ ⊆ uncorruptedRows A b x_star := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hsq_le : (Fintype.card m : ℝ) * (1 - q - β) * Q ^ 2 ≤ ‖A‖ ^ 2 * ‖x - x_star‖ ^ 2 :=
    calc (Fintype.card m : ℝ) * (1 - q - β) * Q ^ 2
        = ((1 - q - β) * (Fintype.card m : ℝ)) * Q ^ 2 := by ring
      _ ≤ (G₁.card : ℝ) * Q ^ 2 := mul_le_mul_of_nonneg_right hG₁_gt.le (sq_nonneg Q)
      _ = ∑ _i ∈ G₁, Q ^ 2 := by simp
      _ ≤ ∑ i ∈ G₁, (absResidual A b x i) ^ 2 := Finset.sum_le_sum fun i hi ↦
            pow_le_pow_left₀ hQ_nn (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 2
      _ ≤ ∑ i ∈ uncorruptedRows A b x_star, (absResidual A b x i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hG₁_sub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ i ∈ uncorruptedRows A b x_star, ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [absResidual_eq_of_mem_uncorruptedRows A b x hi, sq_abs]
      _ = ‖(A.finsetRowSubmatrix (uncorruptedRows A b x_star)).toEuclideanLin (x - x_star)‖ ^ 2 :=
            (A.norm_finsetRowSubmatrix_toEuclideanLin_sq _ _).symm
      _ ≤ (‖A.finsetRowSubmatrix (uncorruptedRows A b x_star)‖ * ‖x - x_star‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((A.finsetRowSubmatrix _).l2_opNorm_mulVec (x - x_star)) 2
      _ ≤ (‖A‖ * ‖x - x_star‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (A.opNorm_finsetRowSubmatrix_le _) (norm_nonneg _)) 2
      _ = ‖A‖ ^ 2 * ‖x - x_star‖ ^ 2 := mul_pow _ _ 2
  refine (sq_le_sq₀ hQ_nn (by positivity)).mp ?_
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt h1qβ_pos.le,
    div_mul_eq_mul_div, le_div_iff₀ (mul_pos hm_pos h1qβ_pos)]
  linarith

/-- **Row-block inner-product coherence bound** (`\label{lem:innerprodestimate}`, Lemma 3.2):
`∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ| ≤ ‖A‖ * Real.sqrt (τ.card : ℝ) * ‖x‖`. -/
theorem sum_abs_inner_rowLp_le_sigma_max (A : Matrix m n ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) :
    ∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ| ≤ ‖A‖ * Real.sqrt (τ.card : ℝ) * ‖x‖ :=
  A.sum_abs_inner_rowLp_le_opNorm τ x

/-- **Row-block sum squared norm bound** (`\label{lem:normsum}`, Lemma 3.3):
`‖∑ i ∈ τ, A.rowLp i‖ ^ 2 ≤ ‖A‖ ^ 2 * (τ.card : ℝ)`. -/
theorem norm_sum_rowLp_sq_le_sigma_max_sq (A : Matrix m n ℝ) (τ : Finset m) :
    ‖∑ i ∈ τ, A.rowLp i‖ ^ 2 ≤ ‖A‖ ^ 2 * (τ.card : ℝ) :=
  A.norm_sum_rowLp_sq_le τ

end PreliminaryEstimates

end Papers.arxiv_2206_12554
