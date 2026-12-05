module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Probability Simplices and Multinomial / Contingency-Table Covariance Matrices

This module formalizes the open and strictly positive probability simplices `openSimplex` and
`posSimplex` (`T_d` in Remark 2 of `arXiv:2210.01516v2`) and the centered multinomial and
contingency-table generalized hypergeometric covariance matrices `multinomialCenteredCov` and
`tableHypergeomCov`, together with symmetry, quadratic-form identities, positive semidefiniteness,
and multinomial covariance rank formulas, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01516.openSimplex`, `Papers.arxiv_2210_01516.posSimplex`: open and
  strictly positive probability simplices on finite index types.
* `Papers.arxiv_2210_01516.multinomialCenteredCov`,
  `Papers.arxiv_2210_01516.tableHypergeomCov`: centered multinomial covariance `diag(β) - β ⊗ β`
  and contingency-table generalized hypergeometric covariance matrix, together with symmetry,
  positive semidefiniteness, and rank formulas (`rank_multinomialCenteredCov`,
  `rank_smul_multinomialCenteredCov`).

## Source correspondence

* Remark 2 and `T_d` simplex (`Resampling_CMI_revised.tex`, `arXiv:2210.01516v2`, lines 298–304):
  `openSimplex`, `posSimplex`, `multinomialCenteredCov`, `tableHypergeomCov`,
  `posSemidef_tableHypergeomCov`, `rank_multinomialCenteredCov`, `rank_smul_multinomialCenteredCov`.
-/

public section

noncomputable section

open Finset Matrix Set

namespace Papers.arxiv_2210_01516

/-- The open simplex `{x : ι → ℝ | (∀ i, x i ∈ (0, 1)) ∧ ∑ i, x i = 1}` on a finite index type
`ι`. -/
def openSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `openSimplex`. -/
theorem openSimplex_def (ι : Type*) [Fintype ι] :
    openSimplex ι = {x | (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i = 1} := by rfl

@[simp, grind =]
theorem mem_openSimplex_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ openSimplex ι ↔ (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i = 1 := by rfl

/-- The strictly positive probability simplex `{x : ι → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}`. -/
def posSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `posSimplex`. -/
theorem posSimplex_def (ι : Type*) [Fintype ι] :
    posSimplex ι = {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} := by rfl

@[simp, grind =]
theorem mem_posSimplex_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ posSimplex ι ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by rfl

/-- Every vector in `openSimplex ι` lies in `posSimplex ι`. -/
theorem openSimplex_subset_posSimplex (ι : Type*) [Fintype ι] :
    openSimplex ι ⊆ posSimplex ι := by
  intro _ hx
  rw [mem_openSimplex_iff] at hx
  rw [mem_posSimplex_iff]
  exact ⟨fun i ↦ (hx.1 i).1, hx.2⟩

/-- When `2 ≤ Fintype.card ι`, positivity of all coordinates and unit sum force every coordinate
to be strictly less than `1`, so `openSimplex ι = posSimplex ι`. -/
theorem openSimplex_eq_posSimplex {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    openSimplex ι = posSimplex ι := by
  classical
  refine Subset.antisymm (openSimplex_subset_posSimplex ι) fun x hx ↦ ?_
  rw [mem_posSimplex_iff] at hx
  rcases hx with ⟨hpos, hsum⟩
  rw [mem_openSimplex_iff]
  refine ⟨fun i ↦ ?_, hsum⟩
  refine ⟨hpos i, ?_⟩
  have hex : ∃ j : ι, j ≠ i := Fintype.exists_ne_of_one_lt_card (by omega) i
  obtain ⟨j, hji⟩ := hex
  have hij_le : x i + x j ≤ ∑ k, x k := by
    have hpair : ∑ k ∈ ({i, j} : Finset ι), x k ≤ ∑ k ∈ Finset.univ, x k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (hpos k).le
    rwa [Finset.sum_pair hji.symm] at hpair
  linarith [hpos j]

/-- For `x ∈ posSimplex ι`, every coordinate satisfies `x i ≤ 1`. -/
theorem le_one_of_mem_posSimplex {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ∈ posSimplex ι)
    (i : ι) : x i ≤ 1 := by
  rw [mem_posSimplex_iff] at hx
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ ↦ (hx.1 j).le) (Finset.mem_univ i)
  linarith [hx.2]

/-- Centered multinomial covariance matrix `diag(β) - β ⊗ β` with `(i, j)`-entry
`β i * (δ_{ij} - β j)`. -/
def multinomialCenteredCov {ι : Type*} [DecidableEq ι] (β : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ β i * ((if i = j then 1 else 0) - β j)

/-- Definitional unfolding of `multinomialCenteredCov`. -/
theorem multinomialCenteredCov_def {ι : Type*} [DecidableEq ι] (β : ι → ℝ) :
    multinomialCenteredCov β = Matrix.of fun i j ↦ β i * ((if i = j then 1 else 0) - β j) := by
  rfl

@[simp, grind =]
theorem multinomialCenteredCov_apply {ι : Type*} [DecidableEq ι] (β : ι → ℝ) (i j : ι) :
    multinomialCenteredCov β i j = β i * ((if i = j then 1 else 0) - β j) := by rfl

/-- Decomposition `multinomialCenteredCov β = Matrix.diagonal β - Matrix.vecMulVec β β`. -/
theorem multinomialCenteredCov_eq_diagonal_sub_vecMulVec {ι : Type*} [DecidableEq ι] (β : ι → ℝ) :
    multinomialCenteredCov β = Matrix.diagonal β - Matrix.vecMulVec β β := by
  ext i j
  by_cases hij : i = j <;> simp [multinomialCenteredCov, Matrix.vecMulVec_apply, hij, mul_sub]

/-- `multinomialCenteredCov β` is symmetric for any vector `β`. -/
theorem isSymm_multinomialCenteredCov {ι : Type*} [DecidableEq ι] (β : ι → ℝ) :
    (multinomialCenteredCov β).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [multinomialCenteredCov, hij, hji]
    ring

/-- Quadratic-form identity for `multinomialCenteredCov β`: when `∑ i, β i = 1`,
`v ⬝ᵥ (multinomialCenteredCov β *ᵥ v) = ∑ i, β i * (v i - ∑ j, β j * v j) ^ 2`. -/
theorem dotProduct_mulVec_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → ℝ} (hsum : ∑ i, β i = 1) (v : ι → ℝ) :
    v ⬝ᵥ (multinomialCenteredCov β *ᵥ v) =
      ∑ i, β i * (v i - ∑ j, β j * v j) ^ 2 := by
  set μ := ∑ j, β j * v j
  have h1 : v ⬝ᵥ (multinomialCenteredCov β *ᵥ v) = (∑ i, β i * v i ^ 2) - μ ^ 2 := by
    rw [multinomialCenteredCov_eq_diagonal_sub_vecMulVec, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, μ, Finset.mul_sum,
        Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, β i * (v i - μ) ^ 2 = (∑ i, β i * v i ^ 2) - μ ^ 2 := by
    have hexp : ∀ i, β i * (v i - μ) ^ 2 =
        β i * v i ^ 2 - 2 * μ * (β i * v i) + μ ^ 2 * β i := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    dsimp [μ]
    ring
  rw [h1, h2]

/-- `multinomialCenteredCov β` is positive semidefinite whenever `β` has nonnegative coordinates
summing to `1`. -/
theorem posSemidef_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → ℝ} (hnn : ∀ i, 0 ≤ β i) (hsum : ∑ i, β i = 1) :
    (multinomialCenteredCov β).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_iff_isSymm (A := multinomialCenteredCov β)).mpr
    (isSymm_multinomialCenteredCov β), fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mulVec_multinomialCenteredCov hsum v]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i) (sq_nonneg _)

/-- For `β ∈ posSimplex ι`, the kernel of `(multinomialCenteredCov β).mulVecLin` is the 1D span of
the all-ones vector `fun _ ↦ 1`. -/
private theorem ker_mulVecLin_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → ℝ} (hβ : β ∈ posSimplex ι) :
    LinearMap.ker (multinomialCenteredCov β).mulVecLin =
      Submodule.span ℝ {(fun _ : ι ↦ (1 : ℝ))} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨∑ j, β j * v j, funext fun i ↦ ?_⟩
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, multinomialCenteredCov_apply, Pi.zero_apply] at hi
    have hsplit : ∑ j, β i * ((if i = j then (1 : ℝ) else 0) - β j) * v j =
        β i * (v i - ∑ j, β j * v j) := by
      calc
        ∑ j, β i * ((if i = j then (1 : ℝ) else 0) - β j) * v j
            = ∑ j, (if i = j then β i * v j else 0) - ∑ j, β i * (β j * v j) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
        _ = β i * v i - β i * ∑ j, β j * v j := by simp [← Finset.mul_sum]
        _ = β i * (v i - ∑ j, β j * v j) := by ring
    rw [hsplit, mul_eq_zero] at hi
    rcases hi with hβ0 | hsub
    · exfalso; exact (hβ.1 i).ne' hβ0
    · simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      linarith
  · rintro ⟨c, rfl⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, multinomialCenteredCov_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, Pi.zero_apply]
    have hsplit : ∑ j, β i * ((if i = j then (1 : ℝ) else 0) - β j) * c =
        β i * c * (1 - ∑ j, β j) := by
      calc
        ∑ j, β i * ((if i = j then (1 : ℝ) else 0) - β j) * c
            = ∑ j, (if i = j then β i * c else 0) - ∑ j, β i * c * β j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
        _ = β i * c - β i * c * ∑ j, β j := by simp [← Finset.mul_sum]
        _ = β i * c * (1 - ∑ j, β j) := by ring
    rw [hsplit, hβ.2, sub_self, mul_zero]

/-- For `β ∈ posSimplex ι`, the rank of `multinomialCenteredCov β` is `Fintype.card ι - 1`. -/
theorem rank_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → ℝ} (hβ : β ∈ posSimplex ι) :
    (multinomialCenteredCov β).rank = Fintype.card ι - 1 := by
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : ∑ i : ι, β i = 0 := by simp
    linarith [hβ.2]
  have hone_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨i₀⟩ := hne
    intro h
    have := congrFun h i₀
    norm_num at this
  have hker_dim : Module.finrank ℝ (LinearMap.ker (multinomialCenteredCov β).mulVecLin) = 1 := by
    rw [ker_mulVecLin_multinomialCenteredCov hβ, finrank_span_singleton hone_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (multinomialCenteredCov β).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hker_dim] at hrn
  change Module.finrank ℝ (LinearMap.range (multinomialCenteredCov β).mulVecLin) =
    Fintype.card ι - 1
  omega

/-- For `c ≠ 0` and `β ∈ posSimplex ι`, the rank of `c • multinomialCenteredCov β` is
`Fintype.card ι - 1`. -/
theorem rank_smul_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {β : ι → ℝ} (hβ : β ∈ posSimplex ι) :
    (c • multinomialCenteredCov β).rank = Fintype.card ι - 1 := by
  have hrange : LinearMap.range (c • multinomialCenteredCov β).mulVecLin =
      LinearMap.range (multinomialCenteredCov β).mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, by rwa [Matrix.mulVec_smul]⟩,
      fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc,
        one_smul, hv]⟩⟩
  change Module.finrank ℝ (LinearMap.range (c • multinomialCenteredCov β).mulVecLin) = _
  rw [hrange]
  exact rank_multinomialCenteredCov hβ

/-- Contingency-table generalized hypergeometric covariance matrix on `𝒳 × 𝒴`, with entry
`α p.1 * (δ_{p.1, q.1} - α q.1) * β p.2 * (δ_{p.2, q.2} - β q.2)`. -/
def tableHypergeomCov {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (α : 𝒳 → ℝ) (β : 𝒴 → ℝ) : Matrix (𝒳 × 𝒴) (𝒳 × 𝒴) ℝ :=
  Matrix.of fun p q ↦
    α p.1 * ((if p.1 = q.1 then 1 else 0) - α q.1) *
      β p.2 * ((if p.2 = q.2 then 1 else 0) - β q.2)

/-- Definitional unfolding of `tableHypergeomCov`. -/
theorem tableHypergeomCov_def {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (α : 𝒳 → ℝ) (β : 𝒴 → ℝ) :
    tableHypergeomCov α β = Matrix.of fun p q ↦
      α p.1 * ((if p.1 = q.1 then 1 else 0) - α q.1) *
        β p.2 * ((if p.2 = q.2 then 1 else 0) - β q.2) := by rfl

@[simp, grind =]
theorem tableHypergeomCov_apply {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (α : 𝒳 → ℝ) (β : 𝒴 → ℝ) (p q : 𝒳 × 𝒴) :
    tableHypergeomCov α β p q =
      α p.1 * ((if p.1 = q.1 then 1 else 0) - α q.1) *
        β p.2 * ((if p.2 = q.2 then 1 else 0) - β q.2) := by rfl

/-- `tableHypergeomCov α β` is symmetric. -/
theorem isSymm_tableHypergeomCov {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (α : 𝒳 → ℝ) (β : 𝒴 → ℝ) : (tableHypergeomCov α β).IsSymm := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.transpose_apply, tableHypergeomCov_apply]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl; rfl
    · simp only [ite_eq_right hjl, ite_eq_right (Ne.symm hjl)]; ring
  · by_cases hjl : j = l
    · subst hjl; simp only [ite_eq_right hik, ite_eq_right (Ne.symm hik)]; ring
    · simp only [ite_eq_right hik, ite_eq_right (Ne.symm hik),
        ite_eq_right hjl, ite_eq_right (Ne.symm hjl)]; ring

/-- `tableHypergeomCov α β` is positive semidefinite when `α` and `β` have nonnegative coordinates
each summing to `1`. -/
theorem posSemidef_tableHypergeomCov_of_nonneg {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (hβ_nn : ∀ j, 0 ≤ β j) (hβ_sum : ∑ j, β j = 1) :
    (tableHypergeomCov α β).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_iff_isSymm (A := tableHypergeomCov α β)).mpr
    (isSymm_tableHypergeomCov α β), fun v ↦ ?_⟩
  simp only [star_trivial]
  let mX (j : 𝒴) : ℝ := ∑ i : 𝒳, α i * v (i, j)
  let mY (i : 𝒳) : ℝ := ∑ j : 𝒴, β j * v (i, j)
  let mXY : ℝ := ∑ i : 𝒳, ∑ j : 𝒴, α i * β j * v (i, j)
  let w (i : 𝒳) (j : 𝒴) : ℝ := v (i, j) - mX j - mY i + mXY
  have hmXY_x : ∑ j : 𝒴, β j * mX j = mXY := by
    simp only [mX, mXY, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmXY_y : ∑ i : 𝒳, α i * mY i = mXY := by
    simp only [mY, mXY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_w_x (j : 𝒴) : ∑ i : 𝒳, α i * w i j = 0 := by
    have hsplit : ∀ i : 𝒳, α i * w i j =
        α i * v (i, j) - α i * mX j - α i * mY i + α i * mXY := fun i ↦ by
      dsimp only [w]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum,
      hmXY_y]
    dsimp only [mX]
    ring
  have hsum_w_y (i : 𝒳) : ∑ j : 𝒴, β j * w i j = 0 := by
    have hsplit : ∀ j : 𝒴, β j * w i j =
        β j * v (i, j) - β j * mX j - β j * mY i + β j * mXY := fun j ↦ by
      dsimp only [w]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hβ_sum,
      hmXY_x]
    dsimp only [mY]
    ring
  have hquad : v ⬝ᵥ (tableHypergeomCov α β *ᵥ v) =
      ∑ i : 𝒳, ∑ j : 𝒴, α i * β j * (w i j) ^ 2 := by
    have hL : v ⬝ᵥ (tableHypergeomCov α β *ᵥ v) =
        ∑ i : 𝒳, ∑ j : 𝒴, α i * β j * v (i, j) * w i j := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∑ i' : 𝒳, ∑ j' : 𝒴, tableHypergeomCov α β (i, j) (i', j') * v (i', j') =
          α i * β j * w i j := by
        have hstep1 : ∀ i' : 𝒳,
            (∑ j' : 𝒴, tableHypergeomCov α β (i, j) (i', j') * v (i', j')) =
              α i * ((if i = i' then 1 else 0) - α i') * β j * (v (i', j) - mY i') := by
          intro i'
          have hterm : ∀ j' : 𝒴, tableHypergeomCov α β (i, j) (i', j') * v (i', j') =
              α i * ((if i = i' then 1 else 0) - α i') * β j *
                ((if j = j' then v (i', j') else 0) - β j' * v (i', j')) := by
            intro j'
            simp only [tableHypergeomCov_apply]
            split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
            ite_eq_left (Finset.mem_univ j)]
          rfl
        simp_rw [hstep1]
        have hterm2 : ∀ i' : 𝒳,
            α i * ((if i = i' then 1 else 0) - α i') * β j * (v (i', j) - mY i') =
              α i * β j * ((if i = i' then v (i', j) - mY i' else 0) -
                (α i' * v (i', j) - α i' * mY i')) := by
          intro i'
          split_ifs <;> ring
        simp_rw [hterm2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_univ i), hmXY_y]
        dsimp only [w, mX]
        ring
      rw [hinner]
      ring
    have hR : ∑ i : 𝒳, ∑ j : 𝒴, α i * β j * (w i j) ^ 2 =
        ∑ i : 𝒳, ∑ j : 𝒴, α i * β j * v (i, j) * w i j := by
      have hsq : ∀ i : 𝒳, ∀ j : 𝒴, α i * β j * (w i j) ^ 2 =
          α i * β j * v (i, j) * w i j - β j * mX j * (α i * w i j) -
            α i * mY i * (β j * w i j) + mXY * (α i * (β j * w i j)) := by
        intro i j
        dsimp only [w]
        ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h0x : ∑ i : 𝒳, ∑ j : 𝒴, β j * mX j * (α i * w i j) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [← Finset.mul_sum, hsum_w_x j, mul_zero]
      have h0y : ∑ i : 𝒳, ∑ j : 𝒴, α i * mY i * (β j * w i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← Finset.mul_sum, hsum_w_y i, mul_zero]
      have h0xy : ∑ i : 𝒳, ∑ j : 𝒴, mXY * (α i * (β j * w i j)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp_rw [← Finset.mul_sum, hsum_w_y i, mul_zero]
      rw [h0x, h0y, h0xy, sub_zero, sub_zero, add_zero]
    rw [hL, hR]
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hα_nn i) (hβ_nn j)) (sq_nonneg _)

/-- `tableHypergeomCov α β` is positive semidefinite for `α ∈ posSimplex 𝒳` and
`β ∈ posSimplex 𝒴`. -/
theorem posSemidef_tableHypergeomCov {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hα : α ∈ posSimplex 𝒳) (hβ : β ∈ posSimplex 𝒴) :
    (tableHypergeomCov α β).PosSemidef :=
  posSemidef_tableHypergeomCov_of_nonneg (fun i ↦ (hα.1 i).le) hα.2 (fun j ↦ (hβ.1 j).le) hβ.2

end Papers.arxiv_2210_01516
