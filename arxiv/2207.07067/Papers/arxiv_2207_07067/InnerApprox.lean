module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "An Efficient Method for Quantifying the Aggregate Flexibility of Plug-in Electric
   Vehicle Populations", arXiv:2207.07067 (v1), https://arxiv.org/abs/2207.07067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07067.BatteryModel
public import Papers.arxiv_2207_07067.VolumeRatio

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Inner Approximation of Aggregate EV Flexibility Sets

Formalizes the AH-polytope inner approximation linear programs, homothetic comparison,
block-separable decomposition, and closed-form disaggregation from Feras Al Taha, Tyrone
Vincent, and Eilyan Bitar, *"An Efficient Method for Quantifying the Aggregate Flexibility of
Plug-in Electric Vehicle Populations"* (`arXiv:2207.07067v3`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `affineImage_sum_subset_aggregateSet`, `affineImage_matrixPolyhedron_subset_of_dual`,
  `affineImage_matrixPolyhedron_subset_iff`, `innerContainment_of_feasible`.
- `IsStructPresInnerLPFeasible`, `IsStructPresInnerLPFeasible.subset`,
  `IsStructPresInnerLPFeasible.setVolume`, `IsStructPresInnerLPFeasible.isStructurePreserving`.
- `IsZhaoHomotheticFeasible`, `zhao_scaling_eq_zero_of_finrank_lt`,
  `zhao_scaling_eq_zero_of_empty_interior`,
  `IsZhaoHomotheticFeasible.exists_isStructPresInnerLPFeasible`.
- `IsGeneralInnerLPFeasible`, `IsInnerSubproblemFeasible`, `IsGeneralInnerLPOptimal`,
  `IsInnerSubproblemOptimal`, `isGeneralInnerLPOptimal_iff_forall_subproblem`,
  `isInnerSubproblemOptimal_iff_containment`.
- `disaggregate_of_isGeneralInnerLPFeasible`, `disaggregateProfile`,
  `inv_mulVec_sub_mem_of_mem_affineImage`, `disaggregateProfile_mem_individual`,
  `sum_disaggregateProfile_eq`.

## Source correspondence

- `Inner_Approximation.tex`:
  `\label{sec:inner approximation results}`, `\label{eq:disagg elem 2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07067

open Set
open scoped Matrix Pointwise

private lemma sum_mulVec {ι n k : Type*} [Fintype ι] [Fintype k]
    (Γ : ι → Matrix n k ℝ) (x : k → ℝ) : (∑ i, Γ i) *ᵥ x = ∑ i, Γ i *ᵥ x := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
  simp_rw [Finset.sum_mul]; exact Finset.sum_comm

/-! ### 1. Sum of AH-Polytopes and Polyhedral Containment -/

/-- The affine image under summed shift and matrix lies in the Minkowski sum of images. -/
theorem affineImage_sum_subset_aggregateSet {ι n k : Type*} [Fintype ι] [Fintype k]
    (γ : ι → n → ℝ) (Γ : ι → Matrix n k ℝ) (U₀ : Set (k → ℝ)) :
    affineImage (∑ i, γ i) (∑ i, Γ i) U₀ ⊆ aggregateSet fun i ↦ affineImage (γ i) (Γ i) U₀ := by
  rintro u hu; obtain ⟨u₀, hu₀, rfl⟩ := mem_affineImage_iff.mp hu
  refine mem_aggregateSet_iff.mpr ⟨fun i ↦ γ i + Γ i *ᵥ u₀,
    fun i ↦ mem_affineImage_iff.mpr ⟨u₀, hu₀, rfl⟩, ?_⟩
  rw [Finset.sum_add_distrib, sum_mulVec]

/-- If each `γ i + Γ i * U₀ ⊆ U i`, then `(∑ i, γ i) + (∑ i, Γ i) * U₀ ⊆ ∑ i, U i`. -/
theorem affineImage_sum_subset_aggregateSet_of_forall_subset {ι n k : Type*}
    [Fintype ι] [Fintype k] {γ : ι → n → ℝ} {Γ : ι → Matrix n k ℝ} {U₀ : Set (k → ℝ)}
    {U : ι → Set (n → ℝ)} (hsub : ∀ i, affineImage (γ i) (Γ i) U₀ ⊆ U i) :
    affineImage (∑ i, γ i) (∑ i, Γ i) U₀ ⊆ aggregateSet U :=
  (affineImage_sum_subset_aggregateSet γ Γ U₀).trans (aggregateSet_mono hsub)

/-- Sufficient dual certificate for AH-polytope containment in an H-polytope (no nonemptiness). -/
theorem affineImage_matrixPolyhedron_subset_of_dual {m_x n_x m_y n_y : Type*}
    [Fintype m_x] [Fintype n_x] [Fintype n_y]
    {H_x : Matrix m_x n_x ℝ} {h_x : m_x → ℝ} {H_y : Matrix m_y n_y ℝ} {h_y : m_y → ℝ}
    {γ : n_y → ℝ} {Γ : Matrix n_y n_x ℝ}
    (hdual : ∃ Λ : Matrix m_y m_x ℝ,
      (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_x = H_y * Γ ∧ Λ *ᵥ h_x ≤ h_y - H_y *ᵥ γ) :
    affineImage γ Γ (Matrix.matrixPolyhedron H_x h_x) ⊆ Matrix.matrixPolyhedron H_y h_y := by
  rintro y hy; obtain ⟨x, hx, rfl⟩ := mem_affineImage_iff.mp hy
  rw [Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_comm]
  refine Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_of_exists_nonneg ?_ x hx
  rcases hdual with ⟨Λ, hΛ_nonneg, hΛH, hΛh⟩
  exact ⟨Λ, hΛ_nonneg, hΛH, fun i ↦ le_sub_iff_add_le.mp (hΛh i)⟩

/-- Necessary and sufficient linear dual conditions for `γ + Γ * {x | H_x x ≤ h_x} ⊆`
`{y | H_y y ≤ h_y}`, assuming the domain polyhedron is nonempty. -/
theorem affineImage_matrixPolyhedron_subset_iff {m_x n_x m_y n_y : Type*}
    [Fintype m_x] [Fintype n_x] [Fintype n_y]
    {H_x : Matrix m_x n_x ℝ} {h_x : m_x → ℝ} (hne : (Matrix.matrixPolyhedron H_x h_x).Nonempty)
    (H_y : Matrix m_y n_y ℝ) (h_y : m_y → ℝ) (γ : n_y → ℝ) (Γ : Matrix n_y n_x ℝ) :
    affineImage γ Γ (Matrix.matrixPolyhedron H_x h_x) ⊆ Matrix.matrixPolyhedron H_y h_y ↔
      ∃ Λ : Matrix m_y m_x ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_x = H_y * Γ ∧ Λ *ᵥ h_x ≤ h_y - H_y *ᵥ γ := by
  have hsub : (affineImage γ Γ (Matrix.matrixPolyhedron H_x h_x) ⊆
      Matrix.matrixPolyhedron H_y h_y) ↔
      ∀ x ∈ Matrix.matrixPolyhedron H_x h_x, γ + Γ *ᵥ x ∈ Matrix.matrixPolyhedron H_y h_y :=
    ⟨fun h x hx ↦ h (mem_affineImage_iff.mpr ⟨x, hx, rfl⟩), fun h y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_affineImage_iff.mp hy; exact h x hx⟩
  rw [hsub,
    Matrix.forall_mem_matrixPolyhedron_add_mulVec_mem_matrixPolyhedron_iff hne H_y h_y γ Γ]
  refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ ?_
  rw [Pi.add_apply, Pi.sub_apply, add_comm, le_sub_iff_add_le]

/-- Sufficient linear conditions for `pBar + P * {x | H x ≤ h₀} ⊆ ∑ i, {x | H x ≤ h i}`. -/
theorem innerContainment_of_feasible {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ} {P : Matrix n n ℝ}
    (hfeas : ∃ (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ),
      pBar = ∑ i, γ i ∧ P = ∑ i, Γ i ∧ (∀ i r c, 0 ≤ Λ i r c) ∧
        (∀ i, Λ i * H = H * Γ i) ∧ (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i)) :
    affineImage pBar P (Matrix.matrixPolyhedron H h₀) ⊆
      aggregateSet fun i ↦ Matrix.matrixPolyhedron H (h i) := by
  rcases hfeas with ⟨γ, Γ, Λ, rfl, rfl, hΛ_nonneg, hΛH, hΛh⟩
  exact affineImage_sum_subset_aggregateSet_of_forall_subset fun i ↦
    affineImage_matrixPolyhedron_subset_of_dual ⟨Λ i, hΛ_nonneg i, hΛH i, hΛh i⟩

/-! ### 2. Structure-Preserving Inner Approximation LP -/

/-- Feasibility predicate for the structure-preserving inner approximation LP. -/
def IsStructPresInnerLPFeasible {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (α : ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  pBar = ∑ i, γ i ∧ α • (1 : Matrix n n ℝ) = ∑ i, Γ i ∧ 0 < α ∧
    (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Γ i) ∧ (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i)

/-- Definitional equality for `IsStructPresInnerLPFeasible`. -/
lemma isStructPresInnerLPFeasible_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (α : ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) :
    IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ = (pBar = ∑ i, γ i ∧
      α • (1 : Matrix n n ℝ) = ∑ i, Γ i ∧ 0 < α ∧ (∀ i r c, 0 ≤ Λ i r c) ∧
        (∀ i, Λ i * H = H * Γ i) ∧ (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i)) := by rfl

/-- Characterization of `IsStructPresInnerLPFeasible`. -/
@[simp, grind =] lemma isStructPresInnerLPFeasible_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {pBar : n → ℝ} {α : ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ} :
    IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ ↔ pBar = ∑ i, γ i ∧
      α • (1 : Matrix n n ℝ) = ∑ i, Γ i ∧ 0 < α ∧ (∀ i r c, 0 ≤ Λ i r c) ∧
        (∀ i, Λ i * H = H * Γ i) ∧ (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i) := by rfl

section StructPresProjections
variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
  {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ} {α : ℝ}
  {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ}

/-- Aggregate translation equality from `IsStructPresInnerLPFeasible`. -/
lemma IsStructPresInnerLPFeasible.pBar_eq (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    pBar = ∑ i, γ i := (isStructPresInnerLPFeasible_iff.mp hf).1
/-- Aggregate scaling-matrix equality from `IsStructPresInnerLPFeasible`. -/
lemma IsStructPresInnerLPFeasible.smul_one_eq
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    α • (1 : Matrix n n ℝ) = ∑ i, Γ i := (isStructPresInnerLPFeasible_iff.mp hf).2.1
/-- Strict positivity of `α` from `IsStructPresInnerLPFeasible`. -/
lemma IsStructPresInnerLPFeasible.alpha_pos
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) : 0 < α :=
  (isStructPresInnerLPFeasible_iff.mp hf).2.2.1
/-- Entrywise nonnegativity of dual multipliers from `IsStructPresInnerLPFeasible`. -/
lemma IsStructPresInnerLPFeasible.nonneg (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    ∀ i r c, 0 ≤ Λ i r c := (isStructPresInnerLPFeasible_iff.mp hf).2.2.2.1
/-- Linear compatibility equality from `IsStructPresInnerLPFeasible`. -/
lemma IsStructPresInnerLPFeasible.mul_eq (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    ∀ i, Λ i * H = H * Γ i := (isStructPresInnerLPFeasible_iff.mp hf).2.2.2.2.1
/-- Right-hand-side dual inequality from `IsStructPresInnerLPFeasible`. -/
lemma IsStructPresInnerLPFeasible.mulVec_le
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    ∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i := (isStructPresInnerLPFeasible_iff.mp hf).2.2.2.2.2

/-- Soundness of the structure-preserving inner approximation LP. -/
theorem IsStructPresInnerLPFeasible.subset
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    affineImage pBar (α • (1 : Matrix n n ℝ)) (Matrix.matrixPolyhedron H h₀) ⊆
      aggregateSet fun i ↦ Matrix.matrixPolyhedron H (h i) :=
  innerContainment_of_feasible
    ⟨γ, Γ, Λ, hf.pBar_eq, hf.smul_one_eq, hf.nonneg, hf.mul_eq, hf.mulVec_le⟩

/-- Volume of a feasible structure-preserving inner approximation:
`Vol(pBar + α U₀) = α^|n| Vol(U₀)`. -/
theorem IsStructPresInnerLPFeasible.setVolume
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    setVolume (affineImage pBar (α • (1 : Matrix n n ℝ)) (Matrix.matrixPolyhedron H h₀)) =
      α ^ Fintype.card n * setVolume (Matrix.matrixPolyhedron H h₀) := by
  have himg : affineImage pBar (α • (1 : Matrix n n ℝ)) (Matrix.matrixPolyhedron H h₀) =
      (fun x ↦ pBar + α • x) '' Matrix.matrixPolyhedron H h₀ := by
    ext y; simp [Matrix.smul_mulVec]
  rw [himg, setVolume_image_homothety_of_nonneg pBar hf.alpha_pos.le]

end StructPresProjections

/-- Feasible structure-preserving LP solutions on `batteryMatrix T δ` are structure preserving. -/
theorem IsStructPresInnerLPFeasible.isStructurePreserving {ι : Type*} [Fintype ι] {T : ℕ}
    {δ : ℝ} {h₀ : Fin 4 × Fin T → ℝ} {h : ι → Fin 4 × Fin T → ℝ} {pBar : Fin T → ℝ} {α : ℝ}
    {γ : ι → Fin T → ℝ} {Γ : ι → Matrix (Fin T) (Fin T) ℝ}
    {Λ : ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (hf : IsStructPresInnerLPFeasible (batteryMatrix T δ) h₀ h pBar α γ Γ Λ) :
    IsStructurePreserving δ (affineImage pBar (α • (1 : Matrix (Fin T) (Fin T) ℝ))
      (Matrix.matrixPolyhedron (batteryMatrix T δ) h₀)) :=
  isStructurePreserving_homothety_matrixPolyhedron δ h₀ pBar hf.alpha_pos

/-! ### 3. Comparison with Homothetic Inner Approximations -/

/-- Feasibility of independent homothetic inner approximations `γ i + α i • U₀ ⊆ U i`. -/
def IsZhaoHomotheticFeasible {ι m n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (γ : ι → n → ℝ) (α : ι → ℝ) : Prop :=
  ∀ i, affineImage (γ i) (α i • (1 : Matrix n n ℝ)) (Matrix.matrixPolyhedron H h₀) ⊆
    Matrix.matrixPolyhedron H (h i)
/-- Definitional equality for `IsZhaoHomotheticFeasible`. -/
lemma isZhaoHomotheticFeasible_def {ι m n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (γ : ι → n → ℝ) (α : ι → ℝ) :
    IsZhaoHomotheticFeasible H h₀ h γ α = (∀ i, affineImage (γ i) (α i • (1 : Matrix n n ℝ))
      (Matrix.matrixPolyhedron H h₀) ⊆ Matrix.matrixPolyhedron H (h i)) := by rfl
/-- Characterization of `IsZhaoHomotheticFeasible`. -/
@[simp, grind =] lemma isZhaoHomotheticFeasible_iff {ι m n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {γ : ι → n → ℝ} {α : ι → ℝ} :
    IsZhaoHomotheticFeasible H h₀ h γ α ↔ ∀ i, affineImage (γ i) (α i • (1 : Matrix n n ℝ))
      (Matrix.matrixPolyhedron H h₀) ⊆ Matrix.matrixPolyhedron H (h i) := by rfl

/-- Summing feasible homothetic approximations gives an inner bound on the Minkowski sum. -/
theorem IsZhaoHomotheticFeasible.subset {ι m n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {γ : ι → n → ℝ} {α : ι → ℝ}
    (hzhao : IsZhaoHomotheticFeasible H h₀ h γ α) :
    affineImage (∑ i, γ i) ((∑ i, α i) • (1 : Matrix n n ℝ)) (Matrix.matrixPolyhedron H h₀) ⊆
      aggregateSet fun i ↦ Matrix.matrixPolyhedron H (h i) := by
  rw [Finset.sum_smul]; exact affineImage_sum_subset_aggregateSet_of_forall_subset hzhao

/-- The zero-scaled affine image `γ + (0 • I) U₀` is always a subsingleton. -/
theorem affineImage_zero_smul_one_subsingleton {n : Type*} [Fintype n] [DecidableEq n]
    (γ : n → ℝ) (U₀ : Set (n → ℝ)) :
    (affineImage γ ((0 : ℝ) • (1 : Matrix n n ℝ)) U₀).Subsingleton := by
  rintro x hx y hy; obtain ⟨u, _, rfl⟩ := mem_affineImage_iff.mp hx
  obtain ⟨v, _, rfl⟩ := mem_affineImage_iff.mp hy; simp

/-- When `U₀` is nonempty, `γ + (0 • I) U₀` equals `{γ}`. -/
theorem affineImage_zero_smul_one_eq_singleton {n : Type*} [Fintype n] [DecidableEq n]
    (γ : n → ℝ) {U₀ : Set (n → ℝ)} (hne : U₀.Nonempty) :
    affineImage γ ((0 : ℝ) • (1 : Matrix n n ℝ)) U₀ = {γ} := by
  ext y; obtain ⟨u₀, hu₀⟩ := hne
  simp only [mem_affineImage_iff, zero_smul, Matrix.zero_mulVec, add_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨u₀, hu₀, h.symm⟩⟩

/-- If `Uᵢ` has strictly smaller affine dimension than `U₀`, then `γᵢ + αᵢ • U₀ ⊆ Uᵢ` forces
`αᵢ = 0`. -/
theorem zhao_scaling_eq_zero_of_finrank_lt {n : Type*} [Fintype n] [DecidableEq n]
    {U₀ Uᵢ : Set (n → ℝ)}
    (hdim : Module.finrank ℝ (vectorSpan ℝ Uᵢ) < Module.finrank ℝ (vectorSpan ℝ U₀))
    {γᵢ : n → ℝ} {αᵢ : ℝ} (hsub : affineImage γᵢ (αᵢ • (1 : Matrix n n ℝ)) U₀ ⊆ Uᵢ) :
    αᵢ = 0 := by
  by_contra hα
  have hle : vectorSpan ℝ U₀ ≤ vectorSpan ℝ Uᵢ := by
    rw [vectorSpan_def]; refine Submodule.span_le.mpr ?_
    rintro d ⟨x, hx, y, hy, rfl⟩
    have hx' : γᵢ + αᵢ • x ∈ Uᵢ :=
      hsub (mem_affineImage_iff.mpr ⟨x, hx, by simp [Matrix.smul_mulVec]⟩)
    have hy' : γᵢ + αᵢ • y ∈ Uᵢ :=
      hsub (mem_affineImage_iff.mpr ⟨y, hy, by simp [Matrix.smul_mulVec]⟩)
    have hsmul := (vectorSpan ℝ Uᵢ).smul_mem αᵢ⁻¹ (vsub_mem_vectorSpan ℝ hx' hy')
    convert hsmul using 1; simp [vsub_eq_sub, ← smul_sub, smul_smul, hα]
  exact not_le_of_gt hdim (Submodule.finrank_mono hle)

/-- Under a strict affine dimension drop, `γᵢ + αᵢ • U₀ ⊆ Uᵢ` collapses to `{γᵢ}`. -/
theorem zhao_affineImage_eq_singleton_of_finrank_lt {n : Type*} [Fintype n] [DecidableEq n]
    {U₀ Uᵢ : Set (n → ℝ)}
    (hdim : Module.finrank ℝ (vectorSpan ℝ Uᵢ) < Module.finrank ℝ (vectorSpan ℝ U₀))
    {γᵢ : n → ℝ} {αᵢ : ℝ} (hsub : affineImage γᵢ (αᵢ • (1 : Matrix n n ℝ)) U₀ ⊆ Uᵢ) :
    affineImage γᵢ (αᵢ • (1 : Matrix n n ℝ)) U₀ = {γᵢ} := by
  have hα : αᵢ = 0 := zhao_scaling_eq_zero_of_finrank_lt hdim hsub
  have hne : U₀.Nonempty := by
    by_contra hemp; have hpos := Nat.zero_lt_of_lt hdim
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, vectorSpan_empty, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  rw [hα]; exact affineImage_zero_smul_one_eq_singleton γᵢ hne

/-- If `U₀` has nonempty interior while `Uᵢ` has empty interior, then `γᵢ + αᵢ • U₀ ⊆ Uᵢ` forces
`αᵢ = 0`. -/
theorem zhao_scaling_eq_zero_of_empty_interior {n : Type*} [Fintype n] [DecidableEq n]
    {U₀ Uᵢ : Set (n → ℝ)} (hint₀ : (interior U₀).Nonempty) (hintᵢ : interior Uᵢ = ∅)
    {γᵢ : n → ℝ} {αᵢ : ℝ} (hsub : affineImage γᵢ (αᵢ • (1 : Matrix n n ℝ)) U₀ ⊆ Uᵢ) :
    αᵢ = 0 := by
  by_contra hα
  let e : (n → ℝ) ≃ₜ (n → ℝ) := (Homeomorph.smulOfNeZero αᵢ hα).trans (Homeomorph.addLeft γᵢ)
  have himg_sub : e '' interior U₀ ⊆ Uᵢ := by
    rintro y ⟨x, hx, rfl⟩
    exact hsub (mem_affineImage_iff.mpr ⟨x, interior_subset hx, by simp [e, Matrix.smul_mulVec]⟩)
  obtain ⟨x₀, hx₀⟩ := hint₀
  have hmem := interior_maximal himg_sub (e.isOpenMap _ isOpen_interior) ⟨x₀, hx₀, rfl⟩
  rw [hintᵢ] at hmem; exact hmem

/-- Every feasible homothetic solution with `0 < ∑ i, α i` embeds into a feasible solution of the
structure-preserving inner approximation LP. -/
theorem IsZhaoHomotheticFeasible.exists_isStructPresInnerLPFeasible {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {γ : ι → n → ℝ} {α : ι → ℝ}
    (hne : (Matrix.matrixPolyhedron H h₀).Nonempty)
    (hzhao : IsZhaoHomotheticFeasible H h₀ h γ α) (hα : 0 < ∑ i, α i) :
    ∃ (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ),
      IsStructPresInnerLPFeasible H h₀ h (∑ i, γ i) (∑ i, α i) γ Γ Λ := by
  let Γ : ι → Matrix n n ℝ := fun i ↦ α i • (1 : Matrix n n ℝ)
  have hdual : ∀ i, ∃ Λᵢ : Matrix m m ℝ,
      (∀ r c, 0 ≤ Λᵢ r c) ∧ Λᵢ * H = H * Γ i ∧ Λᵢ *ᵥ h₀ ≤ h i - H *ᵥ γ i :=
    fun i ↦ (affineImage_matrixPolyhedron_subset_iff hne H (h i) (γ i) (Γ i)).mp (hzhao i)
  choose Λ hΛ_nonneg hΛH hΛh using hdual
  exact ⟨Γ, Λ, isStructPresInnerLPFeasible_iff.mpr
    ⟨rfl, by rw [Finset.sum_smul], hα, hΛ_nonneg, hΛH, hΛh⟩⟩

/-! ### 4. General Affine LP and Block-Separable Decomposition -/

/-- Feasibility predicate for the general affine inner approximation linear program. -/
def IsGeneralInnerLPFeasible {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  pBar = ∑ i, γ i ∧ P = ∑ i, Γ i ∧ (∀ i r c, 0 ≤ Λ i r c) ∧
    (∀ i, Λ i * H = H * Γ i) ∧ (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i)
/-- Definitional equality for `IsGeneralInnerLPFeasible`. -/
lemma isGeneralInnerLPFeasible_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) :
    IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ = (pBar = ∑ i, γ i ∧ P = ∑ i, Γ i ∧
      (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Γ i) ∧
      (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i)) := by rfl
/-- Characterization of `IsGeneralInnerLPFeasible`. -/
@[simp, grind =] lemma isGeneralInnerLPFeasible_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ}
    {P : Matrix n n ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ} :
    IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ ↔ pBar = ∑ i, γ i ∧ P = ∑ i, Γ i ∧
      (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Γ i) ∧
      (∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i) := by rfl

section GeneralLPProjections
variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
  {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ} {P : Matrix n n ℝ}
  {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ}

/-- Aggregate translation equality from `IsGeneralInnerLPFeasible`. -/
lemma IsGeneralInnerLPFeasible.pBar_eq (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) :
    pBar = ∑ i, γ i := (isGeneralInnerLPFeasible_iff.mp hf).1
/-- Aggregate matrix equality from `IsGeneralInnerLPFeasible`. -/
lemma IsGeneralInnerLPFeasible.P_eq (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) :
    P = ∑ i, Γ i := (isGeneralInnerLPFeasible_iff.mp hf).2.1
/-- Entrywise nonnegativity of dual multipliers from `IsGeneralInnerLPFeasible`. -/
lemma IsGeneralInnerLPFeasible.nonneg (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) :
    ∀ i r c, 0 ≤ Λ i r c := (isGeneralInnerLPFeasible_iff.mp hf).2.2.1
/-- Linear compatibility equality from `IsGeneralInnerLPFeasible`. -/
lemma IsGeneralInnerLPFeasible.mul_eq (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) :
    ∀ i, Λ i * H = H * Γ i := (isGeneralInnerLPFeasible_iff.mp hf).2.2.2.1
/-- Right-hand-side dual inequality from `IsGeneralInnerLPFeasible`. -/
lemma IsGeneralInnerLPFeasible.mulVec_le (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) :
    ∀ i, Λ i *ᵥ h₀ ≤ h i - H *ᵥ γ i := (isGeneralInnerLPFeasible_iff.mp hf).2.2.2.2

/-- Soundness of the general affine inner approximation LP. -/
theorem IsGeneralInnerLPFeasible.subset (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) :
    affineImage pBar P (Matrix.matrixPolyhedron H h₀) ⊆
      aggregateSet fun i ↦ Matrix.matrixPolyhedron H (h i) :=
  innerContainment_of_feasible
    ⟨γ, Γ, Λ, hf.pBar_eq, hf.P_eq, hf.nonneg, hf.mul_eq, hf.mulVec_le⟩

end GeneralLPProjections

/-- Feasible structure-preserving LP solutions are feasible for the general LP (`P = α • 1`). -/
theorem IsStructPresInnerLPFeasible.to_isGeneralInnerLPFeasible {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ} {α : ℝ}
    {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ}
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    IsGeneralInnerLPFeasible H h₀ h pBar (α • (1 : Matrix n n ℝ)) γ Γ Λ :=
  isGeneralInnerLPFeasible_iff.mpr
    ⟨hf.pBar_eq, hf.smul_one_eq, hf.nonneg, hf.mul_eq, hf.mulVec_le⟩

private lemma trace_smul_one {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) :
    (α • (1 : Matrix n n ℝ)).trace = (Fintype.card n : ℝ) * α := by
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]

/-- Trace of the aggregate matrix in a feasible structure-preserving LP equals `|n| * α`. -/
theorem IsStructPresInnerLPFeasible.trace_sum_eq {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ} {α : ℝ}
    {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ}
    (hf : IsStructPresInnerLPFeasible H h₀ h pBar α γ Γ Λ) :
    (∑ i, Γ i).trace = (Fintype.card n : ℝ) * α := by rw [← hf.smul_one_eq, trace_smul_one]

/-- Feasibility predicate for a single block subproblem in the decoupled inner LP. -/
def IsInnerSubproblemFeasible {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ hᵢ : m → ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ)
    (Λᵢ : Matrix m m ℝ) : Prop :=
  (∀ r c, 0 ≤ Λᵢ r c) ∧ Λᵢ * H = H * Γᵢ ∧ Λᵢ *ᵥ h₀ ≤ hᵢ - H *ᵥ γᵢ
/-- Definitional equality for `IsInnerSubproblemFeasible`. -/
lemma isInnerSubproblemFeasible_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ hᵢ : m → ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ)
    (Λᵢ : Matrix m m ℝ) : IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ =
      ((∀ r c, 0 ≤ Λᵢ r c) ∧ Λᵢ * H = H * Γᵢ ∧ Λᵢ *ᵥ h₀ ≤ hᵢ - H *ᵥ γᵢ) := by rfl
/-- Characterization of `IsInnerSubproblemFeasible`. -/
@[simp, grind =] lemma isInnerSubproblemFeasible_iff {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {h₀ hᵢ : m → ℝ} {γᵢ : n → ℝ} {Γᵢ : Matrix n n ℝ} {Λᵢ : Matrix m m ℝ} :
    IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ ↔
      (∀ r c, 0 ≤ Λᵢ r c) ∧ Λᵢ * H = H * Γᵢ ∧ Λᵢ *ᵥ h₀ ≤ hᵢ - H *ᵥ γᵢ := by rfl

/-- Any feasible block subproblem certifies `γᵢ + Γᵢ U₀ ⊆ Uᵢ`. -/
theorem IsInnerSubproblemFeasible.subset {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {h₀ hᵢ : m → ℝ} {γᵢ : n → ℝ} {Γᵢ : Matrix n n ℝ} {Λᵢ : Matrix m m ℝ}
    (hsub : IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ) :
    affineImage γᵢ Γᵢ (Matrix.matrixPolyhedron H h₀) ⊆ Matrix.matrixPolyhedron H hᵢ :=
  affineImage_matrixPolyhedron_subset_of_dual ⟨Λᵢ, isInnerSubproblemFeasible_iff.mp hsub⟩

/-- Dual subproblem feasibility is equivalent to `γᵢ + Γᵢ U₀ ⊆ Uᵢ` when `U₀` is nonempty. -/
theorem isInnerSubproblemFeasible_iff_containment {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} (hne : (Matrix.matrixPolyhedron H h₀).Nonempty)
    (hᵢ : m → ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ) :
    (∃ Λᵢ : Matrix m m ℝ, IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ) ↔
      affineImage γᵢ Γᵢ (Matrix.matrixPolyhedron H h₀) ⊆ Matrix.matrixPolyhedron H hᵢ := by
  simp_rw [isInnerSubproblemFeasible_iff]
  exact (affineImage_matrixPolyhedron_subset_iff hne H hᵢ γᵢ Γᵢ).symm

/-- General inner LP feasibility reduces to sum constraints plus blockwise subproblems. -/
theorem isGeneralInnerLPFeasible_iff_forall_subproblem {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) :
    IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ ↔ pBar = ∑ i, γ i ∧ P = ∑ i, Γ i ∧
      ∀ i, IsInnerSubproblemFeasible H h₀ (h i) (γ i) (Γ i) (Λ i) := by
  simp only [isGeneralInnerLPFeasible_iff, isInnerSubproblemFeasible_iff, forall_and]

/-- Optimality predicate for the general affine inner approximation LP maximizing `Tr(P)`. -/
def IsGeneralInnerLPOptimal {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ ∧
    ∀ pBar' P' γ' Γ' Λ', IsGeneralInnerLPFeasible H h₀ h pBar' P' γ' Γ' Λ' → P'.trace ≤ P.trace
/-- Definitional equality for `IsGeneralInnerLPOptimal`. -/
lemma isGeneralInnerLPOptimal_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) :
    IsGeneralInnerLPOptimal H h₀ h pBar P γ Γ Λ = (IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ ∧
      ∀ pBar' P' γ' Γ' Λ', IsGeneralInnerLPFeasible H h₀ h pBar' P' γ' Γ' Λ' →
        P'.trace ≤ P.trace) := by rfl
/-- Characterization of `IsGeneralInnerLPOptimal`. -/
@[simp, grind =] lemma isGeneralInnerLPOptimal_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {pBar : n → ℝ}
    {P : Matrix n n ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ} :
    IsGeneralInnerLPOptimal H h₀ h pBar P γ Γ Λ ↔ IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ ∧
      ∀ pBar' P' γ' Γ' Λ', IsGeneralInnerLPFeasible H h₀ h pBar' P' γ' Γ' Λ' →
        P'.trace ≤ P.trace := by rfl

/-- Optimality predicate for a single block subproblem maximizing `Tr(Γᵢ)`. -/
def IsInnerSubproblemOptimal {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ hᵢ : m → ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ)
    (Λᵢ : Matrix m m ℝ) : Prop :=
  IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ ∧
    ∀ γᵢ' Γᵢ' Λᵢ', IsInnerSubproblemFeasible H h₀ hᵢ γᵢ' Γᵢ' Λᵢ' → Γᵢ'.trace ≤ Γᵢ.trace
/-- Definitional equality for `IsInnerSubproblemOptimal`. -/
lemma isInnerSubproblemOptimal_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ hᵢ : m → ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ)
    (Λᵢ : Matrix m m ℝ) : IsInnerSubproblemOptimal H h₀ hᵢ γᵢ Γᵢ Λᵢ =
      (IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ ∧ ∀ γᵢ' Γᵢ' Λᵢ',
        IsInnerSubproblemFeasible H h₀ hᵢ γᵢ' Γᵢ' Λᵢ' → Γᵢ'.trace ≤ Γᵢ.trace) := by rfl
/-- Characterization of `IsInnerSubproblemOptimal`. -/
@[simp, grind =] lemma isInnerSubproblemOptimal_iff {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {h₀ hᵢ : m → ℝ} {γᵢ : n → ℝ} {Γᵢ : Matrix n n ℝ} {Λᵢ : Matrix m m ℝ} :
    IsInnerSubproblemOptimal H h₀ hᵢ γᵢ Γᵢ Λᵢ ↔
      IsInnerSubproblemFeasible H h₀ hᵢ γᵢ Γᵢ Λᵢ ∧ ∀ γᵢ' Γᵢ' Λᵢ',
        IsInnerSubproblemFeasible H h₀ hᵢ γᵢ' Γᵢ' Λᵢ' → Γᵢ'.trace ≤ Γᵢ.trace := by rfl

/-- Reconstructing `pBar = ∑ i, γ i` and `P = ∑ i, Γ i` from optimal subproblem solutions yields
an optimal solution to the general affine inner LP. -/
theorem isGeneralInnerLPOptimal_of_forall_subproblem {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ} {Λ : ι → Matrix m m ℝ}
    (hopt : ∀ i, IsInnerSubproblemOptimal H h₀ (h i) (γ i) (Γ i) (Λ i)) :
    IsGeneralInnerLPOptimal H h₀ h (∑ i, γ i) (∑ i, Γ i) γ Γ Λ := by
  refine ⟨(isGeneralInnerLPFeasible_iff_forall_subproblem H h₀ h _ _ γ Γ Λ).mpr
    ⟨rfl, rfl, fun i ↦ (hopt i).1⟩, fun pBar' P' γ' Γ' Λ' hfeas' ↦ ?_⟩
  obtain ⟨-, hP', hsub'⟩ :=
    (isGeneralInnerLPFeasible_iff_forall_subproblem H h₀ h pBar' P' γ' Γ' Λ').mp hfeas'
  rw [hP', Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ ↦ (hopt i).2 (γ' i) (Γ' i) (Λ' i) (hsub' i)

/-- Every optimal solution of the general inner LP restricts to an optimal solution of each
decoupled block subproblem. -/
theorem isInnerSubproblemOptimal_of_isGeneralInnerLPOptimal {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {pBar : n → ℝ} {P : Matrix n n ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ}
    {Λ : ι → Matrix m m ℝ} (hopt : IsGeneralInnerLPOptimal H h₀ h pBar P γ Γ Λ) (i : ι) :
    IsInnerSubproblemOptimal H h₀ (h i) (γ i) (Γ i) (Λ i) := by
  classical
  obtain ⟨hfeas, hmax⟩ := isGeneralInnerLPOptimal_iff.mp hopt
  obtain ⟨_, hP, hsub⟩ :=
    (isGeneralInnerLPFeasible_iff_forall_subproblem H h₀ h pBar P γ Γ Λ).mp hfeas
  refine ⟨hsub i, fun γᵢ' Γᵢ' Λᵢ' hsub' ↦ ?_⟩
  let γ' := Function.update γ i γᵢ'; let Γ' := Function.update Γ i Γᵢ'
  let Λ' := Function.update Λ i Λᵢ'
  have hfeas' : IsGeneralInnerLPFeasible H h₀ h (∑ j, γ' j) (∑ j, Γ' j) γ' Γ' Λ' := by
    refine (isGeneralInnerLPFeasible_iff_forall_subproblem H h₀ h _ _ γ' Γ' Λ').mpr
      ⟨rfl, rfl, fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simpa [γ', Γ', Λ'] using hsub'
    · simpa [γ', Γ', Λ', hj] using hsub j
  have hle := hmax (∑ j, γ' j) (∑ j, Γ' j) γ' Γ' Λ' hfeas'
  rw [hP, Matrix.trace_sum, Matrix.trace_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ (Γ j).trace) (Finset.mem_univ i)] at hle
  have hrest : ∑ j ∈ Finset.univ.erase i, (Γ' j).trace =
      ∑ j ∈ Finset.univ.erase i, (Γ j).trace :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Γ', (Finset.mem_erase.mp hj).1]
  rw [hrest] at hle; simp only [Γ', Function.update_self] at hle; linarith

/-- Global LP optimality equals sum reconstruction plus blockwise subproblem optimality. -/
theorem isGeneralInnerLPOptimal_iff_forall_subproblem {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (γ : ι → n → ℝ) (Γ : ι → Matrix n n ℝ) (Λ : ι → Matrix m m ℝ) :
    IsGeneralInnerLPOptimal H h₀ h pBar P γ Γ Λ ↔ pBar = ∑ i, γ i ∧ P = ∑ i, Γ i ∧
      ∀ i, IsInnerSubproblemOptimal H h₀ (h i) (γ i) (Γ i) (Λ i) :=
  ⟨fun hopt ↦ ⟨hopt.1.pBar_eq, hopt.1.P_eq,
    isInnerSubproblemOptimal_of_isGeneralInnerLPOptimal hopt⟩,
   fun ⟨hpBar, hP, hsub⟩ ↦ by
    rw [hpBar, hP]; exact isGeneralInnerLPOptimal_of_forall_subproblem hsub⟩

/-- Geometric optimality equivalence for each block subproblem when `U₀` is nonempty. -/
theorem isInnerSubproblemOptimal_iff_containment {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {h₀ : m → ℝ} (hne : (Matrix.matrixPolyhedron H h₀).Nonempty)
    (hᵢ : m → ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ) :
    (∃ Λᵢ : Matrix m m ℝ, IsInnerSubproblemOptimal H h₀ hᵢ γᵢ Γᵢ Λᵢ) ↔
      affineImage γᵢ Γᵢ (Matrix.matrixPolyhedron H h₀) ⊆ Matrix.matrixPolyhedron H hᵢ ∧
        ∀ γᵢ' Γᵢ', affineImage γᵢ' Γᵢ' (Matrix.matrixPolyhedron H h₀) ⊆
          Matrix.matrixPolyhedron H hᵢ → Γᵢ'.trace ≤ Γᵢ.trace := by
  constructor
  · rintro ⟨Λᵢ, hfeas, hmax⟩
    refine ⟨hfeas.subset, fun γᵢ' Γᵢ' hsub' ↦ ?_⟩
    obtain ⟨Λᵢ', hfeas'⟩ := (isInnerSubproblemFeasible_iff_containment hne hᵢ γᵢ' Γᵢ').mpr hsub'
    exact hmax γᵢ' Γᵢ' Λᵢ' hfeas'
  · rintro ⟨hsub, hmax⟩
    obtain ⟨Λᵢ, hfeas⟩ := (isInnerSubproblemFeasible_iff_containment hne hᵢ γᵢ Γᵢ).mpr hsub
    exact ⟨Λᵢ, hfeas, fun γᵢ' Γᵢ' Λᵢ' hfeas' ↦ hmax γᵢ' Γᵢ' hfeas'.subset⟩

/-! ### 5. Disaggregation -/

/-- Any aggregate point `u` in a feasible general inner approximation admits `u₀ ∈ U₀` whose
affine images `γ i + Γ i *ᵥ u₀` are individually feasible and sum to `u`. -/
theorem disaggregate_of_isGeneralInnerLPFeasible {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {pBar : n → ℝ} {P : Matrix n n ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ}
    {Λ : ι → Matrix m m ℝ} (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ) {u : n → ℝ}
    (hu : u ∈ affineImage pBar P (Matrix.matrixPolyhedron H h₀)) :
    ∃ u₀ ∈ Matrix.matrixPolyhedron H h₀,
      (∀ i, γ i + Γ i *ᵥ u₀ ∈ Matrix.matrixPolyhedron H (h i)) ∧
        ∑ i, (γ i + Γ i *ᵥ u₀) = u := by
  obtain ⟨u₀, hu₀, rfl⟩ := mem_affineImage_iff.mp hu
  refine ⟨u₀, hu₀, fun i ↦ affineImage_matrixPolyhedron_subset_of_dual
    ⟨Λ i, hf.nonneg i, hf.mul_eq i, hf.mulVec_le i⟩
    (mem_affineImage_iff.mpr ⟨u₀, hu₀, rfl⟩), ?_⟩
  rw [Finset.sum_add_distrib, ← hf.pBar_eq, ← sum_mulVec, ← hf.P_eq]

/-- Explicit closed-form disaggregation map `γᵢ + Γᵢ P⁻¹ (u - pBar)` for invertible `P`. -/
noncomputable def disaggregateProfile {n : Type*} [Fintype n] [DecidableEq n]
    (pBar : n → ℝ) (P : Matrix n n ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ)
    (u : n → ℝ) : n → ℝ := γᵢ + Γᵢ *ᵥ (P⁻¹ *ᵥ (u - pBar))
/-- Definitional equality for `disaggregateProfile`. -/
lemma disaggregateProfile_def {n : Type*} [Fintype n] [DecidableEq n]
    (pBar : n → ℝ) (P : Matrix n n ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ) :
    disaggregateProfile pBar P γᵢ Γᵢ = fun u ↦ γᵢ + Γᵢ *ᵥ (P⁻¹ *ᵥ (u - pBar)) := by rfl
/-- Evaluation of `disaggregateProfile`. -/
@[simp, grind =] lemma disaggregateProfile_apply {n : Type*} [Fintype n] [DecidableEq n]
    (pBar : n → ℝ) (P : Matrix n n ℝ) (γᵢ : n → ℝ) (Γᵢ : Matrix n n ℝ) (u : n → ℝ) :
    disaggregateProfile pBar P γᵢ Γᵢ u = γᵢ + Γᵢ *ᵥ (P⁻¹ *ᵥ (u - pBar)) := by rfl

/-- When `P` is invertible and `u ∈ pBar + P * U₀`, `P⁻¹ *ᵥ (u - pBar)` lies in `U₀`. -/
theorem inv_mulVec_sub_mem_of_mem_affineImage {n : Type*} [Fintype n] [DecidableEq n]
    {pBar : n → ℝ} {P : Matrix n n ℝ} (hP : P.det ≠ 0) {U₀ : Set (n → ℝ)} {u : n → ℝ}
    (hu : u ∈ affineImage pBar P U₀) : P⁻¹ *ᵥ (u - pBar) ∈ U₀ := by
  obtain ⟨u₀, hu₀, rfl⟩ := mem_affineImage_iff.mp hu
  rw [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP.isUnit,
    Matrix.one_mulVec]; exact hu₀

/-- When `P` is invertible and `u ∈ pBar + P * U₀`, `disaggregateProfile pBar P (γ i) (Γ i) u`
lies in the individual flexibility set `U_i`. -/
theorem disaggregateProfile_mem_individual {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {pBar : n → ℝ} {P : Matrix n n ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ}
    {Λ : ι → Matrix m m ℝ} (hf : IsGeneralInnerLPFeasible H h₀ h pBar P γ Γ Λ)
    (hP : P.det ≠ 0) {u : n → ℝ}
    (hu : u ∈ affineImage pBar P (Matrix.matrixPolyhedron H h₀)) (i : ι) :
    disaggregateProfile pBar P (γ i) (Γ i) u ∈ Matrix.matrixPolyhedron H (h i) := by
  have hu₀ := inv_mulVec_sub_mem_of_mem_affineImage hP hu
  exact affineImage_matrixPolyhedron_subset_of_dual
    ⟨Λ i, hf.nonneg i, hf.mul_eq i, hf.mulVec_le i⟩
    (mem_affineImage_iff.mpr ⟨P⁻¹ *ᵥ (u - pBar), hu₀, rfl⟩)

/-- When `P` is invertible, `pBar = ∑ i, γ i`, and `P = ∑ i, Γ i`, disaggregated profiles sum to
`u`. -/
theorem sum_disaggregateProfile_eq {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {pBar : n → ℝ} {P : Matrix n n ℝ} {γ : ι → n → ℝ} {Γ : ι → Matrix n n ℝ}
    (hpBar : pBar = ∑ i, γ i) (hP_sum : P = ∑ i, Γ i) (hP : P.det ≠ 0) (u : n → ℝ) :
    ∑ i, disaggregateProfile pBar P (γ i) (Γ i) u = u := by
  simp only [disaggregateProfile_apply, Finset.sum_add_distrib, ← hpBar, ← sum_mulVec, ← hP_sum]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP.isUnit, Matrix.one_mulVec, add_sub_cancel]

end Papers.arxiv_2207_07067
