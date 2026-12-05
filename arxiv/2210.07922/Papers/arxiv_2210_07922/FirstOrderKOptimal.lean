module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haosheng Jiang, Jiali Chen, and Chongqi
   Zhang (listed in arXiv metadata as Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang), "Constructing
   K-optimal designs for different Scheffe models", arXiv:2210.07922v1 (template.tex),
   https://arxiv.org/abs/2210.07922. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated, adapted, and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Statistics.OptimalDesign.KOptimality
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2210_07922.ScheffeModels

/-!
# $K$-Optimal Designs for First-Order Scheffé Mixture Models

Formalization of Section 3 (first-order Scheffé regression model, nonsingularity vs. positive
definiteness of information matrices, $S_q$-symmetry reduction, and existence and uniqueness of the
uniform vertex $K$-optimal design, together with the four-component tetrahedron example) from
Haosheng Jiang, Jiali Chen, and Chongqi Zhang, *Constructing $K$-optimal designs for different
Scheffé models* (`arXiv:2210.07922v1`, `template.tex`,
lines 258–367).

## Main declarations

* `ProbabilityTheory.infoMatrix_posDef_iff_isUnit`,
  `ProbabilityTheory.infoMatrix_posDef_iff_det_ne_zero`.
* `ProbabilityTheory.permSimplex`, `ProbabilityTheory.scheffe1Map_permSimplex`,
  `ProbabilityTheory.permMatrix_mem_unitaryGroup`.
* `ProbabilityTheory.scheffe1OptimalDesign`, `ProbabilityTheory.infoMatrix_scheffe1OptimalDesign`,
  `ProbabilityTheory.infoMatrix_scheffe1OptimalDesign_posDef`,
  `ProbabilityTheory.l2CondNumber_infoMatrix_scheffe1OptimalDesign`.
* `ProbabilityTheory.symmAverage_permSimplex_isLocallyKOptimal`,
  `ProbabilityTheory.eq_scheffe1OptimalDesign_of_permInvariant_of_support_subset`,
  `ProbabilityTheory.symmAverage_permSimplex_eq_scheffe1OptimalDesign_of_support_subset`.
* `ProbabilityTheory.isLocallyKOptimal_scheffe1OptimalDesign`,
  `ProbabilityTheory.isLocallyKOptimal_scheffe1_iff`.
* `ProbabilityTheory.scheffe1OptimalDesign_four_weights`,
  `ProbabilityTheory.isLocallyKOptimal_scheffe1OptimalDesign_four`.

## Source correspondence

- –,  (`template.tex` lines 259–312):
  `ProbabilityTheory.infoMatrix_posDef_iff_isUnit`,
  `ProbabilityTheory.infoMatrix_posDef_iff_det_ne_zero` (with `infoMatrix`, `designCondNumber`, and
  `IsLocallyKOptimal` from `PaperLib.Statistics.OptimalDesign.KOptimality`).
-  (`template.tex` lines 314–334): `ProbabilityTheory.permSimplex`,
  `ProbabilityTheory.permSimplex_def`, `ProbabilityTheory.permSimplex_apply`,
  `ProbabilityTheory.permSimplex_id`, `ProbabilityTheory.permSimplex_mul`,
  `ProbabilityTheory.permSimplex_simplexVertex`, `ProbabilityTheory.scheffe1Map_permSimplex`,
  `ProbabilityTheory.permMatrix_mem_unitaryGroup`,
  `ProbabilityTheory.symmAverage_permSimplex_isLocallyKOptimal`,
  `ProbabilityTheory.eq_scheffe1OptimalDesign_of_permInvariant_of_support_subset`,
  `ProbabilityTheory.symmAverage_permSimplex_eq_scheffe1OptimalDesign_of_support_subset`.
-  (`template.tex` lines 335–350): `ProbabilityTheory.scheffe1OptimalDesign`,
  `ProbabilityTheory.scheffe1OptimalDesign_def`,
  `ProbabilityTheory.scheffe1OptimalDesign_apply_simplexVertex`,
  `ProbabilityTheory.scheffe1OptimalDesign_apply_eq_zero_of_not_range`,
  `ProbabilityTheory.scheffe1OptimalDesign_support`,
  `ProbabilityTheory.infoMatrix_scheffe1OptimalDesign`,
  `ProbabilityTheory.infoMatrix_scheffe1OptimalDesign_posDef`,
  `ProbabilityTheory.l2CondNumber_infoMatrix_scheffe1OptimalDesign`,
  `ProbabilityTheory.isLocallyKOptimal_scheffe1OptimalDesign`,
  `ProbabilityTheory.isLocallyKOptimal_scheffe1_iff`.
-  (`template.tex` lines 352–367):
  `ProbabilityTheory.scheffe1OptimalDesign_four_weights`,
  `ProbabilityTheory.isLocallyKOptimal_scheffe1OptimalDesign_four`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2210_07922

/-! ### 1. Nonsingularity and Positive Definiteness of Information Matrices -/

section Nonsingularity

/-- `infoMatrix f ξ` is positive definite if and only if it is invertible (`IsUnit`). -/
theorem infoMatrix_posDef_iff_isUnit {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (infoMatrix f ξ).PosDef ↔ IsUnit (infoMatrix f ξ) :=
  (infoMatrix_posSemidef f ξ).posDef_iff_isUnit

/-- `infoMatrix f ξ` is positive definite if and only if its determinant is nonzero. -/
theorem infoMatrix_posDef_iff_det_ne_zero {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (infoMatrix f ξ).PosDef ↔ (infoMatrix f ξ).det ≠ 0 :=
  (infoMatrix_posSemidef f ξ).posDef_iff_det_ne_zero

end Nonsingularity

/-! ### 2. Coordinate-Permutation Action on `↥(stdSimplexSet q)` -/

section PermSimplex

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin q)` on the regular mixture simplex
`↥(stdSimplexSet q)` by precomposition `x ↦ x ∘ σ`. -/
def permSimplex {q : ℕ} (σ : Equiv.Perm (Fin q)) (x : ↥(stdSimplexSet q)) :
    ↥(stdSimplexSet q) :=
  ⟨x.1 ∘ σ, (comp_perm_mem_stdSimplexSet_iff σ).mpr x.2⟩

/-- Definitional expansion of `permSimplex`. -/
theorem permSimplex_def {q : ℕ} (σ : Equiv.Perm (Fin q)) (x : ↥(stdSimplexSet q)) :
    (permSimplex σ x).1 = x.1 ∘ σ := rfl

/-- Coordinatewise evaluation of `permSimplex`. -/
@[simp, grind =] theorem permSimplex_apply {q : ℕ} (σ : Equiv.Perm (Fin q))
    (x : ↥(stdSimplexSet q)) (i : Fin q) :
    (permSimplex σ x).1 i = x.1 (σ i) := rfl

/-- The identity permutation acts trivially on `↥(stdSimplexSet q)`. -/
@[simp] theorem permSimplex_id {q : ℕ} (x : ↥(stdSimplexSet q)) :
    permSimplex (1 : Equiv.Perm (Fin q)) x = x := by
  ext i; simp

/-- Composition law for the right permutation action `permSimplex`. -/
@[simp] theorem permSimplex_mul {q : ℕ} (σ τ : Equiv.Perm (Fin q)) (x : ↥(stdSimplexSet q)) :
    permSimplex (σ * τ) x = permSimplex τ (permSimplex σ x) := by
  ext i; simp [Equiv.Perm.mul_apply]

/-- Action of `permSimplex` on a pure-component simplex vertex `simplexVertex q i`. -/
@[simp] theorem permSimplex_simplexVertex {q : ℕ} (σ : Equiv.Perm (Fin q)) (i : Fin q) :
    permSimplex σ (simplexVertex q i) = simplexVertex q (σ.symm i) := by
  ext j; simp [Equiv.eq_symm_apply]

/-- Linear equivariance of the first-order Scheffé regression vector under `permSimplex`. -/
theorem scheffe1Map_permSimplex {q : ℕ} (σ : Equiv.Perm (Fin q)) (x : ↥(stdSimplexSet q)) :
    scheffe1Map q (permSimplex σ x).1 = Equiv.Perm.permMatrix ℝ σ *ᵥ scheffe1Map q x.1 := by
  rw [scheffe1Map_def, scheffe1Map_def, permSimplex_def, Matrix.permMatrix_mulVec]

/-- Every real `q × q` permutation matrix lies in `Matrix.unitaryGroup (Fin q) ℝ`. -/
theorem permMatrix_mem_unitary {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    Equiv.Perm.permMatrix ℝ σ ∈ Matrix.unitaryGroup (Fin q) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

end PermSimplex

/-! ### 3. Equal-Weight Vertex Design and its Information Matrix -/

section OptimalDesign

/-- The equal-weight vertex design assigning weight `q⁻¹` to each vertex `simplexVertex q i`. -/
noncomputable def scheffe1OptimalDesign (q : ℕ) [NeZero q] : DiscreteDesign ↥(stdSimplexSet q) :=
  DiscreteDesign.empiricalFin (NeZero.pos q) (simplexVertex q)

/-- Definitional expansion of `scheffe1OptimalDesign`. -/
theorem scheffe1OptimalDesign_def (q : ℕ) [NeZero q] :
    scheffe1OptimalDesign q = DiscreteDesign.empiricalFin (NeZero.pos q) (simplexVertex q) := rfl

/-- At each simplex vertex `simplexVertex q i`, `scheffe1OptimalDesign q` assigns weight `q⁻¹`. -/
@[simp] theorem scheffe1OptimalDesign_apply_simplexVertex (q : ℕ) [NeZero q] (i : Fin q) :
    scheffe1OptimalDesign q (simplexVertex q i) = (q : ℝ)⁻¹ := by
  rw [scheffe1OptimalDesign_def, DiscreteDesign.empiricalFin_apply, Finset.sum_eq_single i]
  · rw [DiscreteDesign.dirac_apply_self, mul_one]
  · intro j _ hji
    exact DiscreteDesign.dirac_apply_ne (fun h ↦ hji (simplexVertex_injective q h))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Outside `Set.range (simplexVertex q)`, `scheffe1OptimalDesign q` has weight `0`. -/
theorem scheffe1OptimalDesign_apply_eq_zero_of_not_range {q : ℕ} [NeZero q]
    {x : ↥(stdSimplexSet q)} (hx : x ∉ Set.range (simplexVertex q)) :
    scheffe1OptimalDesign q x = 0 := by
  rw [scheffe1OptimalDesign_def, DiscreteDesign.empiricalFin_apply,
    Finset.sum_eq_zero (fun i _ ↦ DiscreteDesign.dirac_apply_ne (fun h ↦ hx ⟨i, h⟩)), mul_zero]

/-- The support of `scheffe1OptimalDesign q` is `Set.range (simplexVertex q)`. -/
@[simp] theorem scheffe1OptimalDesign_support (q : ℕ) [NeZero q] :
    ((scheffe1OptimalDesign q).support : Set ↥(stdSimplexSet q)) =
      Set.range (simplexVertex q) := by
  ext x
  simp only [Finset.mem_coe, DiscreteDesign.mem_support_iff, Set.mem_range]
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hnot
    exact hx (scheffe1OptimalDesign_apply_eq_zero_of_not_range hnot)
  · rw [← hi, scheffe1OptimalDesign_apply_simplexVertex]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q))

/-- The first-order Scheffé information matrix of `scheffe1OptimalDesign q` equals `q⁻¹ • 1`. -/
theorem infoMatrix_scheffe1OptimalDesign (q : ℕ) [NeZero q] :
    infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1) (scheffe1OptimalDesign q) =
      (q : ℝ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  rw [scheffe1OptimalDesign_def, infoMatrix_empiricalFin]
  congr 1; ext i j
  simp only [Matrix.sum_apply, elemInfoMatrix_apply, scheffe1Map_def, simplexVertex_apply,
    Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k _
    rcases eq_or_ne i k with rfl | hik
    · simp [hij.symm]
    · simp [hik]

/-- The first-order Scheffé information matrix of `scheffe1OptimalDesign q` is positive
definite. -/
theorem infoMatrix_scheffe1OptimalDesign_posDef (q : ℕ) [NeZero q] :
    (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
      (scheffe1OptimalDesign q)).PosDef := by
  rw [infoMatrix_scheffe1OptimalDesign]
  exact Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q)))

/-- The Euclidean spectral condition number of the first-order Scheffé information matrix of
`scheffe1OptimalDesign q` equals `1`. -/
@[simp] theorem l2CondNumber_infoMatrix_scheffe1OptimalDesign (q : ℕ) [NeZero q] :
    (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
      (scheffe1OptimalDesign q)).l2CondNumber = 1 :=
  (l2CondNumber_eq_one_iff (infoMatrix_scheffe1OptimalDesign_posDef q)).mpr
    ⟨(q : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q)),
      infoMatrix_scheffe1OptimalDesign q⟩

end OptimalDesign

/-! ### 4. Permutation-Symmetry Reduction and First-Order $K$-Optimality -/

section SymmetryAndOptimality

/-- Averaging any locally $K$-optimal design for the first-order Scheffé model over coordinate
permutations `Equiv.Perm (Fin q)` yields an orthogonally symmetrized locally $K$-optimal design
with the same condition number. -/
theorem symmAverage_permSimplex_isLocallyKOptimal {q : ℕ}
    {ξ : DiscreteDesign ↥(stdSimplexSet q)}
    (hopt : IsLocallyKOptimal (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1) ξ) :
    IsLocallyKOptimal (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
        (ξ.symmAverage permSimplex) ∧
      (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
        (ξ.symmAverage permSimplex)).l2CondNumber =
        (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1) ξ).l2CondNumber :=
  hopt.symmAverage (Q := fun σ : Equiv.Perm (Fin q) ↦ Equiv.Perm.permMatrix ℝ σ)
    permMatrix_mem_unitary scheffe1Map_permSimplex

/-- Any discrete design on `↥(stdSimplexSet q)` (`q ≥ 1`) that is invariant under `permSimplex`
and supported in the vertex set `Set.range (simplexVertex q)` equals `scheffe1OptimalDesign q`. -/
theorem eq_scheffe1OptimalDesign_of_permInvariant_of_support_subset {q : ℕ} [NeZero q]
    {ξ : DiscreteDesign ↥(stdSimplexSet q)}
    (hinv : ∀ (σ : Equiv.Perm (Fin q)) (x : ↥(stdSimplexSet q)), ξ (permSimplex σ x) = ξ x)
    (hsupp : (ξ.support : Set ↥(stdSimplexSet q)) ⊆ Set.range (simplexVertex q)) :
    ξ = scheffe1OptimalDesign q := by
  classical
  have hconst : ∀ i j : Fin q, ξ (simplexVertex q j) = ξ (simplexVertex q i) := fun i j ↦ by
    have hperm : permSimplex (Equiv.swap j i) (simplexVertex q i) = simplexVertex q j := by
      simp
    rw [← hperm, hinv]
  have hsub : ξ.support ⊆ Finset.univ.image (simplexVertex q) := fun y hy ↦ by
    obtain ⟨j, hj⟩ := hsupp hy
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hsum : ∀ i : Fin q, (q : ℝ) * ξ (simplexVertex q i) = 1 := fun i ↦ by
    calc
      (q : ℝ) * ξ (simplexVertex q i)
        = ∑ _j : Fin q, ξ (simplexVertex q i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin q, ξ (simplexVertex q j) :=
            Finset.sum_congr rfl fun j _ ↦ (hconst i j).symm
      _ = ∑ y ∈ Finset.univ.image (simplexVertex q), ξ y :=
            (Finset.sum_image (fun a _ b _ hab ↦ simplexVertex_injective q hab)).symm
      _ = ∑ y ∈ ξ.support, ξ y := by
            refine (Finset.sum_subset hsub fun y _ hy ↦ ?_).symm
            by_contra hy0
            exact hy (ξ.mem_support_iff.mpr hy0)
      _ = 1 := ξ.sum_support_eq_one
  refine DFunLike.ext _ _ fun x ↦ ?_
  by_cases hx : x ∈ Set.range (simplexVertex q)
  · obtain ⟨i, rfl⟩ := hx
    rw [scheffe1OptimalDesign_apply_simplexVertex]
    exact eq_inv_of_mul_eq_one_right (hsum i)
  · have hx_supp : x ∉ ξ.support := fun hs ↦ hx (hsupp hs)
    have hx0 : ξ x = 0 := by by_contra hne; exact hx_supp (ξ.mem_support_iff.mpr hne)
    rw [hx0, scheffe1OptimalDesign_apply_eq_zero_of_not_range hx]

private lemma symmAverage_permSimplex_permInvariant {q : ℕ}
    (ξ : DiscreteDesign ↥(stdSimplexSet q)) (τ : Equiv.Perm (Fin q))
    (x : ↥(stdSimplexSet q)) :
    (ξ.symmAverage permSimplex) (permSimplex τ x) = (ξ.symmAverage permSimplex) x := by
  classical
  have hiff (σ : Equiv.Perm (Fin q)) (y : ↥(stdSimplexSet q)) :
      permSimplex σ y = permSimplex τ x ↔ permSimplex (σ * τ⁻¹) y = x :=
    ⟨fun h ↦ by simpa [← permSimplex_mul] using congrArg (permSimplex τ⁻¹) h,
     fun h ↦ by simpa [← permSimplex_mul] using congrArg (permSimplex τ) h⟩
  have hmap (σ : Equiv.Perm (Fin q)) :
      ξ.map (permSimplex σ) (permSimplex τ x) = ξ.map (permSimplex (σ * τ⁻¹)) x := by
    rw [DiscreteDesign.map_apply, DiscreteDesign.map_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact (h2 ((hiff σ y).mp h1)).elim | exact (h1 ((hiff σ y).mpr h2)).elim
  rw [DiscreteDesign.symmAverage_apply, DiscreteDesign.symmAverage_apply]
  congr 1
  simp_rw [hmap]
  exact Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun _ ↦ rfl

/-- Averaging any discrete design supported in the simplex vertices `Set.range (simplexVertex q)`
(`q ≥ 1`) over `permSimplex` produces `scheffe1OptimalDesign q`. -/
theorem symmAverage_permSimplex_eq_scheffe1OptimalDesign_of_support_subset {q : ℕ} [NeZero q]
    {ξ : DiscreteDesign ↥(stdSimplexSet q)}
    (hsupp : (ξ.support : Set ↥(stdSimplexSet q)) ⊆ Set.range (simplexVertex q)) :
    ξ.symmAverage permSimplex = scheffe1OptimalDesign q := by
  refine eq_scheffe1OptimalDesign_of_permInvariant_of_support_subset
    (symmAverage_permSimplex_permInvariant ξ) fun z hz ↦ ?_
  rw [Finset.mem_coe, DiscreteDesign.mem_support_iff, DiscreteDesign.symmAverage_apply] at hz
  have hsum_ne : ∑ σ : Equiv.Perm (Fin q), ξ.map (permSimplex σ) z ≠ 0 :=
    right_ne_zero_of_mul hz
  obtain ⟨σ, -, hσ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rw [DiscreteDesign.map_apply] at hσ_ne
  obtain ⟨y, hy_supp, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ_ne
  have hy_eq : permSimplex σ y = z := by by_contra hne; exact hy_ne (by simp [hne])
  obtain ⟨i, rfl⟩ := hsupp hy_supp
  refine ⟨σ.symm i, ?_⟩
  rw [← hy_eq, permSimplex_simplexVertex]

/-- **First-order Scheffé $K$-optimality**: for every `q ≥ 1`, `scheffe1OptimalDesign q` is locally
$K$-optimal for the first-order Scheffé regression map `scheffe1Map q`. -/
theorem isLocallyKOptimal_scheffe1OptimalDesign (q : ℕ) [NeZero q] :
    IsLocallyKOptimal (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
      (scheffe1OptimalDesign q) := by
  refine (isLocallyKOptimal_iff _ _).mpr ⟨infoMatrix_scheffe1OptimalDesign_posDef q, fun ξ hξ ↦ ?_⟩
  rw [l2CondNumber_infoMatrix_scheffe1OptimalDesign]
  exact Matrix.one_le_l2CondNumber hξ.isUnit

private lemma sum_sq_le_one_of_mem_stdSimplexSet {q : ℕ} (x : ↥(stdSimplexSet q)) :
    ∑ i : Fin q, x.1 i ^ 2 ≤ 1 := by
  calc
    ∑ i : Fin q, x.1 i ^ 2 = ∑ i : Fin q, x.1 i * x.1 i :=
      Finset.sum_congr rfl fun i _ ↦ sq (x.1 i)
    _ ≤ ∑ i : Fin q, x.1 i * 1 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (stdSimplexSet_coe_le_one x i) (stdSimplexSet_coe_nonneg x i)
    _ = 1 := by simp

private lemma mem_range_simplexVertex_of_sum_sq_eq_one {q : ℕ} {x : ↥(stdSimplexSet q)}
    (hx : ∑ i : Fin q, x.1 i ^ 2 = 1) : x ∈ Set.range (simplexVertex q) := by
  have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin q)), 0 ≤ x.1 i - x.1 i ^ 2 := fun i _ ↦ by
    have h0 := stdSimplexSet_coe_nonneg x i
    have h1 := stdSimplexSet_coe_le_one x i
    nlinarith
  have hdiff_sum : ∑ i : Fin q, (x.1 i - x.1 i ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, stdSimplexSet_coe_sum, hx, sub_self]
  have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
  have hex_pos : ∃ i₀ : Fin q, x.1 i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hs : ∑ i : Fin q, x.1 i = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i
    rw [stdSimplexSet_coe_sum] at hs
    exact one_ne_zero hs
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hi₀_eq : x.1 i₀ = 1 := by
    have h0 := hzero_all i₀ (Finset.mem_univ i₀)
    have hmul : x.1 i₀ * (1 - x.1 i₀) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact (hi₀ h).elim
    · linarith
  refine ⟨i₀, Subtype.ext (funext fun j ↦ ?_)⟩
  rw [simplexVertex_apply]
  rcases eq_or_ne j i₀ with rfl | hji
  · simp [hi₀_eq]
  · simp only [hji, ↓reduceIte]
    have hle : x.1 j + x.1 i₀ ≤ ∑ k : Fin q, x.1 k := by
      have hpair : ∑ k ∈ ({j, i₀} : Finset (Fin q)), x.1 k = x.1 j + x.1 i₀ :=
        Finset.sum_pair hji
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ ↦ stdSimplexSet_coe_nonneg x k)
    rw [stdSimplexSet_coe_sum, hi₀_eq] at hle
    exact le_antisymm (stdSimplexSet_coe_nonneg x j) (by linarith)

/-- **Uniqueness of the first-order Scheffé $K$-optimal design**: a discrete design `ξ` on
`↥(stdSimplexSet q)` (`q ≥ 1`) is locally $K$-optimal for `scheffe1Map q` if and only if
`ξ = scheffe1OptimalDesign q`. -/
theorem isLocallyKOptimal_scheffe1_iff {q : ℕ} [NeZero q]
    (ξ : DiscreteDesign ↥(stdSimplexSet q)) :
    IsLocallyKOptimal (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1) ξ ↔
      ξ = scheffe1OptimalDesign q := by
  refine ⟨fun hopt ↦ ?_, fun h ↦ h ▸ isLocallyKOptimal_scheffe1OptimalDesign q⟩
  obtain ⟨hpos, hmin⟩ := (isLocallyKOptimal_iff _ _).mp hopt
  set f : ↥(stdSimplexSet q) → Fin q → ℝ := fun x ↦ scheffe1Map q x.1
  set M : Matrix (Fin q) (Fin q) ℝ := infoMatrix f ξ
  have hcond_le : M.l2CondNumber ≤ 1 :=
    (hmin (scheffe1OptimalDesign q) (infoMatrix_scheffe1OptimalDesign_posDef q)).trans_eq
      (l2CondNumber_infoMatrix_scheffe1OptimalDesign q)
  have hcond_eq : M.l2CondNumber = 1 :=
    le_antisymm hcond_le (Matrix.one_le_l2CondNumber hpos.isUnit)
  obtain ⟨c, -, hMc⟩ := (l2CondNumber_eq_one_iff hpos).mp hcond_eq
  let ones : Fin q → ℝ := fun _ ↦ 1
  have hquad_c : ones ⬝ᵥ (M *ᵥ ones) = c * (q : ℝ) := by
    rw [hMc, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul]
    simp [ones, dotProduct]
  have hquad_sum : ones ⬝ᵥ (M *ᵥ ones) = 1 := by
    rw [dotProduct_infoMatrix_mulVec]
    have hdot : ∀ x : ↥(stdSimplexSet q), ones ⬝ᵥ f x = 1 := fun x ↦ by
      simp [ones, f, dotProduct, scheffe1Map_def]
    simp_rw [hdot, one_pow, mul_one, ξ.sum_support_eq_one]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc_eq : c = (q : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (hquad_c.symm.trans hquad_sum)
  have hMq : M = (q : ℝ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ) := hc_eq ▸ hMc
  have htrace_one : M.trace = 1 := by
    rw [hMq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ hq0]
  have htrace_sum : M.trace = ∑ x ∈ ξ.support, ξ x * ∑ i : Fin q, x.1 i ^ 2 := by
    have h1M : M = (1 : Matrix (Fin q) (Fin q) ℝ) * M := (Matrix.one_mul M).symm
    rw [h1M, trace_mul_infoMatrix]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.one_mulVec]; congr 1; simp [f, dotProduct, scheffe1Map_def, sq]
  have hgap_nonneg : ∀ x ∈ ξ.support, 0 ≤ ξ x * (1 - ∑ i : Fin q, x.1 i ^ 2) := fun x _ ↦
    mul_nonneg (ξ.apply_nonneg x) (sub_nonneg.mpr (sum_sq_le_one_of_mem_stdSimplexSet x))
  have hgap_sum : ∑ x ∈ ξ.support, ξ x * (1 - ∑ i : Fin q, x.1 i ^ 2) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ξ.sum_support_eq_one, ← htrace_sum,
      htrace_one, sub_self]
  have hgap_zero := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hgap_sum
  have hsupp : (ξ.support : Set ↥(stdSimplexSet q)) ⊆ Set.range (simplexVertex q) := fun x hx ↦ by
    have hsq1 : ∑ i : Fin q, x.1 i ^ 2 = 1 :=
      (mul_eq_zero.mp (hgap_zero x hx)).elim
        (fun h ↦ ((ξ.apply_pos_of_mem_support hx).ne' h).elim) (fun h ↦ by linarith)
    exact mem_range_simplexVertex_of_sum_sq_eq_one hsq1
  classical
  have hsub : ξ.support ⊆ Finset.univ.image (simplexVertex q) := fun y hy ↦ by
    obtain ⟨j, hj⟩ := hsupp hy; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hdiag : ∀ i : Fin q, M i i = ξ (simplexVertex q i) := fun i ↦ by
    have hM_sum := infoMatrix_eq_sum_of_support_subset f ξ hsub
    have hM_ii : M i i =
        ∑ y ∈ Finset.univ.image (simplexVertex q), ξ y * (f y i * f y i) := by
      change (infoMatrix f ξ) i i = _
      rw [hM_sum]
      simp [Matrix.sum_apply, Matrix.smul_apply, elemInfoMatrix_apply, smul_eq_mul]
    rw [hM_ii, Finset.sum_image (fun a _ b _ hab ↦ simplexVertex_injective q hab),
      Finset.sum_eq_single i]
    · simp [f, scheffe1Map_def]
    · intro k _ hki; simp [f, scheffe1Map_def, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hdiag_val : ∀ i : Fin q, M i i = (q : ℝ)⁻¹ := fun i ↦ by
    rw [hMq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  refine DFunLike.ext _ _ fun x ↦ ?_
  by_cases hx : x ∈ Set.range (simplexVertex q)
  · obtain ⟨i, rfl⟩ := hx
    rw [← hdiag i, hdiag_val i, scheffe1OptimalDesign_apply_simplexVertex]
  · have hx_supp : x ∉ ξ.support := fun hs ↦ hx (hsupp hs)
    have hx0 : ξ x = 0 := by by_contra hne; exact hx_supp (ξ.mem_support_iff.mpr hne)
    rw [hx0, scheffe1OptimalDesign_apply_eq_zero_of_not_range hx]

end SymmetryAndOptimality

/-! ### 5. Four-Component Tetrahedron Example (`q = 4`) -/

section TetrahedronExample

/-- Explicit coordinates and weights for `scheffe1OptimalDesign 4` on the regular tetrahedron
`↥(stdSimplexSet 4)`: the support consists of the four unit vertices `(1, 0, 0, 0)`,
`(0, 1, 0, 0)`, `(0, 0, 1, 0)`, `(0, 0, 0, 1)`, each receiving weight `1 / 4`. -/
theorem scheffe1OptimalDesign_four_weights :
    (simplexVertex 4 0).1 = ![(1 : ℝ), 0, 0, 0] ∧
      (simplexVertex 4 1).1 = ![(0 : ℝ), 1, 0, 0] ∧
      (simplexVertex 4 2).1 = ![(0 : ℝ), 0, 1, 0] ∧
      (simplexVertex 4 3).1 = ![(0 : ℝ), 0, 0, 1] ∧
      (∀ i : Fin 4, scheffe1OptimalDesign 4 (simplexVertex 4 i) = 1 / 4) ∧
      ((scheffe1OptimalDesign 4).support : Set ↥(stdSimplexSet 4)) =
        Set.range (simplexVertex 4) := by
  refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_, scheffe1OptimalDesign_support 4⟩
  · ext j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp
  · rw [scheffe1OptimalDesign_apply_simplexVertex]; norm_num

/-- For the four-component first-order Scheffé model on `↥(stdSimplexSet 4)`,
`scheffe1OptimalDesign 4` has Fisher information matrix `(1 / 4) • 1`, condition number `1`, and
is locally $K$-optimal. -/
theorem isLocallyKOptimal_scheffe1OptimalDesign_four :
    infoMatrix (fun x : ↥(stdSimplexSet 4) ↦ scheffe1Map 4 x.1) (scheffe1OptimalDesign 4) =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (infoMatrix (fun x : ↥(stdSimplexSet 4) ↦ scheffe1Map 4 x.1)
        (scheffe1OptimalDesign 4)).l2CondNumber = 1 ∧
      IsLocallyKOptimal (fun x : ↥(stdSimplexSet 4) ↦ scheffe1Map 4 x.1)
        (scheffe1OptimalDesign 4) := by
  refine ⟨?_, l2CondNumber_infoMatrix_scheffe1OptimalDesign 4,
    isLocallyKOptimal_scheffe1OptimalDesign 4⟩
  rw [infoMatrix_scheffe1OptimalDesign]
  norm_num

end TetrahedronExample

end Papers.arxiv_2210_07922
