module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2204_08350.Equivalences

/-!
# Simplicial Anti-Colorings, Color Boundaries, and Balanced Partitions

Formalization of the first part of Section 7 ("Invariant spaces", ) of
Nijholt and DeVille, *Dynamical systems defined on simplicial complexes: symmetries, conjugacies,
and invariant subspaces* (`arXiv:2204.08350v1`), verified under standard Lean axioms:

## Source correspondence

- **Partitioned odd componentwise family**:
  `IsPartitionedOddComponentwiseMap`, coordinate and blockwise characterizations, and coincidence
  with `IsUniformOddComponentwiseMap` on `{Set.univ}` and `(⊤ : Setoid α).classes`.
- **Conjugate invariant subspaces** (Lemma 7.1): `invariantSubspaceEquiv`.
- **Boundary coordinate formulas**: `boundaryUp_apply`, `adjoint_boundaryUp_apply`,
  `boundaryDown_apply`, and `adjoint_boundaryDown_apply`.
- **Anti-colorings, induced colorings, and color boundaries** (Definition 7.2 and Remark 7.3):
  `ColorBasis`, `IsAntiColoring`, `inducedUpColoring`, `inducedDownColoring`, `colorCoboundaryUp`,
  `colorBoundaryUp`, `colorBoundaryDown`, and `colorCoboundaryDown`.
- **Up/down-balanced colorings and filtered color vectors** (Definition 7.4 and Remark 7.5):
  `upBalanceCoeff`, `downBalanceCoeff`, `IsUpBalanced`, `IsDownBalanced`, `filteredUpColoring`,
  `filteredDownColoring`, `colorBoundaryUp_filteredUpColoring`, and
  `colorCoboundaryDown_filteredDownColoring`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Partitioned odd componentwise family and conjugate invariant subspaces -/

section PartitionedFamilyAndConjugacy

variable {α : Type*}

/-- A map `f : ℓ²(α; ℝ) → ℓ²(α; ℝ)` belongs to the partitioned odd componentwise family over `cP`
if `f` is componentwise odd and shares identical scalar component functions within each block
`P ∈ cP`. -/
def IsPartitionedOddComponentwiseMap (cP : Set (Set α))
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) : Prop :=
  IsComponentwiseOddMap f ∧ ∀ P ∈ cP, ∀ s ∈ P, ∀ t ∈ P, ∀ x y, x s = y t → f x s = f y t

/-- Definitional unfolding of `IsPartitionedOddComponentwiseMap`. -/
theorem isPartitionedOddComponentwiseMap_def (cP : Set (Set α))
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) :
    IsPartitionedOddComponentwiseMap cP f ↔
      IsComponentwiseOddMap f ∧
        ∀ P ∈ cP, ∀ s ∈ P, ∀ t ∈ P, ∀ x y, x s = y t → f x s = f y t := by rfl

/-- Characterization of `IsPartitionedOddComponentwiseMap`. -/
@[simp, grind =] theorem isPartitionedOddComponentwiseMap_iff {cP : Set (Set α)}
    {f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2} :
    IsPartitionedOddComponentwiseMap cP f ↔
      IsComponentwiseOddMap f ∧
        ∀ P ∈ cP, ∀ s ∈ P, ∀ t ∈ P, ∀ x y, x s = y t → f x s = f y t := by rfl

/-- Every map in `IsPartitionedOddComponentwiseMap cP` is componentwise odd. -/
theorem IsPartitionedOddComponentwiseMap.isComponentwiseOddMap {cP : Set (Set α)}
    {f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2}
    (hf : IsPartitionedOddComponentwiseMap cP f) : IsComponentwiseOddMap f := hf.1

/-- Every map in `IsPartitionedOddComponentwiseMap cP` is componentwise. -/
theorem IsPartitionedOddComponentwiseMap.isComponentwiseMap {cP : Set (Set α)}
    {f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2}
    (hf : IsPartitionedOddComponentwiseMap cP f) : IsComponentwiseMap f :=
  hf.1.isComponentwiseMap

/-- Coordinate scalar characterization of `IsPartitionedOddComponentwiseMap` on finite index
types. -/
theorem isPartitionedOddComponentwiseMap_iff_exists_coord [Finite α] (cP : Set (Set α))
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) :
    IsPartitionedOddComponentwiseMap cP f ↔
      ∃ φ : α → ℝ → ℝ, (∀ i, Function.Odd (φ i)) ∧
        (∀ P ∈ cP, ∀ s ∈ P, ∀ t ∈ P, φ s = φ t) ∧ ∀ x i, f x i = φ i (x i) := by
  refine ⟨fun ⟨hodd, hpart⟩ ↦ ?_, fun ⟨φ, hodd, hblock, hφ⟩ ↦ ?_⟩
  · obtain ⟨φ, hφodd, hφ⟩ := (isComponentwiseOddMap_iff_exists_coord f).mp hodd
    refine ⟨φ, hφodd, fun P hP s hs t ht ↦ funext fun r ↦ ?_, hφ⟩
    let v : lp (fun _ : α ↦ ℝ) 2 := ⟨fun _ ↦ r, Memℓp.all _⟩
    simpa [v, hφ] using hpart P hP s hs t ht v v rfl
  · refine ⟨(isComponentwiseOddMap_iff_exists_coord f).mpr ⟨φ, hodd, hφ⟩,
      fun P hP s hs t ht x y hxy ↦ ?_⟩
    rw [hφ x s, hφ y t, hblock P hP s hs t ht, hxy]

/-- Block-indexed scalar characterization of `IsPartitionedOddComponentwiseMap` when `cP` is a
partition of a finite index type `α`. -/
theorem isPartitionedOddComponentwiseMap_iff_exists_block_coord [Finite α]
    {cP : Set (Set α)} (hcP : Setoid.IsPartition cP)
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) :
    IsPartitionedOddComponentwiseMap cP f ↔
      ∃ g : cP → ℝ → ℝ, (∀ P : cP, Function.Odd (g P)) ∧
        ∀ P : cP, ∀ s ∈ P.1, ∀ x, f x s = g P (x s) := by
  rw [isPartitionedOddComponentwiseMap_iff_exists_coord]
  refine ⟨fun ⟨φ, hodd, hblock, hφ⟩ ↦ ?_, fun ⟨g, hodd, hg⟩ ↦ ?_⟩
  · refine ⟨fun P ↦ φ (Setoid.nonempty_of_mem_partition hcP P.2).some,
      fun P ↦ hodd _, fun P s hs x ↦ ?_⟩
    rw [hφ x s, hblock P.1 P.2 s hs _ (Setoid.nonempty_of_mem_partition hcP P.2).some_mem]
  · refine ⟨fun i ↦ g ⟨(hcP.2 i).choose, (hcP.2 i).choose_spec.1.1⟩, fun i ↦ hodd _,
      fun P hP s hs t ht ↦ ?_, fun x i ↦ hg ⟨(hcP.2 i).choose, (hcP.2 i).choose_spec.1.1⟩ i
        (hcP.2 i).choose_spec.1.2 x⟩
    have hsP : (hcP.2 s).choose = P := ((hcP.2 s).choose_spec.2 P ⟨hP, hs⟩).symm
    have htP : (hcP.2 t).choose = P := ((hcP.2 t).choose_spec.2 P ⟨hP, ht⟩).symm
    exact congrArg g (Subtype.ext (hsP.trans htP.symm))

/-- Every uniformly odd componentwise map belongs to `IsPartitionedOddComponentwiseMap cP`. -/
theorem IsUniformOddComponentwiseMap.isPartitionedOddComponentwiseMap (cP : Set (Set α))
    {f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2} (hf : IsUniformOddComponentwiseMap f) :
    IsPartitionedOddComponentwiseMap cP f := by
  obtain ⟨φ, -, hφ⟩ := isUniformOddComponentwiseMap_iff.mp hf
  exact ⟨hf.isComponentwiseOddMap,
    fun _ _ s _ t _ x y hxy ↦ by rw [hφ x s, hφ y t, hxy]⟩

/-- For the singleton universal family `{Set.univ}` on a finite type `α`,
`IsPartitionedOddComponentwiseMap` coincides with `IsUniformOddComponentwiseMap`. -/
theorem isPartitionedOddComponentwiseMap_singleton_univ_iff [Finite α]
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) :
    IsPartitionedOddComponentwiseMap ({Set.univ} : Set (Set α)) f ↔
      IsUniformOddComponentwiseMap f := by
  refine ⟨fun hf ↦ isUniformOddComponentwiseMap_iff.mpr ?_,
    fun hf ↦ hf.isPartitionedOddComponentwiseMap _⟩
  obtain ⟨φ, hodd, hblock, hφ⟩ := (isPartitionedOddComponentwiseMap_iff_exists_coord _ f).mp hf
  rcases isEmpty_or_nonempty α with hα | hne
  · exact ⟨0, fun _ ↦ by simp, fun _ i ↦ hα.elim i⟩
  · obtain ⟨i₀⟩ := hne
    refine ⟨φ i₀, hodd i₀, fun x i ↦ ?_⟩
    rw [hφ x i, hblock Set.univ (Set.mem_singleton _) i (Set.mem_univ i) i₀ (Set.mem_univ i₀)]

/-- For the trivial one-block partition `(⊤ : Setoid α).classes` on a finite type `α`,
`IsPartitionedOddComponentwiseMap` coincides with `IsUniformOddComponentwiseMap`. -/
theorem isPartitionedOddComponentwiseMap_top_classes_iff [Finite α]
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) :
    IsPartitionedOddComponentwiseMap (⊤ : Setoid α).classes f ↔
      IsUniformOddComponentwiseMap f := by
  refine ⟨fun hf ↦ isUniformOddComponentwiseMap_iff.mpr ?_,
    fun hf ↦ hf.isPartitionedOddComponentwiseMap _⟩
  obtain ⟨φ, hodd, hblock, hφ⟩ := (isPartitionedOddComponentwiseMap_iff_exists_coord _ f).mp hf
  rcases isEmpty_or_nonempty α with hα | hne
  · exact ⟨0, fun _ ↦ by simp, fun _ i ↦ hα.elim i⟩
  · obtain ⟨i₀⟩ := hne
    refine ⟨φ i₀, hodd i₀, fun x i ↦ ?_⟩
    rw [hφ x i, hblock _ (Setoid.mem_classes ⊤ i₀) i trivial i₀ trivial]

/-- Push-forward of subspaces along an invertible linear map `A : V ≃ₗ[ℝ] W` induces a bijection
between `F`-invariant linear subspaces of `V` and `(A ∘ F ∘ A⁻¹)`-invariant linear subspaces of
`W`. -/
def invariantSubspaceEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V ≃ₗ[ℝ] W) (F : V → V) :
    {U : Submodule ℝ V // Set.MapsTo F U U} ≃
      {U : Submodule ℝ W // Set.MapsTo (fun y ↦ A (F (A.symm y))) U U} where
  toFun U := ⟨U.1.map A.toLinearMap, by rintro _ ⟨x, hx, rfl⟩; exact ⟨F x, U.2 hx, by simp⟩⟩
  invFun U := ⟨U.1.map A.symm.toLinearMap, by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨A (F (A.symm y)), U.2 hy, by simp⟩⟩
  left_inv U := Subtype.ext <| by ext x; simp
  right_inv U := Subtype.ext <| by ext y; simp

/-- Forward action of `invariantSubspaceEquiv` on an `F`-invariant subspace. -/
@[simp, grind =] theorem invariantSubspaceEquiv_apply {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (A : V ≃ₗ[ℝ] W) (F : V → V)
    (U : {U : Submodule ℝ V // Set.MapsTo F U U}) :
    (invariantSubspaceEquiv A F U).1 = U.1.map A.toLinearMap := by rfl

/-- Inverse action of `invariantSubspaceEquiv` on a push-forward-invariant subspace. -/
@[simp, grind =] theorem invariantSubspaceEquiv_symm_apply {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (A : V ≃ₗ[ℝ] W) (F : V → V)
    (U : {U : Submodule ℝ W // Set.MapsTo (fun y ↦ A (F (A.symm y))) U U}) :
    ((invariantSubspaceEquiv A F).symm U).1 = U.1.map A.symm.toLinearMap := by rfl

end PartitionedFamilyAndConjugacy

/-! ### 2. Coordinate formulas for `boundaryUp` and `boundaryDown` -/

section BoundaryCoordinateFormulas

/-- Every finite abstract simplicial complex has finitely many previous-degree cells in every
degree `d`. -/
theorem finite_orderedPrevCell_of_finite {ι : Type u} (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : (d : ℕ) → Finite (K.OrderedPrevCell d)
  | 0 => inferInstanceAs (Finite PEmpty)
  | d + 1 => inferInstanceAs (Finite (K.RealizationCell d))

/-- Scoped `Finite` instance for `K.OrderedPrevCell d` when `K` has finitely many faces. -/
scoped instance instFiniteOrderedPrevCell {ι : Type u} (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (d : ℕ) : Finite (K.OrderedPrevCell d) :=
  finite_orderedPrevCell_of_finite K d

private theorem hilbertChain_eq_sum_hilbertBasis {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) [Fintype (K.RealizationCell d)]
    (x : K.HilbertChain d) :
    x = ∑ e : K.RealizationCell d, x e • K.hilbertBasis d e := by
  classical
  ext e; rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; simp [he'.symm]
  · simp

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Coordinate formula `(B_{d + 1} x)_e = ∑ᶠ t, I_e^t x_t` on `K.HilbertChain`. -/
theorem boundaryUp_apply (d : ℕ) (x : K.HilbertChain (d + 1)) (e : K.RealizationCell d) :
    boundaryUp K d x e = ∑ᶠ t : K.RealizationCell (d + 1), (incSign K d e t : ℝ) * x t := by
  let := Fintype.ofFinite (K.RealizationCell (d + 1))
  rw [finsum_eq_sum_of_fintype, ← K.inner_hilbertBasis_left d e]
  conv_lhs => rw [hilbertChain_eq_sum_hilbertBasis K (d + 1) x]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, inner_smul_right, inner_hilbertBasis_boundaryUp_hilbertBasis, mul_comm]

/-- Coordinate formula `(B_{d + 1}^* x)_t = ∑ᶠ e, I_e^t x_e` on `K.HilbertChain`. -/
theorem adjoint_boundaryUp_apply (d : ℕ) (x : K.HilbertChain d)
    (t : K.RealizationCell (d + 1)) :
    ContinuousLinearMap.adjoint (boundaryUp K d) x t =
      ∑ᶠ e : K.RealizationCell d, (incSign K d e t : ℝ) * x e := by
  let := Fintype.ofFinite (K.RealizationCell d)
  rw [finsum_eq_sum_of_fintype, ← K.inner_hilbertBasis_left (d + 1) t,
    ContinuousLinearMap.adjoint_inner_right, boundaryUp_hilbertBasis_eq_sum_incSign, sum_inner]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, K.inner_hilbertBasis_left]

/-- Coordinate formula `(B_d x)_v = ∑ᶠ e, I_v^e x_e` on `K.PrevHilbertChain`. -/
theorem boundaryDown_apply (d : ℕ) (x : K.HilbertChain d) (v : K.OrderedPrevCell d) :
    boundaryDown K d x v = ∑ᶠ e : K.RealizationCell d, (incSignPrev K d v e : ℝ) * x e := by
  cases d with
  | zero => exact PEmpty.elim v
  | succ m =>
    let v' : K.RealizationCell m := v
    change boundaryDown K (m + 1) x v' =
      ∑ᶠ e : K.RealizationCell (m + 1), (incSignPrev K (m + 1) v' e : ℝ) * x e
    simp only [boundaryDown_succ, incSignPrev_succ]
    exact boundaryUp_apply K m x v'

/-- Coordinate formula `(B_d^* y)_e = ∑ᶠ v, I_v^e y_v` on `K.HilbertChain`. -/
theorem adjoint_boundaryDown_apply (d : ℕ) (y : K.PrevHilbertChain d)
    (e : K.RealizationCell d) :
    ContinuousLinearMap.adjoint (boundaryDown K d) y e =
      ∑ᶠ v : K.OrderedPrevCell d, (incSignPrev K d v e : ℝ) * y v := by
  cases d with
  | zero =>
    have h0 : (∑ᶠ v : K.OrderedPrevCell 0, (incSignPrev K 0 v e : ℝ) * y v) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun v : K.OrderedPrevCell 0 ↦ PEmpty.elim v
    rw [h0]; simp
  | succ m =>
    let y' : K.HilbertChain m := y
    change ContinuousLinearMap.adjoint (boundaryDown K (m + 1)) y' e =
      ∑ᶠ v : K.RealizationCell m, (incSignPrev K (m + 1) v e : ℝ) * y' v
    simp only [boundaryDown_succ, incSignPrev_succ]
    exact adjoint_boundaryUp_apply K m y' e

end BoundaryCoordinateFormulas

/-! ### 3. Anti-colorings, induced colorings, and color boundary operators -/

section AntiColoringsAndInduced

/-- Signed color basis `𝐁_κ ⊆ (κ →₀ ℤ)`, consisting of `0` together with the signed basis elements
`± Finsupp.single k 1` for `k : κ`. -/
def ColorBasis (κ : Type*) : Set (κ →₀ ℤ) :=
  {z : κ →₀ ℤ | z = 0 ∨ ∃ k : κ, z = Finsupp.single k 1 ∨ z = -Finsupp.single k 1}

/-- Definitional unfolding of `ColorBasis`. -/
theorem colorBasis_def (κ : Type*) :
    ColorBasis κ =
      {z : κ →₀ ℤ | z = 0 ∨ ∃ k : κ, z = Finsupp.single k 1 ∨ z = -Finsupp.single k 1} := by rfl

/-- Membership characterization for `ColorBasis`. -/
@[grind =] theorem mem_colorBasis_iff {κ : Type*} {z : κ →₀ ℤ} :
    z ∈ ColorBasis κ ↔ z = 0 ∨ ∃ k : κ, z = Finsupp.single k 1 ∨ z = -Finsupp.single k 1 := by rfl

/-- `0` belongs to `ColorBasis κ`. -/
@[simp, grind ←] theorem zero_mem_colorBasis {κ : Type*} : (0 : κ →₀ ℤ) ∈ ColorBasis κ :=
  Or.inl rfl

/-- Every positive basis color `Finsupp.single k 1` belongs to `ColorBasis κ`. -/
@[simp, grind ←] theorem single_one_mem_colorBasis {κ : Type*} (k : κ) :
    Finsupp.single k 1 ∈ ColorBasis κ :=
  Or.inr ⟨k, Or.inl rfl⟩

/-- Every negative basis color `-Finsupp.single k 1` belongs to `ColorBasis κ`. -/
@[grind ←] theorem neg_single_one_mem_colorBasis {κ : Type*} (k : κ) :
    -Finsupp.single k 1 ∈ ColorBasis κ :=
  Or.inr ⟨k, Or.inr rfl⟩

/-- `ColorBasis κ` is closed under negation. -/
@[simp, grind =] theorem neg_mem_colorBasis_iff {κ : Type*} {z : κ →₀ ℤ} :
    -z ∈ ColorBasis κ ↔ z ∈ ColorBasis κ := by
  have hneg : ∀ w : κ →₀ ℤ, w ∈ ColorBasis κ → -w ∈ ColorBasis κ := by
    rintro _ (rfl | ⟨k, rfl | rfl⟩)
    · simp
    · exact neg_single_one_mem_colorBasis k
    · rw [neg_neg]; exact single_one_mem_colorBasis k
  exact ⟨fun h ↦ neg_neg z ▸ hneg (-z) h, hneg z⟩

/-- When `κ` is finite, `ColorBasis κ` is a finite subset of `κ →₀ ℤ`. -/
theorem finite_colorBasis (κ : Type*) [Finite κ] : (ColorBasis κ).Finite := by
  have hsub : ColorBasis κ =
      insert 0 (Set.range (fun k : κ ↦ Finsupp.single k (1 : ℤ)) ∪
        Set.range (fun k : κ ↦ -Finsupp.single k (1 : ℤ))) := by
    ext z; rw [mem_colorBasis_iff, Set.mem_insert_iff, Set.mem_union, Set.mem_range, Set.mem_range]
    constructor
    · rintro (rfl | ⟨k, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
    · rintro (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, Or.inl rfl⟩
      · exact Or.inr ⟨k, Or.inr rfl⟩
  rw [hsub]
  exact ((Set.finite_range _).union (Set.finite_range _)).insert 0

/-- An assignment `c : K.RealizationCell d → (κ →₀ ℤ)` is an anti-coloring of the `d`-simplices
if every `c e` lies in `ColorBasis κ`. -/
def IsAntiColoring {ι : Type u} {κ : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) : Prop :=
  ∀ e, c e ∈ ColorBasis κ

/-- Definitional unfolding of `IsAntiColoring`. -/
theorem isAntiColoring_def {ι : Type u} {κ : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsAntiColoring K d c ↔ ∀ e, c e ∈ ColorBasis κ := by rfl

/-- Characterization of `IsAntiColoring`. -/
@[simp, grind =] theorem isAntiColoring_iff {ι : Type u} {κ : Type*}
    {K : AbstractSimplicialComplex ι} {d : ℕ} {c : K.RealizationCell d → (κ →₀ ℤ)} :
    IsAntiColoring K d c ↔ ∀ e, c e ∈ ColorBasis κ := by rfl

section SimplicialColorings

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) {κ : Type*}

/-- Induced upper coloring `K_d^↑ : X_{d + 1} → (κ →₀ ℤ)`, counting boundary `d`-simplex colors
with incidence signs `I_e^t`. -/
def inducedUpColoring (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (t : K.RealizationCell (d + 1)) : κ →₀ ℤ :=
  ∑ᶠ e : K.RealizationCell d, incSign K d e t • c e

/-- Definitional unfolding of `inducedUpColoring`. -/
theorem inducedUpColoring_def (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (t : K.RealizationCell (d + 1)) :
    inducedUpColoring K d c t = ∑ᶠ e : K.RealizationCell d, incSign K d e t • c e := by rfl

/-- Finite-sum expansion of `inducedUpColoring` when `K.RealizationCell d` is a `Fintype`. -/
theorem inducedUpColoring_eq_sum (d : ℕ) [Fintype (K.RealizationCell d)]
    (c : K.RealizationCell d → (κ →₀ ℤ)) (t : K.RealizationCell (d + 1)) :
    inducedUpColoring K d c t = ∑ e : K.RealizationCell d, incSign K d e t • c e :=
  finsum_eq_sum_of_fintype _

/-- Alternating face-sum formula `K_d^↑(t) = ∑_{j = 0}^{d + 1} (-1)^j c(∂_j t)`. -/
theorem inducedUpColoring_eq_sum_face (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (t : K.RealizationCell (d + 1)) :
    inducedUpColoring K d c t = ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) • c (t.face j) := by
  classical
  rw [inducedUpColoring_def]
  have hsupp : Function.support (fun e : K.RealizationCell d ↦ incSign K d e t • c e) ⊆
      ↑(Finset.univ.image t.face) := fun e he ↦ by
    have hinc : incSign K d e t ≠ 0 := fun h0 ↦ (Function.mem_support.mp he) (by simp [h0])
    obtain ⟨j, rfl⟩ := (t.exists_face_eq_iff_subset e).mpr ((incSign_ne_zero_iff K d e t).mp hinc)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun _ _ _ _ h ↦ t.face_injective h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [incSign_face]

/-- Induced lower coloring `K_d^↓ : X_{d - 1} → (κ →₀ ℤ)`, counting coface `d`-simplex colors
with outgoing incidence signs `I_v^e`. -/
def inducedDownColoring (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (v : K.OrderedPrevCell d) : κ →₀ ℤ :=
  ∑ᶠ e : K.RealizationCell d, incSignPrev K d v e • c e

/-- Definitional unfolding of `inducedDownColoring`. -/
theorem inducedDownColoring_def (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (v : K.OrderedPrevCell d) :
    inducedDownColoring K d c v = ∑ᶠ e : K.RealizationCell d, incSignPrev K d v e • c e := by rfl

/-- Finite-sum expansion of `inducedDownColoring` when `K.RealizationCell d` is a `Fintype`. -/
theorem inducedDownColoring_eq_sum (d : ℕ) [Fintype (K.RealizationCell d)]
    (c : K.RealizationCell d → (κ →₀ ℤ)) (v : K.OrderedPrevCell d) :
    inducedDownColoring K d c v = ∑ e : K.RealizationCell d, incSignPrev K d v e • c e :=
  finsum_eq_sum_of_fintype _

section ColorBoundaryOperators

variable [Finite (TauCeti.SetLike.Face K)]

/-- `ℤ`-linear coboundary operator `B_{d + 1}^T` on color vectors. -/
def colorCoboundaryUp (d : ℕ) :
    (K.RealizationCell d → (κ →₀ ℤ)) →ₗ[ℤ] (K.RealizationCell (d + 1) → (κ →₀ ℤ)) where
  toFun c t := ∑ᶠ e : K.RealizationCell d, incSign K d e t • c e
  map_add' c₁ c₂ := by
    let := Fintype.ofFinite (K.RealizationCell d)
    ext t k; simp [finsum_eq_sum_of_fintype, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    let := Fintype.ofFinite (K.RealizationCell d)
    ext t k; simp [finsum_eq_sum_of_fintype, mul_left_comm, Finset.mul_sum]

/-- Evaluation of `colorCoboundaryUp` at a `(d + 1)`-cell `t`. -/
@[simp, grind =] theorem colorCoboundaryUp_apply (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (t : K.RealizationCell (d + 1)) :
    colorCoboundaryUp K d c t = ∑ᶠ e : K.RealizationCell d, incSign K d e t • c e := by rfl

/-- The induced upper coloring vector equals `colorCoboundaryUp` applied to the `d`-cell coloring
vector. -/
theorem inducedUpColoring_eq_colorCoboundaryUp (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ)) :
    inducedUpColoring K d c = colorCoboundaryUp K d c := by rfl

/-- `ℤ`-linear boundary operator `B_{d + 1}` on `(d + 1)`-cell color vectors. -/
def colorBoundaryUp (d : ℕ) :
    (K.RealizationCell (d + 1) → (κ →₀ ℤ)) →ₗ[ℤ] (K.RealizationCell d → (κ →₀ ℤ)) where
  toFun w e := ∑ᶠ t : K.RealizationCell (d + 1), incSign K d e t • w t
  map_add' w₁ w₂ := by
    let := Fintype.ofFinite (K.RealizationCell (d + 1))
    ext e k; simp [finsum_eq_sum_of_fintype, smul_add, Finset.sum_add_distrib]
  map_smul' r w := by
    let := Fintype.ofFinite (K.RealizationCell (d + 1))
    ext e k; simp [finsum_eq_sum_of_fintype, mul_left_comm, Finset.mul_sum]

/-- Evaluation of `colorBoundaryUp` at a `d`-cell `e`. -/
@[simp, grind =] theorem colorBoundaryUp_apply (d : ℕ)
    (w : K.RealizationCell (d + 1) → (κ →₀ ℤ)) (e : K.RealizationCell d) :
    colorBoundaryUp K d w e = ∑ᶠ t : K.RealizationCell (d + 1), incSign K d e t • w t := by rfl

/-- `ℤ`-linear outgoing boundary operator `B_d` on `d`-cell color vectors. -/
def colorBoundaryDown (d : ℕ) :
    (K.RealizationCell d → (κ →₀ ℤ)) →ₗ[ℤ] (K.OrderedPrevCell d → (κ →₀ ℤ)) where
  toFun c v := ∑ᶠ e : K.RealizationCell d, incSignPrev K d v e • c e
  map_add' c₁ c₂ := by
    let := Fintype.ofFinite (K.RealizationCell d)
    ext v k; simp [finsum_eq_sum_of_fintype, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    let := Fintype.ofFinite (K.RealizationCell d)
    ext v k; simp [finsum_eq_sum_of_fintype, mul_left_comm, Finset.mul_sum]

/-- Evaluation of `colorBoundaryDown` at a previous-degree cell `v`. -/
@[simp, grind =] theorem colorBoundaryDown_apply (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (v : K.OrderedPrevCell d) :
    colorBoundaryDown K d c v = ∑ᶠ e : K.RealizationCell d, incSignPrev K d v e • c e := by rfl

/-- The induced lower coloring vector equals `colorBoundaryDown` applied to the `d`-cell coloring
vector. -/
theorem inducedDownColoring_eq_colorBoundaryDown (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ)) :
    inducedDownColoring K d c = colorBoundaryDown K d c := by rfl

/-- `ℤ`-linear outgoing coboundary operator `B_d^T` on `(d - 1)`-cell color vectors. -/
def colorCoboundaryDown (d : ℕ) :
    (K.OrderedPrevCell d → (κ →₀ ℤ)) →ₗ[ℤ] (K.RealizationCell d → (κ →₀ ℤ)) where
  toFun u e := ∑ᶠ v : K.OrderedPrevCell d, incSignPrev K d v e • u v
  map_add' u₁ u₂ := by
    let := Fintype.ofFinite (K.OrderedPrevCell d)
    ext e k; simp [finsum_eq_sum_of_fintype, smul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    let := Fintype.ofFinite (K.OrderedPrevCell d)
    ext e k; simp [finsum_eq_sum_of_fintype, mul_left_comm, Finset.mul_sum]

/-- Evaluation of `colorCoboundaryDown` at a `d`-cell `e`. -/
@[simp, grind =] theorem colorCoboundaryDown_apply (d : ℕ)
    (u : K.OrderedPrevCell d → (κ →₀ ℤ)) (e : K.RealizationCell d) :
    colorCoboundaryDown K d u e = ∑ᶠ v : K.OrderedPrevCell d, incSignPrev K d v e • u v := by rfl

/-- Coordinatewise compatibility of `colorCoboundaryUp` with `(boundaryUp K d).adjoint` on
`K.HilbertChain`. -/
theorem colorCoboundaryUp_coeff_eq_adjoint_boundaryUp (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) (k : κ) (t : K.RealizationCell (d + 1)) :
    ((colorCoboundaryUp K d c t k : ℤ) : ℝ) =
      ContinuousLinearMap.adjoint (boundaryUp K d)
        ⟨fun e ↦ ((c e k : ℤ) : ℝ), Memℓp.all _⟩ t := by
  let := Fintype.ofFinite (K.RealizationCell d)
  rw [colorCoboundaryUp_apply, adjoint_boundaryUp_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  change ((Finsupp.lapply (R := ℤ) k (∑ e, incSign K d e t • c e) : ℤ) : ℝ) = _
  rw [map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- Coordinatewise compatibility of `colorBoundaryUp` with `boundaryUp K d` on `K.HilbertChain`. -/
theorem colorBoundaryUp_coeff_eq_boundaryUp (d : ℕ)
    (w : K.RealizationCell (d + 1) → (κ →₀ ℤ)) (k : κ) (e : K.RealizationCell d) :
    ((colorBoundaryUp K d w e k : ℤ) : ℝ) =
      boundaryUp K d ⟨fun t ↦ ((w t k : ℤ) : ℝ), Memℓp.all _⟩ e := by
  let := Fintype.ofFinite (K.RealizationCell (d + 1))
  rw [colorBoundaryUp_apply, boundaryUp_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  change ((Finsupp.lapply (R := ℤ) k (∑ t, incSign K d e t • w t) : ℤ) : ℝ) = _
  rw [map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- Coordinatewise compatibility of `colorBoundaryDown` with `boundaryDown K d` on
`K.PrevHilbertChain`. -/
theorem colorBoundaryDown_coeff_eq_boundaryDown (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) (k : κ) (v : K.OrderedPrevCell d) :
    ((colorBoundaryDown K d c v k : ℤ) : ℝ) =
      boundaryDown K d ⟨fun e ↦ ((c e k : ℤ) : ℝ), Memℓp.all _⟩ v := by
  let := Fintype.ofFinite (K.RealizationCell d)
  rw [colorBoundaryDown_apply, boundaryDown_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  change ((Finsupp.lapply (R := ℤ) k (∑ e, incSignPrev K d v e • c e) : ℤ) : ℝ) = _
  rw [map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- Coordinatewise compatibility of `colorCoboundaryDown` with `(boundaryDown K d).adjoint` on
`K.HilbertChain`. -/
theorem colorCoboundaryDown_coeff_eq_adjoint_boundaryDown (d : ℕ)
    (u : K.OrderedPrevCell d → (κ →₀ ℤ)) (k : κ) (e : K.RealizationCell d) :
    ((colorCoboundaryDown K d u e k : ℤ) : ℝ) =
      ContinuousLinearMap.adjoint (boundaryDown K d)
        ⟨fun v ↦ ((u v k : ℤ) : ℝ), Memℓp.all _⟩ e := by
  let := Fintype.ofFinite (K.OrderedPrevCell d)
  rw [colorCoboundaryDown_apply, adjoint_boundaryDown_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  change ((Finsupp.lapply (R := ℤ) k (∑ v, incSignPrev K d v e • u v) : ℤ) : ℝ) = _
  rw [map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

end ColorBoundaryOperators

end SimplicialColorings

end AntiColoringsAndInduced

/-! ### 4. Up/down-balanced colorings and filtered color vectors -/

section BalancedColoringsAndFilteredVectors

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) {κ : Type*}

/-- Signed upper incidence balance sum
`∑_{t ∈ P, K_d^↑(t) = a} I_e^t - ∑_{t ∈ P, K_d^↑(t) = -a} I_e^t`. -/
def upBalanceCoeff (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (P : Set (K.RealizationCell (d + 1))) (a : κ →₀ ℤ) (e : K.RealizationCell d) : ℤ :=
  (∑ᶠ t ∈ {t ∈ P | inducedUpColoring K d c t = a}, incSign K d e t) -
    (∑ᶠ t ∈ {t ∈ P | inducedUpColoring K d c t = -a}, incSign K d e t)

/-- Definitional unfolding of `upBalanceCoeff`. -/
theorem upBalanceCoeff_def (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (P : Set (K.RealizationCell (d + 1))) (a : κ →₀ ℤ) (e : K.RealizationCell d) :
    upBalanceCoeff K d c P a e =
      (∑ᶠ t ∈ {t ∈ P | inducedUpColoring K d c t = a}, incSign K d e t) -
        (∑ᶠ t ∈ {t ∈ P | inducedUpColoring K d c t = -a}, incSign K d e t) := by rfl

/-- `upBalanceCoeff` vanishes identically at `a = 0`. -/
@[simp, grind =] theorem upBalanceCoeff_zero (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (P : Set (K.RealizationCell (d + 1))) (e : K.RealizationCell d) :
    upBalanceCoeff K d c P 0 e = 0 := by simp [upBalanceCoeff_def]

/-- `upBalanceCoeff` is odd in the color combination `a`. -/
@[simp, grind =] theorem upBalanceCoeff_neg (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (P : Set (K.RealizationCell (d + 1))) (a : κ →₀ ℤ) (e : K.RealizationCell d) :
    upBalanceCoeff K d c P (-a) e = -upBalanceCoeff K d c P a e := by
  simp [upBalanceCoeff_def, neg_sub]

/-- Finite-sum reformulation of `upBalanceCoeff` over `[Fintype (K.RealizationCell (d + 1))]`. -/
theorem upBalanceCoeff_eq_sum (d : ℕ) [Fintype (K.RealizationCell (d + 1))]
    (c : K.RealizationCell d → (κ →₀ ℤ)) (P : Set (K.RealizationCell (d + 1)))
    [DecidablePred (· ∈ P)] [DecidableEq (κ →₀ ℤ)] (a : κ →₀ ℤ) (e : K.RealizationCell d) :
    upBalanceCoeff K d c P a e =
      (∑ t : K.RealizationCell (d + 1) with t ∈ P ∧ inducedUpColoring K d c t = a,
          incSign K d e t) -
        (∑ t : K.RealizationCell (d + 1) with t ∈ P ∧ inducedUpColoring K d c t = -a,
          incSign K d e t) := by
  rw [upBalanceCoeff_def, finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
  congr 1 <;> (refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t; simp)

/-- Signed lower incidence balance sum
`∑_{v ∈ Q, K_d^↓(v) = a} I_v^e - ∑_{v ∈ Q, K_d^↓(v) = -a} I_v^e`. -/
def downBalanceCoeff (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (Q : Set (K.OrderedPrevCell d)) (a : κ →₀ ℤ) (e : K.RealizationCell d) : ℤ :=
  (∑ᶠ v ∈ {v ∈ Q | inducedDownColoring K d c v = a}, incSignPrev K d v e) -
    (∑ᶠ v ∈ {v ∈ Q | inducedDownColoring K d c v = -a}, incSignPrev K d v e)

/-- Definitional unfolding of `downBalanceCoeff`. -/
theorem downBalanceCoeff_def (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (Q : Set (K.OrderedPrevCell d)) (a : κ →₀ ℤ) (e : K.RealizationCell d) :
    downBalanceCoeff K d c Q a e =
      (∑ᶠ v ∈ {v ∈ Q | inducedDownColoring K d c v = a}, incSignPrev K d v e) -
        (∑ᶠ v ∈ {v ∈ Q | inducedDownColoring K d c v = -a}, incSignPrev K d v e) := by rfl

/-- `downBalanceCoeff` vanishes identically at `a = 0`. -/
@[simp, grind =] theorem downBalanceCoeff_zero (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (Q : Set (K.OrderedPrevCell d)) (e : K.RealizationCell d) :
    downBalanceCoeff K d c Q 0 e = 0 := by simp [downBalanceCoeff_def]

/-- `downBalanceCoeff` is odd in the color combination `a`. -/
@[simp, grind =] theorem downBalanceCoeff_neg (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (Q : Set (K.OrderedPrevCell d)) (a : κ →₀ ℤ) (e : K.RealizationCell d) :
    downBalanceCoeff K d c Q (-a) e = -downBalanceCoeff K d c Q a e := by
  simp [downBalanceCoeff_def, neg_sub]

/-- Finite-sum reformulation of `downBalanceCoeff` over `[Fintype (K.OrderedPrevCell d)]`. -/
theorem downBalanceCoeff_eq_sum (d : ℕ) [Fintype (K.OrderedPrevCell d)]
    (c : K.RealizationCell d → (κ →₀ ℤ)) (Q : Set (K.OrderedPrevCell d))
    [DecidablePred (· ∈ Q)] [DecidableEq (κ →₀ ℤ)] (a : κ →₀ ℤ) (e : K.RealizationCell d) :
    downBalanceCoeff K d c Q a e =
      (∑ v : K.OrderedPrevCell d with v ∈ Q ∧ inducedDownColoring K d c v = a,
          incSignPrev K d v e) -
        (∑ v : K.OrderedPrevCell d with v ∈ Q ∧ inducedDownColoring K d c v = -a,
          incSignPrev K d v e) := by
  rw [downBalanceCoeff_def, finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
  congr 1 <;> (refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext v; simp)

/-- A coloring `c` is up-balanced with respect to a partition `cP` of `X_{d + 1}` if equal colors
imply equal `upBalanceCoeff` and opposite colors imply opposite `upBalanceCoeff` across all
`P ∈ cP` and `a : κ →₀ ℤ`. -/
def IsUpBalanced (d : ℕ) (cP : Set (Set (K.RealizationCell (d + 1))))
    (c : K.RealizationCell d → (κ →₀ ℤ)) : Prop :=
  (∀ e f, c e = c f → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
    upBalanceCoeff K d c P a e = upBalanceCoeff K d c P a f) ∧
  (∀ e f, c e = -c f → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
    upBalanceCoeff K d c P a e = -upBalanceCoeff K d c P a f)

/-- Definitional unfolding of `IsUpBalanced`. -/
theorem isUpBalanced_def (d : ℕ) (cP : Set (Set (K.RealizationCell (d + 1))))
    (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsUpBalanced K d cP c ↔
      (∀ e f, c e = c f → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
        upBalanceCoeff K d c P a e = upBalanceCoeff K d c P a f) ∧
      (∀ e f, c e = -c f → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
        upBalanceCoeff K d c P a e = -upBalanceCoeff K d c P a f) := by rfl

/-- Characterization of `IsUpBalanced`. -/
@[simp, grind =] theorem isUpBalanced_iff {d : ℕ} {cP : Set (Set (K.RealizationCell (d + 1)))}
    {c : K.RealizationCell d → (κ →₀ ℤ)} :
    IsUpBalanced K d cP c ↔
      (∀ e f, c e = c f → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
        upBalanceCoeff K d c P a e = upBalanceCoeff K d c P a f) ∧
      (∀ e f, c e = -c f → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
        upBalanceCoeff K d c P a e = -upBalanceCoeff K d c P a f) := by rfl

/-- Zero-color consequence for `IsUpBalanced`: if `c e = 0`, then `upBalanceCoeff K d c P a e = 0`
and the `+a` and `-a` incidence sums agree. -/
theorem IsUpBalanced.upBalanceCoeff_eq_zero_of_eq_zero {d : ℕ}
    {cP : Set (Set (K.RealizationCell (d + 1)))} {c : K.RealizationCell d → (κ →₀ ℤ)}
    (hbal : IsUpBalanced K d cP c) {e : K.RealizationCell d} (he : c e = 0)
    {P : Set (K.RealizationCell (d + 1))} (hP : P ∈ cP) (a : κ →₀ ℤ) :
    upBalanceCoeff K d c P a e = 0 ∧
      (∑ᶠ t ∈ {t ∈ P | inducedUpColoring K d c t = a}, incSign K d e t) =
        (∑ᶠ t ∈ {t ∈ P | inducedUpColoring K d c t = -a}, incSign K d e t) := by
  have hneg := hbal.2 e e (by rw [he, neg_zero]) P hP a
  have h0 : upBalanceCoeff K d c P a e = 0 := by omega
  exact ⟨h0, sub_eq_zero.mp h0⟩

/-- A coloring `c` is down-balanced with respect to a partition `cQ` of `X_{d - 1}` if equal
colors imply equal `downBalanceCoeff` and opposite colors imply opposite `downBalanceCoeff` across
all `Q ∈ cQ` and `a : κ →₀ ℤ`. -/
def IsDownBalanced (d : ℕ) (cQ : Set (Set (K.OrderedPrevCell d)))
    (c : K.RealizationCell d → (κ →₀ ℤ)) : Prop :=
  (∀ e f, c e = c f → ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
    downBalanceCoeff K d c Q a e = downBalanceCoeff K d c Q a f) ∧
  (∀ e f, c e = -c f → ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
    downBalanceCoeff K d c Q a e = -downBalanceCoeff K d c Q a f)

/-- Definitional unfolding of `IsDownBalanced`. -/
theorem isDownBalanced_def (d : ℕ) (cQ : Set (Set (K.OrderedPrevCell d)))
    (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsDownBalanced K d cQ c ↔
      (∀ e f, c e = c f → ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
        downBalanceCoeff K d c Q a e = downBalanceCoeff K d c Q a f) ∧
      (∀ e f, c e = -c f → ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
        downBalanceCoeff K d c Q a e = -downBalanceCoeff K d c Q a f) := by rfl

/-- Characterization of `IsDownBalanced`. -/
@[simp, grind =] theorem isDownBalanced_iff {d : ℕ} {cQ : Set (Set (K.OrderedPrevCell d))}
    {c : K.RealizationCell d → (κ →₀ ℤ)} :
    IsDownBalanced K d cQ c ↔
      (∀ e f, c e = c f → ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
        downBalanceCoeff K d c Q a e = downBalanceCoeff K d c Q a f) ∧
      (∀ e f, c e = -c f → ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
        downBalanceCoeff K d c Q a e = -downBalanceCoeff K d c Q a f) := by rfl

/-- Zero-color consequence for `IsDownBalanced`: if `c e = 0`, then
`downBalanceCoeff K d c Q a e = 0` and the `+a` and `-a` incidence sums agree. -/
theorem IsDownBalanced.downBalanceCoeff_eq_zero_of_eq_zero {d : ℕ}
    {cQ : Set (Set (K.OrderedPrevCell d))} {c : K.RealizationCell d → (κ →₀ ℤ)}
    (hbal : IsDownBalanced K d cQ c) {e : K.RealizationCell d} (he : c e = 0)
    {Q : Set (K.OrderedPrevCell d)} (hQ : Q ∈ cQ) (a : κ →₀ ℤ) :
    downBalanceCoeff K d c Q a e = 0 ∧
      (∑ᶠ v ∈ {v ∈ Q | inducedDownColoring K d c v = a}, incSignPrev K d v e) =
        (∑ᶠ v ∈ {v ∈ Q | inducedDownColoring K d c v = -a}, incSignPrev K d v e) := by
  have hneg := hbal.2 e e (by rw [he, neg_zero]) Q hQ a
  have h0 : downBalanceCoeff K d c Q a e = 0 := by omega
  exact ⟨h0, sub_eq_zero.mp h0⟩

/-- Filtered upper color vector `[K̄_d^↑]_{a, P}`, obtained from `inducedUpColoring K d c` by
zeroing entries outside `P` or outside `{a, -a}`. -/
def filteredUpColoring (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ)) (a : κ →₀ ℤ)
    (P : Set (K.RealizationCell (d + 1))) (t : K.RealizationCell (d + 1)) : κ →₀ ℤ := by
  classical
  exact if t ∈ P ∧ (inducedUpColoring K d c t = a ∨ inducedUpColoring K d c t = -a) then
    inducedUpColoring K d c t else 0

/-- Evaluation of `filteredUpColoring` at a `(d + 1)`-cell `t`. -/
@[simp, grind =] theorem filteredUpColoring_apply (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (a : κ →₀ ℤ) (P : Set (K.RealizationCell (d + 1))) [DecidablePred (· ∈ P)]
    [DecidableEq (κ →₀ ℤ)] (t : K.RealizationCell (d + 1)) :
    filteredUpColoring K d c a P t =
      if t ∈ P ∧ (inducedUpColoring K d c t = a ∨ inducedUpColoring K d c t = -a) then
        inducedUpColoring K d c t else 0 := by
  unfold filteredUpColoring; split_ifs <;> rfl

/-- An integer-valued finitely supported color combination equals its own negation iff it is
zero. -/
theorem finsupp_int_eq_neg_self_iff {a : κ →₀ ℤ} : a = -a ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext k; have hk := DFunLike.congr_fun h k
  simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at hk ⊢; omega

/-- Indicator difference decomposition of `filteredUpColoring`, valid for all `a : κ →₀ ℤ`
including `a = 0`. -/
theorem filteredUpColoring_eq_sub (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ)) (a : κ →₀ ℤ)
    (P : Set (K.RealizationCell (d + 1))) [DecidablePred (· ∈ P)] [DecidableEq (κ →₀ ℤ)]
    (t : K.RealizationCell (d + 1)) :
    filteredUpColoring K d c a P t =
      (if t ∈ P ∧ inducedUpColoring K d c t = a then a else 0) -
        (if t ∈ P ∧ inducedUpColoring K d c t = -a then a else 0) := by
  rw [filteredUpColoring_apply]
  by_cases ht : t ∈ P
  · by_cases ha0 : a = 0
    · subst ha0; simp [ht]
    · have hane : a ≠ -a := fun h ↦ ha0 (finsupp_int_eq_neg_self_iff.mp h)
      by_cases h1 : inducedUpColoring K d c t = a
      · simp [ht, h1, hane]
      · by_cases h2 : inducedUpColoring K d c t = -a
        · simp [ht, h2, hane.symm]
        · simp [ht, h1, h2]
  · simp [ht]

/-- Filtered lower color vector `[K̄_d^↓]_{a, Q}`, obtained from `inducedDownColoring K d c` by
zeroing entries outside `Q` or outside `{a, -a}`. -/
def filteredDownColoring (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ)) (a : κ →₀ ℤ)
    (Q : Set (K.OrderedPrevCell d)) (v : K.OrderedPrevCell d) : κ →₀ ℤ := by
  classical
  exact if v ∈ Q ∧ (inducedDownColoring K d c v = a ∨ inducedDownColoring K d c v = -a) then
    inducedDownColoring K d c v else 0

/-- Evaluation of `filteredDownColoring` at a previous-degree cell `v`. -/
@[simp, grind =] theorem filteredDownColoring_apply (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (a : κ →₀ ℤ) (Q : Set (K.OrderedPrevCell d)) [DecidablePred (· ∈ Q)]
    [DecidableEq (κ →₀ ℤ)] (v : K.OrderedPrevCell d) :
    filteredDownColoring K d c a Q v =
      if v ∈ Q ∧ (inducedDownColoring K d c v = a ∨ inducedDownColoring K d c v = -a) then
        inducedDownColoring K d c v else 0 := by
  unfold filteredDownColoring; split_ifs <;> rfl

/-- Indicator difference decomposition of `filteredDownColoring`, valid for all `a : κ →₀ ℤ`. -/
theorem filteredDownColoring_eq_sub (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ)) (a : κ →₀ ℤ)
    (Q : Set (K.OrderedPrevCell d)) [DecidablePred (· ∈ Q)] [DecidableEq (κ →₀ ℤ)]
    (v : K.OrderedPrevCell d) :
    filteredDownColoring K d c a Q v =
      (if v ∈ Q ∧ inducedDownColoring K d c v = a then a else 0) -
        (if v ∈ Q ∧ inducedDownColoring K d c v = -a then a else 0) := by
  rw [filteredDownColoring_apply]
  by_cases hv : v ∈ Q
  · by_cases ha0 : a = 0
    · subst ha0; simp [hv]
    · have hane : a ≠ -a := fun h ↦ ha0 (finsupp_int_eq_neg_self_iff.mp h)
      by_cases h1 : inducedDownColoring K d c v = a
      · simp [hv, h1, hane]
      · by_cases h2 : inducedDownColoring K d c v = -a
        · simp [hv, h2, hane.symm]
        · simp [hv, h1, h2]
  · simp [hv]

section FilteredColorBoundaryIdentities

variable [Finite (TauCeti.SetLike.Face K)]

/-- Applying `colorBoundaryUp` to the filtered upper color vector `[K̄_d^↑]_{a, P}` yields
`upBalanceCoeff K d c P a e • a` at each `d`-cell `e`. -/
theorem colorBoundaryUp_filteredUpColoring (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (a : κ →₀ ℤ) (P : Set (K.RealizationCell (d + 1))) (e : K.RealizationCell d) :
    colorBoundaryUp K d (filteredUpColoring K d c a P) e =
      upBalanceCoeff K d c P a e • a := by
  classical
  let := Fintype.ofFinite (K.RealizationCell (d + 1))
  rw [colorBoundaryUp_apply, finsum_eq_sum_of_fintype, upBalanceCoeff_eq_sum, sub_smul,
    Finset.sum_smul, Finset.sum_smul, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [filteredUpColoring_eq_sub, smul_sub]; split_ifs <;> simp

/-- Applying `colorCoboundaryDown` to the filtered lower color vector `[K̄_d^↓]_{a, Q}` yields
`downBalanceCoeff K d c Q a e • a` at each `d`-cell `e`. -/
theorem colorCoboundaryDown_filteredDownColoring (d : ℕ) (c : K.RealizationCell d → (κ →₀ ℤ))
    (a : κ →₀ ℤ) (Q : Set (K.OrderedPrevCell d)) (e : K.RealizationCell d) :
    colorCoboundaryDown K d (filteredDownColoring K d c a Q) e =
      downBalanceCoeff K d c Q a e • a := by
  classical
  let := Fintype.ofFinite (K.OrderedPrevCell d)
  rw [colorCoboundaryDown_apply, finsum_eq_sum_of_fintype, downBalanceCoeff_eq_sum, sub_smul,
    Finset.sum_smul, Finset.sum_smul, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [filteredDownColoring_eq_sub, smul_sub]; split_ifs <;> simp

end FilteredColorBoundaryIdentities

end BalancedColoringsAndFilteredVectors

end Papers.arxiv_2204_08350
