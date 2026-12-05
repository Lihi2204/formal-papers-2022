module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SpectralGraph.LeastEigenvalueExt

/-!
# Generalized Line Graphs and Exceptional Graphs

This module formalizes generalized line graphs `generalizedLineGraph H a` (Cvetković–Rowlinson–
Simić) together with their line-graph specialization at zero petal multiplicities, the root-system
quadratic form identity establishing the `-2` least-eigenvalue lower bound, the definitions of
generalized line graphs `IsGeneralizedLineGraph` and exceptional graphs `IsExceptionalGraph`, and
the Petersen graph separation witness (`adjMinEigenvalue = -2` yet not a generalized line graph),
proved under standard Lean axioms.

## Main declarations

* **Generalized line graph construction and decidability**: `generalizedLineGraph`,
  `generalizedLineGraph_adj_inl_inl`, `generalizedLineGraph_adj_inr_inr`,
  `generalizedLineGraph_adj_inl_inr`, `generalizedLineGraph_adj_inr_inl`,
  `instDecidableRelGeneralizedLineGraphAdj`, `generalizedLineGraphZeroIsoLineGraph`,
  `generalizedLineGraphZeroIsoLineGraph_apply_inl`,
  `generalizedLineGraphZeroIsoLineGraph_symm_apply`.
* **Root-system quadratic form and `-2` spectral lower bound**:
  `dotProduct_generalizedLineGraph_adjMatrix_add_two`,
  `neg_two_le_adjMinEigenvalue_generalizedLineGraph`.
* **Generalized line graphs, exceptional graphs, and Petersen witness**: `IsGeneralizedLineGraph`,
  `isGeneralizedLineGraph_def`, `iso_isGeneralizedLineGraph_iff`,
  `isGeneralizedLineGraph_generalizedLineGraph`, `isGeneralizedLineGraph_lineGraph`,
  `IsGeneralizedLineGraph.neg_two_le_adjMinEigenvalue`, `IsExceptionalGraph`,
  `isExceptionalGraph_def`, `connected_petersenGraph`, `adjMinEigenvalue_petersenGraph`,
  `not_isGeneralizedLineGraph_petersenGraph`, `isExceptionalGraph_petersenGraph`.

## Source correspondence

Corresponds to Section 3 (, `main.tex:273-275`, citing `[CRS2010, Def. 1.2.3,
p. 154]`) of Domingos M. Cardoso, Inês Serôdio Costa, and Rui Duarte, *Sharp bounds on the least
eigenvalue of a graph determined from edge clique partitions* (`arXiv:2201.01224`):
* `main.tex:273-274` (generalized line graphs and line-graph specialization):
  `generalizedLineGraph`, `generalizedLineGraphZeroIsoLineGraph`, `IsGeneralizedLineGraph`,
  `isGeneralizedLineGraph_generalizedLineGraph`, `isGeneralizedLineGraph_lineGraph`.
* `main.tex:273-274` (`-2` lower bound on the least eigenvalue of generalized line graphs):
  `dotProduct_generalizedLineGraph_adjMatrix_add_two`,
  `neg_two_le_adjMinEigenvalue_generalizedLineGraph`,
  `IsGeneralizedLineGraph.neg_two_le_adjMinEigenvalue`.
* `main.tex:274` (exceptional graphs and the Petersen graph counterexample):
  `IsExceptionalGraph`, `isExceptionalGraph_def`, `connected_petersenGraph`,
  `adjMinEigenvalue_petersenGraph`, `not_isGeneralizedLineGraph_petersenGraph`,
  `isExceptionalGraph_petersenGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open SimpleGraph
open scoped Matrix

/-! ### 1. Generalized Line Graph Construction and Line-Graph Specialization -/

section Construction

/-- The *generalized line graph* `L(H; a)` of a simple graph `H` on vertex type `U` with
nonnegative integer petal multiplicities `a : U → ℕ`: its vertex type is the disjoint union of
`H.edgeSet` and the cocktail-party petal vertices `Σ u : U, Fin (a u) × Bool`, where:
- two edges in `H.edgeSet` are adjacent iff they are adjacent in `H.lineGraph`,
- two petal vertices `⟨u₁, (r₁, b₁)⟩` and `⟨u₂, (r₂, b₂)⟩` are adjacent iff `u₁ = u₂` and
  `r₁ ≠ r₂` (forming a cocktail-party graph `CP(a u)` at each `u`), and
- an edge `e : H.edgeSet` and a petal vertex `⟨u, _⟩` are adjacent iff `u ∈ (e : Sym2 U)`. -/
def generalizedLineGraph {U : Type*} (H : SimpleGraph U) (a : U → ℕ) :
    SimpleGraph (H.edgeSet ⊕ Σ u : U, Fin (a u) × Bool) where
  Adj
    | Sum.inl e₁, Sum.inl e₂ => H.lineGraph.Adj e₁ e₂
    | Sum.inr p₁, Sum.inr p₂ => p₁.1 = p₂.1 ∧ (p₁.2.1 : ℕ) ≠ (p₂.2.1 : ℕ)
    | Sum.inl e, Sum.inr p => p.1 ∈ (e : Sym2 U)
    | Sum.inr p, Sum.inl e => p.1 ∈ (e : Sym2 U)
  symm := ⟨fun x y ↦ by
    cases x <;> cases y
    · exact Adj.symm
    · exact id
    · exact id
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x ↦ by
    cases x
    · exact H.lineGraph.loopless.irrefl _
    · rintro ⟨_, hne⟩; exact hne rfl⟩

/-- Adjacency of two edge vertices in `generalizedLineGraph H a` reduces to `H.lineGraph`. -/
@[simp] theorem generalizedLineGraph_adj_inl_inl {U : Type*} {H : SimpleGraph U} {a : U → ℕ}
    {e₁ e₂ : H.edgeSet} :
    (generalizedLineGraph H a).Adj (Sum.inl e₁) (Sum.inl e₂) ↔ H.lineGraph.Adj e₁ e₂ := by rfl

/-- Adjacency of two petal vertices in `generalizedLineGraph H a` holds iff they share a base
vertex `u` and have distinct petal pair indices. -/
@[simp] theorem generalizedLineGraph_adj_inr_inr {U : Type*} {H : SimpleGraph U} {a : U → ℕ}
    {p₁ p₂ : Σ u : U, Fin (a u) × Bool} :
    (generalizedLineGraph H a).Adj (Sum.inr p₁) (Sum.inr p₂) ↔
      p₁.1 = p₂.1 ∧ (p₁.2.1 : ℕ) ≠ (p₂.2.1 : ℕ) := by rfl

/-- Adjacency between an edge vertex and a petal vertex in `generalizedLineGraph H a`. -/
@[simp] theorem generalizedLineGraph_adj_inl_inr {U : Type*} {H : SimpleGraph U} {a : U → ℕ}
    {e : H.edgeSet} {p : Σ u : U, Fin (a u) × Bool} :
    (generalizedLineGraph H a).Adj (Sum.inl e) (Sum.inr p) ↔ p.1 ∈ (e : Sym2 U) := by rfl

/-- Adjacency between a petal vertex and an edge vertex in `generalizedLineGraph H a`. -/
@[simp] theorem generalizedLineGraph_adj_inr_inl {U : Type*} {H : SimpleGraph U} {a : U → ℕ}
    {p : Σ u : U, Fin (a u) × Bool} {e : H.edgeSet} :
    (generalizedLineGraph H a).Adj (Sum.inr p) (Sum.inl e) ↔ p.1 ∈ (e : Sym2 U) := by rfl

/-- Decidability of adjacency in `generalizedLineGraph H a` on a finite decidable vertex type. -/
instance instDecidableRelGeneralizedLineGraphAdj {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (a : U → ℕ) : DecidableRel (generalizedLineGraph H a).Adj
  | Sum.inl e₁, Sum.inl e₂ =>
    decidable_of_iff (e₁ ≠ e₂ ∧ ∃ u : U, u ∈ (e₁ : Sym2 U) ∧ u ∈ (e₂ : Sym2 U))
      (generalizedLineGraph_adj_inl_inl.trans H.lineGraph_adj_iff_exists).symm
  | Sum.inr p₁, Sum.inr p₂ =>
    decidable_of_iff (p₁.1 = p₂.1 ∧ (p₁.2.1 : ℕ) ≠ (p₂.2.1 : ℕ))
      generalizedLineGraph_adj_inr_inr.symm
  | Sum.inl e, Sum.inr p =>
    decidable_of_iff (p.1 ∈ (e : Sym2 U)) generalizedLineGraph_adj_inl_inr.symm
  | Sum.inr p, Sum.inl e =>
    decidable_of_iff (p.1 ∈ (e : Sym2 U)) generalizedLineGraph_adj_inr_inl.symm

/-- When all petal multiplicities are `0`, `generalizedLineGraph H 0` is canonically isomorphic to
`H.lineGraph`. -/
def generalizedLineGraphZeroIsoLineGraph {U : Type*} (H : SimpleGraph U) :
    generalizedLineGraph H 0 ≃g H.lineGraph where
  toFun
    | Sum.inl e => e
    | Sum.inr ⟨_, (r, _)⟩ => Fin.elim0 r
  invFun e := Sum.inl e
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, (r, _)⟩ => Fin.elim0 r
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with e₁ | ⟨_, ⟨r, _⟩⟩
    · rcases y with e₂ | ⟨_, ⟨r, _⟩⟩
      · exact Iff.rfl
      · exact Fin.elim0 r
    · exact Fin.elim0 r

/-- Evaluation of `generalizedLineGraphZeroIsoLineGraph H` on an edge vertex `Sum.inl e`. -/
@[simp] theorem generalizedLineGraphZeroIsoLineGraph_apply_inl {U : Type*} (H : SimpleGraph U)
    (e : H.edgeSet) : generalizedLineGraphZeroIsoLineGraph H (Sum.inl e) = e := by rfl

/-- Evaluation of `(generalizedLineGraphZeroIsoLineGraph H).symm` on `e : H.edgeSet`. -/
@[simp] theorem generalizedLineGraphZeroIsoLineGraph_symm_apply {U : Type*} (H : SimpleGraph U)
    (e : H.edgeSet) : (generalizedLineGraphZeroIsoLineGraph H).symm e = Sum.inl e := by rfl

end Construction

/-! ### 2. Root-System Quadratic Form and `-2` Spectral Lower Bound -/

section SpectralLowerBound

private def generalizedLineGraphRootMatrix {U : Type*} [DecidableEq U] (H : SimpleGraph U)
    (a : U → ℕ) :
    Matrix (U ⊕ Σ u : U, Fin (a u)) (H.edgeSet ⊕ Σ u : U, Fin (a u) × Bool) ℝ
  | Sum.inl u, Sum.inl e => if u ∈ (e : Sym2 U) then 1 else 0
  | Sum.inl u, Sum.inr p => if p.1 = u then 1 else 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr q, Sum.inr p =>
      if q = ⟨p.1, p.2.1⟩ then (if p.2.2 then 1 else -1) else 0

private lemma generalizedLineGraphRootMatrix_transpose_mul_self {U : Type*} [Fintype U]
    [DecidableEq U] (H : SimpleGraph U) (a : U → ℕ) :
    (generalizedLineGraphRootMatrix H a)ᵀ * generalizedLineGraphRootMatrix H a =
      (generalizedLineGraph H a).adjMatrix ℝ +
        (2 : ℕ) • (1 : Matrix (H.edgeSet ⊕ Σ u : U, Fin (a u) × Bool)
          (H.edgeSet ⊕ Σ u : U, Fin (a u) × Bool) ℝ) := by
  classical
  ext w₁ w₂
  rcases w₁ with e₁ | ⟨u₁, ⟨r₁, b₁⟩⟩ <;> rcases w₂ with e₂ | ⟨u₂, ⟨r₂, b₂⟩⟩
  · have hB := congrArg (fun M ↦ M e₁ e₂) (H.incMatrix_edgeSet_transpose_mul_self (R := ℝ))
    have hEq :
        ((generalizedLineGraphRootMatrix H a)ᵀ * generalizedLineGraphRootMatrix H a)
            (Sum.inl e₁) (Sum.inl e₂) =
          (((H.incMatrix ℝ).submatrix id (Subtype.val : H.edgeSet → Sym2 U))ᵀ *
            (H.incMatrix ℝ).submatrix id (Subtype.val : H.edgeSet → Sym2 U)) e₁ e₂ := by
      simp only [generalizedLineGraphRootMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, add_zero, Matrix.submatrix_apply,
        id_eq, incMatrix_apply']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmem1 : (e₁ : Sym2 U) ∈ H.incidenceSet u ↔ u ∈ (e₁ : Sym2 U) := by
        simp [incidenceSet, e₁.2]
      have hmem2 : (e₂ : Sym2 U) ∈ H.incidenceSet u ↔ u ∈ (e₂ : Sym2 U) := by
        simp [incidenceSet, e₂.2]
      simp [hmem1, hmem2]
    rw [hEq, hB]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, adjMatrix_apply,
      generalizedLineGraph_adj_inl_inl, Sum.inl.injEq]
  · simp only [generalizedLineGraphRootMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_zero, adjMatrix_apply,
      generalizedLineGraph_adj_inl_inr]
    rw [Finset.sum_eq_single_of_mem u₂ (Finset.mem_univ u₂) fun u _ hne ↦ by simp [Ne.symm hne]]
    simp
  · simp only [generalizedLineGraphRootMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, add_zero, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_zero, adjMatrix_apply,
      generalizedLineGraph_adj_inr_inl]
    rw [Finset.sum_eq_single_of_mem u₁ (Finset.mem_univ u₁) fun u _ hne ↦ by simp [Ne.symm hne]]
    simp
  · simp only [generalizedLineGraphRootMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      adjMatrix_apply, generalizedLineGraph_adj_inr_inr, Sum.inr.injEq]
    have hsum1 :
        (∑ u : U, (if u₁ = u then (1 : ℝ) else 0) * (if u₂ = u then 1 else 0)) =
          if u₁ = u₂ then 1 else 0 := by
      rw [Finset.sum_eq_single_of_mem u₁ (Finset.mem_univ u₁) fun u _ hne ↦ by simp [Ne.symm hne]]
      simp [eq_comm]
    have hsum2 :
        (∑ q : Σ u : U, Fin (a u),
            (if q = ⟨u₁, r₁⟩ then (if b₁ then (1 : ℝ) else -1) else 0) *
              (if q = ⟨u₂, r₂⟩ then (if b₂ then 1 else -1) else 0)) =
          if (⟨u₁, r₁⟩ : Σ u : U, Fin (a u)) = ⟨u₂, r₂⟩ then
            (if b₁ then (1 : ℝ) else -1) * (if b₂ then 1 else -1) else 0 := by
      rw [Finset.sum_eq_single_of_mem ⟨u₁, r₁⟩ (Finset.mem_univ _) fun q _ hne ↦ by simp [hne]]
      by_cases hq : (⟨u₁, r₁⟩ : Σ u : U, Fin (a u)) = ⟨u₂, r₂⟩ <;> simp [hq]
    rw [hsum1, hsum2]
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hr : r₁ = r₂
      · subst hr; cases b₁ <;> cases b₂ <;> simp <;> norm_num
      · have hrval : (r₁ : ℕ) ≠ (r₂ : ℕ) := Fin.val_ne_of_ne hr
        have hsigma : (⟨u₁, r₁⟩ : Σ u : U, Fin (a u)) ≠ ⟨u₁, r₂⟩ := fun hEq ↦
          hr (Sigma.mk.inj_iff.mp hEq).2.eq
        have hp : (⟨u₁, (r₁, b₁)⟩ : Σ u : U, Fin (a u) × Bool) ≠ ⟨u₁, (r₂, b₂)⟩ := fun hEq ↦
          hr (congrArg Prod.fst (Sigma.mk.inj_iff.mp hEq).2.eq)
        simp [hrval, hsigma, hp]
    · have hsigma : (⟨u₁, r₁⟩ : Σ u : U, Fin (a u)) ≠ ⟨u₂, r₂⟩ := fun hEq ↦
        hu (Sigma.mk.inj_iff.mp hEq).1
      have hp : (⟨u₁, (r₁, b₁)⟩ : Σ u : U, Fin (a u) × Bool) ≠ ⟨u₂, (r₂, b₂)⟩ := fun hEq ↦
        hu (Sigma.mk.inj_iff.mp hEq).1
      simp [hu, hsigma, hp]

/-- **Root-system quadratic form identity for generalized line graphs**: for any finite simple
graph `H`, petal multiplicity function `a : U → ℕ`, and real vector `X`, shifting
`X ⬝ᵥ ((generalizedLineGraph H a).adjMatrix ℝ *ᵥ X)` by `2 * (X ⬝ᵥ X)` equals a sum of squares
over base vertices `u : U` and cocktail-party petal pairs `r : Fin (a u)`. -/
theorem dotProduct_generalizedLineGraph_adjMatrix_add_two {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (a : U → ℕ)
    (X : (H.edgeSet ⊕ Σ u : U, Fin (a u) × Bool) → ℝ) :
    X ⬝ᵥ ((generalizedLineGraph H a).adjMatrix ℝ *ᵥ X) + 2 * (X ⬝ᵥ X) =
      (∑ u : U, ((∑ e : H.edgeSet, if u ∈ (e : Sym2 U) then X (Sum.inl e) else 0) +
          ∑ r : Fin (a u), (X (Sum.inr ⟨u, (r, true)⟩) + X (Sum.inr ⟨u, (r, false)⟩))) ^ 2) +
        ∑ u : U, ∑ r : Fin (a u),
          (X (Sum.inr ⟨u, (r, true)⟩) - X (Sum.inr ⟨u, (r, false)⟩)) ^ 2 := by
  let R := generalizedLineGraphRootMatrix H a
  have hgram : X ⬝ᵥ ((generalizedLineGraph H a).adjMatrix ℝ *ᵥ X) + 2 * (X ⬝ᵥ X) =
      (R *ᵥ X) ⬝ᵥ (R *ᵥ X) := by
    have h1 : (R *ᵥ X) ⬝ᵥ (R *ᵥ X) = X ⬝ᵥ ((Rᵀ * R) *ᵥ X) := by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, generalizedLineGraphRootMatrix_transpose_mul_self, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have hRX_inl (u : U) : (R *ᵥ X) (Sum.inl u) =
      (∑ e : H.edgeSet, if u ∈ (e : Sym2 U) then X (Sum.inl e) else 0) +
        ∑ r : Fin (a u), (X (Sum.inr ⟨u, (r, true)⟩) + X (Sum.inr ⟨u, (r, false)⟩)) := by
    simp only [R, generalizedLineGraphRootMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul]
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun _ _ hne ↦ by
      simp [hne]]
    simp only [↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hRX_inr (u : U) (r : Fin (a u)) : (R *ᵥ X) (Sum.inr ⟨u, r⟩) =
      X (Sum.inr ⟨u, (r, true)⟩) - X (Sum.inr ⟨u, (r, false)⟩) := by
    simp only [R, generalizedLineGraphRootMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
      · simp only [↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; ring
      · intro r' _ hne
        have hq : (⟨u, r⟩ : Σ v : U, Fin (a v)) ≠ ⟨u, r'⟩ := fun hEq ↦
          hne (Sigma.mk.inj_iff.mp hEq.symm).2.eq
        simp [hq]
    · intro u' _ hne
      refine Fintype.sum_eq_zero _ fun rb ↦ ?_
      have hq : (⟨u, r⟩ : Σ v : U, Fin (a v)) ≠ ⟨u', rb.1⟩ := fun hEq ↦
        hne (Sigma.mk.inj_iff.mp hEq).1.symm
      simp [hq]
  rw [hgram]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, ← sq, hRX_inl, hRX_inr]

/-- The adjacency least eigenvalue of any finite generalized line graph `generalizedLineGraph H a`
is at least `-2`. -/
theorem neg_two_le_adjMinEigenvalue_generalizedLineGraph {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (a : U → ℕ) :
    -2 ≤ (generalizedLineGraph H a).adjMinEigenvalue := by
  rcases isEmpty_or_nonempty (H.edgeSet ⊕ Σ u : U, Fin (a u) × Bool) with hEmpty | hNonempty
  · rw [adjMinEigenvalue_isEmpty]; norm_num
  · refine (generalizedLineGraph H a).le_adjMinEigenvalue_of_forall_dotProduct_le fun X ↦ ?_
    have hnn1 : 0 ≤ ∑ u : U,
        ((∑ e : H.edgeSet, if u ∈ (e : Sym2 U) then X (Sum.inl e) else 0) +
          ∑ r : Fin (a u),
            (X (Sum.inr ⟨u, (r, true)⟩) + X (Sum.inr ⟨u, (r, false)⟩))) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ u : U, ∑ r : Fin (a u),
        (X (Sum.inr ⟨u, (r, true)⟩) - X (Sum.inr ⟨u, (r, false)⟩)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [dotProduct_generalizedLineGraph_adjMatrix_add_two H a X]

end SpectralLowerBound

/-! ### 3. Generalized Line Graph Predicate and Exceptional Graphs -/

section ExceptionalGraphs

/-- A simple graph `G` is a *generalized line graph* if it is isomorphic to
`generalizedLineGraph H a` for some finite base graph `H : SimpleGraph (Fin k)` and petal
multiplicity function `a : Fin k → ℕ`. -/
def IsGeneralizedLineGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (a : Fin k → ℕ),
    Nonempty (G ≃g generalizedLineGraph H a)

/-- Definitional characterization of `IsGeneralizedLineGraph`. -/
theorem isGeneralizedLineGraph_def {V : Type*} (G : SimpleGraph V) :
    IsGeneralizedLineGraph G ↔
      ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (a : Fin k → ℕ),
        Nonempty (G ≃g generalizedLineGraph H a) := by rfl

/-- Isomorphism invariance of `IsGeneralizedLineGraph`. -/
theorem iso_isGeneralizedLineGraph_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : IsGeneralizedLineGraph G ↔ IsGeneralizedLineGraph G' := by
  rw [isGeneralizedLineGraph_def, isGeneralizedLineGraph_def]
  exact ⟨fun ⟨k, H, a, ⟨φ⟩⟩ ↦ ⟨k, H, a, ⟨e.symm.trans φ⟩⟩,
    fun ⟨k, H, a, ⟨φ⟩⟩ ↦ ⟨k, H, a, ⟨e.trans φ⟩⟩⟩

private def generalizedLineGraphIsoOfIso {U₁ U₂ : Type*} {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} (φ : H₁ ≃g H₂) (a : U₁ → ℕ) :
    generalizedLineGraph H₁ a ≃g generalizedLineGraph H₂ (a ∘ φ.symm) :=
  let eEdge : H₁.edgeSet ≃ H₂.edgeSet :=
    { toFun e := ⟨Sym2.map φ e.1, by
        obtain ⟨x, hx⟩ := e
        induction x using Sym2.ind with | _ u v =>
        exact H₂.mem_edgeSet.mpr (φ.map_rel_iff.mpr (H₁.mem_edgeSet.mp hx))⟩
      invFun e' := ⟨Sym2.map φ.symm e'.1, by
        obtain ⟨x, hx⟩ := e'
        induction x using Sym2.ind with | _ u v =>
        exact H₁.mem_edgeSet.mpr (φ.symm.map_rel_iff.mpr (H₂.mem_edgeSet.mp hx))⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
  let ePetal :
      (Σ u : U₁, Fin (a u) × Bool) ≃ (Σ u' : U₂, Fin ((a ∘ φ.symm) u') × Bool) :=
    φ.toEquiv.sigmaCongr fun _ ↦ (finCongr (by simp)).prodCongr (Equiv.refl Bool)
  { toEquiv := eEdge.sumCongr ePetal
    map_rel_iff' := by
      have hfst (u : U₁) (r : Fin (a u)) (b : Bool) : (ePetal ⟨u, (r, b)⟩).1 = φ u := rfl
      have hsnd (u : U₁) (r : Fin (a u)) (b : Bool) :
          ((ePetal ⟨u, (r, b)⟩).2.1 : ℕ) = (r : ℕ) := rfl
      rintro (⟨e₁, he₁⟩ | ⟨u₁, ⟨r₁, b₁⟩⟩) (⟨e₂, he₂⟩ | ⟨u₂, ⟨r₂, b₂⟩⟩)
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, generalizedLineGraph_adj_inl_inl,
          lineGraph_adj_iff_exists, ne_eq, eEdge.injective.eq_iff]
        refine ⟨fun ⟨hne, w, hw₁, hw₂⟩ ↦ ⟨hne, φ.symm w, ?_, ?_⟩,
          fun ⟨hne, u, hu₁, hu₂⟩ ↦ ⟨hne, φ u, ?_, ?_⟩⟩
        · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
          dsimp only [eEdge] at hw₁; rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> simp
        · induction e₂ using Sym2.ind with | _ x₂ y₂ =>
          dsimp only [eEdge] at hw₂; rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> simp
        · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
          dsimp only [eEdge]; rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;> simp
        · induction e₂ using Sym2.ind with | _ x₂ y₂ =>
          dsimp only [eEdge]; rcases Sym2.mem_iff.mp hu₂ with rfl | rfl <;> simp
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          generalizedLineGraph_adj_inl_inr, hfst]
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        dsimp only [eEdge]; simp [Sym2.mem_iff, φ.injective.eq_iff]
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          generalizedLineGraph_adj_inr_inl, hfst]
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        dsimp only [eEdge]; simp [Sym2.mem_iff, φ.injective.eq_iff]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr,
          generalizedLineGraph_adj_inr_inr, hfst, hsnd, φ.injective.eq_iff] }

/-- Every generalized line graph `generalizedLineGraph H a` on a finite base vertex type `U`
satisfies `IsGeneralizedLineGraph`. -/
theorem isGeneralizedLineGraph_generalizedLineGraph {U : Type*} [Finite U]
    (H : SimpleGraph U) (a : U → ℕ) :
    IsGeneralizedLineGraph (generalizedLineGraph H a) := by
  cases nonempty_fintype U
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let H' : SimpleGraph (Fin (Fintype.card U)) := SimpleGraph.comap eU.symm H
  let φ : H ≃g H' :=
    { toEquiv := eU
      map_rel_iff' := by intro x y; simp [H', eU.symm_apply_apply] }
  exact ⟨Fintype.card U, H', a ∘ φ.symm, ⟨generalizedLineGraphIsoOfIso φ a⟩⟩

/-- Every line graph `H.lineGraph` of a finite simple graph `H` is a generalized line graph. -/
theorem isGeneralizedLineGraph_lineGraph {U : Type*} [Finite U] (H : SimpleGraph U) :
    IsGeneralizedLineGraph H.lineGraph :=
  (iso_isGeneralizedLineGraph_iff (generalizedLineGraphZeroIsoLineGraph H)).mp
    (isGeneralizedLineGraph_generalizedLineGraph H 0)

/-- Every finite generalized line graph has adjacency least eigenvalue at least `-2`. -/
theorem IsGeneralizedLineGraph.neg_two_le_adjMinEigenvalue {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsGeneralizedLineGraph G) :
    -2 ≤ G.adjMinEigenvalue := by
  classical
  obtain ⟨k, H, a, ⟨φ⟩⟩ := hG
  rw [φ.adjMinEigenvalue_eq]
  exact neg_two_le_adjMinEigenvalue_generalizedLineGraph H a

/-- A finite simple graph `G` is an *exceptional graph* if `G` is connected, has adjacency least
eigenvalue at least `-2`, and is not a generalized line graph. -/
def IsExceptionalGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ -2 ≤ G.adjMinEigenvalue ∧ ¬ IsGeneralizedLineGraph G

/-- Definitional characterization of `IsExceptionalGraph`. -/
theorem isExceptionalGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsExceptionalGraph G ↔
      G.Connected ∧ -2 ≤ G.adjMinEigenvalue ∧ ¬ IsGeneralizedLineGraph G := by rfl

end ExceptionalGraphs

/-! ### 4. Petersen Graph Separation Witness (`main.tex:274`) -/

section PetersenGraph

private def petersenNegTwoEigvec : Fin 5 × Bool → ℝ
  | (0, false) => 1
  | (1, false) => -1
  | (2, false) => 0
  | (3, false) => 1
  | (4, false) => -1
  | (0, true) => 0
  | (1, true) => 1
  | (2, true) => 0
  | (3, true) => -1
  | (4, true) => 0

private lemma petersenNegTwoEigvec_ne_zero : petersenNegTwoEigvec ≠ 0 := by
  intro h
  have h0 : petersenNegTwoEigvec (0, false) = 0 := congrFun h (0, false)
  norm_num [petersenNegTwoEigvec] at h0

private lemma petersenNegTwoEigvec_mulVec :
    petersenGraph.adjMatrix ℝ *ᵥ petersenNegTwoEigvec = (-2 : ℝ) • petersenNegTwoEigvec := by
  ext ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_five,
      Fintype.sum_bool, adjMatrix_apply, petersenGraph_adj, petersenNegTwoEigvec,
      Pi.smul_apply, smul_eq_mul] <;>
    norm_num

private lemma petersenGraph_colSum (y : Fin 5 × Bool) :
    ∑ x : Fin 5 × Bool, petersenGraph.adjMatrix ℝ x y = 3 := by
  rcases y with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fintype.sum_bool, adjMatrix_apply,
      petersenGraph_adj] <;>
    norm_num

private lemma sum_adjMatrix_mulVec_petersenGraph (v : Fin 5 × Bool → ℝ) :
    ∑ x : Fin 5 × Bool, (petersenGraph.adjMatrix ℝ *ᵥ v) x = 3 * ∑ y : Fin 5 × Bool, v y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, petersenGraph_colSum y, mul_comm]

private lemma petersenGraph_mulVec_false (w : Fin 5 × Bool → ℝ) (i : Fin 5) :
    (petersenGraph.adjMatrix ℝ *ᵥ w) (i, false) =
      w (i + 1, false) + w (i + 4, false) + w (i, true) := by
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_five,
      Fintype.sum_bool, adjMatrix_apply, petersenGraph_adj] <;>
    norm_num <;>
    ring

private lemma petersenGraph_mulVec_true (w : Fin 5 × Bool → ℝ) (i : Fin 5) :
    (petersenGraph.adjMatrix ℝ *ᵥ w) (i, true) =
      w (i + 2, true) + w (i + 3, true) + w (i, false) := by
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_five,
      Fintype.sum_bool, adjMatrix_apply, petersenGraph_adj] <;>
    norm_num <;>
    ring

private lemma petersenGraph_sq_add_sub_two_mulVec (v : Fin 5 × Bool → ℝ) (x : Fin 5 × Bool) :
    (petersenGraph.adjMatrix ℝ *ᵥ (petersenGraph.adjMatrix ℝ *ᵥ v)) x +
        (petersenGraph.adjMatrix ℝ *ᵥ v) x - 2 * v x =
      ∑ y : Fin 5 × Bool, v y := by
  rcases x with ⟨i, b⟩
  have hsum (w : Fin 5 → ℝ) :
      w i + w (i + 1) + w (i + 2) + w (i + 3) + w (i + 4) = ∑ k : Fin 5, w k := by
    rw [← Fintype.sum_equiv (Equiv.addLeft i) (fun k ↦ w (i + k)) w (fun _ ↦ rfl),
      Fin.sum_univ_five]
    simp
  have hF := hsum (fun k ↦ v (k, false))
  have hT := hsum (fun k ↦ v (k, true))
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  cases b
  · rw [petersenGraph_mulVec_false, petersenGraph_mulVec_false, petersenGraph_mulVec_false,
      petersenGraph_mulVec_true, petersenGraph_mulVec_false]
    simp only [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl, show (1 : Fin 5) + 4 = 0 from rfl,
      show (4 : Fin 5) + 1 = 0 from rfl, show (4 : Fin 5) + 4 = 3 from rfl, add_zero]
    linarith
  · rw [petersenGraph_mulVec_true, petersenGraph_mulVec_true, petersenGraph_mulVec_true,
      petersenGraph_mulVec_false, petersenGraph_mulVec_true]
    simp only [add_assoc, show (2 : Fin 5) + 2 = 4 from rfl, show (2 : Fin 5) + 3 = 0 from rfl,
      show (3 : Fin 5) + 2 = 0 from rfl, show (3 : Fin 5) + 3 = 1 from rfl, add_zero]
    linarith

/-- The Petersen graph `SimpleGraph.petersenGraph` is connected. -/
theorem connected_petersenGraph : petersenGraph.Connected := by
  refine Connected.mk fun x y ↦ ?_
  have houter : ∀ i : Fin 5, petersenGraph.Reachable (0, false) (i, false) := fun i ↦ by
    have h01 : petersenGraph.Adj (0, false) (1, false) := by decide
    have h12 : petersenGraph.Adj (1, false) (2, false) := by decide
    have h23 : petersenGraph.Adj (2, false) (3, false) := by decide
    have h34 : petersenGraph.Adj (3, false) (4, false) := by decide
    fin_cases i
    · exact Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  have hr : ∀ z : Fin 5 × Bool, petersenGraph.Reachable (0, false) z := fun ⟨i, b⟩ ↦ by
    cases b
    · exact houter i
    · exact (houter i).trans (show petersenGraph.Adj (i, false) (i, true) by simp).reachable
  exact (hr x).symm.trans (hr y)

/-- The adjacency least eigenvalue of the Petersen graph is `-2` (`main.tex:274`). -/
theorem adjMinEigenvalue_petersenGraph : petersenGraph.adjMinEigenvalue = -2 := by
  refine le_antisymm
    (petersenGraph.adjMinEigenvalue_le_of_mulVec_eq_smul
      petersenNegTwoEigvec_ne_zero petersenNegTwoEigvec_mulVec) ?_
  obtain ⟨v, hv1, heig⟩ := petersenGraph.exists_unit_eigenvector_adjMinEigenvalue
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1
  set μ : ℝ := petersenGraph.adjMinEigenvalue
  set S : ℝ := ∑ y : Fin 5 × Bool, v y
  have hsum : (μ - 3) * S = 0 := by
    have h1 : ∑ x : Fin 5 × Bool, (petersenGraph.adjMatrix ℝ *ᵥ v) x = μ * S := by
      simp only [heig, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, S]
    linarith [sum_adjMatrix_mulVec_petersenGraph v]
  have hquad (x : Fin 5 × Bool) : (μ ^ 2 + μ - 2) * v x = S := by
    have h1 : (petersenGraph.adjMatrix ℝ *ᵥ (petersenGraph.adjMatrix ℝ *ᵥ v)) x = μ ^ 2 * v x := by
      rw [heig, Matrix.mulVec_smul, heig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : (petersenGraph.adjMatrix ℝ *ᵥ v) x = μ * v x := by
      rw [heig, Pi.smul_apply, smul_eq_mul]
    linarith [petersenGraph_sq_add_sub_two_mulVec v x]
  by_cases hS : S = 0
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv0
    have hpoly : (μ + 2) * (μ - 1) = 0 := by
      have hx0 : (μ ^ 2 + μ - 2) * v x = 0 := hS ▸ hquad x
      have hfac : μ ^ 2 + μ - 2 = 0 := (mul_eq_zero.mp hx0).resolve_right hx
      linarith
    rcases mul_eq_zero.mp hpoly with h2 | h1
    · linarith
    · linarith
  · have hμ3 : μ = 3 := by
      have := (mul_eq_zero.mp hsum).resolve_right hS
      linarith
    linarith

private lemma petersenGraph_no_false_twins :
    ¬ ∃ x y : Fin 5 × Bool, x ≠ y ∧ ∀ z : Fin 5 × Bool,
      petersenGraph.Adj x z ↔ petersenGraph.Adj y z := by
  decide

/-- The Petersen graph is not a generalized line graph (`main.tex:274`). -/
theorem not_isGeneralizedLineGraph_petersenGraph :
    ¬ IsGeneralizedLineGraph petersenGraph := by
  rintro ⟨k, H, a, ⟨φ⟩⟩
  have ha0 : ∀ u : Fin k, a u = 0 := by
    intro u
    by_contra hne
    have hpos : 0 < a u := Nat.pos_of_ne_zero hne
    let pT : H.edgeSet ⊕ Σ u : Fin k, Fin (a u) × Bool := Sum.inr ⟨u, (⟨0, hpos⟩, true)⟩
    let pF : H.edgeSet ⊕ Σ u : Fin k, Fin (a u) × Bool := Sum.inr ⟨u, (⟨0, hpos⟩, false)⟩
    have hp_ne : pT ≠ pF := by
      intro hEq
      have h2 := congrArg Prod.snd (Sigma.mk.inj_iff.mp (Sum.inr.inj hEq)).2.eq
      simp at h2
    have hp_twin : ∀ z, (generalizedLineGraph H a).Adj pT z ↔
        (generalizedLineGraph H a).Adj pF z := by
      rintro (e | ⟨u', ⟨r', b'⟩⟩)
      · simp [pT, pF]
      · simp [pT, pF]
    refine petersenGraph_no_false_twins ⟨φ.symm pT, φ.symm pF, φ.symm.injective.ne hp_ne, ?_⟩
    intro w
    rw [← φ.map_rel_iff, ← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hp_twin (φ w)
  have toEdge : ∀ x : Fin 5 × Bool,
      ∃ e : H.edgeSet, φ x = Sum.inl e := fun x ↦ by
    cases hfx : φ x with
    | inl e => exact ⟨e, rfl⟩
    | inr p => exact Fin.elim0 (by simpa [ha0 p.1] using p.2.1)
  obtain ⟨e₀, he₀⟩ := toEdge (0, false)
  obtain ⟨e₁, he₁⟩ := toEdge (1, false)
  obtain ⟨e₂, he₂⟩ := toEdge (4, false)
  obtain ⟨e₃, he₃⟩ := toEdge (0, true)
  have h12 : e₁ ≠ e₂ := fun h ↦ by
    have : φ (1, false) = φ (4, false) := he₁.trans (congrArg Sum.inl h |>.trans he₂.symm)
    exact absurd (φ.injective this) (by decide)
  have h13 : e₁ ≠ e₃ := fun h ↦ by
    have : φ (1, false) = φ (0, true) := he₁.trans (congrArg Sum.inl h |>.trans he₃.symm)
    exact absurd (φ.injective this) (by decide)
  have h23 : e₂ ≠ e₃ := fun h ↦ by
    have : φ (4, false) = φ (0, true) := he₂.trans (congrArg Sum.inl h |>.trans he₃.symm)
    exact absurd (φ.injective this) (by decide)
  have hadj₁ : H.lineGraph.Adj e₀ e₁ := by
    have h := φ.map_rel_iff.mpr (by decide : petersenGraph.Adj (0, false) (1, false))
    rwa [he₀, he₁, generalizedLineGraph_adj_inl_inl] at h
  have hadj₂ : H.lineGraph.Adj e₀ e₂ := by
    have h := φ.map_rel_iff.mpr (by decide : petersenGraph.Adj (0, false) (4, false))
    rwa [he₀, he₂, generalizedLineGraph_adj_inl_inl] at h
  have hadj₃ : H.lineGraph.Adj e₀ e₃ := by
    have h := φ.map_rel_iff.mpr (by decide : petersenGraph.Adj (0, false) (0, true))
    rwa [he₀, he₃, generalizedLineGraph_adj_inl_inl] at h
  have hn₁₂ : ¬ H.lineGraph.Adj e₁ e₂ := by
    intro h
    have h' : (generalizedLineGraph H a).Adj (φ (1, false)) (φ (4, false)) := by
      rwa [he₁, he₂, generalizedLineGraph_adj_inl_inl]
    exact (by decide : ¬ petersenGraph.Adj (1, false) (4, false)) (φ.map_rel_iff.mp h')
  have hn₁₃ : ¬ H.lineGraph.Adj e₁ e₃ := by
    intro h
    have h' : (generalizedLineGraph H a).Adj (φ (1, false)) (φ (0, true)) := by
      rwa [he₁, he₃, generalizedLineGraph_adj_inl_inl]
    exact (by decide : ¬ petersenGraph.Adj (1, false) (0, true)) (φ.map_rel_iff.mp h')
  have hn₂₃ : ¬ H.lineGraph.Adj e₂ e₃ := by
    intro h
    have h' : (generalizedLineGraph H a).Adj (φ (4, false)) (φ (0, true)) := by
      rwa [he₂, he₃, generalizedLineGraph_adj_inl_inl]
    exact (by decide : ¬ petersenGraph.Adj (4, false) (0, true)) (φ.map_rel_iff.mp h')
  obtain ⟨⟨u₀, v₀⟩, he₀_mem⟩ := e₀
  have hsplit : ∀ {e : H.edgeSet}, H.lineGraph.Adj ⟨s(u₀, v₀), he₀_mem⟩ e →
      u₀ ∈ (e : Sym2 (Fin k)) ∨ v₀ ∈ (e : Sym2 (Fin k)) := fun {e} hadj ↦ by
    obtain ⟨_, w, hw₀, hwe⟩ := H.lineGraph_adj_iff_exists.mp hadj
    rcases Sym2.mem_iff.mp hw₀ with rfl | rfl
    · exact Or.inl hwe
    · exact Or.inr hwe
  rcases hsplit hadj₁ with h1u | h1v <;> rcases hsplit hadj₂ with h2u | h2v <;>
    rcases hsplit hadj₃ with h3u | h3v
  · exact hn₁₂ (H.lineGraph_adj_iff_exists.mpr ⟨h12, u₀, h1u, h2u⟩)
  · exact hn₁₂ (H.lineGraph_adj_iff_exists.mpr ⟨h12, u₀, h1u, h2u⟩)
  · exact hn₁₃ (H.lineGraph_adj_iff_exists.mpr ⟨h13, u₀, h1u, h3u⟩)
  · exact hn₂₃ (H.lineGraph_adj_iff_exists.mpr ⟨h23, v₀, h2v, h3v⟩)
  · exact hn₂₃ (H.lineGraph_adj_iff_exists.mpr ⟨h23, u₀, h2u, h3u⟩)
  · exact hn₁₃ (H.lineGraph_adj_iff_exists.mpr ⟨h13, v₀, h1v, h3v⟩)
  · exact hn₁₂ (H.lineGraph_adj_iff_exists.mpr ⟨h12, v₀, h1v, h2v⟩)
  · exact hn₁₂ (H.lineGraph_adj_iff_exists.mpr ⟨h12, v₀, h1v, h2v⟩)

/-- The Petersen graph is an exceptional graph (`IsExceptionalGraph petersenGraph`,
`main.tex:274`). -/
theorem isExceptionalGraph_petersenGraph : IsExceptionalGraph petersenGraph :=
  ⟨connected_petersenGraph, adjMinEigenvalue_petersenGraph.ge,
    not_isGeneralizedLineGraph_petersenGraph⟩

end PetersenGraph

end Papers.arxiv_2201_01224

