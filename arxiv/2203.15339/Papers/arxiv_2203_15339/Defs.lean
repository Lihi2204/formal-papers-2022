module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Weighted Uniform Hypergraphs and Weighted Adjacency Tensors

Foundational definitions and structural identities for weighted uniform hypergraphs `(H, w)`,
order-`k` weighted adjacency tensors on `V(H)`, contraction and eigenpair equations, and bridges
to canonical `Hypergraph.adjTensor`, `Hypergraph.lapTensor`, and `Hypergraph.signlessLapTensor`
(`arXiv:2203.15339`, Sections 1 and 2.1–2.2, proved under standard Lean axioms).

## Main declarations
- **Reindexing**: `reindexHypermatrix`, `contract_reindexHypermatrix`,
  `isEigenvector_reindexHypermatrix_iff`, `isEigenvalue_reindexHypermatrix_iff`,
  `toComplex_reindexHypermatrix`, `spectralRadius_reindexHypermatrix`.
- **Weightings**: `Weighting`, `Weighting.map`, `Weighting.toComplex`, `Weighting.ofSum`,
  `IsNonnegWeighting`, `unweightedWeighting`, `lapWeighting`, `signlessLapWeighting`.
- **Weighted adjacency tensors**: `weightedDiagTensor`, `weightedEdgeTensor`, `weightedAdjTensor`,
  `weightedAdjTensor_apply_of_isUniform`, `isSymmetric_weightedAdjTensor`,
  `isNonneg_weightedAdjTensor`, `isWeaklyIrreducible_weightedAdjTensor`, `incEdgesFinset`,
  `vertFinsetOf`, `contract_weightedAdjTensor_apply`, `isEigenvector_weightedAdjTensor_iff`,
  and `V(H) = Set.univ` bridges to `SpectralTensor`.

## Source correspondence
`main.tex`: Section 1 (lines 208, 244–247) and Section 2.2
(lines 331–361, , ).

## Formalization Notes
None.
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section Reindex
variable {r : ℕ} {U V W R : Type*}

/-- Reindex an order-`r` hypermatrix `A : Hypermatrix r U R` along `e : U ≃ V`. -/
def reindexHypermatrix (e : U ≃ V) (A : Hypermatrix r U R) : Hypermatrix r V R :=
  fun m ↦ A (e.symm ∘ m)

lemma reindexHypermatrix_def (e : U ≃ V) (A : Hypermatrix r U R) :
    reindexHypermatrix e A = fun m ↦ A (e.symm ∘ m) := by rfl

@[simp, grind =] theorem reindexHypermatrix_apply (e : U ≃ V) (A : Hypermatrix r U R)
    (m : Fin r → V) : reindexHypermatrix e A m = A (e.symm ∘ m) := by rfl

@[simp] theorem reindexHypermatrix_refl (A : Hypermatrix r U R) :
    reindexHypermatrix (Equiv.refl U) A = A := by rfl

@[simp] theorem reindexHypermatrix_reindexHypermatrix (e₁ : U ≃ V) (e₂ : V ≃ W)
    (A : Hypermatrix r U R) :
    reindexHypermatrix e₂ (reindexHypermatrix e₁ A) = reindexHypermatrix (e₁.trans e₂) A := by rfl

/-- Reindexing along `e.symm` followed by `e` recovers `A`. -/
theorem reindexHypermatrix_symm_reindexHypermatrix (e : U ≃ V) (A : Hypermatrix r V R) :
    reindexHypermatrix e (reindexHypermatrix e.symm A) = A := by
  ext m; exact congrArg A (funext fun j ↦ e.apply_symm_apply (m j))

@[simp] theorem toComplex_reindexHypermatrix (e : U ≃ V) (A : Hypermatrix r U ℝ) :
    (reindexHypermatrix e A).toComplex = reindexHypermatrix e A.toComplex := by ext m; simp

/-- Contracting `reindexHypermatrix e A` with `x` at `v` equals contracting `A` with `x ∘ e` at
`e.symm v`. -/
theorem contract_reindexHypermatrix [Fintype U] [Fintype V] [CommSemiring R] (e : U ≃ V)
    (A : Hypermatrix r U R) (x : V → R) (v : V) :
    Hypermatrix.contract (reindexHypermatrix e A) x v =
      Hypermatrix.contract A (x ∘ e) (e.symm v) := by
  cases r with
  | zero => simp
  | succ k =>
    rw [Hypermatrix.contract_apply_succ, Hypermatrix.contract_apply_succ,
      ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) e)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcons : e.symm ∘ Fin.cons v (e ∘ t) = Fin.cons (e.symm v) t :=
      funext fun j ↦ Fin.cases rfl (fun l ↦ e.symm_apply_apply (t l)) j
    rw [reindexHypermatrix_apply]; exact congrArg (fun m ↦ A m * _) hcons

/-- `x` is an eigenvector of `reindexHypermatrix e A` for `μ` iff `x ∘ e` is an eigenvector of `A`
for `μ`. -/
theorem isEigenvector_reindexHypermatrix_iff [Fintype U] [Fintype V] [CommSemiring R] (e : U ≃ V)
    (A : Hypermatrix r U R) (μ : R) (x : V → R) :
    (reindexHypermatrix e A).IsEigenvector μ x ↔ A.IsEigenvector μ (x ∘ e) := by
  rw [Hypermatrix.isEigenvector_iff, Hypermatrix.isEigenvector_iff]
  have hne : x ≠ 0 ↔ x ∘ e ≠ 0 :=
    not_congr ⟨fun hx ↦ hx ▸ rfl, fun hxe ↦ funext fun v ↦ by simpa using congrFun hxe (e.symm v)⟩
  refine and_congr hne ⟨fun h ↦ funext fun u ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
  · have hv := congrFun h (e u)
    rw [contract_reindexHypermatrix, e.symm_apply_apply] at hv; simpa using hv
  · rw [contract_reindexHypermatrix]; simpa using congrFun h (e.symm v)

/-- Reindexing along a bijection preserves eigenvalues. -/
theorem isEigenvalue_reindexHypermatrix_iff [Fintype U] [Fintype V] [CommSemiring R] (e : U ≃ V)
    (A : Hypermatrix r U R) (μ : R) :
    (reindexHypermatrix e A).IsEigenvalue μ ↔ A.IsEigenvalue μ := by
  rw [Hypermatrix.isEigenvalue_iff, Hypermatrix.isEigenvalue_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ e, (isEigenvector_reindexHypermatrix_iff e A μ x).mp hx⟩,
    fun ⟨y, hy⟩ ↦ ?_⟩
  refine ⟨y ∘ e.symm, (isEigenvector_reindexHypermatrix_iff e A μ (y ∘ e.symm)).mpr ?_⟩
  rwa [show (y ∘ e.symm) ∘ e = y from funext fun u ↦ congrArg y (e.symm_apply_apply u)]

/-- Reindexing along a bijection preserves the complex spectral radius. -/
@[simp] theorem spectralRadius_reindexHypermatrix [Fintype U] [Fintype V] (e : U ≃ V)
    (A : Hypermatrix r U ℝ) : (reindexHypermatrix e A).spectralRadius = A.spectralRadius := by
  rw [Hypermatrix.spectralRadius_def, Hypermatrix.spectralRadius_def, toComplex_reindexHypermatrix]
  congr 1; ext t
  exact exists_congr fun μ ↦
    and_congr_left fun _ ↦ isEigenvalue_reindexHypermatrix_iff e A.toComplex μ

end Reindex

section Weightings
variable {V R S : Type*}

/-- Vertex-and-hyperedge weighting on an ambient vertex type `V` with values in `R`. -/
structure Weighting (V R : Type*) where
  /-- Weight assigned to each vertex `v : V`. -/
  vertex : V → R
  /-- Weight assigned to each hyperedge `e : Set V`. -/
  edge : Set V → R

/-- Two weightings agree iff they agree on all vertices and all hyperedges. -/
@[ext] theorem Weighting.ext {w₁ w₂ : Weighting V R}
    (hv : ∀ v, w₁.vertex v = w₂.vertex v) (he : ∀ e, w₁.edge e = w₂.edge e) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨funext hv, funext he⟩

/-- Apply `f : R → S` pointwise to all vertex and hyperedge weights of `w`. -/
def Weighting.map (f : R → S) (w : Weighting V R) : Weighting V S :=
  ⟨fun v ↦ f (w.vertex v), fun e ↦ f (w.edge e)⟩

lemma Weighting.map_def (f : R → S) (w : Weighting V R) :
    w.map f = ⟨fun v ↦ f (w.vertex v), fun e ↦ f (w.edge e)⟩ := by rfl

@[simp, grind =] theorem Weighting.map_vertex (f : R → S) (w : Weighting V R) (v : V) :
    (w.map f).vertex v = f (w.vertex v) := by rfl

@[simp, grind =] theorem Weighting.map_edge (f : R → S) (w : Weighting V R) (e : Set V) :
    (w.map f).edge e = f (w.edge e) := by rfl

/-- Complexification of a real weighting `w : Weighting V ℝ` via `Complex.ofReal`. -/
noncomputable def Weighting.toComplex (w : Weighting V ℝ) : Weighting V ℂ := w.map Complex.ofReal

lemma Weighting.toComplex_def (w : Weighting V ℝ) : w.toComplex = w.map Complex.ofReal := by rfl

@[simp, grind =] theorem Weighting.toComplex_vertex (w : Weighting V ℝ) (v : V) :
    w.toComplex.vertex v = (w.vertex v : ℂ) := by rfl

@[simp, grind =] theorem Weighting.toComplex_edge (w : Weighting V ℝ) (e : Set V) :
    w.toComplex.edge e = (w.edge e : ℂ) := by rfl

/-- Canonical lift of `f : V(H) ⊕ E(H) → R` to `Weighting V R`, extended by `0` outside `H`. -/
noncomputable def Weighting.ofSum (H : Hypergraph V) [Zero R] (f : V(H) ⊕ E(H) → R) :
    Weighting V R :=
  ⟨fun v ↦ by classical exact if hv : v ∈ V(H) then f (Sum.inl ⟨v, hv⟩) else 0,
   fun e ↦ by classical exact if he : e ∈ E(H) then f (Sum.inr ⟨e, he⟩) else 0⟩

lemma Weighting.ofSum_def (H : Hypergraph V) [Zero R] (f : V(H) ⊕ E(H) → R) :
    Weighting.ofSum H f =
      ⟨fun v ↦ by classical exact if hv : v ∈ V(H) then f (Sum.inl ⟨v, hv⟩) else 0,
       fun e ↦ by classical exact if he : e ∈ E(H) then f (Sum.inr ⟨e, he⟩) else 0⟩ := by rfl

@[simp, grind =] theorem Weighting.ofSum_vertex_coe (H : Hypergraph V) [Zero R]
    (f : V(H) ⊕ E(H) → R) (v : V(H)) : (Weighting.ofSum H f).vertex v.1 = f (Sum.inl v) := by
  classical simp [Weighting.ofSum_def, v.2]

@[simp, grind =] theorem Weighting.ofSum_edge_coe (H : Hypergraph V) [Zero R]
    (f : V(H) ⊕ E(H) → R) (e : E(H)) : (Weighting.ofSum H f).edge e.1 = f (Sum.inr e) := by
  classical simp [Weighting.ofSum_def, e.2]

/-- Restricting `Weighting.ofSum H f` back to `V(H) ⊕ E(H)` recovers `f`. -/
theorem Weighting.sumElim_ofSum (H : Hypergraph V) [Zero R] (f : V(H) ⊕ E(H) → R) :
    Sum.elim (fun v : V(H) ↦ (Weighting.ofSum H f).vertex v.1)
      (fun e : E(H) ↦ (Weighting.ofSum H f).edge e.1) = f := by ext x; cases x <;> simp

/-- `w` is *nonnegative* on `H` if `0 ≤ w.vertex` on `V(H)` and `0 < w.edge` strictly on `E(H)`. -/
def IsNonnegWeighting [Zero R] [Preorder R] (H : Hypergraph V) (w : Weighting V R) : Prop :=
  (∀ v ∈ V(H), 0 ≤ w.vertex v) ∧ (∀ e ∈ E(H), 0 < w.edge e)

lemma isNonnegWeighting_def [Zero R] [Preorder R] (H : Hypergraph V) (w : Weighting V R) :
    IsNonnegWeighting H w ↔ (∀ v ∈ V(H), 0 ≤ w.vertex v) ∧ (∀ e ∈ E(H), 0 < w.edge e) := by rfl

@[simp, grind =] theorem isNonnegWeighting_iff [Zero R] [Preorder R] {H : Hypergraph V}
    {w : Weighting V R} :
    IsNonnegWeighting H w ↔ (∀ v ∈ V(H), 0 ≤ w.vertex v) ∧ (∀ e ∈ E(H), 0 < w.edge e) := by rfl

/-- Vertex weights of a nonnegative weighting are nonnegative on `V(H)`. -/
theorem IsNonnegWeighting.vertex_nonneg [Zero R] [Preorder R] {H : Hypergraph V}
    {w : Weighting V R} (hw : IsNonnegWeighting H w) {v : V} (hv : v ∈ V(H)) : 0 ≤ w.vertex v :=
  hw.1 v hv

/-- Hyperedge weights of a nonnegative weighting are strictly positive on `E(H)`. -/
theorem IsNonnegWeighting.edge_pos [Zero R] [Preorder R] {H : Hypergraph V} {w : Weighting V R}
    (hw : IsNonnegWeighting H w) {e : Set V} (he : e ∈ E(H)) : 0 < w.edge e := hw.2 e he

/-- Hyperedge weights of a nonnegative weighting are nonnegative on `E(H)`. -/
theorem IsNonnegWeighting.edge_nonneg [Zero R] [Preorder R] {H : Hypergraph V} {w : Weighting V R}
    (hw : IsNonnegWeighting H w) {e : Set V} (he : e ∈ E(H)) : 0 ≤ w.edge e := (hw.2 e he).le

/-- Nonnegativity of a weighting restricts to subhypergraphs. -/
theorem IsNonnegWeighting.of_isSubhypergraph [Zero R] [Preorder R] {H' H : Hypergraph V}
    {w : Weighting V R} (hsub : H'.IsSubhypergraph H) (hw : IsNonnegWeighting H w) :
    IsNonnegWeighting H' w := by
  rw [isSubhypergraph_iff] at hsub
  exact ⟨fun v hv ↦ hw.1 v (hsub.1 hv), fun e he ↦ hw.2 e (hsub.2 he)⟩

/-- Canonical unweighted weighting (`v ↦ 0`, `e ↦ 1`). -/
def unweightedWeighting (V R : Type*) [Zero R] [One R] : Weighting V R := ⟨fun _ ↦ 0, fun _ ↦ 1⟩

lemma unweightedWeighting_def (V R : Type*) [Zero R] [One R] :
    unweightedWeighting V R = ⟨fun _ ↦ 0, fun _ ↦ 1⟩ := by rfl

@[simp, grind =] theorem unweightedWeighting_vertex [Zero R] [One R] (v : V) :
    (unweightedWeighting V R).vertex v = 0 := by rfl

@[simp, grind =] theorem unweightedWeighting_edge [Zero R] [One R] (e : Set V) :
    (unweightedWeighting V R).edge e = 1 := by rfl

@[simp] theorem toComplex_unweightedWeighting :
    (unweightedWeighting V ℝ).toComplex = unweightedWeighting V ℂ := by ext <;> simp

/-- Canonical Laplacian weighting of `H` over `R` (`v ↦ d_H(v)`, `e ↦ -1`). -/
noncomputable def lapWeighting (H : Hypergraph V) (R : Type*) [AddGroupWithOne R] :
    Weighting V R := ⟨fun v ↦ (H.degree v : R), fun _ ↦ -1⟩

lemma lapWeighting_def (H : Hypergraph V) (R : Type*) [AddGroupWithOne R] :
    lapWeighting H R = ⟨fun v ↦ (H.degree v : R), fun _ ↦ -1⟩ := by rfl

@[simp, grind =] theorem lapWeighting_vertex (H : Hypergraph V) (R : Type*) [AddGroupWithOne R]
    (v : V) : (lapWeighting H R).vertex v = (H.degree v : R) := by rfl

@[simp, grind =] theorem lapWeighting_edge (H : Hypergraph V) (R : Type*) [AddGroupWithOne R]
    (e : Set V) : (lapWeighting H R).edge e = -1 := by rfl

@[simp] theorem toComplex_lapWeighting (H : Hypergraph V) :
    (lapWeighting H ℝ).toComplex = lapWeighting H ℂ := by ext <;> simp

/-- Canonical signless Laplacian weighting of `H` over `R` (`v ↦ d_H(v)`, `e ↦ 1`). -/
noncomputable def signlessLapWeighting (H : Hypergraph V) (R : Type*) [AddMonoidWithOne R] :
    Weighting V R := ⟨fun v ↦ (H.degree v : R), fun _ ↦ 1⟩

lemma signlessLapWeighting_def (H : Hypergraph V) (R : Type*) [AddMonoidWithOne R] :
    signlessLapWeighting H R = ⟨fun v ↦ (H.degree v : R), fun _ ↦ 1⟩ := by rfl

@[simp, grind =] theorem signlessLapWeighting_vertex (H : Hypergraph V) (R : Type*)
    [AddMonoidWithOne R] (v : V) : (signlessLapWeighting H R).vertex v = (H.degree v : R) := by rfl

@[simp, grind =] theorem signlessLapWeighting_edge (H : Hypergraph V) (R : Type*)
    [AddMonoidWithOne R] (e : Set V) : (signlessLapWeighting H R).edge e = 1 := by rfl

@[simp] theorem toComplex_signlessLapWeighting (H : Hypergraph V) :
    (signlessLapWeighting H ℝ).toComplex = signlessLapWeighting H ℂ := by ext <;> simp

/-- `unweightedWeighting V ℝ` is a nonnegative weighting on every hypergraph `H`. -/
theorem isNonnegWeighting_unweightedWeighting (H : Hypergraph V) :
    IsNonnegWeighting H (unweightedWeighting V ℝ) := ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ zero_lt_one⟩

/-- `signlessLapWeighting H ℝ` is a nonnegative weighting on every hypergraph `H`. -/
theorem isNonnegWeighting_signlessLapWeighting (H : Hypergraph V) :
    IsNonnegWeighting H (signlessLapWeighting H ℝ) :=
  ⟨fun _ _ ↦ Nat.cast_nonneg _, fun _ _ ↦ zero_lt_one⟩

end Weightings

section WeightedAdjTensor
variable {V R : Type*}

/-- The order-`k` vertex-weight diagonal tensor of `(H, w)` on `V(H)` (`0` when `k = 0`). -/
noncomputable def weightedDiagTensor [Zero R] (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    Hypermatrix k V(H) R := by
  classical exact Hypermatrix.diagonalTensor k (fun v : V(H) ↦ w.vertex v.1)

lemma weightedDiagTensor_def [Zero R] (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    weightedDiagTensor H k w =
      (by classical exact Hypermatrix.diagonalTensor k (fun v : V(H) ↦ w.vertex v.1)) := by rfl

@[simp, grind =] theorem weightedDiagTensor_apply [Zero R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) (m : Fin k → V(H)) :
    weightedDiagTensor H k w m = (by
      classical
      exact if h : 0 < k then
        if ∀ j : Fin k, m j = m ⟨0, h⟩ then w.vertex (m ⟨0, h⟩).1 else 0 else 0) := by
  classical rw [weightedDiagTensor_def, Hypermatrix.diagonalTensor_apply]

/-- Entry formula for `weightedDiagTensor H k w` when `0 < k`. -/
theorem weightedDiagTensor_apply_of_pos [Zero R] {k : ℕ} (hk : 0 < k) (H : Hypergraph V)
    (w : Weighting V R) (m : Fin k → V(H)) :
    weightedDiagTensor H k w m = (by
      classical
      exact if ∀ j : Fin k, m j = m ⟨0, hk⟩ then w.vertex (m ⟨0, hk⟩).1 else 0) := by
  classical rw [weightedDiagTensor_def, Hypermatrix.diagonalTensor_apply_of_pos hk]

/-- The order-`k` off-diagonal hyperedge tensor of `(H, w)` on `V(H)`. -/
noncomputable def weightedEdgeTensor [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) : Hypermatrix k V(H) R := fun m ↦ by
  classical
  exact if Set.range (Subtype.val ∘ m) ∈ E(H) then
      w.edge (Set.range (Subtype.val ∘ m)) / ((k - 1).factorial : R) else 0

lemma weightedEdgeTensor_def [DivisionRing R] (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    weightedEdgeTensor H k w = fun m ↦ (by
      classical
      exact if Set.range (Subtype.val ∘ m) ∈ E(H) then
          w.edge (Set.range (Subtype.val ∘ m)) / ((k - 1).factorial : R) else 0) := by rfl

@[simp, grind =] theorem weightedEdgeTensor_apply [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) (m : Fin k → V(H)) :
    weightedEdgeTensor H k w m = (by
      classical
      exact if Set.range (Subtype.val ∘ m) ∈ E(H) then
          w.edge (Set.range (Subtype.val ∘ m)) / ((k - 1).factorial : R) else 0) := by rfl

/-- The order-`k` weighted adjacency tensor `𝒜(H, w)` of `(H, w)` indexed by `V(H)`. -/
noncomputable def weightedAdjTensor [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) : Hypermatrix k V(H) R :=
  weightedDiagTensor H k w + weightedEdgeTensor H k w

lemma weightedAdjTensor_def [DivisionRing R] (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    weightedAdjTensor H k w = weightedDiagTensor H k w + weightedEdgeTensor H k w := by rfl

@[simp, grind =] theorem weightedAdjTensor_apply [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) (m : Fin k → V(H)) :
    weightedAdjTensor H k w m = weightedDiagTensor H k w m + weightedEdgeTensor H k w m := by rfl

/-- Piecewise entry formula for `weightedAdjTensor H k w` when `2 ≤ k` and `H` is `k`-uniform. -/
theorem weightedAdjTensor_apply_of_isUniform [DivisionRing R] {H : Hypergraph V} {k : ℕ}
    (hk : 2 ≤ k) (hu : H.IsUniform k) (w : Weighting V R) (m : Fin k → V(H)) :
    weightedAdjTensor H k w m = (by
      classical
      exact if ∀ j : Fin k, m j = m ⟨0, by omega⟩ then w.vertex (m ⟨0, by omega⟩).1
        else if Set.range (Subtype.val ∘ m) ∈ E(H) then
          w.edge (Set.range (Subtype.val ∘ m)) / ((k - 1).factorial : R) else 0) := by
  classical
  have hk0 : 0 < k := by omega
  rw [weightedAdjTensor_apply, weightedDiagTensor_apply_of_pos hk0 H, weightedEdgeTensor_apply]
  by_cases hconst : ∀ j : Fin k, m j = m ⟨0, hk0⟩
  · have hrange : Set.range (Subtype.val ∘ m) = {(m ⟨0, hk0⟩).1} := by
      ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ congrArg Subtype.val (hconst j), fun hx ↦ ⟨⟨0, hk0⟩, hx.symm⟩⟩
    have hnotE : Set.range (Subtype.val ∘ m) ∉ E(H) := fun hE ↦ by
      have hc := hu.ncard_eq hE; rw [hrange, Set.ncard_singleton] at hc; omega
    simp [hconst, hnotE]
  · simp [hconst]

/-- `weightedAdjTensor H k w` depends only on `w.vertex` on `V(H)` and `w.edge` on `E(H)`. -/
theorem weightedAdjTensor_congr [DivisionRing R] {H : Hypergraph V} {k : ℕ}
    {w₁ w₂ : Weighting V R} (hv : ∀ v ∈ V(H), w₁.vertex v = w₂.vertex v)
    (he : ∀ e ∈ E(H), w₁.edge e = w₂.edge e) :
    weightedAdjTensor H k w₁ = weightedAdjTensor H k w₂ := by
  classical
  ext m; simp only [weightedAdjTensor_apply, weightedDiagTensor_apply, weightedEdgeTensor_apply]
  congr 1
  · split_ifs with hk _ <;> [exact hv _ (m ⟨0, hk⟩).2; rfl; rfl]
  · split_ifs with hE <;> [rw [he _ hE]; rfl]

/-- Complexification of `weightedAdjTensor H k w` equals `weightedAdjTensor H k w.toComplex`. -/
@[simp] theorem toComplex_weightedAdjTensor (H : Hypergraph V) (k : ℕ) (w : Weighting V ℝ) :
    (weightedAdjTensor H k w).toComplex = weightedAdjTensor H k w.toComplex := by
  classical
  ext m; simp only [Hypermatrix.toComplex_apply, weightedAdjTensor_apply, weightedDiagTensor_apply,
    weightedEdgeTensor_apply, Complex.ofReal_add]; congr 1 <;> (split_ifs <;> simp)

/-- The diagonal vertex-weight tensor is mode-symmetric. -/
theorem isSymmetric_weightedDiagTensor [Zero R] (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    (weightedDiagTensor H k w).IsSymmetric := by
  classical
  rw [weightedDiagTensor_def]; exact Hypermatrix.isSymmetric_diagonalTensor k _

/-- The off-diagonal hyperedge tensor is mode-symmetric. -/
theorem isSymmetric_weightedEdgeTensor [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) : (weightedEdgeTensor H k w).IsSymmetric := fun σ m ↦ by
  classical
  have hrange : Set.range (Subtype.val ∘ (m ∘ σ)) = Set.range (Subtype.val ∘ m) := by
    change Set.range ((Subtype.val ∘ m) ∘ σ) = Set.range (Subtype.val ∘ m)
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  rw [weightedEdgeTensor_apply, weightedEdgeTensor_apply]; simp only [hrange]

/-- The weighted adjacency tensor `weightedAdjTensor H k w` is symmetric. -/
theorem isSymmetric_weightedAdjTensor [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) : (weightedAdjTensor H k w).IsSymmetric :=
  (isSymmetric_weightedDiagTensor H k w).add (isSymmetric_weightedEdgeTensor H k w)

/-- Nonnegativity of `weightedDiagTensor` under nonnegative vertex weights. -/
theorem isNonneg_weightedDiagTensor {H : Hypergraph V} (k : ℕ) {w : Weighting V ℝ}
    (hv : ∀ v ∈ V(H), 0 ≤ w.vertex v) : (weightedDiagTensor H k w).IsNonneg := by
  classical
  rw [weightedDiagTensor_def]; exact Hypermatrix.isNonneg_diagonalTensor k fun v ↦ hv v.1 v.2

/-- Nonnegativity of `weightedEdgeTensor` under nonnegative hyperedge weights. -/
theorem isNonneg_weightedEdgeTensor {H : Hypergraph V} (k : ℕ) {w : Weighting V ℝ}
    (he : ∀ e ∈ E(H), 0 ≤ w.edge e) : (weightedEdgeTensor H k w).IsNonneg := fun m ↦ by
  classical
  rw [weightedEdgeTensor_apply]
  split_ifs with hE <;> [exact div_nonneg (he _ hE) (Nat.cast_nonneg _); exact le_rfl]

/-- For a nonnegative weighting `w` on `H`, `weightedAdjTensor H k w` is entrywise nonnegative. -/
theorem isNonneg_weightedAdjTensor {H : Hypergraph V} (k : ℕ) {w : Weighting V ℝ}
    (hw : IsNonnegWeighting H w) : (weightedAdjTensor H k w).IsNonneg :=
  (isNonneg_weightedDiagTensor k hw.1).add
    (isNonneg_weightedEdgeTensor k fun _ he ↦ hw.edge_nonneg he)

/-- Weak irreducibility of `weightedAdjTensor H k w` for `2 ≤ k`, connected `k`-uniform `H`, and
nonnegative `w`. -/
theorem isWeaklyIrreducible_weightedAdjTensor {H : Hypergraph V} {k : ℕ} (hk : 2 ≤ k)
    (hu : H.IsUniform k) (hc : H.IsConnected) {w : Weighting V ℝ} (hw : IsNonnegWeighting H w) :
    (weightedAdjTensor H k w).IsWeaklyIrreducible := by
  classical
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega)]; intro I ⟨u, huI⟩ hI_univ
  have hnot : ¬ ∀ v : V(H), v ∈ I := fun hall ↦ hI_univ (Set.eq_univ_of_forall hall)
  push Not at hnot; obtain ⟨v, hvI⟩ := hnot
  obtain ⟨p⟩ := (H.isConnected_iff_exists_walk.mp hc).2 u.2 v.2
  have hcut : ∀ {a b : V} (q : H.Walk a b) (ha : a ∈ V(H)) (hb : b ∈ V(H)),
      ⟨a, ha⟩ ∈ I → ⟨b, hb⟩ ∉ I →
        ∃ e ∈ E(H), (∃ x : V(H), x.1 ∈ e ∧ x ∈ I) ∧ (∃ y : V(H), y.1 ∈ e ∧ y ∉ I) := by
    intro a b q ha hb haI hbI; induction q with
    | nil _ => exact (hbI haI).elim
    | @cons a₁ a₂ _ e he ha₁ ha₂ _ _ ih =>
      have ha₂V : a₂ ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he ha₂
      by_cases ha₂I : (⟨a₂, ha₂V⟩ : V(H)) ∈ I
      · exact ih ha₂V hb ha₂I hbI
      · exact ⟨e, he, ⟨⟨a₁, ha⟩, ha₁, haI⟩, ⟨⟨a₂, ha₂V⟩, ha₂, ha₂I⟩⟩
  obtain ⟨e, he, ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩ := hcut p u.2 v.2 huI hvI
  let eSub : Set V(H) := {z : V(H) | z.1 ∈ e}
  let heSub_equiv : eSub ≃ e :=
    ⟨fun z ↦ ⟨z.1.1, z.2⟩, fun z ↦ ⟨⟨z.1, H.mem_vertexSet_of_mem_edgeSet he z.2⟩, z.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Fintype e := (hu.finite_of_mem he).fintype
  let _ : Fintype eSub := Fintype.ofEquiv e heSub_equiv.symm
  have hcard_eSub : Fintype.card eSub = k := by
    rw [Fintype.card_congr heSub_equiv, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hu.ncard_eq he
  let eqv : Fin k ≃ eSub := (Fintype.equivFinOfCardEq hcard_eSub).symm
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ (eqv.symm ⟨x, hxe⟩)
  let m : Fin k → V(H) := fun j ↦ (eqv (σ j)).1
  have hrange : Set.range (Subtype.val ∘ m) = e := by
    ext z; simp only [Set.mem_range, Function.comp_apply, m]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqv (σ j)).2, fun hz ↦
      ⟨σ.symm (eqv.symm ⟨⟨z, H.mem_vertexSet_of_mem_edgeSet he hz⟩, hz⟩), by simp⟩⟩
  have hedge_pos : 0 < weightedEdgeTensor H k w m := by
    rw [weightedEdgeTensor_apply]; simp only [hrange, ite_eq_left_iff.mpr fun h ↦ (h he).elim]
    exact div_pos (hw.edge_pos he) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact ⟨m, add_pos_of_nonneg_of_pos (isNonneg_weightedDiagTensor k hw.1 m) hedge_pos,
    by simpa [m, σ] using hxI, σ.symm (eqv.symm ⟨y, hye⟩), by simpa [m] using hyI⟩

end WeightedAdjTensor

section ContractionAndEigenvectorEquations
variable {V : Type*}

/-- For `[Finite V(H)]` and `v : V`, the finset of hyperedges in `E(H)` incident to `v`. -/
noncomputable def incEdgesFinset (H : Hypergraph V) [Finite V(H)] (v : V) : Finset (Set V) :=
  (H.finite_incEdges (Set.toFinite V(H)) v).toFinset

lemma incEdgesFinset_def (H : Hypergraph V) [Finite V(H)] (v : V) :
    incEdgesFinset H v = (H.finite_incEdges (Set.toFinite V(H)) v).toFinset := by rfl

@[simp, grind =] theorem mem_incEdgesFinset {H : Hypergraph V} [Finite V(H)] {v : V}
    {e : Set V} : e ∈ incEdgesFinset H v ↔ e ∈ E(H) ∧ v ∈ e := by simp [incEdgesFinset_def]

/-- The cardinality of `incEdgesFinset H v` equals `H.degree v`. -/
theorem card_incEdgesFinset (H : Hypergraph V) [Finite V(H)] (v : V) :
    #(incEdgesFinset H v) = H.degree v := by
  rw [incEdgesFinset_def, degree_def,
    Set.ncard_eq_toFinset_card _ (H.finite_incEdges (Set.toFinite V(H)) v)]

/-- For `[Finite V(H)]` and `U : Set V`, the finset of vertices `u : V(H)` with `u.1 ∈ U`. -/
noncomputable def vertFinsetOf (H : Hypergraph V) [Finite V(H)] (U : Set V) : Finset V(H) := by
  classical
  let _ := Fintype.ofFinite V(H)
  exact Finset.univ.filter fun u : V(H) ↦ u.1 ∈ U

lemma vertFinsetOf_def (H : Hypergraph V) [Finite V(H)] (U : Set V) :
    vertFinsetOf H U = (by
      classical
      let _ := Fintype.ofFinite V(H)
      exact Finset.univ.filter fun u : V(H) ↦ u.1 ∈ U) := by rfl

@[simp, grind =] theorem mem_vertFinsetOf {H : Hypergraph V} [Finite V(H)] {U : Set V}
    {u : V(H)} : u ∈ vertFinsetOf H U ↔ u.1 ∈ U := by
  classical
  let _ := Fintype.ofFinite V(H)
  simp [vertFinsetOf_def]

/-- When `U ⊆ V(H)`, `#(vertFinsetOf H U) = U.ncard`. -/
theorem card_vertFinsetOf_of_subset {H : Hypergraph V} [Finite V(H)] {U : Set V}
    (hU : U ⊆ V(H)) : #(vertFinsetOf H U) = U.ncard := by
  classical
  have hUf : U.Finite := (Set.toFinite V(H)).subset hU
  rw [Set.ncard_eq_toFinset_card U hUf]
  exact Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ (Set.Finite.mem_toFinset hUf).mpr (mem_vertFinsetOf.mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
      ⟨⟨x, hU ((Set.Finite.mem_toFinset hUf).mp hx)⟩,
        mem_vertFinsetOf.mpr ((Set.Finite.mem_toFinset hUf).mp hx), rfl⟩)

/-- Every hyperedge `e ∈ E(H)` of a `k`-uniform hypergraph satisfies `#(vertFinsetOf H e) = k`. -/
theorem card_vertFinsetOf_of_isUniform {H : Hypergraph V} [Finite V(H)] {k : ℕ}
    (hu : H.IsUniform k) {e : Set V} (he : e ∈ E(H)) : #(vertFinsetOf H e) = k := by
  rw [card_vertFinsetOf_of_subset (H.subset_vertexSet_of_mem_edgeSet he), hu.ncard_eq he]

/-- Product-splitting identity `x v * ∏_{u ∈ e \ {v}} x u = ∏_{u ∈ e} x u` on `vertFinsetOf H`. -/
theorem mul_prod_vertFinsetOf_sdiff_singleton {R : Type*} [CommMonoid R] {H : Hypergraph V}
    [Finite V(H)] {e : Set V} {v : V(H)} (hve : v.1 ∈ e) (x : V(H) → R) :
    x v * (∏ u ∈ vertFinsetOf H (e \ {v.1}), x u) = ∏ u ∈ vertFinsetOf H e, x u := by
  classical
  have herase : vertFinsetOf H (e \ {v.1}) = (vertFinsetOf H e).erase v := by
    ext u; simp [Subtype.ext_iff, and_comm]
  rw [herase, Finset.mul_prod_erase (vertFinsetOf H e) x (mem_vertFinsetOf.mpr hve)]

/-- Contraction entry formula (`Finset` form) for `weightedAdjTensor H k w`. -/
theorem contract_weightedAdjTensor_apply {R : Type*} [Field R] [CharZero R] {H : Hypergraph V}
    {k : ℕ} (hk : 1 ≤ k) [Fintype V(H)] (hu : H.IsUniform k) (w : Weighting V R)
    (x : V(H) → R) (v : V(H)) :
    Hypermatrix.contract (weightedAdjTensor H k w) x v = w.vertex v.1 * x v ^ (k - 1) +
      ∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H (e \ {v.1}), x u := by
  classical
  rw [weightedAdjTensor_def, Hypermatrix.contract_add, Pi.add_apply]; congr 1
  · rw [weightedDiagTensor_def, Hypermatrix.contract_diagonalTensor_apply hk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Hypermatrix.contract_apply_succ]
    have hfact_ne : ((m.factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hterm : ∀ t : Fin m → V(H),
        weightedEdgeTensor H (m + 1) w (Fin.cons v t) * (∏ j : Fin m, x (t j)) =
          ∑ e ∈ incEdgesFinset H v.1, if Set.range (Subtype.val ∘ Fin.cons v t) = e then
            (w.edge e / (m.factorial : R)) * ∏ j : Fin m, x (t j) else 0 := fun t ↦ by
      rw [weightedEdgeTensor_apply, Nat.add_sub_cancel]
      set e₀ : Set V := Set.range (Subtype.val ∘ Fin.cons v t)
      by_cases hE : e₀ ∈ E(H)
      · have he₀_mem : e₀ ∈ incEdgesFinset H v.1 := mem_incEdgesFinset.mpr ⟨hE, ⟨0, rfl⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hE).elim,
          Finset.sum_eq_single e₀ (fun e _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
            (hne heq.symm).elim) (fun hnot ↦ (hnot he₀_mem).elim),
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hE h).elim, zero_mul]
        refine (Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun heq ↦ (hE ?_).elim).symm
        exact heq ▸ (mem_incEdgesFinset.mp he).1
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases mem_incEdgesFinset.mp he with ⟨heE, hve⟩
    have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet heE
    have hcard_e : #(vertFinsetOf H e) = m + 1 := card_vertFinsetOf_of_isUniform hu heE
    have herase : (vertFinsetOf H e).erase v = vertFinsetOf H (e \ {v.1}) := by
      ext u; simp [Subtype.ext_iff, and_comm]
    let s : Finset V(H) := vertFinsetOf H (e \ {v.1})
    have hs_card : #s = m := by
      dsimp only [s]; rw [← herase, Finset.card_erase_of_mem (mem_vertFinsetOf.mpr hve), hcard_e,
        Nat.add_sub_cancel]
    let eqv₀ : Fin m ≃ s := Fintype.equivOfCardEq (by simp [hs_card])
    let tupOf : Equiv.Perm (Fin m) → (Fin m → V(H)) := fun σ j ↦ (eqv₀ (σ j)).1
    have htup_mem : ∀ σ : Equiv.Perm (Fin m), Set.range (Subtype.val ∘ Fin.cons v (tupOf σ)) = e :=
      fun σ ↦ by
        ext z; simp only [Set.mem_range, Function.comp_apply, Fin.exists_fin_succ, Fin.cons_zero,
          Fin.cons_succ, tupOf]
        refine ⟨fun h ↦ h.elim (· ▸ hve) fun ⟨j, hj⟩ ↦ hj ▸ (mem_vertFinsetOf.mp (eqv₀ (σ j)).2).1,
          fun hz ↦ ?_⟩
        by_cases hzv : z = v.1
        · exact Or.inl hzv.symm
        · exact Or.inr ⟨σ.symm (eqv₀.symm ⟨⟨z, heV hz⟩, mem_vertFinsetOf.mpr ⟨hz, hzv⟩⟩), by simp⟩
    have htup_inj : Function.Injective tupOf := fun σ₁ σ₂ h ↦
      Equiv.ext fun j ↦ eqv₀.injective (Subtype.ext (congrFun h j))
    have htup_surj : ∀ t : Fin m → V(H), Set.range (Subtype.val ∘ Fin.cons v t) = e →
        ∃ σ : Equiv.Perm (Fin m), tupOf σ = t := fun t ht ↦ by
      let c : Fin (m + 1) → V(H) := Fin.cons v t
      let g : Fin (m + 1) → vertFinsetOf H e := fun i ↦
        ⟨c i, mem_vertFinsetOf.mpr (ht ▸ Set.mem_range_self (f := Subtype.val ∘ c) i)⟩
      have hg_surj : Function.Surjective g := fun ⟨u, hu_e⟩ ↦ by
        obtain ⟨i, hi⟩ := ht.symm ▸ mem_vertFinsetOf.mp hu_e
        exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
      have hg_inj : Function.Injective g := ((Fintype.bijective_iff_surjective_and_card g).mpr
        ⟨hg_surj, by rw [Fintype.card_fin, Fintype.card_coe, hcard_e]⟩).1
      have ht_s : ∀ j : Fin m, t j ∈ s := fun j ↦ mem_vertFinsetOf.mpr
        ⟨ht ▸ Set.mem_range_self (f := Subtype.val ∘ c) j.succ,
          fun h ↦ Fin.succ_ne_zero j (hg_inj (Subtype.ext (Subtype.ext h)))⟩
      let f : Fin m → Fin m := fun j ↦ eqv₀.symm ⟨t j, ht_s j⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
        have h12 : t j₁ = t j₂ := by simpa [f] using congrArg (Subtype.val ∘ eqv₀) h
        exact Fin.succ_injective _ (hg_inj (Subtype.ext (by simpa [g, c] using h12)))
      refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, rfl⟩), funext fun j ↦ ?_⟩; change (eqv₀ (f j)).1 = t j; simp [f]
    rw [← Finset.sum_filter]
    have hbij : (Finset.univ.filter fun t : Fin m → V(H) ↦
        Set.range (Subtype.val ∘ Fin.cons v t) = e) = Finset.univ.image tupOf := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨htup_surj t, fun ⟨σ, hσ⟩ ↦ hσ ▸ htup_mem σ⟩
    rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ htup_inj h)]
    have hprod : ∀ σ : Equiv.Perm (Fin m), (∏ j : Fin m, x (tupOf σ j)) = ∏ u ∈ s, x u := fun σ ↦ by
      rw [Fintype.prod_equiv σ _ (fun i ↦ x (eqv₀ i).1) fun _ ↦ rfl,
        Fintype.prod_equiv eqv₀ _ (fun u : s ↦ x u.1) fun _ ↦ rfl, Finset.prod_coe_sort]
    simp_rw [hprod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_div_cancel₀ _ hfact_ne]

private lemma sum_incEdgesFinset_eq_finsum {R : Type*} [CommSemiring R] (H : Hypergraph V)
    [Finite V(H)] (w : Weighting V R) (x : V(H) → R) (v : V(H)) :
    (∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H (e \ {v.1}), x u) =
      ∑ᶠ e ∈ H.incEdges v.1, w.edge e * ∏ᶠ u : {u : V(H) // u.1 ∈ e ∧ u ≠ v}, x u.1 := by
  classical
  let _ := Fintype.ofFinite V(H)
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_incEdges (Set.toFinite V(H)) v.1),
    ← incEdgesFinset_def]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (w.edge e * ·) ?_; rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_bij
    (fun u hu ↦ ⟨u, (mem_vertFinsetOf.mp hu).1,
      fun h ↦ (mem_vertFinsetOf.mp hu).2 (congrArg Subtype.val h)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, mem_vertFinsetOf.mpr ⟨u.2.1, Subtype.coe_ne_coe.mpr u.2.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Contraction entry formula (`finsum`/`finprod` form) for `weightedAdjTensor H k w`. -/
theorem contract_weightedAdjTensor_apply_finsum {R : Type*} [Field R] [CharZero R]
    {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) [Fintype V(H)] (hu : H.IsUniform k)
    (w : Weighting V R) (x : V(H) → R) (v : V(H)) :
    Hypermatrix.contract (weightedAdjTensor H k w) x v = w.vertex v.1 * x v ^ (k - 1) +
      ∑ᶠ e ∈ H.incEdges v.1, w.edge e * ∏ᶠ u : {u : V(H) // u.1 ∈ e ∧ u ≠ v}, x u.1 := by
  rw [contract_weightedAdjTensor_apply hk hu w x v, sum_incEdgesFinset_eq_finsum]

/-- Eigenvector characterization (`Finset` form) for `weightedAdjTensor H k w`. -/
theorem isEigenvector_weightedAdjTensor_iff {R : Type*} [Field R] [CharZero R] {H : Hypergraph V}
    {k : ℕ} (hk : 1 ≤ k) [Fintype V(H)] (hu : H.IsUniform k) (w : Weighting V R)
    (lam : R) (x : V(H) → R) :
    (weightedAdjTensor H k w).IsEigenvector lam x ↔ x ≠ 0 ∧ ∀ v : V(H),
      (lam - w.vertex v.1) * x v ^ (k - 1) =
        ∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H (e \ {v.1}), x u := by
  rw [Hypermatrix.isEigenvector_iff, funext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [contract_weightedAdjTensor_apply hk hu w x v]
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, sub_mul]
  exact ⟨fun h ↦ by rw [← h, add_sub_cancel_left], fun h ↦ by rw [← h, add_sub_cancel]⟩

/-- Eigenvector characterization (`finsum`/`finprod` form) for `weightedAdjTensor H k w`. -/
theorem isEigenvector_weightedAdjTensor_iff_finsum {R : Type*} [Field R] [CharZero R]
    {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) [Fintype V(H)] (hu : H.IsUniform k)
    (w : Weighting V R) (lam : R) (x : V(H) → R) :
    (weightedAdjTensor H k w).IsEigenvector lam x ↔ x ≠ 0 ∧ ∀ v : V(H),
      (lam - w.vertex v.1) * x v ^ (k - 1) =
        ∑ᶠ e ∈ H.incEdges v.1, w.edge e * ∏ᶠ u : {u : V(H) // u.1 ∈ e ∧ u ≠ v}, x u.1 := by
  rw [isEigenvector_weightedAdjTensor_iff hk hu w lam x]
  exact and_congr_right fun _ ↦ forall_congr' fun v ↦ by rw [sum_incEdgesFinset_eq_finsum]

end ContractionAndEigenvectorEquations

section SpectralTensorBridges
variable {V : Type*} {H : Hypergraph V}

private lemma range_coe_comp_univ_symm (hV : V(H) = Set.univ) {k : ℕ} (m : Fin k → V) :
    Set.range (Subtype.val ∘ (((Set.equivOfEq hV).trans (Equiv.Set.univ V)).symm ∘ m)) =
      Set.range m := by rfl

private lemma forall_eq_univ_symm_iff (hV : V(H) = Set.univ) {k : ℕ} (hk : 0 < k) (m : Fin k → V) :
    (∀ j : Fin k, (((Set.equivOfEq hV).trans (Equiv.Set.univ V)).symm ∘ m) j =
      (((Set.equivOfEq hV).trans (Equiv.Set.univ V)).symm ∘ m) ⟨0, hk⟩) ↔
      ∀ j : Fin k, m j = m ⟨0, hk⟩ :=
  forall_congr' fun _ ↦ ((Set.equivOfEq hV).trans (Equiv.Set.univ V)).symm.injective.eq_iff

/-- Reindexing `weightedAdjTensor H k (unweightedWeighting V ℝ)` for `V(H) = Set.univ`. -/
theorem reindexHypermatrix_weightedAdjTensor_unweightedWeighting (hV : V(H) = Set.univ) (k : ℕ) :
    reindexHypermatrix ((Set.equivOfEq hV).trans (Equiv.Set.univ V))
      (weightedAdjTensor H k (unweightedWeighting V ℝ)) = H.adjTensor k := by
  classical
  ext m; simp only [reindexHypermatrix_apply, weightedAdjTensor_apply, weightedDiagTensor_apply,
    weightedEdgeTensor_apply, unweightedWeighting_vertex, unweightedWeighting_edge, adjTensor_apply,
    range_coe_comp_univ_symm hV]
  have h0 : (if h : 0 < k then if ∀ j : Fin k,
      (((Set.equivOfEq hV).trans (Equiv.Set.univ V)).symm ∘ m) j =
        (((Set.equivOfEq hV).trans (Equiv.Set.univ V)).symm ∘ m) ⟨0, h⟩
      then (0 : ℝ) else 0 else 0) = 0 := by split_ifs <;> rfl
  rw [h0, zero_add]

/-- Reindexing `weightedAdjTensor H k (lapWeighting H ℝ)` for `V(H) = Set.univ`. -/
theorem reindexHypermatrix_weightedAdjTensor_lapWeighting (hV : V(H) = Set.univ) (k : ℕ) :
    reindexHypermatrix ((Set.equivOfEq hV).trans (Equiv.Set.univ V))
      (weightedAdjTensor H k (lapWeighting H ℝ)) = H.lapTensor k := by
  classical
  ext m; rw [reindexHypermatrix_apply, weightedAdjTensor_apply, weightedDiagTensor_apply,
    weightedEdgeTensor_apply, lapTensor_apply, degTensor_def, Hypermatrix.diagonalTensor_apply,
    adjTensor_apply, range_coe_comp_univ_symm hV, sub_eq_add_neg]; congr 1
  · by_cases hk : 0 < k
    · simp only [hk, ↓reduceDIte, lapWeighting_vertex]; by_cases hm : ∀ j : Fin k, m j = m ⟨0, hk⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ((forall_eq_univ_symm_iff hV hk m).mpr hm)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hm).elim]; rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ (hm ((forall_eq_univ_symm_iff hV hk m).mp h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    · simp [hk]
  · simp only [lapWeighting_edge, neg_div]; split_ifs <;> simp

/-- Reindexing `weightedAdjTensor H k (signlessLapWeighting H ℝ)` for `V(H) = Set.univ`. -/
theorem reindexHypermatrix_weightedAdjTensor_signlessLapWeighting (hV : V(H) = Set.univ) (k : ℕ) :
    reindexHypermatrix ((Set.equivOfEq hV).trans (Equiv.Set.univ V))
      (weightedAdjTensor H k (signlessLapWeighting H ℝ)) = H.signlessLapTensor k := by
  classical
  ext m; rw [reindexHypermatrix_apply, weightedAdjTensor_apply, weightedDiagTensor_apply,
    weightedEdgeTensor_apply, signlessLapTensor_apply, degTensor_def,
    Hypermatrix.diagonalTensor_apply, adjTensor_apply, range_coe_comp_univ_symm hV]
  congr 1; by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte, signlessLapWeighting_vertex]
    by_cases hm : ∀ j : Fin k, m j = m ⟨0, hk⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ((forall_eq_univ_symm_iff hV hk m).mpr hm)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hm).elim]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm ((forall_eq_univ_symm_iff hV hk m).mp h)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
  · simp [hk]

section FiniteBridges
variable [Fintype V]

/-- Complex eigenvalue equivalence with `H.adjTensor k` when `V(H) = Set.univ`. -/
theorem isEigenvalue_toComplex_weightedAdjTensor_unweightedWeighting_iff (hV : V(H) = Set.univ)
    [Fintype V(H)] (k : ℕ) (μ : ℂ) :
    ((weightedAdjTensor H k (unweightedWeighting V ℝ)).toComplex).IsEigenvalue μ ↔
      ((H.adjTensor k).toComplex).IsEigenvalue μ := by
  rw [← reindexHypermatrix_weightedAdjTensor_unweightedWeighting hV k,
    toComplex_reindexHypermatrix, isEigenvalue_reindexHypermatrix_iff]

/-- Spectral radius equality with `H.spectralRadius k` when `V(H) = Set.univ`. -/
theorem spectralRadius_weightedAdjTensor_unweightedWeighting (hV : V(H) = Set.univ) [Fintype V(H)]
    (k : ℕ) :
    (weightedAdjTensor H k (unweightedWeighting V ℝ)).spectralRadius = H.spectralRadius k := by
  rw [spectralRadius_def, ← reindexHypermatrix_weightedAdjTensor_unweightedWeighting hV k,
    spectralRadius_reindexHypermatrix]

/-- Complex eigenvalue equivalence with `H.lapTensor k` when `V(H) = Set.univ`. -/
theorem isEigenvalue_toComplex_weightedAdjTensor_lapWeighting_iff (hV : V(H) = Set.univ)
    [Fintype V(H)] (k : ℕ) (μ : ℂ) :
    ((weightedAdjTensor H k (lapWeighting H ℝ)).toComplex).IsEigenvalue μ ↔
      ((H.lapTensor k).toComplex).IsEigenvalue μ := by
  rw [← reindexHypermatrix_weightedAdjTensor_lapWeighting hV k, toComplex_reindexHypermatrix,
    isEigenvalue_reindexHypermatrix_iff]

/-- Spectral radius equality with `H.lapSpectralRadius k` when `V(H) = Set.univ`. -/
theorem spectralRadius_weightedAdjTensor_lapWeighting (hV : V(H) = Set.univ) [Fintype V(H)]
    (k : ℕ) :
    (weightedAdjTensor H k (lapWeighting H ℝ)).spectralRadius = H.lapSpectralRadius k := by
  rw [lapSpectralRadius_def, ← reindexHypermatrix_weightedAdjTensor_lapWeighting hV k,
    spectralRadius_reindexHypermatrix]

/-- Complex eigenvalue equivalence with `H.signlessLapTensor k` when `V(H) = Set.univ`. -/
theorem isEigenvalue_toComplex_weightedAdjTensor_signlessLapWeighting_iff (hV : V(H) = Set.univ)
    [Fintype V(H)] (k : ℕ) (μ : ℂ) :
    ((weightedAdjTensor H k (signlessLapWeighting H ℝ)).toComplex).IsEigenvalue μ ↔
      ((H.signlessLapTensor k).toComplex).IsEigenvalue μ := by
  rw [← reindexHypermatrix_weightedAdjTensor_signlessLapWeighting hV k,
    toComplex_reindexHypermatrix, isEigenvalue_reindexHypermatrix_iff]

/-- Spectral radius equality with `H.signlessLapSpectralRadius k` when `V(H) = Set.univ`. -/
theorem spectralRadius_weightedAdjTensor_signlessLapWeighting (hV : V(H) = Set.univ)
    [Fintype V(H)] (k : ℕ) :
    (weightedAdjTensor H k (signlessLapWeighting H ℝ)).spectralRadius =
      H.signlessLapSpectralRadius k := by
  rw [signlessLapSpectralRadius_def,
    ← reindexHypermatrix_weightedAdjTensor_signlessLapWeighting hV k,
    spectralRadius_reindexHypermatrix]

end FiniteBridges
end SpectralTensorBridges

end Papers.arxiv_2203_15339
