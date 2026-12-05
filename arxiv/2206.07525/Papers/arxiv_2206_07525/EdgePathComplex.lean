module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction

/-!
# Simplicial Edge-Path Group and Lovász's Neighborhood Complex

Under standard Lean axioms, this module formalizes the simplicial edge-path group
$\mathcal{E}(X, v_0)$, its isomorphism with the topological fundamental group
$\pi_1(|X|, v_0)$ of the weak geometric realization of an arbitrary abstract simplicial complex,
and the topological connectedness theory of Lovász's neighborhood complex $\mathcal{N}(G)$ from
Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles* (`arXiv:2206.07525v1`).

All definitions and theorems apply to arbitrary (possibly infinite) vertex types without
decidability or finiteness hypotheses unless stated explicitly.

## Main declarations

* Simplicial edge paths and equivalence: `EdgePath`, `EdgePath.single`, `EdgePath.length`,
  `EdgePath.append`, `EdgePath.reverse`, `EdgePathStep`, `EdgePathEquiv`,
  `edgePathEquiv_iff_reflTransGen`, `EdgePathEquiv.ind_ins`, `edgePathSetoid`,
  `EdgePathGroupoid`, `EdgePathGroup`.
* Edge-path group isomorphism and realization connectivity: `edgePathToFundamentalGroupoid`,
  `edgePathGroupoidHomEquiv`, `edgePathGroupMulEquiv`,
  `pathConnectedSpace_realization_iff_edgePath`, `connectedSpace_realization_iff_edgePath`.
* Lovász's neighborhood complex: `neighborhoodPrecomplex`, `mem_neighborhoodPrecomplex_iff`,
  `neighborhoodComplex`, `neighborhoodComplexRealizationHomeomorph`,
  `mem_neighborhoodPrecomplex_top_iff`,
  `pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite`,
  `connectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite`,
  `pathConnectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite`,
  `connectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite`,
  `connectedSpace_neighborhoodPrecomplex_iff`, `witnessK3DisjointK1`,
  `connectedSpace_neighborhoodPrecomplex_witnessK3DisjointK1`.

## Source correspondence

* `main.tex`, Section 1.2 (lines 205–210) and Section 6
  (lines 933–950):
  * Neighborhood complex $\mathcal{N}(G)$ and $\mathcal{N}(K_n)$ example (lines 934–935):
    `neighborhoodPrecomplex`, `neighborhoodComplex`, `mem_neighborhoodPrecomplex_top_iff`.
  * Connectedness characterization of $|\mathcal{N}(G)|$ (line 936):
    `pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite`,
    `connectedSpace_neighborhoodPrecomplex_iff`, `witnessK3DisjointK1`.
  * Edge paths, `(Ins1)`/`(Del1)`/`(Ins2)`/`(Del2)`, and
    $\mathcal{E}(X, v_0) \simeq \pi_1(|X|, v_0)$ (lines 942–950):
    `EdgePath`, `EdgePathStep`, `EdgePathEquiv`, `EdgePathGroup`, `edgePathGroupMulEquiv`.

## Formalization notes

* Section 6, line 936 (`arXiv:2206.07525v1`): the remark states without qualification that
  $|\mathcal{N}(G)|$ is connected if and only if $G$ is connected and non-bipartite. Because
  isolated vertices belong to no simplex of $\mathcal{N}(G)$, adding an isolated vertex leaves
  $|\mathcal{N}(G)|$ homeomorphic while disconnecting $G$: for $G = K_3 \sqcup K_1$
  (`witnessK3DisjointK1`), $|\mathcal{N}(G)|$ is connected even though $G$ is disconnected
  (`connectedSpace_neighborhoodPrecomplex_witnessK3DisjointK1`). Under the hypothesis that $G$
  has no isolated vertices (`∀ v, ∃ w, G.Adj v w`), the equivalence holds
  (`connectedSpace_neighborhoodPrecomplex_iff`); the forward direction needed in Section 6
  (`G.Connected` and `¬ G.IsBipartite` imply connectedness of $|\mathcal{N}(G)|$) holds
  unconditionally (`connectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_07525

open CategoryTheory Set Topology SimpleGraph

/-! ### 1. Simplicial Edge Paths, Equivalence Steps, and the Edge-Path Group -/

section EdgePath

variable {V : Type*}

/-- Every vertex lies in a singleton face of an abstract simplicial complex. -/
lemma inSameSimplex_refl (X : AbstractSimplicialComplex V) (u : V) : ∃ σ ∈ X, u ∈ σ ∧ u ∈ σ :=
  ⟨{u}, X.singleton_mem u, Finset.mem_singleton_self u, Finset.mem_singleton_self u⟩

/-- Symmetry of the common-simplex relation on pairs of vertices. -/
lemma inSameSimplex_symm {X : AbstractSimplicialComplex V} {u v : V}
    (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) : ∃ σ ∈ X, v ∈ σ ∧ u ∈ σ :=
  let ⟨σ, hσ, hu, hv⟩ := h; ⟨σ, hσ, hv, hu⟩

/-- First-and-second projection of three vertices in a common simplex. -/
lemma inSameSimplex_fst_snd {X : AbstractSimplicialComplex V} {x y z : V}
    (h : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ :=
  let ⟨σ, hσ, hx, hy, _⟩ := h; ⟨σ, hσ, hx, hy⟩

/-- Second-and-third projection of three vertices in a common simplex. -/
lemma inSameSimplex_snd_trd {X : AbstractSimplicialComplex V} {x y z : V}
    (h : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) : ∃ σ ∈ X, y ∈ σ ∧ z ∈ σ :=
  let ⟨σ, hσ, _, hy, hz⟩ := h; ⟨σ, hσ, hy, hz⟩

/-- First-and-third projection of three vertices in a common simplex. -/
lemma inSameSimplex_fst_trd {X : AbstractSimplicialComplex V} {x y z : V}
    (h : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) : ∃ σ ∈ X, x ∈ σ ∧ z ∈ σ :=
  let ⟨σ, hσ, hx, _, hz⟩ := h; ⟨σ, hσ, hx, hz⟩

/-- Two vertices lie in a common simplex of `X` if and only if `{u, v} ∈ X`. -/
lemma exists_mem_and_mem_iff_pair_mem [DecidableEq V] {X : AbstractSimplicialComplex V}
    {u v : V} : (∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) ↔ ({u, v} : Finset V) ∈ X :=
  ⟨fun ⟨σ, hσ, hu, hv⟩ ↦ (X.isRelLowerSet_faces hσ).2
    (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩) ⟨u, by simp⟩,
    fun h ↦ ⟨{u, v}, h, by simp, by simp⟩⟩

/-- Three vertices lie in a common simplex of `X` if and only if `{x, y, z} ∈ X`. -/
lemma exists_mem_three_iff_triple_mem [DecidableEq V] {X : AbstractSimplicialComplex V}
    {x y z : V} : (∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) ↔ ({x, y, z} : Finset V) ∈ X :=
  ⟨fun ⟨σ, hσ, hx, hy, hz⟩ ↦ (X.isRelLowerSet_faces hσ).2
    (Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr
      ⟨hy, Finset.singleton_subset_iff.mpr hz⟩⟩) ⟨x, by simp⟩,
    fun h ↦ ⟨{x, y, z}, h, by simp, by simp, by simp⟩⟩

/-- An edge path in an abstract simplicial complex `X` from vertex `u` to vertex `v`: a finite
sequence of vertices $v_0 v_1 \cdots v_k$ with $v_0 = u$, $v_k = v$, such that $v_i$ and $v_{i+1}$
lie in a common simplex of `X` for every $i < k$. -/
inductive EdgePath (X : AbstractSimplicialComplex V) : V → V → Type _
  | nil {u : V} : EdgePath X u u
  | cons {u v w : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) (P : EdgePath X v w) : EdgePath X u w

namespace EdgePath

variable {X : AbstractSimplicialComplex V}

/-- A single-step edge path between two vertices lying in a common simplex of `X`. -/
@[expose] def single {u v : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) : EdgePath X u v := .cons h .nil

/-- Definitional unfolding of `EdgePath.single`. -/
lemma single_def {u v : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) :
    single h = EdgePath.cons h EdgePath.nil := rfl

/-- The number of steps in an edge path. -/
@[expose] def length : ∀ {u v : V}, EdgePath X u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ P => P.length + 1

/-- Definitional unfolding of `EdgePath.length`. -/
lemma length_def {u v : V} (P : EdgePath X u v) :
    P.length = EdgePath.rec 0 (fun _ _ ih ↦ ih + 1) P := by induction P <;> simp [length, *]

@[simp, grind =] lemma length_nil {X : AbstractSimplicialComplex V} {u : V} :
    (EdgePath.nil : EdgePath X u u).length = 0 := rfl
@[simp, grind =] lemma length_cons {u v w : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) (P : EdgePath X v w) :
    (EdgePath.cons h P).length = P.length + 1 := rfl
@[simp, grind =] lemma length_single {u v : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) :
    (single h).length = 1 := rfl

/-- Concatenation of two compatible edge paths. -/
@[expose] def append : ∀ {u v w : V}, EdgePath X u v → EdgePath X v w → EdgePath X u w
  | _, _, _, .nil, Q => Q
  | _, _, _, .cons h P, Q => .cons h (P.append Q)

/-- Definitional unfolding of `EdgePath.append`. -/
lemma append_def {u v w : V} (P : EdgePath X u v) (Q : EdgePath X v w) :
    P.append Q = EdgePath.rec (motive := fun a b _ ↦ EdgePath X b w → EdgePath X a w)
      (fun R ↦ R) (fun h _ ih R ↦ EdgePath.cons h (ih R)) P Q := by
  induction P <;> simp [append, *]

@[simp, grind =] lemma nil_append {u v : V} (Q : EdgePath X u v) : EdgePath.nil.append Q = Q := rfl
@[simp, grind =] lemma cons_append {u v w z : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) (P : EdgePath X v w)
    (Q : EdgePath X w z) : (EdgePath.cons h P).append Q = EdgePath.cons h (P.append Q) := rfl
@[simp, grind =] lemma single_append {u v w : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ)
    (Q : EdgePath X v w) : (single h).append Q = EdgePath.cons h Q := rfl

@[simp, grind =] lemma append_nil : ∀ {u v : V} (P : EdgePath X u v), P.append EdgePath.nil = P
  | _, _, .nil => rfl
  | _, _, .cons _ P => congrArg (EdgePath.cons _) (append_nil P)

@[simp, grind =] lemma append_assoc : ∀ {u v w z : V} (P : EdgePath X u v) (Q : EdgePath X v w)
    (R : EdgePath X w z), (P.append Q).append R = P.append (Q.append R)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ P, Q, R => congrArg (EdgePath.cons _) (append_assoc P Q R)

@[simp, grind =] lemma length_append : ∀ {u v w : V} (P : EdgePath X u v) (Q : EdgePath X v w),
    (P.append Q).length = P.length + Q.length
  | _, _, _, .nil, _ => by simp
  | _, _, _, .cons _ P, Q => by simp [length_append P Q, Nat.add_right_comm]

/-- Reversal of an edge path. -/
@[expose] def reverse : ∀ {u v : V}, EdgePath X u v → EdgePath X v u
  | _, _, .nil => .nil
  | _, _, .cons h P => P.reverse.append (single (inSameSimplex_symm h))

/-- Definitional unfolding of `EdgePath.reverse`. -/
lemma reverse_def {u v : V} (P : EdgePath X u v) :
    P.reverse = EdgePath.rec EdgePath.nil
      (fun h _ ih ↦ ih.append (single (inSameSimplex_symm h))) P := by
  induction P <;> simp [reverse, *]

@[simp, grind =] lemma reverse_nil {X : AbstractSimplicialComplex V} {u : V} :
    (EdgePath.nil : EdgePath X u u).reverse = EdgePath.nil := rfl
@[simp, grind =] lemma reverse_cons {u v w : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) (P : EdgePath X v w) :
    (EdgePath.cons h P).reverse = P.reverse.append (single (inSameSimplex_symm h)) := rfl
@[simp, grind =] lemma reverse_single {u v : V} (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) :
    (single h).reverse = single (inSameSimplex_symm h) := rfl

@[simp, grind =] lemma reverse_append : ∀ {u v w : V} (P : EdgePath X u v) (Q : EdgePath X v w),
    (P.append Q).reverse = Q.reverse.append P.reverse
  | _, _, _, .nil, _ => by simp
  | _, _, _, .cons _ P, Q => by simp [reverse_append P Q]

@[simp, grind =] lemma reverse_reverse : ∀ {u v : V} (P : EdgePath X u v), P.reverse.reverse = P
  | _, _, .nil => rfl
  | _, _, .cons _ P => by simp [reverse_reverse P]

@[simp, grind =] lemma length_reverse : ∀ {u v : V} (P : EdgePath X u v),
    P.reverse.length = P.length
  | _, _, .nil => rfl
  | _, _, .cons _ P => by simp [length_reverse P]

end EdgePath

/-- Elementary equivalence steps on simplicial edge paths with fixed endpoints `u` and `v`:
* `ins1` / `del1`: insert or delete a repeated vertex $x x$ along the path,
* `ins2` / `del2`: replace $x z$ by $x y z$ (or vice versa) when $x, y, z$ share a face of `X`. -/
inductive EdgePathStep {X : AbstractSimplicialComplex V} :
    ∀ {u v : V}, EdgePath X u v → EdgePath X u v → Prop
  | ins1 {u v x : V} (P₁ : EdgePath X u x) (P₂ : EdgePath X x v) :
      EdgePathStep (P₁.append P₂) (P₁.append (EdgePath.cons (inSameSimplex_refl X x) P₂))
  | del1 {u v x : V} (P₁ : EdgePath X u x) (P₂ : EdgePath X x v) :
      EdgePathStep (P₁.append (EdgePath.cons (inSameSimplex_refl X x) P₂)) (P₁.append P₂)
  | ins2 {u v x y z : V} (P₁ : EdgePath X u x) (P₂ : EdgePath X z v)
      (h : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) :
      EdgePathStep (P₁.append (EdgePath.cons (inSameSimplex_fst_trd h) P₂))
        (P₁.append (EdgePath.cons (inSameSimplex_fst_snd h)
          (EdgePath.cons (inSameSimplex_snd_trd h) P₂)))
  | del2 {u v x y z : V} (P₁ : EdgePath X u x) (P₂ : EdgePath X z v)
      (h : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) :
      EdgePathStep (P₁.append (EdgePath.cons (inSameSimplex_fst_snd h)
          (EdgePath.cons (inSameSimplex_snd_trd h) P₂)))
        (P₁.append (EdgePath.cons (inSameSimplex_fst_trd h) P₂))

lemma EdgePathStep.symm {X : AbstractSimplicialComplex V} {u v : V}
    {P Q : EdgePath X u v} (h : EdgePathStep P Q) : EdgePathStep Q P := by
  cases h with
  | ins1 P₁ P₂ => exact .del1 P₁ P₂
  | del1 P₁ P₂ => exact .ins1 P₁ P₂
  | ins2 P₁ P₂ h => exact .del2 P₁ P₂ h
  | del2 P₁ P₂ h => exact .ins2 P₁ P₂ h

lemma EdgePathStep.append_left {X : AbstractSimplicialComplex V} {u v w : V}
    (R : EdgePath X u v) {P Q : EdgePath X v w} (h : EdgePathStep P Q) :
    EdgePathStep (R.append P) (R.append Q) := by
  cases h with
  | ins1 _ _ => rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]; exact .ins1 _ _
  | del1 _ _ => rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]; exact .del1 _ _
  | ins2 _ _ h => rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]; exact .ins2 _ _ h
  | del2 _ _ h => rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]; exact .del2 _ _ h

lemma EdgePathStep.append_right {X : AbstractSimplicialComplex V} {u v w : V}
    {P Q : EdgePath X u v} (h : EdgePathStep P Q) (R : EdgePath X v w) :
    EdgePathStep (P.append R) (Q.append R) := by
  cases h with
  | ins1 P₁ P₂ => rw [EdgePath.append_assoc, EdgePath.append_assoc]; exact .ins1 P₁ (P₂.append R)
  | del1 P₁ P₂ => rw [EdgePath.append_assoc, EdgePath.append_assoc]; exact .del1 P₁ (P₂.append R)
  | ins2 P₁ P₂ h =>
    rw [EdgePath.append_assoc, EdgePath.append_assoc]; exact .ins2 P₁ (P₂.append R) h
  | del2 P₁ P₂ h =>
    rw [EdgePath.append_assoc, EdgePath.append_assoc]; exact .del2 P₁ (P₂.append R) h

/-- Equivalence of simplicial edge paths, defined as the symmetric-reflexive-transitive closure of
`EdgePathStep`. -/
@[expose] def EdgePathEquiv {X : AbstractSimplicialComplex V} {u v : V}
    (P Q : EdgePath X u v) : Prop :=
  Relation.EqvGen EdgePathStep P Q

/-- Definitional unfolding of `EdgePathEquiv`. -/
lemma edgePathEquiv_def {X : AbstractSimplicialComplex V} {u v : V} (P Q : EdgePath X u v) :
    EdgePathEquiv P Q ↔ Relation.EqvGen EdgePathStep P Q := Iff.rfl

private lemma reflTransGen_edgePathStep_symm {X : AbstractSimplicialComplex V} {u v : V}
    {P Q : EdgePath X u v} (h : Relation.ReflTransGen EdgePathStep P Q) :
    Relation.ReflTransGen EdgePathStep Q P := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

/-- Because `EdgePathStep` is symmetric, `EdgePathEquiv` coincides with
`Relation.ReflTransGen EdgePathStep`. -/
theorem edgePathEquiv_iff_reflTransGen {X : AbstractSimplicialComplex V} {u v : V}
    {P Q : EdgePath X u v} :
    EdgePathEquiv P Q ↔ Relation.ReflTransGen EdgePathStep P Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ h => exact .single h
    | refl => exact .refl
    | symm _ _ _ ih => exact reflTransGen_edgePathStep_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

namespace EdgePathEquiv

variable {X : AbstractSimplicialComplex V}

lemma of_step {u v : V} {P Q : EdgePath X u v} (h : EdgePathStep P Q) : EdgePathEquiv P Q :=
  Relation.EqvGen.rel _ _ h

@[refl] lemma refl {u v : V} (P : EdgePath X u v) : EdgePathEquiv P P := Relation.EqvGen.refl P
@[symm] lemma symm {u v : V} {P Q : EdgePath X u v} (h : EdgePathEquiv P Q) : EdgePathEquiv Q P :=
  Relation.EqvGen.symm _ _ h
@[trans] lemma trans {u v : V} {P Q R : EdgePath X u v}
    (h₁ : EdgePathEquiv P Q) (h₂ : EdgePathEquiv Q R) : EdgePathEquiv P R :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Elimination principle for `EdgePathEquiv` requiring only `ins1` and `ins2`. -/
theorem ind_ins {u v : V} {R : EdgePath X u v → EdgePath X u v → Prop}
    (hrefl : ∀ P, R P P) (hsymm : ∀ {P Q}, R P Q → R Q P)
    (htrans : ∀ {P Q S}, R P Q → R Q S → R P S)
    (hins1 : ∀ {x : V} (P₁ : EdgePath X u x) (P₂ : EdgePath X x v),
      R (P₁.append P₂) (P₁.append (EdgePath.cons (inSameSimplex_refl X x) P₂)))
    (hins2 : ∀ {x y z : V} (P₁ : EdgePath X u x) (P₂ : EdgePath X z v)
      (h : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ),
      R (P₁.append (EdgePath.cons (inSameSimplex_fst_trd h) P₂))
        (P₁.append (EdgePath.cons (inSameSimplex_fst_snd h)
          (EdgePath.cons (inSameSimplex_snd_trd h) P₂))))
    {P Q : EdgePath X u v} (hPQ : EdgePathEquiv P Q) : R P Q := by
  induction hPQ with
  | rel _ _ hstep =>
    cases hstep with
    | ins1 P₁ P₂ => exact hins1 P₁ P₂
    | del1 P₁ P₂ => exact hsymm (hins1 P₁ P₂)
    | ins2 P₁ P₂ h => exact hins2 P₁ P₂ h
    | del2 P₁ P₂ h => exact hsymm (hins2 P₁ P₂ h)
  | refl P => exact hrefl P
  | symm _ _ _ ih => exact hsymm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact htrans ih₁ ih₂

lemma append_left {u v w : V} (R : EdgePath X u v) {P Q : EdgePath X v w}
    (h : EdgePathEquiv P Q) : EdgePathEquiv (R.append P) (R.append Q) := by
  rw [edgePathEquiv_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left R)

lemma append_right {u v w : V} {P Q : EdgePath X u v} (h : EdgePathEquiv P Q)
    (R : EdgePath X v w) : EdgePathEquiv (P.append R) (Q.append R) := by
  rw [edgePathEquiv_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right R)

lemma append {u v w : V} {P₁ P₂ : EdgePath X u v} {Q₁ Q₂ : EdgePath X v w}
    (hP : EdgePathEquiv P₁ P₂) (hQ : EdgePathEquiv Q₁ Q₂) :
    EdgePathEquiv (P₁.append Q₁) (P₂.append Q₂) :=
  (hP.append_right Q₁).trans (hQ.append_left P₂)

lemma reverse {u v : V} {P Q : EdgePath X u v} (h : EdgePathEquiv P Q) :
    EdgePathEquiv P.reverse Q.reverse := by
  refine ind_ins (R := fun A B ↦ EdgePathEquiv A.reverse B.reverse)
    (fun _ ↦ refl _) (fun h' ↦ h'.symm) (fun h₁ h₂ ↦ h₁.trans h₂)
    (fun P₁ P₂ ↦ ?_) (fun P₁ P₂ ⟨σ, hσ, hx, hy, hz⟩ ↦ ?_) h
  · simpa only [EdgePath.reverse_append, EdgePath.reverse_cons, EdgePath.append_assoc,
      EdgePath.cons_append, EdgePath.single_append] using
      of_step (EdgePathStep.ins1 P₂.reverse P₁.reverse)
  · simpa only [EdgePath.reverse_append, EdgePath.reverse_cons, EdgePath.append_assoc,
      EdgePath.cons_append, EdgePath.single_append] using
      of_step (EdgePathStep.ins2 P₂.reverse P₁.reverse ⟨σ, hσ, hz, hy, hx⟩)

/-- Concatenating an edge path with its reversal reduces to `nil` via `del2` and `del1`. -/
theorem append_reverse_nil : ∀ {u v : V} (P : EdgePath X u v),
    EdgePathEquiv (P.append P.reverse) EdgePath.nil
  | _, _, .nil => refl _
  | u, _, .cons ⟨σ, hσ, hu, hv⟩ P => by
    change EdgePathEquiv (((EdgePath.single ⟨σ, hσ, hu, hv⟩).append P).append
      (P.reverse.append (EdgePath.single ⟨σ, hσ, hv, hu⟩))) EdgePath.nil
    rw [EdgePath.append_assoc, ← EdgePath.append_assoc P]
    refine (append_left _ ((append_reverse_nil P).append_right _)).trans ?_
    exact (of_step (EdgePathStep.del2 .nil .nil ⟨σ, hσ, hu, hv, hu⟩)).trans
      (of_step (EdgePathStep.del1 .nil .nil))

/-- Concatenating the reversal of an edge path with the path itself reduces to `nil`. -/
theorem reverse_append_nil {u v : V} (P : EdgePath X u v) :
    EdgePathEquiv (P.reverse.append P) EdgePath.nil := by
  simpa only [EdgePath.reverse_reverse] using append_reverse_nil P.reverse

end EdgePathEquiv

/-- The setoid on `EdgePath X u v` given by `EdgePathEquiv`. -/
@[expose] def edgePathSetoid (X : AbstractSimplicialComplex V) (u v : V) :
    Setoid (EdgePath X u v) where
  r := EdgePathEquiv
  iseqv := ⟨EdgePathEquiv.refl, EdgePathEquiv.symm, EdgePathEquiv.trans⟩

@[simp, grind =]
lemma edgePathSetoid_rel {X : AbstractSimplicialComplex V} {u v : V} (P Q : EdgePath X u v) :
    (edgePathSetoid X u v).r P Q ↔ EdgePathEquiv P Q := Iff.rfl

/-- The edge-path groupoid of an abstract simplicial complex `X`, with objects wrapping vertices of
`V` and morphisms given by equivalence classes of simplicial edge paths. -/
@[ext]
structure EdgePathGroupoid (X : AbstractSimplicialComplex V) where
  /-- Underlying vertex of an object in the edge-path groupoid. -/
  as : V

namespace EdgePathGroupoid

variable {X : AbstractSimplicialComplex V}

instance : Groupoid (EdgePathGroupoid X) where
  Hom a b := Quotient (edgePathSetoid X a.as b.as)
  id a := Quotient.mk (edgePathSetoid X a.as a.as) EdgePath.nil
  comp := Quotient.lift₂ (fun P Q ↦ Quotient.mk (edgePathSetoid X _ _) (P.append Q))
    fun _ _ _ _ hP hQ ↦ Quotient.sound (hP.append hQ)
  id_comp := by rintro _ _ ⟨P⟩; rfl
  comp_id := by rintro _ _ ⟨P⟩; exact congrArg (Quotient.mk _) P.append_nil
  assoc := by rintro _ _ _ _ ⟨P⟩ ⟨Q⟩ ⟨R⟩; exact congrArg (Quotient.mk _) (P.append_assoc Q R)
  inv := Quotient.lift (fun P ↦ Quotient.mk (edgePathSetoid X _ _) P.reverse)
    fun _ _ hP ↦ Quotient.sound hP.reverse
  inv_comp := by rintro _ _ ⟨P⟩; exact Quotient.sound (EdgePathEquiv.reverse_append_nil P)
  comp_inv := by rintro _ _ ⟨P⟩; exact Quotient.sound (EdgePathEquiv.append_reverse_nil P)

/-- Morphism in `EdgePathGroupoid X` represented by an `EdgePath`. -/
abbrev ofPath {u v : V} (P : EdgePath X u v) :
    (⟨u⟩ : EdgePathGroupoid X) ⟶ (⟨v⟩ : EdgePathGroupoid X) :=
  Quotient.mk (edgePathSetoid X u v) P

@[simp, grind =] lemma ofPath_nil {X : AbstractSimplicialComplex V} (u : V) :
    ofPath (EdgePath.nil : EdgePath X u u) = 𝟙 (⟨u⟩ : EdgePathGroupoid X) := rfl
@[simp, grind =] lemma ofPath_append {u v w : V} (P : EdgePath X u v) (Q : EdgePath X v w) :
    ofPath (P.append Q) = ofPath P ≫ ofPath Q := rfl
@[simp, grind =] lemma ofPath_reverse {u v : V} (P : EdgePath X u v) :
    ofPath P.reverse = CategoryTheory.inv (ofPath P) := by rw [← Groupoid.inv_eq_inv]; rfl

end EdgePathGroupoid

/-- The simplicial edge-path group $\mathcal{E}(X, v_0)$ of an abstract simplicial complex `X`
based at `v₀ : V`, with multiplication given by path concatenation `EdgePath.append`, identity
`⟦EdgePath.nil⟧`, and inverse `⟦P.reverse⟧`. -/
abbrev EdgePathGroup (X : AbstractSimplicialComplex V) (v₀ : V) : Type _ :=
  Quotient (edgePathSetoid X v₀ v₀)

namespace EdgePathGroup

variable {X : AbstractSimplicialComplex V} {v₀ : V}

instance : Group (EdgePathGroup X v₀) where
  one := Quotient.mk (edgePathSetoid X v₀ v₀) EdgePath.nil
  mul := Quotient.lift₂ (fun P Q ↦ Quotient.mk (edgePathSetoid X v₀ v₀) (P.append Q))
    fun _ _ _ _ hP hQ ↦ Quotient.sound (hP.append hQ)
  inv := Quotient.lift (fun P ↦ Quotient.mk (edgePathSetoid X v₀ v₀) P.reverse)
    fun _ _ hP ↦ Quotient.sound hP.reverse
  one_mul := by rintro ⟨P⟩; rfl
  mul_one := by rintro ⟨P⟩; exact congrArg (Quotient.mk _) P.append_nil
  mul_assoc := by rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩; exact congrArg (Quotient.mk _) (P.append_assoc Q R)
  inv_mul_cancel := by rintro ⟨P⟩; exact Quotient.sound (EdgePathEquiv.reverse_append_nil P)

/-- Construct an element of `EdgePathGroup X v₀` from a closed edge path at `v₀`. -/
abbrev mk (P : EdgePath X v₀ v₀) : EdgePathGroup X v₀ := Quotient.mk (edgePathSetoid X v₀ v₀) P

lemma one_def : (1 : EdgePathGroup X v₀) = Quotient.mk (edgePathSetoid X v₀ v₀) EdgePath.nil := rfl
@[grind =] lemma mk_nil {X : AbstractSimplicialComplex V} {v₀ : V} :
    mk (EdgePath.nil : EdgePath X v₀ v₀) = 1 := rfl
@[grind =] lemma mk_append (P Q : EdgePath X v₀ v₀) : mk (P.append Q) = mk P * mk Q := rfl
@[grind =] lemma mk_reverse (P : EdgePath X v₀ v₀) : mk P.reverse = (mk P)⁻¹ := rfl

end EdgePathGroup

end EdgePath

/-! ### 2. Isomorphism $\mathcal{E}(X, v_0) \simeq* \pi_1(|X|, v_0)$ -/

section Isomorphism

open AbstractSimplicialComplex

variable {V : Type*}

private noncomputable abbrev homMk {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (p : _root_.Path a b) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  FundamentalGroupoid.fromPath (_root_.Path.Homotopic.Quotient.mk p)

private lemma homMk_trans {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (p : _root_.Path a b) (q : _root_.Path b c) : homMk p ≫ homMk q = homMk (p.trans q) :=
  (_root_.Path.Homotopic.Quotient.mk_trans p q).symm

private noncomputable def simplexSeg {σ : Finset V} (a b : StandardSimplex σ) :
    _root_.Path a b where
  toFun t := StandardSimplex.lineMap a b t
  continuous_toFun := continuous_induced_rng.mpr <| continuous_pi fun v ↦ by
    refine (show Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * a.1 v + (t : ℝ) * b.1 v
      by fun_prop).congr fun t ↦ ?_
    simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  source' := StandardSimplex.lineMap_zero a b
  target' := StandardSimplex.lineMap_one a b

private lemma simplexSeg_val {σ : Finset V} (a b : StandardSimplex σ) (t : unitInterval) :
    (simplexSeg a b t : V →₀ ℝ) = (1 - (t : ℝ)) • (a : V →₀ ℝ) + (t : ℝ) • (b : V →₀ ℝ) := by
  change (StandardSimplex.lineMap a b t : V →₀ ℝ) = _
  rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]

private lemma standardSimplex_paths_homotopic {σ : Finset V} {a b : StandardSimplex σ}
    (p q : _root_.Path a b) : p.Homotopic q :=
  ⟨{ toFun := fun st ↦ StandardSimplex.lineMap (p st.2) (q st.2) st.1
     continuous_toFun := continuous_induced_rng.mpr <| continuous_pi fun v ↦ by
       have hdom : Continuous fun x : StandardSimplex σ ↦ (x.1 : V → ℝ) := continuous_induced_dom
       have hp : Continuous fun st : unitInterval × unitInterval ↦ (p st.2).1 v :=
         (continuous_apply v).comp (hdom.comp (p.continuous.comp continuous_snd))
       have hq : Continuous fun st : unitInterval × unitInterval ↦ (q st.2).1 v :=
         (continuous_apply v).comp (hdom.comp (q.continuous.comp continuous_snd))
       have hs : Continuous fun st : unitInterval × unitInterval ↦ (st.1 : ℝ) :=
         continuous_subtype_val.comp continuous_fst
       refine (show Continuous fun st : unitInterval × unitInterval ↦
           (1 - (st.1 : ℝ)) * (p st.2).1 v + (st.1 : ℝ) * (q st.2).1 v from
         ((continuous_const.sub hs).mul hp).add (hs.mul hq)).congr fun st ↦ ?_
       simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
     map_zero_left := fun t ↦ StandardSimplex.lineMap_zero (p t) (q t)
     map_one_left := fun t ↦ StandardSimplex.lineMap_one (p t) (q t)
     prop' := fun _ _ ht ↦ by rcases ht with rfl | rfl <;> simp [StandardSimplex.lineMap_same] }⟩

private noncomputable def liftToStandardSimplex {X : AbstractSimplicialComplex V}
    (x : X.Realization) {σ : Finset V} (hx : x.1.support ⊆ σ) : StandardSimplex σ :=
  ⟨x.1, by
    classical
    rw [Finset.coe_image, mem_standardSimplex_iff]
    exact ⟨Realization.nonneg X x, Realization.sum_eq_one X x, hx⟩⟩

private noncomputable def realizationSeg {X : AbstractSimplicialComplex V}
    {x y : X.Realization} (h : ∃ σ ∈ X, x.1.support ⊆ σ ∧ y.1.support ⊆ σ) : _root_.Path x y :=
  let ⟨hσ, hx, hy⟩ := h.choose_spec
  ((simplexSeg (liftToStandardSimplex x hx) (liftToStandardSimplex y hy)).map
    (continuous_faceInclusion X ⟨h.choose, hσ⟩)).cast
    (Subtype.ext (faceInclusion_val X ⟨h.choose, hσ⟩ _)).symm
    (Subtype.ext (faceInclusion_val X ⟨h.choose, hσ⟩ _)).symm

@[simp]
private lemma realizationSeg_val {X : AbstractSimplicialComplex V} {x y : X.Realization}
    (h : ∃ σ ∈ X, x.1.support ⊆ σ ∧ y.1.support ⊆ σ) (t : unitInterval) :
    (realizationSeg h t).1 = (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 := by
  change (faceInclusion X ⟨h.choose, h.choose_spec.1⟩
    (StandardSimplex.lineMap (liftToStandardSimplex x h.choose_spec.2.1)
      (liftToStandardSimplex y h.choose_spec.2.2) t)).1 = _
  rw [faceInclusion_val, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]; rfl

private lemma realizationSeg_refl {X : AbstractSimplicialComplex V} (x : X.Realization)
    (h : ∃ σ ∈ X, x.1.support ⊆ σ ∧ x.1.support ⊆ σ) : realizationSeg h = _root_.Path.refl x := by
  ext t v
  rw [realizationSeg_val, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, _root_.Path.refl_apply]
  ring

private lemma realizationSeg_trans_homotopic {X : AbstractSimplicialComplex V}
    {x y z : X.Realization} {σ : Finset V} (hσ : σ ∈ X)
    (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ) (hz : z.1.support ⊆ σ)
    (hxy : ∃ τ ∈ X, x.1.support ⊆ τ ∧ y.1.support ⊆ τ)
    (hyz : ∃ τ ∈ X, y.1.support ⊆ τ ∧ z.1.support ⊆ τ)
    (hxz : ∃ τ ∈ X, x.1.support ⊆ τ ∧ z.1.support ⊆ τ) :
    ((realizationSeg hxy).trans (realizationSeg hyz)).Homotopic (realizationSeg hxz) := by
  let x' := liftToStandardSimplex x hx
  let y' := liftToStandardSimplex y hy
  let z' := liftToStandardSimplex z hz
  let f : C(StandardSimplex σ, X.Realization) :=
    ⟨faceInclusion X ⟨σ, hσ⟩, continuous_faceInclusion X ⟨σ, hσ⟩⟩
  have hfx : x = f x' := (Subtype.ext (faceInclusion_val X ⟨σ, hσ⟩ x')).symm
  have hfz : z = f z' := (Subtype.ext (faceInclusion_val X ⟨σ, hσ⟩ z')).symm
  have hp : (realizationSeg hxy).trans (realizationSeg hyz) =
      (((simplexSeg x' y').trans (simplexSeg y' z')).map f.continuous).cast hfx hfz := by
    ext : 1; funext t; apply Subtype.ext
    change ((realizationSeg hxy).trans (realizationSeg hyz) t).1 =
      (faceInclusion X ⟨σ, hσ⟩ (((simplexSeg x' y').trans (simplexSeg y' z')) t)).1
    rw [faceInclusion_val, _root_.Path.trans_apply, _root_.Path.trans_apply]
    split_ifs <;> rw [realizationSeg_val, simplexSeg_val] <;> rfl
  have hq : realizationSeg hxz = ((simplexSeg x' z').map f.continuous).cast hfx hfz := by
    ext : 1; funext t; apply Subtype.ext
    change (realizationSeg hxz t).1 = (faceInclusion X ⟨σ, hσ⟩ (simplexSeg x' z' t)).1
    rw [realizationSeg_val, faceInclusion_val, simplexSeg_val]; rfl
  rw [hp, hq]
  exact _root_.Path.Homotopic.Quotient.exact <| by
    rw [_root_.Path.Homotopic.Quotient.mk_cast, _root_.Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun q : _root_.Path.Homotopic.Quotient (f x') (f z') ↦ q.cast hfx hfz)
      (_root_.Path.Homotopic.Quotient.eq.mpr ((standardSimplex_paths_homotopic
        ((simplexSeg x' y').trans (simplexSeg y' z')) (simplexSeg x' z')).map f))

private lemma vertex_support_subset {X : AbstractSimplicialComplex V} {u : V} {σ : Finset V}
    (hu : u ∈ σ) : (X.vertex u).1.support ⊆ σ := by
  rw [support_vertex]; exact Finset.singleton_subset_iff.mpr hu

/-- Affine straight-line path in `X.Realization` between two vertices sharing a face. -/
noncomputable def edgeSeg {X : AbstractSimplicialComplex V} {u v : V}
    (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) : _root_.Path (X.vertex u) (X.vertex v) :=
  realizationSeg (let ⟨σ, hσ, hu, hv⟩ := h
    ⟨σ, hσ, vertex_support_subset hu, vertex_support_subset hv⟩)

/-- Continuous path in `X.Realization` realizing a simplicial edge path. -/
noncomputable def edgePathToPath {X : AbstractSimplicialComplex V} :
    ∀ {u v : V}, EdgePath X u v → _root_.Path (X.vertex u) (X.vertex v)
  | _, _, .nil => _root_.Path.refl _
  | _, _, .cons h P => (edgeSeg h).trans (edgePathToPath P)

/-- Morphism in `FundamentalGroupoid X.Realization` induced by an `EdgePath`. -/
@[expose] noncomputable def edgePathToHom {X : AbstractSimplicialComplex V} :
    ∀ {u v : V}, EdgePath X u v →
      (FundamentalGroupoid.mk (X.vertex u) ⟶ FundamentalGroupoid.mk (X.vertex v))
  | _, _, .nil => 𝟙 _
  | _, _, .cons h P =>
      FundamentalGroupoid.fromPath (_root_.Path.Homotopic.Quotient.mk (edgeSeg h)) ≫ edgePathToHom P

private lemma edgePathToHom_eq_mk_edgePathToPath {X : AbstractSimplicialComplex V} :
    ∀ {u v : V} (P : EdgePath X u v), edgePathToHom P = homMk (edgePathToPath P)
  | _, _, .nil => rfl
  | _, _, .cons _ P => by
    rw [edgePathToHom, edgePathToPath, edgePathToHom_eq_mk_edgePathToPath P, homMk_trans]

lemma edgePathToHom_append {X : AbstractSimplicialComplex V} :
    ∀ {u v w : V} (P : EdgePath X u v) (Q : EdgePath X v w),
      edgePathToHom (P.append Q) = edgePathToHom P ≫ edgePathToHom Q
  | _, _, _, .nil, _ => (Category.id_comp _).symm
  | _, _, _, .cons _ P, Q => by
    simp only [EdgePath.cons_append, edgePathToHom, edgePathToHom_append P Q, Category.assoc]

lemma edgePathToHom_eq_of_equiv {X : AbstractSimplicialComplex V} {u v : V}
    {P Q : EdgePath X u v} (hPQ : EdgePathEquiv P Q) : edgePathToHom P = edgePathToHom Q := by
  refine EdgePathEquiv.ind_ins (R := fun A B ↦ edgePathToHom A = edgePathToHom B)
    (fun _ ↦ rfl) (fun h ↦ h.symm) (fun h₁ h₂ ↦ h₁.trans h₂)
    (fun {x} P₁ P₂ ↦ ?_) (fun {x y z} P₁ P₂ ⟨σ, hσ, hx, hy, hz⟩ ↦ ?_) hPQ
  · simp only [edgePathToHom_append, edgePathToHom]
    rw [show edgeSeg (inSameSimplex_refl X x) = _root_.Path.refl (X.vertex x) from
      realizationSeg_refl _ _]
    change edgePathToHom P₁ ≫ edgePathToHom P₂ =
      edgePathToHom P₁ ≫ 𝟙 (FundamentalGroupoid.mk (X.vertex x)) ≫ edgePathToHom P₂
    rw [Category.id_comp]
  · simp only [edgePathToHom_append, edgePathToHom, ← Category.assoc]
    congr 1; rw [Category.assoc]; congr 1
    rw [homMk_trans]
    exact (Quotient.sound (realizationSeg_trans_homotopic hσ
      (vertex_support_subset hx) (vertex_support_subset hy) (vertex_support_subset hz) _ _ _)).symm

/-- Forward functor $\Phi : \mathcal{E}(X) \to \Pi_1(|X|)$ sending each vertex `v` to
`X.vertex v` and each elementary edge step to its affine straight-line path. -/
@[expose] noncomputable def edgePathToFundamentalGroupoid (X : AbstractSimplicialComplex V) :
    EdgePathGroupoid X ⥤ FundamentalGroupoid X.Realization where
  obj a := FundamentalGroupoid.mk (X.vertex a.as)
  map := Quotient.lift edgePathToHom fun _ _ h ↦ edgePathToHom_eq_of_equiv h
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨P⟩ ⟨Q⟩; exact edgePathToHom_append P Q

private theorem contractibleSpace_openStarRealization (X : AbstractSimplicialComplex V) (v : V) :
    ContractibleSpace (X.openStarRealization v) := by
  let S := {x : X.Realization | (x.1.support : Set V) ⊆ ({v} : Set V)}
  have hdef : ((X.vertex v).1.support : Set V) ⊆ ({v} : Set V) := fun u hu ↦ by
    rw [Finset.mem_coe, support_vertex, Finset.mem_singleton] at hu; exact mem_singleton_iff.mpr hu
  have _ : Unique S :=
    { default := ⟨X.vertex v, hdef⟩
      uniq := fun x ↦ Subtype.ext <| Realization.eq_vertex_of_support_eq X x.1 <| by
        obtain ⟨w, hw⟩ := X.isRelLowerSet_faces.prop_of_mem (support_mem X x.1)
        exact Finset.Subset.antisymm (fun u hu ↦ Finset.mem_singleton.mpr (x.2 hu))
          (Finset.singleton_subset_iff.mpr (mem_singleton_iff.mp (x.2 hw) ▸ hw)) }
  let inc := ContinuousMap.inclusion
    (X.setOf_support_subset_subset_openStarRealizationSet ({v} : Set V))
  let e₀ : ContinuousMap.HomotopyEquiv (X.openStarRealizationSet ({v} : Set V)) S :=
    { toFun := X.openStarRetraction ({v} : Set V)
      invFun := inc
      left_inv := ⟨(X.openStarDeformation ({v} : Set V)).toHomotopy.symm⟩
      right_inv := by
        have h : (X.openStarRetraction ({v} : Set V)).comp inc = ContinuousMap.id S :=
          ContinuousMap.ext fun x ↦ X.openStarRetraction_inclusion ({v} : Set V) x
        rw [h] }
  exact ((Homeomorph.setCongr (X.openStarRealizationSet_singleton v).symm).toHomotopyEquiv.trans
    e₀).contractibleSpace

private noncomputable def vertexSel (X : AbstractSimplicialComplex V) (x : X.Realization) : V :=
  (X.isRelLowerSet_faces.prop_of_mem (support_mem X x)).choose

private lemma vertexSel_mem_support (X : AbstractSimplicialComplex V) (x : X.Realization) :
    vertexSel X x ∈ x.1.support :=
  (X.isRelLowerSet_faces.prop_of_mem (support_mem X x)).choose_spec

private lemma mem_openStar_vertexSel (X : AbstractSimplicialComplex V) (x : X.Realization) :
    x ∈ X.openStarRealization (vertexSel X x) :=
  (X.mem_openStarRealization_iff_mem_support).mpr (vertexSel_mem_support X x)

@[simp] private lemma vertexSel_vertex (X : AbstractSimplicialComplex V) (v : V) :
    vertexSel X (X.vertex v) = v := by
  simpa only [support_vertex, Finset.mem_singleton] using vertexSel_mem_support X (X.vertex v)

private lemma openStar_nhds (X : AbstractSimplicialComplex V) (x : X.Realization) :
    ∃ v : V, X.openStarRealization v ∈ 𝓝 x :=
  ⟨vertexSel X x, (X.isOpen_openStarRealization _).mem_nhds (mem_openStar_vertexSel X x)⟩

private lemma inSameSimplex_vertexSel_of_mem_openStar {X : AbstractSimplicialComplex V}
    {v : V} {x : X.Realization} (hx : x ∈ X.openStarRealization v) :
    ∃ σ ∈ X, vertexSel X x ∈ σ ∧ v ∈ σ :=
  ⟨x.1.support, support_mem X x, vertexSel_mem_support X x,
    (X.mem_openStarRealization_iff_mem_support).mp hx⟩

private noncomputable def localStarFunctor (X : AbstractSimplicialComplex V) (v : V) :
    FundamentalGroupoid (X.openStarRealization v) ⥤ EdgePathGroupoid X where
  obj a := ⟨vertexSel X a.as.1⟩
  map {a b} _ :=
    EdgePathGroupoid.ofPath (EdgePath.single (inSameSimplex_vertexSel_of_mem_openStar a.as.2)) ≫
      EdgePathGroupoid.ofPath (EdgePath.single
        (inSameSimplex_symm (inSameSimplex_vertexSel_of_mem_openStar b.as.2)))
  map_id a := by
    obtain ⟨σ, hσ, hs, hv⟩ := inSameSimplex_vertexSel_of_mem_openStar a.as.2
    rw [← EdgePathGroupoid.ofPath_append]
    exact Quotient.sound <| (EdgePathEquiv.of_step (.del2 .nil .nil ⟨σ, hσ, hs, hv, hs⟩)).trans
      (EdgePathEquiv.of_step (.del1 .nil .nil))
  map_comp {a b _} _ _ := by
    obtain ⟨σ, hσ, hsb, hv⟩ := inSameSimplex_vertexSel_of_mem_openStar b.as.2
    simp only [← EdgePathGroupoid.ofPath_append]
    refine Quotient.sound (EdgePathEquiv.symm ?_)
    have hmid : EdgePathEquiv
        (EdgePath.cons ⟨σ, hσ, hv, hsb⟩ (EdgePath.cons ⟨σ, hσ, hsb, hv⟩ .nil)) .nil :=
      (EdgePathEquiv.of_step (.del2 .nil .nil ⟨σ, hσ, hv, hsb, hv⟩)).trans
        (EdgePathEquiv.of_step (.del1 .nil .nil))
    simpa only [EdgePath.single_def, EdgePath.cons_append, EdgePath.nil_append] using
      (hmid.append_right _).append_left
        (EdgePath.single (inSameSimplex_vertexSel_of_mem_openStar a.as.2))

private lemma localStarFunctor_compat (X : AbstractSimplicialComplex V) (u v : V) :
    FundamentalGroupoid.map (ContinuousMap.inclusion
        (inter_subset_left :
          X.openStarRealization u ∩ X.openStarRealization v ⊆ X.openStarRealization u)) ⋙
      localStarFunctor X u =
    FundamentalGroupoid.map (ContinuousMap.inclusion
        (inter_subset_right :
          X.openStarRealization u ∩ X.openStarRealization v ⊆ X.openStarRealization v)) ⋙
      localStarFunctor X v := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b _ ↦ ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  dsimp only [CategoryTheory.Functor.comp_map, localStarFunctor]
  rw [← EdgePathGroupoid.ofPath_append, ← EdgePathGroupoid.ofPath_append]
  have h1 : ∃ σ ∈ X, vertexSel X a.as.1 ∈ σ ∧ v ∈ σ ∧ u ∈ σ :=
    ⟨a.as.1.1.support, support_mem X a.as.1, vertexSel_mem_support X a.as.1,
      (X.mem_openStarRealization_iff_mem_support).mp a.as.2.2,
      (X.mem_openStarRealization_iff_mem_support).mp a.as.2.1⟩
  have h2 : ∃ σ ∈ X, v ∈ σ ∧ u ∈ σ ∧ vertexSel X b.as.1 ∈ σ :=
    ⟨b.as.1.1.support, support_mem X b.as.1,
      (X.mem_openStarRealization_iff_mem_support).mp b.as.2.2,
      (X.mem_openStarRealization_iff_mem_support).mp b.as.2.1, vertexSel_mem_support X b.as.1⟩
  exact Quotient.sound <|
    (EdgePathEquiv.of_step (.ins2 .nil (EdgePath.single (inSameSimplex_snd_trd h2)) h1)).trans
      (EdgePathEquiv.of_step (.del2 (EdgePath.single (inSameSimplex_fst_snd h1)) .nil h2))

private noncomputable abbrev gluedToEdgePath (X : AbstractSimplicialComplex V) :
    FundamentalGroupoid X.Realization ⥤ EdgePathGroupoid X :=
  TauCeti.FundamentalGroupoid.glue (openStar_nhds X) (localStarFunctor X)
    (localStarFunctor_compat X)

private lemma gluedToEdgePath_obj (X : AbstractSimplicialComplex V) (x : X.Realization) :
    (gluedToEdgePath X).obj (FundamentalGroupoid.mk x) = ⟨vertexSel X x⟩ :=
  TauCeti.FundamentalGroupoid.glue_obj_mk (openStar_nhds X) (localStarFunctor X)
    (localStarFunctor_compat X) (vertexSel X x) (mem_openStar_vertexSel X x)

private lemma gluedToEdgePath_vertex_obj (X : AbstractSimplicialComplex V) (v : V) :
    (gluedToEdgePath X).obj (FundamentalGroupoid.mk (X.vertex v)) = ⟨v⟩ :=
  (gluedToEdgePath_obj X (X.vertex v)).trans (congrArg EdgePathGroupoid.mk (vertexSel_vertex X v))

private lemma gluedToEdgePath_map_of_mem_openStar {X : AbstractSimplicialComplex V}
    {x y : X.Realization} (P : _root_.Path x y) (v : V) (hP : ∀ t, P t ∈ X.openStarRealization v) :
    (gluedToEdgePath X).map (homMk P) =
      eqToHom (gluedToEdgePath_obj X x) ≫
        (EdgePathGroupoid.ofPath
            (EdgePath.single (inSameSimplex_vertexSel_of_mem_openStar (P.source ▸ hP 0))) ≫
          EdgePathGroupoid.ofPath (EdgePath.single
            (inSameSimplex_symm (inSameSimplex_vertexSel_of_mem_openStar (P.target ▸ hP 1))))) ≫
        eqToHom (gluedToEdgePath_obj X y).symm := by
  let Pv : _root_.Path (⟨x, P.source ▸ hP 0⟩ : X.openStarRealization v) ⟨y, P.target ▸ hP 1⟩ :=
    P.codRestrict hP
  let iv := ContinuousMap.subtypeVal (X.openStarRealization v)
  have hrestr := CategoryTheory.Functor.congr_hom
    (TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue (openStar_nhds X)
      (localStarFunctor X) (localStarFunctor_compat X) v) (homMk Pv)
  have hPv_eq : Pv.map iv.continuous = P := by ext : 1; funext t; simp [Pv, iv]; rfl
  have hPv : homMk (Pv.map iv.continuous) = homMk P := congrArg homMk hPv_eq
  change (gluedToEdgePath X).map (homMk (Pv.map iv.continuous)) = _ at hrestr
  rw [hPv] at hrestr; exact hrestr

private noncomputable def psiHom {X : AbstractSimplicialComplex V} {u w : V}
    (g : FundamentalGroupoid.mk (X.vertex u) ⟶ FundamentalGroupoid.mk (X.vertex w)) :
    (⟨u⟩ : EdgePathGroupoid X) ⟶ (⟨w⟩ : EdgePathGroupoid X) :=
  eqToHom (gluedToEdgePath_vertex_obj X u).symm ≫ (gluedToEdgePath X).map g ≫
    eqToHom (gluedToEdgePath_vertex_obj X w)

@[simp] private lemma psiHom_id {X : AbstractSimplicialComplex V} (u : V) :
    psiHom (𝟙 (FundamentalGroupoid.mk (X.vertex u))) = 𝟙 (⟨u⟩ : EdgePathGroupoid X) := by
  simp [psiHom]

private lemma psiHom_comp {X : AbstractSimplicialComplex V} {u v w : V}
    (f : FundamentalGroupoid.mk (X.vertex u) ⟶ FundamentalGroupoid.mk (X.vertex v))
    (g : FundamentalGroupoid.mk (X.vertex v) ⟶ FundamentalGroupoid.mk (X.vertex w)) :
    psiHom (f ≫ g) = psiHom f ≫ psiHom g := by simp [psiHom]

private lemma mem_openStar_of_realizationSeg {X : AbstractSimplicialComplex V}
    {x y : X.Realization} {v : V} (h : ∃ σ ∈ X, x.1.support ⊆ σ ∧ y.1.support ⊆ σ)
    (hx : x ∈ X.openStarRealization v) (hy : y ∈ X.openStarRealization v) (t : unitInterval) :
    realizationSeg h t ∈ X.openStarRealization v := by
  rw [mem_openStarRealization] at hx hy ⊢
  rw [realizationSeg_val, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · rw [show (t : ℝ) = 1 from ht1, sub_self, zero_mul, one_mul, zero_add]; exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hx) (mul_nonneg t.2.1 hy.le)

private lemma vertex_mem_openStar_self (X : AbstractSimplicialComplex V) (v : V) :
    X.vertex v ∈ X.openStarRealization v := by
  rw [mem_openStarRealization_iff_mem_support, support_vertex]; exact Finset.mem_singleton_self v

private lemma eqToHom_ofPath_single {X : AbstractSimplicialComplex V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h : ∃ σ ∈ X, a ∈ σ ∧ b ∈ σ) :
    eqToHom (congrArg EdgePathGroupoid.mk ha).symm ≫ EdgePathGroupoid.ofPath (EdgePath.single h) ≫
      eqToHom (congrArg EdgePathGroupoid.mk hb) =
      EdgePathGroupoid.ofPath (EdgePath.single (ha ▸ hb ▸ h)) := by subst ha hb; simp

private lemma psiHom_edgeSeg {X : AbstractSimplicialComplex V} {u v : V}
    (h : ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) :
    psiHom (homMk (edgeSeg h)) = EdgePathGroupoid.ofPath (EdgePath.single h) := by
  obtain ⟨σ, hσ, hu, hv⟩ := h
  let tmid : unitInterval := ⟨1 / 2, by norm_num⟩
  let m : X.Realization := edgeSeg ⟨σ, hσ, hu, hv⟩ tmid
  have hm_val : m.1 = (1 / 2 : ℝ) • Finsupp.single u 1 + (1 / 2 : ℝ) • Finsupp.single v 1 := by
    change (realizationSeg _ tmid).1 = _
    rw [realizationSeg_val, show (1 : ℝ) - (tmid : ℝ) = 1 / 2 by change (1 : ℝ) - 1 / 2 = _; ring,
      vertex_val, vertex_val]
  have hm_supp : m.1.support ⊆ σ := fun w hw ↦ by
    by_contra hwσ
    have hwu : u ≠ w := fun e ↦ hwσ (e ▸ hu)
    have hwv : v ≠ w := fun e ↦ hwσ (e ▸ hv)
    exact Finsupp.mem_support_iff.mp hw (by rw [hm_val]; simp [hwu, hwv])
  have hm_star : ∀ {a b : V}, m.1 = (1 / 2 : ℝ) • Finsupp.single a 1 +
      (1 / 2 : ℝ) • Finsupp.single b 1 → m ∈ X.openStarRealization a := fun {a b} heq ↦ by
    rw [mem_openStarRealization, heq]
    by_cases hab : b = a
    · subst hab; simp
    · simp [hab]
  have hm_u : m ∈ X.openStarRealization u := hm_star hm_val
  have hm_v : m ∈ X.openStarRealization v := hm_star (hm_val.trans (add_comm _ _))
  have hum : ∃ τ ∈ X, (X.vertex u).1.support ⊆ τ ∧ m.1.support ⊆ τ :=
    ⟨σ, hσ, vertex_support_subset hu, hm_supp⟩
  have hmv : ∃ τ ∈ X, m.1.support ⊆ τ ∧ (X.vertex v).1.support ⊆ τ :=
    ⟨σ, hσ, hm_supp, vertex_support_subset hv⟩
  have hsplit : homMk (edgeSeg ⟨σ, hσ, hu, hv⟩) =
      homMk (realizationSeg hum) ≫ homMk (realizationSeg hmv) := by
    rw [homMk_trans]
    exact (Quotient.sound (realizationSeg_trans_homotopic hσ
      (vertex_support_subset hu) hm_supp (vertex_support_subset hv) hum hmv _)).symm
  rw [hsplit]
  simp only [psiHom, Functor.map_comp,
    gluedToEdgePath_map_of_mem_openStar (realizationSeg hum) u
      (mem_openStar_of_realizationSeg hum (vertex_mem_openStar_self X u) hm_u),
    gluedToEdgePath_map_of_mem_openStar (realizationSeg hmv) v
      (mem_openStar_of_realizationSeg hmv hm_v (vertex_mem_openStar_self X v)), Category.assoc]
  rw [← Category.assoc (eqToHom (gluedToEdgePath_vertex_obj X u).symm),
    show eqToHom (gluedToEdgePath_vertex_obj X u).symm ≫
      eqToHom (gluedToEdgePath_obj X (X.vertex u)) =
      eqToHom (congrArg EdgePathGroupoid.mk (vertexSel_vertex X u)).symm by simp]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [show eqToHom (gluedToEdgePath_obj X (X.vertex v)).symm ≫
      eqToHom (gluedToEdgePath_vertex_obj X v) =
      eqToHom (congrArg EdgePathGroupoid.mk (vertexSel_vertex X v)) by simp]
  have h1 := eqToHom_ofPath_single (vertexSel_vertex X u) rfl
    (inSameSimplex_vertexSel_of_mem_openStar ((realizationSeg hum).source ▸
      mem_openStar_of_realizationSeg hum (vertex_mem_openStar_self X u) hm_u 0))
  have h4 := eqToHom_ofPath_single rfl (vertexSel_vertex X v)
    (inSameSimplex_symm (inSameSimplex_vertexSel_of_mem_openStar ((realizationSeg hmv).target ▸
      mem_openStar_of_realizationSeg hmv hm_v (vertex_mem_openStar_self X v) 1)))
  rw [← Category.assoc (eqToHom _), Category.assoc (eqToHom _) _ (eqToHom rfl),
    eqToHom_refl, Category.comp_id] at h1
  rw [eqToHom_refl, Category.id_comp] at h4
  have hid (z : V) (hz : ∃ τ ∈ X, z ∈ τ ∧ z ∈ τ) :
      EdgePathGroupoid.ofPath (EdgePath.single hz) = 𝟙 (⟨z⟩ : EdgePathGroupoid X) := by
    obtain ⟨τ, hτ, hz1, _⟩ := hz
    exact Quotient.sound <| (EdgePathEquiv.of_step (.ins2 .nil .nil ⟨τ, hτ, hz1, hz1, hz1⟩)).trans
      ((EdgePathEquiv.of_step (.del2 .nil .nil ⟨τ, hτ, hz1, hz1, hz1⟩)).trans
        (EdgePathEquiv.of_step (.del1 .nil .nil)))
  rw [← Category.assoc (eqToHom _), h1, h4, hid u _, hid v _, Category.id_comp, Category.comp_id,
    ← EdgePathGroupoid.ofPath_append]
  exact Quotient.sound (EdgePathEquiv.of_step
    (.del2 .nil .nil ⟨σ, hσ, hu, hm_supp (vertexSel_mem_support X m), hv⟩))

private lemma psiHom_edgePathToHom {X : AbstractSimplicialComplex V} :
    ∀ {u v : V} (P : EdgePath X u v), psiHom (edgePathToHom P) = EdgePathGroupoid.ofPath P
  | _, _, .nil => by simp [edgePathToHom]
  | _, _, .cons h P => by
    rw [edgePathToHom, psiHom_comp, psiHom_edgeSeg h, psiHom_edgePathToHom P]; rfl

private noncomputable abbrev phiHom {X : AbstractSimplicialComplex V} {u v : V}
    (e : (⟨u⟩ : EdgePathGroupoid X) ⟶ ⟨v⟩) :
    FundamentalGroupoid.mk (X.vertex u) ⟶ FundamentalGroupoid.mk (X.vertex v) :=
  Quotient.lift edgePathToHom (fun _ _ h ↦ edgePathToHom_eq_of_equiv h) e

private lemma psiHom_map_eq {X : AbstractSimplicialComplex V} {u v : V}
    (e : (⟨u⟩ : EdgePathGroupoid X) ⟶ (⟨v⟩ : EdgePathGroupoid X)) : psiHom (phiHom e) = e := by
  induction e using Quotient.ind with | _ P => exact psiHom_edgePathToHom P

private noncomputable def sigmaHom (X : AbstractSimplicialComplex V) (x : X.Realization) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (X.vertex (vertexSel X x)) :=
  homMk (realizationSeg
    ⟨x.1.support, support_mem X x, Subset.rfl, vertex_support_subset (vertexSel_mem_support X x)⟩)

private lemma mk_realizationSeg_vertex_eq_eqToHom {X : AbstractSimplicialComplex V}
    {u w : V} (huw : u = w)
    (h : ∃ σ ∈ X, (X.vertex u).1.support ⊆ σ ∧ (X.vertex w).1.support ⊆ σ) :
    homMk (realizationSeg h) = eqToHom (congrArg (FundamentalGroupoid.mk ∘ X.vertex) huw) := by
  subst huw; rw [eqToHom_refl, realizationSeg_refl]; rfl

private lemma sigmaHom_vertex (X : AbstractSimplicialComplex V) (v : V) :
    sigmaHom X (X.vertex v) =
      eqToHom (congrArg (FundamentalGroupoid.mk ∘ X.vertex) (vertexSel_vertex X v).symm) :=
  mk_realizationSeg_vertex_eq_eqToHom (vertexSel_vertex X v).symm _

private lemma congrArg_phi_obj_glued_eq (X : AbstractSimplicialComplex V) (x : X.Realization) :
    FundamentalGroupoid.mk (X.vertex (vertexSel X x)) =
      (gluedToEdgePath X ⋙ edgePathToFundamentalGroupoid X).obj (FundamentalGroupoid.mk x) :=
  congrArg (edgePathToFundamentalGroupoid X).obj (gluedToEdgePath_obj X x).symm

private noncomputable def tauHom (X : AbstractSimplicialComplex V)
    (c : FundamentalGroupoid X.Realization) :
    c ⟶ (gluedToEdgePath X ⋙ edgePathToFundamentalGroupoid X).obj c :=
  sigmaHom X c.as ≫ eqToHom (congrArg_phi_obj_glued_eq X c.as)

private lemma map_psiHom_eq {X : AbstractSimplicialComplex V} {u w : V}
    (g : FundamentalGroupoid.mk (X.vertex u) ⟶ FundamentalGroupoid.mk (X.vertex w)) :
    phiHom (psiHom g) = g := by
  let H := gluedToEdgePath X ⋙ edgePathToFundamentalGroupoid X
  let S : Subgroupoid (FundamentalGroupoid X.Realization) :=
    { arrows := fun c d ↦ {f | f ≫ tauHom X d = tauHom X c ≫ H.map f}
      inv := fun {c d f} (hf : f ≫ tauHom X d = tauHom X c ≫ H.map f) ↦ by
        simp only [mem_ofPred_eq, Groupoid.inv_eq_inv, Functor.map_inv]
        calc CategoryTheory.inv f ≫ tauHom X c
            = CategoryTheory.inv f ≫ (tauHom X c ≫ H.map f) ≫ CategoryTheory.inv (H.map f) := by
              simp
          _ = CategoryTheory.inv f ≫ (f ≫ tauHom X d) ≫ CategoryTheory.inv (H.map f) := by rw [hf]
          _ = tauHom X d ≫ CategoryTheory.inv (H.map f) := by simp
      mul := fun {c d e f} (hf : f ≫ tauHom X d = tauHom X c ≫ H.map f)
          {f'} (hf' : f' ≫ tauHom X e = tauHom X d ≫ H.map f') ↦ by
        simp only [mem_ofPred_eq, Functor.map_comp]
        rw [Category.assoc, hf', ← Category.assoc f, hf, Category.assoc] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top (openStar_nhds X)]
    refine iSup_le fun v ↦ ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨a⟩, ⟨b⟩, q⟩ -
    induction q using _root_.Path.Homotopic.Quotient.ind with | mk γ =>
    let _ : ContractibleSpace (X.openStarRealization v) := contractibleSpace_openStarRealization X v
    let iv := ContinuousMap.subtypeVal (X.openStarRealization v)
    let γ' : _root_.Path a.1 b.1 := γ.map iv.continuous
    have hγ' : ∀ t, γ' t ∈ X.openStarRealization v := fun t ↦ (γ t).2
    have hav : ∃ σ ∈ X, a.1.1.support ⊆ σ ∧ (X.vertex v).1.support ⊆ σ :=
      ⟨a.1.1.support, support_mem X a.1, Subset.rfl,
        vertex_support_subset ((X.mem_openStarRealization_iff_mem_support).mp a.2)⟩
    have hvb : ∃ σ ∈ X, (X.vertex v).1.support ⊆ σ ∧ b.1.1.support ⊆ σ :=
      ⟨b.1.1.support, support_mem X b.1,
        vertex_support_subset ((X.mem_openStarRealization_iff_mem_support).mp b.2), Subset.rfl⟩
    let vU : X.openStarRealization v := ⟨X.vertex v, vertex_mem_openStar_self X v⟩
    let p₁ : _root_.Path a vU := (realizationSeg hav).codRestrict
      (mem_openStar_of_realizationSeg hav a.2 (vertex_mem_openStar_self X v))
    let p₂ : _root_.Path vU b := (realizationSeg hvb).codRestrict
      (mem_openStar_of_realizationSeg hvb (vertex_mem_openStar_self X v) b.2)
    have hγ'_eq : homMk γ' = homMk (realizationSeg hav) ≫ homMk (realizationSeg hvb) := by
      have hp12 : (p₁.trans p₂).map iv.continuous =
          (realizationSeg hav).trans (realizationSeg hvb) := by
        ext : 1; funext t
        change iv ((p₁.trans p₂) t) = ((realizationSeg hav).trans (realizationSeg hvb)) t
        rw [_root_.Path.trans_apply, _root_.Path.trans_apply]; split_ifs <;> simp [p₁, p₂, iv]
      rw [homMk_trans, ← hp12]
      exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic γ (p₁.trans p₂)).map iv)
    have htri_a : sigmaHom X a.1 ≫ homMk (edgeSeg (inSameSimplex_vertexSel_of_mem_openStar a.2)) =
        homMk (realizationSeg hav) := by
      rw [sigmaHom, homMk_trans]
      exact Quotient.sound (realizationSeg_trans_homotopic (support_mem X a.1)
        Subset.rfl (vertex_support_subset (vertexSel_mem_support X a.1))
        (vertex_support_subset ((X.mem_openStarRealization_iff_mem_support).mp a.2)) _ _ _)
    have htri_b : homMk (realizationSeg hvb) ≫ sigmaHom X b.1 =
        homMk (edgeSeg (inSameSimplex_symm (inSameSimplex_vertexSel_of_mem_openStar b.2))) := by
      rw [sigmaHom, homMk_trans]
      exact Quotient.sound (realizationSeg_trans_homotopic (support_mem X b.1)
        (vertex_support_subset ((X.mem_openStarRealization_iff_mem_support).mp b.2))
        Subset.rfl (vertex_support_subset (vertexSel_mem_support X b.1)) _ _ _)
    change homMk γ' ≫ tauHom X (FundamentalGroupoid.mk b.1) =
      tauHom X (FundamentalGroupoid.mk a.1) ≫
        (edgePathToFundamentalGroupoid X).map ((gluedToEdgePath X).map (homMk γ'))
    rw [gluedToEdgePath_map_of_mem_openStar γ' v hγ']
    simp only [tauHom, Functor.map_comp, eqToHom_map]
    have hm_single {x y : V} (hxy : ∃ σ ∈ X, x ∈ σ ∧ y ∈ σ) :
        (edgePathToFundamentalGroupoid X).map (EdgePathGroupoid.ofPath (EdgePath.single hxy)) =
          homMk (edgeSeg hxy) := by
      change edgePathToHom (EdgePath.single hxy) = _
      simp only [EdgePath.single, edgePathToHom, Category.comp_id]
    rw [hm_single, hm_single]
    simp only [Category.assoc]
    erw [← Category.assoc (eqToHom (congrArg_phi_obj_glued_eq X a.1)), eqToHom_trans,
      eqToHom_refl, Category.id_comp, hγ'_eq, Category.assoc,
      ← Category.assoc (homMk (realizationSeg hvb)), htri_b, Category.assoc,
      ← Category.assoc (sigmaHom X a.1), htri_a]
    rfl
  have hg : g ∈ S.arrows (FundamentalGroupoid.mk (X.vertex u))
      (FundamentalGroupoid.mk (X.vertex w)) := by rw [hS]; trivial
  change g ≫ tauHom X (FundamentalGroupoid.mk (X.vertex w)) =
    tauHom X (FundamentalGroupoid.mk (X.vertex u)) ≫
      (edgePathToFundamentalGroupoid X).map ((gluedToEdgePath X).map g) at hg
  have htau (z : V) : tauHom X (FundamentalGroupoid.mk (X.vertex z)) =
      eqToHom (show FundamentalGroupoid.mk (X.vertex z) =
        (gluedToEdgePath X ⋙ edgePathToFundamentalGroupoid X).obj
          (FundamentalGroupoid.mk (X.vertex z)) from
        congrArg (edgePathToFundamentalGroupoid X).obj
          (gluedToEdgePath_vertex_obj X z).symm) := by
    dsimp only [tauHom]; rw [sigmaHom_vertex, eqToHom_trans]
  rw [htau w, htau u] at hg
  have hmap : phiHom (psiHom g) = (edgePathToFundamentalGroupoid X).map (psiHom g) := rfl
  erw [hmap, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    ← Category.assoc, ← hg, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Bijection between edge-path classes from `u` to `v` in `X` and path-homotopy classes from
`X.vertex u` to `X.vertex v` in `X.Realization`. -/
noncomputable def edgePathGroupoidHomEquiv (X : AbstractSimplicialComplex V) (u v : V) :
    ((⟨u⟩ : EdgePathGroupoid X) ⟶ ⟨v⟩) ≃
      (FundamentalGroupoid.mk (X.vertex u) ⟶ FundamentalGroupoid.mk (X.vertex v)) where
  toFun := phiHom
  invFun := psiHom
  left_inv := psiHom_map_eq
  right_inv := map_psiHom_eq

private abbrev toGroupoidEnd {X : AbstractSimplicialComplex V} {v₀ : V}
    (x : EdgePathGroup X v₀) : (⟨v₀⟩ : EdgePathGroupoid X) ⟶ ⟨v₀⟩ := x

private abbrev ofGroupoidEnd {X : AbstractSimplicialComplex V} {v₀ : V}
    (f : (⟨v₀⟩ : EdgePathGroupoid X) ⟶ ⟨v₀⟩) : EdgePathGroup X v₀ := f

private lemma toGroupoidEnd_inv {X : AbstractSimplicialComplex V} {v₀ : V}
    (x : EdgePathGroup X v₀) : toGroupoidEnd x⁻¹ = CategoryTheory.inv (toGroupoidEnd x) := by
  induction x using Quotient.ind with | _ P => exact EdgePathGroupoid.ofPath_reverse P

private lemma phiHom_inv {X : AbstractSimplicialComplex V} {u v : V}
    (e : (⟨u⟩ : EdgePathGroupoid X) ⟶ ⟨v⟩) :
    phiHom (CategoryTheory.inv e) = CategoryTheory.inv (phiHom e) :=
  (edgePathToFundamentalGroupoid X).map_inv e

/-- Group isomorphism $\mathcal{E}(X, v_0) \simeq* \pi_1(|X|, v_0)$ between the simplicial
edge-path group and the topological fundamental group of the weak geometric realization, for an
arbitrary (finite or infinite) abstract simplicial complex `X`.

Because `EdgePathGroup` multiplies left-to-right via `EdgePath.append` whereas Mathlib's
`FundamentalGroup` (`CategoryTheory.End`) multiplies endomorphisms via `p * q = q.trans p`,
the isomorphism pairs the covariant functor `edgePathToFundamentalGroupoid` with path reversal. -/
noncomputable def edgePathGroupMulEquiv (X : AbstractSimplicialComplex V) (v₀ : V) :
    EdgePathGroup X v₀ ≃* FundamentalGroup X.Realization (X.vertex v₀) where
  toFun x := FundamentalGroup.fromArrow (phiHom (toGroupoidEnd x⁻¹))
  invFun g := ofGroupoidEnd (psiHom (FundamentalGroup.toArrow g⁻¹))
  left_inv x := by
    have hto : FundamentalGroup.toArrow
        (FundamentalGroup.fromArrow (phiHom (toGroupoidEnd x⁻¹)))⁻¹ =
        CategoryTheory.inv (phiHom (toGroupoidEnd x⁻¹)) := by rw [← Groupoid.inv_eq_inv]; rfl
    change ofGroupoidEnd (psiHom (FundamentalGroup.toArrow
      (FundamentalGroup.fromArrow (phiHom (toGroupoidEnd x⁻¹)))⁻¹)) = x
    rw [hto, ← phiHom_inv, psiHom_map_eq, toGroupoidEnd_inv, IsIso.inv_inv]
  right_inv g := by
    ext : 1
    have hto : FundamentalGroup.toArrow g⁻¹ = CategoryTheory.inv g.asHom := by
      rw [← Groupoid.inv_eq_inv]; rfl
    change phiHom (toGroupoidEnd (ofGroupoidEnd (psiHom (FundamentalGroup.toArrow g⁻¹)))⁻¹) =
      g.asHom
    rw [toGroupoidEnd_inv, phiHom_inv, map_psiHom_eq, hto, IsIso.inv_inv]
  map_mul' x y := by
    ext : 1
    change phiHom (toGroupoidEnd (x * y)⁻¹) =
      phiHom (toGroupoidEnd y⁻¹) ≫ phiHom (toGroupoidEnd x⁻¹)
    rw [mul_inv_rev]
    exact (edgePathToFundamentalGroupoid X).map_comp (toGroupoidEnd y⁻¹) (toGroupoidEnd x⁻¹)

@[simp]
lemma edgePathGroupMulEquiv_mk_toPath {X : AbstractSimplicialComplex V} {v₀ : V}
    (P : EdgePath X v₀ v₀) :
    FundamentalGroup.toPath (edgePathGroupMulEquiv X v₀ (EdgePathGroup.mk P)) =
      _root_.Path.Homotopic.Quotient.mk (edgePathToPath P.reverse) :=
  edgePathToHom_eq_mk_edgePathToPath P.reverse

/-- The weak geometric realization `X.Realization` is path-connected if and only if `V` is nonempty
and every pair of vertices is joined by a simplicial `EdgePath`. -/
theorem pathConnectedSpace_realization_iff_edgePath (X : AbstractSimplicialComplex V) :
    PathConnectedSpace X.Realization ↔ Nonempty V ∧ ∀ u v : V, Nonempty (EdgePath X u v) := by
  constructor
  · intro hp
    obtain ⟨x₀⟩ := hp.nonempty
    refine ⟨⟨vertexSel X x₀⟩, fun u v ↦ ?_⟩
    obtain ⟨γ⟩ := hp.joined (X.vertex u) (X.vertex v)
    obtain ⟨P, _⟩ := Quotient.exists_rep (psiHom (homMk γ))
    exact ⟨P⟩
  · rintro ⟨⟨v₀⟩, hconn⟩
    refine ⟨⟨X.vertex v₀⟩, fun x y ↦ ?_⟩
    obtain ⟨P⟩ := hconn (vertexSel X x) (vertexSel X y)
    have hseg (z : X.Realization) : Joined z (X.vertex (vertexSel X z)) :=
      ⟨realizationSeg ⟨z.1.support, support_mem X z, Subset.rfl,
        vertex_support_subset (vertexSel_mem_support X z)⟩⟩
    exact ((hseg x).trans ⟨edgePathToPath P⟩).trans (hseg y).symm

/-- The weak geometric realization `X.Realization` is connected if and only if `V` is nonempty and
every pair of vertices is joined by a simplicial `EdgePath`. -/
theorem connectedSpace_realization_iff_edgePath (X : AbstractSimplicialComplex V) :
    ConnectedSpace X.Realization ↔ Nonempty V ∧ ∀ u v : V, Nonempty (EdgePath X u v) := by
  refine ⟨fun hc ↦ ?_, fun h ↦
    @PathConnectedSpace.connectedSpace _ _ ((pathConnectedSpace_realization_iff_edgePath X).mpr h)⟩
  obtain ⟨x₀⟩ := hc.toNonempty
  let u₀ := vertexSel X x₀
  refine ⟨⟨u₀⟩, fun u v ↦ ?_⟩
  suffices hall : ∀ w : V, Nonempty (EdgePath X u₀ w) by
    obtain ⟨P⟩ := hall u; obtain ⟨Q⟩ := hall v; exact ⟨P.reverse.append Q⟩
  intro w
  let C : Set V := {z | Nonempty (EdgePath X u₀ z)}
  let A : Set X.Realization := ⋃ z ∈ C, X.openStarRealization z
  let B : Set X.Realization := ⋃ z ∈ Cᶜ, X.openStarRealization z
  have huniv : univ ⊆ A ∪ B := fun x _ ↦ by
    by_cases h : vertexSel X x ∈ C
    · exact Or.inl (mem_biUnion h (mem_openStar_vertexSel X x))
    · exact Or.inr (mem_biUnion h (mem_openStar_vertexSel X x))
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨z₁, ⟨P⟩, hxz₁⟩ := mem_iUnion₂.mp hxA
    obtain ⟨z₂, hz₂, hxz₂⟩ := mem_iUnion₂.mp hxB
    exact hz₂ ⟨P.append (EdgePath.single ⟨x.1.support, support_mem X x,
      (X.mem_openStarRealization_iff_mem_support).mp hxz₁,
      (X.mem_openStarRealization_iff_mem_support).mp hxz₂⟩)⟩
  by_contra hw
  obtain ⟨y, -, hyAB⟩ := hc.isPreconnected_univ A B
    (isOpen_biUnion fun z _ ↦ X.isOpen_openStarRealization z)
    (isOpen_biUnion fun z _ ↦ X.isOpen_openStarRealization z) huniv
    ⟨X.vertex u₀, trivial, mem_biUnion ⟨EdgePath.nil⟩ (vertex_mem_openStar_self X u₀)⟩
    ⟨X.vertex w, trivial, mem_biUnion hw (vertex_mem_openStar_self X w)⟩
  exact Set.disjoint_left.mp hdisj hyAB.1 hyAB.2

end Isomorphism

/-! ### 3. Lovász's Neighborhood Complex $\mathcal{N}(G)$ -/

section NeighborhoodComplex

variable {V : Type*}

/-- Lovász's neighborhood precomplex $\mathcal{N}(G)$ of a simple graph `G`, whose faces are all
nonempty finite subsets of `V` having a common neighbor in `G`. -/
@[expose] def neighborhoodPrecomplex (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∃ w : V, ∀ v ∈ σ, G.Adj v w}
  isRelLowerSet_faces := fun _ ⟨hne, w, hw⟩ ↦
    ⟨hne, fun _ hsub hne' ↦ ⟨hne', w, fun v hv ↦ hw v (hsub hv)⟩⟩

/-- Definitional unfolding of `neighborhoodPrecomplex`. -/
lemma neighborhoodPrecomplex_def (G : SimpleGraph V) :
    neighborhoodPrecomplex G =
      { faces := {σ : Finset V | σ.Nonempty ∧ ∃ w : V, ∀ v ∈ σ, G.Adj v w}
        isRelLowerSet_faces := (neighborhoodPrecomplex G).isRelLowerSet_faces } := rfl

@[simp, grind =]
lemma mem_neighborhoodPrecomplex_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ neighborhoodPrecomplex G ↔ σ.Nonempty ∧ ∃ w : V, ∀ v ∈ σ, G.Adj v w := Iff.rfl

/-- Lovász's neighborhood complex $\mathcal{N}(G)$ as an `AbstractSimplicialComplex V` when `G`
has no isolated vertices (`∀ v, ∃ w, G.Adj v w`). -/
@[expose] def neighborhoodComplex (G : SimpleGraph V) (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    AbstractSimplicialComplex V :=
  { neighborhoodPrecomplex G with
    singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v,
      let ⟨w, hw⟩ := hG v; ⟨w, fun _ hu ↦ Finset.mem_singleton.mp hu ▸ hw⟩⟩ }

/-- Definitional unfolding of `neighborhoodComplex`. -/
lemma neighborhoodComplex_def (G : SimpleGraph V) (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    (neighborhoodComplex G hG).toPreAbstractSimplicialComplex = neighborhoodPrecomplex G := rfl

@[simp, grind =]
lemma mem_neighborhoodComplex_iff {G : SimpleGraph V} {hG : ∀ v : V, ∃ w : V, G.Adj v w}
    {σ : Finset V} :
    σ ∈ neighborhoodComplex G hG ↔ σ.Nonempty ∧ ∃ w : V, ∀ v ∈ σ, G.Adj v w := Iff.rfl

/-- Canonical homeomorphism between the realization of `neighborhoodComplex G hG` and the
realization of `neighborhoodPrecomplex G`. -/
noncomputable def neighborhoodComplexRealizationHomeomorph (G : SimpleGraph V)
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    (neighborhoodComplex G hG).Realization ≃ₜ (neighborhoodPrecomplex G).Realization :=
  (PreAbstractSimplicialComplex.Realization.homeomorphAbstract (neighborhoodComplex G hG)).symm

/-- Two vertices lie in a common simplex of `neighborhoodComplex G hG` if and only if they share a
common neighbor in `G`. -/
lemma exists_mem_neighborhoodComplex_pair_iff {G : SimpleGraph V}
    {hG : ∀ v : V, ∃ w : V, G.Adj v w} {u v : V} :
    (∃ σ ∈ neighborhoodComplex G hG, u ∈ σ ∧ v ∈ σ) ↔ ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  classical
  refine ⟨fun ⟨σ, ⟨_, w, hw⟩, hu, hv⟩ ↦ ⟨w, hw u hu, hw v hv⟩, fun ⟨w, huw, hvw⟩ ↦
    ⟨{u, v}, ⟨⟨u, by simp⟩, w, fun z hz ↦ ?_⟩, by simp, by simp⟩⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact huw
  · exact Finset.mem_singleton.mp hz' ▸ hvw

/-- Three vertices lie in a common simplex of `neighborhoodComplex G hG` if and only if they share
a common neighbor in `G`. -/
lemma exists_mem_neighborhoodComplex_triple_iff {G : SimpleGraph V}
    {hG : ∀ v : V, ∃ w : V, G.Adj v w} {x y z : V} :
    (∃ σ ∈ neighborhoodComplex G hG, x ∈ σ ∧ y ∈ σ ∧ z ∈ σ) ↔
      ∃ w : V, G.Adj x w ∧ G.Adj y w ∧ G.Adj z w := by
  classical
  refine ⟨fun ⟨σ, ⟨_, w, hw⟩, hx, hy, hz⟩ ↦ ⟨w, hw x hx, hw y hy, hw z hz⟩,
    fun ⟨w, hxw, hyw, hzw⟩ ↦
      ⟨{x, y, z}, ⟨⟨x, by simp⟩, w, fun a ha ↦ ?_⟩, by simp, by simp, by simp⟩⟩
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact hxw
  · rcases Finset.mem_insert.mp ha' with rfl | ha''
    · exact hyw
    · exact Finset.mem_singleton.mp ha'' ▸ hzw

/-- Every connected graph on a nontrivial vertex type has no isolated vertices. -/
theorem exists_adj_of_connected_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) : ∃ w : V, G.Adj v w := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hw _ => exact ⟨w, hw⟩

/-- Every connected non-bipartite graph has no isolated vertices. -/
theorem exists_adj_of_connected_of_not_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) (v : V) : ∃ w : V, G.Adj v w := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even] at hnb; push Not at hnb
  obtain ⟨u₀, c, hodd⟩ := hnb
  cases c with
  | nil => simp at hodd
  | @cons _ w₀ _ hw₀ _ =>
    have _ : Nontrivial V := ⟨⟨u₀, w₀, G.ne_of_adj hw₀⟩⟩
    exact exists_adj_of_connected_of_nontrivial hconn v

/-- Concrete benchmark for $K_n$: the faces of $\mathcal{N}(K_n)$ are precisely the nonempty proper
subsets of $\mathrm{Fin}\,n$, realizing the boundary of an $(n - 1)$-simplex. -/
theorem mem_neighborhoodPrecomplex_top_iff {n : ℕ} {σ : Finset (Fin n)} :
    σ ∈ neighborhoodPrecomplex (⊤ : SimpleGraph (Fin n)) ↔ σ.Nonempty ∧ σ ≠ Finset.univ := by
  rw [mem_neighborhoodPrecomplex_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun hne ↦ ?_⟩
  · rintro ⟨w, hw⟩ rfl; exact hw w (Finset.mem_univ w) rfl
  · by_contra! hall
    refine hne (Finset.eq_univ_iff_forall.mpr fun w ↦ by_contra fun hw ↦ ?_)
    obtain ⟨v, hv, hvw⟩ := hall w
    rw [top_adj, not_ne_iff] at hvw; exact hw (hvw ▸ hv)

/-- Two vertices are joined by an `EdgePath` in `neighborhoodComplex G hG` if and only if they are
joined by an even-length walk in `G`. -/
theorem nonempty_edgePath_neighborhoodComplex_iff_exists_even_walk {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (u v : V) :
    Nonempty (EdgePath (neighborhoodComplex G hG) u v) ↔
      ∃ p : G.Walk u v, Even p.length := by
  constructor
  · rintro ⟨P⟩
    induction P with
    | nil => exact ⟨.nil, Even.zero⟩
    | @cons _ _ _ hab _ ih =>
      obtain ⟨w, haw, hbw⟩ := exists_mem_neighborhoodComplex_pair_iff.mp hab
      obtain ⟨q, k, hk⟩ := ih
      exact ⟨.cons haw (.cons hbw.symm q), ⟨k + 1, by simp [hk]; omega⟩⟩
  · rintro ⟨p, k, hk⟩
    induction k generalizing u v with
    | zero => cases p with | nil => exact ⟨EdgePath.nil⟩ | cons _ _ => simp at hk
    | succ k ih =>
      cases p with
      | nil => simp at hk
      | @cons _ w _ h₁ p' =>
        cases p' with
        | nil => simp only [Walk.length_cons, Walk.length_nil] at hk; omega
        | @cons _ z _ h₂ p'' =>
          obtain ⟨Q⟩ := ih z v p'' (by simp only [Walk.length_cons] at hk; omega)
          exact ⟨EdgePath.cons (exists_mem_neighborhoodComplex_pair_iff.mpr ⟨w, h₁, h₂.symm⟩) Q⟩

/-- If `G` is connected and non-bipartite, the geometric realization of `neighborhoodComplex G hG`
is path-connected. -/
theorem pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (hG : ∀ v : V, ∃ w : V, G.Adj v w :=
      exists_adj_of_connected_of_not_isBipartite hconn hnb) :
    PathConnectedSpace (neighborhoodComplex G hG).Realization := by
  rw [pathConnectedSpace_realization_iff_edgePath]
  refine ⟨hconn.nonempty, fun u v ↦
    (nonempty_edgePath_neighborhoodComplex_iff_exists_even_walk hG u v).mpr ?_⟩
  rw [SimpleGraph.isBipartite_iff_forall_walk_even] at hnb; push Not at hnb
  obtain ⟨z, c, hnot⟩ := hnb
  obtain ⟨m, hm⟩ := hnot
  obtain ⟨p⟩ := hconn u v
  rcases Nat.even_or_odd p.length with hp | hp
  · exact ⟨p, hp⟩
  · obtain ⟨q⟩ := hconn u z
    refine ⟨(q.append (c.append q.reverse)).append p, ?_⟩
    rw [Walk.length_append]
    exact Odd.add_odd (by simp only [Walk.length_append, Walk.length_reverse]; exact ⟨q.length + m,
      by omega⟩) hp

/-- If `G` is connected and non-bipartite, the geometric realization of `neighborhoodComplex G hG`
is connected. -/
theorem connectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (hG : ∀ v : V, ∃ w : V, G.Adj v w :=
      exists_adj_of_connected_of_not_isBipartite hconn hnb) :
    ConnectedSpace (neighborhoodComplex G hG).Realization :=
  @PathConnectedSpace.connectedSpace _ _
    (pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite hconn hnb hG)

/-- If `G` is connected and non-bipartite, the geometric realization of `neighborhoodPrecomplex G`
is path-connected. -/
theorem pathConnectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    PathConnectedSpace (neighborhoodPrecomplex G).Realization := by
  have hG := exists_adj_of_connected_of_not_isBipartite hconn hnb
  let _ := pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite hconn hnb hG
  exact (neighborhoodComplexRealizationHomeomorph G hG).pathConnectedSpace

/-- If `G` is connected and non-bipartite, the geometric realization of `neighborhoodPrecomplex G`
is connected. -/
theorem connectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ConnectedSpace (neighborhoodPrecomplex G).Realization :=
  @PathConnectedSpace.connectedSpace _ _
    (pathConnectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite hconn hnb)

/-- For a graph `G` with no isolated vertices, $|\mathcal{N}(G)|$ is connected if and only if `G`
is connected and non-bipartite. -/
theorem connectedSpace_neighborhoodPrecomplex_iff {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ConnectedSpace (neighborhoodPrecomplex G).Realization ↔ G.Connected ∧ ¬ G.IsBipartite := by
  refine ⟨fun hc ↦ ?_, fun ⟨hconn, hnb⟩ ↦
    connectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite hconn hnb⟩
  have hc' : ConnectedSpace (neighborhoodComplex G hG).Realization :=
    (neighborhoodComplexRealizationHomeomorph G hG).connectedSpace_iff.mpr hc
  obtain ⟨⟨u₀⟩, hall⟩ := (connectedSpace_realization_iff_edgePath (neighborhoodComplex G hG)).mp hc'
  have heven : ∀ u v : V, ∃ p : G.Walk u v, Even p.length := fun u v ↦
    (nonempty_edgePath_neighborhoodComplex_iff_exists_even_walk hG u v).mp (hall u v)
  have _ : Nonempty V := ⟨u₀⟩
  refine ⟨⟨fun u v ↦ let ⟨p, _⟩ := heven u v; ⟨p⟩⟩, fun hbip ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := hG u₀
  obtain ⟨q, k, hk⟩ := heven w₀ u₀
  obtain ⟨m, hm⟩ := SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip u₀ (Walk.cons hw₀ q)
  simp only [Walk.length_cons] at hm; omega

/-- Equivalent `ConnectedSpace` characterization directly on `neighborhoodComplex G hG`. -/
theorem connectedSpace_neighborhoodComplex_iff {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ConnectedSpace (neighborhoodComplex G hG).Realization ↔ G.Connected ∧ ¬ G.IsBipartite :=
  (neighborhoodComplexRealizationHomeomorph G hG).connectedSpace_iff.trans
    (connectedSpace_neighborhoodPrecomplex_iff hG)

/-- The 4-vertex graph $K_3 \sqcup K_1$ on `Fin 4`, whose isolated vertex `3` contributes no faces
to $\mathcal{N}(K_3 \sqcup K_1)$. -/
@[expose] def witnessK3DisjointK1 : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.1 < 3 ∧ j.1 < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `witnessK3DisjointK1.Adj`. -/
@[simp, grind =]
lemma witnessK3DisjointK1_adj {i j : Fin 4} :
    witnessK3DisjointK1.Adj i j ↔ i ≠ j ∧ i.1 < 3 ∧ j.1 < 3 := Iff.rfl

/-- Witness showing that without the no-isolated-vertices hypothesis, $|\mathcal{N}(G)|$ can be
connected even when `G` is disconnected: for $G = K_3 \sqcup K_1$, $|\mathcal{N}(G)| \cong
|\mathcal{N}(K_3)|$ is connected while $G$ is disconnected. -/
theorem connectedSpace_neighborhoodPrecomplex_witnessK3DisjointK1 :
    ConnectedSpace (neighborhoodPrecomplex witnessK3DisjointK1).Realization ∧
      ¬ witnessK3DisjointK1.Connected := by
  constructor
  · let P3 := neighborhoodPrecomplex (⊤ : SimpleGraph (Fin 3))
    let f : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
    have hmap : P3.map f = neighborhoodPrecomplex witnessK3DisjointK1 := SetLike.ext fun τ ↦ by
      rw [PreAbstractSimplicialComplex.mem_map_iff, mem_neighborhoodPrecomplex_iff]
      refine ⟨fun ⟨σ, hσ, hτ⟩ ↦ ?_, fun ⟨⟨v₀, hv₀⟩, w, hw⟩ ↦ ?_⟩
      · subst hτ
        obtain ⟨hne, w, hw⟩ := mem_neighborhoodPrecomplex_iff.mp hσ
        refine ⟨hne.image f, f w, fun v hv ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨fun h ↦ (hw u hu) (f.injective h), u.2, w.2⟩
      · have hw3 : w.1 < 3 := (hw v₀ hv₀).2.2
        let σ : Finset (Fin 3) := Finset.univ.filter (fun u : Fin 3 ↦ f u ∈ τ)
        refine ⟨σ, mem_neighborhoodPrecomplex_iff.mpr
          ⟨⟨⟨v₀.1, (hw v₀ hv₀).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩,
            ⟨w.1, hw3⟩, fun u hu huw ↦ ?_⟩, ?_⟩
        · have huw' : u.1 = w.1 := congrArg Fin.val huw
          exact (hw (f u) (Finset.mem_filter.mp hu).2).1 (Fin.ext huw')
        · ext x
          simp only [σ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x.1, (hw x hx).2.1⟩, hx, rfl⟩⟩
    have hK3_conn : (⊤ : SimpleGraph (Fin 3)).Connected :=
      ⟨fun u v ↦ if huv : u = v then huv ▸ ⟨.nil⟩ else ⟨.cons huv .nil⟩⟩
    have hK3_nb : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := fun h ↦ by
      have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
      have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
      have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
      obtain ⟨k, hk⟩ := SimpleGraph.isBipartite_iff_forall_walk_even.mp h 0
        (.cons h01 (.cons h12 (.cons h20 .nil)))
      simp only [Walk.length_cons, Walk.length_nil] at hk; omega
    have hc3 := connectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite
      hK3_conn hK3_nb
    let T4 := (⊤ : AbstractSimplicialComplex (Fin 4))
    let e : P3.Realization ≃ₜ (neighborhoodPrecomplex witnessK3DisjointK1).Realization :=
      (P3.relabelingHomeomorph f (PreAbstractSimplicialComplex.le_top _)
        (PreAbstractSimplicialComplex.le_top _)).trans
        (Homeomorph.setCongr (s := {x : T4.Realization | x.1.support ∈ P3.map f})
          (t := {x : T4.Realization | x.1.support ∈ neighborhoodPrecomplex witnessK3DisjointK1})
          (by rw [hmap]))
    exact e.connectedSpace_iff.mp hc3
  · intro hconn
    obtain ⟨p⟩ := hconn 0 3
    have hlt : ∀ {a b : Fin 4}, witnessK3DisjointK1.Walk a b → a.1 < 3 → b.1 < 3 := fun q ha ↦ by
      induction q with
      | nil => exact ha
      | cons hadj _ ih => exact ih hadj.2.2
    have h3 := hlt p (by decide); omega

end NeighborhoodComplex

end Papers.arxiv_2206_07525
