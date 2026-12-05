module

/- Source paper attribution (adapted work):
   Adapted from: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, "Euler numbers and diametral
   paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes", arXiv:2210.13849
   (staged preprint, 2022-10-25), https://arxiv.org/abs/2210.13849.
   Copyright (c) 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.AlternatingPerm.Circular
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
public import PaperLib.Combinatorics.SimpleGraph.FibonacciCube
public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Shared Definitions for Diametral Paths in Cube Families (`arXiv:2210.13849`)

Shared definitions and core characterization lemmas for the formalization of Eğecioğlu, Saygı, and
Saygı, *"Euler numbers and diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas
cubes"* (`main.tex`, Sections 1–2):

1. **Diametral pairs and shortest-path counts**: `Papers.arxiv_2210_13849.IsDiametralPair`,
   `Papers.arxiv_2210_13849.diametralPairs`, and
   `Papers.arxiv_2210_13849.shortestPathCount` ($c(u, v; G)$).
2. **Downward-closed hypercube subsets and step vectors**:
   `Papers.arxiv_2210_13849.IsDownwardClosedBoolSet` and
   `Papers.arxiv_2210_13849.geodesicStepVec`.
3. **Alternate Lucas strings and Alternate Lucas cubes**:
   `Papers.arxiv_2210_13849.IsAlternateLucasString` ($\mathcal{ALB}_n$) and
   `Papers.arxiv_2210_13849.altLucasCube` ($\mathcal{L}_n$), reusing the canonical
   `SimpleGraph.hypercubeGraph`, `SimpleGraph.IsFibonacciString`, `SimpleGraph.fibonacciCube`,
   `SimpleGraph.IsLucasString`, and `SimpleGraph.lucasCube` carriers from `PaperLib`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function

section DiametralAndShortestPath

variable {V : Type*}

/-- An unordered pair of vertices `p : Sym2 V` is a **diametral pair** (diametrically opposite
vertices) of `G` if `G` is connected with finite extended diameter (`G.ediam ≠ ⊤`) and the
distance between the two vertices of `p` equals `G.diam`. Requiring `G.Connected` and
`G.ediam ≠ ⊤` excludes disconnected and unbounded graphs where `G.diam = 0` by totalized
`ENat.toNat ⊤ = 0`. -/
def IsDiametralPair (G : SimpleGraph V) (p : Sym2 V) : Prop :=
  G.Connected ∧ G.ediam ≠ ⊤ ∧ Sym2.lift ⟨fun u v ↦ G.dist u v = G.diam, fun _ _ ↦ propext
    ⟨fun h ↦ by dsimp only at h ⊢; rwa [SimpleGraph.dist_comm],
      fun h ↦ by dsimp only at h ⊢; rwa [SimpleGraph.dist_comm]⟩⟩ p

/-- Definitional expansion of `IsDiametralPair`. -/
theorem isDiametralPair_def (G : SimpleGraph V) (p : Sym2 V) :
    IsDiametralPair G p ↔ G.Connected ∧ G.ediam ≠ ⊤ ∧ Sym2.lift ⟨fun u v ↦ G.dist u v = G.diam,
      fun _ _ ↦ propext ⟨fun h ↦ by dsimp only at h ⊢; rwa [SimpleGraph.dist_comm],
        fun h ↦ by dsimp only at h ⊢; rwa [SimpleGraph.dist_comm]⟩⟩ p := Iff.rfl

/-- Characterization of `IsDiametralPair` via unordered pair representatives. -/
theorem isDiametralPair_iff (G : SimpleGraph V) (p : Sym2 V) :
    IsDiametralPair G p ↔
      G.Connected ∧ G.ediam ≠ ⊤ ∧ ∃ u v, p = s(u, v) ∧ G.dist u v = G.diam := by
  induction p using Sym2.ind with
  | _ u v =>
    refine ⟨fun h ↦ ⟨h.1, h.2.1, u, v, rfl, h.2.2⟩,
      fun ⟨hc, hfin, x, y, heq, hdist⟩ ↦ ⟨hc, hfin, ?_⟩⟩
    dsimp only [Sym2.lift_mk]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdist
    · rwa [SimpleGraph.dist_comm]

/-- Evaluation of `IsDiametralPair` on `s(u, v)`. -/
@[simp, grind =] theorem isDiametralPair_mk (G : SimpleGraph V) (u v : V) :
    IsDiametralPair G s(u, v) ↔ G.Connected ∧ G.ediam ≠ ⊤ ∧ G.dist u v = G.diam := Iff.rfl

/-- The set of all diametral pairs of vertices in `G`. -/
def diametralPairs (G : SimpleGraph V) : Set (Sym2 V) := {p | IsDiametralPair G p}

/-- Definitional expansion of `diametralPairs`. -/
theorem diametralPairs_def (G : SimpleGraph V) :
    diametralPairs G = {p | IsDiametralPair G p} := rfl

/-- Membership in `diametralPairs`. -/
@[simp, grind =] theorem mem_diametralPairs_iff (G : SimpleGraph V) (p : Sym2 V) :
    p ∈ diametralPairs G ↔ IsDiametralPair G p := Iff.rfl

/-- The number `c(u, v; G)` of shortest (geodesic) paths from `u` to `v` in `G`. -/
noncomputable def shortestPathCount (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {p : G.Walk u v // p.IsGeodesic}

/-- Definitional expansion of `shortestPathCount`. -/
theorem shortestPathCount_def (G : SimpleGraph V) (u v : V) :
    shortestPathCount G u v = Nat.card {p : G.Walk u v // p.IsGeodesic} := rfl

end DiametralAndShortestPath

section DownwardClosedAndGeodesics

/-- A set `S` of Boolean bitstrings `Fin n → Bool` is **downward-closed** if flipping any
coordinates from `true` to `false` keeps a string inside `S`. -/
def IsDownwardClosedBoolSet {n : ℕ} (S : Set (Fin n → Bool)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, (∀ i, y i = true → x i = true) → y ∈ S

/-- Definitional expansion of `IsDownwardClosedBoolSet`. -/
theorem isDownwardClosedBoolSet_def {n : ℕ} (S : Set (Fin n → Bool)) :
    IsDownwardClosedBoolSet S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, (∀ i, y i = true → x i = true) → y ∈ S := Iff.rfl

/-- Order-theoretic characterization of `IsDownwardClosedBoolSet`. -/
theorem isDownwardClosedBoolSet_iff {n : ℕ} (S : Set (Fin n → Bool)) :
    IsDownwardClosedBoolSet S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, (∀ i, y i ≤ x i) → y ∈ S := by
  refine ⟨fun h x hx y hle ↦ h hx fun i hy ↦ ?_, fun h x hx y himp ↦ h hx fun i ↦ ?_⟩
  · have hle_i := hle i
    cases hx' : x i <;> cases hy' : y i
    · rw [hy'] at hy; exact Bool.noConfusion hy
    · exact absurd hle_i (by simp [hx', hy'])
    · rfl
    · rfl
  · cases hy' : y i <;> [exact Bool.false_le _; exact (himp i hy').symm ▸ le_rfl]

/-- The vertex at step `t` along the permutation-ordered walk from `x` to `y` in
`SimpleGraph.hypercubeGraph n` determined by `σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)`.
-/
def geodesicStepVec {n : ℕ} (x y : Fin n → Bool)
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) (t : ℕ) (j : Fin n) : Bool :=
  if hj : x j ≠ y j then (if (σ ⟨j, hj⟩).val < t then y j else x j) else x j

/-- Definitional expansion of `geodesicStepVec`. -/
theorem geodesicStepVec_def {n : ℕ} (x y : Fin n → Bool)
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) (t : ℕ) (j : Fin n) :
    geodesicStepVec x y σ t j =
      if hj : x j ≠ y j then (if (σ ⟨j, hj⟩).val < t then y j else x j) else x j := rfl

/-- At step `0`, `geodesicStepVec x y σ 0` equals `x`. -/
@[simp, grind =]
theorem geodesicStepVec_zero {n : ℕ} (x y : Fin n → Bool)
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) : geodesicStepVec x y σ 0 = x := by
  funext j; simp [geodesicStepVec]

/-- At step `hammingDist x y`, `geodesicStepVec x y σ (hammingDist x y)` equals `y`. -/
@[simp, grind =]
theorem geodesicStepVec_hammingDist {n : ℕ} (x y : Fin n → Bool)
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) :
    geodesicStepVec x y σ (hammingDist x y) = y := by
  funext j
  by_cases hj : x j ≠ y j
  · simp [geodesicStepVec, hj, (σ ⟨j, hj⟩).isLt]
  · have hxy : x j = y j := not_not.mp hj; simp [geodesicStepVec, hxy]

end DownwardClosedAndGeodesics

section CubeStrings

/-- Natural-number index characterization of `SimpleGraph.IsFibonacciString`. -/
theorem isFibonacciString_iff_nat {n : ℕ} {x : Fin n → Bool} :
    SimpleGraph.IsFibonacciString x ↔
      ∀ i : ℕ, (hi : i + 1 < n) → ¬ (x ⟨i, by omega⟩ = true ∧ x ⟨i + 1, hi⟩ = true) :=
  ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.val hi⟩

/-- Universal boundary characterization of `SimpleGraph.IsLucasString`. -/
theorem isLucasString_iff_forall {n : ℕ} {x : Fin n → Bool} :
    SimpleGraph.IsLucasString x ↔
      SimpleGraph.IsFibonacciString x ∧
        ∀ (hn : 0 < n), ¬ (x ⟨0, hn⟩ = true ∧ x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = true) := by
  rw [SimpleGraph.isLucasString_iff]
  simp

/-- Predicate defining $\mathcal{ALB}_n$, the set of Alternate Lucas strings of length `n`:
Fibonacci strings satisfying $b_{n-2} \cdot b_n = 0$ (in 0-based indexing, not both
`x ⟨n - 3, _⟩ = true` and `x ⟨n - 1, _⟩ = true`) for `3 ≤ n`. -/
def IsAlternateLucasString {n : ℕ} (x : Fin n → Bool) : Prop :=
  SimpleGraph.IsFibonacciString x ∧
    ∀ (hn : 3 ≤ n), ¬ (x ⟨n - 3, by omega⟩ = true ∧ x ⟨n - 1, by omega⟩ = true)

/-- Decidable predicate instance for `IsAlternateLucasString`. -/
instance instDecidablePredIsAlternateLucasString (n : ℕ) :
    DecidablePred (@IsAlternateLucasString n) :=
  fun x ↦ inferInstanceAs (Decidable (SimpleGraph.IsFibonacciString x ∧
    ∀ (hn : 3 ≤ n), ¬ (x ⟨n - 3, by omega⟩ = true ∧ x ⟨n - 1, by omega⟩ = true)))

/-- Definitional expansion of `IsAlternateLucasString`. -/
theorem isAlternateLucasString_def {n : ℕ} (x : Fin n → Bool) :
    IsAlternateLucasString x = (SimpleGraph.IsFibonacciString x ∧
      ∀ (hn : 3 ≤ n), ¬ (x ⟨n - 3, by omega⟩ = true ∧ x ⟨n - 1, by omega⟩ = true)) := rfl

/-- Characterization of `IsAlternateLucasString`. -/
@[simp, grind =] theorem isAlternateLucasString_iff {n : ℕ} {x : Fin n → Bool} :
    IsAlternateLucasString x ↔ SimpleGraph.IsFibonacciString x ∧
      ∀ (hn : 3 ≤ n), ¬ (x ⟨n - 3, by omega⟩ = true ∧ x ⟨n - 1, by omega⟩ = true) := Iff.rfl

/-- Every Alternate Lucas string is a Fibonacci string. -/
theorem IsAlternateLucasString.isFibonacciString {n : ℕ} {x : Fin n → Bool}
    (hx : IsAlternateLucasString x) : SimpleGraph.IsFibonacciString x := hx.1

/-- The $n$-dimensional **Alternate Lucas cube** $\mathcal{L}_n$, defined as the induced subgraph
of `SimpleGraph.hypercubeGraph n` on `{x : Fin n → Bool | IsAlternateLucasString x}`. -/
def altLucasCube (n : ℕ) : SimpleGraph {x : Fin n → Bool // IsAlternateLucasString x} :=
  (SimpleGraph.hypercubeGraph n).induce {x : Fin n → Bool | IsAlternateLucasString x}

/-- Definitional expansion of `altLucasCube`. -/
theorem altLucasCube_def (n : ℕ) :
    altLucasCube n =
      (SimpleGraph.hypercubeGraph n).induce {x : Fin n → Bool | IsAlternateLucasString x} := rfl

/-- Adjacency characterization for `altLucasCube`. -/
@[simp, grind =] theorem altLucasCube_adj (n : ℕ)
    (u v : {x : Fin n → Bool // IsAlternateLucasString x}) :
    (altLucasCube n).Adj u v ↔ (SimpleGraph.hypercubeGraph n).Adj u.1 v.1 := Iff.rfl

end CubeStrings

end Papers.arxiv_2210_13849
