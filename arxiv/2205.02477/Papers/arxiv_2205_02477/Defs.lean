module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Odd-Edge $W$-Magic Total Colorings and Graphic Lattices

Core definitions and API lemmas for `arXiv:2205.02477`, built on canonical Mathlib, TauCeti, and
PaperLib simple-graph, caterpillar, edge-labeling, matching, and Euclidean lattice types.

## Main declarations

* **Odd-edge intervals & bipartite partitions**: `oddInterval`, `oddFinset`, `IsBipartitePartition`,
  `IsSetOrdered`, `isSetOrdered_iff_sup'_lt_inf'`.
* **Lattices & Topcode matrices**: `TraditionalLattice`, `intVecToEuclidean`, `TopcodeMatrix`,
  `TopcodeMatrix.IsEvaluated`, `ePlusMinusDual`, `IsEPlusMinusDual`.
* **Caterpillars & complex graphs**: `UniformLeafComplement`, `LeafComplement`,
  `UniversalCaterpillar`, `ComplexGraph`, `ComplexGraph.signedDegree`,
  `UniformComplementComplexMatching`.
* **Total colorings & labelings**: `TotalColoring`, `WMagicKind`, `WMagicEq`,
  `IsGracefulLabeling`, `IsSetOrderedGracefulLabeling`, `IsStronglyGracefulLabeling`,
  `IsOddGracefulLabeling`, `IsSetOrderedOddGracefulLabeling`, `IsStronglyOddGracefulLabeling`,
  `IsGracefulColoring`, `IsSetOrderedGracefulColoring`, `IsOddGracefulColoring`,
  `IsSetOrderedOddGracefulColoring`, `IsOddEdgeWMagicTotalSpec`,
  `IsOddEdgeWMagicTotalLabeling`, `IsOddEdgeWMagicTotalColoring`,
  `IsSetOrderedOddEdgeWMagicTotalLabeling`, `IsSetOrderedOddEdgeWMagicTotalColoring`,
  `IsWMagicTotalSpec`, `IsWMagicTotalLabeling`, `IsSetOrderedWMagicTotalLabeling`,
  `IsStronglyTotalLabeling`, `IsTwinOddEdgeWMagicTotalSpec`, `IsTwinOddEdgeWMagicTotalLabeling`,
  `IsTwinOddEdgeWMagicTotalColoring`, `IsEdgeMatchingTotalLabeling`, `IsMTupleOddEdgeWMagic`,
  `IsMTupleTopcodeTeam`, `IsSetDualColoring`, `IsVeSeparablyDerivedColoring`,
  `IsDerivedColoring`.
* **Intended-domain witnesses**: positive and negative witnesses on `K_2` (`pathGraph 2`) and
  `pathGraph 3` / `caterpillarGraph`.

## Source correspondence

Corresponds to Definitions 1–16 and Section 1.4–2.3 notations of `arXiv:2205.02477`
(`arXiv-odd-edge-4-magic-new.tex`, ending at `\end{document}`).

## Formalization Notes

* `Sc-9` of `defn:perfect-total-labelings` (`L606`) prints `|f(x) - f(y) - f(xy)| = c` in
  place of `|f(x) + f(y) - f(xy)| = c` (cf. `(17*)` and `exa:8888888888` `(B)`).
  `IsStronglyTotalLabeling` uses `f(x) + f(y)` consistently via `WMagicEq .felicitousDifference`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Odd-Edge Intervals and Bipartite Partitions -/

section Intervals

/-- The odd-edge interval `[1, 2q - 1]^o`, guarded against `ℕ` subtraction at `q = 0`:
empty when `q = 0`, and `{1, 3, ..., 2q - 1}` when `q ≥ 1`. -/
def oddInterval (q : ℕ) : Set ℕ :=
  {n : ℕ | Odd n ∧ n < 2 * q}

lemma oddInterval_def (q : ℕ) : oddInterval q = {n : ℕ | Odd n ∧ n < 2 * q} := rfl

@[simp, grind =]
lemma mem_oddInterval_iff {q n : ℕ} : n ∈ oddInterval q ↔ Odd n ∧ n < 2 * q := Iff.rfl

@[simp]
lemma oddInterval_zero : oddInterval 0 = ∅ := by
  ext n; simp

/-- The finite set of odd integers in `[1, 2q - 1]`. -/
def oddFinset (q : ℕ) : Finset ℕ :=
  (Finset.range (2 * q)).filter Odd

lemma oddFinset_def (q : ℕ) : oddFinset q = (Finset.range (2 * q)).filter Odd := rfl

@[simp, grind =]
lemma mem_oddFinset_iff {q n : ℕ} : n ∈ oddFinset q ↔ Odd n ∧ n < 2 * q := by
  simp [oddFinset, and_comm]

@[simp]
lemma coe_oddFinset (q : ℕ) : (oddFinset q : Set ℕ) = oddInterval q := by
  ext n; simp

lemma oddFinset_zero : oddFinset 0 = ∅ := by simp [oddFinset]

lemma oddFinset_succ (q : ℕ) :
    oddFinset (q + 1) = insert (2 * q + 1) (oddFinset q) := by
  ext n
  simp only [mem_oddFinset_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hn, hlt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with hlt'' | heq'
      · exact Or.inr ⟨hn, hlt''⟩
      · exfalso; rw [heq'] at hn; exact Nat.not_odd_iff_even.mpr ⟨q, two_mul q⟩ hn
    · exact Or.inl (by omega)
  · rintro (rfl | ⟨hn, hlt⟩)
    · exact ⟨⟨q, by ring⟩, by omega⟩
    · exact ⟨hn, by omega⟩

@[simp]
lemma card_oddFinset (q : ℕ) : (oddFinset q).card = q := by
  induction q with
  | zero => simp [oddFinset_zero]
  | succ q ih =>
    rw [oddFinset_succ, Finset.card_insert_of_notMem, ih]
    simp only [mem_oddFinset_iff, not_and]
    intro _ hlt
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_succ (2 * q)))

lemma oddInterval_shift (m q : ℕ) :
    oddInterval (m + q) = oddInterval m ∪ (fun k ↦ k + 2 * m) '' oddInterval q := by
  ext n
  simp only [mem_oddInterval_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    by_cases hk : k < m
    · exact Or.inl ⟨⟨k, rfl⟩, by omega⟩
    · right
      refine ⟨2 * (k - m) + 1, ⟨⟨k - m, rfl⟩, by omega⟩, by omega⟩
  · rintro (⟨hn, hlt⟩ | ⟨x, ⟨⟨k, rfl⟩, hlt⟩, rfl⟩)
    · exact ⟨hn, by omega⟩
    · exact ⟨⟨k + m, by ring⟩, by omega⟩

lemma oddInterval_shift_disjoint (m q : ℕ) :
    Disjoint (oddInterval m) ((fun k ↦ k + 2 * m) '' oddInterval q) := by
  rw [Set.disjoint_left]
  rintro n ⟨_, h1⟩ ⟨x, _, rfl⟩
  dsimp only at h1 ⊢
  omega

end Intervals

section Bipartite

variable {V W : Type*}

/-- A full vertex bipartition `(X, Y)` of `G` covering every vertex of `V`. -/
structure IsBipartitePartition (G : SimpleGraph V) (X Y : Set V) : Prop where
  /-- `X` and `Y` are disjoint and every edge of `G` has one endpoint in `X` and one in `Y`. -/
  bipartite : G.IsBipartiteWith X Y
  /-- Every vertex belongs to `X` or `Y`. -/
  union_univ : X ∪ Y = Set.univ

lemma isBipartitePartition_def (G : SimpleGraph V) (X Y : Set V) :
    IsBipartitePartition G X Y ↔ G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =]
lemma isBipartitePartition_iff {G : SimpleGraph V} {X Y : Set V} :
    IsBipartitePartition G X Y ↔ G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ :=
  isBipartitePartition_def G X Y

lemma IsBipartitePartition.symm {G : SimpleGraph V} {X Y : Set V}
    (h : IsBipartitePartition G X Y) : IsBipartitePartition G Y X :=
  ⟨h.bipartite.symm, Set.union_comm X Y ▸ h.union_univ⟩

lemma isBipartitePartition_comm {G : SimpleGraph V} {X Y : Set V} :
    IsBipartitePartition G X Y ↔ IsBipartitePartition G Y X :=
  ⟨IsBipartitePartition.symm, IsBipartitePartition.symm⟩

lemma IsBipartitePartition.mem_or_mem {G : SimpleGraph V} {X Y : Set V}
    (h : IsBipartitePartition G X Y) (v : V) : v ∈ X ∨ v ∈ Y := by
  have hv : v ∈ X ∪ Y := h.union_univ ▸ Set.mem_univ v
  exact hv

lemma IsBipartitePartition.notMem_right_of_mem {G : SimpleGraph V} {X Y : Set V}
    (h : IsBipartitePartition G X Y) {v : V} (hv : v ∈ X) : v ∉ Y :=
  Set.disjoint_left.mp h.bipartite.disjoint hv

lemma IsBipartitePartition.notMem_left_of_mem {G : SimpleGraph V} {X Y : Set V}
    (h : IsBipartitePartition G X Y) {v : V} (hv : v ∈ Y) : v ∉ X :=
  Set.disjoint_right.mp h.bipartite.disjoint hv

lemma IsBipartitePartition.nonempty_of_adj {G : SimpleGraph V} {X Y : Set V}
    (h : IsBipartitePartition G X Y) {u v : V} (huv : G.Adj u v) :
    X.Nonempty ∧ Y.Nonempty := by
  rcases h.bipartite.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩

lemma IsBipartitePartition.comap_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {X Y : Set W} (h : IsBipartitePartition H X Y) :
    IsBipartitePartition G (e ⁻¹' X) (e ⁻¹' Y) where
  bipartite :=
    { disjoint := h.bipartite.disjoint.preimage e
      mem_of_adj := fun _ _ hadj ↦ h.bipartite.mem_of_adj (e.map_adj_iff.mpr hadj) }
  union_univ := by
    rw [← Set.preimage_union, h.union_univ, Set.preimage_univ]

lemma exists_isBipartitePartition_iff {G : SimpleGraph V} :
    (∃ X Y, IsBipartitePartition G X Y) ↔ G.IsBipartite := by
  constructor
  · rintro ⟨X, Y, h⟩
    exact isBipartite_iff_exists_isBipartiteWith.mpr ⟨X, Y, h.bipartite⟩
  · intro hBip
    obtain ⟨X, Y, h⟩ := isBipartite_iff_exists_isBipartiteWith.mp hBip
    refine ⟨X ∪ (X ∪ Y)ᶜ, Y, ?_, ?_⟩
    · refine ⟨?_, fun u v huv ↦ ?_⟩
      · rw [Set.disjoint_union_left]
        exact ⟨h.disjoint, Set.disjoint_left.mpr fun w hw hwc ↦ hw (Or.inr hwc)⟩
      · rcases h.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨Or.inl hu, hv⟩
        · exact Or.inr ⟨hu, Or.inl hv⟩
    · ext v
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, Set.mem_univ, iff_true]
      tauto

/-- On a connected graph, any two full bipartitions either agree or swap their two parts. -/
theorem IsBipartitePartition.eq_or_swap_of_connected {G : SimpleGraph V} (hConn : G.Connected)
    {X₁ Y₁ X₂ Y₂ : Set V} (h₁ : IsBipartitePartition G X₁ Y₁)
    (h₂ : IsBipartitePartition G X₂ Y₂) :
    (X₂ = X₁ ∧ Y₂ = Y₁) ∨ (X₂ = Y₁ ∧ Y₂ = X₁) := by
  have hadj_iff : ∀ {X Y : Set V}, IsBipartitePartition G X Y →
      ∀ {u v : V}, G.Adj u v → (u ∈ X ↔ v ∉ X) := by
    intro X Y h u v huv
    rcases h.bipartite.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact iff_of_true hu (h.notMem_left_of_mem hv)
    · exact iff_of_false (h.notMem_left_of_mem hu) (not_not.mpr hv)
  have hmem_iff : ∀ {X Y : Set V}, IsBipartitePartition G X Y →
      ∀ v : V, v ∈ Y ↔ v ∉ X := fun h v ↦
    ⟨h.notMem_left_of_mem, fun hn ↦ (h.mem_or_mem v).resolve_left hn⟩
  obtain ⟨v₀⟩ := hConn.nonempty
  by_cases h0 : v₀ ∈ X₁ ↔ v₀ ∈ X₂
  · left
    have hwalk : ∀ {a b : V}, G.Walk a b → (a ∈ X₁ ↔ a ∈ X₂) → (b ∈ X₁ ↔ b ∈ X₂) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        have h1ab := hadj_iff h₁ hab
        have h2ab := hadj_iff h₂ hab
        exact ih (by tauto)
    have hXeq : X₂ = X₁ := Set.ext fun v ↦
      (hwalk (hConn v₀ v).some h0).symm
    refine ⟨hXeq, Set.ext fun v ↦ ?_⟩
    rw [hmem_iff h₂, hmem_iff h₁, hXeq]
  · right
    have h0' : v₀ ∈ X₁ ↔ v₀ ∈ Y₂ := by
      rw [hmem_iff h₂]; tauto
    have hwalk : ∀ {a b : V}, G.Walk a b → (a ∈ X₁ ↔ a ∈ Y₂) → (b ∈ X₁ ↔ b ∈ Y₂) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        have h1ab := hadj_iff h₁ hab
        have h2ab := hadj_iff h₂.symm hab
        exact ih (by tauto)
    have hYeq : Y₂ = X₁ := Set.ext fun v ↦
      (hwalk (hConn v₀ v).some h0').symm
    refine ⟨Set.ext fun v ↦ ?_, hYeq⟩
    rw [hmem_iff h₂.symm, hmem_iff h₁, hYeq]

end Bipartite

/-! ### 2. Traditional Lattices, Topcode Matrices, and Graph Operations -/

section LatticesAndTopcode

/-- A traditional lattice `L(B)` in `ℝ^m` generated by `n` linearly independent vectors
`b : Fin n → EuclideanSpace ℝ (Fin m)` (`n ≤ m`), matching Definition 1. -/
structure TraditionalLattice (n m : ℕ) where
  /-- Rank bound `n ≤ m`. -/
  rank_le : n ≤ m
  /-- Basis generators in `ℝ^m`. -/
  generators : Fin n → EuclideanSpace ℝ (Fin m)
  /-- Linear independence over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ generators

/-- The `ℤ`-submodule of `EuclideanSpace ℝ (Fin m)` spanned by the basis of `L`. -/
noncomputable def TraditionalLattice.toSubmodule {n m : ℕ} (L : TraditionalLattice n m) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ (Set.range L.generators)

lemma TraditionalLattice.toSubmodule_def {n m : ℕ} (L : TraditionalLattice n m) :
    L.toSubmodule = Submodule.span ℤ (Set.range L.generators) := rfl

/-- Canonical embedding of an integer vector `ℤ^m` into `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def intVecToEuclidean (m : ℕ) : (Fin m → ℤ) →+ EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 (fun j ↦ (v j : ℝ))
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

@[simp, grind =]
lemma intVecToEuclidean_apply (m : ℕ) (v : Fin m → ℤ) (j : Fin m) :
    intVecToEuclidean m v j = (v j : ℝ) := rfl

lemma intVecToEuclidean_injective (m : ℕ) : Function.Injective (intVecToEuclidean m) := by
  intro x y h
  ext j
  have := congrArg (fun f : EuclideanSpace ℝ (Fin m) ↦ f j) h
  simpa using this

/-- An integer lattice generated by `n` linearly independent integer vectors in `ℤ^m`. -/
noncomputable def TraditionalLattice.ofInt {n m : ℕ} (hle : n ≤ m) (b : Fin n → Fin m → ℤ)
    (hb : LinearIndependent ℝ (fun i ↦ intVecToEuclidean m (b i))) :
    TraditionalLattice n m where
  rank_le := hle
  generators i := intVecToEuclidean m (b i)
  linearIndependent := hb

@[simp, grind =]
lemma TraditionalLattice.ofInt_generators {n m : ℕ} (hle : n ≤ m) (b : Fin n → Fin m → ℤ)
    (hb : LinearIndependent ℝ (fun i ↦ intVecToEuclidean m (b i))) (i : Fin n) :
    (TraditionalLattice.ofInt hle b hb).generators i = intVecToEuclidean m (b i) := rfl

/-- A `3 × q` Topcode-matrix `(X, E, Y)^T` with non-negative integer entries (Definition 2). -/
@[ext]
structure TopcodeMatrix (q : ℕ) where
  /-- First vertex-label vector `X`. -/
  xVec : Fin q → ℕ
  /-- Edge-label vector `E`. -/
  eVec : Fin q → ℕ
  /-- Second vertex-label vector `Y`. -/
  yVec : Fin q → ℕ

/-- The `3 × q` `Matrix (Fin 3) (Fin q) ℕ` corresponding to a `TopcodeMatrix q`. -/
def TopcodeMatrix.toMatrix {q : ℕ} (T : TopcodeMatrix q) : Matrix (Fin 3) (Fin q) ℕ :=
  Matrix.of fun i j ↦ match i with
    | 0 => T.xVec j
    | 1 => T.eVec j
    | 2 => T.yVec j

lemma TopcodeMatrix.toMatrix_def {q : ℕ} (T : TopcodeMatrix q) :
    T.toMatrix = Matrix.of (fun i j ↦ match i with
      | 0 => T.xVec j
      | 1 => T.eVec j
      | 2 => T.yVec j) := rfl

@[simp, grind =]
lemma TopcodeMatrix.toMatrix_zero {q : ℕ} (T : TopcodeMatrix q) (j : Fin q) :
    T.toMatrix 0 j = T.xVec j := rfl

@[simp, grind =]
lemma TopcodeMatrix.toMatrix_one {q : ℕ} (T : TopcodeMatrix q) (j : Fin q) :
    T.toMatrix 1 j = T.eVec j := rfl

@[simp, grind =]
lemma TopcodeMatrix.toMatrix_two {q : ℕ} (T : TopcodeMatrix q) (j : Fin q) :
    T.toMatrix 2 j = T.yVec j := rfl

/-- A `TopcodeMatrix q` is *evaluated* by `θ` if `e_i = θ(x_i, y_i)` for every column `i`. -/
def TopcodeMatrix.IsEvaluated {q : ℕ} (T : TopcodeMatrix q) (θ : ℕ → ℕ → ℕ) : Prop :=
  ∀ i : Fin q, T.eVec i = θ (T.xVec i) (T.yVec i)

lemma TopcodeMatrix.isEvaluated_def {q : ℕ} (T : TopcodeMatrix q) (θ : ℕ → ℕ → ℕ) :
    T.IsEvaluated θ ↔ ∀ i : Fin q, T.eVec i = θ (T.xVec i) (T.yVec i) := Iff.rfl

/-- The `e^-_+`-dual graph `G + xy - uv` obtained by removing edge `uv` and adding edge `xy`. -/
def ePlusMinusDual {V : Type*} (G : SimpleGraph V) (u v x y : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)} ⊔ SimpleGraph.fromEdgeSet {s(x, y)}

lemma ePlusMinusDual_def {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    ePlusMinusDual G u v x y = G.deleteEdges {s(u, v)} ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := rfl

/-- Graph `H` is an `e^-_+`-dual of `G` if `H ≃g G + xy - uv` for some `uv ∈ E(G)` and
`xy ∉ E(G)` with `x ≠ y`. -/
def IsEPlusMinusDual {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ u v x y : V, G.Adj u v ∧ x ≠ y ∧ ¬ G.Adj x y ∧ Nonempty (H ≃g ePlusMinusDual G u v x y)

lemma isEPlusMinusDual_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEPlusMinusDual G H ↔
      ∃ u v x y : V, G.Adj u v ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        Nonempty (H ≃g ePlusMinusDual G u v x y) := Iff.rfl

end LatticesAndTopcode

/-! ### 3. Caterpillars and Complex Graphs (Definitions 3–4) -/

section CaterpillarsAndComplexGraphs

/-- Two spine-leaf count sequences `a, b : Fin r → ℕ` define *uniform `M`-leaf complementary*
caterpillars `caterpillarGraph a` and `caterpillarGraph b` if `a i + b i = M` for all `i`. -/
def UniformLeafComplement {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) : Prop :=
  ∀ i : Fin r, a i + b i = M

lemma uniformLeafComplement_def {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) :
    UniformLeafComplement a b M ↔ ∀ i : Fin r, a i + b i = M := Iff.rfl

/-- Two spine-leaf count sequences `a, b : Fin r → ℕ` define *`M`-leaf complementary*
caterpillars if `a i + b (σ i) = M` for some permutation `σ` of `Fin r`. -/
def LeafComplement {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r, a i + b (σ i) = M

lemma leafComplement_def {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) :
    LeafComplement a b M ↔ ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r, a i + b (σ i) = M := Iff.rfl

lemma UniformLeafComplement.leafComplement {r : ℕ} {a b : Fin r → ℕ} {M : ℕ}
    (h : UniformLeafComplement a b M) : LeafComplement a b M :=
  ⟨Equiv.refl _, h⟩

/-- `caterpillarGraph c` is a *universal graph* of `caterpillarGraph a` and `caterpillarGraph b`
when `a i + b i = c i` for every spine vertex `i` (Definition 3). -/
def UniversalCaterpillar {r : ℕ} (a b c : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, a i + b i = c i

lemma universalCaterpillar_def {r : ℕ} (a b c : Fin r → ℕ) :
    UniversalCaterpillar a b c ↔ ∀ i : Fin r, a i + b i = c i := Iff.rfl

/-- A *complex graph* (Definition 4) on vertex type `V`: an underlying simple graph equipped with
a disjoint partition of `V` into nonempty real vertices `realSet` (`X°`) and nonempty imaginary
vertices `imagSet` (`Y□`) where every imaginary vertex has strictly positive degree (`< 0` signed
degree). -/
@[ext]
structure ComplexGraph (V : Type*) where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Real vertices `X°` (non-negative degree / leaf-degree). -/
  realSet : Set V
  /-- Imaginary vertices `Y□` (strictly negative image-degree / leaf-image-degree). -/
  imagSet : Set V
  /-- `X°` and `Y□` are disjoint. -/
  disjoint : Disjoint realSet imagSet
  /-- `X° ∪ Y□ = V`. -/
  union_univ : realSet ∪ imagSet = Set.univ
  /-- `X°` is nonempty. -/
  real_nonempty : realSet.Nonempty
  /-- `Y□` is nonempty. -/
  imag_nonempty : imagSet.Nonempty
  /-- Every imaginary vertex has strictly positive degree (`deg_G(v) < 0` in Definition 4). -/
  imag_degree_pos : ∀ v ∈ imagSet, (graph.neighborSet v).Nonempty

/-- Signed degree of a vertex in a finite `ComplexGraph`: `+(deg v)` on `X°` and `-(deg v)` on
`Y□`. -/
noncomputable def ComplexGraph.signedDegree {V : Type*} [Finite V] (G : ComplexGraph V)
    (v : V) : ℤ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact if v ∈ G.realSet then (G.graph.degree v : ℤ) else -(G.graph.degree v : ℤ)

lemma ComplexGraph.signedDegree_of_mem_real {V : Type*} [Finite V] (G : ComplexGraph V)
    {v : V} (hv : v ∈ G.realSet) :
    G.signedDegree v = ((G.graph.neighborSet v).ncard : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  simp only [ComplexGraph.signedDegree, hv, ↓reduceIte, ncard_neighborSet]

lemma ComplexGraph.signedDegree_of_mem_imag {V : Type*} [Finite V] (G : ComplexGraph V)
    {v : V} (hv : v ∈ G.imagSet) :
    G.signedDegree v = -((G.graph.neighborSet v).ncard : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hnr : v ∉ G.realSet := Set.disjoint_right.mp G.disjoint hv
  simp only [ComplexGraph.signedDegree, hnr, ↓reduceIte, ncard_neighborSet]

lemma ComplexGraph.signedDegree_neg_of_mem_imag {V : Type*} [Finite V] (G : ComplexGraph V)
    {v : V} (hv : v ∈ G.imagSet) : G.signedDegree v < 0 := by
  rw [G.signedDegree_of_mem_imag hv]
  have hpos : 0 < (G.graph.neighborSet v).ncard :=
    (Set.ncard_pos (s := G.graph.neighborSet v)).mpr (G.imag_degree_pos v hv)
  omega

lemma ComplexGraph.signedDegree_eq_degree_of_mem_real {V : Type*} [Fintype V]
    (G : ComplexGraph V) [DecidableRel G.graph.Adj] {v : V} (hv : v ∈ G.realSet) :
    G.signedDegree v = (G.graph.degree v : ℤ) := by
  rw [G.signedDegree_of_mem_real hv, ncard_neighborSet]

lemma ComplexGraph.signedDegree_eq_neg_degree_of_mem_imag {V : Type*} [Fintype V]
    (G : ComplexGraph V) [DecidableRel G.graph.Adj] {v : V} (hv : v ∈ G.imagSet) :
    G.signedDegree v = -(G.graph.degree v : ℤ) := by
  rw [G.signedDegree_of_mem_imag hv, ncard_neighborSet]

/-- Signed leaf-degree on spine vertices `Fin r` of a complex caterpillar: computes the signed
count of leaf neighbors `+(leafNeighbors (Sum.inl i)).ncard` on `realSet` and
`-(leafNeighbors (Sum.inl i)).ncard` on `imagSet` directly from `G.graph`. -/
noncomputable def ComplexGraph.signedLeafDegree {r : ℕ} (a : Fin r → ℕ)
    (G : ComplexGraph (Fin r ⊕ (Σ i : Fin r, Fin (a i)))) (i : Fin r) : ℤ := by
  classical
  exact if Sum.inl i ∈ G.realSet then ((G.graph.leafNeighbors (.inl i)).ncard : ℤ)
    else -((G.graph.leafNeighbors (.inl i)).ncard : ℤ)

lemma ComplexGraph.signedLeafDegree_eq_of_caterpillar {r : ℕ} (a : Fin r → ℕ)
    (G : ComplexGraph (Fin r ⊕ (Σ i : Fin r, Fin (a i)))) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ a ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ a ⟨0, hr⟩ ∧ 1 ≤ a ⟨r - 1, by omega⟩)
    (hG : G.graph = caterpillarGraph a) (i : Fin r) :
    G.signedLeafDegree a i =
      @ite _ (Sum.inl i ∈ G.realSet) (Classical.propDecidable _) (a i : ℤ) (-(a i : ℤ)) := by
  classical
  have hnc : (G.graph.leafNeighbors (.inl i)).ncard = a i := by
    rw [hG]
    exact ncard_leafNeighbors_caterpillarGraph_inl a hr hr1 hr2 i
  dsimp only [ComplexGraph.signedLeafDegree]
  rw [hnc]

/-- Uniformly `M`-complement complex graphic matching `M_comp<G, J>` (Problem 2): a vertex
bijection `e : V ≃ W` such that `signedDegree_G(v) + signedDegree_J(e v) = M` for all `v`. -/
def UniformComplementComplexMatching {V W : Type*} [Fintype V] [Fintype W]
    (G : ComplexGraph V) (J : ComplexGraph W) (M : ℤ) : Prop :=
  ∃ e : V ≃ W, ∀ v : V, G.signedDegree v + J.signedDegree (e v) = M

lemma uniformComplementComplexMatching_def {V W : Type*} [Fintype V] [Fintype W]
    (G : ComplexGraph V) (J : ComplexGraph W) (M : ℤ) :
    UniformComplementComplexMatching G J M ↔
      ∃ e : V ≃ W, ∀ v : V, G.signedDegree v + J.signedDegree (e v) = M := Iff.rfl

end CaterpillarsAndComplexGraphs

/-! ### 4. Total Colorings and Basic Labelings / Colorings (Definitions 5–7) -/

section TotalColorings

variable {V W : Type*}

private lemma int_natAbs_sub_comm (a b : ℕ) :
    Int.natAbs ((b : ℤ) - a) = Int.natAbs ((a : ℤ) - b) := by
  rw [← Int.natAbs_neg, neg_sub]

/-- For a finite simple graph, `G.edgeSet.ncard = G.edgeFinset.card`. -/
lemma edgeSet_ncard_eq_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  classical rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- A total coloring of `G` assigning a natural number to every vertex and every edge of `G`. -/
@[ext]
structure TotalColoring (G : SimpleGraph V) where
  /-- Vertex color assignment. -/
  vertex : V → ℕ
  /-- Edge color assignment on `G.edgeSet`. -/
  edge : G.EdgeLabeling ℕ

/-- Convenience accessor for the color of edge `x ~ y`. -/
def TotalColoring.edgeVal {G : SimpleGraph V} (f : TotalColoring G) (x y : V)
    (h : G.Adj x y) : ℕ :=
  f.edge.get x y h

lemma TotalColoring.edgeVal_def {G : SimpleGraph V} (f : TotalColoring G) (x y : V)
    (h : G.Adj x y) : f.edgeVal x y h = f.edge.get x y h := rfl

lemma TotalColoring.edgeVal_comm {G : SimpleGraph V} (f : TotalColoring G) (x y : V)
    (h : G.Adj x y) : f.edgeVal y x h.symm = f.edgeVal x y h :=
  f.edge.get_comm x y h.symm

/-- Construct a `TotalColoring` from a vertex map and a symmetric edge map. -/
def TotalColoring.mk' {G : SimpleGraph V} (fv : V → ℕ) (fe : ∀ x y : V, G.Adj x y → ℕ)
    (fe_symm : ∀ (x y : V) (h : G.Adj x y), fe y x h.symm = fe x y h) : TotalColoring G where
  vertex := fv
  edge := EdgeLabeling.mk fe fe_symm

@[simp, grind =]
lemma TotalColoring.mk'_vertex {G : SimpleGraph V} (fv : V → ℕ)
    (fe : ∀ x y : V, G.Adj x y → ℕ)
    (fe_symm : ∀ (x y : V) (h : G.Adj x y), fe y x h.symm = fe x y h) (v : V) :
    (TotalColoring.mk' (G := G) fv fe fe_symm).vertex v = fv v := rfl

@[simp, grind =]
lemma TotalColoring.mk'_edgeVal {G : SimpleGraph V} (fv : V → ℕ)
    (fe : ∀ x y : V, G.Adj x y → ℕ)
    (fe_symm : ∀ (x y : V) (h : G.Adj x y), fe y x h.symm = fe x y h)
    (x y : V) (h : G.Adj x y) :
    (TotalColoring.mk' (G := G) fv fe fe_symm).edgeVal x y h = fe x y h := rfl

/-- Pull back a `TotalColoring` along a graph embedding `φ : H ↪g G`. -/
def TotalColoring.pullback {G : SimpleGraph V} {H : SimpleGraph W}
    (f : TotalColoring G) (φ : H ↪g G) : TotalColoring H where
  vertex := f.vertex ∘ φ
  edge := f.edge.pullback φ.toHom

@[simp, grind =]
lemma TotalColoring.pullback_vertex {G : SimpleGraph V} {H : SimpleGraph W}
    (f : TotalColoring G) (φ : H ↪g G) (w : W) :
    (f.pullback φ).vertex w = f.vertex (φ w) := rfl

@[simp, grind =]
lemma TotalColoring.pullback_edgeVal {G : SimpleGraph V} {H : SimpleGraph W}
    (f : TotalColoring G) (φ : H ↪g G) (u v : W) (h : H.Adj u v) :
    (f.pullback φ).edgeVal u v h = f.edgeVal (φ u) (φ v) (φ.map_adj_iff.mpr h) := rfl

/-- Induced edge-difference coloring `θ(xy) = |θ(x) - θ(y)|` from a vertex labeling `θ`. -/
def edgeDiffLabeling (G : SimpleGraph V) (θ : V → ℕ) : G.EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ Int.natAbs ((θ x : ℤ) - θ y))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

@[simp, grind =]
lemma edgeDiffLabeling_get (G : SimpleGraph V) (θ : V → ℕ) (x y : V) (h : G.Adj x y) :
    (edgeDiffLabeling G θ).get x y h = Int.natAbs ((θ x : ℤ) - θ y) := rfl

/-- Total coloring induced by a vertex labeling `θ` with `f(xy) = |θ(x) - θ(y)|`. -/
def TotalColoring.ofVertex (G : SimpleGraph V) (θ : V → ℕ) : TotalColoring G where
  vertex := θ
  edge := edgeDiffLabeling G θ

@[simp, grind =]
lemma TotalColoring.ofVertex_vertex (G : SimpleGraph V) (θ : V → ℕ) (v : V) :
    (TotalColoring.ofVertex G θ).vertex v = θ v := rfl

@[simp, grind =]
lemma TotalColoring.ofVertex_edgeVal (G : SimpleGraph V) (θ : V → ℕ) (x y : V) (h : G.Adj x y) :
    (TotalColoring.ofVertex G θ).edgeVal x y h = Int.natAbs ((θ x : ℤ) - θ y) := rfl

/-- Non-injectivity of vertex colors is equivalent to `|f(V)| < |V|` (Condition `(1*)`). -/
lemma not_injective_iff_card_image_lt [Fintype V] (f : V → ℕ) :
    ¬ Function.Injective f ↔ (Finset.univ.image f).card < Fintype.card V := by
  classical
  rw [← Set.injOn_univ, ← Finset.coe_univ, Finset.card_image_iff.symm.not, Nat.lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨Finset.card_image_le.trans (by simp), h⟩, fun h ↦ h.2⟩

/-- Set-orderedness condition `C-6` / `(20*)`: every `x ∈ X` receives a strictly smaller label
than every `y ∈ Y` (equivalent to `max f(X) < min f(Y)` when `X, Y` are nonempty). -/
def IsSetOrdered (X Y : Set V) (f : V → ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, f x < f y

lemma isSetOrdered_def (X Y : Set V) (f : V → ℕ) :
    IsSetOrdered X Y f ↔ ∀ x ∈ X, ∀ y ∈ Y, f x < f y := Iff.rfl

@[simp, grind =]
lemma isSetOrdered_iff {X Y : Set V} {f : V → ℕ} :
    IsSetOrdered X Y f ↔ ∀ x ∈ X, ∀ y ∈ Y, f x < f y := Iff.rfl

lemma isSetOrdered_iff_sup'_lt_inf' [Fintype V] {X Y : Set V}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] (f : V → ℕ)
    (hX : (Finset.univ.filter (· ∈ X)).Nonempty)
    (hY : (Finset.univ.filter (· ∈ Y)).Nonempty) :
    IsSetOrdered X Y f ↔
      (Finset.univ.filter (· ∈ X)).sup' hX f < (Finset.univ.filter (· ∈ Y)).inf' hY f := by
  constructor
  · intro h
    rw [Finset.sup'_lt_iff]
    intro x hx
    rw [Finset.lt_inf'_iff]
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact h x hx y hy
  · intro h x hx y hy
    have hx' : x ∈ Finset.univ.filter (· ∈ X) := by simpa using hx
    have hy' : y ∈ Finset.univ.filter (· ∈ Y) := by simpa using hy
    exact lt_of_le_of_lt (Finset.le_sup' f hx')
      (lt_of_lt_of_le h (Finset.inf'_le f hy'))

/-- A Topcode-matrix induced from a `TotalColoring` via an enumeration of `G.edgeSet` (choosing
ordered endpoints `u, v` for each edge). -/
noncomputable def topcodeMatrixOfTotalColoring
    (G : SimpleGraph V) (f : TotalColoring G) {q : ℕ} (eEquiv : Fin q ≃ G.edgeSet) :
    TopcodeMatrix q where
  xVec i := f.vertex (eEquiv i).1.out.1
  eVec i := f.edge (eEquiv i)
  yVec i := f.vertex (eEquiv i).1.out.2

/-- Graceful labeling (Definition 5, `Lab-1`): injective `θ : V → [0, q]` with `0 ∈ range θ`
and induced edge differences `[1, q]`. -/
def IsGracefulLabeling (G : SimpleGraph V) (θ : V → ℕ) : Prop :=
  Function.Injective θ ∧ (∀ v, θ v ≤ G.edgeSet.ncard) ∧ (∃ v, θ v = 0) ∧
    Set.range (edgeDiffLabeling G θ) = Set.Icc 1 G.edgeSet.ncard

lemma isGracefulLabeling_def (G : SimpleGraph V) (θ : V → ℕ) :
    IsGracefulLabeling G θ ↔
      Function.Injective θ ∧ (∀ v, θ v ≤ G.edgeSet.ncard) ∧ (∃ v, θ v = 0) ∧
        Set.range (edgeDiffLabeling G θ) = Set.Icc 1 G.edgeSet.ncard := Iff.rfl

/-- Set-ordered graceful labeling (Definition 5, `Lab-2`) with respect to `(X, Y)`. -/
def IsSetOrderedGracefulLabeling (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsGracefulLabeling G θ ∧ IsSetOrdered X Y θ

lemma isSetOrderedGracefulLabeling_def (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) :
    IsSetOrderedGracefulLabeling G X Y θ ↔
      IsBipartitePartition G X Y ∧ IsGracefulLabeling G θ ∧ IsSetOrdered X Y θ := Iff.rfl

/-- Strongly graceful labeling (Definition 5, `Lab-3`): graceful labeling on a tree with a
perfect matching `M` satisfying `θ x + θ y = q` on matching edges. -/
def IsStronglyGracefulLabeling (G : SimpleGraph V) (θ : V → ℕ) : Prop :=
  G.IsTree ∧ IsGracefulLabeling G θ ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ ⦃u v : V⦄, M.Adj u v → θ u + θ v = G.edgeSet.ncard

/-- Set-ordered strongly graceful labeling (Definition 5, `Lab-4`). -/
def IsSetOrderedStronglyGracefulLabeling (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsStronglyGracefulLabeling G θ ∧ IsSetOrdered X Y θ

/-- Odd-graceful labeling (Definition 5, `Lab-5`): injective `θ : V → [0, 2q - 1]` with
`0 ∈ range θ` and induced edge differences `[1, 2q - 1]^o`. -/
def IsOddGracefulLabeling (G : SimpleGraph V) (θ : V → ℕ) : Prop :=
  Function.Injective θ ∧ (∀ v, θ v < 2 * G.edgeSet.ncard) ∧ (∃ v, θ v = 0) ∧
    Set.range (edgeDiffLabeling G θ) = oddInterval G.edgeSet.ncard

lemma isOddGracefulLabeling_def (G : SimpleGraph V) (θ : V → ℕ) :
    IsOddGracefulLabeling G θ ↔
      Function.Injective θ ∧ (∀ v, θ v < 2 * G.edgeSet.ncard) ∧ (∃ v, θ v = 0) ∧
        Set.range (edgeDiffLabeling G θ) = oddInterval G.edgeSet.ncard := Iff.rfl

/-- Set-ordered odd-graceful labeling (Definition 5, `Lab-6`). -/
def IsSetOrderedOddGracefulLabeling (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsOddGracefulLabeling G θ ∧ IsSetOrdered X Y θ

lemma isSetOrderedOddGracefulLabeling_def (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) :
    IsSetOrderedOddGracefulLabeling G X Y θ ↔
      IsBipartitePartition G X Y ∧ IsOddGracefulLabeling G θ ∧ IsSetOrdered X Y θ := Iff.rfl

/-- Strongly odd-graceful labeling (Definition 5, `Lab-7`). -/
def IsStronglyOddGracefulLabeling (G : SimpleGraph V) (θ : V → ℕ) : Prop :=
  G.IsTree ∧ IsOddGracefulLabeling G θ ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ ⦃u v : V⦄, M.Adj u v → θ u + θ v = 2 * G.edgeSet.ncard - 1

/-- Set-ordered strongly odd-graceful labeling (Definition 5, `Lab-8`). -/
def IsSetOrderedStronglyOddGracefulLabeling
    (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsStronglyOddGracefulLabeling G θ ∧ IsSetOrdered X Y θ

/-- Graceful coloring (Definition 6(i)): non-injective `θ : V → [0, q]` with `0 ∈ range θ`
and induced edge differences `[1, q]`. -/
def IsGracefulColoring (G : SimpleGraph V) (θ : V → ℕ) : Prop :=
  ¬ Function.Injective θ ∧ (∀ v, θ v ≤ G.edgeSet.ncard) ∧ (∃ v, θ v = 0) ∧
    Set.range (edgeDiffLabeling G θ) = Set.Icc 1 G.edgeSet.ncard

/-- Set-ordered graceful coloring (Definition 6(ii)). -/
def IsSetOrderedGracefulColoring (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsGracefulColoring G θ ∧ IsSetOrdered X Y θ

/-- Odd-graceful coloring (Definition 6(iii)). -/
def IsOddGracefulColoring (G : SimpleGraph V) (θ : V → ℕ) : Prop :=
  ¬ Function.Injective θ ∧ (∀ v, θ v < 2 * G.edgeSet.ncard) ∧ (∃ v, θ v = 0) ∧
    Set.range (edgeDiffLabeling G θ) = oddInterval G.edgeSet.ncard

/-- Set-ordered odd-graceful coloring (Definition 6(iv)). -/
def IsSetOrderedOddGracefulColoring (G : SimpleGraph V) (X Y : Set V) (θ : V → ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsOddGracefulColoring G θ ∧ IsSetOrdered X Y θ

/-- The 20 total-coloring constraint conditions `(1*)`–`(20*)` of Definition 7 on vertex type `V`.
-/
inductive TotalColoringCondition (V : Type*) where
  | properVertexLt
  | properEdgeInjective
  | vertexRangeIcc (M : ℕ)
  | vertexOddRange
  | edgeRangeGraceful
  | edgeRangeModuloZero
  | edgeRangeOddGraceful
  | edgeRangeEven
  | edgeRangeSequential (c : ℕ)
  | eqEdgeGraceful
  | eqEdgeFelicitous
  | eqEdgeEvenOdd
  | eqEdgeModuloQ
  | eqEdgeModuloTwoQ
  | eqEdgeDifference (k : ℕ)
  | eqGracefulDifference (k : ℕ)
  | eqFelicitousDifference (k : ℕ)
  | eqEdgeMagic (k : ℕ)
  | moduloOrdered
  | setOrdered (X Y : Set V)

/-- Interpretation of a single Definition 7 constraint on `G` and `f : TotalColoring G`. -/
def SatisfiesTotalCondition (G : SimpleGraph V) (f : TotalColoring G) :
    TotalColoringCondition V → Prop
  | .properVertexLt => ¬ Function.Injective f.vertex
  | .properEdgeInjective => Function.Injective f.edge
  | .vertexRangeIcc M => (∀ v, 1 ≤ f.vertex v ∧ f.vertex v ≤ M) ∧ ∃ v, f.vertex v = 1
  | .vertexOddRange =>
      (∀ v, 1 ≤ f.vertex v ∧ f.vertex v ≤ 2 * G.edgeSet.ncard + 1) ∧
        (∃ n ∈ Set.Icc 1 (2 * G.edgeSet.ncard + 1), n ∉ Set.range f.vertex) ∧
        ∃ v, f.vertex v = 1
  | .edgeRangeGraceful => Set.range f.edge = Set.Icc 1 G.edgeSet.ncard
  | .edgeRangeModuloZero => Set.range f.edge = Set.Ico 0 G.edgeSet.ncard
  | .edgeRangeOddGraceful => Set.range f.edge = oddInterval G.edgeSet.ncard
  | .edgeRangeEven =>
      Set.range f.edge = {n : ℕ | Even n ∧ 2 ≤ n ∧ n ≤ 2 * G.edgeSet.ncard}
  | .edgeRangeSequential c => Set.range f.edge = Set.Ico c (c + G.edgeSet.ncard)
  | .eqEdgeGraceful =>
      ∀ u v (h : G.Adj u v), f.edgeVal u v h = Int.natAbs ((f.vertex u : ℤ) - f.vertex v)
  | .eqEdgeFelicitous =>
      ∀ u v (h : G.Adj u v), f.edgeVal u v h = f.vertex u + f.vertex v
  | .eqEdgeEvenOdd =>
      ∀ u v (h : G.Adj u v),
        f.edgeVal u v h =
          if Even (f.vertex u + f.vertex v) then f.vertex u + f.vertex v
          else f.vertex u + f.vertex v + 1
  | .eqEdgeModuloQ =>
      ∀ u v (h : G.Adj u v),
        f.edgeVal u v h = (f.vertex u + f.vertex v) % G.edgeSet.ncard
  | .eqEdgeModuloTwoQ =>
      ∀ u v (h : G.Adj u v),
        Nat.ModEq (2 * G.edgeSet.ncard) (f.edgeVal u v h) (f.vertex u + f.vertex v)
  | .eqEdgeDifference k =>
      0 < k ∧ ∀ u v (h : G.Adj u v),
        f.edgeVal u v h + Int.natAbs ((f.vertex u : ℤ) - f.vertex v) = k
  | .eqGracefulDifference k =>
      ∀ u v (h : G.Adj u v),
        Int.natAbs ((f.edgeVal u v h : ℤ) - Int.natAbs ((f.vertex u : ℤ) - f.vertex v)) = k
  | .eqFelicitousDifference k =>
      ∀ u v (h : G.Adj u v),
        Int.natAbs ((f.vertex u + f.vertex v : ℤ) - f.edgeVal u v h) = k
  | .eqEdgeMagic k =>
      0 < k ∧ ∀ u v (h : G.Adj u v),
        f.vertex u + f.edgeVal u v h + f.vertex v = k
  | .moduloOrdered =>
      ∃ k : ℕ, ∀ u v (_ : G.Adj u v),
        min (f.vertex u) (f.vertex v) ≤ k ∧ k < max (f.vertex u) (f.vertex v)
  | .setOrdered X Y =>
      IsBipartitePartition G X Y ∧ IsSetOrdered X Y f.vertex

@[simp] lemma satisfiesTotalCondition_properVertexLt (G : SimpleGraph V) (f : TotalColoring G) :
    SatisfiesTotalCondition G f .properVertexLt ↔ ¬ Function.Injective f.vertex := Iff.rfl

@[simp] lemma satisfiesTotalCondition_vertexRangeIcc (G : SimpleGraph V) (f : TotalColoring G)
    (M : ℕ) :
    SatisfiesTotalCondition G f (.vertexRangeIcc M) ↔
      (∀ v, 1 ≤ f.vertex v ∧ f.vertex v ≤ M) ∧ ∃ v, f.vertex v = 1 := Iff.rfl

@[simp] lemma satisfiesTotalCondition_edgeRangeGraceful (G : SimpleGraph V) (f : TotalColoring G) :
    SatisfiesTotalCondition G f .edgeRangeGraceful ↔
      Set.range f.edge = Set.Icc 1 G.edgeSet.ncard := Iff.rfl

@[simp] lemma satisfiesTotalCondition_eqEdgeGraceful (G : SimpleGraph V) (f : TotalColoring G) :
    SatisfiesTotalCondition G f .eqEdgeGraceful ↔
      ∀ u v (h : G.Adj u v), f.edgeVal u v h = Int.natAbs ((f.vertex u : ℤ) - f.vertex v) :=
  Iff.rfl

@[simp] lemma satisfiesTotalCondition_setOrdered (G : SimpleGraph V) (f : TotalColoring G)
    (X Y : Set V) :
    SatisfiesTotalCondition G f (.setOrdered X Y) ↔
      IsBipartitePartition G X Y ∧ IsSetOrdered X Y f.vertex :=
  Iff.rfl

end TotalColorings

/-! ### 5. Four $W$-Magic Types: Odd-Edge, Standard, Strongly, Twin, Multi-Tuple, Derived -/

section WMagic

variable {V W : Type*}

/-- The four $W$-magic families (Definitions 8–9). -/
inductive WMagicKind : Type
  | edgeMagic
  | edgeDifference
  | felicitousDifference
  | gracefulDifference
  deriving DecidableEq, Repr

/-- The defining arithmetic relation on an edge for each `WMagicKind` and constant `k`. -/
def WMagicEq : WMagicKind → ℕ → ℕ → ℕ → ℕ → Prop
  | .edgeMagic, k, uVal, vVal, eVal => 0 < k ∧ uVal + eVal + vVal = k
  | .edgeDifference, k, uVal, vVal, eVal =>
      0 < k ∧ eVal + Int.natAbs ((uVal : ℤ) - vVal) = k
  | .felicitousDifference, k, uVal, vVal, eVal =>
      Int.natAbs ((uVal + vVal : ℤ) - eVal) = k
  | .gracefulDifference, k, uVal, vVal, eVal =>
      Int.natAbs ((Int.natAbs ((uVal : ℤ) - vVal) : ℤ) - eVal) = k

@[simp, grind =]
lemma wMagicEq_edgeMagic {k u v e : ℕ} :
    WMagicEq .edgeMagic k u v e ↔ 0 < k ∧ u + e + v = k := Iff.rfl

@[simp, grind =]
lemma wMagicEq_edgeDifference {k u v e : ℕ} :
    WMagicEq .edgeDifference k u v e ↔ 0 < k ∧ e + Int.natAbs ((u : ℤ) - v) = k := Iff.rfl

@[simp, grind =]
lemma wMagicEq_felicitousDifference {k u v e : ℕ} :
    WMagicEq .felicitousDifference k u v e ↔ Int.natAbs ((u + v : ℤ) - e) = k := Iff.rfl

@[simp, grind =]
lemma wMagicEq_gracefulDifference {k u v e : ℕ} :
    WMagicEq .gracefulDifference k u v e ↔
      Int.natAbs ((Int.natAbs ((u : ℤ) - v) : ℤ) - e) = k := Iff.rfl

lemma WMagicEq.symm {kind : WMagicKind} {k u v e : ℕ} (h : WMagicEq kind k u v e) :
    WMagicEq kind k v u e := by
  cases kind <;> simp_all [int_natAbs_sub_comm] <;> omega

lemma wMagicEq_comm {kind : WMagicKind} {k u v e : ℕ} :
    WMagicEq kind k u v e ↔ WMagicEq kind k v u e :=
  ⟨WMagicEq.symm, WMagicEq.symm⟩

/-- Shared specification for odd-edge $W$-magic total labelings/colorings (Definitions 8–9):
vertex colors in `[0, 2q - 1]`, edge color set `[1, 2q - 1]^o`, and `WMagicEq` on all edges. -/
def IsOddEdgeWMagicTotalSpec
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) : Prop :=
  (∀ v : V, f.vertex v < 2 * G.edgeSet.ncard) ∧
    Set.range f.edge = oddInterval G.edgeSet.ncard ∧
    ∀ u v (h : G.Adj u v), WMagicEq kind k (f.vertex u) (f.vertex v) (f.edgeVal u v h)

lemma isOddEdgeWMagicTotalSpec_def
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) :
    IsOddEdgeWMagicTotalSpec kind G f k ↔
      (∀ v : V, f.vertex v < 2 * G.edgeSet.ncard) ∧
        Set.range f.edge = oddInterval G.edgeSet.ncard ∧
        ∀ u v (h : G.Adj u v), WMagicEq kind k (f.vertex u) (f.vertex v) (f.edgeVal u v h) :=
  Iff.rfl

/-- Odd-edge $W$-magic total labeling (Definition 9): injective vertex colors. -/
def IsOddEdgeWMagicTotalLabeling
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) : Prop :=
  IsOddEdgeWMagicTotalSpec kind G f k ∧ Function.Injective f.vertex

lemma isOddEdgeWMagicTotalLabeling_def
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) :
    IsOddEdgeWMagicTotalLabeling kind G f k ↔
      IsOddEdgeWMagicTotalSpec kind G f k ∧ Function.Injective f.vertex := Iff.rfl

/-- Odd-edge $W$-magic total coloring (Definition 9): at least two vertices share a color. -/
def IsOddEdgeWMagicTotalColoring
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) : Prop :=
  IsOddEdgeWMagicTotalSpec kind G f k ∧ ¬ Function.Injective f.vertex

lemma isOddEdgeWMagicTotalColoring_def
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) :
    IsOddEdgeWMagicTotalColoring kind G f k ↔
      IsOddEdgeWMagicTotalSpec kind G f k ∧ ¬ Function.Injective f.vertex := Iff.rfl

/-- Set-ordered odd-edge $W$-magic specification on bipartition `(X, Y)`. -/
def IsSetOrderedOddEdgeWMagicTotalSpec (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsOddEdgeWMagicTotalSpec kind G f k ∧ IsSetOrdered X Y f.vertex

lemma isSetOrderedOddEdgeWMagicTotalSpec_def
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) :
    IsSetOrderedOddEdgeWMagicTotalSpec kind G X Y f k ↔
      IsBipartitePartition G X Y ∧ IsOddEdgeWMagicTotalSpec kind G f k ∧
        IsSetOrdered X Y f.vertex := Iff.rfl

/-- Set-ordered odd-edge $W$-magic total labeling (Definition 8). -/
def IsSetOrderedOddEdgeWMagicTotalLabeling
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) : Prop :=
  IsSetOrderedOddEdgeWMagicTotalSpec kind G X Y f k ∧ Function.Injective f.vertex

lemma isSetOrderedOddEdgeWMagicTotalLabeling_def
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) :
    IsSetOrderedOddEdgeWMagicTotalLabeling kind G X Y f k ↔
      IsSetOrderedOddEdgeWMagicTotalSpec kind G X Y f k ∧ Function.Injective f.vertex := Iff.rfl

/-- Set-ordered odd-edge $W$-magic total coloring (Definition 9). -/
def IsSetOrderedOddEdgeWMagicTotalColoring
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) : Prop :=
  IsSetOrderedOddEdgeWMagicTotalSpec kind G X Y f k ∧ ¬ Function.Injective f.vertex

lemma isSetOrderedOddEdgeWMagicTotalColoring_def
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) :
    IsSetOrderedOddEdgeWMagicTotalColoring kind G X Y f k ↔
      IsSetOrderedOddEdgeWMagicTotalSpec kind G X Y f k ∧ ¬ Function.Injective f.vertex := Iff.rfl

/-- Standard `[0, q]`-vertex, `[1, q]`-edge $W$-magic total specification (Definition 10). -/
def IsWMagicTotalSpec
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) : Prop :=
  (∀ v : V, f.vertex v ≤ G.edgeSet.ncard) ∧
    Set.range f.edge = Set.Icc 1 G.edgeSet.ncard ∧
    ∀ u v (h : G.Adj u v), WMagicEq kind k (f.vertex u) (f.vertex v) (f.edgeVal u v h)

lemma isWMagicTotalSpec_def
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) :
    IsWMagicTotalSpec kind G f k ↔
      (∀ v : V, f.vertex v ≤ G.edgeSet.ncard) ∧
        Set.range f.edge = Set.Icc 1 G.edgeSet.ncard ∧
        ∀ u v (h : G.Adj u v), WMagicEq kind k (f.vertex u) (f.vertex v) (f.edgeVal u v h) :=
  Iff.rfl

/-- Standard `[0, q]`-vertex, `[1, q]`-edge $W$-magic total labeling. -/
def IsWMagicTotalLabeling
    (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G) (k : ℕ) : Prop :=
  IsWMagicTotalSpec kind G f k ∧ Function.Injective f.vertex

/-- Standard set-ordered `[0, q]`-vertex, `[1, q]`-edge $W$-magic total labeling. -/
def IsSetOrderedWMagicTotalLabeling
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsWMagicTotalLabeling kind G f k ∧ IsSetOrdered X Y f.vertex

lemma isSetOrderedWMagicTotalLabeling_def
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) :
    IsSetOrderedWMagicTotalLabeling kind G X Y f k ↔
      IsBipartitePartition G X Y ∧ IsWMagicTotalLabeling kind G f k ∧
        IsSetOrdered X Y f.vertex := Iff.rfl

/-- Set-ordered strongly (odd-edge) $W$-magic total labelings (Definition 10, `Sp-1`..`Sp-8`):
when `odd = false`, codomain is `[0, q]` and edges `[1, q]`; when `odd = true`, codomain is
`[0, 2q - 1]` and edges `[1, 2q - 1]^o`, with perfect matching `M` satisfying
`f(u) + f(v) = cMatch`. -/
def IsStronglyTotalLabeling (odd : Bool)
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k cMatch : ℕ) : Prop :=
  G.IsTree ∧
    (if odd then IsSetOrderedOddEdgeWMagicTotalLabeling kind G X Y f k
     else IsSetOrderedWMagicTotalLabeling kind G X Y f k) ∧
    (∃ v, f.vertex v = 0) ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ ⦃u v : V⦄, M.Adj u v → f.vertex u + f.vertex v = cMatch

/-- Twin odd-edge $W$-magic specification on a pair of bipartite graphs `(G, T)`
(Definitions 11–12): `setOrd = true` enforces set-orderedness on both `F` and `F^*`;
`perfect = true` enforces `F(V(G)) ∪ F^*(V(T)) = [0, 2q]`. -/
def IsTwinOddEdgeWMagicTotalSpec
    (setOrd perfect : Bool) (kind : WMagicKind)
    (G : SimpleGraph V) (XG YG : Set V) (F : TotalColoring G) (k : ℕ)
    (H : SimpleGraph W) (XH YH : Set W) (F' : TotalColoring H) (c : ℕ) : Prop :=
  G.edgeSet.ncard = H.edgeSet.ncard ∧
    IsBipartitePartition G XG YG ∧
    (if setOrd then IsSetOrderedOddEdgeWMagicTotalSpec kind G XG YG F k
     else IsOddEdgeWMagicTotalSpec kind G F k) ∧
    IsBipartitePartition H XH YH ∧
    (if setOrd then IsSetOrdered XH YH F'.vertex else True) ∧
    Set.range F'.edge = oddInterval H.edgeSet.ncard ∧
    (∀ u v (h : H.Adj u v), WMagicEq kind c (F'.vertex u) (F'.vertex v) (F'.edgeVal u v h)) ∧
    (∀ v : V, F.vertex v ≤ 2 * G.edgeSet.ncard) ∧
    (∀ w : W, F'.vertex w ≤ 2 * G.edgeSet.ncard) ∧
    (if perfect then Set.range F.vertex ∪ Set.range F'.vertex = Set.Icc 0 (2 * G.edgeSet.ncard)
     else True)

/-- Twin (set-ordered / perfect) odd-edge $W$-magic total labeling (Definition 11). -/
def IsTwinOddEdgeWMagicTotalLabeling
    (setOrd perfect : Bool) (kind : WMagicKind)
    (G : SimpleGraph V) (XG YG : Set V) (F : TotalColoring G) (k : ℕ)
    (H : SimpleGraph W) (XH YH : Set W) (F' : TotalColoring H) (c : ℕ) : Prop :=
  IsTwinOddEdgeWMagicTotalSpec setOrd perfect kind G XG YG F k H XH YH F' c ∧
    Function.Injective F.vertex ∧ Function.Injective F'.vertex

/-- Twin odd-edge $W$-magic total coloring (Definition 12): at least one component has two
distinct vertices receiving the same color. -/
def IsTwinOddEdgeWMagicTotalColoring
    (setOrd perfect : Bool) (kind : WMagicKind)
    (G : SimpleGraph V) (XG YG : Set V) (F : TotalColoring G) (k : ℕ)
    (H : SimpleGraph W) (XH YH : Set W) (F' : TotalColoring H) (c : ℕ) : Prop :=
  IsTwinOddEdgeWMagicTotalSpec setOrd perfect kind G XG YG F k H XH YH F' c ∧
    (¬ Function.Injective F.vertex ∨ ¬ Function.Injective F'.vertex)

/-- Edge-matching $W$-magic total labeling (Example 7, `exa:33-edge-matching`):
`f(e) + h(e) = 2q` for every edge `e` on `G`. -/
def IsEdgeMatchingTotalLabeling
    (kind : WMagicKind) (G : SimpleGraph V) (f h : TotalColoring G) (kf kh : ℕ) : Prop :=
  IsOddEdgeWMagicTotalLabeling kind G f kf ∧
    IsOddEdgeWMagicTotalLabeling kind G h kh ∧
    ∀ e : G.edgeSet, f.edge e + h.edge e = 2 * G.edgeSet.ncard

/-- `$m$-tuple` odd-edge $W$-magic total labeling/coloring across graphs `G i` (Definition 13,
requiring `0 < m` so `G_0` exists and carries a genuine odd-edge $W$-magic total specification,
and allowing per-component `kind : Fin m → WMagicKind`). -/
def IsMTupleOddEdgeWMagic {m : ℕ} (hm : 0 < m) {Vi : Fin m → Type*}
    (Gi : ∀ i, SimpleGraph (Vi i))
    (kind : Fin m → WMagicKind) (q M : ℕ) (Fi : ∀ i, TotalColoring (Gi i)) (c : Fin m → ℕ) :
    Prop :=
  IsOddEdgeWMagicTotalSpec (kind ⟨0, hm⟩) (Gi ⟨0, hm⟩) (Fi ⟨0, hm⟩) (c ⟨0, hm⟩) ∧
    (∀ i, (Gi i).edgeSet.ncard = q) ∧
    (∀ i, Set.range (Fi i).edge = oddInterval q) ∧
    (∀ i u v (h : (Gi i).Adj u v),
      WMagicEq (kind i) (c i) ((Fi i).vertex u) ((Fi i).vertex v) ((Fi i).edgeVal u v h)) ∧
    (∀ i v, (Fi i).vertex v ≤ M)

/-- `$m$-tuple` odd-edge Topcode-matrix team (Definition 14). -/
def IsMTupleTopcodeTeam {m n : ℕ} (T : Fin m → TopcodeMatrix n)
    (kind : Fin m → WMagicKind) (c : Fin m → ℕ) (M : ℕ) : Prop :=
  (∀ i j, (T i).xVec j ≤ M ∧ (T i).yVec j ≤ M) ∧
    (∀ i, Set.range (T i).eVec = oddInterval n) ∧
    (∀ i j, WMagicEq (kind i) (c i) ((T i).xVec j) ((T i).yVec j) ((T i).eVec j))

/-- Set-dual total coloring condition (Definition 15): a set-dual transformation yielding
non-injective vertex colors (`¬ Function.Injective f.vertex`). -/
def IsSetDualColoring
    (kind : WMagicKind) (G : SimpleGraph V) (X Y : Set V)
    (f : TotalColoring G) (k : ℕ) : Prop :=
  IsBipartitePartition G X Y ∧ IsWMagicTotalSpec kind G f k ∧
    IsSetOrdered X Y f.vertex ∧ ¬ Function.Injective f.vertex

/-- `ve`-separably derived odd-edge $W$-magic total coloring `θ` of an odd-edge $W$-magic total
coloring `f` (Definition 16(1) & Remark 2): `f` satisfies `IsOddEdgeWMagicTotalSpec`, `θ` permutes
`f`'s vertex color multiset on vertices and edge color multiset on edges, and `θ` satisfies
`WMagicEq` at every edge (witnessed by two distinct vertices) and at every vertex (witnessed by
another vertex and an edge). -/
def IsVeSeparablyDerivedColoring
    (kind : WMagicKind) (G : SimpleGraph V) (f θ : TotalColoring G) (c : ℕ) : Prop :=
  IsOddEdgeWMagicTotalSpec kind G f c ∧
    (∃ σV : Equiv.Perm V, ∀ v, θ.vertex v = f.vertex (σV v)) ∧
    (∃ σE : Equiv.Perm G.edgeSet, ∀ e, θ.edge e = f.edge (σE e)) ∧
    (∀ e : G.edgeSet, ∃ x z : V, x ≠ z ∧ WMagicEq kind c (θ.vertex x) (θ.vertex z) (θ.edge e)) ∧
    (∀ y : V, ∃ t : V, ∃ e : G.edgeSet, y ≠ t ∧
      WMagicEq kind c (θ.vertex y) (θ.vertex t) (θ.edge e))

/-- Derived odd-edge $W$-magic total coloring `φ` of an odd-edge $W$-magic total coloring `f`
(Definition 16(2)): `f` satisfies `IsOddEdgeWMagicTotalSpec`, `φ` permutes the combined multiset of
vertex and edge colors across `V(G) ⊕ G.edgeSet`, and every element `z` participates in a
`WMagicEq` triple with two other distinct elements (`x ≠ y ∧ z ≠ x ∧ z ≠ y`). -/
def IsDerivedColoring
    (kind : WMagicKind) (G : SimpleGraph V) (f φ : TotalColoring G) (c : ℕ) : Prop :=
  IsOddEdgeWMagicTotalSpec kind G f c ∧
    (∃ σ : Equiv.Perm (V ⊕ G.edgeSet),
      ∀ z : V ⊕ G.edgeSet,
        Sum.elim φ.vertex φ.edge z = Sum.elim f.vertex f.edge (σ z)) ∧
    (∀ z : V ⊕ G.edgeSet, ∃ x y : V ⊕ G.edgeSet,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      let vz := Sum.elim φ.vertex φ.edge z
      let vx := Sum.elim φ.vertex φ.edge x
      let vy := Sum.elim φ.vertex φ.edge y
      WMagicEq kind c vz vx vy ∨ WMagicEq kind c vx vy vz)

end WMagic

/-! ### 6. Intended-Domain Sanity Checks (Positive & Negative Witnesses) -/

section SanityWitnesses

/-- The canonical bipartition `(X, Y)` of `pathGraph 2` (`K_2`) with `X = {0}` and `Y = {1}`. -/
def path2X : Set (Fin 2) := {0}

lemma path2X_def : path2X = ({0} : Set (Fin 2)) := rfl

@[simp]
lemma mem_path2X_iff (x : Fin 2) : x ∈ path2X ↔ x = 0 := Iff.rfl

/-- The second part `{1}` of the canonical bipartition of `pathGraph 2` (`K_2`). -/
def path2Y : Set (Fin 2) := {1}

lemma path2Y_def : path2Y = ({1} : Set (Fin 2)) := rfl

@[simp]
lemma mem_path2Y_iff (y : Fin 2) : y ∈ path2Y ↔ y = 1 := Iff.rfl

private lemma isBipartitePartition_path2 : IsBipartitePartition (pathGraph 2) path2X path2Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        simp only [path2X, path2Y, Set.mem_singleton_iff] at hx hy
        omega
      mem_of_adj := fun u v huv ↦ by
        rw [pathGraph_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all [path2X, path2Y] }
  union_univ := by
    ext v; fin_cases v <;> simp [path2X, path2Y]

private lemma ncard_edgeSet_path2 : (pathGraph 2).edgeSet.ncard = 1 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have h := (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)).card_edgeFinset
  simpa using h

/-- Positive intended-domain witness: `pathGraph 2` (`K_2`) admits a set-ordered odd-graceful
labeling `0 ↦ 0, 1 ↦ 1`, confirming `oddInterval 1 = {1}` and `x < 2q` match `C-3`. -/
theorem pathGraph_two_setOrderedOddGracefulLabeling :
    IsSetOrderedOddGracefulLabeling (pathGraph 2) path2X path2Y Fin.val := by
  refine ⟨isBipartitePartition_path2, ⟨Fin.val_injective, ?_, ⟨0, rfl⟩, ?_⟩, ?_⟩
  · intro v; rw [ncard_edgeSet_path2]; omega
  · rw [ncard_edgeSet_path2]
    ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 2).Adj u v := by simpa using he
      change (edgeDiffLabeling (pathGraph 2) Fin.val).get u v hadj ∈ oddInterval 1
      rw [edgeDiffLabeling_get, mem_oddInterval_iff]
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> simp at hadj ⊢
    · rintro ⟨hn, hlt⟩
      have hn1 : n = 1 := by
        obtain ⟨k, rfl⟩ := hn
        omega
      subst hn1
      have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
      refine ⟨⟨s(0, 1), h01⟩, ?_⟩
      change (edgeDiffLabeling (pathGraph 2) Fin.val).get 0 1 h01 = 1
      rw [edgeDiffLabeling_get]
      decide
  · intro x hx y hy
    simp only [path2X, path2Y, Set.mem_singleton_iff] at hx hy
    subst hx hy
    omega

/-- Positive intended-domain witness: `pathGraph 2` (`K_2`) admits an odd-edge
$W$-magic total coloring (`vertex ≡ 0`, `edge ≡ 1`) for every `kind : WMagicKind`. -/
theorem pathGraph_two_oddEdgeWMagicTotalColoring (kind : WMagicKind) :
    IsOddEdgeWMagicTotalColoring kind (pathGraph 2)
      (TotalColoring.mk' (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)) 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro _; rw [ncard_edgeSet_path2]; simp
  · rw [ncard_edgeSet_path2]
    ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 2).Adj u v := by simpa using he
      change (TotalColoring.mk' (G := pathGraph 2)
        (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)).edgeVal u v hadj ∈ oddInterval 1
      simp
    · rintro ⟨hn, hlt⟩
      have hn1 : n = 1 := by obtain ⟨k, rfl⟩ := hn; omega
      subst hn1
      have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
      refine ⟨⟨s(0, 1), h01⟩, ?_⟩
      change (TotalColoring.mk' (G := pathGraph 2)
        (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)).edgeVal 0 1 h01 = 1
      simp
  · intro u v huv
    cases kind <;> simp [WMagicEq]
  · intro hinj
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    simp at h01

/-- Negative sanity check: the triangle `completeGraph (Fin 3)` has no full bipartition. -/
theorem not_exists_isBipartitePartition_completeGraph_three :
    ¬ ∃ X Y, IsBipartitePartition (⊤ : SimpleGraph (Fin 3)) X Y := by
  rintro ⟨X, Y, h⟩
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  rcases h.mem_or_mem 0 with h0 | h0
  · rcases h.mem_or_mem 1 with h1 | h1
    · exact h.notMem_right_of_mem h1 (h.bipartite.mem_of_mem_adj h0 h01)
    · rcases h.mem_or_mem 2 with h2 | h2
      · exact h.notMem_right_of_mem h2 (h.bipartite.mem_of_mem_adj h0 h02)
      · exact h.notMem_left_of_mem h2 (h.bipartite.symm.mem_of_mem_adj h1 h12)
  · rcases h.mem_or_mem 1 with h1 | h1
    · rcases h.mem_or_mem 2 with h2 | h2
      · exact h.notMem_right_of_mem h2 (h.bipartite.mem_of_mem_adj h1 h12)
      · exact h.notMem_left_of_mem h2 (h.bipartite.symm.mem_of_mem_adj h0 h02)
    · exact h.notMem_left_of_mem h1 (h.bipartite.symm.mem_of_mem_adj h0 h01)

/-- Positive witness for the repaired `Nat.ModEq (2 * q)` semantics of `.eqEdgeModuloTwoQ`
(`TCL-16`, `L436, 463`): on `pathGraph 3` (`q = 2`), vertex coloring `![1, 1, 3]` and edge
coloring `0~1 ↦ 2, 1~2 ↦ 4` satisfy `.vertexOddRange`, `.edgeRangeEven`, and `.eqEdgeModuloTwoQ`
simultaneously, attaining the boundary even label `2 * q = 4`. -/
theorem pathGraph_three_tcl16_witness :
    let f : TotalColoring (pathGraph 3) :=
      TotalColoring.mk' ![1, 1, 3] (fun u v _ ↦ if u.val + v.val = 1 then 2 else 4)
        (fun u v _ ↦ by simp only [add_comm])
    SatisfiesTotalCondition (pathGraph 3) f .vertexOddRange ∧
    SatisfiesTotalCondition (pathGraph 3) f .edgeRangeEven ∧
    SatisfiesTotalCondition (pathGraph 3) f .eqEdgeModuloTwoQ := by
  let f : TotalColoring (pathGraph 3) :=
    TotalColoring.mk' ![1, 1, 3] (fun u v _ ↦ if u.val + v.val = 1 then 2 else 4)
      (fun u v _ ↦ by simp only [add_comm])
  have hq : (pathGraph 3).edgeSet.ncard = 2 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (3 : ℕ) ≠ 0)).card_edgeFinset
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v; rw [hq]; fin_cases v <;> decide
  · refine ⟨2, by rw [hq]; decide, ?_⟩
    rintro ⟨v, hv⟩
    fin_cases v <;> simp at hv
  · exact ⟨0, rfl⟩
  · change Set.range f.edge = {n : ℕ | Even n ∧ 2 ≤ n ∧ n ≤ 2 * (pathGraph 3).edgeSet.ncard}
    rw [hq]
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 3).Adj u v := he
      change (if u.val + v.val = 1 then 2 else 4) ∈ {n : ℕ | Even n ∧ 2 ≤ n ∧ n ≤ 2 * 2}
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, hk⟩, h2, h4⟩
      have hn : n = 2 ∨ n = 4 := by omega
      rcases hn with rfl | rfl
      · exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, by
          change f.edgeVal 0 1 (by simp [pathGraph_adj]) = 2; simp [f]⟩
      · exact ⟨⟨s(1, 2), by simp [pathGraph_adj]⟩, by
          change f.edgeVal 1 2 (by simp [pathGraph_adj]) = 4; simp [f]⟩
  · intro u v huv
    change Nat.ModEq (2 * (pathGraph 3).edgeSet.ncard) (f.edgeVal u v huv) (f.vertex u + f.vertex v)
    rw [hq]
    dsimp only [f]
    simp only [TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

end SanityWitnesses

end Papers.arxiv_2205_02477
