module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vertex Expansion and Graph Families

Formalizes Definition 3.1 (`def:vertex_expansion`) and the specific interaction graph families
studied in *Quantum Routing with Teleportation* (`arXiv:2204.04185`):
the wheel graph `W_{n+1}`, the hypercube `Q_d`, the exponential ladder `L(n)`,
the `d`-dimensional grid `P_n^{□ d}`, and the cyclic butterfly `B_r`.

## Main definitions

* `Papers.arxiv_2204_04185.vertexBoundary`, `vertexExpansion`: vertex boundary `δ X` and vertex
  expansion `c(G)` (Definition 3.1, `def:vertex_expansion`).
* `Papers.arxiv_2204_04185.wheelGraph`, `hypercubeGraph`, `ladderGraph`, `gridGraph`,
  `cyclicButterfly`: graph families analyzed in Sections 4, 5, and 6.2–6.5.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Vertex expansion (Definition 3.1, `def:vertex_expansion`) -/

section VertexExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex boundary `δ X = {v ∈ V \ X | ∃ u ∈ X, (u, v) ∈ E(G)}` (Eq. 5). -/
def vertexBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ X ∧ ∃ u ∈ X, G.Adj u v

theorem mem_vertexBoundary_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ vertexBoundary G X ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := by
  simp [vertexBoundary]

theorem vertexBoundary_subset_compl (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    vertexBoundary G X ⊆ Xᶜ := by
  intro v hv
  rw [mem_vertexBoundary_iff] at hv
  exact Finset.mem_compl.mpr hv.1

theorem card_vertexBoundary_le_card_compl (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (vertexBoundary G X).card ≤ Xᶜ.card :=
  Finset.card_le_card (vertexBoundary_subset_compl G X)

theorem vertexBoundary_nonempty_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    (vertexBoundary G X).Nonempty := by
  rcases hX with ⟨u, hu⟩
  rcases hXc with ⟨w, hw⟩
  rw [Finset.mem_compl] at hw
  obtain ⟨p⟩ := hconn u w
  have aux : ∀ {a b : V} (q : G.Walk a b), a ∈ X → b ∉ X → (vertexBoundary G X).Nonempty := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a c b hadj rest ih =>
      intro ha hb
      by_cases hc : c ∈ X
      · exact ih hc hb
      · exact ⟨c, mem_vertexBoundary_iff.mpr ⟨hc, a, ha, hadj⟩⟩
  exact aux p hu hw

/-- Vertex expansion `c(G) = min_{∅ ⊂ X ⊂ V} |δ X| / min{|X|, |Xᶜ|}`
(Definition 3.1, `def:vertex_expansion`). -/
noncomputable def vertexExpansion (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf ((fun X : Finset V ↦
    ((vertexBoundary G X).card : ℝ) / ((min X.card Xᶜ.card : ℕ) : ℝ)) ''
      {X : Finset V | X.Nonempty ∧ Xᶜ.Nonempty})

private theorem proper_nonempty_set_nonempty (hcard : 2 ≤ Fintype.card V) :
    {X : Finset V | X.Nonempty ∧ Xᶜ.Nonempty}.Nonempty := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨{u}, Finset.singleton_nonempty u, ⟨v, Finset.mem_compl.mpr ?_⟩⟩
  simp [Ne.symm huv]

theorem vertexExpansion_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ vertexExpansion G := by
  apply Real.sInf_nonneg
  rintro _ ⟨X, _, rfl⟩
  positivity

theorem vertexExpansion_le_div {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    vertexExpansion G ≤ ((vertexBoundary G X).card : ℝ) / ((min X.card Xᶜ.card : ℕ) : ℝ) := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨Y, _, rfl⟩; positivity⟩
  · exact ⟨X, ⟨hX, hXc⟩, rfl⟩

theorem exists_vertexExpansion_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧
      vertexExpansion G = ((vertexBoundary G X).card : ℝ) / ((min X.card Xᶜ.card : ℕ) : ℝ) := by
  let F : Finset (Finset V) := Finset.univ.filter fun X ↦ X.Nonempty ∧ Xᶜ.Nonempty
  have hFne : F.Nonempty := by
    obtain ⟨X, hX, hXc⟩ := proper_nonempty_set_nonempty hcard
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, hXc⟩⟩
  let g : Finset V → ℝ := fun X ↦
    ((vertexBoundary G X).card : ℝ) / ((min X.card Xᶜ.card : ℕ) : ℝ)
  have hS : g '' {X : Finset V | X.Nonempty ∧ Xᶜ.Nonempty} = ↑(F.image g) := by
    ext r
    simp [F, g]
  have hImgNe : (F.image g).Nonempty := hFne.image g
  have hEq : vertexExpansion G = (F.image g).min' hImgNe := by
    rw [vertexExpansion, hS]
    apply le_antisymm
    · exact csInf_le (F.image g).bddBelow (Finset.mem_coe.mpr (Finset.min'_mem _ hImgNe))
    · refine le_csInf (Finset.coe_nonempty.mpr hImgNe) ?_
      intro r hr
      exact Finset.min'_le _ _ (Finset.mem_coe.mp hr)
  have hmem : (F.image g).min' hImgNe ∈ F.image g := Finset.min'_mem _ hImgNe
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨X, hXF, hXg⟩
  rw [Finset.mem_filter] at hXF
  exact ⟨X, hXF.2.1, hXF.2.2, hEq.trans hXg.symm⟩

theorem vertexExpansion_mul_min_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    vertexExpansion G * ((min X.card Xᶜ.card : ℕ) : ℝ) ≤ (vertexBoundary G X).card := by
  have hpos : (0 : ℝ) < ((min X.card Xᶜ.card : ℕ) : ℝ) := by
    exact_mod_cast lt_min hX.card_pos hXc.card_pos
  exact (le_div_iff₀ hpos).mp (vertexExpansion_le_div hX hXc)

/-- For every graph on at least 2 vertices, `c(G) ≤ 1` (`main.tex` L329–334). -/
theorem vertexExpansion_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) : vertexExpansion G ≤ 1 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let X : Finset V := ({u} : Finset V)ᶜ
  have hX : X.Nonempty := ⟨v, Finset.mem_compl.mpr (by simp [Ne.symm huv])⟩
  have hXc : Xᶜ.Nonempty := ⟨u, by simp [X]⟩
  have hmin : min X.card Xᶜ.card = Xᶜ.card := by
    apply min_eq_right
    have h1 : Xᶜ.card = 1 := by simp [X]
    have h2 : X.card + Xᶜ.card = Fintype.card V := Finset.card_add_card_compl X
    omega
  have hbd_le : ((vertexBoundary G X).card : ℝ) ≤ (Xᶜ.card : ℝ) := by
    exact_mod_cast card_vertexBoundary_le_card_compl G X
  calc vertexExpansion G
      ≤ ((vertexBoundary G X).card : ℝ) / ((min X.card Xᶜ.card : ℕ) : ℝ) :=
        vertexExpansion_le_div hX hXc
    _ = ((vertexBoundary G X).card : ℝ) / (Xᶜ.card : ℝ) := by rw [hmin]
    _ ≤ (Xᶜ.card : ℝ) / (Xᶜ.card : ℝ) := by gcongr
    _ = 1 := div_self (by positivity)

/-- For every connected graph on `N ≥ 2` vertices, `2 / N ≤ c(G)` (`main.tex` L335–336). -/
theorem two_div_card_le_vertexExpansion {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (2 : ℝ) / (Fintype.card V : ℝ) ≤ vertexExpansion G := by
  obtain ⟨X, hX, hXc, hEq⟩ := exists_vertexExpansion_eq G hcard
  rw [hEq]
  have hbd_pos : (1 : ℝ) ≤ (vertexBoundary G X).card := by
    exact_mod_cast (vertexBoundary_nonempty_of_connected hconn hX hXc).card_pos
  have hmin_pos : (0 : ℝ) < ((min X.card Xᶜ.card : ℕ) : ℝ) := by
    exact_mod_cast lt_min hX.card_pos hXc.card_pos
  have h2min : 2 * min X.card Xᶜ.card ≤ Fintype.card V := by
    have hsum := Finset.card_add_card_compl X
    omega
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  rw [div_le_div_iff₀ hN_pos hmin_pos]
  calc (2 : ℝ) * ((min X.card Xᶜ.card : ℕ) : ℝ)
      ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2min
    _ = 1 * (Fintype.card V : ℝ) := (one_mul _).symm
    _ ≤ ((vertexBoundary G X).card : ℝ) * (Fintype.card V : ℝ) := by gcongr

theorem vertexExpansion_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < vertexExpansion G := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  exact lt_of_lt_of_le (by positivity) (two_div_card_le_vertexExpansion hconn hcard)

end VertexExpansion

/-! ### 2. Specific graph families used in the paper -/

/-- The `(n + 1)`-vertex wheel graph `W_{n + 1}` on `Option (Fin n)` (`none` is the central hub
and `some i` are the `n` rim vertices with edges `u - v ≡ ±1 (mod n)` plus hub spokes;
Section 4, Eq. 10, `main.tex` L456–460). -/
def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v := match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1)
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · exact trivial
    · exact trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u
    · exact h
    · exact h.1 rfl⟩

theorem wheelGraph_adj_iff (n : ℕ) (u v : Option (Fin n)) :
    (wheelGraph n).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some i, some j => i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1) := by
  rfl

instance instDecidableRelWheelGraph (n : ℕ) : DecidableRel (wheelGraph n).Adj := fun u v ↦ by
  cases u <;> cases v
  · exact decidable_of_iff False (wheelGraph_adj_iff n none none).symm
  · exact decidable_of_iff True (wheelGraph_adj_iff n none (some _)).symm
  · exact decidable_of_iff True (wheelGraph_adj_iff n (some _) none).symm
  · exact decidable_of_iff _ (wheelGraph_adj_iff n (some _) (some _)).symm

/-- The `d`-dimensional hypercube graph `Q_d` on `Fin d → Bool` with `2^d` vertices
(Section 6.4, `main.tex` L802–810): two bitstrings are adjacent iff they differ in exactly one
coordinate. -/
def hypercubeGraph (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := ∃ i : Fin d, x i ≠ y i ∧ ∀ j : Fin d, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩

theorem hypercubeGraph_adj_iff (d : ℕ) (x y : Fin d → Bool) :
    (hypercubeGraph d).Adj x y ↔ ∃ i : Fin d, x i ≠ y i ∧ ∀ j : Fin d, j ≠ i → x j = y j := by
  rfl

instance instDecidableRelHypercubeGraph (d : ℕ) : DecidableRel (hypercubeGraph d).Adj := fun x y ↦
  decidable_of_iff _ (hypercubeGraph_adj_iff d x y).symm

/-- The exponential ladder graph `L(n)` on `2^n - 1` vertices (Section 5, `main.tex` L527–551).
Vertices are indexed by `Fin (2 ^ n - 1)`, with 1-based address `u.1 + 1 ∈ {1, ..., 2^n - 1}`
living in layer `Nat.log 2 (u.1 + 1) ∈ {0, ..., n - 1}`. Two distinct vertices are adjacent iff
their layers differ by at most `1`. -/
def ladderGraph (n : ℕ) : SimpleGraph (Fin (2 ^ n - 1)) where
  Adj u v := u ≠ v ∧ Nat.dist (Nat.log 2 (u.1 + 1)) (Nat.log 2 (v.1 + 1)) ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Nat.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem ladderGraph_adj_iff (n : ℕ) (u v : Fin (2 ^ n - 1)) :
    (ladderGraph n).Adj u v ↔
      u ≠ v ∧ Nat.dist (Nat.log 2 (u.1 + 1)) (Nat.log 2 (v.1 + 1)) ≤ 1 := by
  rfl

instance instDecidableRelLadderGraph (n : ℕ) : DecidableRel (ladderGraph n).Adj := fun u v ↦
  decidable_of_iff _ (ladderGraph_adj_iff n u v).symm

/-- The `d`-dimensional grid graph `P_n^{□ d}` on `Fin d → Fin n` (Section 6.2, `main.tex` L750):
two grid points are adjacent iff they differ in exactly one coordinate, by `1`. -/
def gridGraph (n d : ℕ) : SimpleGraph (Fin d → Fin n) where
  Adj x y := ∃ i : Fin d, (pathGraph n).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, hadj, heq⟩ ↦ ⟨i, hadj.symm, fun j hj ↦ (heq j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hadj, _⟩ ↦ (pathGraph n).loopless.irrefl _ hadj⟩

theorem gridGraph_adj_iff (n d : ℕ) (x y : Fin d → Fin n) :
    (gridGraph n d).Adj x y ↔
      ∃ i : Fin d, (pathGraph n).Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j := by
  rfl

instance instDecidableRelGridGraph (n d : ℕ) : DecidableRel (gridGraph n d).Adj := fun x y ↦
  decidable_of_iff _ (gridGraph_adj_iff n d x y).symm

/-- The cyclic butterfly graph `B_r` on `(Fin r → Bool) × Fin r` with `N = r * 2^r` vertices
(Section 6.5, `main.tex` L825–831).
Vertices `(w, i)` and `(v, j)` are adjacent iff `j = i + 1 (mod r)` and `w, v` agree off bit `i`,
or symmetrically `i = j + 1 (mod r)` and `w, v` agree off bit `j` (for `r ≥ 2`, loopless). -/
def cyclicButterfly (r : ℕ) : SimpleGraph ((Fin r → Bool) × Fin r) where
  Adj x y :=
    x ≠ y ∧
      (((x.2.1 + 1) % r = y.2.1 ∧ ∀ k : Fin r, k ≠ x.2 → x.1 k = y.1 k) ∨
       ((y.2.1 + 1) % r = x.2.1 ∧ ∀ k : Fin r, k ≠ y.2 → y.1 k = x.1 k))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cyclicButterfly_adj_iff (r : ℕ) (x y : (Fin r → Bool) × Fin r) :
    (cyclicButterfly r).Adj x y ↔
      x ≠ y ∧
        (((x.2.1 + 1) % r = y.2.1 ∧ ∀ k : Fin r, k ≠ x.2 → x.1 k = y.1 k) ∨
         ((y.2.1 + 1) % r = x.2.1 ∧ ∀ k : Fin r, k ≠ y.2 → y.1 k = x.1 k)) := by
  rfl

instance instDecidableRelCyclicButterfly (r : ℕ) : DecidableRel (cyclicButterfly r).Adj :=
  fun x y ↦ decidable_of_iff _ (cyclicButterfly_adj_iff r x y).symm

end Papers.arxiv_2204_04185
