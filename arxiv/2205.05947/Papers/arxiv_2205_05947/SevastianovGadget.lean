module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Michael Zheng, "Interval
   colorings of graphs—Coordinated and unstable no‐wait schedules", arXiv:2205.05947,
   https://arxiv.org/abs/2205.05947v1, DOI: https://doi.org/10.1002/jgt.23003. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2205_05947.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FinCases

/-!
# Construction, Degrees, Bipartiteness, and Planarity of `F(b, T)`

Formalizes the Sevastianov gadget graph `F(b, T)` (`T = D + 25`) from Section 3.1 of
`arXiv:2205.05947v1`, including its finite vertex set, adjacency and degree API, connectedness,
bipartiteness, and straight-line topological and Wagner planarity in `ℂ`.

## Main declarations

- `Papers.arxiv_2205_05947.SevastianovVertex`, `sevastianovY`, `sevastianovF`, `pendantEdge`,
  `pendantColorSet`: the vertex type and simple graph `F(b, T)` (`T = D + 25`), distinguished
  vertex `y ∈ U_r`, pendant edges incident to `U_d`, and pendant color set, with `Fintype` and
  `DecidableRel` instances, cardinality `card_sevastianovVertex`, constructor adjacency `@[simp]`
  characterizations, and exact `degree` identities.
- `Papers.arxiv_2205_05947.connected_sevastianovF`, `sevastianovF_ne_bot`,
  `isBipartite_sevastianovF`, `isTopologicallyPlanar_sevastianovF`,
  `isWagnerPlanar_sevastianovF`: connectedness, nonemptiness of edge set, bipartiteness, and
  straight-line topological and Wagner planarity of `sevastianovF b D`.

## Source correspondence

Formalizes Section 3.1 construction and structural properties of `arXiv:2205.05947v1`
(`Interval-thickness-2022-5-12.tex`, lines 259–286): definition of
`F = F(b, T)` with `T = D + 25` and pendant edges (lines 268–270), and planarity and bipartiteness
in `\label{s}` (line 278).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05947

open SimpleGraph

/-! ### 1. Vertex Type, Adjacency API, Pendant Edges, and Degrees -/

/-- Vertex type of the Sevastianov gadget graph `F(b, T)` (`T = D + 25`), consisting of nine
individual vertices (`v`, `v'`, `vl`, `vr`, `wl`, `wr`, `x`, `u`, `ur`) and five indexed blocks
`V0` (`D + 12`), `Vl` (`7`), `Vr` (`7`), `Ur` (`D - b + 2`), and `Ud` (`b`). -/
inductive SevastianovVertex (b D : ℕ) : Type
  /-- Top hub vertex `v` of degree `D + 26`. -/ | v
  /-- Central partner vertex `v'` of `V_0`, adjacent also to `w_l` and `w_r`. -/ | v'
  /-- Left partner vertex `v_l` of `V_l`, adjacent also to `w_l`. -/ | vl
  /-- Right partner vertex `v_r` of `V_r`, adjacent also to `w_r`. -/ | vr
  /-- Left bridge vertex `w_l` adjacent to `v_l`, `v'`, and `x`. -/ | wl
  /-- Right bridge vertex `w_r` adjacent to `v_r`, `v'`, and `y`. -/ | wr
  /-- Subdivision vertex `x` joining `w_l` and `u`. -/ | x
  /-- Lower hub vertex `u` adjacent to `x`, `U_r`, and all pendant vertices `U_d`. -/ | u
  /-- Partner vertex `u_r` adjacent to all vertices in `U_r`. -/ | ur
  /-- Vertex `i` in the central block `V_0` of size `D + 12`. -/ | V0 (i : Fin (D + 12))
  /-- Vertex `i` in the left block `V_l` of size `7`. -/ | Vl (i : Fin 7)
  /-- Vertex `i` in the right block `V_r` of size `7`. -/ | Vr (i : Fin 7)
  /-- Vertex `i` in the lower-right block `U_r` of size `D - b + 2`. -/ | Ur (i : Fin (D - b + 2))
  /-- Pendant vertex `i` in the block `U_d` of size `b`. -/ | Ud (i : Fin b)
  deriving DecidableEq

/-- Canonical decomposition equivalence between `SevastianovVertex b D` and a disjoint sum of
`Fin` types. -/
def sevastianovVertexEquiv (b D : ℕ) :
    SevastianovVertex b D ≃
      Fin 9 ⊕ Fin (D + 12) ⊕ Fin 7 ⊕ Fin 7 ⊕ Fin (D - b + 2) ⊕ Fin b where
  toFun
    | .v => .inl 0 | .v' => .inl 1 | .vl => .inl 2 | .vr => .inl 3 | .wl => .inl 4
    | .wr => .inl 5 | .x => .inl 6 | .u => .inl 7 | .ur => .inl 8
    | .V0 i => .inr (.inl i) | .Vl i => .inr (.inr (.inl i))
    | .Vr i => .inr (.inr (.inr (.inl i))) | .Ur i => .inr (.inr (.inr (.inr (.inl i))))
    | .Ud i => .inr (.inr (.inr (.inr (.inr i))))
  invFun
    | .inl k =>
      match k with
      | ⟨0, _⟩ => .v | ⟨1, _⟩ => .v' | ⟨2, _⟩ => .vl | ⟨3, _⟩ => .vr
      | ⟨4, _⟩ => .wl | ⟨5, _⟩ => .wr | ⟨6, _⟩ => .x | ⟨7, _⟩ => .u
      | ⟨8, _⟩ => .ur | ⟨_ + 9, h⟩ => absurd h (by omega)
    | .inr (.inl i) => .V0 i | .inr (.inr (.inl i)) => .Vl i
    | .inr (.inr (.inr (.inl i))) => .Vr i | .inr (.inr (.inr (.inr (.inl i)))) => .Ur i
    | .inr (.inr (.inr (.inr (.inr i)))) => .Ud i
  left_inv z := by cases z <;> rfl
  right_inv s := by
    rcases s with k | i | i | i | i | i
    · fin_cases k <;> rfl
    all_goals rfl

/-- Explicit `Fintype` instance on `SevastianovVertex b D`. -/
instance instFintypeSevastianovVertex (b D : ℕ) : Fintype (SevastianovVertex b D) :=
  Fintype.ofEquiv _ (sevastianovVertexEquiv b D).symm

/-- Exact vertex count of `SevastianovVertex b D`. -/
theorem card_sevastianovVertex (b D : ℕ) :
    Fintype.card (SevastianovVertex b D) = 9 + (D + 12) + 7 + 7 + (D - b + 2) + b := by
  rw [Fintype.card_congr (sevastianovVertexEquiv b D)]
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- The distinguished vertex `y ∈ U_r` (`Ur 0`) of `sevastianovF b D`, which is additionally
adjacent to `w_r`. -/
@[expose] def sevastianovY (b D : ℕ) : SevastianovVertex b D := .Ur ⟨0, Nat.succ_pos _⟩

/-- Definitional expansion of `sevastianovY`. -/
lemma sevastianovY_def (b D : ℕ) : sevastianovY b D = .Ur ⟨0, Nat.succ_pos _⟩ := rfl

/-- Boolean adjacency test for `sevastianovF b D`. -/
def sevastianovAdjBool (b D : ℕ) (a c : SevastianovVertex b D) : Bool :=
  let dir : SevastianovVertex b D → SevastianovVertex b D → Bool
    | .v, .V0 _ | .v', .V0 _ | .v, .Vr _ | .vr, .Vr _ | .v, .Vl _ | .vl, .Vl _
    | .u, .Ur _ | .ur, .Ur _ | .u, .Ud _ | .wl, .v' | .wr, .v' | .wl, .vl | .wr, .vr
    | .wl, .x | .x, .u => true
    | .wr, .Ur i => decide (i.val = 0)
    | _, _ => false
  dir a c || dir c a

/-- The Sevastianov gadget graph `F(b, T)` (`T = D + 25`), formed by the five complete bipartite
blocks `({v, v'}, V_0)`, `({v, v_r}, V_r)`, `({v, v_l}, V_l)`, `({u, u_r}, U_r)`, `({u}, U_d)` and
the seven edges `w_l v'`, `w_r v'`, `w_l v_l`, `w_r v_r`, `w_l x`, `w_r y`, and `x u`. -/
def sevastianovF (b D : ℕ) : SimpleGraph (SevastianovVertex b D) where
  Adj a c := sevastianovAdjBool b D a c = true
  symm := ⟨fun _ _ h ↦ by unfold sevastianovAdjBool at h ⊢; rwa [Bool.or_comm]⟩
  loopless := ⟨fun z h ↦ by cases z <;> simp [sevastianovAdjBool] at h⟩

/-- Decidability of adjacency in `sevastianovF b D`. -/
instance instDecidableRelSevastianovFAdj (b D : ℕ) : DecidableRel (sevastianovF b D).Adj :=
  fun a c ↦ decidable_of_iff (sevastianovAdjBool b D a c = true) (by rfl)

section AdjacencyAPI

variable {b D : ℕ} {z : SevastianovVertex b D}

/-- Adjacency characterization at `v` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_v :
    (sevastianovF b D).Adj .v z ↔ (∃ i, z = .V0 i) ∨ (∃ i, z = .Vl i) ∨ ∃ i, z = .Vr i := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `v'` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_v' :
    (sevastianovF b D).Adj .v' z ↔ z = .wl ∨ z = .wr ∨ ∃ i, z = .V0 i := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `vl` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_vl :
    (sevastianovF b D).Adj .vl z ↔ z = .wl ∨ ∃ i, z = .Vl i := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `vr` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_vr :
    (sevastianovF b D).Adj .vr z ↔ z = .wr ∨ ∃ i, z = .Vr i := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `wl` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_wl :
    (sevastianovF b D).Adj .wl z ↔ z = .vl ∨ z = .v' ∨ z = .x := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `wr` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_wr :
    (sevastianovF b D).Adj .wr z ↔ z = .vr ∨ z = .v' ∨ z = sevastianovY b D := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool, sevastianovY]

/-- Adjacency characterization at `x` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_x : (sevastianovF b D).Adj .x z ↔ z = .wl ∨ z = .u := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `u` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_u :
    (sevastianovF b D).Adj .u z ↔ z = .x ∨ (∃ i, z = .Ur i) ∨ ∃ j, z = .Ud j := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `ur` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_ur : (sevastianovF b D).Adj .ur z ↔ ∃ i, z = .Ur i := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `V0 i` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_V0 (i : Fin (D + 12)) :
    (sevastianovF b D).Adj (.V0 i) z ↔ z = .v ∨ z = .v' := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `Vl i` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_Vl (i : Fin 7) :
    (sevastianovF b D).Adj (.Vl i) z ↔ z = .v ∨ z = .vl := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `Vr i` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_Vr (i : Fin 7) :
    (sevastianovF b D).Adj (.Vr i) z ↔ z = .v ∨ z = .vr := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `Ur i` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_Ur (i : Fin (D - b + 2)) :
    (sevastianovF b D).Adj (.Ur i) z ↔ z = .u ∨ z = .ur ∨ (z = .wr ∧ i.val = 0) := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency characterization at `Ud j` in `sevastianovF b D`. -/
@[simp] theorem sevastianovF_adj_Ud (j : Fin b) :
    (sevastianovF b D).Adj (.Ud j) z ↔ z = .u := by
  cases z <;> simp [sevastianovF, sevastianovAdjBool]

/-- Adjacency `v ~ V0 i` in `sevastianovF b D`. -/
theorem adj_v_V0 (i : Fin (D + 12)) : (sevastianovF b D).Adj .v (.V0 i) := by simp
/-- Adjacency `v' ~ V0 i` in `sevastianovF b D`. -/
theorem adj_v'_V0 (i : Fin (D + 12)) : (sevastianovF b D).Adj .v' (.V0 i) := by simp
/-- Adjacency `v ~ Vl i` in `sevastianovF b D`. -/
theorem adj_v_Vl (i : Fin 7) : (sevastianovF b D).Adj .v (.Vl i) := by simp
/-- Adjacency `vl ~ Vl i` in `sevastianovF b D`. -/
theorem adj_vl_Vl (i : Fin 7) : (sevastianovF b D).Adj .vl (.Vl i) := by simp
/-- Adjacency `v ~ Vr i` in `sevastianovF b D`. -/
theorem adj_v_Vr (i : Fin 7) : (sevastianovF b D).Adj .v (.Vr i) := by simp
/-- Adjacency `vr ~ Vr i` in `sevastianovF b D`. -/
theorem adj_vr_Vr (i : Fin 7) : (sevastianovF b D).Adj .vr (.Vr i) := by simp
/-- Adjacency `u ~ Ur i` in `sevastianovF b D`. -/
theorem adj_u_Ur (i : Fin (D - b + 2)) : (sevastianovF b D).Adj .u (.Ur i) := by simp
/-- Adjacency `ur ~ Ur i` in `sevastianovF b D`. -/
theorem adj_ur_Ur (i : Fin (D - b + 2)) : (sevastianovF b D).Adj .ur (.Ur i) := by simp
/-- Adjacency `u ~ Ud j` (pendant edge) in `sevastianovF b D`. -/
theorem adj_u_Ud (j : Fin b) : (sevastianovF b D).Adj .u (.Ud j) := by simp
/-- Adjacency `wl ~ vl` in `sevastianovF b D`. -/
theorem adj_wl_vl : (sevastianovF b D).Adj .wl .vl := by simp
/-- Adjacency `wl ~ v'` in `sevastianovF b D`. -/
theorem adj_wl_v' : (sevastianovF b D).Adj .wl .v' := by simp
/-- Adjacency `wl ~ x` in `sevastianovF b D`. -/
theorem adj_wl_x : (sevastianovF b D).Adj .wl .x := by simp
/-- Adjacency `wr ~ vr` in `sevastianovF b D`. -/
theorem adj_wr_vr : (sevastianovF b D).Adj .wr .vr := by simp
/-- Adjacency `wr ~ v'` in `sevastianovF b D`. -/
theorem adj_wr_v' : (sevastianovF b D).Adj .wr .v' := by simp
/-- Adjacency `wr ~ y` in `sevastianovF b D`. -/
theorem adj_wr_y : (sevastianovF b D).Adj .wr (sevastianovY b D) := by simp
/-- Adjacency `x ~ u` in `sevastianovF b D`. -/
theorem adj_x_u : (sevastianovF b D).Adj .x .u := by simp
/-- Adjacency `u ~ y` in `sevastianovF b D`. -/
theorem adj_u_y : (sevastianovF b D).Adj .u (sevastianovY b D) := adj_u_Ur _
/-- Adjacency `ur ~ y` in `sevastianovF b D`. -/
theorem adj_ur_y : (sevastianovF b D).Adj .ur (sevastianovY b D) := adj_ur_Ur _

end AdjacencyAPI

/-- The `j`-th pendant edge `s(.u, .Ud j)` of `sevastianovF b D`. -/
def pendantEdge (b D : ℕ) (j : Fin b) : (sevastianovF b D).edgeSet := ⟨s(.u, .Ud j), adj_u_Ud j⟩

/-- Definitional expansion of `pendantEdge`. -/
lemma pendantEdge_def (b D : ℕ) (j : Fin b) :
    pendantEdge b D j = ⟨s(.u, .Ud j), adj_u_Ud j⟩ := by rfl

/-- Coercion of `pendantEdge b D j` to `Sym2`. -/
@[simp] theorem coe_pendantEdge (b D : ℕ) (j : Fin b) :
    (pendantEdge b D j : Sym2 (SevastianovVertex b D)) = s(.u, .Ud j) := by rfl

/-- Injectivity of `pendantEdge b D`. -/
@[simp] theorem pendantEdge_inj {b D : ℕ} {i j : Fin b} :
    pendantEdge b D i = pendantEdge b D j ↔ i = j := by
  constructor
  · intro h
    have hs : (s(.u, .Ud i) : Sym2 (SevastianovVertex b D)) = s(.u, .Ud j) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact SevastianovVertex.Ud.inj h2
    · cases h1
  · rintro rfl; rfl

/-- Evaluating an edge labeling on `pendantEdge b D j` equals `.get .u (.Ud j) (adj_u_Ud j)`. -/
theorem apply_pendantEdge {α : Type*} {b D : ℕ} (C : (sevastianovF b D).EdgeLabeling α)
    (j : Fin b) : C (pendantEdge b D j) = C.get .u (.Ud j) (adj_u_Ud j) := by
  rw [pendantEdge_def, ← EdgeLabeling.get_eq C]

/-- The set of colors assigned by an edge labeling `C` of `sevastianovF b D` to its `b` pendant
edges. -/
def pendantColorSet {α : Type*} {b D : ℕ} (C : (sevastianovF b D).EdgeLabeling α) : Set α :=
  Set.range (fun j : Fin b ↦ C (pendantEdge b D j))

/-- Definitional expansion of `pendantColorSet`. -/
lemma pendantColorSet_def {α : Type*} {b D : ℕ} (C : (sevastianovF b D).EdgeLabeling α) :
    pendantColorSet C = Set.range (fun j : Fin b ↦ C (pendantEdge b D j)) := by rfl

/-- Membership characterization for `pendantColorSet`. -/
@[simp, grind =] theorem mem_pendantColorSet_iff {α : Type*} {b D : ℕ}
    {C : (sevastianovF b D).EdgeLabeling α} {c : α} :
    c ∈ pendantColorSet C ↔ ∃ j : Fin b, C (pendantEdge b D j) = c := by
  rw [pendantColorSet_def, Set.mem_range]

section Degrees

variable (b D : ℕ)

private lemma deg_eq {z : SevastianovVertex b D} {s : Finset (SevastianovVertex b D)}
    (hs : ∀ w, (sevastianovF b D).Adj z w ↔ w ∈ s) : (sevastianovF b D).degree z = s.card := by
  rw [← card_neighborFinset_eq_degree]; congr 1; ext w; simp [mem_neighborFinset, hs]

private lemma card_im {n : ℕ} {f : Fin n → SevastianovVertex b D} (hf : Function.Injective f) :
    (Finset.univ.image f).card = n := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]

/-- Exact degree of `v` in `sevastianovF b D`: `D + 26`. -/
theorem degree_v : (sevastianovF b D).degree .v = D + 26 := by
  rw [deg_eq b D (s := Finset.univ.image .V0 ∪ (Finset.univ.image .Vl ∪ Finset.univ.image .Vr))
      (fun w ↦ by simp [eq_comm]),
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
    card_im b D (fun _ _ h ↦ SevastianovVertex.V0.inj h),
    card_im b D (fun _ _ h ↦ SevastianovVertex.Vl.inj h),
    card_im b D (fun _ _ h ↦ SevastianovVertex.Vr.inj h)]

/-- Exact degree of `v'` in `sevastianovF b D`: `D + 14`. -/
theorem degree_v' : (sevastianovF b D).degree .v' = D + 14 := by
  rw [deg_eq b D (s := insert .wl (insert .wr (Finset.univ.image .V0))) (fun w ↦ by simp [eq_comm]),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    card_im b D (fun _ _ h ↦ SevastianovVertex.V0.inj h)]

/-- Exact degree of `vl` in `sevastianovF b D`: `8`. -/
theorem degree_vl : (sevastianovF b D).degree .vl = 8 := by
  rw [deg_eq b D (s := insert .wl (Finset.univ.image .Vl)) (fun w ↦ by simp [eq_comm]),
    Finset.card_insert_of_notMem (by simp), card_im b D (fun _ _ h ↦ SevastianovVertex.Vl.inj h)]

/-- Exact degree of `vr` in `sevastianovF b D`: `8`. -/
theorem degree_vr : (sevastianovF b D).degree .vr = 8 := by
  rw [deg_eq b D (s := insert .wr (Finset.univ.image .Vr)) (fun w ↦ by simp [eq_comm]),
    Finset.card_insert_of_notMem (by simp), card_im b D (fun _ _ h ↦ SevastianovVertex.Vr.inj h)]

/-- Exact degree of `wl` in `sevastianovF b D`: `3`. -/
theorem degree_wl : (sevastianovF b D).degree .wl = 3 := by
  rw [deg_eq b D (s := {.vl, .v', .x}) (fun w ↦ by simp)]; simp

/-- Exact degree of `wr` in `sevastianovF b D`: `3`. -/
theorem degree_wr : (sevastianovF b D).degree .wr = 3 := by
  rw [deg_eq b D (s := {.vr, .v', sevastianovY b D}) (fun w ↦ by simp),
    Finset.card_insert_of_notMem (by simp [sevastianovY]),
    Finset.card_insert_of_notMem (by simp [sevastianovY]), Finset.card_singleton]

/-- Exact degree of `x` in `sevastianovF b D`: `2`. -/
theorem degree_x : (sevastianovF b D).degree .x = 2 := by
  rw [deg_eq b D (s := {.wl, .u}) (fun w ↦ by simp)]; simp

/-- Exact degree of `ur` in `sevastianovF b D`: `D - b + 2`. -/
theorem degree_ur : (sevastianovF b D).degree .ur = D - b + 2 := by
  rw [deg_eq b D (s := Finset.univ.image .Ur) (fun w ↦ by simp [eq_comm]),
    card_im b D (fun _ _ h ↦ SevastianovVertex.Ur.inj h)]

/-- Unconditional degree formula for `u` in `sevastianovF b D`: `1 + (D - b + 2) + b`. -/
theorem degree_u_eq : (sevastianovF b D).degree .u = 1 + (D - b + 2) + b := by
  rw [deg_eq b D (s := insert .x (Finset.univ.image .Ur ∪ Finset.univ.image .Ud))
      (fun w ↦ by simp [eq_comm]),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
    card_im b D (fun _ _ h ↦ SevastianovVertex.Ur.inj h),
    card_im b D (fun _ _ h ↦ SevastianovVertex.Ud.inj h)]; omega

/-- Exact degree of `u` in `sevastianovF b D` when `b ≤ D`: `D + 3`. -/
theorem degree_u {b D : ℕ} (hbD : b ≤ D) : (sevastianovF b D).degree .u = D + 3 := by
  rw [degree_u_eq]; omega

/-- Exact degree of `V0 i` in `sevastianovF b D`: `2`. -/
theorem degree_V0 (i : Fin (D + 12)) : (sevastianovF b D).degree (.V0 i) = 2 := by
  rw [deg_eq b D (s := {.v, .v'}) (fun w ↦ by simp)]; simp

/-- Exact degree of `Vl i` in `sevastianovF b D`: `2`. -/
theorem degree_Vl (i : Fin 7) : (sevastianovF b D).degree (.Vl i) = 2 := by
  rw [deg_eq b D (s := {.v, .vl}) (fun w ↦ by simp)]; simp

/-- Exact degree of `Vr i` in `sevastianovF b D`: `2`. -/
theorem degree_Vr (i : Fin 7) : (sevastianovF b D).degree (.Vr i) = 2 := by
  rw [deg_eq b D (s := {.v, .vr}) (fun w ↦ by simp)]; simp

/-- Exact degree of `sevastianovY b D` (`y ∈ U_r`) in `sevastianovF b D`: `3`. -/
theorem degree_sevastianovY : (sevastianovF b D).degree (sevastianovY b D) = 3 := by
  rw [deg_eq b D (s := {.u, .ur, .wr})
    (fun w ↦ by rw [sevastianovY_def, sevastianovF_adj_Ur]; simp)]
  simp

/-- Exact degree of `Ur i` for `i.val ≠ 0` in `sevastianovF b D`: `2`. -/
theorem degree_Ur_of_ne {b D : ℕ} {i : Fin (D - b + 2)} (hi : i.val ≠ 0) :
    (sevastianovF b D).degree (.Ur i) = 2 := by
  rw [deg_eq b D (s := {.u, .ur}) (fun w ↦ by simp [hi])]; simp

/-- Exact degree of each pendant vertex `Ud j` in `sevastianovF b D`: `1`. -/
theorem degree_Ud (j : Fin b) : (sevastianovF b D).degree (.Ud j) = 1 := by
  rw [deg_eq b D (s := {.u}) (fun w ↦ by simp), Finset.card_singleton]

end Degrees

/-! ### 2. Connectedness, Bipartiteness, and Planarity -/

section Structure

/-- Every `sevastianovF b D` is connected. -/
theorem connected_sevastianovF (b D : ℕ) : (sevastianovF b D).Connected := by
  have hu : ∀ z : SevastianovVertex b D, (sevastianovF b D).Reachable .u z := by
    have hwl : (sevastianovF b D).Reachable .u .wl :=
      adj_x_u.symm.reachable.trans adj_wl_x.symm.reachable
    have hv' : (sevastianovF b D).Reachable .u .v' := hwl.trans adj_wl_v'.reachable
    have hv : (sevastianovF b D).Reachable .u .v :=
      (hv'.trans (adj_v'_V0 ⟨0, by omega⟩).reachable).trans (adj_v_V0 ⟨0, by omega⟩).symm.reachable
    intro z
    cases z with
    | u => exact .refl _ | x => exact adj_x_u.symm.reachable | wl => exact hwl
    | vl => exact hwl.trans adj_wl_vl.reachable | v' => exact hv' | v => exact hv
    | wr => exact hv'.trans adj_wr_v'.symm.reachable
    | vr => exact (hv'.trans adj_wr_v'.symm.reachable).trans adj_wr_vr.reachable
    | ur => exact adj_u_y.reachable.trans adj_ur_y.symm.reachable
    | V0 i => exact hv.trans (adj_v_V0 i).reachable
    | Vl i => exact hv.trans (adj_v_Vl i).reachable
    | Vr i => exact hv.trans (adj_v_Vr i).reachable
    | Ur i => exact (adj_u_Ur i).reachable | Ud j => exact (adj_u_Ud j).reachable
  let _ : Nonempty (SevastianovVertex b D) := ⟨.u⟩
  exact Connected.mk fun a c ↦ (hu a).symm.trans (hu c)

/-- Every `sevastianovF b D` has at least one edge (`sevastianovF b D ≠ ⊥`). -/
theorem sevastianovF_ne_bot (b D : ℕ) : sevastianovF b D ≠ ⊥ := fun h ↦
  (h ▸ adj_x_u : (⊥ : SimpleGraph (SevastianovVertex b D)).Adj .x .u)

private def sevastianovSide (b D : ℕ) : SevastianovVertex b D → Bool
  | .v | .v' | .vl | .vr | .x | .Ur _ | .Ud _ => false
  | .V0 _ | .Vl _ | .Vr _ | .wl | .wr | .u | .ur => true

/-- Every `sevastianovF b D` is bipartite. -/
theorem isBipartite_sevastianovF (b D : ℕ) : (sevastianovF b D).IsBipartite := by
  refine IsBipartiteWith.isBipartite (s := {z | sevastianovSide b D z = false})
    (t := {z | sevastianovSide b D z = true}) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; cases h2
  · intro a c hadj
    cases a <;> (simp only [sevastianovSide, Set.mem_ofPred_eq]; cases c <;>
      simp [sevastianovY] at hadj ⊢)

private noncomputable def planarCoord {b D : ℕ} : SevastianovVertex b D → ℂ
  | .v => ⟨0, 4⟩ | .Vl i => ⟨-10 - (i.val : ℝ), 3⟩ | .V0 i => ⟨(i.val : ℝ), 3⟩
  | .Vr i => ⟨(D : ℝ) + 20 + (i.val : ℝ), 3⟩ | .vl => ⟨-10, 2⟩ | .v' => ⟨0, 2⟩
  | .vr => ⟨(D : ℝ) + 20, 2⟩ | .wl => ⟨-5, 1⟩ | .wr => ⟨4, 1⟩ | .ur => ⟨6, 1⟩
  | .x => ⟨-5, 0⟩ | .Ur i => ⟨5 + (i.val : ℝ), 0⟩ | .u => ⟨0, -1⟩
  | .Ud j => ⟨(j.val : ℝ), -2⟩

private def planarLevel {b D : ℕ} : SevastianovVertex b D → ℤ
  | .v => 4 | .Vl _ | .V0 _ | .Vr _ => 3 | .vl | .v' | .vr => 2
  | .wl | .wr | .ur => 1 | .x | .Ur _ => 0 | .u => -1 | .Ud _ => -2

private lemma planarCoord_im {b D : ℕ} (z : SevastianovVertex b D) :
    (planarCoord z).im = (planarLevel z : ℝ) := by
  cases z <;> simp [planarCoord, planarLevel]

private def levelZone {b D : ℕ} : SevastianovVertex b D → ℕ
  | .vl | .Vl _ | .wl | .x => 0
  | .v' | .V0 _ | .wr => 1
  | .vr | .Vr _ | .ur | .Ur _ | .v | .u | .Ud _ => 2

private lemma planarCoord_re_bounds {b D : ℕ} (z : SevastianovVertex b D) :
    match levelZone z with
    | 0 => (planarCoord z).re ≤ -5
    | 1 => 0 ≤ (planarCoord z).re ∧ (planarCoord z).re < (D : ℝ) + 12
    | _ => True := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  cases z with
  | V0 i =>
    have hi : (i.val : ℝ) < (D : ℝ) + 12 := by exact_mod_cast i.isLt
    simp only [levelZone, planarCoord]; exact ⟨Nat.cast_nonneg _, hi⟩
  | Vl i =>
    have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    simp only [levelZone, planarCoord]; linarith
  | v' | wr => simp only [levelZone, planarCoord]; constructor <;> linarith
  | vl | wl | x => simp only [levelZone, planarCoord]; norm_num
  | _ => simp [levelZone]

private lemma injective_planarCoord (b D : ℕ) :
    Function.Injective (planarCoord (b := b) (D := D)) := by
  intro a c hac
  have him : planarLevel a = planarLevel c := by
    exact_mod_cast
      (planarCoord_im a).symm.trans ((congrArg Complex.im hac).trans (planarCoord_im c))
  have hre : (planarCoord a).re = (planarCoord c).re := congrArg Complex.re hac
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hza := planarCoord_re_bounds a
  have hzc := planarCoord_re_bounds c
  cases a <;> cases c <;> simp only [planarLevel] at him <;> try omega
  all_goals simp only [levelZone] at hza hzc; simp only [planarCoord] at hre hza hzc
  all_goals try rfl
  all_goals try (exfalso; have : (0 : ℝ) ≤ ‹Fin 7›.val := Nat.cast_nonneg _; linarith)
  all_goals try (exfalso; have : (0 : ℝ) ≤ ‹Fin (D - b + 2)›.val := Nat.cast_nonneg _; linarith)
  all_goals try (exfalso; linarith)
  · exact congrArg SevastianovVertex.V0 (Fin.ext (by exact_mod_cast hre))
  · exact congrArg SevastianovVertex.Vl (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
  · exact congrArg SevastianovVertex.Vr (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
  · exact congrArg SevastianovVertex.Ur (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
  · exact congrArg SevastianovVertex.Ud (Fin.ext (by exact_mod_cast hre))

private def isAscendingEdge {b D : ℕ} (a c : SevastianovVertex b D) : Prop :=
  (sevastianovF b D).Adj a c ∧ planarLevel c = planarLevel a + 1

private lemma isAscendingEdge_iff {b D : ℕ} {a c : SevastianovVertex b D} :
    isAscendingEdge a c ↔
      ((∃ i, a = .V0 i) ∧ c = .v) ∨ ((∃ i, a = .Vl i) ∧ c = .v) ∨ ((∃ i, a = .Vr i) ∧ c = .v) ∨
      (a = .vl ∧ ∃ i, c = .Vl i) ∨ (a = .v' ∧ ∃ i, c = .V0 i) ∨ (a = .vr ∧ ∃ i, c = .Vr i) ∨
      (a = .wl ∧ c = .vl) ∨ (a = .wl ∧ c = .v') ∨ (a = .wr ∧ c = .v') ∨ (a = .wr ∧ c = .vr) ∨
      (a = .x ∧ c = .wl) ∨ (a = sevastianovY b D ∧ c = .wr) ∨ ((∃ i, a = .Ur i) ∧ c = .ur) ∨
      (a = .u ∧ c = .x) ∨ (a = .u ∧ ∃ i, c = .Ur i) ∨ ((∃ j, a = .Ud j) ∧ c = .u) := by
  unfold isAscendingEdge
  cases a <;> (simp [planarLevel, sevastianovY]; cases c <;> simp)

private lemma adj_level_step {b D : ℕ} {a c : SevastianovVertex b D}
    (h : (sevastianovF b D).Adj a c) :
    planarLevel c = planarLevel a + 1 ∨ planarLevel a = planarLevel c + 1 := by
  cases a <;> (simp only [planarLevel]; cases c <;> simp [sevastianovY] at h ⊢)

private lemma segment_im_apply {z₁ z₂ : ℂ} (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).im = (1 - (t : ℝ)) * z₁.im + (t : ℝ) * z₂.im := by
  simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma segment_re_apply {z₁ z₂ : ℂ} (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).re = (1 - (t : ℝ)) * z₁.re + (t : ℝ) * z₂.re := by
  simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma not_intCast_add_eq_intCast {m n : ℤ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : (m : ℝ) + r = (n : ℝ)) : False := by
  have h1 : m < n := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ))
  have h2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
  omega

private lemma eq_of_intCast_add_eq_intCast_add {m n : ℤ} {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (h : (m : ℝ) + r₁ = (n : ℝ) + r₂) : m = n ∧ r₁ = r₂ := by
  have h1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
  have h2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
  have hmn : m = n := by omega
  subst hmn; exact ⟨rfl, by linarith⟩

private lemma ascending_segment_mem_Ioo {b D : ℕ} {p q : SevastianovVertex b D}
    (h : (sevastianovF b D).Adj p q) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (planarCoord p) (planarCoord q) ''
      Set.Ioo (0 : unitInterval) 1) :
    ∃ (a c : SevastianovVertex b D) (r : ℝ),
      s(p, q) = s(a, c) ∧ isAscendingEdge a c ∧ 0 < r ∧ r < 1 ∧
      z.im = (planarLevel a : ℝ) + r ∧
      z.re = (1 - r) * (planarCoord a).re + r * (planarCoord c).re := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rcases adj_level_step h with hup | hdn
  · refine ⟨p, q, (t : ℝ), rfl, ⟨h, hup⟩, ht0, ht1, ?_, segment_re_apply t⟩
    rw [segment_im_apply, planarCoord_im, planarCoord_im, hup]; push_cast; ring
  · refine ⟨q, p, 1 - (t : ℝ), Sym2.eq_swap, ⟨h.symm, hdn⟩, by linarith, by linarith, ?_, ?_⟩
    · rw [segment_im_apply, planarCoord_im, planarCoord_im, hdn]; push_cast; ring
    · rw [segment_re_apply]; ring

private lemma ascending_eq_of_same_strip_re {b D : ℕ} {a₁ c₁ a₂ c₂ : SevastianovVertex b D}
    {r : ℝ} (h₁ : isAscendingEdge a₁ c₁) (h₂ : isAscendingEdge a₂ c₂)
    (hr0 : 0 < r) (hr1 : r < 1) (hL : planarLevel a₁ = planarLevel a₂)
    (hre : (1 - r) * (planarCoord a₁).re + r * (planarCoord c₁).re =
      (1 - r) * (planarCoord a₂).re + r * (planarCoord c₂).re) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  have heq_a (hc : c₁ = c₂) : a₁ = a₂ := by
    subst hc
    apply injective_planarCoord b D
    exact Complex.ext (mul_left_cancel₀ (by linarith : 1 - r ≠ 0) (by linarith))
      (by rw [planarCoord_im, planarCoord_im, hL])
  have heq_c (ha : a₁ = a₂) : c₁ = c₂ := by
    subst ha
    apply injective_planarCoord b D
    exact Complex.ext (mul_left_cancel₀ hr0.ne' (by linarith))
      (by rw [planarCoord_im, planarCoord_im, h₁.2, h₂.2])
  rcases isAscendingEdge_iff.mp h₁ with
    ⟨⟨i₁, rfl⟩, rfl⟩ | ⟨⟨i₁, rfl⟩, rfl⟩ | ⟨⟨i₁, rfl⟩, rfl⟩ |
    ⟨rfl, i₁, rfl⟩ | ⟨rfl, i₁, rfl⟩ | ⟨rfl, i₁, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨i₁, rfl⟩, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, i₁, rfl⟩ | ⟨⟨j₁, rfl⟩, rfl⟩ <;>
  rcases isAscendingEdge_iff.mp h₂ with
    ⟨⟨i₂, rfl⟩, rfl⟩ | ⟨⟨i₂, rfl⟩, rfl⟩ | ⟨⟨i₂, rfl⟩, rfl⟩ |
    ⟨rfl, i₂, rfl⟩ | ⟨rfl, i₂, rfl⟩ | ⟨rfl, i₂, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨i₂, rfl⟩, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, i₂, rfl⟩ | ⟨⟨j₂, rfl⟩, rfl⟩
  all_goals simp only [planarLevel, sevastianovY] at hL; try omega
  all_goals try exact ⟨rfl, rfl⟩
  all_goals try exact ⟨heq_a rfl, rfl⟩
  all_goals try exact ⟨rfl, heq_c rfl⟩
  all_goals (
    exfalso
    simp only [planarCoord, sevastianovY, Nat.cast_zero] at hre
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    try have : (0 : ℝ) ≤ i₁.val := Nat.cast_nonneg _
    try have : (0 : ℝ) ≤ i₂.val := Nat.cast_nonneg _
    try have : (i₁.val : ℝ) < (D : ℝ) + 12 := by exact_mod_cast i₁.isLt
    try have : (i₂.val : ℝ) < (D : ℝ) + 12 := by exact_mod_cast i₂.isLt
    nlinarith)

/-- Every `sevastianovF b D` is topologically planar, witnessed by an explicit 7-level
straight-line drawing in `ℂ`. -/
theorem isTopologicallyPlanar_sevastianovF (b D : ℕ) :
    (sevastianovF b D).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_iff.mpr ⟨planarCoord,
    fun p q _ ↦ _root_.Path.segment (planarCoord p) (planarCoord q),
    isPlanarDrawing_iff.mpr ⟨injective_planarCoord b D,
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne ((injective_planarCoord b D).ne h.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩⟩
  · intro p q h z hz
    obtain ⟨a, _, r, _, _, hr0, hr1, him, _⟩ := ascending_segment_mem_Ioo h hz
    exact not_intCast_add_eq_intCast hr0 hr1 (him.symm.trans (planarCoord_im z))
  · intro p₁ q₁ p₂ q₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨a₁, c₁, r₁, hs₁, hasc₁, hr₁0, hr₁1, him₁, hre₁⟩ := ascending_segment_mem_Ioo h₁ hz₁
    obtain ⟨a₂, c₂, r₂, hs₂, hasc₂, hr₂0, hr₂1, him₂, hre₂⟩ := ascending_segment_mem_Ioo h₂ hz₂
    obtain ⟨hL, rfl⟩ := eq_of_intCast_add_eq_intCast_add hr₁0 hr₁1 hr₂0 hr₂1 (him₁.symm.trans him₂)
    obtain ⟨rfl, rfl⟩ := ascending_eq_of_same_strip_re hasc₁ hasc₂ hr₁0 hr₁1 hL
      (hre₁.symm.trans hre₂)
    exact hne (hs₁.trans hs₂.symm)

/-- Every `sevastianovF b D` is Wagner-planar (contains neither `K_5` nor `K_{3,3}` as a graph
minor). -/
theorem isWagnerPlanar_sevastianovF (b D : ℕ) : (sevastianovF b D).IsWagnerPlanar :=
  (isTopologicallyPlanar_sevastianovF b D).isWagnerPlanar

end Structure

end Papers.arxiv_2205_05947
