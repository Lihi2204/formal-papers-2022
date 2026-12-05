module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03820.BipartiteConstruction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Bipartite Hardness and No-Polynomial-Compression (`arXiv:2201.03820`, Lemma 1 & Theorem 1)

This module wraps the Section 3 bipartite construction (`BipartiteConstruction.lean`) into a full
polynomial parameter transformation `rbdsToEVC` into bipartite graphs of exact diameter six:

- `path7Graph`: bipartite diameter-6 gadget `P₇` handling trivial preprocessing cases (`|B| = 0`,
  isolated blue vertex, `k = 0`, `|B| ≤ k`).
- `padRBDS`: 1-edge dummy padding preserving `RBDS` equivalence and guaranteeing exact diameter `6`.
- `rbdsToEVC` & `computableInPolyTime_rbdsToEVC`: polynomial-time computable PPT.
- **Lemma `lem:bipartite`** (`lem_bipartite_evc`, `lem_bipartite_ecvc`, `main.tex:532–535`).
- **Theorem 1 (bipartite graphs of diameter six)** (`main.tex:434–436`, `1872–1874`): both `EVC`
  and `ECVC` on bipartite graphs of diameter six are `NP`-hard and admit no polynomial compression
  (hence no polynomial kernel) unless `coNP ⊆ NP/poly` (equivalently `NP ⊆ coNP/poly`).

## Main definitions

- `Papers.arxiv_2201_03820.path7Graph`, `padRBDS`, `allBlueHaveRed`, `rbdsToEVC`.

## Main results

- `lem_bipartite_evc`, `lem_bipartite_ecvc`, `lem_bipartite_general_evc`,
  `lem_bipartite_general_ecvc`: Lemma `lem:bipartite`.
- `bipartiteDiamSixEVC_npHard`, `bipartiteDiamSixECVC_npHard`,
  `not_hasPolyCompression_bipartiteDiamSixEVC`, `not_hasPolyCompression_bipartiteDiamSixECVC`,
  `not_hasPolyKernel_bipartiteDiamSixEVC`, `not_hasPolyKernel_bipartiteDiamSixECVC`: Theorem 1
  for bipartite graphs of diameter six.
-/

public section

namespace Papers.arxiv_2201_03820

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section PathSevenGadget

/-- The 7-vertex path `P₇`: `0 - 1 - 2 - 3 - 4 - 5 - 6`. It is bipartite of exact diameter `6`,
with `HasEternalConnectedVertexCover P₇ 6` and `¬HasEternalVertexCover P₇ 1`. -/
def path7Graph : Graph :=
  ⟨[0, 1, 2, 3, 4, 5, 6], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]⟩

private theorem path7_le_six {u : {w // w ∈ path7Graph.vertices}} : u.1 ≤ 6 := by
  have hu := u.2
  simp only [path7Graph, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h <;> omega

private theorem path7_mem_of_le {n : ℕ} (hn : n ≤ 6) : n ∈ path7Graph.vertices := by
  simp only [path7Graph, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem path7_adj_iff (u v : {w // w ∈ path7Graph.vertices}) :
    path7Graph.induced.Adj u v ↔ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
  have hu : u.1 ≤ 6 := path7_le_six
  have hv : v.1 ≤ 6 := path7_le_six
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [path7Graph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega
  · rintro (h | h)
    · refine ⟨by omega, Or.inl ?_⟩
      interval_cases u.1 <;> omega
    · refine ⟨by omega, Or.inr ?_⟩
      interval_cases v.1 <;> omega

/-- `path7Graph` is bipartite. -/
theorem path7Graph_isBipartite : path7Graph.induced.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv
  rw [path7_adj_iff] at huv
  intro heq
  have hval : u.1 % 2 = v.1 % 2 := congrArg Fin.val heq
  omega

/-- `path7Graph` has exact extended diameter `6`. -/
theorem path7Graph_ediam : path7Graph.induced.ediam = 6 := by
  have hstep : ∀ n (hn : n < 6),
      path7Graph.induced.Adj ⟨n, path7_mem_of_le (by omega)⟩
        ⟨n + 1, path7_mem_of_le (by omega)⟩ := by
    intro n hn
    rw [path7_adj_iff]
    exact Or.inl rfl
  have hle_diff : ∀ a b (ha : a ≤ 6) (hb : b ≤ 6), a ≤ b →
      path7Graph.induced.edist ⟨a, path7_mem_of_le ha⟩ ⟨b, path7_mem_of_le hb⟩ ≤ (b - a : ℕ) := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : path7Graph.induced.edist ⟨a, path7_mem_of_le ha⟩
          ⟨a + d, path7_mem_of_le (by omega)⟩ ≤ (d : ℕ) := by
        simpa [Nat.add_sub_cancel_left] using ih (by omega) (by omega)
      have h2 : path7Graph.induced.edist ⟨a + d, path7_mem_of_le (by omega)⟩
          ⟨a + d + 1, path7_mem_of_le (by omega)⟩ ≤ 1 :=
        (SimpleGraph.edist_le (hstep (a + d) (by omega)).toWalk).trans (by simp)
      calc path7Graph.induced.edist ⟨a, path7_mem_of_le ha⟩ ⟨a + (d + 1), path7_mem_of_le hb⟩
          ≤ path7Graph.induced.edist ⟨a, path7_mem_of_le ha⟩ ⟨a + d, path7_mem_of_le (by omega)⟩ +
            path7Graph.induced.edist ⟨a + d, path7_mem_of_le (by omega)⟩
              ⟨a + (d + 1), path7_mem_of_le hb⟩ := SimpleGraph.edist_triangle
        _ ≤ (d : ℕ) + 1 := add_le_add h1 h2
        _ = ((a + (d + 1) - a : ℕ) : ℕ∞) := by
          have : a + (d + 1) - a = d + 1 := by omega
          rw [this]; norm_cast
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    have hu : u.1 ≤ 6 := path7_le_six
    have hv : v.1 ≤ 6 := path7_le_six
    rcases le_total u.1 v.1 with h | h
    · exact (hle_diff u.1 v.1 hu hv h).trans (by exact_mod_cast (show v.1 - u.1 ≤ 6 by omega))
    · rw [SimpleGraph.edist_comm]
      exact (hle_diff v.1 u.1 hv hu h).trans (by exact_mod_cast (show u.1 - v.1 ≤ 6 by omega))
  · refine le_trans ?_ (SimpleGraph.edist_le_ediam
      (u := ⟨0, path7_mem_of_le (by omega)⟩) (v := ⟨6, path7_mem_of_le (by omega)⟩))
    rw [SimpleGraph.edist]
    refine le_iInf fun w => ?_
    have hdiff : ∀ {a b : {v // v ∈ path7Graph.vertices}} (p : path7Graph.induced.Walk a b),
        b.1 ≤ a.1 + p.length := by
      intro a b p
      induction p with
      | nil => omega
      | cons h _ ih =>
        rw [path7_adj_iff] at h
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hw : (6 : ℕ) ≤ (0 : ℕ) + w.length := hdiff w
    exact_mod_cast (show 6 ≤ w.length by omega)

/-- `path7Graph` admits an eternal connected vertex cover of size `6`. -/
theorem path7Graph_hasECVC_six : HasEternalConnectedVertexCover path7Graph.induced 6 := by
  classical
  let v0 : {w // w ∈ path7Graph.vertices} := ⟨0, path7_mem_of_le (by omega)⟩
  let v1 : {w // w ∈ path7Graph.vertices} := ⟨1, path7_mem_of_le (by omega)⟩
  let v2 : {w // w ∈ path7Graph.vertices} := ⟨2, path7_mem_of_le (by omega)⟩
  let v3 : {w // w ∈ path7Graph.vertices} := ⟨3, path7_mem_of_le (by omega)⟩
  let v4 : {w // w ∈ path7Graph.vertices} := ⟨4, path7_mem_of_le (by omega)⟩
  let v5 : {w // w ∈ path7Graph.vertices} := ⟨5, path7_mem_of_le (by omega)⟩
  let K₀ : Finset {w // w ∈ path7Graph.vertices} := {v1, v2, v3, v4, v5}
  have hK₀_card : K₀.card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simp
  have hK₀_vc : path7Graph.induced.IsVertexCover (K₀ : Set _) := by
    intro a b hab
    rw [path7_adj_iff] at hab
    have ha : a.1 ≤ 6 := path7_le_six
    have hb : b.1 ≤ 6 := path7_le_six
    by_cases ha0 : a.1 = 0 ∨ a.1 = 6
    · right
      simp only [Finset.mem_coe, K₀, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        v1, v2, v3, v4, v5]
      omega
    · left
      simp only [Finset.mem_coe, K₀, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        v1, v2, v3, v4, v5]
      omega
  have hK₀_conn : (path7Graph.induced.induce (K₀ : Set _)).Connected := by
    have h1 : v1 ∈ (K₀ : Set _) := by simp [K₀]
    have h2 : v2 ∈ (K₀ : Set _) := by simp [K₀]
    have h3 : v3 ∈ (K₀ : Set _) := by simp [K₀]
    have h4 : v4 ∈ (K₀ : Set _) := by simp [K₀]
    have h5 : v5 ∈ (K₀ : Set _) := by simp [K₀]
    have a12 : (path7Graph.induced.induce (K₀ : Set _)).Adj ⟨v1, h1⟩ ⟨v2, h2⟩ := by
      change path7Graph.induced.Adj v1 v2; rw [path7_adj_iff]; left; rfl
    have a23 : (path7Graph.induced.induce (K₀ : Set _)).Adj ⟨v2, h2⟩ ⟨v3, h3⟩ := by
      change path7Graph.induced.Adj v2 v3; rw [path7_adj_iff]; left; rfl
    have a34 : (path7Graph.induced.induce (K₀ : Set _)).Adj ⟨v3, h3⟩ ⟨v4, h4⟩ := by
      change path7Graph.induced.Adj v3 v4; rw [path7_adj_iff]; left; rfl
    have a45 : (path7Graph.induced.induce (K₀ : Set _)).Adj ⟨v4, h4⟩ ⟨v5, h5⟩ := by
      change path7Graph.induced.Adj v4 v5; rw [path7_adj_iff]; left; rfl
    have hreach : ∀ z : (K₀ : Set {w // w ∈ path7Graph.vertices}),
        (path7Graph.induced.induce (K₀ : Set _)).Reachable ⟨v1, h1⟩ z := by
      intro z
      have hz := Finset.mem_coe.1 z.2
      simp only [K₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h | h
      · rw [show z = ⟨v1, h1⟩ from Subtype.ext h]
      · rw [show z = ⟨v2, h2⟩ from Subtype.ext h]; exact a12.reachable
      · rw [show z = ⟨v3, h3⟩ from Subtype.ext h]; exact a12.reachable.trans a23.reachable
      · rw [show z = ⟨v4, h4⟩ from Subtype.ext h]
        exact (a12.reachable.trans a23.reachable).trans a34.reachable
      · rw [show z = ⟨v5, h5⟩ from Subtype.ext h]
        exact ((a12.reachable.trans a23.reachable).trans a34.reachable).trans a45.reachable
    have : Nonempty (K₀ : Set _) := ⟨⟨v1, h1⟩⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  have hExt : ∃ y, y ∉ K₀ ∧ ∃ w ∈ K₀, path7Graph.induced.Adj y w := by
    refine ⟨v0, ?_, v1, by simp [K₀], by rw [path7_adj_iff]; left; rfl⟩
    simp [K₀, v0, v1, v2, v3, v4, v5, Subtype.ext_iff]
  exact (hasEternalConnectedVertexCover_of_connected_vertexCover hK₀_vc hK₀_conn hExt).mono
    (by omega)

/-- `path7Graph` has no eternal vertex cover of size `1`. -/
theorem path7Graph_not_hasEVC_one : ¬HasEternalVertexCover path7Graph.induced 1 := by
  intro h
  obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 h
  obtain ⟨S, hSF⟩ := hF.nonempty
  have hvc := hF.isVertexCover hSF
  have hcard := hF.card_le hSF
  let v0 : {w // w ∈ path7Graph.vertices} := ⟨0, path7_mem_of_le (by omega)⟩
  let v1 : {w // w ∈ path7Graph.vertices} := ⟨1, path7_mem_of_le (by omega)⟩
  let v2 : {w // w ∈ path7Graph.vertices} := ⟨2, path7_mem_of_le (by omega)⟩
  let v3 : {w // w ∈ path7Graph.vertices} := ⟨3, path7_mem_of_le (by omega)⟩
  have he01 : path7Graph.induced.Adj v0 v1 := by rw [path7_adj_iff]; left; rfl
  have he23 : path7Graph.induced.Adj v2 v3 := by rw [path7_adj_iff]; left; rfl
  have hpair : ∀ a b : {w // w ∈ path7Graph.vertices}, a ≠ b → a ∈ S → b ∈ S → False := by
    intro a b hab ha hb
    have hsub : ({a, b} : Finset _) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzb
      · exact ha
      · exact Finset.mem_singleton.1 hzb ▸ hb
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at hle
    omega
  rcases hvc he01 with h0 | h1 <;> rcases hvc he23 with h2 | h3
  · exact hpair v0 v2 (by simp [v0, v2]) h0 h2
  · exact hpair v0 v3 (by simp [v0, v3]) h0 h3
  · exact hpair v1 v2 (by simp [v1, v2]) h1 h2
  · exact hpair v1 v3 (by simp [v1, v3]) h1 h3

end PathSevenGadget

section Reduction

private def freshVertex (x : RBDSInstance) : ℕ :=
  x.red.sum + x.blue.sum + (x.edges.map Prod.fst).sum + (x.edges.map Prod.snd).sum + 1

private theorem freshVertex_notMem_red (x : RBDSInstance) : freshVertex x ∉ x.red := by
  intro h
  have := List.le_sum_of_mem h
  unfold freshVertex at this; omega

private theorem freshVertex_notMem_blue (x : RBDSInstance) : freshVertex x ∉ x.blue := by
  intro h
  have := List.le_sum_of_mem h
  unfold freshVertex at this; omega

private theorem freshVertex_not_edge_fst {x : RBDSInstance} {a b : ℕ} (h : (a, b) ∈ x.edges) :
    a ≠ freshVertex x := by
  have h1 : a ≤ (x.edges.map Prod.fst).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨(a, b), h, rfl⟩)
  unfold freshVertex; omega

private theorem freshVertex_not_edge_snd {x : RBDSInstance} {a b : ℕ} (h : (a, b) ∈ x.edges) :
    b ≠ freshVertex x := by
  have h1 : b ≤ (x.edges.map Prod.snd).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨(a, b), h, rfl⟩)
  unfold freshVertex; omega

/-- Pad an `RBDSInstance` with one isolated dummy red-blue edge `(f, f)` and increment `k ↦ k + 1`.
This preserves `RBDS` membership, increases `|B|` and `k` by `1`, and guarantees that the dummy
blue vertex shares no red neighbor with any original blue vertex (yielding exact diameter `6`). -/
def padRBDS (x : RBDSInstance) : RBDSInstance :=
  let f := freshVertex x
  ⟨f :: x.red, f :: x.blue, (f, f) :: x.edges, x.k + 1⟩

private theorem padRBDS_mem_iff (x : RBDSInstance) : padRBDS x ∈ RBDS ↔ x ∈ RBDS := by
  classical
  set f := freshVertex x
  rw [mem_RBDS_iff, mem_RBDS_iff]
  constructor
  · rintro ⟨S, hSR, hcard, hdom⟩
    have hfS : f ∈ S := by
      obtain ⟨r, hrS, hrf⟩ := hdom f List.mem_cons_self
      rcases List.mem_cons.1 hrf with heq | hold
      · have hr_eq : r = f := (Prod.mk.inj heq).1
        exact hr_eq ▸ hrS
      · exact absurd rfl (freshVertex_not_edge_snd hold)
    refine ⟨S.erase f, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨hrne, hrS⟩ := Finset.mem_erase.1 hr
      exact (List.mem_cons.1 (hSR r hrS)).resolve_left hrne
    · have := Finset.card_erase_of_mem hfS
      change S.card ≤ x.k + 1 at hcard
      omega
    · intro b hb
      obtain ⟨r, hrS, hrb⟩ := hdom b (List.mem_cons_of_mem f hb)
      rcases List.mem_cons.1 hrb with heq | hold
      · exact absurd ((Prod.mk.inj heq).2 ▸ hb) (freshVertex_notMem_blue x)
      · exact ⟨r, Finset.mem_erase.2 ⟨freshVertex_not_edge_fst hold, hrS⟩, hold⟩
  · rintro ⟨S, hSR, hcard, hdom⟩
    refine ⟨insert f S, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hrS
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem f (hSR r hrS)
    · change (insert f S).card ≤ x.k + 1
      exact (Finset.card_insert_le f S).trans (Nat.add_le_add_right hcard 1)
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact ⟨f, Finset.mem_insert_self f S, List.mem_cons_self⟩
      · obtain ⟨r, hrS, hrb⟩ := hdom b hb'
        exact ⟨r, Finset.mem_insert_of_mem hrS, List.mem_cons_of_mem _ hrb⟩

/-- Executable check that every declared blue vertex has at least one declared red neighbor. -/
def allBlueHaveRed (x : RBDSInstance) : Bool :=
  (distinctList x.blue).all fun b' =>
    (distinctList x.red).any fun r' =>
      x.edges.any fun e => decide (e = (r', b'))

private theorem allBlueHaveRed_eq_true_iff (x : RBDSInstance) :
    allBlueHaveRed x = true ↔ ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges := by
  simp only [allBlueHaveRed, List.all_eq_true, List.any_eq_true, decide_eq_true_iff,
    mem_distinctList]
  constructor
  · intro h b' hb'
    obtain ⟨r', hr', e, he, rfl⟩ := h b' hb'
    exact ⟨r', hr', he⟩
  · intro h b' hb'
    obtain ⟨r', hr', he⟩ := h b' hb'
    exact ⟨r', hr', (r', b'), he, rfl⟩

/-- **Polynomial parameter transformation** from `(RBDS, |B| + k)` to both
`(BipartiteDiamSixEVC, ℓ)` and `(BipartiteDiamSixECVC, ℓ)` (`arXiv:2201.03820`, Lemma
`lem:bipartite`, `main.tex:532–578`): handles trivial preprocessing cases with `P₇` and applies
`bipartiteConstruction (padRBDS x)` in the non-trivial regime `0 < k < |B|`. -/
def rbdsToEVC (x : RBDSInstance) : EVCInstance :=
  if decide ((distinctList x.blue).length = 0) then ⟨path7Graph, 6⟩
  else if !allBlueHaveRed x then ⟨path7Graph, 1⟩
  else if decide (x.k = 0) then ⟨path7Graph, 1⟩
  else if decide ((distinctList x.blue).length ≤ x.k) then ⟨path7Graph, 6⟩
  else
    ⟨bipartiteConstruction (padRBDS x),
      (distinctList (padRBDS x).blue).length + (padRBDS x).k + 2⟩

private theorem computableInPolyTime_freshVertex :
    ComputableInPolyTime freshVertex encRBDS encNat := by
  have h1 : ComputableInPolyTime (fun x : RBDSInstance => x.red.sum) encRBDS encNat :=
    binary_sum.comp' (encRBDS_red_polyTime id')
  have h2 : ComputableInPolyTime (fun x : RBDSInstance => x.blue.sum) encRBDS encNat :=
    binary_sum.comp' (encRBDS_blue_polyTime id')
  have h3 : ComputableInPolyTime (fun x : RBDSInstance => (x.edges.map Prod.fst).sum)
      encRBDS encNat :=
    binary_sum.comp' ((map (fst encNat encNat)).comp' (encRBDS_edges_polyTime id'))
  have h4 : ComputableInPolyTime (fun x : RBDSInstance => (x.edges.map Prod.snd).sum)
      encRBDS encNat :=
    binary_sum.comp' ((map (snd encNat encNat)).comp' (encRBDS_edges_polyTime id'))
  unfold freshVertex
  exact binary_add' (binary_add' (binary_add' (binary_add' h1 h2) h3) h4) (const 1)

/-- `padRBDS` is computable in polynomial time. -/
theorem computableInPolyTime_padRBDS :
    ComputableInPolyTime padRBDS encRBDS encRBDS := by
  unfold padRBDS
  exact encRBDS_mk_polyTime
    (cons' computableInPolyTime_freshVertex (encRBDS_red_polyTime id'))
    (cons' computableInPolyTime_freshVertex (encRBDS_blue_polyTime id'))
    (cons' (computableInPolyTime_freshVertex.prod computableInPolyTime_freshVertex)
      (encRBDS_edges_polyTime id'))
    (binary_add' (encRBDS_k_polyTime id') (const 1))

private theorem computableInPolyTime_allBlueHaveRed :
    ComputableInPolyTime allBlueHaveRed encRBDS encBool := by
  have hR : ComputableInPolyTime (fun x : RBDSInstance => distinctList x.red)
      encRBDS (encList encNat) :=
    computableInPolyTime_distinctList.comp' (encRBDS_red_polyTime id')
  have hB : ComputableInPolyTime (fun x : RBDSInstance => distinctList x.blue)
      encRBDS (encList encNat) :=
    computableInPolyTime_distinctList.comp' (encRBDS_blue_polyTime id')
  unfold allBlueHaveRed
  refine allWithInput hB ?_
  refine anyWithInput (hR.comp' (fst encRBDS encNat)) ?_
  have hE : ComputableInPolyTime (fun q : (RBDSInstance × ℕ) × ℕ => q.1.1.edges)
      (encPair (encPair encRBDS encNat) encNat) (encList (encPair encNat encNat)) :=
    (encRBDS_edges_polyTime id').comp'
      ((fst encRBDS encNat).comp' (fst (encPair encRBDS encNat) encNat))
  refine anyWithInput hE ?_
  have hElem : ComputableInPolyTime (fun t : ((RBDSInstance × ℕ) × ℕ) × (ℕ × ℕ) => t.2)
      (encPair (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat))
      (encPair encNat encNat) :=
    snd (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat)
  have hTarget : ComputableInPolyTime
      (fun t : ((RBDSInstance × ℕ) × ℕ) × (ℕ × ℕ) => (t.1.2, t.1.1.2))
      (encPair (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat))
      (encPair encNat encNat) := by
    have hr' : ComputableInPolyTime (fun t : ((RBDSInstance × ℕ) × ℕ) × (ℕ × ℕ) => t.1.2)
        (encPair (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat)) encNat :=
      (snd (encPair encRBDS encNat) encNat).comp'
        (fst (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat))
    have hb' : ComputableInPolyTime (fun t : ((RBDSInstance × ℕ) × ℕ) × (ℕ × ℕ) => t.1.1.2)
        (encPair (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat)) encNat :=
      (snd encRBDS encNat).comp'
        ((fst (encPair encRBDS encNat) encNat).comp'
          (fst (encPair (encPair encRBDS encNat) encNat) (encPair encNat encNat)))
    exact hr'.prod hb'
  exact decide_eq' hElem hTarget

/-- `rbdsToEVC` is computable in polynomial time. -/
theorem computableInPolyTime_rbdsToEVC :
    ComputableInPolyTime rbdsToEVC encRBDS encEVC := by
  have hb : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.blue).length)
      encRBDS encUnary :=
    (length_list encNat).comp'
      (computableInPolyTime_distinctList.comp' (encRBDS_blue_polyTime id'))
  have hkb : ComputableInPolyTime (fun x : RBDSInstance => x.k) encRBDS encNat :=
    encRBDS_k_polyTime id'
  have hc1 : ComputableInPolyTime
      (fun x : RBDSInstance => decide ((distinctList x.blue).length = 0)) encRBDS encBool :=
    unary_eq' hb (const 0)
  have hc2 : ComputableInPolyTime (fun x : RBDSInstance => !allBlueHaveRed x) encRBDS encBool :=
    bool_not.comp' computableInPolyTime_allBlueHaveRed
  have hc3 : ComputableInPolyTime (fun x : RBDSInstance => decide (x.k = 0)) encRBDS encBool :=
    decide_eq' hkb (const 0)
  have hc4 : ComputableInPolyTime
      (fun x : RBDSInstance => decide ((distinctList x.blue).length ≤ x.k)) encRBDS encBool :=
    binary_le' (unary_to_binary.comp' hb) hkb
  have hMain : ComputableInPolyTime
      (fun x : RBDSInstance =>
        EVCInstance.mk (bipartiteConstruction (padRBDS x))
          ((distinctList (padRBDS x).blue).length + (padRBDS x).k + 2))
      encRBDS encEVC := by
    have hG := computableInPolyTime_bipartiteConstruction.comp' computableInPolyTime_padRBDS
    have hbp : ComputableInPolyTime
        (fun x : RBDSInstance => (distinctList (padRBDS x).blue).length) encRBDS encNat :=
      unary_to_binary.comp' (hb.comp' computableInPolyTime_padRBDS)
    have hkp : ComputableInPolyTime (fun x : RBDSInstance => (padRBDS x).k) encRBDS encNat :=
      hkb.comp' computableInPolyTime_padRBDS
    exact encEVC_mk_polyTime hG (binary_add' (binary_add' hbp hkp) (const 2))
  unfold rbdsToEVC
  exact ite' hc1 (const (EVCInstance.mk path7Graph 6))
    (ite' hc2 (const (EVCInstance.mk path7Graph 1))
      (ite' hc3 (const (EVCInstance.mk path7Graph 1))
        (ite' hc4 (const (EVCInstance.mk path7Graph 6)) hMain)))

/-- Every output of `rbdsToEVC` is a bipartite graph of exact extended diameter `6`. -/
theorem rbdsToEVC_isBipartite_and_ediam (x : RBDSInstance) :
    (rbdsToEVC x).graph.induced.IsBipartite ∧ (rbdsToEVC x).graph.induced.ediam = 6 := by
  unfold rbdsToEVC
  by_cases h1 : (distinctList x.blue).length = 0
  · rw [ite_eq_left (decide_eq_true h1)]
    exact ⟨path7Graph_isBipartite, path7Graph_ediam⟩
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : allBlueHaveRed x = false
    · rw [ite_eq_left (by simp [h2])]
      exact ⟨path7Graph_isBipartite, path7Graph_ediam⟩
    · have h2t : allBlueHaveRed x = true := by cases ha : allBlueHaveRed x <;> simp_all
      rw [ite_eq_right (by simp [h2t])]
      by_cases h3 : x.k = 0
      · rw [ite_eq_left (decide_eq_true h3)]
        exact ⟨path7Graph_isBipartite, path7Graph_ediam⟩
      · rw [ite_eq_right (by simp [h3])]
        by_cases h4 : (distinctList x.blue).length ≤ x.k
        · rw [ite_eq_left (decide_eq_true h4)]
          exact ⟨path7Graph_isBipartite, path7Graph_ediam⟩
        · rw [ite_eq_right (by simp [h4])]
          refine ⟨bipartiteConstruction_isBipartite (padRBDS x), ?_⟩
          have hall : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges :=
            (allBlueHaveRed_eq_true_iff x).1 h2t
          have hdom_pad : ∀ b' ∈ (padRBDS x).blue,
              ∃ r' ∈ (padRBDS x).red, (r', b') ∈ (padRBDS x).edges := by
            intro b' hb'
            rcases List.mem_cons.1 hb' with rfl | hbold
            · exact ⟨freshVertex x, List.mem_cons_self, List.mem_cons_self⟩
            · obtain ⟨r', hr', he⟩ := hall b' hbold
              exact ⟨r', List.mem_cons_of_mem _ hr', List.mem_cons_of_mem _ he⟩
          have hb_pos : 0 < (distinctList x.blue).length := by omega
          have hf_mem : freshVertex x ∈ distinctList (padRBDS x).blue :=
            mem_distinctList.2 List.mem_cons_self
          obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.1 hf_mem
          have hold_mem : (distinctList x.blue)[0] ∈ distinctList (padRBDS x).blue :=
            mem_distinctList.2
              (List.mem_cons_of_mem _ (mem_distinctList.1 (List.getElem_mem hb_pos)))
          obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.1 hold_mem
          have hne : i₁ ≠ i₂ := by
            intro heq
            subst heq
            have h12 : freshVertex x = (distinctList x.blue)[0] := hget₁.symm.trans hget₂
            exact freshVertex_notMem_blue x (h12 ▸ mem_distinctList.1 (List.getElem_mem hb_pos))
          refine bipartiteConstruction_ediam_eq_six_of_no_common_neighbor hdom_pad hi₁ hi₂ hne ?_
          intro rv _ ⟨he1, he2⟩
          rw [hget₁] at he1
          rw [hget₂] at he2
          rcases List.mem_cons.1 he1 with heq1 | hold1
          · have hrv : rv = freshVertex x := (Prod.mk.inj heq1).1
            subst hrv
            rcases List.mem_cons.1 he2 with heq2 | hold2
            · exact freshVertex_notMem_blue x
                ((Prod.mk.inj heq2).2 ▸ mem_distinctList.1 (List.getElem_mem hb_pos))
            · exact freshVertex_not_edge_fst hold2 rfl
          · exact freshVertex_not_edge_snd hold1 rfl

/-- Membership equivalence of `rbdsToEVC` for BOTH `EVC` and `ECVC`. -/
theorem rbdsToEVC_mem_iff (x : RBDSInstance) :
    (x ∈ RBDS ↔ rbdsToEVC x ∈ EternalVertexCover) ∧
    (x ∈ RBDS ↔ rbdsToEVC x ∈ EternalConnectedVertexCover) := by
  classical
  rw [mem_eternalVertexCover_iff, mem_eternalConnectedVertexCover_iff]
  unfold rbdsToEVC
  by_cases h1 : (distinctList x.blue).length = 0
  · rw [ite_eq_left (decide_eq_true h1)]
    have hb0 : x.blue = [] := by
      have hcard : x.blue.toFinset.card = 0 := by rwa [← length_distinctList]
      have hemp : x.blue.toFinset = ∅ := Finset.card_eq_zero.1 hcard
      cases h : x.blue with
      | nil => rfl
      | cons a l =>
        have hmem : a ∈ x.blue.toFinset := by simp [h]
        rw [hemp] at hmem
        exact False.elim (Finset.notMem_empty a hmem)
    have hx_yes : x ∈ RBDS := mem_RBDS_iff.2 ⟨∅, by simp, Nat.zero_le _, by simp [hb0]⟩
    exact ⟨⟨fun _ => path7Graph_hasECVC_six.hasEternalVertexCover, fun _ => hx_yes⟩,
      ⟨fun _ => path7Graph_hasECVC_six, fun _ => hx_yes⟩⟩
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : allBlueHaveRed x = false
    · rw [ite_eq_left (by simp [h2])]
      have hnot : ¬(∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges) := by
        rw [← allBlueHaveRed_eq_true_iff]; simp [h2]
      have hx_no : x ∉ RBDS := by
        intro hx
        obtain ⟨S, hSR, -, hdom⟩ := mem_RBDS_iff.1 hx
        exact hnot fun b' hb' => let ⟨r', hr'S, he⟩ := hdom b' hb'; ⟨r', hSR r' hr'S, he⟩
      exact ⟨⟨fun hx => absurd hx hx_no, fun he => absurd he path7Graph_not_hasEVC_one⟩,
        ⟨fun hx => absurd hx hx_no,
          fun he => absurd he.hasEternalVertexCover path7Graph_not_hasEVC_one⟩⟩
    · have h2t : allBlueHaveRed x = true := by cases ha : allBlueHaveRed x <;> simp_all
      rw [ite_eq_right (by simp [h2t])]
      by_cases h3 : x.k = 0
      · rw [ite_eq_left (decide_eq_true h3)]
        have hbpos : 0 < (distinctList x.blue).length := by omega
        have hx_no : x ∉ RBDS := by
          intro hx
          obtain ⟨S, -, hcard, hdom⟩ := mem_RBDS_iff.1 hx
          have hS0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
          obtain ⟨r, hrS, -⟩ := hdom (distinctList x.blue)[0]
            (mem_distinctList.1 (List.getElem_mem hbpos))
          simp [hS0] at hrS
        exact ⟨⟨fun hx => absurd hx hx_no, fun he => absurd he path7Graph_not_hasEVC_one⟩,
          ⟨fun hx => absurd hx hx_no,
            fun he => absurd he.hasEternalVertexCover path7Graph_not_hasEVC_one⟩⟩
      · rw [ite_eq_right (by simp [h3])]
        by_cases h4 : (distinctList x.blue).length ≤ x.k
        · rw [ite_eq_left (decide_eq_true h4)]
          have hall : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges :=
            (allBlueHaveRed_eq_true_iff x).1 h2t
          choose f hf_red hf_edge using hall
          let S : Finset ℕ := (Finset.univ : Finset (Fin (distinctList x.blue).length)).image
            fun i => f (distinctList x.blue)[i.1] (mem_distinctList.1 (List.getElem_mem i.2))
          have hx_yes : x ∈ RBDS := by
            rw [mem_RBDS_iff]
            refine ⟨S, ?_, ?_, ?_⟩
            · intro r hr
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
              exact hf_red _ _
            · calc S.card ≤ (Finset.univ : Finset (Fin (distinctList x.blue).length)).card :=
                  Finset.card_image_le
                _ = (distinctList x.blue).length := Finset.card_fin _
                _ ≤ x.k := h4
            · intro b' hb'
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_distinctList.2 hb')
              exact ⟨f _ _, Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩, hf_edge _ _⟩
          exact ⟨⟨fun _ => path7Graph_hasECVC_six.hasEternalVertexCover, fun _ => hx_yes⟩,
            ⟨fun _ => path7Graph_hasECVC_six, fun _ => hx_yes⟩⟩
        · rw [ite_eq_right (by simp [h4])]
          have hall : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges :=
            (allBlueHaveRed_eq_true_iff x).1 h2t
          have hdom_pad : ∀ b' ∈ (padRBDS x).blue,
              ∃ r' ∈ (padRBDS x).red, (r', b') ∈ (padRBDS x).edges := by
            intro b' hb'
            rcases List.mem_cons.1 hb' with rfl | hbold
            · exact ⟨freshVertex x, List.mem_cons_self, List.mem_cons_self⟩
            · obtain ⟨r', hr', he⟩ := hall b' hbold
              exact ⟨r', List.mem_cons_of_mem _ hr', List.mem_cons_of_mem _ he⟩
          have hpad_card : (padRBDS x).blue.toFinset.card = x.blue.toFinset.card + 1 := by
            simp only [padRBDS, List.toFinset_cons]
            rw [Finset.card_insert_of_notMem (by simp [freshVertex_notMem_blue x])]
          have hk_pad : (padRBDS x).k < (padRBDS x).blue.toFinset.card := by
            rw [hpad_card, ← length_distinctList]
            change x.k + 1 < (distinctList x.blue).length + 1
            omega
          have hlen_eq : (distinctList (padRBDS x).blue).length = (padRBDS x).blue.toFinset.card :=
            length_distinctList _
          constructor
          · constructor
            · intro hx
              dsimp only
              rw [hlen_eq]
              exact (bipartiteConstruction_forward ((padRBDS_mem_iff x).2 hx)).hasEternalVertexCover
            · intro hevc
              dsimp only at hevc
              rw [hlen_eq] at hevc
              exact (padRBDS_mem_iff x).1 (bipartiteConstruction_backward hdom_pad hk_pad hevc)
          · constructor
            · intro hx
              dsimp only
              rw [hlen_eq]
              exact bipartiteConstruction_forward ((padRBDS_mem_iff x).2 hx)
            · intro hecvc
              dsimp only at hecvc
              rw [hlen_eq] at hecvc
              exact (padRBDS_mem_iff x).1
                (bipartiteConstruction_backward hdom_pad hk_pad hecvc.hasEternalVertexCover)

/-- Linear parameter bound for `rbdsToEVC`: `(rbdsToEVC x).k ≤ RBDSParam x + 6`. -/
theorem rbdsToEVC_param_le (x : RBDSInstance) : (rbdsToEVC x).k ≤ RBDSParam x + 6 := by
  rw [rbdsParam_eq]
  unfold rbdsToEVC
  by_cases h1 : (distinctList x.blue).length = 0
  · rw [ite_eq_left (decide_eq_true h1)]; dsimp only; omega
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : allBlueHaveRed x = false
    · rw [ite_eq_left (by simp [h2])]; dsimp only; omega
    · have h2t : allBlueHaveRed x = true := by cases ha : allBlueHaveRed x <;> simp_all
      rw [ite_eq_right (by simp [h2t])]
      by_cases h3 : x.k = 0
      · rw [ite_eq_left (decide_eq_true h3)]; dsimp only; omega
      · rw [ite_eq_right (by simp [h3])]
        by_cases h4 : (distinctList x.blue).length ≤ x.k
        · rw [ite_eq_left (decide_eq_true h4)]; dsimp only; omega
        · rw [ite_eq_right (by simp [h4])]
          dsimp only
          rw [length_distinctList]
          simp only [padRBDS, List.toFinset_cons]
          have hcard : (insert (freshVertex x) x.blue.toFinset).card ≤ x.blue.toFinset.card + 1 :=
            Finset.card_insert_le _ _
          omega

end Reduction

section MainHardness

/-- **Lemma `lem:bipartite` (EVC on bipartite graphs of diameter six)** (`arXiv:2201.03820`,
`main.tex:532–535`): polynomial parameter transformation from `(RBDS, |B| + k)` to
`(BipartiteDiamSixEVC, k)`. -/
theorem lem_bipartite_evc :
    PolyParamReducible encRBDS RBDSParam RBDS encEVC EVCInstance.k BipartiteDiamSixEVC :=
  IsPolyParamTransformation.polyParamReducible (f := rbdsToEVC) (p := fun n => n + 6)
    { polyTime := computableInPolyTime_rbdsToEVC
      mem_iff := fun x => by
        rw [mem_bipartiteDiamSixEVC_iff]
        have hbd := rbdsToEVC_isBipartite_and_ediam x
        have hiff := (rbdsToEVC_mem_iff x).1
        exact ⟨fun hx => ⟨hbd.1, hbd.2, hiff.1 hx⟩, fun h => hiff.2 h.2.2⟩
      polyBound := by fun_prop
      param_le := rbdsToEVC_param_le }

/-- **Lemma `lem:bipartite` (ECVC on bipartite graphs of diameter six)** (`arXiv:2201.03820`,
`main.tex:532–535`, `1860–1866`): polynomial parameter transformation from `(RBDS, |B| + k)` to
`(BipartiteDiamSixECVC, k)`. -/
theorem lem_bipartite_ecvc :
    PolyParamReducible encRBDS RBDSParam RBDS encEVC EVCInstance.k BipartiteDiamSixECVC :=
  IsPolyParamTransformation.polyParamReducible (f := rbdsToEVC) (p := fun n => n + 6)
    { polyTime := computableInPolyTime_rbdsToEVC
      mem_iff := fun x => by
        rw [mem_bipartiteDiamSixECVC_iff]
        have hbd := rbdsToEVC_isBipartite_and_ediam x
        have hiff := (rbdsToEVC_mem_iff x).2
        exact ⟨fun hx => ⟨hbd.1, hbd.2, hiff.1 hx⟩, fun h => hiff.2 h.2.2⟩
      polyBound := by fun_prop
      param_le := rbdsToEVC_param_le }

/-- **Lemma `lem:bipartite` (general EVC)** (`arXiv:2201.03820`, `main.tex:532–535`). -/
theorem lem_bipartite_general_evc :
    PolyParamReducible encRBDS RBDSParam RBDS encEVC EVCInstance.k EternalVertexCover :=
  IsPolyParamTransformation.polyParamReducible (f := rbdsToEVC) (p := fun n => n + 6)
    { polyTime := computableInPolyTime_rbdsToEVC
      mem_iff := fun x => (rbdsToEVC_mem_iff x).1
      polyBound := by fun_prop
      param_le := rbdsToEVC_param_le }

/-- **Lemma `lem:bipartite` (general ECVC)** (`arXiv:2201.03820`, `main.tex:532–535`). -/
theorem lem_bipartite_general_ecvc :
    PolyParamReducible encRBDS RBDSParam RBDS encEVC EVCInstance.k EternalConnectedVertexCover :=
  IsPolyParamTransformation.polyParamReducible (f := rbdsToEVC) (p := fun n => n + 6)
    { polyTime := computableInPolyTime_rbdsToEVC
      mem_iff := fun x => (rbdsToEVC_mem_iff x).2
      polyBound := by fun_prop
      param_le := rbdsToEVC_param_le }

/-- **Theorem 1 (Bipartite EVC `NP`-hardness)** (`arXiv:2201.03820`, `main.tex:434–436`,
`1872–1874`): Eternal Vertex Cover is `NP`-hard on bipartite graphs of diameter six. -/
theorem bipartiteDiamSixEVC_npHard : NPHard encEVC BipartiteDiamSixEVC :=
  RBDS_npHard.trans lem_bipartite_evc.polyTimeReducible

/-- **Theorem 1 (Bipartite ECVC `NP`-hardness)** (`arXiv:2201.03820`, `main.tex:434–436`,
`1872–1874`): Eternal Connected Vertex Cover is `NP`-hard on bipartite graphs of diameter six. -/
theorem bipartiteDiamSixECVC_npHard : NPHard encEVC BipartiteDiamSixECVC :=
  RBDS_npHard.trans lem_bipartite_ecvc.polyTimeReducible

/-- **Theorem 1 (Bipartite EVC no polynomial compression, `coNP ⊆ NP/poly` form)**
(`arXiv:2201.03820`, `main.tex:434–436`, `1872–1874`). -/
theorem coNP_subset_NPPoly_of_hasPolyCompression_bipartiteDiamSixEVC
    (h : HasPolyCompression encEVC EVCInstance.k BipartiteDiamSixEVC)
    {δ : Type} (encC : δ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_hasPolyCompression_RBDS
    (hasPolyCompression_of_polyParamReducible lem_bipartite_evc h) encC

/-- **Theorem 1 (Bipartite EVC no polynomial compression, `NP ⊆ coNP/poly` form)**
(`arXiv:2201.03820`, `main.tex:434–436`, `1872–1874`). -/
theorem NP_subset_coNPPoly_of_hasPolyCompression_bipartiteDiamSixEVC
    (h : HasPolyCompression encEVC EVCInstance.k BipartiteDiamSixEVC)
    {δ : Type} (encC : δ ↪ List Bool) :
    NP encC ⊆ coNPPoly encC :=
  NP_subset_coNPPoly_of_hasPolyCompression_RBDS
    (hasPolyCompression_of_polyParamReducible lem_bipartite_evc h) encC

/-- **Theorem 1 (Bipartite EVC no polynomial compression, contrapositive)** (`arXiv:2201.03820`,
`main.tex:434–436`, `1872–1874`). -/
theorem not_hasPolyCompression_bipartiteDiamSixEVC {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬coNP encC ⊆ NPPoly encC) :
    ¬HasPolyCompression encEVC EVCInstance.k BipartiteDiamSixEVC :=
  fun h => hcoNP (coNP_subset_NPPoly_of_hasPolyCompression_bipartiteDiamSixEVC h encC)

/-- **Theorem 1 (Bipartite EVC no polynomial kernel)** (`arXiv:2201.03820`, `main.tex:434–436`,
`1872–1874`). -/
theorem not_hasPolyKernel_bipartiteDiamSixEVC {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬coNP encC ⊆ NPPoly encC) :
    ¬HasPolyKernel encEVC EVCInstance.k BipartiteDiamSixEVC :=
  fun h => not_hasPolyCompression_bipartiteDiamSixEVC hcoNP h.hasPolyCompression

/-- **Theorem 1 (Bipartite ECVC no polynomial compression, `coNP ⊆ NP/poly` form)**
(`arXiv:2201.03820`, `main.tex:434–436`, `1872–1874`). -/
theorem coNP_subset_NPPoly_of_hasPolyCompression_bipartiteDiamSixECVC
    (h : HasPolyCompression encEVC EVCInstance.k BipartiteDiamSixECVC)
    {δ : Type} (encC : δ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_hasPolyCompression_RBDS
    (hasPolyCompression_of_polyParamReducible lem_bipartite_ecvc h) encC

/-- **Theorem 1 (Bipartite ECVC no polynomial compression, `NP ⊆ coNP/poly` form)**
(`arXiv:2201.03820`, `main.tex:434–436`, `1872–1874`). -/
theorem NP_subset_coNPPoly_of_hasPolyCompression_bipartiteDiamSixECVC
    (h : HasPolyCompression encEVC EVCInstance.k BipartiteDiamSixECVC)
    {δ : Type} (encC : δ ↪ List Bool) :
    NP encC ⊆ coNPPoly encC :=
  NP_subset_coNPPoly_of_hasPolyCompression_RBDS
    (hasPolyCompression_of_polyParamReducible lem_bipartite_ecvc h) encC

/-- **Theorem 1 (Bipartite ECVC no polynomial compression, contrapositive)** (`arXiv:2201.03820`,
`main.tex:434–436`, `1872–1874`). -/
theorem not_hasPolyCompression_bipartiteDiamSixECVC {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬coNP encC ⊆ NPPoly encC) :
    ¬HasPolyCompression encEVC EVCInstance.k BipartiteDiamSixECVC :=
  fun h => hcoNP (coNP_subset_NPPoly_of_hasPolyCompression_bipartiteDiamSixECVC h encC)

/-- **Theorem 1 (Bipartite ECVC no polynomial kernel)** (`arXiv:2201.03820`, `main.tex:434–436`,
`1872–1874`). -/
theorem not_hasPolyKernel_bipartiteDiamSixECVC {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬coNP encC ⊆ NPPoly encC) :
    ¬HasPolyKernel encEVC EVCInstance.k BipartiteDiamSixECVC :=
  fun h => not_hasPolyCompression_bipartiteDiamSixECVC hcoNP h.hasPolyCompression

end MainHardness

end Papers.arxiv_2201_03820
