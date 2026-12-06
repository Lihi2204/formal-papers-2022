/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srečko Brlek, Shuo Li, "On the number of
   squares in a finite word", arXiv:2204.10204v2, https://arxiv.org/abs/2204.10204, DOI:
   https://doi.org/10.5070/c65165014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10204.Defs

/-!
# Section 2 Preliminaries: Periodicity, Word Equations, and Berge's Cycle Theorem

Formalizes the preliminary lemmas of Section 2 of S. Brlek and S. Li, *"On the number of squares
in a finite word"* (`arXiv:2204.10204v2`, `Introduction.tex:87-118`)
under standard Lean axioms: the Fine–Wilf periodicity theorem, the two-word and three-word
Lyndon–Schützenberger lemmas, the connected cyclomatic number formula, Berge's cycle-space bound
and cycle-basis existence theorem, and genuine-carrier counterexamples with sharp repairs for the
Section 2 errata.

## Main declarations

* `Papers.arxiv_2204_10204.fine_wilf_period`,
  `Papers.arxiv_2204_10204.fine_wilf_period_sharp`
* `Papers.arxiv_2204_10204.lyndon_schutzenberger_two`,
  `Papers.arxiv_2204_10204.lyndon_schutzenberger_two_nonempty`
* `Papers.arxiv_2204_10204.three_words_nil_x_counterexample`,
  `Papers.arxiv_2204_10204.three_words_pos_exp_counterexample`,
  `Papers.arxiv_2204_10204.lyndon_schutzenberger_three`,
  `Papers.arxiv_2204_10204.lyndon_schutzenberger_three_pos_of_length_lt`
* `Papers.arxiv_2204_10204.cyclomaticNumber_eq_ncard_int`,
  `Papers.arxiv_2204_10204.cyclomaticNumber_eq_ncard`
* `Papers.arxiv_2204_10204.unsigned_cycle_vector_exceeds_cyclomaticNumber`,
  `Papers.arxiv_2204_10204.unsigned_cycle_vector_exceeds_cyclomaticNumber_simple`
* `Papers.arxiv_2204_10204.fintype_card_le_cyclomaticNumber_of_closedWalk`,
  `Papers.arxiv_2204_10204.fintype_card_le_cyclomaticNumber_of_followsOrientation`,
  `Papers.arxiv_2204_10204.exists_isCycle_basis_eq_cyclomaticNumber`

## Source correspondence

Corresponds to `Introduction.tex` (Section 2):
* Fine–Wilf periodicity (`Introduction.tex:87-90`, Lemma 1) — `fine_wilf_period`,
  `fine_wilf_period_sharp`.
* Two-word Lyndon–Schützenberger (`Introduction.tex:92-95`, Lemma 2) —
  `lyndon_schutzenberger_two`, `lyndon_schutzenberger_two_nonempty`.
* Three-word Lyndon–Schützenberger (`Introduction.tex:97-101`, Lemma 3) —
  `three_words_nil_x_counterexample`, `three_words_pos_exp_counterexample`,
  `lyndon_schutzenberger_three`, `lyndon_schutzenberger_three_pos_of_length_lt`.
* Connected cyclomatic number and Berge's cycle bound (`Introduction.tex:111-118`,
  Lemma 4) — `cyclomaticNumber_eq_ncard_int`, `cyclomaticNumber_eq_ncard`,
  `unsigned_cycle_vector_exceeds_cyclomaticNumber`,
  `unsigned_cycle_vector_exceeds_cyclomaticNumber_simple`,
  `fintype_card_le_cyclomaticNumber_of_closedWalk`,
  `fintype_card_le_cyclomaticNumber_of_followsOrientation`,
  `exists_isCycle_basis_eq_cyclomaticNumber`.

## Formalization Notes

See `README.md#formalization-notes`:
* `Introduction.tex:97-101`: omits `x ≠ []`
  (`three_words_nil_x_counterexample`) and asserts positive exponent `1 ≤ i`, which fails even for
  nonempty binary words (`three_words_pos_exp_counterexample`); repaired sharply in
  `lyndon_schutzenberger_three` (`x ≠ []`, `y ≠ []`, `i : ℕ`).
* `Introduction.tex:113-118`: unsigned edge-visit cycle vectors
  `unsignedCycleVector` can have more than `G.cyclomaticNumber` linearly independent elementary
  cycles both on connected multigraphs (`unsigned_cycle_vector_exceeds_cyclomaticNumber`) and on
  the connected simple complete graph $K_4$
  (`unsigned_cycle_vector_exceeds_cyclomaticNumber_simple`); Berge's bound holds for signed
  `1`-chains (`fintype_card_le_cyclomaticNumber_of_closedWalk`,
  `exists_isCycle_basis_eq_cyclomaticNumber`) and for unsigned vectors of orientation-respecting
  directed closed walks (`fintype_card_le_cyclomaticNumber_of_followsOrientation`).
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Fine–Wilf Periodicity and Lyndon–Schützenberger Word Equations -/

section WordEquations

variable {α : Type*}

/-- Fine–Wilf periodicity theorem: if a finite word `w` has periods `k` and `l` and
`k + l - Nat.gcd k l ≤ w.length`, then `Nat.gcd k l` is also a period of `w`. -/
theorem fine_wilf_period {w : List α} {k l : ℕ} (hk : w.HasPeriod k) (hl : w.HasPeriod l)
    (hlen : k + l - Nat.gcd k l ≤ w.length) : w.HasPeriod (Nat.gcd k l) :=
  hk.gcd hl hlen

/-- Sharpness of the Fine–Wilf length threshold `k + l - Nat.gcd k l`: there exist a binary word
`w : List Bool` and positive periods `k, l` of `w` with `w.length = k + l - Nat.gcd k l - 1` for
which `Nat.gcd k l` is not a period of `w`. -/
theorem fine_wilf_period_sharp :
    ∃ (w : List Bool) (k l : ℕ),
      0 < k ∧ 0 < l ∧ w.length = k + l - Nat.gcd k l - 1 ∧
        w.HasPeriod k ∧ w.HasPeriod l ∧ ¬ w.HasPeriod (Nat.gcd k l) := by
  refine ⟨[false, true, false, false, true, false], 3, 5, by omega, by omega, by decide, ?_, ?_, ?_⟩
  · rw [hasPeriod_iff_getElem?]; decide
  · rw [hasPeriod_iff_getElem?]; decide
  · rw [hasPeriod_iff_getElem?]; decide

/-- Two-word Lyndon–Schützenberger lemma over a nonempty alphabet: if `x ++ y = y ++ x`, then
there exist a primitive word `p` and natural numbers `i, j` such that `x = p.wordPow i` and
`y = p.wordPow j`. -/
theorem lyndon_schutzenberger_two [Nonempty α] {x y : List α} (h : x ++ y = y ++ x) :
    ∃ p : List α, p.IsPrimitive ∧ ∃ i j : ℕ, x = p.wordPow i ∧ y = p.wordPow j :=
  eq_wordPow_of_append_eq_append_nonempty h

/-- Two-word Lyndon–Schützenberger lemma over an arbitrary alphabet when at least one of `x, y`
is nonempty: `x ++ y = y ++ x` implies `x` and `y` are powers of a common primitive word `p`. -/
theorem lyndon_schutzenberger_two_nonempty {x y : List α} (hne : x ≠ [] ∨ y ≠ [])
    (h : x ++ y = y ++ x) :
    ∃ p : List α, p.IsPrimitive ∧ ∃ i j : ℕ, x = p.wordPow i ∧ y = p.wordPow j :=
  eq_wordPow_of_append_eq_append h hne

/-- Disproof of the unguarded `x = []` case of the three-word conjugacy lemma over `List Bool`:
`x = []`, `y = [false]`, and `z = []` satisfy `x ++ y = y ++ z` and `y.length ≠ 0`, yet admit no
factorization `x = u ++ v` with `u.length ≠ 0` (either with `1 ≤ i` or for arbitrary `i : ℕ`). -/
theorem three_words_nil_x_counterexample :
    let x : List Bool := []
    let y : List Bool := [false]
    let z : List Bool := []
    x ++ y = y ++ z ∧ y.length ≠ 0 ∧
      (¬ ∃ u v : List Bool, u.length ≠ 0 ∧ ∃ i : ℕ, 1 ≤ i ∧
        x = u ++ v ∧ y = (u ++ v).wordPow i ++ u ∧ z = v ++ u) ∧
      (¬ ∃ u v : List Bool, u ≠ [] ∧ ∃ i : ℕ,
        x = u ++ v ∧ y = (u ++ v).wordPow i ++ u ∧ z = v ++ u) := by
  dsimp only
  refine ⟨rfl, by simp, ?_, ?_⟩
  · rintro ⟨u, v, hu, _, _, hx, _⟩
    have hlen := congrArg length hx
    simp only [length_nil, length_append] at hlen
    omega
  · rintro ⟨u, v, hu, _, hx, _⟩
    exact hu (append_eq_nil_iff.mp hx.symm).1

/-- Disproof of the positive-exponent assertion `1 ≤ i` in the three-word conjugacy lemma over
`List Bool`: the nonempty binary words `x = [false, true]`, `y = [false]`, and `z = [true, false]`
satisfy `x ++ y = y ++ z` and `x.length ≠ 0`, `y.length ≠ 0`, `z.length ≠ 0`, yet no `u, v` with
`u.length ≠ 0` and `1 ≤ i` satisfy `x = u ++ v`, `y = (u ++ v).wordPow i ++ u`, and `z = v ++ u`. -/
theorem three_words_pos_exp_counterexample :
    let x : List Bool := [false, true]
    let y : List Bool := [false]
    let z : List Bool := [true, false]
    x ++ y = y ++ z ∧ x.length ≠ 0 ∧ y.length ≠ 0 ∧ z.length ≠ 0 ∧
      ¬ ∃ u v : List Bool, u.length ≠ 0 ∧ ∃ i : ℕ, 1 ≤ i ∧
        x = u ++ v ∧ y = (u ++ v).wordPow i ++ u ∧ z = v ++ u := by
  dsimp only
  refine ⟨rfl, by simp, by simp, by simp, ?_⟩
  rintro ⟨u, v, hu, i, hi, hx, hy, _⟩
  have hlen_x : (u ++ v).length = 2 := by
    simpa using (congrArg length hx).symm
  have hlen_y := congrArg length hy
  simp only [length_singleton, length_append, length_wordPow, hlen_x] at hlen_y
  have hmul : 2 ≤ i * 2 := by omega
  omega

/-- Sharp repaired three-word Lyndon–Schützenberger lemma: for nonempty words `x` and `y`
satisfying `x ++ y = y ++ z`, there exist `u, v` with `u ≠ []` and a natural number `i : ℕ`
(`0 ≤ i`) such that `x = u ++ v`, `y = (u ++ v).wordPow i ++ u`, and `z = v ++ u`. -/
theorem lyndon_schutzenberger_three {x y z : List α} (hx : x ≠ []) (hy : y ≠ [])
    (h : x ++ y = y ++ z) :
    ∃ u v : List α, u ≠ [] ∧ ∃ i : ℕ,
      x = u ++ v ∧ y = (u ++ v).wordPow i ++ u ∧ z = v ++ u :=
  eq_append_of_append_eq_append h hx hy

/-- Positive-exponent specialization of `lyndon_schutzenberger_three`: whenever `x ≠ []`,
`x.length < y.length`, and `x ++ y = y ++ z`, the exponent `i` in `y = (u ++ v).wordPow i ++ u`
satisfies `1 ≤ i`. -/
theorem lyndon_schutzenberger_three_pos_of_length_lt {x y z : List α} (hx : x ≠ [])
    (hlen : x.length < y.length) (h : x ++ y = y ++ z) :
    ∃ u v : List α, u ≠ [] ∧ ∃ i : ℕ, 1 ≤ i ∧
      x = u ++ v ∧ y = (u ++ v).wordPow i ++ u ∧ z = v ++ u := by
  have hy : y ≠ [] := ne_nil_of_length_pos (Nat.zero_le x.length |>.trans_lt hlen)
  obtain ⟨u, v, hu, i, hx_eq, hy_eq, hz_eq⟩ := lyndon_schutzenberger_three hx hy h
  refine ⟨u, v, hu, i, ?_, hx_eq, hy_eq, hz_eq⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exfalso
    rw [wordPow_zero, nil_append] at hy_eq
    have hle : y.length ≤ x.length := by
      rw [hy_eq, hx_eq, length_append]
      omega
    omega
  · exact hi

end WordEquations

/-! ### 2. Connected Cyclomatic Number, Unsigned Cycle Disproofs, and Berge's Theorem -/

section CycleBounds

variable {α β : Type*}

/-- Exact integer formula for the cyclomatic number of a connected finite multigraph `G`:
`(G.cyclomaticNumber : ℤ) = (E(G).ncard : ℤ) - (V(G).ncard : ℤ) + 1`. -/
theorem cyclomaticNumber_eq_ncard_int {G : Graph α β} (hconn : G.Connected)
    (hV : V(G).Finite) (hE : E(G).Finite) :
    (G.cyclomaticNumber : ℤ) = (E(G).ncard : ℤ) - (V(G).ncard : ℤ) + 1 := by
  have : Finite V(G) := hV.to_subtype
  have : Finite E(G) := hE.to_subtype
  have h := hconn.intCast_cyclomaticNumber_eq
  omega

/-- Natural-number formula for the cyclomatic number of a connected finite multigraph `G`:
`G.cyclomaticNumber = E(G).ncard + 1 - V(G).ncard`. -/
theorem cyclomaticNumber_eq_ncard {G : Graph α β} (hconn : G.Connected)
    (hV : V(G).Finite) (hE : E(G).Finite) :
    G.cyclomaticNumber = E(G).ncard + 1 - V(G).ncard := by
  have hint := cyclomaticNumber_eq_ncard_int hconn hV hE
  omega

/-- Multigraph counterexample to the unsigned visit-vector cycle bound: on the connected loopless
3-edge banana multigraph `G = Graph.banana false true Set.univ : Graph Bool (Fin 3)`,
`G.cyclomaticNumber = 2`, yet `G` has `3` elementary cycles whose unsigned edge-visit vectors
`unsignedCycleVector G (c i)` are linearly independent over `ℝ`. -/
theorem unsigned_cycle_vector_exceeds_cyclomaticNumber :
    let G : Graph Bool (Fin 3) := Graph.banana false true Set.univ
    G.Connected ∧ G.Loopless ∧ V(G).ncard = 2 ∧ E(G).ncard = 3 ∧ G.cyclomaticNumber = 2 ∧
      ∃ c : Fin 3 → G.Walk false false,
        (∀ i, (c i).IsCycle) ∧ LinearIndependent ℝ (fun i ↦ unsignedCycleVector G (c i)) := by
  dsimp only
  let G : Graph Bool (Fin 3) := Graph.banana false true Set.univ
  have hconn : G.Connected :=
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana Set.univ_nonempty)
  have hloop : G.Loopless := ⟨fun _ _ hx ↦ by simp [G] at hx⟩
  have hv : V(G).ncard = 2 := by
    rw [Graph.vertexSet_banana, Set.ncard_pair (by decide)]
  have he : E(G).ncard = 3 := by
    rw [Graph.edgeSet_banana]
    simp
  have hcyc : G.cyclomaticNumber = 2 := by
    rw [hconn.cyclomaticNumber_eq, hv, he]
  let w01 : G.Walk false false :=
    Graph.Walk.cons 0 (by simp [G]) ((by simp [G] : G.IsLink 1 true false).toWalk)
  let w02 : G.Walk false false :=
    Graph.Walk.cons 0 (by simp [G]) ((by simp [G] : G.IsLink 2 true false).toWalk)
  let w12 : G.Walk false false :=
    Graph.Walk.cons 1 (by simp [G]) ((by simp [G] : G.IsLink 2 true false).toWalk)
  let c : Fin 3 → G.Walk false false
    | 0 => w01
    | 1 => w02
    | 2 => w12
  have hc_cyc : ∀ i : Fin 3, (c i).IsCycle := fun i ↦ by
    fin_cases i <;> dsimp [c, w01, w02, w12] <;> rw [Graph.Walk.cons_isCycle_iff] <;>
      exact ⟨by simp, by simp⟩
  have hli : LinearIndependent ℝ (fun i ↦ unsignedCycleVector G (c i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let e0 : E(G) := ⟨0, by simp [G]⟩
    let e1 : E(G) := ⟨1, by simp [G]⟩
    let e2 : E(G) := ⟨2, by simp [G]⟩
    have h0 := congrFun ha e0
    have h1 := congrFun ha e1
    have h2 := congrFun ha e2
    have hce0 : (c 0).edges = [0, 1] := by
      simp [c, w01, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
    have hce1 : (c 1).edges = [0, 2] := by
      simp [c, w02, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
    have hce2 : (c 2).edges = [1, 2] := by
      simp [c, w12, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
    have he0 : e0.1 = 0 := rfl
    have he1 : e1.1 = 1 := rfl
    have he2 : e2.1 = 2 := rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      unsignedCycleVector_apply_decidable, Fin.sum_univ_three, Fin.isValue,
      hce0, hce1, hce2, he0, he1, he2] at h0 h1 h2
    have hc00 : ([0, 1] : List (Fin 3)).count 0 = 1 := by decide
    have hc10 : ([0, 2] : List (Fin 3)).count 0 = 1 := by decide
    have hc20 : ([1, 2] : List (Fin 3)).count 0 = 0 := by decide
    have hc01 : ([0, 1] : List (Fin 3)).count 1 = 1 := by decide
    have hc11 : ([0, 2] : List (Fin 3)).count 1 = 0 := by decide
    have hc21 : ([1, 2] : List (Fin 3)).count 1 = 1 := by decide
    have hc02 : ([0, 1] : List (Fin 3)).count 2 = 0 := by decide
    have hc12 : ([0, 2] : List (Fin 3)).count 2 = 1 := by decide
    have hc22 : ([1, 2] : List (Fin 3)).count 2 = 1 := by decide
    rw [hc00, hc10, hc20] at h0
    rw [hc01, hc11, hc21] at h1
    rw [hc02, hc12, hc22] at h2
    norm_num at h0 h1 h2
    fin_cases i <;> dsimp <;> linarith
  exact ⟨hconn, hloop, hv, he, hcyc, c, hc_cyc, hli⟩

/-- Ordered endpoint pairs of the 6 edges of the complete graph $K_4$ on `Fin 4`. -/
private def k4Ends : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Symmetric incidence predicate of $K_4$ on vertices `Fin 4` and edges `Fin 6`. -/
private def k4IsLink (e : Fin 6) (x y : Fin 4) : Prop :=
  (x = (k4Ends e).1 ∧ y = (k4Ends e).2) ∨ (x = (k4Ends e).2 ∧ y = (k4Ends e).1)

private instance instDecidableK4IsLink (e : Fin 6) (x y : Fin 4) : Decidable (k4IsLink e x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Concrete realization of $K_4$ as `Graph (Fin 4) (Fin 6)`. -/
private def k4Graph : Graph (Fin 4) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := k4IsLink
  isLink_symm := fun e _ ↦ ⟨fun x y ↦ by revert e x y; decide⟩
  eq_or_eq_of_isLink_of_isLink := fun {e x y v w} ↦ by revert e x y v w; decide
  edge_mem_iff_exists_isLink := fun e ↦ by
    simp only [Set.mem_univ, true_iff]
    revert e; decide
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

private theorem k4Graph_isLink_iff {e : Fin 6} {x y : Fin 4} :
    k4Graph.IsLink e x y ↔ k4IsLink e x y := Iff.rfl

/-- Simple-graph counterexample to the unsigned visit-vector cycle bound: the connected loopless
simple complete graph $K_4$ realized as `G : Graph (Fin 4) (Fin 6)` satisfies `G.Connected`,
`G.Simple`, `V(G).ncard = 4`, `E(G).ncard = 6`, and `G.cyclomaticNumber = 3`, yet admits `4`
elementary triangles (`Fintype.card (Fin 4) = 4 > 3 = G.cyclomaticNumber`) whose unsigned visit
vectors `unsignedCycleVector G (c i).2` are linearly independent over `ℝ`. -/
theorem unsigned_cycle_vector_exceeds_cyclomaticNumber_simple :
    ∃ G : Graph (Fin 4) (Fin 6),
      G.Connected ∧ G.Simple ∧ V(G).ncard = 4 ∧ E(G).ncard = 6 ∧ G.cyclomaticNumber = 3 ∧
        ∃ c : Fin 4 → Σ u : Fin 4, G.Walk u u,
          (∀ i, (c i).2.IsCycle) ∧
            LinearIndependent ℝ (fun i ↦ unsignedCycleVector G (c i).2) := by
  refine ⟨k4Graph, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Graph.connected_iff_forall_reachable]
    have h00 : k4Graph.Reachable 0 0 := Graph.Reachable.refl (Set.mem_univ _)
    have h01 : k4Graph.Reachable 0 1 :=
      (k4Graph_isLink_iff.mpr (by decide : k4IsLink 0 0 1)).reachable
    have h02 : k4Graph.Reachable 0 2 :=
      (k4Graph_isLink_iff.mpr (by decide : k4IsLink 1 0 2)).reachable
    have h03 : k4Graph.Reachable 0 3 :=
      (k4Graph_isLink_iff.mpr (by decide : k4IsLink 2 0 3)).reachable
    have hr : ∀ x : Fin 4, k4Graph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact h00
      · exact h01
      · exact h02
      · exact h03
    exact ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ (hr x).symm.trans (hr y)⟩
  · refine { not_isLoopAt := ?_, eq_of_isLink := ?_ }
    · intro e x hx
      rw [← Graph.isLink_self_iff, k4Graph_isLink_iff] at hx
      revert e x hx; decide
    · intro e f x y he hf
      rw [k4Graph_isLink_iff] at he hf
      revert e f x y he hf; decide
  · change (Set.univ : Set (Fin 4)).ncard = 4
    simp
  · change (Set.univ : Set (Fin 6)).ncard = 6
    simp
  · have hconn : k4Graph.Connected := by
      rw [Graph.connected_iff_forall_reachable]
      have hr : ∀ x : Fin 4, k4Graph.Reachable 0 x := fun x ↦ by
        fin_cases x
        · exact Graph.Reachable.refl (Set.mem_univ _)
        · exact (k4Graph_isLink_iff.mpr (by decide : k4IsLink 0 0 1)).reachable
        · exact (k4Graph_isLink_iff.mpr (by decide : k4IsLink 1 0 2)).reachable
        · exact (k4Graph_isLink_iff.mpr (by decide : k4IsLink 2 0 3)).reachable
      exact ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ (hr x).symm.trans (hr y)⟩
    rw [hconn.cyclomaticNumber_eq]
    change (Set.univ : Set (Fin 6)).ncard + 1 - (Set.univ : Set (Fin 4)).ncard = 3
    simp
  · let t0 : k4Graph.Walk 0 0 :=
      Graph.Walk.cons 0 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 0 0 1))
        (Graph.Walk.cons 3 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 3 1 2))
          ((k4Graph_isLink_iff.mpr (by decide : k4IsLink 1 2 0)).toWalk))
    let t1 : k4Graph.Walk 0 0 :=
      Graph.Walk.cons 0 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 0 0 1))
        (Graph.Walk.cons 4 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 4 1 3))
          ((k4Graph_isLink_iff.mpr (by decide : k4IsLink 2 3 0)).toWalk))
    let t2 : k4Graph.Walk 0 0 :=
      Graph.Walk.cons 1 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 1 0 2))
        (Graph.Walk.cons 5 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 5 2 3))
          ((k4Graph_isLink_iff.mpr (by decide : k4IsLink 2 3 0)).toWalk))
    let t3 : k4Graph.Walk 1 1 :=
      Graph.Walk.cons 3 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 3 1 2))
        (Graph.Walk.cons 5 (k4Graph_isLink_iff.mpr (by decide : k4IsLink 5 2 3))
          ((k4Graph_isLink_iff.mpr (by decide : k4IsLink 4 3 1)).toWalk))
    let c : Fin 4 → Σ u : Fin 4, k4Graph.Walk u u
      | 0 => ⟨0, t0⟩
      | 1 => ⟨0, t1⟩
      | 2 => ⟨0, t2⟩
      | 3 => ⟨1, t3⟩
    have hc_cyc : ∀ i : Fin 4, (c i).2.IsCycle := fun i ↦ by
      fin_cases i <;> dsimp [c, t0, t1, t2, t3] <;>
        simp [Graph.Walk.cons_isCycle_iff, Graph.Walk.isPath_cons]
    have hli : LinearIndependent ℝ (fun i ↦ unsignedCycleVector k4Graph (c i).2) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      let e0 : E(k4Graph) := ⟨0, Set.mem_univ _⟩
      let e1 : E(k4Graph) := ⟨1, Set.mem_univ _⟩
      let e2 : E(k4Graph) := ⟨2, Set.mem_univ _⟩
      let e3 : E(k4Graph) := ⟨3, Set.mem_univ _⟩
      have h0 := congrFun ha e0
      have h1 := congrFun ha e1
      have h2 := congrFun ha e2
      have h3 := congrFun ha e3
      have hce0 : (c 0).2.edges = [0, 3, 1] := by
        simp [c, t0, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
      have hce1 : (c 1).2.edges = [0, 4, 2] := by
        simp [c, t1, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
      have hce2 : (c 2).2.edges = [1, 5, 2] := by
        simp [c, t2, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
      have hce3 : (c 3).2.edges = [3, 5, 4] := by
        simp [c, t3, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk]
      have he0 : e0.1 = 0 := rfl
      have he1 : e1.1 = 1 := rfl
      have he2 : e2.1 = 2 := rfl
      have he3 : e3.1 = 3 := rfl
      have hsum : ∀ e : E(k4Graph),
          (∑ j : Fin 4, a j • unsignedCycleVector k4Graph (c j).2) e =
            a 0 * unsignedCycleVector k4Graph (c 0).2 e +
              a 1 * unsignedCycleVector k4Graph (c 1).2 e +
              a 2 * unsignedCycleVector k4Graph (c 2).2 e +
              a 3 * unsignedCycleVector k4Graph (c 3).2 e := fun e ↦ by
        simp [Fin.sum_univ_four, add_assoc]
      rw [hsum e0] at h0
      rw [hsum e1] at h1
      rw [hsum e2] at h2
      rw [hsum e3] at h3
      simp only [Pi.zero_apply, unsignedCycleVector_apply_decidable, Fin.isValue,
        hce0, hce1, hce2, hce3, he0, he1, he2, he3] at h0 h1 h2 h3
      have v00 : ([0, 3, 1] : List (Fin 6)).count 0 = 1 := by decide
      have v10 : ([0, 4, 2] : List (Fin 6)).count 0 = 1 := by decide
      have v20 : ([1, 5, 2] : List (Fin 6)).count 0 = 0 := by decide
      have v30 : ([3, 5, 4] : List (Fin 6)).count 0 = 0 := by decide
      have v01 : ([0, 3, 1] : List (Fin 6)).count 1 = 1 := by decide
      have v11 : ([0, 4, 2] : List (Fin 6)).count 1 = 0 := by decide
      have v21 : ([1, 5, 2] : List (Fin 6)).count 1 = 1 := by decide
      have v31 : ([3, 5, 4] : List (Fin 6)).count 1 = 0 := by decide
      have v02 : ([0, 3, 1] : List (Fin 6)).count 2 = 0 := by decide
      have v12 : ([0, 4, 2] : List (Fin 6)).count 2 = 1 := by decide
      have v22 : ([1, 5, 2] : List (Fin 6)).count 2 = 1 := by decide
      have v32 : ([3, 5, 4] : List (Fin 6)).count 2 = 0 := by decide
      have v03 : ([0, 3, 1] : List (Fin 6)).count 3 = 1 := by decide
      have v13 : ([0, 4, 2] : List (Fin 6)).count 3 = 0 := by decide
      have v23 : ([1, 5, 2] : List (Fin 6)).count 3 = 0 := by decide
      have v33 : ([3, 5, 4] : List (Fin 6)).count 3 = 1 := by decide
      rw [v00, v10, v20, v30] at h0
      rw [v01, v11, v21, v31] at h1
      rw [v02, v12, v22, v32] at h2
      rw [v03, v13, v23, v33] at h3
      norm_num at h0 h1 h2 h3
      fin_cases i <;> dsimp <;> linarith
    exact ⟨c, hc_cyc, hli⟩

/-- Berge's cycle-space upper bound for signed `1`-chains: in any finite multigraph `G` equipped
with an orientation `o`, any finite family of closed walks `c i` whose signed chains
`o.walkChain ℝ (c i)` are linearly independent over `ℝ` has cardinality at most
`G.cyclomaticNumber`. -/
theorem fintype_card_le_cyclomaticNumber_of_closedWalk {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) {ι : Type*} [Fintype ι] {u : ι → α} (c : ∀ i, G.Walk (u i) (u i))
    (hli : LinearIndependent ℝ (fun i ↦ o.walkChain ℝ (c i))) :
    Fintype.card ι ≤ G.cyclomaticNumber :=
  o.fintype_card_le_cyclomaticNumber_of_linearIndependent_walkChain ℝ c hli

/-- Directed Berge cycle bound for unsigned visit vectors: in any finite multigraph `G` equipped
with an orientation `o`, if every closed walk `c i` follows `o` (`(c i).FollowsOrientation o`) and
the unsigned visit vectors `unsignedCycleVector G (c i)` are linearly independent over `ℝ`, then
`Fintype.card ι ≤ G.cyclomaticNumber`. -/
theorem fintype_card_le_cyclomaticNumber_of_followsOrientation {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (o : G.Orientation) {ι : Type*} [Fintype ι] {u : ι → α}
    (c : ∀ i, G.Walk (u i) (u i)) (ho : ∀ i, (c i).FollowsOrientation o)
    (hli : LinearIndependent ℝ (fun i ↦ unsignedCycleVector G (c i))) :
    Fintype.card ι ≤ G.cyclomaticNumber := by
  have hfun : (fun i ↦ unsignedCycleVector G (c i)) =
      fun i e ↦ o.walkChain ℝ (c i) e := by
    ext i e
    exact (walkChain_eq_unsignedCycleVector o (ho i) e).symm
  have hli_chain : LinearIndependent ℝ (fun i ↦ o.walkChain ℝ (c i)) := by
    rw [hfun] at hli
    exact LinearIndependent.of_comp
      { toFun := fun (z : E(G) →₀ ℝ) ↦ (z : E(G) → ℝ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } hli
  exact o.fintype_card_le_cyclomaticNumber_of_linearIndependent_walkChain ℝ c hli_chain

/-- Berge's cycle-basis existence theorem: every finite multigraph `G` equipped with an
orientation `o` admits a family of `G.cyclomaticNumber` elementary cycles whose signed `1`-chains
`o.walkChain ℝ (c i)` are linearly independent over `ℝ`, attaining `G.cyclomaticNumber`. -/
theorem exists_isCycle_basis_eq_cyclomaticNumber {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) :
    ∃ (u : Fin G.cyclomaticNumber → α) (c : ∀ i, G.Walk (u i) (u i)),
      (∀ i, (c i).IsCycle) ∧ LinearIndependent ℝ (fun i ↦ o.walkChain ℝ (c i)) := by
  classical
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have hfin : Finite ↑(E(G) \ E(F)) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset Set.sdiff_subset)
  have hcard : Nat.card ↑(E(G) \ E(F)) = G.cyclomaticNumber := by
    rw [Nat.card_coe_set_eq, hF.ncard_sdiff_edgeSet_eq_cyclomaticNumber]
  let eqv : Fin G.cyclomaticNumber ≃ ↑(E(G) \ E(F)) := (Finite.equivFinOfCardEq hcard).symm
  let u : Fin G.cyclomaticNumber → α := fun i ↦ (o.tail ⟨(eqv i).1, (eqv i).2.1⟩).1
  let c : ∀ i, G.Walk (u i) (u i) := fun i ↦ hF.fundamentalCycleWalk o (eqv i)
  have hc_cyc : ∀ i, (c i).IsCycle := fun i ↦ hF.fundamentalCycleWalk_isCycle o (eqv i)
  have hli : LinearIndependent ℝ (fun i ↦ o.walkChain ℝ (c i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let ei : E(G) := ⟨(eqv i).1, (eqv i).2.1⟩
    have hval := congrArg (fun z : E(G) →₀ ℝ ↦ z ei) ha
    rw [Finset.sum_apply'] at hval
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hval
    have hchain : ∀ e : ↑(E(G) \ E(F)),
        o.walkChain ℝ (hF.fundamentalCycleWalk o e) =
          (hF.fundamentalCycle o ℝ e : E(G) →₀ ℝ) := fun _ ↦ rfl
    have hterm : ∀ j : Fin G.cyclomaticNumber,
        a j * o.walkChain ℝ (c j) ei = if j = i then a i else 0 := fun j ↦ by
      dsimp only [c]
      rw [hchain (eqv j)]
      split_ifs with hji
      · subst hji
        rw [hF.fundamentalCycle_apply_self o ℝ (eqv j), mul_one]
      · have hne : ei.1 ≠ (eqv j).1 := fun heq ↦
          hji (eqv.injective (Subtype.ext heq.symm))
        rw [hF.fundamentalCycle_apply_of_ne o ℝ (eqv j) (eqv i).2.2 hne, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    exact hval
  exact ⟨u, c, hc_cyc, hli⟩

end CycleBounds

end Papers.arxiv_2204_10204
