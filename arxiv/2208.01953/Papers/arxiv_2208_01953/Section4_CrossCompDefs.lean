module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2208_01953.Defs

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Section 4: OR-Cross-Composition Construction, Vertex Cover Bound, and Polynomial Time

Construction and basic structural/complexity properties of the OR-cross-composition
`satListToMaxMinVC` from `SAT` into `MaxMinVC` parameterized by vertex cover number, used in
`Section4_NoPolyKernel` to prove Theorem 3 (`pptGMDA`, `main.tex:861-866`) of `arXiv:2208.01953`.

## Main definitions

* `Papers.arxiv_2208_01953.pow2CeilPair`: computes `(2^b, b)` with `t ≤ 2^b < 2 * t`.
* `Papers.arxiv_2208_01953.satListClauses`: padded `(r, cl)` clause table over `r < 2^b`.
* `Papers.arxiv_2208_01953.satListToMaxMinVC`: OR-cross-composition from `SAT` to `MaxMinVC`.

## Main results

* `Papers.arxiv_2208_01953.pow2CeilPair_spec`: power-of-two ceiling specification.
* `Papers.arxiv_2208_01953.satListToMaxMinVC_vc_le`: `vc(G) ≤ 2 * (L + log₂ |l|) + 2`.
* `Papers.arxiv_2208_01953.computableInPolyTime_satListToMaxMinVC`: polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Compute `(2^b, b)` with `t ≤ 2^b < 2 * t` (for `t ≥ 1`) by a unary fold. -/
@[expose]
def pow2CeilPair (t : ℕ) : ℕ × ℕ :=
  (List.range t).foldl
    (fun st _ => if st.1 < t then (2 * st.1, st.2 + 1) else st)
    (1, 0)

private lemma pow2CeilPair_step_inv (t k : ℕ) :
    let st := ((List.range t).take k).foldl
      (fun st _ => if st.1 < t then (2 * st.1, st.2 + 1) else st) (1, 0)
    st.1 = 2 ^ st.2 ∧ st.2 ≤ k ∧ (1 ≤ t → st.1 < 2 * t) ∧
    (k ≤ t → st.1 < t → st.2 = k) := by
  induction k with
  | zero =>
    intro st
    have hst : st = (1, 0) := by simp [st]
    rw [hst]
    exact ⟨rfl, le_rfl, fun ht => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro st
    by_cases hkt : k < t
    · have htake : (List.range t).take (k + 1) = (List.range t).take k ++ [k] := by
        rw [List.take_range, List.take_range, min_eq_left hkt.le,
          min_eq_left (Nat.succ_le_of_lt hkt), List.range_succ]
      have hst_eq : st =
          (let prev := ((List.range t).take k).foldl
            (fun st _ => if st.1 < t then (2 * st.1, st.2 + 1) else st) (1, 0)
           if prev.1 < t then (2 * prev.1, prev.2 + 1) else prev) := by
        dsimp only [st]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := ((List.range t).take k).foldl
        (fun st _ => if st.1 < t then (2 * st.1, st.2 + 1) else st) (1, 0)
      obtain ⟨hp1, hp2, hp3, hp4⟩ := ih
      rw [hst_eq]
      dsimp only
      split_ifs with hlt
      · refine ⟨by rw [hp1, pow_succ'], by omega, fun _ => by omega, fun _ _ => ?_⟩
        have := hp4 hkt.le hlt
        omega
      · exact ⟨hp1, by omega, hp3, fun _ h => (hlt h).elim⟩
    · have htake : (List.range t).take (k + 1) = (List.range t).take k := by
        rw [List.take_range, List.take_range, min_eq_right (by omega), min_eq_right (by omega)]
      have hst_eq : st = ((List.range t).take k).foldl
          (fun st _ => if st.1 < t then (2 * st.1, st.2 + 1) else st) (1, 0) := by
        dsimp only [st]; rw [htake]
      obtain ⟨hp1, hp2, hp3, _⟩ := ih
      rw [hst_eq]
      exact ⟨hp1, by omega, hp3, fun h => by omega⟩

theorem pow2CeilPair_spec {t : ℕ} (ht : 1 ≤ t) :
    (pow2CeilPair t).1 = 2 ^ (pow2CeilPair t).2 ∧
    t ≤ (pow2CeilPair t).1 ∧
    (pow2CeilPair t).1 < 2 * t ∧
    (pow2CeilPair t).2 ≤ Nat.log 2 t + 1 := by
  have h := pow2CeilPair_step_inv t t
  have htake : (List.range t).take t = List.range t := by simp
  dsimp only at h
  rw [htake] at h
  change (pow2CeilPair t).1 = 2 ^ (pow2CeilPair t).2 ∧ (pow2CeilPair t).2 ≤ t ∧
    (1 ≤ t → (pow2CeilPair t).1 < 2 * t) ∧
    (t ≤ t → (pow2CeilPair t).1 < t → (pow2CeilPair t).2 = t) at h
  obtain ⟨hpow, _, hlt2t, hge⟩ := h
  have hge_t : t ≤ (pow2CeilPair t).1 := by
    by_contra hlt
    push Not at hlt
    have hb := hge le_rfl hlt
    rw [hb] at hpow
    have h2 : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  have hblog : (pow2CeilPair t).2 ≤ Nat.log 2 t + 1 := by
    by_contra hgt
    push Not at hgt
    have hpow_ge : 2 ^ (Nat.log 2 t + 2) ≤ 2 ^ (pow2CeilPair t).2 :=
      Nat.pow_le_pow_right (by norm_num) hgt
    have hlog := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
    have h2t : 2 * t ≤ 2 ^ (Nat.log 2 t + 2) := by
      have : 2 ^ (Nat.log 2 t + 2) = 2 * 2 ^ (Nat.log 2 t + 1) := by ring
      omega
    have := hlt2t ht
    omega
  exact ⟨hpow, hge_t, hlt2t ht, hblog⟩

/-- Padded flattened list of `(r, cl)` clause entries over `r < 2^b`. -/
@[expose]
def satListClauses (l : List (CNF ℕ)) : List (ℕ × Clause ℕ) :=
  (List.range (pow2CeilPair l.length).1).flatMap fun r =>
    (if r < l.length then l.getD r [] else l.getD 0 []).map fun cl => (r, cl)

theorem mem_satListClauses_iff {l : List (CNF ℕ)} {r : ℕ} {cl : Clause ℕ} :
    (r, cl) ∈ satListClauses l ↔
      r < (pow2CeilPair l.length).1 ∧
        cl ∈ (if r < l.length then l.getD r [] else l.getD 0 []) := by
  simp only [satListClauses, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', cl', hcl', rfl, rfl⟩
    exact ⟨hr', hcl'⟩
  · rintro ⟨hr, hcl⟩
    exact ⟨r, hr, cl, hcl, rfl, rfl⟩

/-- OR-cross-composition map from a list of CNF formulas with the same number of distinct variables
to a `MaxMinVCInstance`. Vertex numbering (all pairwise distinct modulo 9):
* `9*i + 0 = Tᵢ`, `9*i + 1 = Fᵢ`, `9*i + 2 = pᵢ,₀`, `9*i + 3 = pᵢ,₁` for `i < n`;
* `9*j + 4 = Bⱼ,₀`, `9*j + 5 = Bⱼ,₁`, `9*j + 6 = gⱼ,₀`, `9*j + 7 = gⱼ,₁` (`j < b`);
* `9*idx + 8 = u_{idx}` for each clause entry `((r, cl), idx)` of `satListClauses l`. -/
@[expose]
def satListToMaxMinVC (l : List (CNF ℕ)) : MaxMinVCInstance :=
  if l.isEmpty then { graph := { vertices := [], edges := [] }, k := 1 }
  else
    let t := l.length
    let n := (l.headD []).numVars
    let b := (pow2CeilPair t).2
    let clauseList := satListClauses l
    let m := clauseList.length
    let verts : List ℕ :=
      (List.range n).flatMap (fun i => [9 * i, 9 * i + 1, 9 * i + 2, 9 * i + 3]) ++
      (List.range b).flatMap (fun j => [9 * j + 4, 9 * j + 5, 9 * j + 6, 9 * j + 7]) ++
      (List.range m).map (fun idx => 9 * idx + 8)
    let varEdges : List (ℕ × ℕ) :=
      (List.range n).flatMap fun i =>
        [(9 * i, 9 * i + 1), (9 * i + 2, 9 * i), (9 * i + 2, 9 * i + 1),
          (9 * i + 3, 9 * i), (9 * i + 3, 9 * i + 1)]
    let bitEdges : List (ℕ × ℕ) :=
      (List.range b).flatMap fun j =>
        [(9 * j + 4, 9 * j + 5), (9 * j + 6, 9 * j + 4), (9 * j + 6, 9 * j + 5),
          (9 * j + 7, 9 * j + 4), (9 * j + 7, 9 * j + 5)]
    let clauseEdges : List (ℕ × ℕ) :=
      clauseList.zipIdx.flatMap fun entry =>
        let r := entry.1.1
        let cl := entry.1.2
        let u := 9 * entry.2 + 8
        let φ := if r < t then l.getD r [] else l.getD 0 []
        let bEdges := (List.range b).map fun j =>
          if (encNat r).getD j false then (u, 9 * j + 4) else (u, 9 * j + 5)
        let lEdges := cl.map fun lit =>
          let vIdx := φ.distinctVars.idxOf lit.1
          if lit.2 then (u, 9 * vIdx) else (u, 9 * vIdx + 1)
        bEdges ++ lEdges
    { graph := { vertices := verts, edges := varEdges ++ bitEdges ++ clauseEdges }
      k := 3 * n + 3 * b + m }

theorem satListToMaxMinVC_k_of_ne_nil {l : List (CNF ℕ)} (hne : l ≠ []) :
    (satListToMaxMinVC l).k =
      3 * (l.headD []).numVars + 3 * (pow2CeilPair l.length).2 + (satListClauses l).length := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

theorem satList_mem_edges_iff {l : List (CNF ℕ)} (hne : l ≠ []) (a b' : ℕ) :
    (a, b') ∈ (satListToMaxMinVC l).graph.edges ↔
      ((∃ i < (l.headD []).numVars,
          (a = 9 * i ∧ b' = 9 * i + 1) ∨ (a = 9 * i + 2 ∧ b' = 9 * i) ∨
          (a = 9 * i + 2 ∧ b' = 9 * i + 1) ∨ (a = 9 * i + 3 ∧ b' = 9 * i) ∨
          (a = 9 * i + 3 ∧ b' = 9 * i + 1)) ∨
       (∃ j < (pow2CeilPair l.length).2,
          (a = 9 * j + 4 ∧ b' = 9 * j + 5) ∨ (a = 9 * j + 6 ∧ b' = 9 * j + 4) ∨
          (a = 9 * j + 6 ∧ b' = 9 * j + 5) ∨ (a = 9 * j + 7 ∧ b' = 9 * j + 4) ∨
          (a = 9 * j + 7 ∧ b' = 9 * j + 5))) ∨
      (∃ entry ∈ (satListClauses l).zipIdx,
        (∃ j < (pow2CeilPair l.length).2,
          (if (encNat entry.1.1).getD j false then (9 * entry.2 + 8, 9 * j + 4)
           else (9 * entry.2 + 8, 9 * j + 5)) = (a, b')) ∨
        (∃ lit ∈ entry.1.2,
          (let φ := if entry.1.1 < l.length then l.getD entry.1.1 [] else l.getD 0 []
           let vIdx := φ.distinctVars.idxOf lit.1
           if lit.2 then (9 * entry.2 + 8, 9 * vIdx) else (9 * entry.2 + 8, 9 * vIdx + 1)) =
          (a, b'))) := by
  have hemp : l.isEmpty = false := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  simp only [satListToMaxMinVC, hemp, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, List.mem_map]

theorem satList_mem_verts_iff {l : List (CNF ℕ)} (hne : l ≠ []) (w : ℕ) :
    w ∈ (satListToMaxMinVC l).graph.vertices ↔
      (∃ i < (l.headD []).numVars,
        w = 9 * i ∨ w = 9 * i + 1 ∨ w = 9 * i + 2 ∨ w = 9 * i + 3) ∨
      (∃ j < (pow2CeilPair l.length).2,
        w = 9 * j + 4 ∨ w = 9 * j + 5 ∨ w = 9 * j + 6 ∨ w = 9 * j + 7) ∨
      (∃ idx < (satListClauses l).length, w = 9 * idx + 8) := by
  have hemp : l.isEmpty = false := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  simp only [satListToMaxMinVC, hemp, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro ((h1 | h2) | ⟨idx, hidx, hEq⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨idx, hidx, hEq.symm⟩)
  · rintro (h1 | h2 | ⟨idx, hidx, hEq⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨idx, hidx, hEq.symm⟩

theorem satList_nodup_verts {l : List (CNF ℕ)} (hne : l ≠ []) :
    (satListToMaxMinVC l).graph.vertices.Nodup := by
  have hemp : l.isEmpty = false := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  simp only [satListToMaxMinVC, hemp, Bool.false_eq_true, ↓reduceIte]
  have hnd1 : ((List.range (l.headD []).numVars).flatMap
      fun i => [9 * i, 9 * i + 1, 9 * i + 2, 9 * i + 3]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp, ?_⟩
    exact List.nodup_range.imp fun {i j} hij =>
      List.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        omega
  have hnd2 : ((List.range (pow2CeilPair l.length).2).flatMap
      fun j => [9 * j + 4, 9 * j + 5, 9 * j + 6, 9 * j + 7]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp, ?_⟩
    exact List.nodup_range.imp fun {i j} hij =>
      List.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        omega
  have hnd3 : ((List.range (satListClauses l).length).map fun idx => 9 * idx + 8).Nodup :=
    List.nodup_range.map fun a b h => by omega
  refine (hnd1.append hnd2 (List.disjoint_left.mpr fun a ha hb => ?_)).append hnd3
    (List.disjoint_left.mpr fun a ha hb => ?_)
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    rcases ha with ⟨i, _, ha⟩; rcases hb with ⟨j, _, hb⟩; omega
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at ha hb
    rcases hb with ⟨idx, _, rfl⟩
    rcases ha with ⟨i, _, ha⟩ | ⟨j, _, ha⟩ <;> omega

theorem satList_length_verts {l : List (CNF ℕ)} (hne : l ≠ []) :
    (satListToMaxMinVC l).graph.vertices.length =
      4 * (l.headD []).numVars + 4 * (pow2CeilPair l.length).2 + (satListClauses l).length := by
  have hemp : l.isEmpty = false := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  simp only [satListToMaxMinVC, hemp, Bool.false_eq_true, ↓reduceIte, List.length_append,
    List.length_map, List.length_range]
  have hlen4 : ∀ (k : ℕ) (f : ℕ → List ℕ), (∀ i, (f i).length = 4) →
      ((List.range k).flatMap f).length = 4 * k := by
    intro k f hf
    rw [List.length_flatMap]
    simp [hf, Nat.mul_comm]
  rw [hlen4 _ _ (fun _ => rfl), hlen4 _ _ (fun _ => rfl)]

/-- Vertex cover bound for `satListToMaxMinVC`:
`vc(G) ≤ 2 * n + 2 * b ≤ 2 * (L + Nat.log 2 |l|) + 2`. -/
theorem satListToMaxMinVC_vc_le {l : List (CNF ℕ)} (hne : l ≠ []) {L : ℕ}
    (hL : ∀ φ ∈ l, (encCNF φ).length ≤ L) :
    (satListToMaxMinVC l).graph.vertexCoverNum ≤ 2 * (L + Nat.log 2 l.length) + 2 := by
  have hemp : l.isEmpty = false := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  have ht : 1 ≤ l.length := List.length_pos_of_ne_nil hne
  have hpb := pow2CeilPair_spec ht
  set n := (l.headD []).numVars
  set b := (pow2CeilPair l.length).2
  have hn_le : n ≤ L := by
    cases hl : l with
    | nil => exact (hne hl).elim
    | cons φ rest =>
      have hφ_mem : φ ∈ l := hl ▸ List.mem_cons_self
      have h1 : φ.numVars ≤ φ.vars.length := List.toFinset_card_le _
      have h2 := SAT.length_vars_le φ
      have h3 := hL φ hφ_mem
      have hhd : l.headD [] = φ := by simp [hl]
      change (l.headD []).numVars ≤ L
      rw [hhd]
      omega
  let K : Finset ℕ :=
    ((Finset.range n).biUnion fun i => {9 * i, 9 * i + 1}) ∪
    ((Finset.range b).biUnion fun j => {9 * j + 4, 9 * j + 5})
  have hKV : ∀ w ∈ K, w ∈ (satListToMaxMinVC l).graph.vertices := by
    intro w hw
    rw [satList_mem_verts_iff hne]
    rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨i, hi, hw'⟩ := Finset.mem_biUnion.mp h1
      rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact Or.inl ⟨i, Finset.mem_range.mp hi, Or.inl rfl⟩
      · exact Or.inl ⟨i, Finset.mem_range.mp hi,
          Or.inr (Or.inl (Finset.mem_singleton.mp hw''))⟩
    · obtain ⟨j, hj, hw'⟩ := Finset.mem_biUnion.mp h2
      rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact Or.inr (Or.inl ⟨j, Finset.mem_range.mp hj, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨j, Finset.mem_range.mp hj,
          Or.inr (Or.inl (Finset.mem_singleton.mp hw''))⟩)
  have hKcov : ∀ u ∈ (satListToMaxMinVC l).graph.vertices,
      ∀ v ∈ (satListToMaxMinVC l).graph.vertices,
      (satListToMaxMinVC l).graph.toSimpleGraph.Adj u v → u ∈ K ∨ v ∈ K := by
    intro u hu v hv huv
    have hdir : ∀ a b', a ∈ (satListToMaxMinVC l).graph.vertices →
        b' ∈ (satListToMaxMinVC l).graph.vertices →
        (a, b') ∈ (satListToMaxMinVC l).graph.edges → a ∈ K ∨ b' ∈ K := by
      intro a b' ha hb' hab
      simp only [satListToMaxMinVC, hemp, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.mem_map] at hab
      rcases hab with (⟨i, hi, h⟩ | ⟨j, hj, h⟩) | ⟨entry, _, hcl⟩
      · have hK0 : 9 * i ∈ K := Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩)
        have hK1 : 9 * i + 1 ∈ K := Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hK0
        · exact Or.inr hK0
        · exact Or.inr hK1
        · exact Or.inr hK0
        · exact Or.inr hK1
      · have hK4 : 9 * j + 4 ∈ K := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, by simp⟩)
        have hK5 : 9 * j + 5 ∈ K := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, by simp⟩)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hK4
        · exact Or.inr hK4
        · exact Or.inr hK5
        · exact Or.inr hK4
        · exact Or.inr hK5
      · rcases hcl with ⟨j, hj, hbit⟩ | ⟨lit, _, hlit⟩
        · right
          split_ifs at hbit <;>
            (obtain ⟨_, rfl⟩ := hbit
             exact Finset.mem_union_right _
               (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, by simp⟩))
        · right
          have hb_class := (satList_mem_verts_iff hne b').mp hb'
          set φe := if entry.1.1 < l.length then l.getD entry.1.1 [] else l.getD 0 []
          cases hpol : lit.2 <;>
            (simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hlit
             obtain ⟨_, rfl⟩ := hlit
             rcases hb_class with ⟨i, hi, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> try omega
             have hi_eq : i = φe.distinctVars.idxOf lit.1 := by omega
             exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
               ⟨i, Finset.mem_range.mpr hi, by simp [hi_eq]⟩))
    rcases huv.2 with h | h
    · exact hdir u v hu hv h
    · exact (hdir v u hv hu h).symm
  have hmem : (⟨(satListToMaxMinVC l).graph, K.card⟩ : VertexCoverInstance) ∈ VertexCover :=
    mem_VertexCover_iff.mpr ⟨K, hKV, hKcov, rfl⟩
  have hvc_le := Graph.vertexCoverNum_le_of_mem_VertexCover hmem
  have hKcard : K.card ≤ 2 * n + 2 * b := by
    have h1 : ((Finset.range n).biUnion fun i => ({9 * i, 9 * i + 1} : Finset ℕ)).card ≤
        2 * n := by
      calc _ ≤ ∑ i ∈ Finset.range n, ({9 * i, 9 * i + 1} : Finset ℕ).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range n, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * n := by simp [Nat.mul_comm]
    have h2 : ((Finset.range b).biUnion fun j => ({9 * j + 4, 9 * j + 5} : Finset ℕ)).card ≤
        2 * b := by
      calc _ ≤ ∑ j ∈ Finset.range b, ({9 * j + 4, 9 * j + 5} : Finset ℕ).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range b, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * b := by simp [Nat.mul_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hblog := hpb.2.2.2
  omega

/-! ### Polynomial-time computability of `satListToMaxMinVC` -/

private theorem computableInPolyTime_pow2CeilPair :
    ComputableInPolyTime pow2CeilPair encUnary (encPair encUnary encUnary) := by
  unfold pow2CeilPair
  let encQ := encPair (encPair encUnary (encPair encUnary encUnary)) encUnary
  have ht := (fst encUnary (encPair encUnary encUnary)).comp (fst (encPair encUnary _) encUnary)
  have hst := (snd encUnary (encPair encUnary encUnary)).comp (fst (encPair encUnary _) encUnary)
  have hs1 := (fst encUnary encUnary).comp hst
  have hs2 := (snd encUnary encUnary).comp hst
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × ℕ)) × ℕ =>
        if q.1.2.1 < q.1.1 then (2 * q.1.2.1, q.1.2.2 + 1) else q.1.2)
      encQ (encPair encUnary encUnary) :=
    (ite' (unary_lt.comp (hs1.prod ht))
      ((unary_mul.comp ((const 2).prod hs1)).prod
        (unary_add.comp (hs2.prod (const 1)))) hst).of_enc_eq fun q =>
      congrArg (encPair encUnary encUnary) (by simp)
  have hB : PolyBounded (fun t : ℕ => (encUnary t).length) (fun t => 6 * t + 6) := by
    have ht : PolyBounded (fun t : ℕ => (encUnary t).length) (fun t => t) := by
      simpa [encUnary_apply] using (PolyBounded.self (size := fun t : ℕ => (encUnary t).length))
    growth_poly
  refine foldlWith (encIn := encUnary) (encA := encUnary) (encB := encPair encUnary encUnary)
    (encL := encList encUnary) (encP := encUnary)
    (par := fun t => t) (list := List.range) (init := fun _ => (1, 0))
    (step := fun t st _ => if st.1 < t then (2 * st.1, st.2 + 1) else st)
    (B := fun t => 6 * t + 6) id' range (const (1, 0)) hstep hB fun t k hk => ?_
  rw [List.length_range] at hk
  have hinv := pow2CeilPair_step_inv t k
  rw [length_encPair]
  simp only [encUnary_apply, List.length_replicate]
  by_cases ht0 : t = 0
  · subst ht0
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · have hlt := hinv.2.2.1 (Nat.pos_of_ne_zero ht0)
    have hb := hinv.2.1
    omega

private theorem computableInPolyTime_satListClauses :
    ComputableInPolyTime satListClauses (encList encCNF)
      (encList (encPair encUnary (encList (encPair encNat encBool)))) := by
  let encL := encList encCNF
  let encCl := encList (encPair encNat encBool)
  have ht : ComputableInPolyTime (fun l : List (CNF ℕ) => l.length) encL encUnary :=
    length_list encCNF
  have hN : ComputableInPolyTime (fun l : List (CNF ℕ) => (pow2CeilPair l.length).1)
      encL encUnary := (fst encUnary encUnary).comp (computableInPolyTime_pow2CeilPair.comp ht)
  have hpick : ComputableInPolyTime
      (fun p : List (CNF ℕ) × ℕ => if p.2 < p.1.length then p.1.getD p.2 [] else p.1.getD 0 [])
      (encPair encL encUnary) encCNF := by
    have hcond : ComputableInPolyTime (fun p : List (CNF ℕ) × ℕ => decide (p.2 < p.1.length))
        (encPair encL encUnary) encBool :=
      unary_lt.comp ((snd encL encUnary).prod (ht.comp (fst encL encUnary)))
    exact (ite' hcond (listGetD (encA := encCNF) [])
      ((listGetD (encA := encCNF) []).comp ((fst encL encUnary).prod (const 0)))).of_enc_eq fun p =>
      congrArg encCNF (by simp)
  unfold satListClauses
  refine flatMapWithInput (range.comp hN) ?_
  exact mapWithInput hpick
    (((snd encL encUnary).comp (fst (encPair encL encUnary) encCl)).prod
      (snd (encPair encL encUnary) encCl))

/-- `satListToMaxMinVC` is computable in polynomial time. -/
theorem computableInPolyTime_satListToMaxMinVC :
    ComputableInPolyTime satListToMaxMinVC (encList encCNF) encMaxMinVC := by
  let encL := encList encCNF
  let encCl := encList (encPair encNat encBool)
  have ht : ComputableInPolyTime (fun l : List (CNF ℕ) => l.length) encL encUnary :=
    length_list encCNF
  have hhd : ComputableInPolyTime (fun l : List (CNF ℕ) => l.headD []) encL encCNF := by
    have heq : (fun l : List (CNF ℕ) => l.headD []) = fun l => l.getD 0 [] := by
      funext l; cases l <;> rfl
    rw [heq]
    exact (listGetD (encA := encCNF) []).comp (id'.prod (const 0))
  have hn : ComputableInPolyTime (fun l : List (CNF ℕ) => (l.headD []).numVars) encL encUnary :=
    SAT.computableInPolyTime_numVars.comp hhd
  have hb : ComputableInPolyTime (fun l : List (CNF ℕ) => (pow2CeilPair l.length).2)
      encL encUnary := (snd encUnary encUnary).comp (computableInPolyTime_pow2CeilPair.comp ht)
  have hpick : ComputableInPolyTime
      (fun p : List (CNF ℕ) × ℕ => if p.2 < p.1.length then p.1.getD p.2 [] else p.1.getD 0 [])
      (encPair encL encUnary) encCNF := by
    have hcond : ComputableInPolyTime (fun p : List (CNF ℕ) × ℕ => decide (p.2 < p.1.length))
        (encPair encL encUnary) encBool :=
      unary_lt.comp ((snd encL encUnary).prod (ht.comp (fst encL encUnary)))
    exact (ite' hcond (listGetD (encA := encCNF) [])
      ((listGetD (encA := encCNF) []).comp ((fst encL encUnary).prod (const 0)))).of_enc_eq fun p =>
      congrArg encCNF (by simp)
  have hclList := computableInPolyTime_satListClauses
  have hm : ComputableInPolyTime (fun l : List (CNF ℕ) => (satListClauses l).length)
      encL encUnary := (length_list (encPair encUnary encCl)).comp hclList
  have h9i : ∀ c : ℕ, ComputableInPolyTime (fun i : ℕ => 9 * i + c) encUnary encNat :=
    fun c => unary_to_binary.comp
      (unary_add.comp ((unary_mul.comp ((const 9).prod id')).prod (const c)))
  have h9i0 : ComputableInPolyTime (fun i : ℕ => 9 * i) encUnary encNat :=
    unary_to_binary.comp (unary_mul.comp ((const 9).prod id'))
  have hv1 : ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        (List.range (l.headD []).numVars).flatMap
          fun i => [9 * i, 9 * i + 1, 9 * i + 2, 9 * i + 3])
      encL (encList encNat) := by
    refine flatMapWithInput (range.comp hn) ?_
    have s := snd encL encUnary
    exact cons' (h9i0.comp s) (cons' ((h9i 1).comp s)
      (cons' ((h9i 2).comp s) (cons' ((h9i 3).comp s) (const []))))
  have hv2 : ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        (List.range (pow2CeilPair l.length).2).flatMap
          fun j => [9 * j + 4, 9 * j + 5, 9 * j + 6, 9 * j + 7])
      encL (encList encNat) := by
    refine flatMapWithInput (range.comp hb) ?_
    have s := snd encL encUnary
    exact cons' ((h9i 4).comp s) (cons' ((h9i 5).comp s)
      (cons' ((h9i 6).comp s) (cons' ((h9i 7).comp s) (const []))))
  have hv3 : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range (satListClauses l).length).map fun idx => 9 * idx + 8)
      encL (encList encNat) :=
    mapWithInput (range.comp hm) ((h9i 8).comp (snd encL encUnary))
  have hverts := listAppend' (listAppend' hv1 hv2) hv3
  have he1 : ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        (List.range (l.headD []).numVars).flatMap fun i =>
          [(9 * i, 9 * i + 1), (9 * i + 2, 9 * i), (9 * i + 2, 9 * i + 1),
            (9 * i + 3, 9 * i), (9 * i + 3, 9 * i + 1)])
      encL (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hn) ?_
    have s := snd encL encUnary
    have a0 := h9i0.comp s; have a1 := (h9i 1).comp s
    have a2 := (h9i 2).comp s; have a3 := (h9i 3).comp s
    exact cons' (a0.prod a1) (cons' (a2.prod a0) (cons' (a2.prod a1)
      (cons' (a3.prod a0) (cons' (a3.prod a1) (const [])))))
  have he2 : ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        (List.range (pow2CeilPair l.length).2).flatMap fun j =>
          [(9 * j + 4, 9 * j + 5), (9 * j + 6, 9 * j + 4), (9 * j + 6, 9 * j + 5),
            (9 * j + 7, 9 * j + 4), (9 * j + 7, 9 * j + 5)])
      encL (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hb) ?_
    have s := snd encL encUnary
    have a4 := (h9i 4).comp s; have a5 := (h9i 5).comp s
    have a6 := (h9i 6).comp s; have a7 := (h9i 7).comp s
    exact cons' (a4.prod a5) (cons' (a6.prod a4) (cons' (a6.prod a5)
      (cons' (a7.prod a4) (cons' (a7.prod a5) (const [])))))
  have he3 : ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        (satListClauses l).zipIdx.flatMap fun entry =>
          let r := entry.1.1
          let cl := entry.1.2
          let u := 9 * entry.2 + 8
          let φ := if r < l.length then l.getD r [] else l.getD 0 []
          ((List.range (pow2CeilPair l.length).2).map fun j =>
            if (encNat r).getD j false then (u, 9 * j + 4) else (u, 9 * j + 5)) ++
          (cl.map fun lit =>
            let vIdx := φ.distinctVars.idxOf lit.1
            if lit.2 then (u, 9 * vIdx) else (u, 9 * vIdx + 1)))
      encL (encList (encPair encNat encNat)) := by
    let encEntry := encPair (encPair encUnary encCl) encUnary
    have hzip : ComputableInPolyTime (fun l : List (CNF ℕ) => (satListClauses l).zipIdx)
        encL (encList encEntry) := (zipIdx (encPair encUnary encCl)).comp hclList
    refine flatMapWithInput hzip ?_
    let encLE := encPair encL encEntry
    have hl' : ComputableInPolyTime (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) => p.1)
        encLE encL := fst encL encEntry
    have hr' : ComputableInPolyTime
        (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) => p.2.1.1) encLE encUnary :=
      (fst encUnary encCl).comp ((fst _ _).comp (snd encL encEntry))
    have hcl' : ComputableInPolyTime
        (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) => p.2.1.2) encLE encCl :=
      (snd encUnary encCl).comp ((fst _ _).comp (snd encL encEntry))
    have hidx' : ComputableInPolyTime
        (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) => p.2.2) encLE encUnary :=
      (snd (encPair encUnary encCl) encUnary).comp (snd encL encEntry)
    have hu' : ComputableInPolyTime
        (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) => 9 * p.2.2 + 8) encLE encNat :=
      (h9i 8).comp hidx'
    have hbEdges : ComputableInPolyTime
        (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) =>
          (List.range (pow2CeilPair p.1.length).2).map fun j =>
            if (encNat p.2.1.1).getD j false then (9 * p.2.2 + 8, 9 * j + 4)
            else (9 * p.2.2 + 8, 9 * j + 5))
        encLE (encList (encPair encNat encNat)) := by
      refine mapWithInput (range.comp (hb.comp hl')) ?_
      have hbits : ComputableInPolyTime
          (fun q : (List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ)) × ℕ =>
            (encNat q.1.2.1.1).getD q.2 false)
          (encPair encLE encUnary) encBool :=
        bitsGetDWithInput
          ((of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp
            (unary_to_binary.comp (hr'.comp (fst encLE encUnary))))
          (snd encLE encUnary) false
      exact ite' hbits ((hu'.comp (fst encLE encUnary)).prod ((h9i 4).comp (snd encLE encUnary)))
        ((hu'.comp (fst encLE encUnary)).prod ((h9i 5).comp (snd encLE encUnary)))
    have hlEdges : ComputableInPolyTime
        (fun p : List (CNF ℕ) × ((ℕ × Clause ℕ) × ℕ) =>
          p.2.1.2.map fun lit =>
            let φ := if p.2.1.1 < p.1.length then p.1.getD p.2.1.1 [] else p.1.getD 0 []
            let vIdx := φ.distinctVars.idxOf lit.1
            if lit.2 then (9 * p.2.2 + 8, 9 * vIdx) else (9 * p.2.2 + 8, 9 * vIdx + 1))
        encLE (encList (encPair encNat encNat)) := by
      refine mapWithInput hcl' ?_
      have hdv_q := SAT.computableInPolyTime_distinctVars.comp
        (hpick.comp ((hl'.prod hr').comp (fst encLE (encPair encNat encBool))))
      have hvIdx := idxOfWithInput hdv_q
        ((fst encNat encBool).comp (snd encLE (encPair encNat encBool)))
      have hu_q := hu'.comp (fst encLE (encPair encNat encBool))
      have hpol := (snd encNat encBool).comp (snd encLE (encPair encNat encBool))
      exact ite' hpol (hu_q.prod (h9i0.comp hvIdx)) (hu_q.prod ((h9i 1).comp hvIdx))
    exact listAppend' hbEdges hlEdges
  have hedges := listAppend' (listAppend' he1 he2) he3
  have hk := unary_to_binary.comp (unary_add.comp
    ((unary_add.comp ((unary_mul.comp ((const 3).prod hn)).prod
      (unary_mul.comp ((const 3).prod hb)))).prod hm))
  have hnonempty := encMaxMinVC_mk_polyTime (encGraph_mk_polyTime hverts hedges) hk
  exact (ite' (listIsEmpty' encCNF) (const { graph := { vertices := [], edges := [] }, k := 1 })
    hnonempty).of_enc_eq fun l => congrArg encMaxMinVC (by unfold satListToMaxMinVC; rfl)

end Papers.arxiv_2208_01953
