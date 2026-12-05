module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.TransitionNormalization
public import Papers.arxiv_2203_09918.LayerExamples

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Input, Table 2, and Deflection Transition Examples

Formalizes Section 2.3 routing/probability examples and Table 2 of `arXiv:2203.09918`
(`main.tex`, lines 396–434 and 492–573) under standard Lean axioms:
- `Example Pin K(d,10)` (396–402), `Example ex-K(d,4)` & `Table 2` (404–434),
  `Example def-Kautz` (492–527), and `Example eq:nec` (529–573).
- Source discrepancies: line 565 writes `P_t(1,3|v)` for `P_t(2,3|v)`; line 567 writes
  `q^{(1,2)} = (d-1) = (d^2-1)` for `(d-1)/(d^2-1)` and `p^{(5,2)}` for `q^{(5,2)}`; lines 537,
  560, 571 use the complement relation from line 471 (see `TransitionNormalization.lean`).
-/

public section
namespace Papers.arxiv_2203_09918
open Finset

/-- Conditional input probability that a uniform vertex in `V \ {v}` has distance `i` from `v`. -/
noncomputable def condInputProb (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) : ℝ :=
  (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
    (Set.univ \ {v} : Set (NetworkVertex kind α D))
    ((networkDigraph kind α D).distLayer v i)).toReal
lemma condInputProb_def (kind : NetworkKind) {α : Type*} (D : ℕ) :
    condInputProb kind (α := α) D = fun v i ↦ (@ProbabilityTheory.uniformOn
      (NetworkVertex kind α D) ⊤ (Set.univ \ {v} : Set (NetworkVertex kind α D))
      ((networkDigraph kind α D).distLayer v i)).toReal := by rfl
@[simp, grind =] lemma condInputProb_apply (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) : condInputProb kind D v i =
    (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
      (Set.univ \ {v} : Set (NetworkVertex kind α D))
      ((networkDigraph kind α D).distLayer v i)).toReal := by rfl

/-- Vertex `v = α β γ α β γ α β γ α β γ` in `K(d, 12)` for pairwise distinct `a, b, c`. -/
def exampleK12Vertex {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    NetworkVertex .kautz α 12 :=
  NetworkVertex.mkKautz [a, b, c, a, b, c, a, b, c, a, b, c] rfl (by simp [hab, hac.symm, hbc])
lemma exampleK12Vertex_def {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    exampleK12Vertex hab hac hbc = NetworkVertex.mkKautz [a, b, c, a, b, c, a, b, c, a, b, c] rfl
      (by simp [hab, hac.symm, hbc]) := by rfl
@[simp, grind =] lemma seq_exampleK12Vertex {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (exampleK12Vertex hab hac hbc).seq = [a, b, c, a, b, c, a, b, c, a, b, c] := by rfl
/-- Unique out-neighbor `w = β γ α β γ α β γ α β γ α ∈ S_1(v)` with `S_4(v) ∩ S_6(w) ≠ ∅`. -/
def exampleK12Neighbor {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    NetworkVertex .kautz α 12 :=
  NetworkVertex.mkKautz [b, c, a, b, c, a, b, c, a, b, c, a] rfl (by simp [hab, hac.symm, hbc])
lemma exampleK12Neighbor_def {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    exampleK12Neighbor hab hac hbc = NetworkVertex.mkKautz [b, c, a, b, c, a, b, c, a, b, c, a]
      rfl (by simp [hab, hac.symm, hbc]) := by rfl
@[simp, grind =] lemma seq_exampleK12Neighbor {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (exampleK12Neighbor hab hac hbc).seq = [b, c, a, b, c, a, b, c, a, b, c, a] := by rfl

/-- Exact class counts `n_2 = 1`, `n_3 = 3`, `n_4 = 1`, and `l = 5` in `K(d, 4)`. -/
theorem kautz4_classCounts : classCount .kautz 4 2 = 1 ∧ classCount .kautz 4 3 = 3 ∧
    classCount .kautz 4 4 = 1 ∧ totalClassCount .kautz 4 = 5 :=
  ⟨classCount_kautz_two (by omega), by simpa using classCount_kautz_three (D := 4) (by omega),
    by simpa using classCount_kautz_four (D := 4) (by omega),
    (card_vertexClassesFinset_eq_totalClassCount .kautz (α := Fin 4) (D := 4)
      (by decide)).symm.trans
      (vertexClassesFinset_kautz_four (α := Fin 4) (d := 3) (by omega) (by decide)).2.2.2⟩

private lemma and_of_imp {A B : Prop} (hA : A) (hB : A → B) : A ∧ B := ⟨hA, hB hA⟩
private lemma fin5_cases (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> decide
private lemma kautz_adj_ne {α : Type*} {D : ℕ} (v : NetworkVertex .kautz α D) {k : ℕ}
    (hk : k + 1 < D) :
    v.seq[k]'(by rw [v.length_seq]; omega) ≠ v.seq[k + 1]'(by rw [v.length_seq]; omega) :=
  List.isChain_iff_getElem.mp v.isChain_seq_of_kautz k (by rw [v.length_seq]; exact hk)
private lemma kautz4_seq_eq {α : Type*} (v : NetworkVertex .kautz α 4) :
    v.seq = [v.seq[0]'(by simp), v.seq[1]'(by simp), v.seq[2]'(by simp), v.seq[3]'(by simp)] := by
  apply List.ext_getElem (by simp); intro k hk _
  rw [v.length_seq] at hk; interval_cases k <;> rfl
private lemma mem_walkLayer_iff_take {kind : NetworkKind} {α : Type*} {D i : ℕ} (hD : 1 ≤ D)
    (hi : i < D) (v u : NetworkVertex kind α D) :
    u ∈ walkLayer kind D v i ↔ u.seq.take (D - i) = v.seq.drop i := by
  rw [mem_walkLayer_iff_of_le hD hi.le]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, fun _ hD' ↦ absurd hD' hi.ne⟩⟩
private lemma distLayer_eq_sdiff_of_inter {kind : NetworkKind} {α : Type*} {D i : ℕ}
    (v : NetworkVertex kind α D) {S : Set (NetworkVertex kind α D)}
    (h1 : ∀ k < i, ∀ u ∈ walkLayer kind D v k, u ∈ walkLayer kind D v i → u ∈ S)
    (h2 : ∀ u ∈ S, ∃ k < i, u ∈ walkLayer kind D v k) :
    (networkDigraph kind α D).distLayer v i = walkLayer kind D v i \ S := by
  rw [distLayer_eq_walkLayer_sdiff]; ext u; simp only [Set.mem_sdiff, Set.mem_iUnion, mem_range]
  exact and_congr_right fun hui ↦ not_congr
    ⟨fun ⟨k, hk, huk⟩ ↦ h1 k hk u huk hui, fun huS ↦ let ⟨k, hk, huk⟩ := h2 u huS; ⟨k, hk, huk⟩⟩
private lemma kautz_distLayer_one_eq_walkLayer {α : Type*} {D : ℕ} (hD : 2 ≤ D)
    (v : NetworkVertex .kautz α D) :
    (networkDigraph .kautz α D).distLayer v 1 = walkLayer .kautz D v 1 := by
  rw [distLayer_eq_walkLayer_sdiff]; ext u
  simp only [Set.mem_sdiff, Set.mem_iUnion, mem_range, Nat.lt_one_iff, and_iff_left_iff_imp]
  rintro hu1 ⟨k, rfl, huk⟩; rw [walkLayer_zero, Set.mem_singleton_iff] at huk; subst huk
  rw [mem_walkLayer_iff_take (by omega) (by omega)] at hu1
  have h0 := congrArg (fun l : List α ↦ l[0]?) hu1
  rw [List.getElem?_eq_getElem (by simp [u.length_seq]; omega), List.getElem_take,
    List.getElem?_eq_getElem (by simp [u.length_seq]; omega), List.getElem_drop] at h0
  exact kautz_adj_ne u (by omega : 0 + 1 < D) (Option.some.inj h0)
private lemma kautz4_distLayer_two_eq_sdiff {α : Type*} (v : NetworkVertex .kautz α 4) :
    (networkDigraph .kautz α 4).distLayer v 2 = walkLayer .kautz 4 v 2 \ {v} := by
  rw [distLayer_eq_walkLayer_sdiff]; ext z
  simp only [Set.mem_sdiff, Set.mem_iUnion, mem_range, Set.mem_singleton_iff]
  refine and_congr_right fun hzv2 ↦ not_congr ⟨?_, fun hzv ↦ ⟨0, by omega, by simp [hzv]⟩⟩
  rintro ⟨k, hk, hzk⟩; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simpa [walkLayer_zero] using hzk
  · rw [mem_walkLayer_iff_take (by omega) (by omega)] at hzv2 hzk
    have hg2 := congrArg (fun l : List α ↦ l[0]?) hzv2
    have hg1 := congrArg (fun l : List α ↦ l[0]?) hzk
    rw [List.getElem?_eq_getElem (by simp [z.length_seq]), List.getElem_take,
      List.getElem?_eq_getElem (by simp [v.length_seq]), List.getElem_drop] at hg2 hg1
    exact False.elim (kautz_adj_ne v (by omega : 1 + 1 < 4)
      ((Option.some.inj hg1).symm.trans (Option.some.inj hg2)))
private lemma transIndK_eq_zero_of_notMem {kind : NetworkKind} {α : Type*} {D : ℕ}
    {v w : NetworkVertex kind α D} {i j : ℕ} (h : w ∉ interDistNeighbors kind D v i j) :
    transIndK kind D v w i j = 0 :=
  (transIndK_mem_zero_one v w i j).resolve_right fun h1 ↦ h (transIndK_eq_one_iff.mp h1)
private lemma kautz_real_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ≠ 0 ∧ ((d : ℝ) + 1) ≠ 0 ∧ ((d : ℝ) - 1) ≠ 0 ∧
      ((d : ℝ) ^ 2 - 1) ≠ 0 ∧ ((d : ℝ) ^ 4 + d ^ 3 - 1) ≠ 0 := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4) ▸
    pow_le_pow_left₀ (by norm_num) hd_real 4
  have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  exact ⟨by linarith, by linarith, by linarith, by nlinarith, by linarith⟩

section FiniteAlphabet
variable {kind : NetworkKind} {α : Type*} [Fintype α] {d : ℕ}

private lemma hd_of_kautz_ne₃ (hcard : Fintype.card α = alphabetCard .kautz d) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 2 ≤ d := by
  classical
  have h : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have h3 : 3 ≤ Fintype.card α := h ▸ card_le_univ _; rw [hcard, alphabetCard_kautz] at h3; omega
private lemma walkLayer_subset_iff_drop_take {D : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) (v v' : NetworkVertex kind α D)
    {k i : ℕ} (hk : k ≤ i) (hi : i < D) : walkLayer kind D v k ⊆ walkLayer kind D v' i ↔
      (v.seq.drop k).take (D - i) = v'.seq.drop i := by
  rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v' hk hi,
    v.subseq_prefix_overlap hk hi.le, v'.subseq_succ_tail]
private lemma walkLayer_inter_eq_empty_iff_not_subset {D : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) (v v' : NetworkVertex kind α D)
    {k i : ℕ} (hk : k ≤ i) (hi : i < D) : walkLayer kind D v k ∩ walkLayer kind D v' i = ∅ ↔
      ¬ (walkLayer kind D v k ⊆ walkLayer kind D v' i) := by
  rw [← Set.not_nonempty_iff_eq_empty,
    walkLayer_inter_nonempty_iff_subset_of_lt hd hcard hD v v' hk hi]
private lemma nonempty_distLayer_inter_of_card_pos [DecidableEq α] {D i j : ℕ}
    {v w : NetworkVertex kind α D}
    (hpos : 0 < (distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card) :
    ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty := let ⟨z, hz⟩ := card_pos.mp hpos
  ⟨z, mem_distLayerFinset.mp (mem_inter.mp hz).1, mem_distLayerFinset.mp (mem_inter.mp hz).2⟩
private lemma transFracQ_eq_card_ratio_of_nonempty [DecidableEq α] {D : ℕ}
    (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjD : j ≤ D)
    (hne_pred : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w (i - 1)).Nonempty)
    (hne_j : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty) : transFracQ kind d D v w i =
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) := by
  have hkap : transIndKappa kind D v w i = 1 := transIndKappa_eq_one_iff.mpr hne_pred
  have hden := congrArg (Nat.cast : ℕ → ℝ)
    (card_distLayerFinset_add_sum hcard hD v (hij.trans hjD))
  have hnum := congrArg (Nat.cast : ℕ → ℝ)
    (distLayer_inter_card_cas1 hd hcard hD hw hi1 hij hjD hne_pred hne_j).2.2.1.1
  push_cast at hden hnum; rw [transFracQ_def, hkap, Nat.cast_one, one_mul]; congr 1 <;> linarith
private lemma sum_univ_kautz4_of_classVal (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (f : NetworkVertex .kautz α 4 → ℝ)
    (g : Fin 5 → ℝ) (hg : ∀ {r : Fin 5} {v : NetworkVertex .kautz α 4},
      v ∈ kautz4ClassFinset α r → f v = g r) : ∑ v : NetworkVertex .kautz α 4, f v =
      ((d : ℝ) + 1) * d * g 0 + ((d : ℝ) + 1) * d * (d - 1) * (g 1 + g 2 + g 3) +
        ((d : ℝ) + 1) * d * (d - 1) * (d - 2) * g 4 := by
  classical
  have hcls (r : Fin 5) : (∑ v ∈ kautz4ClassFinset α r, f v) =
      ((kautz4ClassFinset α r).card : ℝ) * g r := by
    rw [sum_congr rfl fun v hv ↦ hg hv, sum_const, nsmul_eq_mul]
  rw [← biUnion_kautz4ClassFinset (α := α), sum_biUnion pairwiseDisjoint_kautz4ClassFinset,
    sum_congr rfl fun r _ ↦ hcls r, Fin.sum_univ_five, card_kautz4ClassFinset_zero hd hcard,
    card_kautz4ClassFinset_one hd hcard, card_kautz4ClassFinset_two hd hcard,
    card_kautz4ClassFinset_three hd hcard, card_kautz4ClassFinset_four hd hcard]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd]; ring
private lemma card_kautz4_real (hcard : Fintype.card α = alphabetCard .kautz d) :
    (Fintype.card (NetworkVertex .kautz α 4) : ℝ) = ((d : ℝ) + 1) * d ^ 3 := by
  rw [card_networkVertex .kautz (by omega) hcard, vertexCount_kautz]; push_cast; ring

/-! ### Conditional Input Probability in `K(d, 10)` -/

/-- For `1 ≤ i` and `1 ≤ |V|`, `condInputProb` equals `|S_i^⋆(v)| / (|V| - 1)`. -/
theorem condInputProb_eq_card_div {D i : ℕ} (hV : 1 ≤ Fintype.card (NetworkVertex kind α D))
    (hi : 1 ≤ i) (v : NetworkVertex kind α D) :
    condInputProb kind D v i = ((distLayerFinset kind D v i).card : ℝ) /
      ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1) := by
  classical
  let m : MeasurableSpace (NetworkVertex kind α D) := ⊤
  have herase : ((univ.erase v : Finset (NetworkVertex kind α D)) :
      Set (NetworkVertex kind α D)) = Set.univ \ {v} := by ext u; simp
  have hinter : univ.erase v ∩ distLayerFinset kind D v i = distLayerFinset kind D v i :=
    inter_eq_right.mpr fun u hu ↦ mem_erase.mpr ⟨fun huv ↦ by
      rw [mem_distLayerFinset,
        (isStronglyConnected_networkDigraph kind α D).mem_distLayer_iff_dist,
        huv, Digraph.dist_self] at hu; omega, mem_univ _⟩
  rw [condInputProb_apply, ← herase, ← coe_distLayerFinset v i,
    @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m
      (univ.erase v) (distLayerFinset kind D v i) trivial trivial,
    hinter, card_erase_of_mem (mem_univ v), card_univ, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hV, Nat.cast_one]
/-- Conditional input probability at distance `8` in `K(d, 10)` on the class of
`v = α β γ α β γ α β α β`. -/
theorem condInputProb_exampleK10Vertex_eight (hcard : Fintype.card α = alphabetCard .kautz d)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let v := exampleK10Vertex hab hac hbc
    Fintype.card (NetworkVertex .kautz α 10) = d ^ 10 + d ^ 9 ∧ condInputProb .kautz 10 v 8 =
      ((d : ℝ) ^ 8 - d ^ 6 - d ^ 3 - 1) / ((d : ℝ) ^ 10 + d ^ 9 - 1) ∧
      ∀ v' ∈ vertexClass .kautz 10 v,
        condInputProb .kautz 10 v' 8 = ((distLayerFinset .kautz 10 v' 8).card : ℝ) /
            ((Fintype.card (NetworkVertex .kautz α 10) : ℝ) - 1) ∧
          ((distLayerFinset .kautz 10 v' 8).card : ℝ) /
            ((Fintype.card (NetworkVertex .kautz α 10) : ℝ) - 1) =
            ((d : ℝ) ^ 8 - d ^ 6 - d ^ 3 - 1) / ((d : ℝ) ^ 10 + d ^ 9 - 1) := by
  dsimp only; have hd := hd_of_kautz_ne₃ hcard hab hac hbc
  have hV : Fintype.card (NetworkVertex .kautz α 10) = d ^ 10 + d ^ 9 :=
    card_networkVertex .kautz (by omega) hcard
  have hV1 : 1 ≤ Fintype.card (NetworkVertex .kautz α 10) :=
    hV ▸ Nat.add_pos_left (pow_pos (by omega) 10) _
  have hc := congrArg (Nat.cast : ℕ → ℝ)
    (distLayer_exampleK10Vertex_eight hcard hab hac hbc).2.2.2.2.2.2.1
  have hnum_v : ((distLayerFinset .kautz 10 (exampleK10Vertex hab hac hbc) 8).card : ℝ) =
      (d : ℝ) ^ 8 - d ^ 6 - d ^ 3 - 1 := by push_cast at hc; linarith
  refine ⟨hV, ?_, fun v' hv' ↦ ?_⟩
  · rw [condInputProb_eq_card_div hV1 (by omega), hnum_v, hV]; push_cast; rfl
  · obtain ⟨σ, rfl⟩ := mem_vertexClass.mp hv'
    refine ⟨condInputProb_eq_card_div hV1 (by omega) _, ?_⟩
    rw [card_distLayerFinset_mapEquiv, hnum_v, hV]; push_cast; rfl

/-! ### Class Cardinalities and Complete Input-Probability Table in `K(d, 4)` -/

/-- Exact cardinalities of all five pattern classes `V_1 .. V_5` in `K(d, 4)` (`2 ≤ d`). -/
theorem kautz4_classCards (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    (kautz4ClassFinset α 0).card = (d + 1) * d ∧
      (kautz4ClassFinset α 1).card = (d + 1) * d * (d - 1) ∧
      (kautz4ClassFinset α 2).card = (d + 1) * d * (d - 1) ∧
      (kautz4ClassFinset α 3).card = (d + 1) * d * (d - 1) ∧
      (kautz4ClassFinset α 4).card = (d + 1) * d * (d - 1) * (d - 2) :=
  ⟨card_kautz4ClassFinset_zero hd hcard, card_kautz4ClassFinset_one hd hcard,
    card_kautz4ClassFinset_two hd hcard, card_kautz4ClassFinset_three hd hcard,
    card_kautz4ClassFinset_four hd hcard⟩
private lemma inputProb_kautz_four_sum (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    inputProb .kautz α 4 i = (((d : ℝ) + 1) * d * (kautz4DistLayerCard d 0 i : ℝ) +
      ((d : ℝ) + 1) * d * (d - 1) * ((kautz4DistLayerCard d 1 i : ℝ) +
        (kautz4DistLayerCard d 2 i : ℝ) + (kautz4DistLayerCard d 3 i : ℝ)) +
      ((d : ℝ) + 1) * d * (d - 1) * (d - 2) * (kautz4DistLayerCard d 4 i : ℝ)) /
      (((d : ℝ) + 1) * d ^ 3 * ((d : ℝ) ^ 4 + d ^ 3 - 1)) := by
  rw [inputProb_eq_sum_distLayer_card .kautz α hi1, card_kautz4_real hcard,
    sum_univ_kautz4_of_classVal hd hcard _ (fun r ↦ (kautz4DistLayerCard d r i : ℝ)) fun hv ↦ by
      rw [card_distLayerFinset_of_mem_kautz4ClassFinset hd hcard hv hi1 hi4]]; ring
/-- Input probability `P_in(1) = d / (d^4 + d^3 - 1)` in `K(d, 4)`. -/
theorem inputProb_kautz_four_one (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    inputProb .kautz α 4 1 = (d : ℝ) / ((d : ℝ) ^ 4 + d ^ 3 - 1) := by
  obtain ⟨hd0, hd1, _, _, hden⟩ := kautz_real_ne_zero hd
  rw [inputProb_kautz_four_sum hd hcard (by omega) (by omega)]
  simp only [kautz4DistLayerCard_apply]; field_simp; ring
/-- Input probability `P_in(2) = (d^4 - 1) / (d^6 + d^5 - d^2)` in `K(d, 4)`. -/
theorem inputProb_kautz_four_two (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    inputProb .kautz α 4 2 = ((d : ℝ) ^ 4 - 1) / ((d : ℝ) ^ 6 + d ^ 5 - d ^ 2) := by
  obtain ⟨hd0, hd1, _, _, hden⟩ := kautz_real_ne_zero hd
  rw [inputProb_kautz_four_sum hd hcard (by omega) (by omega),
    show (d : ℝ) ^ 6 + d ^ 5 - d ^ 2 = d ^ 2 * ((d : ℝ) ^ 4 + d ^ 3 - 1) by ring]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, kautz4DistLayerCard_apply,
    Nat.cast_sub (Nat.one_le_pow 2 d (by omega)), Nat.cast_pow, Nat.cast_one]; field_simp; ring
/-- Input probability `P_in(3) = (d^5 - d^2 - d + 1) / (d^6 + d^5 - d^2)` in `K(d, 4)`. -/
theorem inputProb_kautz_four_three (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    inputProb .kautz α 4 3 = ((d : ℝ) ^ 5 - d ^ 2 - d + 1) / ((d : ℝ) ^ 6 + d ^ 5 - d ^ 2) := by
  obtain ⟨hd0, hd1, _, _, hden⟩ := kautz_real_ne_zero hd
  rw [inputProb_kautz_four_sum hd hcard (by omega) (by omega),
    show (d : ℝ) ^ 6 + d ^ 5 - d ^ 2 = d ^ 2 * ((d : ℝ) ^ 4 + d ^ 3 - 1) by ring]
  simp only [Fin.isValue, Fin.reduceEq, or_false, or_true, ↓reduceIte, kautz4DistLayerCard_apply,
    Nat.cast_sub (Nat.le_self_pow (by omega : 3 ≠ 0) d),
    Nat.cast_sub (Nat.one_le_pow 3 d (by omega)), Nat.cast_pow, Nat.cast_one]; field_simp; ring
/-- Input probability `P_in(4) = (d^5 - d^3 - d^2 + 1) / (d^5 + d^4 - d)` in `K(d, 4)`. -/
theorem inputProb_kautz_four_four (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    inputProb .kautz α 4 4 = ((d : ℝ) ^ 5 - d ^ 3 - d ^ 2 + 1) / ((d : ℝ) ^ 5 + d ^ 4 - d) := by
  obtain ⟨hd0, _, _, _, hM⟩ := kautz_real_ne_zero hd
  have hsum := sum_inputProb_eq_one .kautz hd hcard (D := 4) (by omega)
  set M : ℝ := (d : ℝ) ^ 4 + d ^ 3 - 1
  rw [show (Finset.Icc 1 4 : Finset ℕ) = insert 1 (insert 2 {3, 4}) by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
    inputProb_kautz_four_one hd hcard, inputProb_kautz_four_two hd hcard,
    inputProb_kautz_four_three hd hcard,
    show (d : ℝ) ^ 6 + d ^ 5 - d ^ 2 = d ^ 2 * M by simp [M]; ring] at hsum
  rw [show inputProb .kautz α 4 4 = 1 - (d : ℝ) / M - ((d : ℝ) ^ 4 - 1) / (d ^ 2 * M) -
    ((d : ℝ) ^ 5 - d ^ 2 - d + 1) / (d ^ 2 * M) by linarith,
    show (d : ℝ) ^ 5 + d ^ 4 - d = d * M by simp [M]; ring]; field_simp; ring

/-! ### Deflection Transition Example in `K(d, 12)` -/

/-- Unique out-neighbor characterizations for `S_4(v) ∩ S_6(w')` and `S_1(v) ∩ S_6(w')`, and the
chain `S_0(w) ⊆ S_1(v) ⊆ S_3(w) ⊆ S_4(v) ⊆ S_6(w)` in `K(d, 12)`. -/
theorem exampleK12_unique_neighbor_and_chain (hcard : Fintype.card α = alphabetCard .kautz d)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let v := exampleK12Vertex hab hac hbc; let w := exampleK12Neighbor hab hac hbc
    w ∈ walkLayer .kautz 12 v 1 ∧ (∀ w' ∈ walkLayer .kautz 12 v 1,
      ((walkLayer .kautz 12 v 4 ∩ walkLayer .kautz 12 w' 6).Nonempty ↔
          walkLayer .kautz 12 v 4 ⊆ walkLayer .kautz 12 w' 6) ∧
        (walkLayer .kautz 12 v 4 ⊆ walkLayer .kautz 12 w' 6 ↔ w' = w)) ∧
      (∀ w' ∈ walkLayer .kautz 12 v 1,
        ((walkLayer .kautz 12 v 1 ∩ walkLayer .kautz 12 w' 6).Nonempty ↔
            walkLayer .kautz 12 v 1 ⊆ walkLayer .kautz 12 w' 6) ∧
          (walkLayer .kautz 12 v 1 ⊆ walkLayer .kautz 12 w' 6 ↔ w' = w)) ∧
      walkLayer .kautz 12 w 0 ⊆ walkLayer .kautz 12 v 1 ∧
      walkLayer .kautz 12 v 1 ⊆ walkLayer .kautz 12 w 3 ∧
      walkLayer .kautz 12 w 3 ⊆ walkLayer .kautz 12 v 4 ∧
      walkLayer .kautz 12 v 4 ⊆ walkLayer .kautz 12 w 6 := by
  dsimp only; have hd := hd_of_kautz_ne₃ hcard hab hac hbc
  set v := exampleK12Vertex hab hac hbc; set w := exampleK12Neighbor hab hac hbc
  have hw1 : w ∈ walkLayer .kautz 12 v 1 := by
    rw [mem_walkLayer_iff_take (by omega) (by omega), seq_exampleK12Neighbor,
      seq_exampleK12Vertex]; rfl
  have hw_char (w' : NetworkVertex .kautz α 12) (hw' : w' ∈ walkLayer .kautz 12 v 1) :
      [b, c, a, b, c, a] = w'.seq.drop 6 ↔ w' = w := by
    have htake : w'.seq.take 11 = [b, c, a, b, c, a, b, c, a, b, c] := by
      rwa [mem_walkLayer_iff_take (by omega) (by omega), seq_exampleK12Vertex] at hw'
    refine ⟨fun hdrop ↦ NetworkVertex.ext ?_, by rintro rfl; simp [w]⟩
    have hd11 : w'.seq.drop 11 = (w'.seq.drop 6).drop 5 := by simp [List.drop_drop]
    rw [← List.take_append_drop 11 w'.seq, htake, seq_exampleK12Neighbor, hd11, ← hdrop]; rfl
  refine ⟨hw1, fun w' hw' ↦ ⟨walkLayer_inter_nonempty_iff_subset_of_lt hd hcard (by omega) v w'
      (by omega) (by omega), ?_⟩,
    fun w' hw' ↦ ⟨walkLayer_inter_nonempty_iff_subset_of_lt hd hcard (by omega) v w'
      (by omega) (by omega), ?_⟩, by rw [walkLayer_zero, Set.singleton_subset_iff]; exact hw1,
    (walkLayer_subset_iff_drop_take hd hcard (by omega) v w (by omega) (by omega)).mpr
      (by simp [v, w]), walkLayer_succ_subset_of_mem_one hw1,
    (walkLayer_subset_iff_drop_take hd hcard (by omega) v w (by omega) (by omega)).mpr
      (by simp [v, w])⟩ <;>
  · rw [walkLayer_subset_iff_drop_take hd hcard (by omega) v w' (by omega) (by omega)]
    simpa [v] using hw_char w' hw'

/-- Exact distance-layer decompositions and cardinalities `|S_4^⋆(v)| = d^4 - d`,
`|S_4^⋆(v) ∩ S_6^⋆(w)| = d^4 - d^3`, and `|S_4^⋆(v) ∩ S_3^⋆(w)| = d^3 - d` in `K(d, 12)`. -/
theorem exampleK12_distLayer_intersections [DecidableEq α]
    (hcard : Fintype.card α = alphabetCard .kautz d) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let v := exampleK12Vertex hab hac hbc; let w := exampleK12Neighbor hab hac hbc
    (networkDigraph .kautz α 12).distLayer v 4 =
        walkLayer .kautz 12 v 4 \ walkLayer .kautz 12 v 1 ∧
      (networkDigraph .kautz α 12).distLayer w 3 =
        walkLayer .kautz 12 w 3 \ walkLayer .kautz 12 w 0 ∧
      (networkDigraph .kautz α 12).distLayer w 6 =
        walkLayer .kautz 12 w 6 \ walkLayer .kautz 12 w 3 ∧
      (networkDigraph .kautz α 12).distLayer v 4 ∩ (networkDigraph .kautz α 12).distLayer w 6 =
        walkLayer .kautz 12 v 4 \ walkLayer .kautz 12 w 3 ∧
      (networkDigraph .kautz α 12).distLayer v 4 ∩ (networkDigraph .kautz α 12).distLayer w 3 =
        walkLayer .kautz 12 w 3 \ walkLayer .kautz 12 v 1 ∧
      (distLayerFinset .kautz 12 v 4).card = d ^ 4 - d ∧
      (distLayerFinset .kautz 12 v 4 ∩ distLayerFinset .kautz 12 w 6).card = d ^ 4 - d ^ 3 ∧
      (distLayerFinset .kautz 12 v 4 ∩ distLayerFinset .kautz 12 w 3).card = d ^ 3 - d := by
  dsimp only; have hd := hd_of_kautz_ne₃ hcard hab hac hbc
  set v := exampleK12Vertex hab hac hbc; set w := exampleK12Neighbor hab hac hbc
  obtain ⟨_, _, _, hc01, hc13, hc34, hc46⟩ :=
    exampleK12_unique_neighbor_and_chain hcard hab hac hbc
  have hdist {u₀ : NetworkVertex .kautz α 12} {i k₀ : ℕ} (hk₀ : k₀ < i) (hi : i < 12)
      (h : ∀ k < i, walkLayer .kautz 12 u₀ k ⊆ walkLayer .kautz 12 u₀ k₀ ∨
        ¬ ((u₀.seq.drop k).take (12 - i) = u₀.seq.drop i)) :
      (networkDigraph .kautz α 12).distLayer u₀ i =
        walkLayer .kautz 12 u₀ i \ walkLayer .kautz 12 u₀ k₀ :=
    distLayer_eq_sdiff_of_inter u₀ (fun k hk z hzk hzi ↦ (h k hk).elim (fun hs ↦ hs hzk) fun hns ↦
      False.elim <| by
        have hem : walkLayer .kautz 12 u₀ k ∩ walkLayer .kautz 12 u₀ i = ∅ := by
          rwa [walkLayer_inter_eq_empty_iff_not_subset hd hcard (by omega) u₀ u₀ hk.le hi,
            walkLayer_subset_iff_drop_take hd hcard (by omega) u₀ u₀ hk.le hi]
        exact show z ∈ (∅ : Set _) from hem ▸ ⟨hzk, hzi⟩) fun z hz ↦ ⟨k₀, hk₀, hz⟩
  have hdv4 := hdist (u₀ := v) (i := 4) (k₀ := 1) (by omega) (by omega) fun k hk ↦ by
    interval_cases k <;> simp_all [v, hbc.symm]
  have hdw3 := hdist (u₀ := w) (i := 3) (k₀ := 0) (by omega) (by omega) fun k hk ↦ by
    interval_cases k <;> simp_all [w, hbc.symm]
  have hdw6 := hdist (u₀ := w) (i := 6) (k₀ := 3) (by omega) (by omega) fun k hk ↦ by
    have hs03 : walkLayer .kautz 12 w 0 ⊆ walkLayer .kautz 12 w 3 := hc01.trans hc13
    interval_cases k <;> simp_all [w, hbc.symm]
  have hinter46 : (networkDigraph .kautz α 12).distLayer v 4 ∩
      (networkDigraph .kautz α 12).distLayer w 6 =
      walkLayer .kautz 12 v 4 \ walkLayer .kautz 12 w 3 := by
    rw [hdv4, hdw6]; ext u; simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨hu4, _⟩, _, hn3⟩ ↦ ⟨hu4, hn3⟩,
      fun ⟨hu4, hn3⟩ ↦ ⟨⟨hu4, fun hu1 ↦ hn3 (hc13 hu1)⟩, hc46 hu4, hn3⟩⟩
  have hinter43 : (networkDigraph .kautz α 12).distLayer v 4 ∩
      (networkDigraph .kautz α 12).distLayer w 3 =
      walkLayer .kautz 12 w 3 \ walkLayer .kautz 12 v 1 := by
    rw [hdv4, hdw3]; ext u; simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨_, hn1⟩, hu3, _⟩ ↦ ⟨hu3, hn1⟩,
      fun ⟨hu3, hn1⟩ ↦ ⟨⟨hc34 hu3, hn1⟩, hu3, fun hu0 ↦ hn1 (hc01 hu0)⟩⟩
  have hsdiff {u₁ u₂ : NetworkVertex .kautz α 12} {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ 12) (hi₂ : i₂ ≤ 12)
      (hsub : walkLayer .kautz 12 u₁ i₁ ⊆ walkLayer .kautz 12 u₂ i₂)
      (f : Finset (NetworkVertex .kautz α 12)) (hf : (f : Set (NetworkVertex .kautz α 12)) =
        walkLayer .kautz 12 u₂ i₂ \ walkLayer .kautz 12 u₁ i₁) : f.card = d ^ i₂ - d ^ i₁ := by
    have hf_eq : f = walkLayerFinset .kautz 12 u₂ i₂ \ walkLayerFinset .kautz 12 u₁ i₁ := by
      ext z; rw [← mem_coe, hf, Set.mem_sdiff, mem_sdiff]; simp only [mem_walkLayerFinset]
    rw [hf_eq, card_sdiff, inter_eq_left.mpr fun z hz ↦
      mem_walkLayerFinset.mpr (hsub (mem_walkLayerFinset.mp hz)),
      card_walkLayerFinset hcard u₂ hi₂, card_walkLayerFinset hcard u₁ hi₁]
  refine ⟨hdv4, hdw3, hdw6, hinter46, hinter43,
    by simpa only [pow_one] using hsdiff (by omega) (by omega) (hc13.trans hc34) _
         (by rw [coe_distLayerFinset, hdv4]), hsdiff (by omega) (by omega) hc34 _
      (by rw [coe_inter, coe_distLayerFinset, coe_distLayerFinset, hinter46]),
    by simpa only [pow_one] using hsdiff (by omega) (by omega) hc13 _
         (by rw [coe_inter, coe_distLayerFinset, coe_distLayerFinset, hinter43])⟩

/-- Evaluation of `P_t(4, 6 | v)`, `P_t(4, 6 | v, w)`, `q`, and `k = 1` in `K(d, 12)` for
`v = α β γ α β γ α β γ α β γ` (and every `v' ∈ vertexClass .kautz 12 v`). -/
theorem vertexTransProb_exampleK12Vertex_four_six (hcard : Fintype.card α = alphabetCard .kautz d)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let v := exampleK12Vertex hab hac hbc; let w := exampleK12Neighbor hab hac hbc
    vertexTransProb .kautz 12 v 4 6 =
        (d : ℝ) ^ 4 / ((d : ℝ) ^ 5 + d ^ 4 + d ^ 3 - d ^ 2 - d - 1) ∧
      (∀ v' ∈ vertexClass .kautz 12 v, vertexTransProb .kautz 12 v' 4 6 =
        (d : ℝ) ^ 4 / ((d : ℝ) ^ 5 + d ^ 4 + d ^ 3 - d ^ 2 - d - 1)) ∧
      condEdgeTransProb .kautz 12 v w 4 6 = ((d : ℝ) ^ 4 - d ^ 3) / ((d : ℝ) ^ 4 - d) ∧
      transFracQ .kautz d 12 v w 4 = ((d : ℝ) ^ 3 - d) / ((d : ℝ) ^ 4 - d) ∧
      transIndK .kautz 12 v w 4 6 = 1 := by
  classical
  dsimp only; have hd := hd_of_kautz_ne₃ hcard hab hac hbc
  set v := exampleK12Vertex hab hac hbc; set w := exampleK12Neighbor hab hac hbc
  obtain ⟨hw1, hw_uniq, _, _, _, _, _⟩ := exampleK12_unique_neighbor_and_chain hcard hab hac hbc
  obtain ⟨_, _, _, _, _, hc4, hc46, hc43⟩ := exampleK12_distLayer_intersections hcard hab hac hbc
  have hcand : (interDistNeighbors .kautz 12 v 4 6).Nonempty →
      w = deflectionCandidate .kautz 12 v 4 6 := fun ⟨u, hu⟩ ↦ by
    have hmem := deflectionCandidate_mem_of_nonempty
      ⟨u, interDistNeighbors_subset_interWalkNeighbors hu⟩
    exact ((hw_uniq _ hmem.1).2.mp ((hw_uniq _ hmem.1).1.mp hmem.2)).symm
  have ⟨hd4d, hd3d4, hdd3⟩ : d ≤ d ^ 4 ∧ d ^ 3 ≤ d ^ 4 ∧ d ≤ d ^ 3 :=
    ⟨Nat.le_self_pow (by omega) d, Nat.pow_le_pow_right (by omega) (by omega),
      Nat.le_self_pow (by omega) d⟩
  have hlt3 : d < d ^ 3 := (by omega : d < 2 * 2 * d).trans_le
    ((Nat.mul_le_mul_right d (Nat.mul_le_mul hd hd)).trans_eq (by ring))
  have hne46 := nonempty_distLayer_inter_of_card_pos
    (hc46 ▸ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hne43 := nonempty_distLayer_inter_of_card_pos (hc43 ▸ Nat.sub_pos_of_lt hlt3)
  refine and_of_imp ?_ fun hv_prob ↦
    ⟨fun v' hv' ↦ ?_, ?_, ?_, transIndK_eq_one_iff.mpr ⟨hw1, hne46⟩⟩
  · obtain ⟨hd_ne, _, hd1_ne, _, _⟩ := kautz_real_ne_zero hd
    have hquad_ne : (d : ℝ) ^ 2 + d + 1 ≠ 0 := by positivity
    rw [vertexTransProb_eq_of_mem_walkLayer_one hd hcard (by omega) (by omega) (by omega)
      (by omega) hw1 hcand, hc4, hc46, hc43,
      Nat.cast_sub hd4d, Nat.cast_sub hd3d4, Nat.cast_sub hdd3]; push_cast
    rw [show (d : ℝ) ^ 4 - d = d * (d - 1) * (d ^ 2 + d + 1) by ring,
      show (d : ℝ) ^ 5 + d ^ 4 + d ^ 3 - d ^ 2 - d - 1 = (d - 1) * (d ^ 2 + d + 1) ^ 2 by ring]
    field_simp; ring
  · obtain ⟨σ, rfl⟩ := mem_vertexClass.mp hv'; rw [vertexTransProb_mapEquiv, hv_prob]
  · rw [condEdgeTransProb_eq_card_div, hc46, hc4, Nat.cast_sub hd3d4, Nat.cast_sub hd4d]
    push_cast; rfl
  · rw [transFracQ_eq_card_ratio_of_nonempty hd hcard (by omega) hw1 (by omega) (j := 6)
      (by omega) (by omega) hne43 hne46, hc43, hc4, Nat.cast_sub hdd3, Nat.cast_sub hd4d]
    push_cast; rfl

/-- For `v = α β γ α β γ α β γ α β γ` and `w = β γ α β γ α β γ α β γ α` in `K(d, 12)`,
`S_1(v) ∩ S_6(w) ≠ ∅`, yet `S_1^⋆(v) ∩ S_6^⋆(w) = ∅`, so `P_t(1, 6 | v) = 0` and `k = 0`. -/
theorem vertexTransProb_exampleK12Vertex_one_six (hcard : Fintype.card α = alphabetCard .kautz d)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let v := exampleK12Vertex hab hac hbc; let w := exampleK12Neighbor hab hac hbc
    (walkLayer .kautz 12 v 1 ∩ walkLayer .kautz 12 w 6).Nonempty ∧
      (networkDigraph .kautz α 12).distLayer v 1 = walkLayer .kautz 12 v 1 ∧
      (networkDigraph .kautz α 12).distLayer v 1 ∩
        (networkDigraph .kautz α 12).distLayer w 6 = ∅ ∧ vertexTransProb .kautz 12 v 1 6 = 0 ∧
      (∀ v' ∈ vertexClass .kautz 12 v, vertexTransProb .kautz 12 v' 1 6 = 0) ∧
      transIndK .kautz 12 v w 1 6 = 0 := by
  classical
  dsimp only; have hd := hd_of_kautz_ne₃ hcard hab hac hbc
  set v := exampleK12Vertex hab hac hbc; set w := exampleK12Neighbor hab hac hbc
  obtain ⟨hw1, _, hw16_uniq, _, hc13, hc34, hc46⟩ :=
    exampleK12_unique_neighbor_and_chain hcard hab hac hbc
  obtain ⟨_, _, hdw6, _, _, _, _, _⟩ := exampleK12_distLayer_intersections hcard hab hac hbc
  have hdv1 := kautz_distLayer_one_eq_walkLayer (by omega : 2 ≤ 12) v
  have hempty : (networkDigraph .kautz α 12).distLayer v 1 ∩
      (networkDigraph .kautz α 12).distLayer w 6 = ∅ := by
    rw [hdv1, hdw6]; ext u
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hu1 _ hn3 ↦ hn3 (hc13 hu1)
  have hnot_idn : ¬ (interDistNeighbors .kautz 12 v 1 6).Nonempty := fun ⟨w', hw'⟩ ↦ by
    have hw'_eq := (hw16_uniq w' hw'.1).2.mp
      ((hw16_uniq w' hw'.1).1.mp (interDistNeighbors_subset_interWalkNeighbors hw').2)
    exact Set.not_nonempty_empty (hempty ▸ hw'_eq ▸ hw'.2)
  have hv0 := (vertexTransProb_eq_candidate hd hcard (by omega) v (by omega) (by omega)
    (by omega)).2 hnot_idn
  refine ⟨⟨w, hw1, hc46 (hc34 (hc13 hw1))⟩, hdv1, hempty, hv0, fun v' hv' ↦ ?_,
    transIndK_eq_zero_of_notMem fun hm ↦ hnot_idn ⟨w, hm⟩⟩
  obtain ⟨σ, rfl⟩ := mem_vertexClass.mp hv'; rw [vertexTransProb_mapEquiv, hv0]

/-! ### Complete Transition Probabilities in `K(d, 4)` -/

/-- Necessary inclusion chain `S_i(v) ⊆ S_j(w) ⊆ S_{j+1}(v)` (`i ≤ j < 4`) and diagonal
disjointness `S_i(v) ∩ S_i(w) = ∅` (`i < 4`) for `w ∈ S_1(v)` in `K(d, 4)`. -/
theorem kautz4_nec_inclusion_and_diag_empty (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (v w : NetworkVertex .kautz α 4)
    (hw : w ∈ walkLayer .kautz 4 v 1) :
    (∀ {i j : ℕ}, i ≤ j → j < 4 → (walkLayer .kautz 4 v i ∩ walkLayer .kautz 4 w j).Nonempty →
      walkLayer .kautz 4 v i ⊆ walkLayer .kautz 4 w j ∧
        walkLayer .kautz 4 w j ⊆ walkLayer .kautz 4 v (j + 1)) ∧
      ∀ {i : ℕ}, i < 4 → walkLayer .kautz 4 v i ∩ walkLayer .kautz 4 w i = ∅ :=
  ⟨fun hij hj hne ↦ ⟨(walkLayer_inter_nonempty_iff_subset_of_lt hd hcard (by omega) v w hij hj).mp
    hne, walkLayer_succ_subset_of_mem_one hw⟩, fun hi ↦ Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      NetworkKind.noConfusion
        (interWalkNeighbors_eq_singleton_self hd hcard (by omega) hi ⟨hw, hne⟩).1⟩
private lemma kautz4_not_subset_diag (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {v w : NetworkVertex .kautz α 4}
    (hw : w ∈ walkLayer .kautz 4 v 1) {i j : ℕ} (hi : i < 4)
    (hsub : walkLayer .kautz 4 v i ⊆ minimalWalkLayer .kautz 4 w i j) : False := by
  obtain ⟨z, hz⟩ := card_pos.mp
    (by rw [card_walkLayerFinset hcard v hi.le]; exact pow_pos (by omega) i)
  have hz' := mem_walkLayerFinset.mp hz
  have hm : z ∈ walkLayer .kautz 4 v i ∩ walkLayer .kautz 4 w i :=
    ⟨hz', minimalWalkLayer_subset_walkLayer w i j (hsub hz')⟩
  rw [(kautz4_nec_inclusion_and_diag_empty hd hcard v w hw).2 hi] at hm; exact hm
/-- Diagonal transition probabilities `P_t(i, i) = 0` (`i = 1, 2, 3`) in `K(d, 4)`. -/
theorem transProb_kautz_four_diag_eq_zero (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (∀ (v : NetworkVertex .kautz α 4) {i : ℕ}, 1 ≤ i → i < 4 →
      vertexTransProb .kautz 4 v i i = 0 ∧ trueVertexTransProb .kautz 4 v i i = 0) ∧
      transProb .kautz α 4 1 1 = 0 ∧ transProb .kautz α 4 2 2 = 0 ∧
      transProb .kautz α 4 3 3 = 0 ∧ trueTransProb .kautz α 4 1 1 = 0 ∧
      trueTransProb .kautz α 4 2 2 = 0 ∧ trueTransProb .kautz α 4 3 3 = 0 := by
  classical
  have hv_zero (v : NetworkVertex .kautz α 4) {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i < 4) :
      vertexTransProb .kautz 4 v i i = 0 ∧ trueVertexTransProb .kautz 4 v i i = 0 := by
    have hnot : ¬ (interDistNeighbors .kautz 4 v i i).Nonempty := fun ⟨w, hw⟩ ↦ by
      have hw' := interDistNeighbors_subset_interWalkNeighbors hw
      exact Set.not_nonempty_empty
        ((kautz4_nec_inclusion_and_diag_empty hd hcard v w hw'.1).2 hi4 ▸ hw'.2)
    exact ⟨(vertexTransProb_eq_candidate hd hcard (by omega) v hi1 (le_refl i) hi4).2 hnot,
      (trueVertexTransProb_eq_candidate hd hcard (by omega) v hi1 (le_refl i) hi4).2 hnot⟩
  have hnet {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i < 4) :
      transProb .kautz α 4 i i = 0 ∧ trueTransProb .kautz α 4 i i = 0 :=
    ⟨by rw [transProb_def, sum_eq_zero (fun v _ ↦ (hv_zero v hi1 hi4).1), mul_zero],
      by rw [trueTransProb_def, sum_eq_zero (fun v _ ↦ (hv_zero v hi1 hi4).2), mul_zero]⟩
  exact ⟨hv_zero, (hnet (by omega) (by omega)).1, (hnet (by omega) (by omega)).1,
    (hnet (by omega) (by omega)).1, (hnet (by omega) (by omega)).2,
    (hnet (by omega) (by omega)).2, (hnet (by omega) (by omega)).2⟩
/-- Boundary transition probabilities `P_t(3, 4) = 1` and `P_t(4, 4) = 1` in `K(d, 4)`. -/
theorem trueTransProb_kautz_four_boundary_eq_one (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    trueTransProb .kautz α 4 3 4 = 1 ∧ trueTransProb .kautz α 4 4 4 = 1 ∧
      1 - transProb .kautz α 4 3 3 = 1 := by
  have hdiag := transProb_kautz_four_diag_eq_zero hd hcard
  have h34 := trueTransProb_dim_eq_one_sub_sum hd hcard (D := 4) (by omega) (i := 3)
    (by omega) (by omega)
  rw [show (Finset.Ico 3 4 : Finset ℕ) = {3} by decide, sum_singleton, hdiag.2.2.2.2.2.2,
    sub_zero] at h34
  exact ⟨h34, trueTransProb_dim_self hd hcard (by omega), by rw [hdiag.2.2.2.1, sub_zero]⟩

private lemma kautz4_seq1_eq_seq3_iff {r : Fin 5} {v : NetworkVertex .kautz α 4}
    (hv : v ∈ kautz4ClassFinset α r) :
    (v.seq[1]'(by simp) = v.seq[3]'(by simp)) ↔ r = 0 ∨ r = 3 := by
  have hv' := mem_kautz4ClassFinset.mp hv; have h01 := kautz_adj_ne v (by omega : 0 + 1 < 4)
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    simp only [kautz4ClassPred_zero_iff, kautz4ClassPred_one_iff, kautz4ClassPred_two_iff,
      kautz4ClassPred_three_iff, kautz4ClassPred_four_iff, Fin.isValue, Fin.reduceEq,
      or_self, or_true, true_or, iff_true, iff_false] at hv' ⊢
  exacts [hv'.2, hv'.2, fun h13 ↦ h01 (hv'.trans h13.symm), hv'.2, hv'.2.2]
private lemma kautz4_one_j_class_eval (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j < 4)
    (P : Fin 5 → Prop) [DecidablePred P]
    {r : Fin 5} {v : NetworkVertex .kautz α 4} (hv : v ∈ kautz4ClassFinset α r)
    (hw_iff : (interWalkNeighbors .kautz 4 v 1 j).Nonempty ↔ P r)
    (ht2 : (interWalkNeighbors .kautz 4 v 1 j).Nonempty → 2 < j → ¬ (walkLayer .kautz 4 v 1 ⊆
      minimalWalkLayer .kautz 4 (deflectionCandidate .kautz 4 v 1 j) 2 j)) :
    let w := deflectionCandidate .kautz 4 v 1 j
    vertexTransProb .kautz 4 v 1 j = (if P r then ((d : ℝ) - 1) / (d : ℝ) ^ 2 else 0) ∧
      (P r → condEdgeTransProb .kautz 4 v w 1 j = ((d : ℝ) - 1) / (d : ℝ) ∧
        transFracQ .kautz d 4 v w 1 = 1 / (d : ℝ)) := by
  classical
  dsimp only; by_cases hP : P r
  · have hne_w := hw_iff.mpr hP; set w := deflectionCandidate .kautz 4 v 1 j
    have hw_mem := deflectionCandidate_mem_of_nonempty hne_w
    have hne_d : w ∈ interDistNeighbors .kautz 4 v 1 j := by
      rw [interDistNeighbors_iff hd hcard (by omega) (by omega) hj4]
      refine ⟨hw_mem, fun t ht1 htj hsub ↦ ?_⟩
      rcases (by omega : t = 1 ∨ (t = 2 ∧ 2 < j)) with rfl | ⟨rfl, hjgt⟩
      exacts [kautz4_not_subset_diag hd hcard hw_mem.1 (by omega) hsub, ht2 hne_w hjgt hsub]
    have hmem_v1 : w ∈ (networkDigraph .kautz α 4).distLayer v 1 :=
      (kautz_distLayer_one_eq_walkLayer (by omega) v).symm ▸ hne_d.1
    have hsing : distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w 0 = {w} := by
      ext z; simp only [mem_inter, mem_distLayerFinset, Digraph.distLayer_zero,
        Set.mem_singleton_iff, mem_singleton]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem_v1, h⟩⟩
    have hc_pred : (distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w 0).card = 1 :=
      hsing ▸ card_singleton w
    have hne_pred : ((networkDigraph .kautz α 4).distLayer v 1 ∩
        (networkDigraph .kautz α 4).distLayer w 0).Nonempty :=
      ⟨w, hmem_v1, by simp [Digraph.distLayer_zero]⟩
    have hc_v1 : (distLayerFinset .kautz 4 v 1).card = d := by
      simp [card_distLayerFinset_of_mem_kautz4ClassFinset hd hcard hv]
    have hc_sum := (distLayer_inter_card_cas1 hd hcard (by omega) (w := w) hne_d.1 (i := 1)
      (j₀ := j) (by omega) (by omega) hj4.le hne_pred hne_d.2).2.1
    change (distLayerFinset .kautz 4 v 1).card =
      (distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w 0).card +
        (distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w j).card at hc_sum
    have hc_1j : (distLayerFinset .kautz 4 v 1 ∩ distLayerFinset .kautz 4 w j).card = d - 1 := by
      omega
    obtain ⟨hd_ne, _, hd1_ne, _, _⟩ := kautz_real_ne_zero hd; refine ⟨?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hP).elim,
        (vertexTransProb_eq_candidate hd hcard (by omega) v (by omega) (by omega) hj4).1
          ⟨w, hne_d⟩, hc_1j, hc_pred, hc_v1, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp
    · rw [condEdgeTransProb_eq_card_div, hc_1j, hc_v1, Nat.cast_sub (by omega), Nat.cast_one]
    · rw [transFracQ_eq_card_ratio_of_nonempty hd hcard (by omega) hne_d.1 (by omega)
        (j := j) (by omega) hj4.le hne_pred hne_d.2, hc_pred, hc_v1, Nat.cast_one]
  · exact ⟨by rw [ite_eq_right_iff.mpr fun h ↦ (hP h).elim,
      (vertexTransProb_eq_candidate hd hcard (by omega) v (by omega) (by omega) hj4).2
        fun ⟨w, hw⟩ ↦ hP (hw_iff.mp ⟨w, interDistNeighbors_subset_interWalkNeighbors hw⟩)],
      fun h ↦ (hP h).elim⟩

/-- Per-class and network-wide transition probability `P_t(1, 2) = (d - 1) / d^3` in `K(d, 4)`. -/
theorem transProb_kautz_four_one_two (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (∀ {r : Fin 5} {v : NetworkVertex .kautz α 4}, v ∈ kautz4ClassFinset α r →
      let w := deflectionCandidate .kautz 4 v 1 2; vertexTransProb .kautz 4 v 1 2 =
        (if r = 0 ∨ r = 3 then ((d : ℝ) - 1) / (d : ℝ) ^ 2 else 0) ∧
        ((r = 0 ∨ r = 3) → condEdgeTransProb .kautz 4 v w 1 2 = ((d : ℝ) - 1) / (d : ℝ) ∧
          transFracQ .kautz d 4 v w 1 = 1 / (d : ℝ))) ∧
      transProb .kautz α 4 1 2 = ((d : ℝ) - 1) / (d : ℝ) ^ 3 := by
  classical
  refine and_of_imp (fun {r v} hv ↦ kautz4_one_j_class_eval hd hcard (j := 2) (by omega)
    (by omega) (fun r ↦ r = 0 ∨ r = 3) hv ?_ fun _ hlt ↦ by omega) fun hcls ↦ ?_
  · have hsub : v.subseq 2 2 = v.subseq 4 4 ↔ r = 0 ∨ r = 3 := by
      refine Iff.trans ?_ (kautz4_seq1_eq_seq3_iff hv)
      rw [v.subseq_eq_drop_take, v.subseq_eq_drop_take]; conv_lhs => rw [kautz4_seq_eq v]
      simp
    rw [interWalkNeighbors_nonempty_iff hd hcard (by omega) v (by omega) (by omega)]; simp [hsub]
  · obtain ⟨hd0, hd1, _, _, _⟩ := kautz_real_ne_zero hd
    rw [transProb_def, card_kautz4_real hcard,
      sum_univ_kautz4_of_classVal hd hcard _ _ fun hv ↦ (hcls hv).1]
    simp only [Fin.isValue, Fin.reduceEq, or_false, or_true, ↓reduceIte]; field_simp; ring
/-- Per-class and network-wide transition probability `P_t(1, 3) = (d^2 - 2 d + 1) / d^3` in
`K(d, 4)`. -/
theorem transProb_kautz_four_one_three (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (∀ {r : Fin 5} {v : NetworkVertex .kautz α 4}, v ∈ kautz4ClassFinset α r →
      let w := deflectionCandidate .kautz 4 v 1 3; vertexTransProb .kautz 4 v 1 3 =
        (if r = 1 ∨ r = 2 ∨ r = 4 then ((d : ℝ) - 1) / (d : ℝ) ^ 2 else 0) ∧
        ((r = 1 ∨ r = 2 ∨ r = 4) → condEdgeTransProb .kautz 4 v w 1 3 = ((d : ℝ) - 1) / (d : ℝ) ∧
          transFracQ .kautz d 4 v w 1 = 1 / (d : ℝ))) ∧
      transProb .kautz α 4 1 3 = ((d : ℝ) ^ 2 - 2 * d + 1) / (d : ℝ) ^ 3 := by
  classical
  have hr_iff {r : Fin 5} {v : NetworkVertex .kautz α 4}
      (hv : v ∈ kautz4ClassFinset α r) :
      (v.seq[1]'(by simp) ≠ v.seq[3]'(by simp)) ↔ r = 1 ∨ r = 2 ∨ r = 4 := by
    rw [ne_eq, kautz4_seq1_eq_seq3_iff hv]
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;> decide
  refine and_of_imp (fun {r v} hv ↦ kautz4_one_j_class_eval hd hcard (j := 3) (by omega)
    (by omega) (fun r ↦ r = 1 ∨ r = 2 ∨ r = 4) hv ?_ fun hne _ hsub ↦ ?_) fun hcls ↦ ?_
  · rw [interWalkNeighbors_nonempty_iff hd hcard (by omega) v (by omega) (by omega), ← hr_iff hv]
    exact ⟨fun h ↦ by rcases h with ⟨_, hj, _⟩ | ⟨_, _, hc⟩ | ⟨hi, _, _⟩
                      exacts [by omega, hc.resolve_left NetworkKind.noConfusion, by omega],
      fun h ↦ Or.inr (Or.inl ⟨by omega, rfl, Or.inr h⟩)⟩
  · have hw_seq := deflectionCandidate_seq_of_nonempty hd hcard (by omega) (i := 1) (j := 3)
      (by omega) (by omega) hne
    have hsub' := (walkLayer_subset_iff_drop_take hd hcard (by omega) v _ (by omega)
      (by omega)).mp (hsub.trans (minimalWalkLayer_subset_walkLayer _ 2 3))
    obtain ⟨a0, a1, a2, a3, hv_eq⟩ : ∃ a0 a1 a2 a3, v.seq = [a0, a1, a2, a3] :=
      ⟨_, _, _, _, kautz4_seq_eq v⟩
    have hc_last : v.seq[1 + (4 - 3) - 1]'(by rw [v.length_seq]; omega) = a1 := by simp [hv_eq]
    rw [hc_last, hv_eq] at hw_seq; rw [hv_eq, hw_seq] at hsub'
    simp only [List.drop, List.take, List.cons_append, List.nil_append, List.cons.injEq] at hsub'
    rcases (interWalkNeighbors_nonempty_iff hd hcard (by omega) v (by omega) (by omega)).mp hne
      with ⟨_, hj, _⟩ | ⟨_, _, hc⟩ | ⟨hi, _, _⟩
    exacts [by omega,
      hc.resolve_left NetworkKind.noConfusion (by simp [hv_eq, hsub'.1]), by omega]
  · obtain ⟨hd0, hd1, _, _, _⟩ := kautz_real_ne_zero hd
    rw [transProb_def, card_kautz4_real hcard,
      sum_univ_kautz4_of_classVal hd hcard _ _ fun hv ↦ (hcls hv).1]
    simp only [Fin.isValue, Fin.reduceEq, or_false, or_true, ↓reduceIte]; field_simp; ring
/-- Complement formula `1 - P_t(1, 2) - P_t(1, 3) = (d^2 - d + 1) / d^2` and
`transProb .kautz α 4 1 4 = (d - 1)^2 / d^2` in `K(d, 4)`. -/
theorem transProb_kautz_four_one_four_complement (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    1 - transProb .kautz α 4 1 2 - transProb .kautz α 4 1 3 =
        ((d : ℝ) ^ 2 - d + 1) / (d : ℝ) ^ 2 ∧
      transProb .kautz α 4 1 4 = ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 := by
  obtain ⟨hd0, _, _, _, _⟩ := kautz_real_ne_zero hd
  refine ⟨?_, (transProb_complement_ne_dim_kautz4 hd hcard).1⟩
  rw [(transProb_kautz_four_one_two hd hcard).2, (transProb_kautz_four_one_three hd hcard).2]
  field_simp; ring
/-- Per-class and network-wide transition probability
`P_t(2, 3) = (d^6 - 2 d^4 + 3 d^2 - 1) / (d^7 + d^6 - d^5 - d^4)` in `K(d, 4)`. -/
theorem transProb_kautz_four_two_three (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (∀ {r : Fin 5} {v : NetworkVertex .kautz α 4}, v ∈ kautz4ClassFinset α r →
      let w := deflectionCandidate .kautz 4 v 2 3; vertexTransProb .kautz 4 v 2 3 =
        (if r = 0 then (d : ℝ) ^ 2 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))
        else ((d : ℝ) - 1) / (d : ℝ) ^ 2) ∧ condEdgeTransProb .kautz 4 v w 2 3 =
        (if r = 0 then ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 1)
        else ((d : ℝ) ^ 2 - d) / (d : ℝ) ^ 2) ∧ transFracQ .kautz d 4 v w 2 =
        (if r = 0 then ((d : ℝ) - 1) / ((d : ℝ) ^ 2 - 1) else 1 / (d : ℝ))) ∧
      transProb .kautz α 4 2 3 =
        ((d : ℝ) ^ 6 - 2 * d ^ 4 + 3 * d ^ 2 - 1) / ((d : ℝ) ^ 7 + d ^ 6 - d ^ 5 - d ^ 4) := by
  classical
  obtain ⟨hd0, hd_plus_ne, hd1_ne, hd2_sub_ne, _⟩ := kautz_real_ne_zero hd
  have ⟨h1d, h1d2, hdd2⟩ : 1 ≤ d ∧ 1 ≤ d ^ 2 ∧ d ≤ d ^ 2 :=
    ⟨by omega, Nat.one_le_pow 2 d (by omega), Nat.le_self_pow (by omega) d⟩
  refine and_of_imp (fun {r v} hv ↦ ?_) fun hcls ↦ ?_
  · dsimp only; have h23 := kautz_adj_ne v (by omega : 2 + 1 < 4)
    have hne_w : (interWalkNeighbors .kautz 4 v 2 3).Nonempty :=
      (interWalkNeighbors_nonempty_iff hd hcard (by omega) v (by omega) (by omega)).mpr
        (Or.inr (Or.inl ⟨by omega, rfl, Or.inr h23⟩))
    set w := deflectionCandidate .kautz 4 v 2 3
    have hw_mem := deflectionCandidate_mem_of_nonempty hne_w
    have hw_seq := deflectionCandidate_seq_of_nonempty hd hcard (by omega) (i := 2) (j := 3)
      (by omega) (by omega) hne_w
    have hne_d : w ∈ interDistNeighbors .kautz 4 v 2 3 := by
      rw [interDistNeighbors_iff hd hcard (by omega) (by omega) (by omega)]
      refine ⟨hw_mem, fun t ht2 ht3 hsub ↦ ?_⟩; obtain rfl : t = 2 := by omega
      exact kautz4_not_subset_diag hd hcard hw_mem.1 (by omega) hsub
    have hinter21 : distLayerFinset .kautz 4 v 2 ∩ distLayerFinset .kautz 4 w 1 =
        (walkLayerFinset .kautz 4 w 1).erase v := by
      have hsub12 := walkLayer_succ_subset_of_mem_one hw_mem.1 (l := 1)
      ext z; rw [mem_inter, mem_distLayerFinset, mem_distLayerFinset,
        kautz4_distLayer_two_eq_sdiff, kautz_distLayer_one_eq_walkLayer (by omega),
        Set.mem_sdiff, Set.mem_singleton_iff, mem_erase, mem_walkLayerFinset]
      exact ⟨fun ⟨⟨_, hne⟩, hzw1⟩ ↦ ⟨hne, hzw1⟩, fun ⟨hne, hzw1⟩ ↦ ⟨⟨hsub12 hzw1, hne⟩, hzw1⟩⟩
    have hv_in_w1 : v ∈ walkLayerFinset .kautz 4 w 1 ↔ r = 0 := by
      rw [mem_walkLayerFinset, mem_walkLayer_iff_take (by omega) (by omega)]
      obtain ⟨a0, a1, a2, a3, hv_eq⟩ : ∃ a0 a1 a2 a3, v.seq = [a0, a1, a2, a3] :=
        ⟨_, _, _, _, kautz4_seq_eq v⟩
      have hc_last : v.seq[2 + (4 - 3) - 1]'(by rw [v.length_seq]; omega) = a2 := by simp [hv_eq]
      have hw_eq : w.seq = [a1, a2, a3, a2] := by simpa [w, hv_eq, hc_last] using hw_seq
      have hv' := mem_kautz4ClassFinset.mp hv
      rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
        simp only [kautz4ClassPred_zero_iff, kautz4ClassPred_one_iff, kautz4ClassPred_two_iff,
          kautz4ClassPred_three_iff, kautz4ClassPred_four_iff, Fin.isValue, Fin.reduceEq,
          iff_true, iff_false] at hv' ⊢ <;>
        simp only [hv_eq, hw_eq, List.getElem_cons_zero, List.getElem_cons_succ, List.take,
          List.drop, List.cons.injEq, and_true, not_and] at hv' h23 ⊢
      exacts [hv', fun _ ↦ hv'.2, fun h02 _ ↦ h23 (h02.symm.trans hv'),
        fun h02 _ ↦ hv'.1 h02, fun h02 _ ↦ hv'.1 h02]
    have hc_w1 : (walkLayerFinset .kautz 4 w 1).card = d := by
      simpa using card_walkLayerFinset hcard w (i := 1) (by omega)
    have hc_pred : (distLayerFinset .kautz 4 v 2 ∩ distLayerFinset .kautz 4 w 1).card =
        if r = 0 then d - 1 else d := by
      rw [hinter21]; by_cases hr0 : r = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hr0).elim, card_erase_of_mem (hv_in_w1.mpr hr0), hc_w1]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim, erase_eq_of_notMem (mt hv_in_w1.mp hr0),
          hc_w1]
    have hne_pred := nonempty_distLayer_inter_of_card_pos (by rw [hc_pred]; split_ifs <;> omega)
    have hc_v2 : (distLayerFinset .kautz 4 v 2).card = if r = 0 then d ^ 2 - 1 else d ^ 2 := by
      simp [card_distLayerFinset_of_mem_kautz4ClassFinset hd hcard hv]
    have hc_sum := (distLayer_inter_card_cas1 hd hcard (by omega) (w := w) hw_mem.1 (i := 2)
      (j₀ := 3) (by omega) (by omega) (by omega) hne_pred hne_d.2).2.1
    change (distLayerFinset .kautz 4 v 2).card =
      (distLayerFinset .kautz 4 v 2 ∩ distLayerFinset .kautz 4 w 1).card +
        (distLayerFinset .kautz 4 v 2 ∩ distLayerFinset .kautz 4 w 3).card at hc_sum
    have hc_23 : (distLayerFinset .kautz 4 v 2 ∩ distLayerFinset .kautz 4 w 3).card = d ^ 2 - d :=
      by rw [hc_v2, hc_pred] at hc_sum; by_cases hr0 : r = 0 <;> simp [hr0] at hc_sum <;> omega
    rw [(vertexTransProb_eq_candidate hd hcard (by omega) v (by omega) (by omega) (by omega)).1
        ⟨w, hne_d⟩, condEdgeTransProb_eq_card_div,
      transFracQ_eq_card_ratio_of_nonempty hd hcard (by omega) hw_mem.1 (by omega) (j := 3)
        (by omega) (by omega) hne_pred hne_d.2, hc_23, hc_pred, hc_v2]
    by_cases hr0 : r = 0 <;> simp only [hr0, ↓reduceIte, Nat.cast_sub hdd2, Nat.cast_sub h1d,
      Nat.cast_sub h1d2, Nat.cast_pow, Nat.cast_one]
    · exact ⟨by field_simp; ring, trivial, trivial⟩
    · exact ⟨by field_simp, trivial, by field_simp⟩
  · rw [transProb_def, card_kautz4_real hcard,
      sum_univ_kautz4_of_classVal hd hcard _ _ fun hv ↦ (hcls hv).1,
      show (d : ℝ) ^ 7 + d ^ 6 - d ^ 5 - d ^ 4 = d ^ 4 * (d ^ 2 - 1) * (d + 1) by ring]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; field_simp; ring
/-- Complement formula
`1 - P_t(2, 3) = (d^7 - d^5 + d^4 - 3 d^2 + 1) / (d^7 + d^6 - d^5 - d^4)` in `K(d, 4)`. -/
theorem transProb_kautz_four_two_four_complement (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) : 1 - transProb .kautz α 4 2 3 =
      ((d : ℝ) ^ 7 - d ^ 5 + d ^ 4 - 3 * d ^ 2 + 1) / ((d : ℝ) ^ 7 + d ^ 6 - d ^ 5 - d ^ 4) := by
  obtain ⟨hd0, hd_plus_ne, _, hd2_sub_ne, _⟩ := kautz_real_ne_zero hd
  rw [(transProb_kautz_four_two_three hd hcard).2,
    show (d : ℝ) ^ 7 + d ^ 6 - d ^ 5 - d ^ 4 = d ^ 4 * (d ^ 2 - 1) * (d + 1) by ring]
  field_simp; ring

end FiniteAlphabet
end Papers.arxiv_2203_09918
