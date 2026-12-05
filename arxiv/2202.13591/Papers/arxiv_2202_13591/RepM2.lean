module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2202_13591.WordRAMUtil

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Compact `O(m)`-Space Word-RAM Representation for `ℳ₂` (Lemma 15)

This module formalizes Section 5.2 (Lemma 15, `M2_expression`, `main.tex:702-722`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`) on `Cslib.WordRAM`.

When `|ℳ₂(S)| ≤ m`, the data structure stores `ℳ₂(S)` explicitly as quadruples; when
`|ℳ₂(S)| > m`, it stores the sorted bigram trie of present adjacent run-character pairs (size
`≤ 4 m + 2`) and enumerates all absent distinct-character bigrams by a parallel complement scan in
`O(σ'^2 + m) = O(|ℳ₂(S)|)` Word-RAM instructions.

## Main definitions

- `presentChars`, `firstRunPos`, `presentBigrams`, `d2AdjRow`, `d2RowQuads`, `d2Quads`:
  combinatorial bigram-trie components and canonical quadruple list for `ℳ₂(S)`.
- `d2Payload`, `d2Code`, `d2Program`: `O(m)`-word payload and `Cslib.WordRAM` program for `𝒟₂`.

## Main results

- `d2Quads_represents`: `d2Quads S` faithfully represents `M2 S`.
- `length_d2Payload_le`: `(d2Payload S).length ≤ 4 * rleSize S + 2`.
- `d2Code_exec`, `M2_expression` (Lemma 15): `O(|ℳ₂(S)|)`-time Word-RAM enumeration.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-- Sorted list of distinct characters appearing in `S` (`length = σ' ≤ rleSize S`). -/
def presentChars {σ : ℕ} (S : List (Fin σ)) : List (Fin σ) :=
  (List.finRange σ).filter (fun a => a ∈ distinctChars S)

/-- Length of `presentChars S` equals `σ' = (distinctChars S).card`. -/
theorem length_presentChars {σ : ℕ} (S : List (Fin σ)) :
    (presentChars S).length = (distinctChars S).card := by
  unfold presentChars
  have hnodup : ((List.finRange σ).filter (fun a => a ∈ distinctChars S)).Nodup :=
    (List.nodup_finRange σ).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext a; simp

/-- `presentChars S` has no duplicate characters. -/
theorem presentChars_nodup {σ : ℕ} (S : List (Fin σ)) : (presentChars S).Nodup :=
  (List.nodup_finRange σ).filter _

/-- Membership in `presentChars S` is equivalent to membership in `distinctChars S`. -/
theorem mem_presentChars_iff {σ : ℕ} (S : List (Fin σ)) (a : Fin σ) :
    a ∈ presentChars S ↔ a ∈ distinctChars S := by
  simp [presentChars]

/-- 1-based RLE run index of the first run of `S` with character `a` (or `0` if `a ∉ S`). -/
def firstRunPos {σ : ℕ} (S : List (Fin σ)) (a : Fin σ) : ℕ :=
  match (rle S).findIdx? (fun p => p.1 == a) with
  | some idx => idx + 1
  | none => 0

private theorem firstRunPos_spec {σ : ℕ} (S : List (Fin σ)) {a : Fin σ}
    (ha : a ∈ distinctChars S) :
    1 ≤ firstRunPos S a ∧ firstRunPos S a ≤ rleSize S ∧
    ((rleNat S).getD (firstRunPos S a - 1) (0, 0)).1 = a.val := by
  have hex : ∃ p ∈ rle S, p.1 = a := by
    have hmem : a ∈ expandRLE (rle S) := by
      rw [expandRLE_rle]; exact mem_distinctChars_iff.mp ha
    have hgen : ∀ (rs : List (Fin σ × ℕ)), a ∈ expandRLE rs → ∃ p ∈ rs, p.1 = a := by
      intro rs
      induction rs with
      | nil => intro h; simp at h
      | cons hd tl ih =>
        intro h
        rw [expandRLE_cons, List.mem_append] at h
        rcases h with h1 | h2
        · exact ⟨hd, List.mem_cons_self, (List.mem_replicate.mp h1).2.symm⟩
        · obtain ⟨p, hp, hpa⟩ := ih h2
          exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩
    exact hgen (rle S) hmem
  have hsome : ∃ idx, (rle S).findIdx? (fun p => p.1 == a) = some idx := by
    obtain ⟨p, hp, hpa⟩ := hex
    cases h : (rle S).findIdx? (fun q => q.1 == a) with
    | none =>
      have hfalse := (List.findIdx?_eq_none_iff.mp h) p hp
      simp [hpa] at hfalse
    | some idx => exact ⟨idx, rfl⟩
  obtain ⟨idx, hidx⟩ := hsome
  have hlt : idx < (rle S).length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
  have hpred : ((rle S)[idx]'hlt).1 = a :=
    beq_iff_eq.mp (List.findIdx?_eq_some_iff_getElem.mp hidx).2.1
  unfold firstRunPos
  rw [hidx]; dsimp only
  refine ⟨by omega, by rw [rleSize_eq_length_rle]; omega, ?_⟩
  simp only [Nat.add_sub_cancel]
  rw [getD_rleNat S hlt, hpred]

/-- Set of distinct-character bigrams `(a, b)` occurring in `S`, derived from adjacent runs. -/
def presentBigrams {σ : ℕ} (S : List (Fin σ)) : Finset (Fin σ × Fin σ) :=
  (Finset.univ : Finset (Fin ((rle S).length - 1))).image fun t =>
    (((rle S)[t.val]'(by omega)).1, ((rle S)[t.val + 1]'(by omega)).1)

/-- At most `rleSize S` distinct-character bigrams occur in `S`. -/
theorem card_presentBigrams_le {σ : ℕ} (S : List (Fin σ)) :
    (presentBigrams S).card ≤ rleSize S := by
  calc (presentBigrams S).card
      ≤ (Finset.univ : Finset (Fin ((rle S).length - 1))).card := Finset.card_image_le
    _ = (rle S).length - 1 := by simp
    _ ≤ rleSize S := by rw [rleSize_eq_length_rle]; omega

/-- For `a ≠ b`, the bigram `[a, b]` occurs in `S` iff `(a, b) ∈ presentBigrams S`. -/
theorem bigram_infix_iff_mem_presentBigrams {σ : ℕ} (S : List (Fin σ))
    {a b : Fin σ} (hne : a ≠ b) :
    [a, b] <:+: S ↔ (a, b) ∈ presentBigrams S := by
  have hvalS := isValidRLE_rle S
  have hval2 : IsValidRLE [(a, 1), (b, 1)] := ⟨by simp, by simp [hne]⟩
  have hexp2 : expandRLE [(a, 1), (b, 1)] = [a, b] := by simp
  have hlhs : ([a, b] <:+: S) ↔ (expandRLE [(a, 1), (b, 1)] <:+: expandRLE (rle S)) := by
    rw [hexp2, expandRLE_rle]
  rw [hlhs, isInfix_expandRLE_ge_two_iff hval2 hvalS (by simp)]
  simp only [presentBigrams, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨idx, hlen, -, hc0, -, hcl, -⟩
    have hidx : idx < (rle S).length - 1 := by simp at hlen; omega
    refine ⟨⟨idx, hidx⟩, hc0, ?_⟩
    simpa using hcl
  · rintro ⟨⟨idx, hidx⟩, hc0, hc1⟩
    refine ⟨idx, by simp; omega, hvalS.pos _ (List.getElem_mem _), hc0,
      fun j hj1 hj2 => by simp at hj2; omega, by simpa using hc1,
      hvalS.pos _ (List.getElem_mem _)⟩

/-- For row `i < σ'`, the sorted list of indices `j < σ'` with `j ≠ i` such that the bigram
`[presentChars[i], presentChars[j]]` occurs in `S`. -/
def d2AdjRow {σ : ℕ} (S : List (Fin σ)) (i : ℕ) : List ℕ :=
  match (presentChars S)[i]? with
  | none => []
  | some a =>
    (List.range (presentChars S).length).filter fun j =>
      if hj : j < (presentChars S).length then
        j ≠ i ∧ (a, (presentChars S)[j]'hj) ∈ presentBigrams S
      else false

/-- For row `i < σ'`, the quadruples for `ℳ₂(S)` starting with `presentChars[i]`. -/
def d2RowQuads {σ : ℕ} (S : List (Fin σ)) (i : ℕ) : List MawQuad :=
  match (presentChars S)[i]? with
  | none => []
  | some a =>
    ((List.range (presentChars S).length).filter fun j =>
      if hj : j < (presentChars S).length then
        j ≠ i ∧ (a, (presentChars S)[j]'hj) ∉ presentBigrams S
      else false).map fun j =>
        ⟨a.val, 0, firstRunPos S ((presentChars S).getD j a), 1⟩

/-- Canonical quadruple list representing `ℳ₂(S)` in `(i, j)` lexicographical order. -/
def d2Quads {σ : ℕ} (S : List (Fin σ)) : List MawQuad :=
  (List.range (presentChars S).length).flatMap (d2RowQuads S)

private theorem d2RowQuads_spec {σ : ℕ} (S : List (Fin σ)) {i : ℕ}
    (hi : i < (presentChars S).length) :
    let a := (presentChars S)[i]'hi
    (d2RowQuads S i).Nodup ∧
    ((d2RowQuads S i).map (decodeQuad (rleNat S))).Nodup ∧
    (∀ q ∈ d2RowQuads S i,
      q.ch = a.val ∧ q.ch < σ ∧ q.k = 0 ∧ 1 ≤ q.p ∧ q.p ≤ rleSize S ∧ q.r = 1 ∧
      ∃ j, ∃ hj : j < (presentChars S).length, j ≠ i ∧
        (a, (presentChars S)[j]'hj) ∉ presentBigrams S ∧
        decodeQuad (rleNat S) q = rleNat [a, (presentChars S)[j]'hj]) ∧
    (∀ j (hj : j < (presentChars S).length), j ≠ i →
      (a, (presentChars S)[j]'hj) ∉ presentBigrams S →
      rleNat [a, (presentChars S)[j]'hj] ∈ (d2RowQuads S i).map (decodeQuad (rleNat S))) := by
  intro a
  set cs := presentChars S
  have hnod := presentChars_nodup S
  have hget_i : cs[i]? = some a := List.getElem?_eq_getElem hi
  have hrow : d2RowQuads S i =
      ((List.range cs.length).filter fun j =>
        if hj : j < cs.length then j ≠ i ∧ (a, cs[j]'hj) ∉ presentBigrams S else false).map
        fun j => ⟨a.val, 0, firstRunPos S (cs.getD j a), 1⟩ := by
    unfold d2RowQuads; rw [hget_i]
  have hdec_j : ∀ j (hj : j < cs.length) (hne : j ≠ i),
      decodeQuad (rleNat S) ⟨a.val, 0, firstRunPos S (cs.getD j a), 1⟩ = rleNat [a, cs[j]'hj] := by
    intro j hj hne
    have hgetD : cs.getD j a = cs[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgetD, decodeQuad_r_one]
    have hbj : cs[j]'hj ∈ distinctChars S :=
      (mem_presentChars_iff S _).mp (List.getElem_mem hj)
    have hfp := (firstRunPos_spec S hbj).2.2
    rw [hfp]
    have hne_ab : a ≠ cs[j]'hj := fun heq =>
      hne ((List.Nodup.getElem_inj_iff hnod).mp heq.symm)
    have hrle2 : rle [a, cs[j]'hj] = [(a, 1), (cs[j]'hj, 1)] := rle_pair_ne hne_ab
    simp [rleNat_eq_map, hrle2]
  have hmap_nod : ((d2RowQuads S i).map (decodeQuad (rleNat S))).Nodup := by
    rw [hrow, List.map_map]
    refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [List.mem_filter, List.mem_range] at hj₁ hj₂
    have hj₁_lt : j₁ < cs.length := hj₁.1
    have hj₂_lt : j₂ < cs.length := hj₂.1
    have h1 : j₁ ≠ i := (by simpa [hj₁_lt] using hj₁.2 : j₁ ≠ i ∧ _).1
    have h2 : j₂ ≠ i := (by simpa [hj₂_lt] using hj₂.2 : j₂ ≠ i ∧ _).1
    simp only [Function.comp_apply] at heq
    rw [hdec_j j₁ hj₁_lt h1, hdec_j j₂ hj₂_lt h2] at heq
    have hlist := rleNat_injective heq
    simp only [List.cons.injEq, and_true] at hlist
    exact (List.Nodup.getElem_inj_iff hnod).mp hlist.2
  refine ⟨List.Nodup.of_map _ hmap_nod, hmap_nod, ?_, ?_⟩
  · intro q hq
    rw [hrow, List.mem_map] at hq
    obtain ⟨j, hjf, rfl⟩ := hq
    simp only [List.mem_filter, List.mem_range] at hjf
    have hj_lt : j < cs.length := hjf.1
    have hcond : j ≠ i ∧ (a, cs[j]'hj_lt) ∉ presentBigrams S := by simpa [hj_lt] using hjf.2
    have hgetD : cs.getD j a = cs[j]'hj_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    have hbj : cs[j]'hj_lt ∈ distinctChars S :=
      (mem_presentChars_iff S _).mp (List.getElem_mem hj_lt)
    have hfp := firstRunPos_spec S hbj
    refine ⟨rfl, a.isLt, rfl, by rw [hgetD]; exact hfp.1, by rw [hgetD]; exact hfp.2.1, rfl,
      j, hj_lt, hcond.1, hcond.2, hdec_j j hj_lt hcond.1⟩
  · intro j hj hne hnot
    rw [hrow, List.map_map, List.mem_map]
    refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩, hdec_j j hj hne⟩
    simp [hj, hne, hnot]

/-- `d2Quads S` faithfully represents `M2 S`. -/
theorem d2Quads_represents {σ : ℕ} (S : List (Fin σ)) :
    RepresentsMawSet S (M2 S) (d2Quads S) := by
  set cs := presentChars S
  have hnod := presentChars_nodup S
  have hmap_nod : ((d2Quads S).map (decodeQuad (rleNat S))).Nodup := by
    rw [d2Quads, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i hi => (d2RowQuads_spec S (List.mem_range.mp hi)).2.1, ?_⟩
    refine List.nodup_range.imp fun {i₁ i₂} hne => ?_
    intro rs hrs₁ hrs₂
    by_cases hi₁ : i₁ < cs.length
    · by_cases hi₂ : i₂ < cs.length
      · rw [List.mem_map] at hrs₁ hrs₂
        obtain ⟨q₁, hq₁, rfl⟩ := hrs₁
        obtain ⟨q₂, hq₂, hdec_eq⟩ := hrs₂
        obtain ⟨-, -, -, -, -, -, j₁, hj₁, -, -, hd₁⟩ :=
          (d2RowQuads_spec S hi₁).2.2.1 q₁ hq₁
        obtain ⟨-, -, -, -, -, -, j₂, hj₂, -, -, hd₂⟩ :=
          (d2RowQuads_spec S hi₂).2.2.1 q₂ hq₂
        rw [hd₁, hd₂] at hdec_eq
        have hlist := rleNat_injective hdec_eq
        simp only [List.cons.injEq] at hlist
        exact hne ((List.Nodup.getElem_inj_iff hnod).mp hlist.1).symm
      · have hnone : (presentChars S)[i₂]? = none :=
          List.getElem?_eq_none (by change cs.length ≤ i₂; omega)
        simp [d2RowQuads, hnone] at hrs₂
    · have hnone : (presentChars S)[i₁]? = none :=
        List.getElem?_eq_none (by change cs.length ≤ i₁; omega)
      simp [d2RowQuads, hnone] at hrs₁
  refine ⟨List.Nodup.of_map _ hmap_nod, hmap_nod, ?_, ?_, ?_⟩
  · intro q hq
    rw [d2Quads, List.mem_flatMap] at hq
    obtain ⟨i, hi, hqi⟩ := hq
    obtain ⟨-, hch, hk, hp1, hp2, hr1, -⟩ :=
      (d2RowQuads_spec S (List.mem_range.mp hi)).2.2.1 q hqi
    exact ⟨hch, by omega, hp2, by omega, fun _ => ⟨hp1, by omega⟩⟩
  · intro w
    rw [mem_M2_iff, isType2_iff_pair]
    constructor
    · rintro ⟨hmaw, a, b, hne, rfl⟩
      have ha : a ∈ distinctChars S := by
        rw [mem_distinctChars_iff]
        have hdl := (isMAW_iff_dropLast_tail.mp hmaw).2.2.1
        exact hdl.subset (by simp)
      have hb : b ∈ distinctChars S := by
        rw [mem_distinctChars_iff]
        have htl := (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
        exact htl.subset (by simp)
      have ha' : a ∈ cs := (mem_presentChars_iff S a).mpr ha
      have hb' : b ∈ cs := (mem_presentChars_iff S b).mpr hb
      rw [List.mem_iff_getElem] at ha' hb'
      obtain ⟨i, hi, rfl⟩ := ha'
      obtain ⟨j, hj, rfl⟩ := hb'
      have hne_ij : j ≠ i := fun h => hne (by subst h; rfl)
      have hnot : (cs[i]'hi, cs[j]'hj) ∉ presentBigrams S := by
        rw [← bigram_infix_iff_mem_presentBigrams S hne]
        exact hmaw.not_infix
      rw [d2Quads, List.map_flatMap, List.mem_flatMap]
      exact ⟨i, List.mem_range.mpr hi, (d2RowQuads_spec S hi).2.2.2 j hj hne_ij hnot⟩
    · intro hmem
      rw [d2Quads, List.map_flatMap, List.mem_flatMap] at hmem
      obtain ⟨i, hi, hri⟩ := hmem
      have hi_lt : i < cs.length := List.mem_range.mp hi
      rw [List.mem_map] at hri
      obtain ⟨q, hq, hdec⟩ := hri
      obtain ⟨-, -, -, -, -, -, j, hj, hne_ij, hnot, hd⟩ :=
        (d2RowQuads_spec S hi_lt).2.2.1 q hq
      have hweq : w = [cs[i]'hi_lt, cs[j]'hj] := rleNat_injective (hdec.symm.trans hd)
      have hne : cs[i]'hi_lt ≠ cs[j]'hj := fun h =>
        hne_ij ((List.Nodup.getElem_inj_iff hnod).mp h.symm)
      have haS : cs[i]'hi_lt ∈ S :=
        mem_distinctChars_iff.mp ((mem_presentChars_iff S _).mp (List.getElem_mem hi_lt))
      have hbS : cs[j]'hj ∈ S :=
        mem_distinctChars_iff.mp ((mem_presentChars_iff S _).mp (List.getElem_mem hj))
      refine ⟨?_, cs[i]'hi_lt, cs[j]'hj, hne, hweq⟩
      rw [hweq, isMAW_iff_dropLast_tail]
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · rwa [bigram_infix_iff_mem_presentBigrams S hne]
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem haS
        exact ⟨l₁, l₂, by simpa using hl.symm⟩
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hbS
        exact ⟨l₁, l₂, by simpa using hl.symm⟩
  · intro rs hrs
    rw [d2Quads, List.map_flatMap, List.mem_flatMap] at hrs
    obtain ⟨i, hi, hri⟩ := hrs
    have hi_lt : i < cs.length := List.mem_range.mp hi
    rw [List.mem_map] at hri
    obtain ⟨q, hq, rfl⟩ := hri
    obtain ⟨-, -, -, -, -, -, j, hj, hne_ij, hnot, hd⟩ :=
      (d2RowQuads_spec S hi_lt).2.2.1 q hq
    have hne : cs[i]'hi_lt ≠ cs[j]'hj := fun h =>
      hne_ij ((List.Nodup.getElem_inj_iff hnod).mp h.symm)
    have haS : cs[i]'hi_lt ∈ S :=
      mem_distinctChars_iff.mp ((mem_presentChars_iff S _).mp (List.getElem_mem hi_lt))
    have hbS : cs[j]'hj ∈ S :=
      mem_distinctChars_iff.mp ((mem_presentChars_iff S _).mp (List.getElem_mem hj))
    refine ⟨[cs[i]'hi_lt, cs[j]'hj], ?_, hd.symm⟩
    rw [mem_M2_iff, isType2_iff_pair]
    refine ⟨?_, cs[i]'hi_lt, cs[j]'hj, hne, rfl⟩
    rw [isMAW_iff_dropLast_tail]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · rwa [bigram_infix_iff_mem_presentBigrams S hne]
    · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem haS
      exact ⟨l₁, l₂, by simpa using hl.symm⟩
    · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hbS
      exact ⟨l₁, l₂, by simpa using hl.symm⟩

private theorem sum_d2AdjRow_le {σ : ℕ} (S : List (Fin σ)) :
    ((List.range (presentChars S).length).map (fun i => (d2AdjRow S i).length)).sum ≤
      rleSize S := by
  set cs := presentChars S
  have hnod := presentChars_nodup S
  let f : ℕ → List (Fin σ × Fin σ) := fun i =>
    if hi : i < cs.length then
      (d2AdjRow S i).map fun j => (cs[i]'hi, cs.getD j (cs[i]'hi))
    else []
  have hlen : ((List.range cs.length).map (fun i => (d2AdjRow S i).length)).sum =
      ((List.range cs.length).flatMap f).length := by
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi_lt : i < cs.length := List.mem_range.mp hi
    simp [f, hi_lt]
  have hnod_flat : ((List.range cs.length).flatMap f).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi_lt : i < cs.length := List.mem_range.mp hi
      simp only [f, hi_lt, ↓reduceDIte]
      have hadj : d2AdjRow S i = (List.range cs.length).filter fun j =>
          if hj : j < cs.length then j ≠ i ∧ (cs[i]'hi_lt, cs[j]'hj) ∈ presentBigrams S
          else false := by
        unfold d2AdjRow; rw [List.getElem?_eq_getElem hi_lt]
      rw [hadj]
      refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [List.mem_filter, List.mem_range] at hj₁ hj₂
      simp only [Prod.mk.injEq] at heq
      have h1 : cs.getD j₁ (cs[i]'hi_lt) = cs[j₁]'hj₁.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁.1, Option.getD_some]
      have h2 : cs.getD j₂ (cs[i]'hi_lt) = cs[j₂]'hj₂.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂.1, Option.getD_some]
      rw [h1, h2] at heq
      exact (List.Nodup.getElem_inj_iff hnod).mp heq.2
    · refine List.nodup_range.imp fun {i₁ i₂} hne => ?_
      intro p hp₁ hp₂
      by_cases hi₁ : i₁ < cs.length
      · by_cases hi₂ : i₂ < cs.length
        · simp only [f, hi₁, hi₂, ↓reduceDIte, List.mem_map] at hp₁ hp₂
          obtain ⟨j₁, -, h1⟩ := hp₁
          obtain ⟨j₂, -, h2⟩ := hp₂
          exact hne ((List.Nodup.getElem_inj_iff hnod).mp
            (congrArg Prod.fst (h1.trans h2.symm)))
        · simp [f, hi₂] at hp₂
      · simp [f, hi₁] at hp₁
  have hsub : ((List.range cs.length).flatMap f).toFinset ⊆ presentBigrams S := by
    intro p hp
    rw [List.mem_toFinset, List.mem_flatMap] at hp
    obtain ⟨i, hi, hpi⟩ := hp
    have hi_lt : i < cs.length := List.mem_range.mp hi
    simp only [f, hi_lt, ↓reduceDIte, List.mem_map] at hpi
    obtain ⟨j, hj, rfl⟩ := hpi
    have hadj : d2AdjRow S i = (List.range cs.length).filter fun j =>
        if hj : j < cs.length then j ≠ i ∧ (cs[i]'hi_lt, cs[j]'hj) ∈ presentBigrams S
        else false := by
      unfold d2AdjRow; rw [List.getElem?_eq_getElem hi_lt]
    rw [hadj, List.mem_filter, List.mem_range] at hj
    have hgetD : cs.getD j (cs[i]'hi_lt) = cs[j]'hj.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some]
    rw [hgetD]
    exact (by simpa [hj.1] using hj.2 : j ≠ i ∧ _).2
  rw [hlen, ← List.toFinset_card_of_nodup hnod_flat]
  exact (Finset.card_le_card hsub).trans (card_presentBigrams_le S)

private theorem presentChars_sq_le_of_M2_gt {σ : ℕ} (S : List (Fin σ))
    (hgt : rleSize S < (M2 S).card) :
    (presentChars S).length * (presentChars S).length ≤ 4 * (M2 S).card := by
  set cs := presentChars S
  set n := cs.length
  have hrow_sum : ∀ i < n, (d2AdjRow S i).length + (d2RowQuads S i).length = n - 1 := by
    intro i hi
    have hadj : d2AdjRow S i = (List.range n).filter fun j =>
        if hj : j < n then j ≠ i ∧ (cs[i]'hi, cs[j]'hj) ∈ presentBigrams S else false := by
      unfold d2AdjRow; rw [List.getElem?_eq_getElem hi]
    have hq : (d2RowQuads S i).length = ((List.range n).filter fun j =>
        if hj : j < n then j ≠ i ∧ (cs[i]'hi, cs[j]'hj) ∉ presentBigrams S else false).length := by
      unfold d2RowQuads; rw [List.getElem?_eq_getElem hi, List.length_map]
    rw [hadj, hq]
    let p : ℕ → Bool := fun j =>
      if hj : j < n then decide ((cs[i]'hi, cs[j]'hj) ∈ presentBigrams S) else false
    have h1 : ((List.range n).filter fun j =>
        if hj : j < n then j ≠ i ∧ (cs[i]'hi, cs[j]'hj) ∈ presentBigrams S else false) =
        ((List.range n).filter (· ≠ i)).filter p := by
      rw [List.filter_filter]
      refine List.filter_congr fun j hj => ?_
      have hj_lt : j < n := List.mem_range.mp hj
      simp [p, hj_lt, Bool.and_comm]
    have h2 : ((List.range n).filter fun j =>
        if hj : j < n then j ≠ i ∧ (cs[i]'hi, cs[j]'hj) ∉ presentBigrams S else false) =
        ((List.range n).filter (· ≠ i)).filter (fun j => !p j) := by
      rw [List.filter_filter]
      refine List.filter_congr fun j hj => ?_
      have hj_lt : j < n := List.mem_range.mp hj
      simp [p, hj_lt, Bool.and_comm]
    rw [h1, h2]
    have hsplit : ∀ (l : List ℕ) (f : ℕ → Bool),
        (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
      intro l f
      induction l with
      | nil => simp
      | cons x xs ih => cases hfx : f x <;> simp [hfx] <;> omega
    rw [hsplit]
    have hnod : ((List.range n).filter (· ≠ i)).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnod]
    have hset : ((List.range n).filter (· ≠ i)).toFinset = (Finset.range n).erase i := by
      ext x; simp [and_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]
  have hsum_all :
      ((List.range n).map (fun i => (d2AdjRow S i).length)).sum +
      ((List.range n).map (fun i => (d2RowQuads S i).length)).sum = n * (n - 1) := by
    have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map f).sum + (l.map g).sum = (l.map fun i => f i + g i).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons x xs ih => simp; omega
    rw [hadd]
    have hcongr : (List.range n).map (fun i => (d2AdjRow S i).length + (d2RowQuads S i).length) =
        List.replicate n (n - 1) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hrow_sum i (by simpa using hi₁)
    rw [hcongr, List.sum_replicate, smul_eq_mul]
  have hq_sum : ((List.range n).map (fun i => (d2RowQuads S i).length)).sum = (M2 S).card := by
    rw [← List.length_flatMap]
    exact (d2Quads_represents S).length_eq_card
  have hadj_le : ((List.range n).map (fun i => (d2AdjRow S i).length)).sum ≤ rleSize S :=
    sum_d2AdjRow_le S
  have hprod_le : n * (n - 1) ≤ 2 * (M2 S).card := by omega
  have hn2 : 2 ≤ n := by
    have hcard_le := card_M2_le S
    rw [← length_presentChars S] at hcard_le
    by_contra hlt
    have hn_le1 : n ≤ 1 := by omega
    have h0 : n * (n - 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn_le1 with h | h <;> simp [h]
    have hle0 : (M2 S).card ≤ 0 := by
      have hsq0 : n ^ 2 - n = n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simp [Nat.pow_two]; omega
      omega
    omega
  have hsq : n * n ≤ 2 * (n * (n - 1)) := by
    have : n ≤ 2 * (n - 1) := by omega
    calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n this
      _ = 2 * (n * (n - 1)) := by ring
  omega

/-- Flat adjacency table for Mode 1 of `𝒟₂`: concatenation over `i < σ'` of
`(d2AdjRow S i).length :: d2AdjRow S i`. -/
def d2AdjFlat {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  (List.range (presentChars S).length).flatMap fun i => (d2AdjRow S i).length :: d2AdjRow S i

/-- Mode-switched `O(m)`-word payload for `𝒟₂`:
- Mode `0` (`|ℳ₂| ≤ m`): `0 :: encodeExplicitPayload (d2Quads S)`.
- Mode `1` (`|ℳ₂| > m`): `[1, σ'] ++ charTable ++ posTable ++ d2AdjFlat S`. -/
def d2Payload {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  if (M2 S).card ≤ rleSize S then
    0 :: encodeExplicitPayload (d2Quads S)
  else
    [1, (presentChars S).length] ++
      (presentChars S).map Fin.val ++
      (presentChars S).map (firstRunPos S) ++
      d2AdjFlat S

/-- `d2Payload S` occupies at most `4 * m + 2` words (`O(m)` space) in both modes. -/
theorem length_d2Payload_le {σ : ℕ} (S : List (Fin σ)) :
    (d2Payload S).length ≤ 4 * rleSize S + 2 := by
  unfold d2Payload
  split_ifs with h
  · rw [List.length_cons, length_encodeExplicitPayload, (d2Quads_represents S).length_eq_card]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      d2AdjFlat, List.length_flatMap]
    have hsum : ((List.range (presentChars S).length).map
        (fun i => (d2AdjRow S i).length + 1)).sum =
        ((List.range (presentChars S).length).map (fun i => (d2AdjRow S i).length)).sum +
        (presentChars S).length := by
      have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ),
          (l.map fun i => f i + 1).sum = (l.map f).sum + l.length := by
        intro l f
        induction l with
        | nil => simp
        | cons x xs ih => simp; omega
      rw [hgen, List.length_range]
    rw [hsum]
    have hcs : (presentChars S).length ≤ rleSize S := by
      rw [length_presentChars]; exact card_distinctChars_le_rleSize S
    have hadj := sum_d2AdjRow_le S
    omega

private abbrev d2Zero : Fin 20 := 4
private abbrev d2One : Fin 20 := 5
private abbrev d2N : Fin 20 := 6
private abbrev d2CharBase : Fin 20 := 7
private abbrev d2PosBase : Fin 20 := 8
private abbrev d2AdjPtr : Fin 20 := 9
private abbrev d2I : Fin 20 := 10
private abbrev d2J : Fin 20 := 11
private abbrev d2A : Fin 20 := 12
private abbrev d2AdjCur : Fin 20 := 13
private abbrev d2AdjEnd : Fin 20 := 14
private abbrev d2Tmp : Fin 20 := 15
private abbrev d2P : Fin 20 := 16

private def d2InnerCode : Code .standard 20 := ram[
  while d2J < d2N do [
    if d2J = d2I then [
      d2Zero ← d2Zero
    ] else [
      if d2AdjCur < d2AdjEnd then [
        d2Tmp ← *d2AdjCur;
        if d2Tmp = d2J then [
          d2AdjCur ← d2AdjCur + d2One
        ] else [
          d2Tmp ← d2PosBase + d2J;
          d2P ← *d2Tmp;
          *regOut ← d2A;
          regOut ← regOut + d2One;
          *regOut ← d2Zero;
          regOut ← regOut + d2One;
          *regOut ← d2P;
          regOut ← regOut + d2One;
          *regOut ← d2One;
          regOut ← regOut + d2One
        ]
      ] else [
        d2Tmp ← d2PosBase + d2J;
        d2P ← *d2Tmp;
        *regOut ← d2A;
        regOut ← regOut + d2One;
        *regOut ← d2Zero;
        regOut ← regOut + d2One;
        *regOut ← d2P;
        regOut ← regOut + d2One;
        *regOut ← d2One;
        regOut ← regOut + d2One
      ]
    ];
    d2J ← d2J + d2One
  ]
]

private def d2Mode1Code : Code .standard 20 := ram[
  d2Zero ← #0;
  d2One ← #1;
  d2Tmp ← regIn + d2One;
  d2N ← *d2Tmp;
  d2Tmp ← #2;
  d2CharBase ← regIn + d2Tmp;
  d2PosBase ← d2CharBase + d2N;
  d2AdjPtr ← d2PosBase + d2N;
  d2I ← #0;
  while d2I < d2N do [
    d2Tmp ← d2CharBase + d2I;
    d2A ← *d2Tmp;
    d2Tmp ← *d2AdjPtr;
    d2AdjCur ← d2AdjPtr + d2One;
    d2AdjEnd ← d2AdjCur + d2Tmp;
    d2J ← #0;
    ⟪d2InnerCode⟫;
    d2AdjPtr ← d2AdjEnd;
    d2I ← d2I + d2One
  ]
]

/-- Word-RAM subroutine for `𝒟₂` (Lemma 15): dispatches on mode `0` (`emitExplicitCode`) or
mode `1` (parallel complement scan over the bigram trie `d2Mode1Code`). -/
def d2Code : Code .standard 20 := ram[
  d2Zero ← #0;
  d2One ← #1;
  d2Tmp ← *regIn;
  if d2Tmp = d2Zero then [
    regIn ← regIn + d2One;
    ⟪emitExplicitCode⟫
  ] else [
    ⟪d2Mode1Code⟫
  ]
]

/-- Compiled standalone Word-RAM program for Lemma 15 (`M2_expression`). -/
def d2Program : Program .standard 20 :=
  standaloneProgram d2Code

private theorem sorted_filter_prefix {n : ℕ} (p : ℕ → Bool) (j : ℕ) :
    let L := (List.range n).filter p
    let idx := (L.filter (· < j)).length
    idx ≤ L.length ∧
    (∀ (_ : j < n), p j = true → ∃ hlt : idx < L.length, L[idx]'hlt = j) ∧
    (∀ (_ : j < n), p j = false → ∀ hlt : idx < L.length, L[idx]'hlt ≠ j) := by
  intro L idx
  have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter p
  have hidx_le : idx ≤ L.length := List.length_filter_le _ _
  have hfilt_eq : L.filter (· < j) = L.take idx := by
    have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) →
        l.filter (· < j) = l.take (l.filter (· < j)).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hp
        rw [List.pairwise_cons] at hp
        by_cases hx : x < j
        · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.length_cons,
            List.take_succ_cons]
          congr 1; exact ih hp.2
        · have hemp : xs.filter (· < j) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [decide_eq_true_eq]
            have := hp.1 y hy; omega
          simp [hx, hemp]
    exact hgen L hsorted
  have hlt_all : ∀ t (ht : t < idx), L[t]'(by omega) < j := by
    intro t ht
    have hlen_t : t < (L.take idx).length := by simp; omega
    have hmem : L[t]'(by omega) ∈ L.take idx := by
      have : (L.take idx)[t]'hlen_t = L[t]'(by omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem hlen_t
    rw [← hfilt_eq, List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2
  have hge_all : ∀ t (ht : idx ≤ t) (ht' : t < L.length), j ≤ L[t]'ht' := by
    intro t ht ht'
    by_contra hlt; push Not at hlt
    have hmem : L[t]'ht' ∈ L.take idx := by
      rw [← hfilt_eq]; exact List.mem_filter.mpr ⟨List.getElem_mem ht', decide_eq_true hlt⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨u, hu, heq⟩ := hmem
    simp only [List.length_take, Nat.min_eq_left hidx_le] at hu
    rw [List.getElem_take] at heq
    have := (List.pairwise_iff_getElem.mp hsorted) u t (by omega) ht' (by omega)
    rw [heq] at this; omega
  refine ⟨hidx_le, ?_, ?_⟩
  · intro hj hpj
    have hmemL : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hpj⟩
    rw [List.mem_iff_getElem] at hmemL
    obtain ⟨t, ht, hLt⟩ := hmemL
    have ht_ge : idx ≤ t := by
      by_contra hlt; have := hlt_all t (by omega); omega
    have ht_eq : t = idx := by
      by_contra hne
      have := (List.pairwise_iff_getElem.mp hsorted) idx t (by omega) ht (by omega)
      have := hge_all idx le_rfl (by omega)
      omega
    subst ht_eq
    exact ⟨ht, hLt⟩
  · intro hj hpj hlt heq
    have hmem : L[idx]'hlt ∈ L := List.getElem_mem hlt
    rw [heq, List.mem_filter] at hmem
    rw [hpj] at hmem; simp at hmem

private theorem d2InnerCode_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {i posBase adjBase outCur : ℕ} (hi : i < (presentChars S).length)
    (h0 : x.regs d2Zero = 0) (h1 : x.regs d2One = 1)
    (hn : x.regs d2N = (presentChars S).length)
    (hposB : x.regs d2PosBase = posBase)
    (hiReg : x.regs d2I = i)
    (hjReg : x.regs d2J = 0)
    (haReg : x.regs d2A = ((presentChars S)[i]'hi).val)
    (hcurReg : x.regs d2AdjCur = adjBase)
    (hendReg : x.regs d2AdjEnd = adjBase + (d2AdjRow S i).length)
    (houtReg : x.regs regOut = outCur)
    (hposHold : Block.HoldsList posBase ((presentChars S).map (firstRunPos S)) x.mem)
    (hadjHold : Block.HoldsList adjBase (d2AdjRow S i) x.mem)
    (hdisjPos : posBase + (presentChars S).length ≤ outCur)
    (hdisjAdj : adjBase + (d2AdjRow S i).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * (d2RowQuads S i).length)) :
    ∃ y, ExecWithin w d2InnerCode x y (28 * (presentChars S).length + 2) ∧
      y.regs regOut = outCur + 4 * (d2RowQuads S i).length ∧
      y.regs d2Zero = 0 ∧ y.regs d2One = 1 ∧
      y.regs d2N = (presentChars S).length ∧
      y.regs d2CharBase = x.regs d2CharBase ∧
      y.regs d2PosBase = posBase ∧
      y.regs d2AdjPtr = x.regs d2AdjPtr ∧
      y.regs d2AdjEnd = adjBase + (d2AdjRow S i).length ∧
      y.regs d2I = i ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d2RowQuads S i)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (d2RowQuads S i).length ≤ addr →
        y.mem addr = x.mem addr) := by
  set cs := presentChars S
  set n := cs.length
  set a := cs[i]'hi
  let pAdj : ℕ → Bool := fun j =>
    if hj : j < n then decide (j ≠ i ∧ (a, cs[j]'hj) ∈ presentBigrams S) else false
  let pMaw : ℕ → Bool := fun j =>
    if hj : j < n then decide (j ≠ i ∧ (a, cs[j]'hj) ∉ presentBigrams S) else false
  have hadj_eq : d2AdjRow S i = (List.range n).filter pAdj := by
    unfold d2AdjRow; rw [List.getElem?_eq_getElem hi]
  have hrow_eq : d2RowQuads S i = ((List.range n).filter pMaw).map
      fun j => ⟨a.val, 0, firstRunPos S (cs.getD j a), 1⟩ := by
    unfold d2RowQuads; rw [List.getElem?_eq_getElem hi]
  let idxOf (j : ℕ) : ℕ := ((d2AdjRow S i).filter (· < j)).length
  let emitted (j : ℕ) : List MawQuad :=
    ((List.range j).filter pMaw).map fun t => ⟨a.val, 0, firstRunPos S (cs.getD t a), 1⟩
  have hemitted_le : ∀ j ≤ n, (emitted j).length ≤ (d2RowQuads S i).length := by
    intro j hj
    rw [hrow_eq]; simp only [emitted, List.length_map]
    have hsplit : List.range n = List.range j ++ (List.range (n - j)).map (j + ·) := by
      have := @List.range_add j (n - j)
      simpa only [Nat.add_sub_cancel' hj] using this
    rw [hsplit, List.filter_append, List.length_append]
    omega
  have hidx_step : ∀ j (hj : j < n),
      (pAdj j = true → idxOf (j + 1) = idxOf j + 1) ∧
      (pAdj j = false → idxOf (j + 1) = idxOf j) := by
    intro j hj
    have hpref := sorted_filter_prefix (n := n) pAdj j
    have hsorted : (d2AdjRow S i).Pairwise (· < ·) := by
      rw [hadj_eq]; exact List.pairwise_lt_range.filter pAdj
    have hfilt_eq : ∀ k, (d2AdjRow S i).filter (· < k) = (d2AdjRow S i).take (idxOf k) := by
      intro k
      have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) →
          l.filter (· < k) = l.take (l.filter (· < k)).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons u us ih =>
          intro hp
          rw [List.pairwise_cons] at hp
          by_cases hu : u < k
          · simp only [List.filter_cons, decide_eq_true hu, ↓reduceIte, List.length_cons,
              List.take_succ_cons]
            congr 1; exact ih hp.2
          · have hemp : us.filter (· < k) = [] := by
              rw [List.filter_eq_nil_iff]
              intro v hv; simp only [decide_eq_true_eq]
              have := hp.1 v hv; omega
            simp [hu, hemp]
      exact hgen (d2AdjRow S i) hsorted
    have hidx_eq_f : idxOf j = (((List.range n).filter pAdj).filter (· < j)).length := by
      simp only [idxOf, hadj_eq]
    have hlt_all : ∀ k t (ht : t < idxOf k), (d2AdjRow S i)[t]'(by
        have hle_k : idxOf k ≤ (d2AdjRow S i).length := List.length_filter_le _ _; omega) < k := by
      intro k t ht
      have hle_k : idxOf k ≤ (d2AdjRow S i).length := List.length_filter_le _ _
      have hlen_t : t < ((d2AdjRow S i).take (idxOf k)).length := by simp; omega
      have hmem : (d2AdjRow S i)[t]'(by omega) ∈ (d2AdjRow S i).take (idxOf k) := by
        have : ((d2AdjRow S i).take (idxOf k))[t]'hlen_t =
            (d2AdjRow S i)[t]'(by omega) := List.getElem_take
        rw [← this]; exact List.getElem_mem hlen_t
      rw [← hfilt_eq k, List.mem_filter] at hmem
      exact of_decide_eq_true hmem.2
    have hge_all : ∀ k t (ht : idxOf k ≤ t) (ht' : t < (d2AdjRow S i).length),
        k ≤ (d2AdjRow S i)[t]'ht' := by
      intro k t ht ht'
      by_contra hlt; push Not at hlt
      have hmem : (d2AdjRow S i)[t]'ht' ∈ (d2AdjRow S i).take (idxOf k) := by
        rw [← hfilt_eq k]
        exact List.mem_filter.mpr ⟨List.getElem_mem ht', decide_eq_true hlt⟩
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨u, hu, heq⟩ := hmem
      have hle_k : idxOf k ≤ (d2AdjRow S i).length := List.length_filter_le _ _
      simp only [List.length_take, Nat.min_eq_left hle_k] at hu
      rw [List.getElem_take] at heq
      have := (List.pairwise_iff_getElem.mp hsorted) u t (by omega) ht' (by omega)
      rw [heq] at this; omega
    constructor
    · intro hpj
      obtain ⟨hlt, hget⟩ := hpref.2.1 hj hpj
      have hlt' : idxOf j < (d2AdjRow S i).length := by rwa [hadj_eq, hidx_eq_f]
      have hget' : (d2AdjRow S i)[idxOf j]'hlt' = j := by
        simpa only [hadj_eq, hidx_eq_f] using hget
      have hge1 : idxOf j + 1 ≤ idxOf (j + 1) := by
        by_contra hlt1
        have := hge_all (j + 1) (idxOf j) (by omega) hlt'
        omega
      have hle1 : idxOf (j + 1) ≤ idxOf j + 1 := by
        by_contra hgt1
        have hlt_p := hlt_all (j + 1) (idxOf j + 1) (by omega)
        have hle_j1 : idxOf (j + 1) ≤ (d2AdjRow S i).length := List.length_filter_le _ _
        have := (List.pairwise_iff_getElem.mp hsorted) (idxOf j) (idxOf j + 1) hlt' (by omega)
          (by omega)
        omega
      omega
    · intro hpj
      have hne := hpref.2.2 hj hpj
      have hge1 : idxOf j ≤ idxOf (j + 1) := by
        by_contra hlt1
        have hle_j : idxOf j ≤ (d2AdjRow S i).length := List.length_filter_le _ _
        have := hge_all (j + 1) (idxOf (j + 1)) le_rfl (by omega)
        have := hlt_all j (idxOf (j + 1)) (by omega)
        omega
      have hle1 : idxOf (j + 1) ≤ idxOf j := by
        by_contra hgt1
        have hle_j1 : idxOf (j + 1) ≤ (d2AdjRow S i).length := List.length_filter_le _ _
        have hlt_p := hlt_all (j + 1) (idxOf j) (by omega)
        have hge_p := hge_all j (idxOf j) le_rfl (by omega)
        have hlt_f : (((List.range n).filter pAdj).filter (· < j)).length <
            ((List.range n).filter pAdj).length := by
          rw [← hidx_eq_f, ← hadj_eq]; omega
        have hne_p : (d2AdjRow S i)[idxOf j]'(by omega) ≠ j := by
          simpa only [hadj_eq, hidx_eq_f] using hne hlt_f
        omega
      omega
  have hem_step : ∀ j (hj : j < n),
      (pMaw j = true →
        emitted (j + 1) = emitted j ++ [⟨a.val, 0, firstRunPos S (cs[j]'hj), 1⟩]) ∧
      (pMaw j = false → emitted (j + 1) = emitted j) := by
    intro j hj
    have hgetD : cs.getD j a = cs[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    constructor
    · intro hpm
      simp only [emitted, List.range_succ, List.filter_append, List.filter_cons_of_pos hpm,
        List.filter_nil, List.map_append, List.map_cons, List.map_nil, hgetD]
    · intro hpm
      simp [emitted, List.range_succ, List.filter_append, hpm]
  let I (y : Data 20) : Prop :=
    ∃ j ≤ n,
      y.regs d2J = j ∧
      y.regs d2AdjCur = adjBase + idxOf j ∧
      y.regs regOut = outCur + 4 * (emitted j).length ∧
      y.regs d2Zero = 0 ∧ y.regs d2One = 1 ∧
      y.regs d2N = n ∧
      y.regs d2CharBase = x.regs d2CharBase ∧
      y.regs d2PosBase = posBase ∧
      y.regs d2AdjPtr = x.regs d2AdjPtr ∧
      y.regs d2AdjEnd = adjBase + (d2AdjRow S i).length ∧
      y.regs d2I = i ∧
      y.regs d2A = a.val ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (emitted j)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (emitted j).length ≤ addr → y.mem addr = x.mem addr)
  apply WP.exists_execWithin
  unfold d2InnerCode
  refine WP.of_spec (ExecWithin.loop_invariant (T := 26) I (fun y => n - y.regs d2J) ?_ ?_) ?_
  · rintro y ⟨j, hjn, hyj, hycur, hyout, hy0, hy1, hyn, hych, hypos, hyap, hyend, hyi, hya,
      hyscr, hyhdr, hyhold, hymem⟩ hc
    have hjlt : j < n := by simp only [Cond.holds_lt, hyj, hyn] at hc; exact hc
    have hidx_le : idxOf j ≤ (d2AdjRow S i).length := List.length_filter_le _ _
    have hem_le := hemitted_le j hjn
    have hidx_eq_f : idxOf j = (((List.range n).filter pAdj).filter (· < j)).length := by
      simp only [idxOf, hadj_eq]
    by_cases hji : j = i
    · have hpA : pAdj j = false := by simp [pAdj, hji]
      have hpM : pMaw j = false := by simp [pMaw, hji]
      wram_exec [hyj, hyi, hy0, hy1, hji]
      refine ⟨⟨j + 1, by omega, by wram_simp [hji], by wram_simp [(hidx_step j hjlt).2 hpA, hycur],
        by wram_simp [(hem_step j hjlt).2 hpM, hyout], by wram_simp [hy0], by wram_simp [hy1],
        by wram_simp [hyn], by wram_simp [hych], by wram_simp [hypos], by wram_simp [hyap],
        by wram_simp [hyend], by wram_simp [hyi], by wram_simp [hya], by wram_simp [hyscr],
        by wram_simp [hyhdr], by rw [(hem_step j hjlt).2 hpM]; exact hyhold,
        fun addr had => hymem addr (by rw [(hem_step j hjlt).2 hpM] at had; exact had)⟩,
        by wram_simp [hji]; omega⟩
    · by_cases hbig : (a, cs[j]'hjlt) ∈ presentBigrams S
      · have hpA : pAdj j = true := by simp [pAdj, hjlt, hji, hbig]
        have hpM : pMaw j = false := by simp [pMaw, hjlt, hji, hbig]
        have hpref := (sorted_filter_prefix pAdj j).2.1 hjlt hpA
        obtain ⟨hlt_idx, hget_idx⟩ := hpref
        have hlt_idx' : idxOf j < (d2AdjRow S i).length := by rwa [hadj_eq, hidx_eq_f]
        have hget_idx' : (d2AdjRow S i)[idxOf j]'hlt_idx' = j := by
          simpa only [hadj_eq, hidx_eq_f] using hget_idx
        have hmem_adj : y.mem (adjBase + idxOf j) = j := by
          rw [hymem _ (Or.inl (by omega))]
          have := hadjHold.get (idxOf j) hlt_idx'
          rwa [hget_idx'] at this
        wram_exec [hyj, hyi, hy1, hycur, hyend, hji, hmem_adj]
        refine ⟨⟨j + 1, by omega, by wram_simp,
          by wram_simp [(hidx_step j hjlt).1 hpA]; omega,
          by wram_simp [(hem_step j hjlt).2 hpM, hyout], by wram_simp [hy0], by wram_simp [hy1],
          by wram_simp [hyn], by wram_simp [hych], by wram_simp [hypos], by wram_simp [hyap],
          by wram_simp [hyend], by wram_simp [hyi], by wram_simp [hya], by wram_simp [hyscr],
          by wram_simp [hyhdr], by rw [(hem_step j hjlt).2 hpM]; exact hyhold,
          fun addr had => hymem addr (by rw [(hem_step j hjlt).2 hpM] at had; exact had)⟩,
          by wram_simp; omega⟩
      · have hpA : pAdj j = false := by simp [pAdj, hjlt, hji, hbig]
        have hpM : pMaw j = true := by simp [pMaw, hjlt, hji, hbig]
        have hem_succ := (hem_step j hjlt).1 hpM
        have hem_len1 : (emitted (j + 1)).length = (emitted j).length + 1 := by
          rw [hem_succ, List.length_append, List.length_singleton]
        have hem_le1 : (emitted j).length + 1 ≤ (d2RowQuads S i).length := by
          rw [← hem_len1]; exact hemitted_le (j + 1) (by omega)
        have hmem_pos : y.mem (posBase + j) = firstRunPos S (cs[j]'hjlt) := by
          rw [hymem _ (Or.inl (by omega))]
          have := hposHold.get j (by simp only [List.length_map]; exact hjlt)
          simpa [cs] using this
        by_cases hlt_idx' : idxOf j < (d2AdjRow S i).length
        · have hne_idx : (d2AdjRow S i)[idxOf j]'hlt_idx' ≠ j := by
            have hlt_f : (((List.range n).filter pAdj).filter (· < j)).length <
                ((List.range n).filter pAdj).length := by rwa [← hadj_eq]
            have := (sorted_filter_prefix pAdj j).2.2 hjlt hpA hlt_f
            simpa only [hadj_eq, hidx_eq_f] using this
          have hmem_adj : y.mem (adjBase + idxOf j) = (d2AdjRow S i)[idxOf j]'hlt_idx' := by
            rw [hymem _ (Or.inl (by omega))]; exact hadjHold.get (idxOf j) hlt_idx'
          wram_exec [hyj, hyi, hy0, hy1, hycur, hyend, hypos, hya, hyout, hji, hmem_adj,
            hne_idx, hmem_pos]
          refine ⟨⟨j + 1, by omega, by wram_simp,
            by wram_simp [(hidx_step j hjlt).2 hpA, hycur],
            by wram_simp [hem_len1]; omega, by wram_simp [hy0], by wram_simp [hy1],
            by wram_simp [hyn], by wram_simp [hych], by wram_simp [hypos], by wram_simp [hyap],
            by wram_simp [hyend], by wram_simp [hyi], by wram_simp [hya], by wram_simp [hyscr],
            by wram_simp [hyhdr], ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
          · rw [hem_succ]; wram_simp
            have hq := holdsList_append_quad hyhold ⟨a.val, 0, firstRunPos S (cs[j]'hjlt), 1⟩
            refine hq.frame fun addr ha1 ha2 => ?_
            rw [show outCur + 4 * (emitted j).length + 1 + 1 =
                outCur + 4 * (emitted j).length + 2 by omega,
              show outCur + 4 * (emitted j).length + 2 + 1 =
                outCur + 4 * (emitted j).length + 3 by omega]
          · wram_simp; exact hymem addr (by rw [hem_len1] at had; omega)
        · have hidx_eq : idxOf j = (d2AdjRow S i).length := by omega
          wram_exec [hyj, hyi, hy0, hy1, hycur, hyend, hypos, hya, hyout, hji, hidx_eq, hmem_pos]
          refine ⟨⟨j + 1, by omega, by wram_simp,
            by wram_simp [(hidx_step j hjlt).2 hpA, hycur],
            by wram_simp [hem_len1]; omega, by wram_simp [hy0], by wram_simp [hy1],
            by wram_simp [hyn], by wram_simp [hych], by wram_simp [hypos], by wram_simp [hyap],
            by wram_simp [hyend], by wram_simp [hyi], by wram_simp [hya], by wram_simp [hyscr],
            by wram_simp [hyhdr], ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
          · rw [hem_succ]; wram_simp
            have hq := holdsList_append_quad hyhold ⟨a.val, 0, firstRunPos S (cs[j]'hjlt), 1⟩
            refine hq.frame fun addr ha1 ha2 => ?_
            rw [show outCur + 4 * (emitted j).length + 1 + 1 =
                outCur + 4 * (emitted j).length + 2 by omega,
              show outCur + 4 * (emitted j).length + 2 + 1 =
                outCur + 4 * (emitted j).length + 3 by omega]
          · wram_simp; exact hymem addr (by rw [hem_len1] at had; omega)
  · have hidx0 : idxOf 0 = 0 := by simp [idxOf]
    have hem0 : emitted 0 = [] := by simp [emitted]
    refine ⟨0, Nat.zero_le n, hjReg, by simp [hidx0, hcurReg], by simp [hem0, houtReg],
      h0, h1, hn, rfl, hposB, rfl, hendReg, hiReg, haReg, rfl, rfl,
      by simpa [hem0, encodeQuads_nil] using Block.holdsList_nil outCur x.mem, fun _ _ => rfl⟩
  · rintro y ⟨⟨j, hjn, hyj, -, hyout, hy0, hy1, hyn, hych, hypos, hyap, hyend, hyi, -,
      hyscr, hyhdr, hyhold, hymem⟩, hnc⟩
    have hj_eq : j = n := by simp only [Cond.holds_lt, hyj, hyn, not_lt] at hnc; omega
    have hem_n : emitted n = d2RowQuads S i := hrow_eq.symm
    rw [hj_eq, hem_n] at hyout hyhold hymem
    refine ⟨by rw [hjReg]; omega, hyout, hy0, hy1, hyn, hych, hypos, hyap, hyend, hyi,
      hyscr, hyhdr, hyhold, hymem⟩

private theorem d2Mode1Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase outCur : ℕ}
    (hgt : rleSize S < (M2 S).card)
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d2Payload S) x.mem)
    (hdisj : inBase + (d2Payload S).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * (M2 S).card))
    (hfit2 : Fits w 2) :
    ∃ y, ExecWithin w d2Mode1Code x y (170 * (M2 S).card + 12) ∧
      y.regs regOut = outCur + 4 * (M2 S).card ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d2Quads S)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (M2 S).card ≤ addr → y.mem addr = x.mem addr) := by
  set cs := presentChars S
  set n := cs.length
  have hn_eq : (presentChars S).length = n := rfl
  have hpay_eq : d2Payload S =
      [1, n] ++ cs.map Fin.val ++ cs.map (firstRunPos S) ++ d2AdjFlat S := by
    unfold d2Payload; simp only [show ¬((M2 S).card ≤ rleSize S) by omega, ↓reduceIte]; rfl
  rw [hpay_eq] at hhold hdisj
  have hsplit1 := Block.holdsList_append_iff.mp hhold
  have hsplit2 := Block.holdsList_append_iff.mp hsplit1.1
  have hsplit3 := Block.holdsList_append_iff.mp hsplit2.1
  have hmem1 : x.mem (inBase + 1) = n := hsplit3.1.get 1 (by simp)
  have hcharHold : Block.HoldsList (inBase + 2) (cs.map Fin.val) x.mem := by
    convert hsplit3.2 using 1
  have hposHold : Block.HoldsList (inBase + 2 + n) (cs.map (firstRunPos S)) x.mem := by
    convert hsplit2.2 using 1; simp [n]; omega
  have hadjFlatHold : Block.HoldsList (inBase + 2 + n + n) (d2AdjFlat S) x.mem := by
    convert hsplit1.2 using 1; simp [n]; omega
  have hlen_pay : ([1, n] ++ cs.map Fin.val ++ cs.map (firstRunPos S) ++ d2AdjFlat S).length =
      2 + n + n + (d2AdjFlat S).length := by simp [n]; omega
  let adjOff (i : ℕ) : ℕ :=
    ((List.range i).flatMap fun t => (d2AdjRow S t).length :: d2AdjRow S t).length
  let prefQuads (i : ℕ) : List MawQuad := (List.range i).flatMap (d2RowQuads S)
  have hadj_slice : ∀ i (hi : i < n),
      adjOff (i + 1) = adjOff i + 1 + (d2AdjRow S i).length ∧
      adjOff (i + 1) ≤ (d2AdjFlat S).length ∧
      Block.HoldsList (inBase + 2 + n + n + adjOff i)
        ((d2AdjRow S i).length :: d2AdjRow S i) x.mem := by
    intro i hi
    have hstep_off : adjOff (i + 1) = adjOff i + 1 + (d2AdjRow S i).length := by
      simp only [adjOff, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_cons]
      omega
    have hsplit_r : List.range n =
        List.range i ++ (i :: (List.range (n - i - 1)).map (i + 1 + ·)) := by
      have h1 := @List.range_add i (n - i)
      rw [Nat.add_sub_cancel' (by omega : i ≤ n)] at h1
      have h2 : n - i = 1 + (n - i - 1) := by omega
      rw [h1, h2, @List.range_add 1 (n - i - 1), List.map_append, List.range_one,
        List.map_singleton, Nat.add_zero, List.singleton_append, List.map_map]
      simp only [Function.comp_def, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hflat_split : d2AdjFlat S =
        ((List.range i).flatMap fun t => (d2AdjRow S t).length :: d2AdjRow S t) ++
        (((d2AdjRow S i).length :: d2AdjRow S i) ++
          ((List.range (n - i - 1)).map (i + 1 + ·)).flatMap
            fun t => (d2AdjRow S t).length :: d2AdjRow S t) := by
      unfold d2AdjFlat
      rw [hn_eq, hsplit_r, List.flatMap_append, List.flatMap_cons]
    have hlen_le : adjOff (i + 1) ≤ (d2AdjFlat S).length := by
      rw [hstep_off, hflat_split, List.length_append, List.length_append, List.length_cons]
      change adjOff i + 1 + (d2AdjRow S i).length ≤ adjOff i + ((d2AdjRow S i).length + 1 + _)
      omega
    rw [hflat_split] at hadjFlatHold
    have hs1 := (Block.holdsList_append_iff.mp hadjFlatHold).2
    have hs2 := (Block.holdsList_append_iff.mp hs1).1
    exact ⟨hstep_off, hlen_le, hs2⟩
  have hpref_le : ∀ i ≤ n, (prefQuads i).length ≤ (M2 S).card := by
    intro i hi
    have hcard_q : (d2Quads S).length = (M2 S).card := (d2Quads_represents S).length_eq_card
    rw [← hcard_q]; unfold d2Quads prefQuads
    have hsplit_r : List.range n = List.range i ++ (List.range (n - i)).map (i + ·) := by
      have := @List.range_add i (n - i)
      simpa only [Nat.add_sub_cancel' hi] using this
    rw [hn_eq, hsplit_r, List.flatMap_append, List.length_append]
    omega
  have hsq : n * n ≤ 4 * (M2 S).card := presentChars_sq_le_of_M2_gt S hgt
  have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
  apply WP.exists_execWithin
  unfold d2Mode1Code
  wram_exec [hin, hout, hmem1]
  let I (y : Data 20) : Prop :=
    ∃ i ≤ n,
      y.regs d2I = i ∧
      y.regs d2N = n ∧
      y.regs d2Zero = 0 ∧ y.regs d2One = 1 ∧
      y.regs d2CharBase = inBase + 2 ∧
      y.regs d2PosBase = inBase + 2 + n ∧
      y.regs d2AdjPtr = inBase + 2 + n + n + adjOff i ∧
      y.regs regOut = outCur + 4 * (prefQuads i).length ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (prefQuads i)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (prefQuads i).length ≤ addr → y.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_invariant (T := 28 * n + 11) I (fun y => n - y.regs d2I)
    ?_ ?_) ?_
  · rintro y ⟨i, hin_le, hyi, hyn, hy0, hy1, hych, hypos, hyap, hyout, hyscr, hyhdr,
      hyhold, hymem⟩ hc
    have hilt : i < n := by simp only [Cond.holds_lt, hyi, hyn] at hc; exact hc
    obtain ⟨hoff_step, hoff_le, hrow_hold⟩ := hadj_slice i hilt
    have hpref_succ : prefQuads (i + 1) = prefQuads i ++ d2RowQuads S i := by
      simp [prefQuads, List.range_succ, List.flatMap_append]
    have hpref_le1 : (prefQuads i).length + (d2RowQuads S i).length ≤ (M2 S).card := by
      have := hpref_le (i + 1) (by omega)
      rwa [hpref_succ, List.length_append] at this
    have hmem_a : y.mem (inBase + 2 + i) = (cs[i]'hilt).val := by
      rw [hymem _ (Or.inl (by omega))]
      have := hcharHold.get i (by simp only [List.length_map]; exact hilt)
      simpa [cs] using this
    have hmem_deg : y.mem (inBase + 2 + n + n + adjOff i) = (d2AdjRow S i).length := by
      rw [hymem _ (Or.inl (by omega))]
      exact (Block.holdsList_cons_iff.mp hrow_hold).1
    have hadj_hold_x : Block.HoldsList (inBase + 2 + n + n + adjOff i + 1) (d2AdjRow S i) x.mem :=
      (Block.holdsList_cons_iff.mp hrow_hold).2
    wram_exec [hyi, hyn, hy0, hy1, hych, hypos, hyap, hyout, hmem_a, hmem_deg]
    apply WP.name; intro s hs
    have hs0 : s.regs d2Zero = 0 := by rw [hs]; wram_simp [hy0]
    have hs1 : s.regs d2One = 1 := by rw [hs]; wram_simp [hy1]
    have hsn : s.regs d2N = n := by rw [hs]; wram_simp [hyn]
    have hsch : s.regs d2CharBase = inBase + 2 := by rw [hs]; wram_simp [hych]
    have hspos : s.regs d2PosBase = inBase + 2 + n := by rw [hs]; wram_simp [hypos]
    have hsi : s.regs d2I = i := by rw [hs]; wram_simp [hyi]
    have hsj : s.regs d2J = 0 := by rw [hs]; wram_simp
    have hsa : s.regs d2A = (cs[i]'hilt).val := by rw [hs]; wram_simp
    have hscur : s.regs d2AdjCur = inBase + 2 + n + n + adjOff i + 1 := by rw [hs]; wram_simp
    have hsend : s.regs d2AdjEnd = inBase + 2 + n + n + adjOff i + 1 + (d2AdjRow S i).length := by
      rw [hs]; wram_simp
    have hsout : s.regs regOut = outCur + 4 * (prefQuads i).length := by rw [hs]; wram_simp [hyout]
    have hs_mem : s.mem = y.mem := by rw [hs]; wram_simp
    have hsposH : Block.HoldsList (inBase + 2 + n) (cs.map (firstRunPos S)) s.mem := by
      rw [hs_mem]
      refine hposHold.frame fun addr ha1 ha2 => ?_
      rw [List.length_map] at ha2
      exact hymem addr (Or.inl (by omega))
    have hsadjH : Block.HoldsList (inBase + 2 + n + n + adjOff i + 1) (d2AdjRow S i) s.mem := by
      rw [hs_mem]
      exact hadj_hold_x.frame fun addr ha1 ha2 => hymem addr (Or.inl (by omega))
    obtain ⟨z, hz_exec, hz_out, hz0, hz1, hzn, hzch, hzpos, hzap, hzend, hzi, hzscr, hzhdr,
        hzhold, hzmem⟩ :=
      d2InnerCode_exec hilt hs0 hs1 hsn hspos hsi hsj hsa hscur hsend hsout hsposH hsadjH
        (by omega) (by omega) (hfit.of_le (by omega))
    refine WP.of_execWithin hz_exec ?_
    wram_exec [hz_out, hz0, hz1, hzn, hzch, hzpos, hzend, hzi]
    refine ⟨⟨i + 1, by omega, by wram_simp, by wram_simp [hzn, hn_eq], by wram_simp [hz0],
      by wram_simp [hz1], by wram_simp [hzch, hsch], by wram_simp [hzpos],
      by wram_simp [hoff_step]; omega,
      by wram_simp [hpref_succ, List.length_append]; omega,
      by wram_simp [hzscr, hs, hyscr], by wram_simp [hzhdr, hs, hyhdr], ?_, fun addr had => ?_⟩,
      by wram_simp; omega⟩
    · rw [hpref_succ, encodeQuads_append]
      wram_simp
      have hy_pref : Block.HoldsList outCur (encodeQuads (prefQuads i)) z.mem := by
        refine hyhold.frame fun addr ha1 ha2 => ?_
        rw [length_encodeQuads] at ha2
        rw [hzmem addr (Or.inl ha2), hs_mem]
      exact hy_pref.append (by rw [length_encodeQuads]; exact hzhold)
    · rw [hpref_succ, List.length_append] at had
      wram_simp
      rw [hzmem addr (by omega), hs_mem]
      exact hymem addr (by omega)
  · have hoff0 : adjOff 0 = 0 := by simp [adjOff]
    have hpref0 : prefQuads 0 = [] := by simp [prefQuads]
    refine ⟨0, Nat.zero_le n, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hoff0], by wram_simp [hpref0, hout]; simp,
      by wram_simp, by wram_simp,
      by simpa [hpref0, encodeQuads_nil] using Block.holdsList_nil outCur x.mem, fun _ _ => rfl⟩
  · rintro y ⟨⟨i, hin_le, hyi, hyn, -, -, -, -, -, hyout, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩
    have hi_eq : i = n := by simp only [Cond.holds_lt, hyi, hyn, not_lt] at hnc; omega
    have hcard_q : (d2Quads S).length = (M2 S).card := (d2Quads_represents S).length_eq_card
    have hpref_n : prefQuads n = d2Quads S := rfl
    rw [hi_eq, hpref_n, hcard_q] at hyout hymem
    rw [hi_eq, hpref_n] at hyhold
    refine ⟨?_, hyout, hyscr, hyhdr, hyhold, hymem⟩
    wram_simp
    have hbound : n * (28 * n + 11 + 2) ≤ 41 * (n * n) := by
      have : n * (28 * n + 11 + 2) = 28 * (n * n) + 13 * n := by ring
      omega
    omega

/-- Subroutine specification of `d2Code`: writes `encodeQuads (d2Quads S)` at `regOut` in
`≤ 170 * |ℳ₂(S)| + 20` Word-RAM instructions, preserving `regScr`, `regOutHdr`, and memory outside
`[outCur, outCur + 4 * |ℳ₂(S)|)`. -/
theorem d2Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d2Payload S) x.mem)
    (hdisj : inBase + (d2Payload S).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * (M2 S).card))
    (hfit4 : Fits w 4) :
    ∃ y, ExecWithin w d2Code x y (170 * (M2 S).card + 20) ∧
      y.regs regOut = outCur + 4 * (M2 S).card ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d2Quads S)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (M2 S).card ≤ addr → y.mem addr = x.mem addr) := by
  have hcard_q : (d2Quads S).length = (M2 S).card := (d2Quads_represents S).length_eq_card
  apply WP.exists_execWithin
  unfold d2Code
  by_cases hle : (M2 S).card ≤ rleSize S
  · have hpay : d2Payload S = 0 :: encodeExplicitPayload (d2Quads S) := by
      unfold d2Payload; simp only [hle, ↓reduceIte]
    rw [hpay] at hhold hdisj
    have hmem0 : x.mem inBase = 0 := (Block.holdsList_cons_iff.mp hhold).1
    have hexp_hold : Block.HoldsList (inBase + 1) (encodeExplicitPayload (d2Quads S)) x.mem :=
      (Block.holdsList_cons_iff.mp hhold).2
    have hlen_p : (0 :: encodeExplicitPayload (d2Quads S)).length = 2 + 4 * (M2 S).card := by
      rw [List.length_cons, length_encodeExplicitPayload, hcard_q]; omega
    wram_exec [hin, hout, hmem0]
    apply WP.name; intro s hs
    have hs_in : s.regs regIn = inBase + 1 := by rw [hs]; wram_simp
    have hs_out : s.regs regOut = outCur := by rw [hs]; wram_simp [hout]
    have hs_mem : s.mem = x.mem := by rw [hs]; wram_simp
    obtain ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_hold, hy_mem⟩ :=
      emitExplicitCode_exec hs_in hs_out (by rw [hs_mem]; exact hexp_hold)
        (by rw [hcard_q]; omega) (by rw [hcard_q]; exact hfit) hfit4
    refine WP.of_execWithin hy_exec ?_
    rw [hcard_q] at hy_out hy_mem
    exact ⟨by omega, hy_out, hy_scr.trans (by rw [hs]; wram_simp),
      hy_hdr.trans (by rw [hs]; wram_simp), hy_hold,
      fun addr had => (hy_mem addr had).trans (by rw [hs_mem])⟩
  · have hgt : rleSize S < (M2 S).card := by omega
    have hpay : d2Payload S =
        [1, (presentChars S).length] ++ (presentChars S).map Fin.val ++
        (presentChars S).map (firstRunPos S) ++ d2AdjFlat S := by
      unfold d2Payload; simp only [hle, ↓reduceIte]
    have hmem0 : x.mem inBase = 1 := by
      rw [hpay] at hhold
      simpa using hhold.get 0 (by simp)
    wram_exec [hin, hout, hmem0]
    apply WP.name; intro s hs
    have hs_in : s.regs regIn = inBase := by rw [hs]; wram_simp [hin]
    have hs_out : s.regs regOut = outCur := by rw [hs]; wram_simp [hout]
    have hs_mem : s.mem = x.mem := by rw [hs]; wram_simp
    obtain ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_hold, hy_mem⟩ :=
      d2Mode1Code_exec hgt hs_in hs_out (by rw [hs_mem]; exact hhold) hdisj hfit
        (hfit4.of_le (by omega))
    refine WP.of_execWithin hy_exec ?_
    exact ⟨by omega, hy_out, hy_scr.trans (by rw [hs]; wram_simp),
      hy_hdr.trans (by rw [hs]; wram_simp), hy_hold,
      fun addr had => (hy_mem addr had).trans (by rw [hs_mem])⟩

/-- **Lemma 15** (`M2_expression`, `main.tex:702-722`): `d2Payload S` occupies `≤ 4 * m + 2` words
(`O(m)` space) and `d2Program` outputs `encodeQuads (d2Quads S)` representing `M2 S` in
`O(|M2 S|)` Word-RAM instructions (at most `170 * (M2 S).card + 33` instructions). -/
theorem M2_expression {σ w : ℕ} (S : List (Fin σ))
    (hfit : Fits w (2 + (d2Payload S).length + 1 + 4 * (M2 S).card))
    (hfit4 : Fits w 4) :
    (d2Payload S).length ≤ 4 * rleSize S + 2 ∧
    RepresentsMawSet S (M2 S) (d2Quads S) ∧
    ∃ n, ExecutesList w d2Program (.init (0 :: d2Payload S)) (encodeQuads (d2Quads S)) n ∧
      n ≤ 170 * (M2 S).card + 33 := by
  refine ⟨length_d2Payload_le S, d2Quads_represents S, ?_⟩
  have hlen_out : (encodeQuads (d2Quads S)).length = 4 * (M2 S).card := by
    rw [length_encodeQuads, (d2Quads_represents S).length_eq_card]
  have hrun := standaloneProgram_executesList (body := d2Code) (scrWords := 0)
    (payload := d2Payload S) (outWords := encodeQuads (d2Quads S))
    (T := 170 * (M2 S).card + 20)
    (by rw [hlen_out]; simpa using hfit) (hfit4.of_le (by omega))
    (fun x hin hscr hhdr hout hpay => by
      obtain ⟨y, hy_exec, hy_out, -, hy_hdr, hy_hold, -⟩ :=
        d2Code_exec (S := S) hin hout hpay (by omega)
          (by simpa using hfit.of_le (by omega)) hfit4
      exact ⟨y, hy_exec, by rw [hlen_out]; simpa using hy_out, hy_hdr.trans hhdr,
        by simpa using hy_hold⟩)
  obtain ⟨n, hexec, hle⟩ := hrun
  exact ⟨n, hexec, by omega⟩

end Papers.arxiv_2202_13591
