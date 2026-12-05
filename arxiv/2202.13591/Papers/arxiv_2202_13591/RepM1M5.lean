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

/-!
# Compact `O(m)`-Space Word-RAM Representations for `ℳ₁` and `ℳ₅` (Lemmas 14 and 19)

This module formalizes Sections 5.1 and 5.5 of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`) on `Cslib.WordRAM`:

- **Section 5.1 (Lemma 14, `M1_expression`, `main.tex:682-692`)**: An `O(σ') ⊆ O(m)`-space
  representation `d1Payload` and Word-RAM subroutine `d1Code` enumerating `ℳ₁` in `O(|ℳ₁|)` time.
- **Section 5.5 (Lemma 19, `M5_expression`, `main.tex:990-1001`)**: An `O(m)`-space explicit
  quadruple representation `d5Payload` (size `≤ 8 m + 1` by Lemma 4) and Word-RAM subroutine
  `d5Code` enumerating `ℳ₅` in `O(|ℳ₅|)` time.

## Main definitions

- `presentM1List`, `d1Quads`, `d1Payload`, `d1Code`, `d1Program`: data structure and Word-RAM
  program for `ℳ₁`.
- `chooseMawQuad`, `d5Quads`, `d5Payload`, `d5Code`, `d5Program`: explicit quadruple data
  structure and Word-RAM program for `ℳ₅`.

## Main results

- `d1Quads_represents`, `length_d1Payload_le`, `d1Code_exec`, `M1_expression` (Lemma 14).
- `d5Quads_represents`, `length_d5Payload_le`, `d5Code_exec`, `M5_expression` (Lemma 19).
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-! ### Section 5.1: Representation for `ℳ₁` (Lemma 14) -/

section RepM1

private theorem maxRunLen_pos_iff_mem_distinctChars {σ : ℕ} (S : List (Fin σ)) (a : Fin σ) :
    0 < maxRunLen S a ↔ a ∈ distinctChars S := by
  have hmem1 : List.replicate (maxRunLen S a + 1) a ∈ M1 S :=
    mem_M1_iff_maxRunLen.mpr ⟨a, rfl⟩
  have hmaw : IsMAW S (List.replicate (maxRunLen S a + 1) a) := (mem_M1_iff.mp hmem1).1
  rw [mem_distinctChars_iff]
  constructor
  · intro hpos
    have htl : (List.replicate (maxRunLen S a + 1) a).tail <:+: S :=
      (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
    rw [List.replicate_succ, List.tail_cons] at htl
    have hmem_rep : a ∈ List.replicate (maxRunLen S a) a :=
      List.mem_replicate.mpr ⟨by omega, rfl⟩
    exact htl.subset hmem_rep
  · intro haS
    by_contra hle
    have hz : maxRunLen S a = 0 := by omega
    rw [hz] at hmaw
    have hnot : a ∉ S := isMAW_singleton_iff.mp (by simpa using hmaw)
    exact hnot haS

private theorem maxRunLen_le_length {σ : ℕ} (S : List (Fin σ)) (a : Fin σ) :
    maxRunLen S a ≤ S.length := by
  have hmem1 : List.replicate (maxRunLen S a + 1) a ∈ M1 S :=
    mem_M1_iff_maxRunLen.mpr ⟨a, rfl⟩
  have htl : (List.replicate (maxRunLen S a + 1) a).tail <:+: S :=
    (isMAW_iff_dropLast_tail.mp (mem_M1_iff.mp hmem1).1).2.2.2
  rw [List.replicate_succ, List.tail_cons] at htl
  have := htl.length_le
  simpa using this

private theorem rle_replicate_pos {σ : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin σ) :
    rle (List.replicate k a) = [(a, k)] := by
  have hval : IsValidRLE [(a, k)] := ⟨by simp [hk], by simp⟩
  have hexp : expandRLE [(a, k)] = List.replicate k a := expandRLE_singleton a k
  rw [← hexp, rle_expandRLE hval]

private theorem pairwise_lt_finRange (σ : ℕ) :
    (List.finRange σ).Pairwise (fun a b : Fin σ => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- Sorted list of `(c, maxRunLen S c + 1)` for all characters `c ∈ distinctChars S`. -/
def presentM1List {σ : ℕ} (S : List (Fin σ)) : List (ℕ × ℕ) :=
  ((List.finRange σ).filter (fun a => a ∈ distinctChars S)).map
    (fun a => (a.val, maxRunLen S a + 1))

/-- Length of `presentM1List S` equals `σ' = (distinctChars S).card`. -/
theorem length_presentM1List {σ : ℕ} (S : List (Fin σ)) :
    (presentM1List S).length = (distinctChars S).card := by
  unfold presentM1List
  rw [List.length_map]
  have hnodup : ((List.finRange σ).filter (fun a => a ∈ distinctChars S)).Nodup :=
    (List.nodup_finRange σ).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext a; simp

/-- Canonical quadruple list representing `ℳ₁(S)` in increasing character order `0, …, σ - 1`. -/
def d1Quads {σ : ℕ} (S : List (Fin σ)) : List MawQuad :=
  (List.finRange σ).map fun a => ⟨a.val, maxRunLen S a + 1, 0, 0⟩

/-- `d1Quads S` faithfully represents `M1 S`. -/
theorem d1Quads_represents {σ : ℕ} (S : List (Fin σ)) :
    RepresentsMawSet S (M1 S) (d1Quads S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (List.nodup_finRange σ).map ?_
    intro a b h
    exact Fin.ext (congrArg MawQuad.ch h)
  · rw [d1Quads, List.map_map]
    refine (List.nodup_finRange σ).map ?_
    intro a b h
    simp only [Function.comp_apply, decodeQuad_r_zero, List.cons.injEq, Prod.mk.injEq] at h
    exact Fin.ext h.1.1
  · intro q hq
    simp only [d1Quads, List.mem_map, List.mem_finRange, true_and] at hq
    obtain ⟨a, rfl⟩ := hq
    refine ⟨a.isLt, Nat.add_le_add_right (maxRunLen_le_length S a) 1, Nat.zero_le _,
      Nat.zero_le _, by intro h; simp at h⟩
  · intro w
    rw [mem_M1_iff_maxRunLen]
    simp only [d1Quads, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply, decodeQuad_r_zero]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      simp [rleNat_eq_map, rle_replicate_pos (maxRunLen S a + 1) (by omega) a]
    · rintro ⟨a, ha⟩
      refine ⟨a, rleNat_injective ?_⟩
      rw [← ha]
      simp [rleNat_eq_map, rle_replicate_pos (maxRunLen S a + 1) (by omega) a]
  · intro rs hrs
    simp only [d1Quads, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply, decodeQuad_r_zero] at hrs
    obtain ⟨a, rfl⟩ := hrs
    refine ⟨List.replicate (maxRunLen S a + 1) a, mem_M1_iff_maxRunLen.mpr ⟨a, rfl⟩, ?_⟩
    simp [rleNat_eq_map, rle_replicate_pos (maxRunLen S a + 1) (by omega) a]

/-- `O(σ') ⊆ O(m)`-word payload for `𝒟₁`: `[σ, σ'] ++ encodeRLE (presentM1List S)`. -/
def d1Payload {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  [σ, (presentM1List S).length] ++ encodeRLE (presentM1List S)

/-- `d1Payload S` occupies `2 + 2 * σ' ≤ 2 * m + 2` words (`O(σ') ⊆ O(m)`). -/
theorem length_d1Payload_le {σ : ℕ} (S : List (Fin σ)) :
    (d1Payload S).length ≤ 2 * rleSize S + 2 := by
  simp only [d1Payload, List.length_append, List.length_cons, List.length_nil, length_encodeRLE,
    length_presentM1List]
  have h := card_distinctChars_le_rleSize S
  omega

private abbrev d1Zero : Fin 20 := 4
private abbrev d1One : Fin 20 := 5
private abbrev d1Two : Fin 20 := 6
private abbrev d1Sigma : Fin 20 := 7
private abbrev d1Ptr : Fin 20 := 8
private abbrev d1End : Fin 20 := 9
private abbrev d1C : Fin 20 := 10
private abbrev d1K : Fin 20 := 11
private abbrev d1Tmp : Fin 20 := 12

/-- Word-RAM subroutine for `𝒟₁` (Lemma 14): parallel scan of `0, …, σ - 1` and `presentM1List S`,
emitting `encodeQuads (d1Quads S)` at `regOut` in `O(σ) = O(|ℳ₁|)` instructions. -/
def d1Code : Code .standard 20 := ram[
  d1Zero ← #0;
  d1One ← #1;
  d1Two ← #2;
  d1Sigma ← *regIn;
  d1Ptr ← regIn + d1One;
  d1End ← *d1Ptr;
  d1End ← d1End + d1End;
  d1Ptr ← regIn + d1Two;
  d1End ← d1Ptr + d1End;
  d1C ← #0;
  while d1C < d1Sigma do [
    d1K ← #1;
    if d1Ptr < d1End then [
      d1Tmp ← *d1Ptr;
      if d1Tmp = d1C then [
        d1Tmp ← d1Ptr + d1One;
        d1K ← *d1Tmp;
        d1Ptr ← d1Ptr + d1Two
      ] else [
        d1Zero ← d1Zero
      ]
    ] else [
      d1Zero ← d1Zero
    ];
    *regOut ← d1C;
    regOut ← regOut + d1One;
    *regOut ← d1K;
    regOut ← regOut + d1One;
    *regOut ← d1Zero;
    regOut ← regOut + d1One;
    *regOut ← d1Zero;
    regOut ← regOut + d1One;
    d1C ← d1C + d1One
  ]
]

/-- Compiled standalone Word-RAM program for Lemma 14 (`M1_expression`). -/
def d1Program : Program .standard 20 :=
  standaloneProgram d1Code

private theorem presentM1List_prefix_count {σ : ℕ} (S : List (Fin σ)) (c : ℕ) :
    let P := presentM1List S
    let idx := (P.filter (fun p => p.1 < c)).length
    idx ≤ P.length ∧
    (∀ t (_ht : t < idx), (P[t]'(by
        have := List.length_filter_le (fun p : ℕ × ℕ => decide (p.1 < c)) P; omega)).1 < c) ∧
    (∀ t (_ht : idx ≤ t) (ht' : t < P.length), c ≤ (P[t]'ht').1) ∧
    (∀ hc : c < σ,
      (⟨c, hc⟩ ∈ distinctChars S →
        ∃ hlt : idx < P.length, P[idx]'hlt = (c, maxRunLen S ⟨c, hc⟩ + 1)) ∧
      (⟨c, hc⟩ ∉ distinctChars S →
        ∀ hlt : idx < P.length, (P[idx]'hlt).1 ≠ c)) := by
  intro P idx
  have hsorted : P.Pairwise (fun p q => p.1 < q.1) := by
    unfold P presentM1List
    rw [List.pairwise_map]
    exact ((pairwise_lt_finRange σ).filter _).imp fun h => h
  have hidx_le : idx ≤ P.length := List.length_filter_le _ _
  have hfilt_eq : P.filter (fun p => p.1 < c) = P.take idx := by
    have hgen : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun p q => p.1 < q.1) →
        l.filter (fun p => p.1 < c) = l.take (l.filter (fun p => p.1 < c)).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hp
        rw [List.pairwise_cons] at hp
        by_cases hx : x.1 < c
        · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.length_cons,
            List.take_succ_cons]
          congr 1; exact ih hp.2
        · have hemp : xs.filter (fun p => p.1 < c) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [decide_eq_true_eq]
            have := hp.1 y hy; omega
          simp [hx, hemp]
    exact hgen P hsorted
  have hlt_all : ∀ t (ht : t < idx), (P[t]'(by omega)).1 < c := by
    intro t ht
    have hlen_t : t < (P.take idx).length := by simp; omega
    have hmem : P[t]'(by omega) ∈ P.take idx := by
      have : (P.take idx)[t]'hlen_t = P[t]'(by omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem hlen_t
    rw [← hfilt_eq, List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2
  have hge_all : ∀ t (ht : idx ≤ t) (ht' : t < P.length), c ≤ (P[t]'ht').1 := by
    intro t ht ht'
    by_contra hlt; push Not at hlt
    have hmem : P[t]'ht' ∈ P.take idx := by
      rw [← hfilt_eq]
      exact List.mem_filter.mpr ⟨List.getElem_mem ht', decide_eq_true hlt⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨u, hu, heq⟩ := hmem
    simp only [List.length_take, Nat.min_eq_left hidx_le] at hu
    rw [List.getElem_take] at heq
    have hlt_u : (P[u]'(by omega)).1 < (P[t]'ht').1 :=
      (List.pairwise_iff_getElem.mp hsorted) u t (by omega) ht' (by omega)
    rw [heq] at hlt_u
    omega
  refine ⟨hidx_le, hlt_all, hge_all, fun hc => ⟨?_, ?_⟩⟩
  · intro hmem
    have hmemP : (c, maxRunLen S ⟨c, hc⟩ + 1) ∈ P := by
      simp only [P, presentM1List, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨⟨c, hc⟩, hmem, rfl⟩
    rw [List.mem_iff_getElem] at hmemP
    obtain ⟨t, ht, hPt⟩ := hmemP
    have ht_ge : idx ≤ t := by
      by_contra hlt
      have := hlt_all t (by omega)
      rw [hPt] at this; dsimp at this; omega
    have ht_eq : t = idx := by
      by_contra hne
      have hlt_pw := (List.pairwise_iff_getElem.mp hsorted) idx t (by omega) ht (by omega)
      have hge_idx := hge_all idx le_rfl (by omega)
      rw [hPt] at hlt_pw; dsimp at hlt_pw; omega
    subst ht_eq
    exact ⟨ht, hPt⟩
  · intro hnot hlt heq
    have hmemP : P[idx]'hlt ∈ P := List.getElem_mem hlt
    simp only [P, presentM1List, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hmemP
    obtain ⟨a, ha, hPa⟩ := hmemP
    have hval : a.val = c := by
      have h1 := congrArg Prod.fst hPa
      dsimp only at h1
      exact h1.trans heq
    have hfin : (⟨c, hc⟩ : Fin σ) = a := Fin.ext hval.symm
    rw [hfin] at hnot
    exact hnot ha

/-- Subroutine specification of `d1Code`: writes `encodeQuads (d1Quads S)` at `regOut` in
`≤ 26 * σ + 12` Word-RAM instructions, preserving `regScr`, `regOutHdr`, and memory outside
`[outCur, outCur + 4 * σ)`. -/
theorem d1Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d1Payload S) x.mem)
    (hdisj : inBase + (d1Payload S).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * σ))
    (hfit_sig : Fits w σ)
    (hfit2 : Fits w 2) :
    ∃ y, ExecWithin w d1Code x y (26 * σ + 12) ∧
      y.regs regOut = outCur + 4 * σ ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d1Quads S)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * σ ≤ addr → y.mem addr = x.mem addr) := by
  set P := presentM1List S with hP_def
  have hlen_pay : (d1Payload S).length = 2 + 2 * P.length := by
    simp [d1Payload, hP_def, length_encodeRLE]; omega
  have hmem0 : x.mem inBase = σ := by
    simpa [d1Payload] using hhold.get 0 (by simp [d1Payload])
  have hmem1 : x.mem (inBase + 1) = P.length := by
    simpa [d1Payload, hP_def] using hhold.get 1 (by simp [d1Payload])
  have hP_hold : Block.HoldsList (inBase + 2) (encodeRLE P) x.mem := by
    have h1 := (Block.holdsList_append_iff.mp hhold).2
    simpa [d1Payload, hP_def] using h1
  apply WP.exists_execWithin
  unfold d1Code
  wram_exec [hin, hout, hmem0, hmem1]
  let idxOf (c : ℕ) : ℕ := (P.filter (fun p => p.1 < c)).length
  let I (y : Data 20) : Prop :=
    ∃ c ≤ σ,
      y.regs d1C = c ∧
      y.regs d1Sigma = σ ∧
      y.regs d1Zero = 0 ∧
      y.regs d1One = 1 ∧
      y.regs d1Two = 2 ∧
      y.regs d1End = inBase + 2 + 2 * P.length ∧
      y.regs d1Ptr = inBase + 2 + 2 * idxOf c ∧
      y.regs regOut = outCur + 4 * c ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads ((d1Quads S).take c)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * c ≤ addr → y.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_invariant (T := 24) I (fun y => σ - y.regs d1C) ?_ ?_) ?_
  · rintro y ⟨c, hcσ, hyc, hysig, hy0, hy1, hy2, hyend, hyptr, hycur, hyscr, hyhdr,
      hyhold, hymem⟩ hc
    have hclt : c < σ := by simp only [Cond.holds_lt, hyc, hysig] at hc; exact hc
    set idx := idxOf c
    have hidx_eq : idx = ((presentM1List S).filter (fun p => p.1 < c)).length := rfl
    have hidx1_eq : idxOf (c + 1) =
        ((presentM1List S).filter (fun p => p.1 < c + 1)).length := rfl
    have hPlen_eq : P.length = (presentM1List S).length := rfl
    obtain ⟨hidx_le, hlt_all, hge_all, hmem_cases⟩ := presentM1List_prefix_count S c
    have hidx_le' : idx ≤ P.length := hidx_le
    obtain ⟨hpres, habs⟩ := hmem_cases hclt
    have hlen_take : ((d1Quads S).take c).length = c := by simp [d1Quads]; omega
    have htake_succ : (d1Quads S).take (c + 1) =
        (d1Quads S).take c ++ [⟨c, maxRunLen S ⟨c, hclt⟩ + 1, 0, 0⟩] := by
      rw [List.take_succ_eq_append_getElem (by
        simp only [d1Quads, List.length_map, List.length_finRange]; exact hclt)]
      simp [d1Quads]
    have hidx_step_in (hm : ⟨c, hclt⟩ ∈ distinctChars S) : idxOf (c + 1) = idx + 1 := by
      obtain ⟨hidx_lt, hPidx⟩ := hpres hm
      obtain ⟨hidx1_le, hlt1, hge1, -⟩ := presentM1List_prefix_count S (c + 1)
      have hge_next : idx + 1 ≤ idxOf (c + 1) := by
        by_contra hlt
        have := hge1 idx (by omega) hidx_lt
        rw [hPidx] at this; dsimp at this; omega
      have hle_next : idxOf (c + 1) ≤ idx + 1 := by
        by_contra hgt
        have hlt_p := hlt1 (idx + 1) (by omega)
        have hpw : P.Pairwise (fun p q => p.1 < q.1) := by
          unfold P presentM1List; rw [List.pairwise_map]
          exact ((pairwise_lt_finRange σ).filter _).imp fun h => h
        have := (List.pairwise_iff_getElem.mp hpw) idx (idx + 1) hidx_lt (by omega) (by omega)
        change ((presentM1List S)[idx]'hidx_lt).1 <
          ((presentM1List S)[idx + 1]'(by omega)).1 at this
        rw [hPidx] at this; dsimp at this; omega
      omega
    have hidx_step_out (hm : ⟨c, hclt⟩ ∉ distinctChars S) : idxOf (c + 1) = idx := by
      have hne := habs hm
      obtain ⟨hidx1_le, hlt1, hge1, -⟩ := presentM1List_prefix_count S (c + 1)
      have hge_next : idx ≤ idxOf (c + 1) := by
        by_contra hlt
        have := hge1 (idxOf (c + 1)) le_rfl (by omega)
        have := hlt_all (idxOf (c + 1)) (by omega)
        omega
      have hle_next : idxOf (c + 1) ≤ idx := by
        by_contra hgt
        have hlt_p := hlt1 idx (by omega)
        have hge_p := hge_all idx le_rfl (by omega)
        have hne_p : ((presentM1List S)[idx]'(by omega)).1 ≠ c := hne (by omega)
        omega
      omega
    by_cases hmem : ⟨c, hclt⟩ ∈ distinctChars S
    · obtain ⟨hidx_lt, hPidx⟩ := hpres hmem
      have hval_c : y.mem (inBase + 2 + 2 * idx) = c := by
        rw [hymem _ (Or.inl (by omega))]
        have := hP_hold.get (2 * idx) (by rw [length_encodeRLE]; omega)
        rw [getElem_encodeRLE_even P idx hidx_lt, hPidx] at this
        exact this
      have hval_k : y.mem (inBase + 2 + 2 * idx + 1) = maxRunLen S ⟨c, hclt⟩ + 1 := by
        rw [hymem _ (Or.inl (by omega))]
        have := hP_hold.get (2 * idx + 1) (by rw [length_encodeRLE]; omega)
        rw [getElem_encodeRLE_odd P idx hidx_lt, hPidx] at this
        simpa only [Nat.add_assoc] using this
      wram_exec [hyc, hy0, hy1, hy2, hyend, hyptr, hycur, hval_c, hval_k]
      refine ⟨⟨c + 1, by omega, by wram_simp, by wram_simp [hysig], by wram_simp [hy0],
        by wram_simp [hy1], by wram_simp [hy2], by wram_simp [hyend],
        by wram_simp [hidx_step_in hmem]; omega, by wram_simp; omega,
        by wram_simp [hyscr], by wram_simp [hyhdr], ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
      · rw [htake_succ]; wram_simp
        have hq := holdsList_append_quad hyhold ⟨c, maxRunLen S ⟨c, hclt⟩ + 1, 0, 0⟩
        rw [hlen_take] at hq
        refine hq.frame fun addr ha1 ha2 => ?_
        rw [show outCur + 4 * c + 1 + 1 = outCur + 4 * c + 2 by omega,
          show outCur + 4 * c + 2 + 1 = outCur + 4 * c + 3 by omega]
      · wram_simp; exact hymem addr (by omega)
    · have hne := habs hmem
      have hm0 : maxRunLen S ⟨c, hclt⟩ = 0 := by
        have := (maxRunLen_pos_iff_mem_distinctChars S ⟨c, hclt⟩).not.mpr hmem
        omega
      by_cases hidx_lt : idx < P.length
      · have hval_c : y.mem (inBase + 2 + 2 * idx) = (P[idx]'hidx_lt).1 := by
          rw [hymem _ (Or.inl (by omega))]
          have := hP_hold.get (2 * idx) (by rw [length_encodeRLE]; omega)
          rwa [getElem_encodeRLE_even P idx hidx_lt] at this
        have hne_c : (P[idx]'hidx_lt).1 ≠ c := hne hidx_lt
        wram_exec [hyc, hy0, hy1, hy2, hyend, hyptr, hycur, hval_c, hne_c]
        refine ⟨⟨c + 1, by omega, by wram_simp, by wram_simp [hysig], by wram_simp [hy0],
          by wram_simp [hy1], by wram_simp [hy2], by wram_simp [hyend],
          by wram_simp [hidx_step_out hmem, hyptr], by wram_simp; omega,
          by wram_simp [hyscr], by wram_simp [hyhdr], ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
        · rw [htake_succ, hm0]; wram_simp
          have hq := holdsList_append_quad hyhold ⟨c, 1, 0, 0⟩
          rw [hlen_take] at hq
          refine hq.frame fun addr ha1 ha2 => ?_
          rw [show outCur + 4 * c + 1 + 1 = outCur + 4 * c + 2 by omega,
            show outCur + 4 * c + 2 + 1 = outCur + 4 * c + 3 by omega]
        · wram_simp; exact hymem addr (by omega)
      · have hidx_eq : idx = P.length := by omega
        wram_exec [hyc, hy0, hy1, hy2, hyend, hyptr, hycur, hidx_eq]
        refine ⟨⟨c + 1, by omega, by wram_simp, by wram_simp [hysig], by wram_simp [hy0],
          by wram_simp [hy1], by wram_simp [hy2], by wram_simp [hyend],
          by wram_simp [hidx_step_out hmem, hyptr], by wram_simp; omega,
          by wram_simp [hyscr], by wram_simp [hyhdr], ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
        · rw [htake_succ, hm0]; wram_simp
          have hq := holdsList_append_quad hyhold ⟨c, 1, 0, 0⟩
          rw [hlen_take] at hq
          refine hq.frame fun addr ha1 ha2 => ?_
          rw [show outCur + 4 * c + 1 + 1 = outCur + 4 * c + 2 by omega,
            show outCur + 4 * c + 2 + 1 = outCur + 4 * c + 3 by omega]
        · wram_simp; exact hymem addr (by omega)
  · have hidx0 : idxOf 0 = 0 := by simp [idxOf]
    refine ⟨0, Nat.zero_le σ, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp [hidx0], by wram_simp [hout], by wram_simp, by wram_simp,
      by simpa [encodeQuads_nil] using Block.holdsList_nil outCur x.mem, fun _ _ => rfl⟩
  · rintro y ⟨⟨c, hcσ, hyc, hysig, -, -, -, -, -, hycur, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩
    have hc_eq : c = σ := by simp only [Cond.holds_lt, hyc, hysig, not_lt] at hnc; omega
    have hlen_q : (d1Quads S).length = σ := by simp [d1Quads]
    rw [hc_eq] at hycur hyhold hymem
    refine ⟨by wram_simp; omega, hycur, hyscr, hyhdr,
      by simpa only [← hlen_q, List.take_length] using hyhold, hymem⟩

/-- **Lemma 14** (`M1_expression`, `main.tex:682-692`): `d1Payload S` occupies `≤ 2 * m + 2`
words (`O(σ') ⊆ O(m)` space) and `d1Program` outputs `encodeQuads (d1Quads S)` representing
`M1 S` in `O(|M1 S|)` Word-RAM instructions (at most `26 * (M1 S).card + 25` instructions). -/
theorem M1_expression {σ w : ℕ} (S : List (Fin σ))
    (hfit : Fits w (2 + (d1Payload S).length + 1 + 4 * (M1 S).card))
    (hfit_sig : Fits w σ) (hfit2 : Fits w 2) :
    (d1Payload S).length ≤ 2 * rleSize S + 2 ∧
    RepresentsMawSet S (M1 S) (d1Quads S) ∧
    ∃ n, ExecutesList w d1Program (.init (0 :: d1Payload S)) (encodeQuads (d1Quads S)) n ∧
      n ≤ 26 * (M1 S).card + 25 := by
  have hcard : (M1 S).card = σ := by simpa using card_M1_eq S
  refine ⟨length_d1Payload_le S, d1Quads_represents S, ?_⟩
  have hlen_out : (encodeQuads (d1Quads S)).length = 4 * σ := by
    rw [length_encodeQuads]; simp [d1Quads]
  have hfit' : Fits w (2 + (d1Payload S).length + 0 + 1 + (encodeQuads (d1Quads S)).length) := by
    rw [hlen_out, Nat.add_zero]
    exact hfit.of_le (by omega)
  have hrun := standaloneProgram_executesList (body := d1Code) (scrWords := 0)
    (payload := d1Payload S) (outWords := encodeQuads (d1Quads S))
    (T := 26 * σ + 12) hfit' hfit2
    (fun x hin hscr hhdr hout hpay => by
      obtain ⟨y, hy_exec, hy_out, -, hy_hdr, hy_hold, -⟩ :=
        d1Code_exec (S := S) hin hout hpay (by omega)
          (hfit.of_le (by omega)) hfit_sig hfit2
      exact ⟨y, hy_exec, by rw [hlen_out]; simpa using hy_out, hy_hdr.trans hhdr,
        by simpa using hy_hold⟩)
  obtain ⟨n, hexec, hle⟩ := hrun
  exact ⟨n, hexec, by omega⟩

end RepM1

/-! ### Section 5.5: Representation for `ℳ₅` (Lemma 19) -/

section RepM5

/-- Chooses a valid `MawQuad` for any `w ∈ MAW(S)` via Lemma 13 (`exists_mawQuad`). -/
noncomputable def chooseMawQuad {σ : ℕ} (S w : List (Fin σ)) : MawQuad :=
  if h : IsMAW S w then Classical.choose (exists_mawQuad h) else ⟨0, 0, 0, 0⟩

private theorem chooseMawQuad_spec {σ : ℕ} {S w : List (Fin σ)} (h : IsMAW S w) :
    let q := chooseMawQuad S w
    q.ch < σ ∧ q.k ≤ S.length + 1 ∧ q.p ≤ rleSize S ∧ q.r ≤ rleSize S ∧
    (1 ≤ q.r → 1 ≤ q.p ∧ q.p - 1 + q.r ≤ rleSize S) ∧
    decodeQuad (rleNat S) q = rleNat w := by
  simp only [chooseMawQuad, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_mawQuad h)

/-- Canonical explicit quadruple list representing `ℳ₅(S)` (length `|ℳ₅(S)| ≤ 2 * m`). -/
noncomputable def d5Quads {σ : ℕ} (S : List (Fin σ)) : List MawQuad :=
  (M5 S).toList.map (chooseMawQuad S)

/-- `d5Quads S` faithfully represents `M5 S`. -/
theorem d5Quads_represents {σ : ℕ} (S : List (Fin σ)) :
    RepresentsMawSet S (M5 S) (d5Quads S) := by
  have hdec_map : (d5Quads S).map (decodeQuad (rleNat S)) = (M5 S).toList.map rleNat := by
    rw [d5Quads, List.map_map]
    refine List.map_congr_left fun w hw => ?_
    have hmaw : IsMAW S w := (mem_M5_iff.mp (Finset.mem_toList.mp hw)).1
    exact (chooseMawQuad_spec hmaw).2.2.2.2.2
  have hmap_nod : ((d5Quads S).map (decodeQuad (rleNat S))).Nodup := by
    rw [hdec_map]
    exact (Finset.nodup_toList (M5 S)).map fun _ _ h => rleNat_injective h
  refine ⟨List.Nodup.of_map _ hmap_nod, hmap_nod, ?_, ?_, ?_⟩
  · intro q hq
    rw [d5Quads, List.mem_map] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    have hmaw : IsMAW S w := (mem_M5_iff.mp (Finset.mem_toList.mp hw)).1
    have hs := chooseMawQuad_spec hmaw
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  · intro w
    rw [hdec_map, List.mem_map]
    constructor
    · intro hw; exact ⟨w, Finset.mem_toList.mpr hw, rfl⟩
    · rintro ⟨w', hw', heq⟩
      have := rleNat_injective heq
      subst this; exact Finset.mem_toList.mp hw'
  · intro rs hrs
    rw [hdec_map, List.mem_map] at hrs
    obtain ⟨w, hw, rfl⟩ := hrs
    exact ⟨w, Finset.mem_toList.mp hw, rfl⟩

/-- Explicit `O(m)`-word payload for `𝒟₅`: `encodeExplicitPayload (d5Quads S)`. -/
noncomputable def d5Payload {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  encodeExplicitPayload (d5Quads S)

/-- `d5Payload S` occupies at most `8 * m + 1` words (`O(m)` space by Lemma 4). -/
theorem length_d5Payload_le {σ : ℕ} (S : List (Fin σ)) :
    (d5Payload S).length ≤ 8 * rleSize S + 1 := by
  rw [d5Payload, length_encodeExplicitPayload, (d5Quads_represents S).length_eq_card]
  have h := card_M5_le S
  omega

/-- Word-RAM subroutine for `𝒟₅` (Lemma 19): emits the stored explicit quadruples. -/
def d5Code : Code .standard 20 := emitExplicitCode

/-- Compiled standalone Word-RAM program for Lemma 19 (`M5_expression`). -/
def d5Program : Program .standard 20 :=
  standaloneProgram d5Code

/-- Subroutine specification of `d5Code`: writes `encodeQuads (d5Quads S)` at `regOut` in
`≤ 28 * |ℳ₅(S)| + 10` Word-RAM instructions. -/
theorem d5Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d5Payload S) x.mem)
    (hdisj : inBase + (d5Payload S).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * (M5 S).card))
    (hfit4 : Fits w 4) :
    ∃ y, ExecWithin w d5Code x y (28 * (M5 S).card + 10) ∧
      y.regs regOut = outCur + 4 * (M5 S).card ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d5Quads S)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (M5 S).card ≤ addr → y.mem addr = x.mem addr) := by
  have hcard : (d5Quads S).length = (M5 S).card := (d5Quads_represents S).length_eq_card
  have hlen : (d5Payload S).length = 1 + 4 * (d5Quads S).length := by
    rw [d5Payload, length_encodeExplicitPayload]; omega
  obtain ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_hold, hy_mem⟩ :=
    emitExplicitCode_exec hin hout hhold (by omega) (by rw [hcard]; exact hfit) hfit4
  rw [hcard] at hy_exec hy_out hy_mem
  exact ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_hold, hy_mem⟩

/-- **Lemma 19** (`M5_expression`, `main.tex:990-1001`): `d5Payload S` occupies `≤ 8 * m + 1` words
(`O(m)` space) and `d5Program` outputs `encodeQuads (d5Quads S)` representing `M5 S` in
`O(|M5 S|)` Word-RAM instructions (at most `28 * (M5 S).card + 23` instructions). -/
theorem M5_expression {σ w : ℕ} (S : List (Fin σ))
    (hfit : Fits w (2 + (d5Payload S).length + 1 + 4 * (M5 S).card))
    (hfit4 : Fits w 4) :
    (d5Payload S).length ≤ 8 * rleSize S + 1 ∧
    RepresentsMawSet S (M5 S) (d5Quads S) ∧
    ∃ n, ExecutesList w d5Program (.init (0 :: d5Payload S)) (encodeQuads (d5Quads S)) n ∧
      n ≤ 28 * (M5 S).card + 23 := by
  refine ⟨length_d5Payload_le S, d5Quads_represents S, ?_⟩
  have hlen_out : (encodeQuads (d5Quads S)).length = 4 * (M5 S).card := by
    rw [length_encodeQuads, (d5Quads_represents S).length_eq_card]
  have hrun := standaloneProgram_executesList (body := d5Code) (scrWords := 0)
    (payload := d5Payload S) (outWords := encodeQuads (d5Quads S))
    (T := 28 * (M5 S).card + 10)
    (by rw [hlen_out]; simpa using hfit) (hfit4.of_le (by omega))
    (fun x hin hscr hhdr hout hpay => by
      obtain ⟨y, hy_exec, hy_out, -, hy_hdr, hy_hold, -⟩ :=
        d5Code_exec (S := S) hin hout hpay (by omega)
          (by simpa using hfit.of_le (by omega)) hfit4
      exact ⟨y, hy_exec, by rw [hlen_out]; simpa using hy_out, hy_hdr.trans hhdr,
        by simpa using hy_hold⟩)
  obtain ⟨n, hexec, hle⟩ := hrun
  exact ⟨n, hexec, by omega⟩

end RepM5

end Papers.arxiv_2202_13591
