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
public import Papers.arxiv_2202_13591.Quadruple

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Shared Word-RAM Calling Convention and Explicit-List Driver

This module provides the shared `Fin 20` Word-RAM register convention, the explicit-list
quadruple-emission subroutine `emitExplicitCode`, and the standalone driver `standaloneProgram`
used across Sections 5.1–5.5 and Theorem 1 (`theo:representation`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`).

## Main definitions

- `regIn`, `regOut`, `regScr`, `regOutHdr`: shared registers `0..3` of `Fin 20`.
- `encodeExplicitPayload`: `[qs.length] ++ encodeQuads qs` (size `4 * qs.length + 1`).
- `emitExplicitCode`: `Cslib.WordRAM.Code .standard 20` copying `4 * qs.length` words from
  `regIn + 1` to `regOut`.
- `standaloneCode`, `standaloneProgram`: standalone wrapper allocating `scrWords` scratch words
  and returning the length-prefixed output list at `regOutHdr`.
- `RepresentsMawSet`: faithfulness predicate asserting that a quadruple list decodes bijectively
  onto `{ rleNat w | w ∈ M }` with valid Lemma 13 bounds.

## Main results

- `emitExplicitCode_exec`: `O(|qs|)` Word-RAM specification of `emitExplicitCode`.
- `standaloneProgram_executesList`: lifts any `Fin 20` subroutine specification into
  `Cslib.WordRAM.ExecutesList`.
- `holdsList_append_quad`: helper for appending a 4-word `MawQuad` to an output buffer.
- `RepresentsMawSet.length_eq_card`, `RepresentsMawSet.append`: composition lemmas for disjoint
  MAW types.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-- Shared input-base register (`0`) for Section 5 enumeration subroutines. -/
abbrev regIn : Fin 20 := 0
/-- Shared output-cursor register (`1`) for Section 5 enumeration subroutines. -/
abbrev regOut : Fin 20 := 1
/-- Shared scratch-base register (`2`, callee-saved) for Section 5 enumeration subroutines. -/
abbrev regScr : Fin 20 := 2
/-- Shared output-header register (`3`, callee-saved) for Section 5 standalone/combined drivers. -/
abbrev regOutHdr : Fin 20 := 3

private abbrev expSrc : Fin 20 := 4
private abbrev expRem : Fin 20 := 5
private abbrev expOne : Fin 20 := 6
private abbrev expZero : Fin 20 := 7
private abbrev expTmp : Fin 20 := 8

/-- Explicit-list payload `[qs.length] ++ encodeQuads qs` (size `4 * qs.length + 1`). -/
@[expose] def encodeExplicitPayload (qs : List MawQuad) : List ℕ :=
  qs.length :: encodeQuads qs

/-- Length of `encodeExplicitPayload qs` is `4 * qs.length + 1`. -/
theorem length_encodeExplicitPayload (qs : List MawQuad) :
    (encodeExplicitPayload qs).length = 4 * qs.length + 1 := by
  simp [encodeExplicitPayload, length_encodeQuads]

/-- Appending four consecutive memory stores of a quadruple `q` extends a `Block.HoldsList`
of `encodeQuads acc` to `encodeQuads (acc ++ [q])`. -/
theorem holdsList_append_quad {outCur : ℕ} {acc : List MawQuad} {mem : ℕ → ℕ}
    (h : Block.HoldsList outCur (encodeQuads acc) mem) (q : MawQuad) :
    Block.HoldsList outCur (encodeQuads (acc ++ [q]))
      (Function.update
        (Function.update
          (Function.update
            (Function.update mem (outCur + 4 * acc.length) q.ch)
            (outCur + 4 * acc.length + 1) q.k)
          (outCur + 4 * acc.length + 2) q.p)
        (outCur + 4 * acc.length + 3) q.r) := by
  have hlen : (encodeQuads acc).length = 4 * acc.length := length_encodeQuads acc
  have h1 := h.append_one q.ch
  have h2 := h1.append_one q.k
  have h3 := h2.append_one q.p
  have h4 := h3.append_one q.r
  have henc : encodeQuads (acc ++ [q]) =
      (((encodeQuads acc ++ [q.ch]) ++ [q.k]) ++ [q.p]) ++ [q.r] := by
    rw [encodeQuads_append, encodeQuads_singleton]; simp [List.append_assoc]
  rw [henc]
  simpa only [hlen, List.length_append, List.length_singleton, Nat.add_assoc] using h4

/-- Shared subroutine reading `[count] ++ encodeQuads qs` at `regIn` and appending `encodeQuads qs`
at `regOut`, preserving `regScr` and `regOutHdr` and writing only inside
`[outCur, outCur + 4 * count)`. -/
def emitExplicitCode : Code .standard 20 := ram[
  expZero ← #0;
  expOne ← #1;
  expRem ← *regIn;
  expTmp ← #4;
  expRem ← expRem * expTmp;
  expSrc ← regIn + expOne;
  while expZero < expRem do [
    expTmp ← *expSrc;
    *regOut ← expTmp;
    expSrc ← expSrc + expOne;
    regOut ← regOut + expOne;
    expRem ← expRem - expOne
  ]
]

/-- Specification of `emitExplicitCode`: copies `4 * qs.length` words in `≤ 28 * qs.length + 10`
Word-RAM instructions, preserving `regScr`, `regOutHdr`, and all memory outside
`[outCur, outCur + 4 * qs.length)`. -/
theorem emitExplicitCode_exec {w : ℕ} {x : Data 20} {qs : List MawQuad} {inBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (encodeExplicitPayload qs) x.mem)
    (hdisj : inBase + 1 + 4 * qs.length ≤ outCur)
    (hfit : Fits w (outCur + 4 * qs.length))
    (hfit4 : Fits w 4) :
    ∃ y, ExecWithin w emitExplicitCode x y (28 * qs.length + 10) ∧
      y.regs regOut = outCur + 4 * qs.length ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads qs) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * qs.length ≤ addr → y.mem addr = x.mem addr) := by
  have hcnt : x.mem inBase = qs.length := by
    simpa [encodeExplicitPayload] using hhold.get 0 (by simp [encodeExplicitPayload])
  have hq_hold : Block.HoldsList (inBase + 1) (encodeQuads qs) x.mem :=
    (Block.holdsList_cons_iff.mp hhold).2
  set N := 4 * qs.length with hN_def
  have hq_len : (encodeQuads qs).length = N := length_encodeQuads qs
  apply WP.exists_execWithin
  unfold emitExplicitCode
  wram_exec [hin, hout, hcnt]
  let I (y : Data 20) : Prop :=
    ∃ k ≤ N,
      y.regs expRem = N - k ∧
      y.regs expSrc = inBase + 1 + k ∧
      y.regs regOut = outCur + k ∧
      y.regs expZero = 0 ∧
      y.regs expOne = 1 ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur ((encodeQuads qs).take k) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + k ≤ addr → y.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_invariant (T := 5) I (fun y => y.regs expRem) ?_ ?_) ?_
  · rintro y ⟨k, hkN, hyrem, hysrc, hycur, hy0, hy1, hyscr, hyhdr, hyhold, hymem⟩ hc
    have hlt : k < N := by simp only [Cond.holds_lt, hy0, hyrem] at hc; omega
    have hval : y.mem (inBase + 1 + k) = (encodeQuads qs)[k]'(by omega) := by
      rw [hymem _ (Or.inl (by omega))]; exact hq_hold.get k (by omega)
    wram_exec [hy1, hysrc, hycur, hyrem]
    refine ⟨⟨k + 1, by omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hyscr], by wram_simp [hyhdr],
      ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
    · have htake : (encodeQuads qs).take (k + 1) =
          (encodeQuads qs).take k ++ [(encodeQuads qs)[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hlen_t : ((encodeQuads qs).take k).length = k := by simp [hq_len]; omega
      rw [htake]; wram_simp; rw [hval]
      simpa only [hlen_t] using hyhold.append_one ((encodeQuads qs)[k]'(by omega))
    · wram_simp; exact hymem addr (by omega)
  · refine ⟨0, Nat.zero_le N, by wram_simp; omega, by wram_simp, by wram_simp; omega,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by simpa using Block.holdsList_nil outCur x.mem, fun _ _ => rfl⟩
  · rintro y ⟨⟨k, hkN, hyrem, -, hycur, hy0, -, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩
    have hk_eq : k = N := by simp only [Cond.holds_lt, hy0, hyrem, not_lt] at hnc; omega
    subst hk_eq
    refine ⟨by wram_simp; omega, hycur, hyscr, hyhdr,
      by simpa only [← hq_len, List.take_length] using hyhold, hymem⟩

private abbrev drvZero : Fin 20 := 17
private abbrev drvOne : Fin 20 := 18
private abbrev drvTmp : Fin 20 := 19

/-- Standalone wrapper executing a `Fin 20` enumeration subroutine `body` on input
`[scrWords] ++ payload`, allocating `scrWords` scratch words immediately after the input and
returning a length-prefixed array of emitted words at `regOutHdr`. -/
def standaloneCode (body : Code .standard 20) : Code .standard 20 := ram[
  drvZero ← #0;
  drvOne ← #1;
  regScr ← *drvZero;
  regScr ← regScr + drvOne;
  drvTmp ← *drvOne;
  regOutHdr ← regScr + drvTmp;
  regOut ← regOutHdr + drvOne;
  regIn ← #2;
  ⟪body⟫;
  drvOne ← #1;
  drvTmp ← regOut - regOutHdr;
  drvTmp ← drvTmp - drvOne;
  *regOutHdr ← drvTmp
]

/-- Compiled standalone Word-RAM program wrapping `body`. -/
def standaloneProgram (body : Code .standard 20) : Program .standard 20 :=
  (standaloneCode body).program regOutHdr

/-- Master specification of `standaloneProgram`: if `body` appends `outWords` at `regOut` within
`T` instructions while preserving `regOutHdr`, then `standaloneProgram body` outputs `outWords`
in `≤ T + 13` Word-RAM instructions. -/
theorem standaloneProgram_executesList {w T scrWords : ℕ} {body : Code .standard 20}
    {payload outWords : List ℕ}
    (hfit : Fits w (2 + payload.length + scrWords + 1 + outWords.length))
    (hfit2 : Fits w 2)
    (hbody : ∀ x : Data 20,
      x.regs regIn = 2 →
      x.regs regScr = 2 + payload.length →
      x.regs regOutHdr = 2 + payload.length + scrWords →
      x.regs regOut = 2 + payload.length + scrWords + 1 →
      Block.HoldsList 2 payload x.mem →
      ∃ y, ExecWithin w body x y T ∧
        y.regs regOut = 2 + payload.length + scrWords + 1 + outWords.length ∧
        y.regs regOutHdr = 2 + payload.length + scrWords ∧
        Block.HoldsList (2 + payload.length + scrWords + 1) outWords y.mem) :
    ∃ n, ExecutesList w (standaloneProgram body) (.init (scrWords :: payload)) outWords n ∧
      n ≤ T + 13 := by
  have hmem0 : (Data.init (scrWords :: payload) : Data 20).mem 0 = payload.length + 1 := by
    simp [Data.init]
  have hinit : Block.HoldsList 1 (scrWords :: payload)
      (Data.init (scrWords :: payload) : Data 20).mem := Block.holdsList_init _
  have hmem1 : (Data.init (scrWords :: payload) : Data 20).mem 1 = scrWords :=
    (Block.holdsList_cons_iff.mp hinit).1
  have hpay : Block.HoldsList 2 payload (Data.init (scrWords :: payload) : Data 20).mem :=
    (Block.holdsList_cons_iff.mp hinit).2
  have hstep : ∃ z, ExecWithin w (standaloneCode body) (.init (scrWords :: payload)) z (T + 12) ∧
      outputList z.mem (z.regs regOutHdr) = outWords ∧
      z.regs regOutHdr = 2 + payload.length + scrWords := by
    apply WP.exists_execWithin
    unfold standaloneCode
    wram_exec [hmem0, hmem1]
    apply WP.name; intro s hs
    have hs_in : s.regs regIn = 2 := by rw [hs]; wram_simp
    have hs_scr : s.regs regScr = 2 + payload.length := by rw [hs]; wram_simp; omega
    have hs_hdr : s.regs regOutHdr = 2 + payload.length + scrWords := by rw [hs]; wram_simp; omega
    have hs_out : s.regs regOut = 2 + payload.length + scrWords + 1 := by rw [hs]; wram_simp; omega
    have hs_pay : Block.HoldsList 2 payload s.mem := by rw [hs]; wram_simp [hpay]
    obtain ⟨y, hy_exec, hy_out, hy_hdr, hy_hold⟩ := hbody s hs_in hs_scr hs_hdr hs_out hs_pay
    refine WP.of_execWithin hy_exec ?_
    wram_exec [hy_out, hy_hdr]
    refine ⟨?_, by wram_simp [hy_hdr]⟩
    rw [outputList_eq_iff]
    refine ⟨by wram_simp [hy_hdr]; omega, ?_⟩
    wram_simp [hy_hdr]
    exact hy_hold.frame fun addr ha1 _ => by rw [Function.update_of_ne (by omega)]
  obtain ⟨z, ⟨m, hm_le, hm_exec⟩, hout, hhdr⟩ := hstep
  refine ⟨m + 1, ?_, by omega⟩
  have hfit_out : Fits w (z.regs regOutHdr + (outputList z.mem (z.regs regOutHdr)).length) := by
    rw [hout, hhdr]
    exact hfit.of_le (by omega)
  change ExecutesList w ((standaloneCode body).program regOutHdr)
    ⟨0, Data.init (scrWords :: payload)⟩ outWords (m + 1)
  rw [← hout]
  exact hm_exec.executesList regOutHdr hfit_out

/-! ### Faithfulness predicate for quadruple-list representations -/

/-- A list `qs` of quadruples faithfully represents a set `M` of strings over `Fin σ` relative to
`S` if `qs` and its decoded RLE image are duplicate-free, every quadruple satisfies the Lemma 13
bounds, and `decodeQuad (rleNat S)` maps `qs` bijectively onto `{ rleNat w | w ∈ M }`. -/
structure RepresentsMawSet {σ : ℕ} (S : List (Fin σ)) (M : Finset (List (Fin σ)))
    (qs : List MawQuad) : Prop where
  /-- The emitted quadruple list has no duplicates. -/
  nodup : qs.Nodup
  /-- The decoded RLE list has no duplicates. -/
  nodup_decode : (qs.map (decodeQuad (rleNat S))).Nodup
  /-- Every quadruple satisfies the Lemma 13 index and magnitude bounds. -/
  bounds : ∀ q ∈ qs, q.ch < σ ∧ q.k ≤ S.length + 1 ∧ q.p ≤ rleSize S ∧ q.r ≤ rleSize S ∧
    (1 ≤ q.r → 1 ≤ q.p ∧ q.p - 1 + q.r ≤ rleSize S)
  /-- Membership characterization in `M` via decoding. -/
  mem_iff : ∀ w : List (Fin σ), w ∈ M ↔ rleNat w ∈ qs.map (decodeQuad (rleNat S))
  /-- Every decoded RLE comes from a string in `M`. -/
  surj : ∀ rs ∈ qs.map (decodeQuad (rleNat S)), ∃ w ∈ M, rleNat w = rs

/-- A faithful quadruple-list representation has length equal to `M.card`. -/
theorem RepresentsMawSet.length_eq_card {σ : ℕ} {S : List (Fin σ)} {M : Finset (List (Fin σ))}
    {qs : List MawQuad} (h : RepresentsMawSet S M qs) : qs.length = M.card := by
  obtain ⟨-, hnodup_map, -, hiff, hsurj⟩ := h
  have heq : (qs.map (decodeQuad (rleNat S))).toFinset = M.image rleNat := by
    ext rs
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hrs
      obtain ⟨w, hw, rfl⟩ := hsurj rs hrs
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hiff w).mp hw
  have h1 : (qs.map (decodeQuad (rleNat S))).toFinset.card = qs.length := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have h2 : (M.image rleNat).card = M.card :=
    Finset.card_image_of_injective M fun _ _ h => rleNat_injective h
  rw [← h1, heq, h2]

/-- Concatenating faithful representations of disjoint sets yields a faithful representation of
their union. -/
theorem RepresentsMawSet.append {σ : ℕ} {S : List (Fin σ)} {M₁ M₂ : Finset (List (Fin σ))}
    {qs₁ qs₂ : List MawQuad} (hdisj : Disjoint M₁ M₂)
    (h₁ : RepresentsMawSet S M₁ qs₁) (h₂ : RepresentsMawSet S M₂ qs₂) :
    RepresentsMawSet S (M₁ ∪ M₂) (qs₁ ++ qs₂) := by
  obtain ⟨hn₁, hnm₁, hb₁, hiff₁, hsurj₁⟩ := h₁
  obtain ⟨hn₂, hnm₂, hb₂, hiff₂, hsurj₂⟩ := h₂
  have hdisj_map : List.Disjoint (qs₁.map (decodeQuad (rleNat S)))
      (qs₂.map (decodeQuad (rleNat S))) := by
    intro rs hrs₁ hrs₂
    obtain ⟨w₁, hw₁, rfl⟩ := hsurj₁ rs hrs₁
    obtain ⟨w₂, hw₂, heq⟩ := hsurj₂ _ hrs₂
    have hweq : w₁ = w₂ := rleNat_injective heq.symm
    subst hweq
    exact Finset.disjoint_left.mp hdisj hw₁ hw₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hn₁, hn₂, fun q hq₁ q' hq₂ heq => ?_⟩
    subst heq
    exact hdisj_map (List.mem_map_of_mem hq₁) (List.mem_map_of_mem hq₂)
  · rw [List.map_append, List.nodup_append]
    exact ⟨hnm₁, hnm₂, fun rs hrs₁ rs' hrs₂ heq => hdisj_map hrs₁ (heq ▸ hrs₂)⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb₁ q hq
    · exact hb₂ q hq
  · intro w
    rw [Finset.mem_union, List.map_append, List.mem_append, hiff₁ w, hiff₂ w]
  · intro rs hrs
    rw [List.map_append, List.mem_append] at hrs
    rcases hrs with hrs | hrs
    · obtain ⟨w, hw, rfl⟩ := hsurj₁ rs hrs
      exact ⟨w, Finset.mem_union_left M₂ hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := hsurj₂ rs hrs
      exact ⟨w, Finset.mem_union_right M₁ hw, rfl⟩

/-- Prefix-index properties for a strictly increasing list `L : List ℕ` at threshold `k`,
supporting linear-time two-pointer scans on Word RAM. -/
theorem sorted_lt_prefix {L : List ℕ} (hsorted : L.Pairwise (· < ·)) (k : ℕ) :
    let idx := (L.filter (· < k)).length
    L.filter (· < k) = L.take idx ∧
    idx ≤ L.length ∧
    (∀ t (ht : t < idx), L[t]'(Nat.lt_of_lt_of_le ht (List.length_filter_le _ _)) < k) ∧
    (∀ t, idx ≤ t → ∀ (ht' : t < L.length), k ≤ L[t]'ht') ∧
    (k ∈ L → ∃ hlt : idx < L.length, L[idx]'hlt = k ∧ (L.filter (· < k + 1)).length = idx + 1) ∧
    (k ∉ L → (∀ hlt : idx < L.length, L[idx]'hlt ≠ k) ∧
      (L.filter (· < k + 1)).length = idx) := by
  intro idx
  have hidx_le : idx ≤ L.length := List.length_filter_le _ _
  have hfilt_eq : L.filter (· < k) = L.take idx := by
    have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) →
        l.filter (· < k) = l.take (l.filter (· < k)).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hp
        rw [List.pairwise_cons] at hp
        by_cases hx : x < k
        · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.length_cons,
            List.take_succ_cons]
          congr 1; exact ih hp.2
        · have hemp : xs.filter (· < k) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [decide_eq_true_eq]
            have := hp.1 y hy; omega
          simp [hx, hemp]
    exact hgen L hsorted
  have hlt_all : ∀ t (ht : t < idx), L[t]'(by omega) < k := by
    intro t ht
    have hlen_t : t < (L.take idx).length := by simp; omega
    have hmem : L[t]'(by omega) ∈ L.take idx := by
      have : (L.take idx)[t]'hlen_t = L[t]'(by omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem hlen_t
    rw [← hfilt_eq, List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2
  have hge_all : ∀ t (ht : idx ≤ t) (ht' : t < L.length), k ≤ L[t]'ht' := by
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
  have hfilt_step : ∀ (l : List ℕ), l.Pairwise (· < ·) →
      (k ∈ l → (l.filter (· < k + 1)).length = (l.filter (· < k)).length + 1) ∧
      (k ∉ l → (l.filter (· < k + 1)).length = (l.filter (· < k)).length) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hp
      rw [List.pairwise_cons] at hp
      have ih' := ih hp.2
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hxs
        · have h1 : xs.filter (· < k + 1) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [decide_eq_true_eq]
            have := hp.1 y hy; omega
          have h2 : xs.filter (· < k) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [decide_eq_true_eq]
            have := hp.1 y hy; omega
          simp only [List.filter_cons, decide_eq_true (Nat.lt_succ_self k),
            decide_eq_false (Nat.lt_irrefl k), Bool.false_eq_true, ↓reduceIte, h1, h2,
            List.length_cons, List.length_nil]
        · have hne : x ≠ k := fun h => by subst h; exact Nat.lt_irrefl x (hp.1 x hxs)
          by_cases hxk : x < k
          · simp only [List.filter_cons, decide_eq_true (by omega : x < k + 1),
              decide_eq_true hxk, ↓reduceIte, List.length_cons, ih'.1 hxs]
          · simp only [List.filter_cons, decide_eq_false (by omega : ¬(x < k + 1)),
              decide_eq_false hxk, Bool.false_eq_true, ↓reduceIte, ih'.1 hxs]
      · intro hnot
        have hne : x ≠ k := fun h => hnot (h ▸ List.mem_cons_self)
        have hxs : k ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
        by_cases hxk : x < k
        · simp only [List.filter_cons, decide_eq_true (by omega : x < k + 1),
            decide_eq_true hxk, ↓reduceIte, List.length_cons, ih'.2 hxs]
        · simp only [List.filter_cons, decide_eq_false (by omega : ¬(x < k + 1)),
            decide_eq_false hxk, Bool.false_eq_true, ↓reduceIte, ih'.2 hxs]
  refine ⟨hfilt_eq, hidx_le, hlt_all, hge_all, ?_, ?_⟩
  · intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨t, ht, hLt⟩ := hmem
    have ht_ge : idx ≤ t := by
      by_contra hlt; have := hlt_all t (by omega); omega
    have ht_eq : t = idx := by
      by_contra hne
      have := (List.pairwise_iff_getElem.mp hsorted) idx t (by omega) ht (by omega)
      have := hge_all idx le_rfl (by omega)
      omega
    subst ht_eq
    exact ⟨ht, hLt, (hfilt_step L hsorted).1 (hLt ▸ List.getElem_mem ht)⟩
  · intro hnot
    refine ⟨fun hlt heq => hnot (heq ▸ List.getElem_mem hlt), (hfilt_step L hsorted).2 hnot⟩

end Papers.arxiv_2202_13591
