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
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2202_13591.UpperBoundsSimple

import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Constant-Space Quadruple Representation and Word-RAM Retrieval (Lemma 13)

This module formalizes Lemma 13 (`lem:maw_in_constant_space`, `main.tex:659-673`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`) on the `Cslib.WordRAM` standard Word-RAM
model.

## Main definitions

- `rleNat`, `encodeRLE`: integer-alphabet RLE encoding and flat `List ℕ` serialization.
- `MawQuad`: `@[ext]` structure representing a constant-space quadruple `(a, k, p, r)`.
- `encodeQuads`, `decodeQuad`: flat 4-word serialization and exact RLE decoder covering all five
  MAW types `ℳ₁, …, ℳ₅`.
- `retrieveRLEProgram`: `Cslib.WordRAM.Program .standard 16` retrieving
  `encodeRLE (decodeQuad rs q)` from `[q.ch, q.k, q.p, q.r] ++ encodeRLE rs`.

## Main results

- `exists_mawQuad`: every MAW `w ∈ MAW(S)` over `Fin σ` admits a quadruple `q : MawQuad` with
  `q.ch < σ`, `q.k ≤ S.length + 1`, `q.p ≤ rleSize S`, `q.r ≤ rleSize S`, and
  `decodeQuad (rleNat S) q = rleNat w`.
- `retrieveRLE_executesList` (Lemma 13, `lem:maw_in_constant_space`, `main.tex:659-673`):
  `retrieveRLEProgram` outputs `encodeRLE (rleNat w)` in `O(R(w))` Word-RAM instructions at every
  fitting word size `w`.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-! ### Integer-alphabet RLE and `MawQuad` encoding/decoding -/

section QuadrupleEncoding

/-- Integer-valued RLE of a string over `Fin σ`. -/
@[expose] def rleNat {σ : ℕ} (w : List (Fin σ)) : List (ℕ × ℕ) :=
  (rle w).map fun p => (p.1.val, p.2)

/-- Flat `List ℕ` serialization `[c₀, e₀, c₁, e₁, ...]` of a `List (ℕ × ℕ)`. -/
@[expose] def encodeRLE (rs : List (ℕ × ℕ)) : List ℕ :=
  rs.flatMap fun p => [p.1, p.2]

/-- Expresses `rleNat w` as mapping each run `(a, e)` of `rle w` to `(a.val, e)`. -/
theorem rleNat_eq_map {σ : ℕ} (w : List (Fin σ)) :
    rleNat w = (rle w).map (fun p => (p.1.val, p.2)) := by rfl

/-- Membership characterization of `rleNat w`. -/
theorem mem_rleNat_iff {σ : ℕ} {w : List (Fin σ)} {p : ℕ × ℕ} :
    p ∈ rleNat w ↔ ∃ q ∈ rle w, (q.1.val, q.2) = p := by
  simp [rleNat]

theorem length_rleNat {σ : ℕ} (w : List (Fin σ)) :
    (rleNat w).length = rleSize w := by
  simp [rleNat, rleSize_eq_length_rle]

theorem rleNat_injective {σ : ℕ} {w₁ w₂ : List (Fin σ)} (h : rleNat w₁ = rleNat w₂) :
    w₁ = w₂ := by
  have hmap : rle w₁ = rle w₂ := by
    refine List.map_injective_iff.mpr ?_ h
    intro p₁ p₂ hp
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (Fin.ext hp.1) hp.2
  rw [← expandRLE_rle w₁, hmap, expandRLE_rle]

theorem length_encodeRLE (rs : List (ℕ × ℕ)) :
    (encodeRLE rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons p rest ih => simp [encodeRLE]; omega

theorem encodeRLE_append (rs₁ rs₂ : List (ℕ × ℕ)) :
    encodeRLE (rs₁ ++ rs₂) = encodeRLE rs₁ ++ encodeRLE rs₂ := by
  simp [encodeRLE, List.flatMap_append]

/-- Membership characterization of `encodeRLE rs`. -/
theorem mem_encodeRLE_iff {rs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ encodeRLE rs ↔ ∃ p ∈ rs, x = p.1 ∨ x = p.2 := by
  simp [encodeRLE]

theorem getElem_encodeRLE_even (rs : List (ℕ × ℕ)) (i : ℕ) (hi : i < rs.length) :
    (encodeRLE rs)[2 * i]'(by rw [length_encodeRLE]; omega) = rs[i].1 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons p rest ih =>
    cases i with
    | zero => simp [encodeRLE]
    | succ i' =>
      have h1 : encodeRLE (p :: rest) = p.1 :: p.2 :: encodeRLE rest := by simp [encodeRLE]
      have h2 : (p.1 :: p.2 :: encodeRLE rest)[2 * (i' + 1)]'(by
          simp [length_encodeRLE]; simp at hi; omega) =
          (encodeRLE rest)[2 * i']'(by rw [length_encodeRLE]; simp at hi; omega) := by
        simp [show 2 * (i' + 1) = 2 * i' + 2 by omega]
      have h3 := h2.trans (ih i' (by simp at hi; omega))
      simpa only [h1, List.getElem_cons_succ] using h3

theorem getElem_encodeRLE_odd (rs : List (ℕ × ℕ)) (i : ℕ) (hi : i < rs.length) :
    (encodeRLE rs)[2 * i + 1]'(by rw [length_encodeRLE]; omega) = rs[i].2 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons p rest ih =>
    cases i with
    | zero => simp [encodeRLE]
    | succ i' =>
      have h1 : encodeRLE (p :: rest) = p.1 :: p.2 :: encodeRLE rest := by simp [encodeRLE]
      have h2 : (p.1 :: p.2 :: encodeRLE rest)[2 * (i' + 1) + 1]'(by
          simp [length_encodeRLE]; simp at hi; omega) =
          (encodeRLE rest)[2 * i' + 1]'(by rw [length_encodeRLE]; simp at hi; omega) := by
        simp [show 2 * (i' + 1) + 1 = 2 * i' + 1 + 2 by omega]
      have h3 := h2.trans (ih i' (by simp at hi; omega))
      simpa only [h1, List.getElem_cons_succ] using h3

theorem encodeRLE_injective {rs₁ rs₂ : List (ℕ × ℕ)} (h : encodeRLE rs₁ = encodeRLE rs₂) :
    rs₁ = rs₂ := by
  have hlen : rs₁.length = rs₂.length := by
    have := congrArg List.length h
    rw [length_encodeRLE, length_encodeRLE] at this
    omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have he : (encodeRLE rs₁)[2 * i]'(by rw [length_encodeRLE]; omega) =
      (encodeRLE rs₂)[2 * i]'(by rw [length_encodeRLE]; omega) := by simp [h]
  have ho : (encodeRLE rs₁)[2 * i + 1]'(by rw [length_encodeRLE]; omega) =
      (encodeRLE rs₂)[2 * i + 1]'(by rw [length_encodeRLE]; omega) := by simp [h]
  rw [getElem_encodeRLE_even rs₁ i hi₁, getElem_encodeRLE_even rs₂ i hi₂] at he
  rw [getElem_encodeRLE_odd rs₁ i hi₁, getElem_encodeRLE_odd rs₂ i hi₂] at ho
  exact Prod.ext he ho

/-- Constant-space quadruple `(a, k, p, r)` representing a MAW (`main.tex:661-662`). -/
@[ext] structure MawQuad where
  /-- Leading character `a ∈ Σ` (encoded as `ℕ`). -/
  ch : ℕ
  /-- Exponent parameter `k` (`0 ≤ k ≤ |T|`). -/
  k : ℕ
  /-- 1-based starting run index `p` in `rle(S)` (`0` when `r = 0`). -/
  p : ℕ
  /-- Run-span parameter `r` (`0 ≤ r ≤ m`). -/
  r : ℕ
  deriving DecidableEq, Repr

/-- Flat 4-word serialization of a list of MAW quadruples. -/
@[expose] def encodeQuads (qs : List MawQuad) : List ℕ :=
  qs.flatMap fun q => [q.ch, q.k, q.p, q.r]

theorem length_encodeQuads (qs : List MawQuad) :
    (encodeQuads qs).length = 4 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp [encodeQuads]; omega

theorem encodeQuads_append (qs₁ qs₂ : List MawQuad) :
    encodeQuads (qs₁ ++ qs₂) = encodeQuads qs₁ ++ encodeQuads qs₂ := by
  simp [encodeQuads, List.flatMap_append]

/-- Serialization of the empty list of MAW quadruples is empty. -/
theorem encodeQuads_nil : encodeQuads [] = [] := by rfl

/-- Serialization of a cons of MAW quadruples. -/
theorem encodeQuads_cons (q : MawQuad) (qs : List MawQuad) :
    encodeQuads (q :: qs) = [q.ch, q.k, q.p, q.r] ++ encodeQuads qs := by rfl

/-- Serialization of a single MAW quadruple. -/
theorem encodeQuads_singleton (q : MawQuad) :
    encodeQuads [q] = [q.ch, q.k, q.p, q.r] := by
  simp [encodeQuads]

/-- Unified exact RLE decoder from `(rs, q)` covering all five MAW types `ℳ₁, …, ℳ₅`:
- `r = 0`: `[(a, k)]` (`ℳ₁`).
- `r = 1`: `[(a, 1), (c₀, 1)]` (`ℳ₂`).
- `r ≥ 2, a ≠ c₀`: `[(a, 1), (c₀, k)] ++ rs[idx+1..idx+r-2] ++ [(c_{last}, 1)]` (`ℳ₃ ∪ ℳ₄`).
- `r ≥ 2, a = c₀, k = 0`: `[(a, e₀ + 1)] ++ rs[idx+1..idx+r-2] ++ [(c_{last}, 1)]`
  (`ℳ₅` with `e₀ ≥ 2, e_{last} = 1`).
- `r ≥ 2, a = c₀, k ≥ 1`: `[(a, k)] ++ rs[idx+1..idx+r-2] ++ [(c_{last}, e_{last} + 1)]`
  (`ℳ₅` with `e_{last} ≥ 2`). -/
@[expose] def decodeQuad (rs : List (ℕ × ℕ)) (q : MawQuad) : List (ℕ × ℕ) :=
  if q.r = 0 then
    [(q.ch, q.k)]
  else
    let idx := q.p - 1
    let first := rs.getD idx (0, 0)
    if q.r = 1 then
      [(q.ch, 1), (first.1, 1)]
    else
      let mid := listSlice rs (idx + 1) (idx + q.r - 1)
      let last := rs.getD (idx + q.r - 1) (0, 0)
      if q.ch = first.1 then
        if q.k = 0 then
          (q.ch, first.2 + 1) :: mid ++ [(last.1, 1)]
        else
          (q.ch, q.k) :: mid ++ [(last.1, last.2 + 1)]
      else
        (q.ch, 1) :: (first.1, q.k) :: mid ++ [(last.1, 1)]

theorem decodeQuad_r_zero (rs : List (ℕ × ℕ)) (a k p : ℕ) :
    decodeQuad rs ⟨a, k, p, 0⟩ = [(a, k)] := by
  simp [decodeQuad]

theorem decodeQuad_r_one (rs : List (ℕ × ℕ)) (a k p : ℕ) :
    decodeQuad rs ⟨a, k, p, 1⟩ = [(a, 1), ((rs.getD (p - 1) (0, 0)).1, 1)] := by
  simp [decodeQuad]

theorem decodeQuad_r_ge_two_ne (rs : List (ℕ × ℕ)) {a k p r : ℕ}
    (hr : 2 ≤ r) (hne : a ≠ (rs.getD (p - 1) (0, 0)).1) :
    decodeQuad rs ⟨a, k, p, r⟩ =
      (a, 1) :: ((rs.getD (p - 1) (0, 0)).1, k) ::
        listSlice rs (p - 1 + 1) (p - 1 + r - 1) ++
        [((rs.getD (p - 1 + r - 1) (0, 0)).1, 1)] := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  unfold decodeQuad; dsimp only
  simp only [hr0, hr1, hne, ↓reduceIte]

theorem decodeQuad_r_ge_two_eq_zero (rs : List (ℕ × ℕ)) {a p r : ℕ}
    (hr : 2 ≤ r) (heq : a = (rs.getD (p - 1) (0, 0)).1) :
    decodeQuad rs ⟨a, 0, p, r⟩ =
      (a, (rs.getD (p - 1) (0, 0)).2 + 1) ::
        listSlice rs (p - 1 + 1) (p - 1 + r - 1) ++
        [((rs.getD (p - 1 + r - 1) (0, 0)).1, 1)] := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  unfold decodeQuad; dsimp only
  simp [hr0, hr1, heq]

theorem decodeQuad_r_ge_two_eq_pos (rs : List (ℕ × ℕ)) {a k p r : ℕ}
    (hr : 2 ≤ r) (heq : a = (rs.getD (p - 1) (0, 0)).1) (hk : 1 ≤ k) :
    decodeQuad rs ⟨a, k, p, r⟩ =
      (a, k) :: listSlice rs (p - 1 + 1) (p - 1 + r - 1) ++
        [((rs.getD (p - 1 + r - 1) (0, 0)).1, (rs.getD (p - 1 + r - 1) (0, 0)).2 + 1)] := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  have hk0 : k ≠ 0 := by omega
  unfold decodeQuad; dsimp only
  simp [hr0, hr1, heq, hk0]

/-- Indexing into `rleNat w`. -/
theorem getElem_rleNat {σ : ℕ} (w : List (Fin σ)) {i : ℕ} (hi : i < (rle w).length) :
    (rleNat w)[i]'(by rw [rleNat, List.length_map]; exact hi) =
      (((rle w)[i]'hi).1.val, ((rle w)[i]'hi).2) := by
  simp only [rleNat, List.getElem_map]

/-- Default-returning lookup into `rleNat w` at a valid run index. -/
theorem getD_rleNat {σ : ℕ} (w : List (Fin σ)) {i : ℕ} (hi : i < (rle w).length) :
    (rleNat w).getD i (0, 0) = (((rle w)[i]'hi).1.val, ((rle w)[i]'hi).2) := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [rleNat, List.length_map]; exact hi),
    Option.getD_some, getElem_rleNat]

private theorem rle_tail_of_first_one_fin {σ : ℕ} {w : List (Fin σ)}
    (hr2 : 2 ≤ (rle w).length) (hf : ((rle w)[0]'(by omega)).2 = 1) :
    rle w.tail = (rle w).tail := by
  cases hr : rle w with
  | nil => rw [hr] at hr2; simp at hr2
  | cons p rest =>
    rcases p with ⟨a, e⟩
    have he1 : e = 1 := by simpa [hr] using hf
    subst he1
    have hw : w = a :: expandRLE rest := by
      rw [← expandRLE_rle w, hr, expandRLE_cons]; simp
    have hval_rest : IsValidRLE rest :=
      (isValidRLE_rle w).infix (by rw [hr]; exact ⟨[(a, 1)], [], by simp⟩)
    rw [hw, List.tail_cons, rle_expandRLE hval_rest, List.tail_cons]

private theorem exp_le_length_of_mem_rle {β : Type*} [DecidableEq β] {w : List β} {p : β × ℕ}
    (hp : p ∈ rle w) : p.2 ≤ w.length := by
  have hlen : w.length = ((rle w).map Prod.snd).sum := by
    rw [← length_expandRLE, expandRLE_rle]
  rw [hlen]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem exists_mawQuad_bridge {σ : ℕ} {S w : List (Fin σ)} (hmaw : IsMAW S w)
    (hr3 : 3 ≤ rleSize w) (hbr : IsBridge w) :
    ∃ q : MawQuad,
      q.ch < σ ∧ q.k ≤ S.length + 1 ∧ q.p ≤ rleSize S ∧ q.r ≤ rleSize S ∧
      (1 ≤ q.r → 1 ≤ q.p ∧ q.p - 1 + q.r ≤ rleSize S) ∧
      decodeQuad (rleNat S) q = rleNat w := by
  have hvalS := isValidRLE_rle S
  have hvalw := isValidRLE_rle w
  have hS_len : (rleNat S).length = (rle S).length := List.length_map _
  obtain ⟨hr2, hfirst, hlast⟩ := isBridge_iff_rle.mp hbr
  set L := (rle w).length with hL_def
  have hL3 : 3 ≤ L := hr3
  have hrtail : rle w.tail = (rle w).tail := rle_tail_of_first_one_fin (by omega) hfirst
  have htl_inf : expandRLE (rle w.tail) <:+: expandRLE (rle S) := by
    rw [expandRLE_rle, expandRLE_rle]; exact (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
  have htl_len : (rle w.tail).length = L - 1 := by rw [hrtail, List.length_tail, hL_def]
  obtain ⟨idx, hlen, hk_le, hch0, hmid, hch_last, -⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle w.tail) hvalS (by omega)).mp htl_inf
  set a := ((rle w)[0]'(by omega)).1
  set k := ((rle w)[1]'(by omega)).2
  have hk_bound : k ≤ S.length + 1 := by
    have h1 : k = ((rle w.tail)[0]'(by omega)).2 := by simp [k, hrtail]
    have h2 : ((rle S)[idx]'(by omega)).2 ≤ S.length :=
      exp_le_length_of_mem_rle (List.getElem_mem _)
    omega
  have hch0' : ((rle S)[idx]'(by omega)).1 = ((rle w)[1]'(by omega)).1 := by
    simpa [hrtail] using hch0
  have hne_a : a.val ≠ ((rleNat S).getD idx (0, 0)).1 := by
    rw [getD_rleNat S (by omega)]; dsimp only; rw [hch0']
    have hchain := (List.isChain_iff_getElem.mp hvalw.chain) 0 (by omega)
    exact fun heq => hchain (Fin.ext heq)
  refine ⟨⟨a.val, k, idx + 1, L - 1⟩, a.isLt, hk_bound,
    by dsimp; rw [rleSize_eq_length_rle]; omega, by dsimp; rw [rleSize_eq_length_rle]; omega,
    fun _ => ⟨by dsimp; omega, by dsimp; rw [rleSize_eq_length_rle]; omega⟩, ?_⟩
  rw [decodeQuad_r_ge_two_ne (rleNat S) (by omega) (by simpa using hne_a)]
  simp only [Nat.add_sub_cancel]
  have hmid_len : (listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1)).length = L - 3 := by
    rw [length_listSlice _ (by rw [hS_len]; omega)]; omega
  have hlen_lhs : ((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
      listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1) ++
      [(((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1)]).length = L := by
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil, hmid_len]
    omega
  have hlen_rhs : (rleNat w).length = L := by rw [rleNat, List.length_map, hL_def]
  refine List.ext_getElem (by rw [hlen_lhs, hlen_rhs]) fun j hj₁ hj₂ => ?_
  have hjL : j < L := by rw [hlen_rhs] at hj₂; exact hj₂
  have hget0 : ((rleNat S).getD idx (0, 0)).1 = ((rle w)[1]'(by omega)).1.val := by
    rw [getD_rleNat S (by omega)]; exact congrArg Fin.val hch0'
  have hgetL : ((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1 =
      ((rle w)[L - 1]'(by omega)).1.val := by
    rw [getD_rleNat S (by omega)]
    have hidx_eq : (rle S)[idx + (L - 1) - 1]'(by omega) =
        (rle S)[idx + ((rle w.tail).length - 1)]'(by omega) := by congr 1; omega
    have htl_l : (rle w.tail)[(rle w.tail).length - 1]'(by omega) = (rle w)[L - 1]'(by omega) := by
      simp only [hrtail, List.getElem_tail]; congr 1; rw [List.length_tail, ← hL_def]; omega
    dsimp only; rw [hidx_eq, hch_last, htl_l]
  rw [getElem_rleNat w (by rw [← hL_def]; exact hjL)]
  by_cases hj0 : j = 0
  · subst hj0; simp [a, hfirst]
  · by_cases hj1 : j = 1
    · subst hj1; simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hget0]
    · by_cases hjl : j = L - 1
      · subst hjl
        have h1 : (((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
            listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1)) ++
            [(((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1)])[L - 1]'(by
              simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]; omega) =
            (((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1) := by
          rw [List.getElem_append_right (by simp only [List.length_cons, hmid_len]; omega)]
          simp [hmid_len]
        have h2 : ((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
            listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1) ++
            [(((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1)])[L - 1]'hj₁ =
            (((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1) := by
          simpa only [List.cons_append] using h1
        rw [h2]; exact Prod.ext hgetL hlast.symm
      · have h1 : (((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
            listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1)) ++
            [(((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1)])[j]'(by
              simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]; omega) =
            ((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
              listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1))[j]'(by
                simp only [List.length_cons, hmid_len]; omega) :=
          List.getElem_append_left (by simp only [List.length_cons, hmid_len]; omega)
        have h2 : ((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
            listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1) ++
            [(((rleNat S).getD (idx + (L - 1) - 1) (0, 0)).1, 1)])[j]'hj₁ =
            ((a.val, 1) :: (((rleNat S).getD idx (0, 0)).1, k) ::
              listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1))[j]'(by
                simp only [List.length_cons, hmid_len]; omega) := by
          simpa only [List.cons_append] using h1
        rw [h2]
        rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ j) with ⟨j', rfl⟩
        rw [List.getElem_cons_succ, List.getElem_cons_succ,
          getElem_listSlice (rleNat S) (idx + 1) (idx + (L - 1) - 1) j' (by omega),
          getElem_rleNat S (by omega)]
        have hm := hmid (j' + 1) (by omega) (by omega)
        have hidx_eq : (rle S)[idx + 1 + j']'(by omega) =
            (rle S)[idx + (j' + 1)]'(by omega) := by congr 1; omega
        rw [hidx_eq, hm]
        simp only [hrtail, List.getElem_tail]

/-- Every MAW `w` for `S : List (Fin σ)` admits a valid quadruple `q : MawQuad` with
`q.ch < σ`, `q.k ≤ S.length + 1`, `q.p ≤ R(S)`, `q.r ≤ R(S)`, and
`decodeQuad (rleNat S) q = rleNat w` (`main.tex:660-672`). -/
theorem exists_mawQuad {σ : ℕ} {S w : List (Fin σ)} (hmaw : IsMAW S w) :
    ∃ q : MawQuad,
      q.ch < σ ∧ q.k ≤ S.length + 1 ∧ q.p ≤ rleSize S ∧ q.r ≤ rleSize S ∧
      (1 ≤ q.r → 1 ≤ q.p ∧ q.p - 1 + q.r ≤ rleSize S) ∧
      decodeQuad (rleNat S) q = rleNat w := by
  have hvalS := isValidRLE_rle S
  have hvalw := isValidRLE_rle w
  have hS_len : (rleNat S).length = (rle S).length := List.length_map _
  rcases types_exhaustive hmaw.ne_nil with ht1 | ht2 | ht3 | ht4 | ht5
  · -- Type 1: w = a^k
    have hr1 : (rle w).length = 1 := isType1_iff.mp ht1
    rcases List.length_eq_one_iff.mp hr1 with ⟨⟨a, k⟩, hrw⟩
    have hk_le : k ≤ S.length + 1 := by
      have hdl := (isMAW_iff_dropLast_tail.mp hmaw).2.2.1
      have hlen_w : w.length = k := by
        rw [← expandRLE_rle w, hrw, expandRLE_singleton, List.length_replicate]
      have hlen_dl : w.dropLast.length ≤ S.length := hdl.length_le
      rw [List.length_dropLast, hlen_w] at hlen_dl
      omega
    refine ⟨⟨a.val, k, 0, 0⟩, a.isLt, hk_le, Nat.zero_le _, Nat.zero_le _,
      fun h => by dsimp at h; omega, ?_⟩
    simp [decodeQuad_r_zero, rleNat, hrw]
  · -- Type 2: w = ab
    obtain ⟨a, b, hab, rfl⟩ := isType2_iff_pair.mp ht2
    have hb_inf : [b] <:+: S := hmaw.proper_infix [b] ⟨[a], [], rfl⟩ (by simp)
    have hb_mem : b ∈ S := hb_inf.subset List.mem_cons_self
    obtain ⟨q, hq_mem, hq_ch⟩ := mem_iff_exists_mem_rle.mp hb_mem
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq_mem
    have hrw : rle [a, b] = [(a, 1), (b, 1)] := rle_pair_ne hab
    refine ⟨⟨a.val, 1, idx + 1, 1⟩, a.isLt, by dsimp; omega,
      by dsimp; rw [rleSize_eq_length_rle]; omega, by dsimp; rw [rleSize_eq_length_rle]; omega,
      fun _ => ⟨by dsimp; omega, by dsimp; rw [rleSize_eq_length_rle]; omega⟩, ?_⟩
    rw [decodeQuad_r_one, Nat.add_sub_cancel, getD_rleNat S hidx_lt]
    simp [rleNat, hidx_eq, hq_ch, hrw]
  · -- Type 3: bridge with R(w) = 3
    obtain ⟨h3, hbr⟩ := isType3_iff.mp ht3
    exact exists_mawQuad_bridge hmaw (by omega) hbr
  · -- Type 4: bridge with R(w) ≥ 4
    obtain ⟨h4, hbr⟩ := isType4_iff.mp ht4
    exact exists_mawQuad_bridge hmaw (by omega) hbr
  · -- Type 5: R(w) ≥ 2, not a bridge (so e_first ≥ 2 or e_last ≥ 2)
    obtain ⟨hr2, -, hnbr⟩ := isType5_iff.mp ht5
    set L := (rle w).length with hL_def
    have hL2 : 2 ≤ L := hr2
    have hf_pos : 1 ≤ ((rle w)[0]'(by omega)).2 := hvalw.pos _ (List.getElem_mem _)
    have hl_pos : 1 ≤ ((rle w)[L - 1]'(by omega)).2 := hvalw.pos _ (List.getElem_mem _)
    by_cases hlast2 : 2 ≤ ((rle w)[L - 1]'(by omega)).2
    · -- Subcase 5a: e_last ≥ 2 -> use w.dropLast, k = e_first ≥ 1, r = L
      have hne_rw : rle w ≠ [] := by intro h; rw [h] at hL_def; simp at hL_def; omega
      set lastRun := (rle w).getLast hne_rw
      have hgl_eq : lastRun = (rle w)[L - 1]'(by omega) := List.getLast_eq_getElem hne_rw
      have hsplit : (rle w).dropLast ++ [lastRun] = rle w := List.dropLast_append_getLast hne_rw
      set dlRuns := (rle w).dropLast ++ [(lastRun.1, lastRun.2 - 1)]
      have hdl_len : dlRuns.length = L := by simp [dlRuns, hL_def]; omega
      have hdl_val : IsValidRLE dlRuns := by
        refine ⟨fun q hq => ?_, ?_⟩
        · rcases List.mem_append.mp hq with hq1 | hq2
          · exact hvalw.pos q (by rw [← hsplit]; exact List.mem_append_left _ hq1)
          · simp only [List.mem_singleton] at hq2; subst hq2; rw [hgl_eq]; omega
        · rw [List.isChain_iff_getElem]
          intro j hj
          have hj' : j + 1 < L := by rw [hdl_len] at hj; exact hj
          have hch := (List.isChain_iff_getElem.mp hvalw.chain) j hj'
          have hg1 : (dlRuns[j]'(by omega)).1 = ((rle w)[j]'(by omega)).1 := by
            have hlt : j < (rle w).dropLast.length := by simp; omega
            simp only [dlRuns, List.getElem_append_left hlt, List.getElem_dropLast]
          have hg2 : (dlRuns[j + 1]'hj).1 = ((rle w)[j + 1]'(by omega)).1 := by
            by_cases hlt : j + 1 < (rle w).dropLast.length
            · simp only [dlRuns, List.getElem_append_left hlt, List.getElem_dropLast]
            · have heq : j + 1 = (rle w).dropLast.length := by simp at hlt ⊢; omega
              have hge : (rle w).dropLast.length ≤ j + 1 := by omega
              have hidx0 : j + 1 - (rle w).dropLast.length = 0 := by omega
              simp only [dlRuns, List.getElem_append_right hge, hidx0, List.getElem_cons_zero,
                hgl_eq]
              congr 2; rw [List.length_dropLast, ← hL_def] at heq; omega
          rw [hg1, hg2]; exact hch
      have hdl_eq : w.dropLast = expandRLE dlRuns := by
        have hw_eq : w = expandRLE (rle w).dropLast ++ List.replicate lastRun.2 lastRun.1 := by
          conv_lhs => rw [← expandRLE_rle w, ← hsplit]
          rw [expandRLE_append, expandRLE_singleton]
        have hrep : (List.replicate lastRun.2 lastRun.1).dropLast =
            List.replicate (lastRun.2 - 1) lastRun.1 := by
          have hl2 : 2 ≤ lastRun.2 := by rw [hgl_eq]; exact hlast2
          conv_lhs => rw [show lastRun.2 = (lastRun.2 - 1) + 1 by omega]
          rw [List.replicate_succ', List.dropLast_append_of_ne_nil (List.cons_ne_nil _ []),
            List.dropLast_singleton, List.append_nil]
        have hne_rep : List.replicate lastRun.2 lastRun.1 ≠ [] := by
          intro h; have := congrArg List.length h; simp [hgl_eq] at this; omega
        rw [hw_eq, List.dropLast_append_of_ne_nil hne_rep, hrep, expandRLE_append,
          expandRLE_singleton]
      have hdl_inf : expandRLE dlRuns <:+: expandRLE (rle S) := by
        rw [← hdl_eq, expandRLE_rle]; exact (isMAW_iff_dropLast_tail.mp hmaw).2.2.1
      obtain ⟨idx, hlen, hk0_le, hch0, hmid, hch_last, hlast_le⟩ :=
        (isInfix_expandRLE_ge_two_iff hdl_val hvalS (by omega)).mp hdl_inf
      have hdl_get_lt : ∀ j (hj : j < L - 1), dlRuns[j]'(by omega) = (rle w)[j]'(by omega) := by
        intro j hj
        have hlt : j < (rle w).dropLast.length := by simp; omega
        simp only [dlRuns, List.getElem_append_left hlt, List.getElem_dropLast]
      have hdl_get_last : dlRuns[L - 1]'(by omega) =
          (((rle w)[L - 1]'(by omega)).1, ((rle w)[L - 1]'(by omega)).2 - 1) := by
        have hlen_dl : (rle w).dropLast.length = L - 1 := by rw [List.length_dropLast, hL_def]
        have h1 : ((rle w).dropLast ++ [(lastRun.1, lastRun.2 - 1)])[L - 1]'(by
            rw [List.length_append, hlen_dl, List.length_singleton]; omega) =
            (lastRun.1, lastRun.2 - 1) := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen_dl]
        simpa only [dlRuns, hgl_eq] using h1
      have hS_last_eq : ((rle S)[idx + (L - 1)]'(by omega)).2 =
          ((rle w)[L - 1]'(by omega)).2 - 1 := by
        have hle' : ((rle w)[L - 1]'(by omega)).2 - 1 ≤ ((rle S)[idx + (L - 1)]'(by omega)).2 := by
          have h1 : (rle S)[idx + (dlRuns.length - 1)]'(by omega) =
              (rle S)[idx + (L - 1)]'(by omega) := by congr 1; omega
          have h2 : dlRuns[dlRuns.length - 1]'(by omega) = dlRuns[L - 1]'(by omega) := by
            congr 1; omega
          rw [h1, h2, hdl_get_last] at hlast_le; exact hlast_le
        by_contra hne
        have hge' : ((rle w)[L - 1]'(by omega)).2 ≤
            ((rle S)[idx + (L - 1)]'(by omega)).2 := by omega
        apply hmaw.not_infix
        rw [← expandRLE_rle w, ← expandRLE_rle S,
          isInfix_expandRLE_ge_two_iff hvalw hvalS (by omega)]
        refine ⟨idx, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [hdl_get_lt 0 (by omega)] using hk0_le
        · simpa only [hdl_get_lt 0 (by omega)] using hch0
        · intro j hj1 hj2
          have hm := hmid j hj1 (by omega)
          rwa [hdl_get_lt j (by omega)] at hm
        · have h1 : (rle S)[idx + (dlRuns.length - 1)]'(by omega) =
              (rle S)[idx + (L - 1)]'(by omega) := by congr 1; omega
          have h2 : dlRuns[dlRuns.length - 1]'(by omega) = dlRuns[L - 1]'(by omega) := by
            congr 1; omega
          rw [h1, h2, hdl_get_last] at hch_last
          exact hch_last
        · exact hge'
      set a := ((rle w)[0]'(by omega)).1
      set k := ((rle w)[0]'(by omega)).2
      have hk_bound : k ≤ S.length + 1 := by
        have h1 : k ≤ ((rle S)[idx]'(by omega)).2 := by
          simpa only [hdl_get_lt 0 (by omega)] using hk0_le
        have h2 := exp_le_length_of_mem_rle (List.getElem_mem (l := rle S) (n := idx) (by omega))
        omega
      have heq_a : a.val = ((rleNat S).getD idx (0, 0)).1 := by
        rw [getD_rleNat S (by omega)]
        have hch0' : ((rle S)[idx]'(by omega)).1 = a := by
          simpa only [hdl_get_lt 0 (by omega)] using hch0
        exact (congrArg Fin.val hch0').symm
      refine ⟨⟨a.val, k, idx + 1, L⟩, a.isLt, hk_bound,
        by dsimp; rw [rleSize_eq_length_rle]; omega, by dsimp; rw [rleSize_eq_length_rle]; omega,
        fun _ => ⟨by dsimp; omega, by dsimp; rw [rleSize_eq_length_rle]; omega⟩, ?_⟩
      rw [decodeQuad_r_ge_two_eq_pos (rleNat S) (by omega) (by simpa using heq_a) hf_pos]
      simp only [Nat.add_sub_cancel]
      have hmid_len : (listSlice (rleNat S) (idx + 1) (idx + L - 1)).length = L - 2 := by
        rw [length_listSlice _ (by rw [hS_len]; omega)]; omega
      have hlen_lhs : ((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1) ++
          [(((rleNat S).getD (idx + L - 1) (0, 0)).1,
            ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1)]).length = L := by
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
          hmid_len]
        omega
      have hlen_rhs : (rleNat w).length = L := by rw [rleNat, List.length_map, hL_def]
      refine List.ext_getElem (by rw [hlen_lhs, hlen_rhs]) fun j hj₁ hj₂ => ?_
      have hjL : j < L := by rw [hlen_rhs] at hj₂; exact hj₂
      rw [getElem_rleNat w (by rw [← hL_def]; exact hjL)]
      by_cases hj0 : j = 0
      · subst hj0; simp [a, k]
      · by_cases hjl : j = L - 1
        · subst hjl
          have h1 : (((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1)) ++
              [(((rleNat S).getD (idx + L - 1) (0, 0)).1,
                ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1)])[L - 1]'(by
                simp only [List.length_append, List.length_cons, List.length_nil, hmid_len];
                omega) =
              (((rleNat S).getD (idx + L - 1) (0, 0)).1,
                ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1) := by
            rw [List.getElem_append_right (by simp only [List.length_cons, hmid_len]; omega)]
            simp [hmid_len]
          have h2 : ((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1) ++
              [(((rleNat S).getD (idx + L - 1) (0, 0)).1,
                ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1)])[L - 1]'hj₁ =
              (((rleNat S).getD (idx + L - 1) (0, 0)).1,
                ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1) := by
            simpa only [List.cons_append] using h1
          rw [h2, getD_rleNat S (by omega)]
          have hidx_eq : (rle S)[idx + L - 1]'(by omega) = (rle S)[idx + (L - 1)]'(by omega) := by
            congr 1; omega
          have hch_last' : ((rle S)[idx + (L - 1)]'(by omega)).1 =
              ((rle w)[L - 1]'(by omega)).1 := by
            have h1' : (rle S)[idx + (dlRuns.length - 1)]'(by omega) =
                (rle S)[idx + (L - 1)]'(by omega) := by congr 1; omega
            have h2' : dlRuns[dlRuns.length - 1]'(by omega) = dlRuns[L - 1]'(by omega) := by
              congr 1; omega
            rw [h1', h2', hdl_get_last] at hch_last; exact hch_last
          rw [hidx_eq]
          exact Prod.ext (congrArg Fin.val hch_last') (by rw [hS_last_eq]; omega)
        · have h1 : (((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1)) ++
              [(((rleNat S).getD (idx + L - 1) (0, 0)).1,
                ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1)])[j]'(by
                simp only [List.length_append, List.length_cons, List.length_nil, hmid_len];
                omega) =
              ((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1))[j]'(by
                simp only [List.length_cons, hmid_len]; omega) :=
            List.getElem_append_left (by simp only [List.length_cons, hmid_len]; omega)
          have h2 : ((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1) ++
              [(((rleNat S).getD (idx + L - 1) (0, 0)).1,
                ((rleNat S).getD (idx + L - 1) (0, 0)).2 + 1)])[j]'hj₁ =
              ((a.val, k) :: listSlice (rleNat S) (idx + 1) (idx + L - 1))[j]'(by
                simp only [List.length_cons, hmid_len]; omega) := by
            simpa only [List.cons_append] using h1
          rw [h2]
          rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ j) with ⟨j', rfl⟩
          rw [List.getElem_cons_succ,
            getElem_listSlice (rleNat S) (idx + 1) (idx + L - 1) j' (by omega),
            getElem_rleNat S (by omega)]
          have hm := hmid (j' + 1) (by omega) (by omega)
          have hidx_eq : (rle S)[idx + 1 + j']'(by omega) =
              (rle S)[idx + (j' + 1)]'(by omega) := by congr 1; omega
          rw [hidx_eq, hm, hdl_get_lt (j' + 1) (by omega)]
    · -- Subcase 5b: e_last = 1, hence e_first ≥ 2 -> use w.tail, k = 0, r = L
      have hlast1 : ((rle w)[L - 1]'(by omega)).2 = 1 := by omega
      have hfirst2 : 2 ≤ ((rle w)[0]'(by omega)).2 := by
        by_contra hlt
        exact hnbr (isBridge_iff_rle.mpr ⟨hL2, by omega, hlast1⟩)
      cases hrw : rle w with
      | nil => rw [hrw] at hL_def; simp at hL_def; omega
      | cons p₀ rest =>
        rcases p₀ with ⟨a, e₀⟩
        have he₀2 : 2 ≤ e₀ := by
          have : ((rle w)[0]'(by omega)).2 = e₀ := by simp [hrw]
          omega
        set tlRuns := (a, e₀ - 1) :: rest
        have htl_len : tlRuns.length = L := by rw [hL_def, hrw]; rfl
        have htl_val : IsValidRLE tlRuns := by
          refine ⟨fun q hq => ?_, ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · omega
            · exact hvalw.pos q (by rw [hrw]; exact List.mem_cons_of_mem _ hq)
          · cases rest with
            | nil => rw [hrw] at hL_def; simp at hL_def; omega
            | cons bq rest' =>
              have hc := hvalw.chain
              rw [hrw, List.isChain_cons_cons] at hc
              exact List.isChain_cons_cons.mpr ⟨hc.1, hc.2⟩
        have htl_eq : w.tail = expandRLE tlRuns := by
          have hw_eq : w = a :: (List.replicate (e₀ - 1) a ++ expandRLE rest) := by
            conv_lhs => rw [← expandRLE_rle w, hrw, expandRLE_cons,
              show e₀ = (e₀ - 1) + 1 by omega]
            rw [List.replicate_succ, List.cons_append]
          rw [hw_eq, List.tail_cons, expandRLE_cons]
        have htl_inf : expandRLE tlRuns <:+: expandRLE (rle S) := by
          rw [← htl_eq, expandRLE_rle]; exact (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
        obtain ⟨idx, hlen, hk0_le, hch0, hmid, hch_last, -⟩ :=
          (isInfix_expandRLE_ge_two_iff htl_val hvalS (by omega)).mp htl_inf
        have hS_first_eq : ((rle S)[idx]'(by omega)).2 = e₀ - 1 := by
          dsimp only [tlRuns, List.getElem_cons_zero] at hk0_le
          by_contra hne
          have hge' : e₀ ≤ ((rle S)[idx]'(by omega)).2 := by omega
          apply hmaw.not_infix
          rw [← expandRLE_rle w, ← expandRLE_rle S,
            isInfix_expandRLE_ge_two_iff hvalw hvalS (by omega)]
          refine ⟨idx, by omega, by simp [hrw, hge'], by simpa [hrw, tlRuns] using hch0, ?_, ?_, ?_⟩
          · intro j hj1 hj2
            have hm := hmid j hj1 (by omega)
            cases j with
            | zero => omega
            | succ j' => simpa [hrw, tlRuns] using hm
          · have h1 : (rle S)[idx + (tlRuns.length - 1)]'(by omega) =
                (rle S)[idx + ((rle w).length - 1)]'(by omega) := by congr 1; omega
            have h2 : (tlRuns[tlRuns.length - 1]'(by omega)).1 =
                ((rle w)[(rle w).length - 1]'(by omega)).1 := by
              rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ L - 1) with ⟨k', hk'⟩
              have hlen1 : tlRuns.length - 1 = k' + 1 := by omega
              have hlen2 : (rle w).length - 1 = k' + 1 := by omega
              have ht1 : tlRuns[tlRuns.length - 1]'(by omega) = tlRuns[k' + 1]'(by omega) := by
                congr 1
              have ht2 : (rle w)[(rle w).length - 1]'(by omega) = (rle w)[k' + 1]'(by omega) := by
                congr 1
              rw [ht1, ht2]; simp [tlRuns, hrw]
            rw [h1, h2] at hch_last; exact hch_last
          · rw [hlast1]; exact hvalS.pos _ (List.getElem_mem _)
        have heq_a : a.val = ((rleNat S).getD idx (0, 0)).1 := by
          rw [getD_rleNat S (by omega)]
          dsimp only [tlRuns, List.getElem_cons_zero] at hch0
          exact (congrArg Fin.val hch0).symm
        refine ⟨⟨a.val, 0, idx + 1, L⟩, a.isLt, Nat.zero_le _,
          by dsimp; rw [rleSize_eq_length_rle]; omega, by dsimp; rw [rleSize_eq_length_rle]; omega,
          fun _ => ⟨by dsimp; omega, by dsimp; rw [rleSize_eq_length_rle]; omega⟩, ?_⟩
        rw [decodeQuad_r_ge_two_eq_zero (rleNat S) (by omega) (by simpa using heq_a)]
        simp only [Nat.add_sub_cancel]
        have hmid_len : (listSlice (rleNat S) (idx + 1) (idx + L - 1)).length = L - 2 := by
          rw [length_listSlice _ (by rw [hS_len]; omega)]; omega
        have hlen_lhs : ((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
            listSlice (rleNat S) (idx + 1) (idx + L - 1) ++
            [(((rleNat S).getD (idx + L - 1) (0, 0)).1, 1)]).length = L := by
          simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
            hmid_len]
          omega
        have hlen_rhs : (rleNat w).length = L := by rw [rleNat, List.length_map, hL_def]
        refine List.ext_getElem (by rw [hlen_lhs, hlen_rhs]) fun j hj₁ hj₂ => ?_
        have hjL : j < L := by rw [hlen_rhs] at hj₂; exact hj₂
        rw [getElem_rleNat w (by rw [← hL_def]; exact hjL)]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [List.cons_append, List.getElem_cons_zero]
          rw [getD_rleNat S (by omega)]
          have hw0 : (rle w)[0]'(by omega) = (a, e₀) := by simp [hrw]
          rw [hw0]; dsimp only; rw [hS_first_eq]; exact Prod.ext rfl (by omega)
        · by_cases hjl : j = L - 1
          · subst hjl
            have h1 : (((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
                listSlice (rleNat S) (idx + 1) (idx + L - 1)) ++
                [(((rleNat S).getD (idx + L - 1) (0, 0)).1, 1)])[L - 1]'(by
                  simp only [List.length_append, List.length_cons, List.length_nil, hmid_len];
                  omega) =
                (((rleNat S).getD (idx + L - 1) (0, 0)).1, 1) := by
              rw [List.getElem_append_right (by simp only [List.length_cons, hmid_len]; omega)]
              simp [hmid_len]
            have h2 : ((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
                listSlice (rleNat S) (idx + 1) (idx + L - 1) ++
                [(((rleNat S).getD (idx + L - 1) (0, 0)).1, 1)])[L - 1]'hj₁ =
                (((rleNat S).getD (idx + L - 1) (0, 0)).1, 1) := by
              simpa only [List.cons_append] using h1
            rw [h2, getD_rleNat S (by omega)]
            have hidx_eq : (rle S)[idx + L - 1]'(by omega) =
                (rle S)[idx + (tlRuns.length - 1)]'(by omega) := by congr 1; omega
            have hch_last' : ((rle S)[idx + (tlRuns.length - 1)]'(by omega)).1 =
                ((rle w)[L - 1]'(by omega)).1 := by
              rw [hch_last]
              rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ L - 1) with ⟨k', hk'⟩
              have ht1 : tlRuns[tlRuns.length - 1]'(by omega) = tlRuns[k' + 1]'(by omega) := by
                congr 1; omega
              have ht2 : (rle w)[L - 1]'(by omega) = (rle w)[k' + 1]'(by omega) := by
                congr 1
              rw [ht1, ht2]; simp [tlRuns, hrw]
            rw [hidx_eq]
            exact Prod.ext (congrArg Fin.val hch_last') hlast1.symm
          · have h1 : (((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
                listSlice (rleNat S) (idx + 1) (idx + L - 1)) ++
                [(((rleNat S).getD (idx + L - 1) (0, 0)).1, 1)])[j]'(by
                  simp only [List.length_append, List.length_cons, List.length_nil, hmid_len];
                  omega) =
                ((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
                  listSlice (rleNat S) (idx + 1) (idx + L - 1))[j]'(by
                    simp only [List.length_cons, hmid_len]; omega) :=
              List.getElem_append_left (by simp only [List.length_cons, hmid_len]; omega)
            have h2 : ((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
                listSlice (rleNat S) (idx + 1) (idx + L - 1) ++
                [(((rleNat S).getD (idx + L - 1) (0, 0)).1, 1)])[j]'hj₁ =
                ((a.val, ((rleNat S).getD idx (0, 0)).2 + 1) ::
                  listSlice (rleNat S) (idx + 1) (idx + L - 1))[j]'(by
                    simp only [List.length_cons, hmid_len]; omega) := by
              simpa only [List.cons_append] using h1
            rw [h2]
            rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ j) with ⟨j', rfl⟩
            rw [List.getElem_cons_succ,
              getElem_listSlice (rleNat S) (idx + 1) (idx + L - 1) j' (by omega),
              getElem_rleNat S (by omega)]
            have hm := hmid (j' + 1) (by omega) (by omega)
            have hidx_eq : (rle S)[idx + 1 + j']'(by omega) =
                (rle S)[idx + (j' + 1)]'(by omega) := by congr 1; omega
            rw [hidx_eq, hm]
            simp only [tlRuns, hrw, List.getElem_cons_succ]

end QuadrupleEncoding

/-! ### Word-RAM retrieval program (Lemma 13, `lem:maw_in_constant_space`) -/

section RetrieveRLEWordRAM

/-- Input encoding for `retrieveRLEProgram`: `[a, k, p, r] ++ encodeRLE rs`. -/
@[expose] def retrieveRLEInput (rs : List (ℕ × ℕ)) (q : MawQuad) : List ℕ :=
  [q.ch, q.k, q.p, q.r] ++ encodeRLE rs

/-- Membership characterization of `retrieveRLEInput rs q`. -/
theorem mem_retrieveRLEInput_iff {rs : List (ℕ × ℕ)} {q : MawQuad} {x : ℕ} :
    x ∈ retrieveRLEInput rs q ↔
      x = q.ch ∨ x = q.k ∨ x = q.p ∨ x = q.r ∨ x ∈ encodeRLE rs := by
  simp [retrieveRLEInput]

private abbrev retZero : Fin 16 := 0
private abbrev retOne : Fin 16 := 1
private abbrev retTwo : Fin 16 := 2
private abbrev retA : Fin 16 := 3
private abbrev retK : Fin 16 := 4
private abbrev retP : Fin 16 := 5
private abbrev retR : Fin 16 := 6
private abbrev retOutHdr : Fin 16 := 7
private abbrev retCur : Fin 16 := 8
private abbrev retSrc : Fin 16 := 9
private abbrev retC0 : Fin 16 := 10
private abbrev retE0 : Fin 16 := 11
private abbrev retFlag : Fin 16 := 12
private abbrev retRem : Fin 16 := 13
private abbrev retTmp : Fin 16 := 14
private abbrev retAux : Fin 16 := 15

/-- Copy `retRem` consecutive `(char, exp)` pairs (`2 * retRem` words) from `retSrc` to `retCur`. -/
private def copyPairsCode : Code .standard 16 :=
  .loop (.lt retZero retRem) ram[
    retTmp ← *retSrc;
    *retCur ← retTmp;
    retSrc ← retSrc + retOne;
    retCur ← retCur + retOne;
    retTmp ← *retSrc;
    *retCur ← retTmp;
    retSrc ← retSrc + retOne;
    retCur ← retCur + retOne;
    retRem ← retRem - retOne
  ]

private theorem copyPairsCode_exec {w : ℕ} {x : Data 16} {xs : List ℕ} {src cur n : ℕ}
    (h0 : x.regs retZero = 0) (h1 : x.regs retOne = 1)
    (hsrc : x.regs retSrc = src) (hcur : x.regs retCur = cur) (hrem : x.regs retRem = n)
    (hhold : Block.HoldsList src xs x.mem) (hlen : xs.length = 2 * n)
    (hdisj : src + 2 * n ≤ cur) (hfit : Fits w (cur + 2 * n)) :
    ∃ y, ExecWithin w copyPairsCode x y (11 * n + 2) ∧
      y.regs retSrc = src + 2 * n ∧
      y.regs retCur = cur + 2 * n ∧
      y.regs retRem = 0 ∧
      Block.HoldsList cur xs y.mem ∧
      (∀ i, i ≠ retSrc → i ≠ retCur → i ≠ retRem → i ≠ retTmp → y.regs i = x.regs i) ∧
      (∀ addr, addr < cur ∨ cur + 2 * n ≤ addr → y.mem addr = x.mem addr) := by
  let I (y : Data 16) : Prop :=
    ∃ k ≤ n,
      y.regs retRem = n - k ∧
      y.regs retSrc = src + 2 * k ∧
      y.regs retCur = cur + 2 * k ∧
      Block.HoldsList cur (xs.take (2 * k)) y.mem ∧
      (∀ i, i ≠ retSrc → i ≠ retCur → i ≠ retRem → i ≠ retTmp → y.regs i = x.regs i) ∧
      (∀ addr, addr < cur ∨ cur + 2 * k ≤ addr → y.mem addr = x.mem addr)
  have hbody : ∀ y, I y → (Cond.lt retZero retRem).Holds y →
      ∃ z, ExecWithin (B := .standard) w
        ram[retTmp ← *retSrc; *retCur ← retTmp; retSrc ← retSrc + retOne;
          retCur ← retCur + retOne; retTmp ← *retSrc; *retCur ← retTmp;
          retSrc ← retSrc + retOne; retCur ← retCur + retOne; retRem ← retRem - retOne]
        y z 9 ∧ I z ∧ z.regs retRem < y.regs retRem := by
    rintro y ⟨k, hkn, hyrem, hysrc, hycur, hyhold, hyreg, hymem⟩ hc
    have hy0 : y.regs retZero = 0 := (hyreg retZero (by decide) (by decide) (by decide)
      (by decide)).trans h0
    have hy1 : y.regs retOne = 1 := (hyreg retOne (by decide) (by decide) (by decide)
      (by decide)).trans h1
    have hlt : k < n := by simp only [Cond.holds_lt, hy0, hyrem] at hc; omega
    have hsrc0 : y.mem (src + 2 * k) = xs[2 * k]'(by omega) := by
      rw [hymem _ (Or.inl (by omega))]; exact hhold.get (2 * k) (by omega)
    have hsrc1 : y.mem (src + 2 * k + 1) = xs[2 * k + 1]'(by omega) := by
      rw [hymem _ (Or.inl (by omega))]
      have := hhold.get (2 * k + 1) (by omega)
      simpa only [Nat.add_assoc] using this
    wram_exec [hy1, hysrc, hycur, hyrem]
    refine ⟨?_, by wram_simp; omega⟩
    refine ⟨k + 1, by omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      ?_, fun i h1' h2' h3' h4' => by wram_simp [h1', h2', h3', h4', hyreg i h1' h2' h3' h4'],
      fun addr had => ?_⟩
    · have htake : xs.take (2 * (k + 1)) = (xs.take (2 * k) ++ [xs[2 * k]'(by omega)]) ++
          [xs[2 * k + 1]'(by omega)] := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.take_succ_eq_append_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega)]
      have hlen1 : (xs.take (2 * k)).length = 2 * k := by simp [hlen]; omega
      have hlen2 : (xs.take (2 * k) ++ [xs[2 * k]'(by omega)]).length = 2 * k + 1 := by
        simp [hlen]; omega
      have hupd1 : Block.HoldsList cur (xs.take (2 * k) ++ [xs[2 * k]'(by omega)])
          (Function.update y.mem (cur + 2 * k) (y.mem (src + 2 * k))) := by
        rw [hsrc0]
        simpa only [hlen1] using hyhold.append_one (xs[2 * k]'(by omega))
      have hsrc1' : y.mem (src + (2 * k + 1)) = xs[2 * k + 1]'(by omega) := by
        simpa only [Nat.add_assoc] using hsrc1
      have hupd2 := hupd1.append_one (xs[2 * k + 1]'(by omega))
      rw [htake]
      wram_simp
      simpa only [hlen2, Nat.add_assoc, hsrc1'] using hupd2
    · wram_simp
      exact hymem addr (by omega)
  obtain ⟨y, hy_exec, ⟨k, hkn, hyrem, hysrc, hycur, hyhold, hyreg, hymem⟩, hnc⟩ :=
    ExecWithin.loop_invariant I (fun y => y.regs retRem) hbody
      ⟨0, Nat.zero_le n, by simpa using hrem, by simpa using hsrc, by simpa using hcur,
       by simpa using Block.holdsList_nil cur x.mem, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  have hy0 : y.regs retZero = 0 := (hyreg retZero (by decide) (by decide) (by decide)
    (by decide)).trans h0
  have hk_eq : k = n := by simp only [Cond.holds_lt, hy0, hyrem, not_lt] at hnc; omega
  subst hk_eq
  refine ⟨y, hy_exec.mono (by rw [hrem]; omega), hysrc, hycur, by omega, ?_, hyreg, hymem⟩
  simpa only [← hlen, List.take_length] using hyhold

/-- Structured Word-RAM code retrieving `encodeRLE (decodeQuad rs q)` from
`[q.ch, q.k, q.p, q.r] ++ encodeRLE rs`. -/
def retrieveRLECode : Code .standard 16 := ram[
  retZero ← #0;
  retOne ← #1;
  retTwo ← #2;
  retOutHdr ← *retZero;
  retOutHdr ← retOutHdr + retOne;
  retCur ← retOutHdr + retOne;
  retA ← *retOne;
  retK ← *retTwo;
  retTmp ← #3;
  retP ← *retTmp;
  retTmp ← #4;
  retR ← *retTmp;
  if retR = retZero then [
    *retCur ← retA;
    retCur ← retCur + retOne;
    *retCur ← retK;
    retCur ← retCur + retOne
  ] else [
    retSrc ← retP - retOne;
    retSrc ← retSrc + retSrc;
    retTmp ← #5;
    retSrc ← retSrc + retTmp;
    retC0 ← *retSrc;
    retSrc ← retSrc + retOne;
    retE0 ← *retSrc;
    retSrc ← retSrc + retOne;
    if retR = retOne then [
      *retCur ← retA;
      retCur ← retCur + retOne;
      *retCur ← retOne;
      retCur ← retCur + retOne;
      *retCur ← retC0;
      retCur ← retCur + retOne;
      *retCur ← retOne;
      retCur ← retCur + retOne
    ] else [
      if retA = retC0 then [
        if retK = retZero then [
          retTmp ← retE0 + retOne;
          *retCur ← retA;
          retCur ← retCur + retOne;
          *retCur ← retTmp;
          retCur ← retCur + retOne;
          retFlag ← #0
        ] else [
          *retCur ← retA;
          retCur ← retCur + retOne;
          *retCur ← retK;
          retCur ← retCur + retOne;
          retFlag ← #1
        ]
      ] else [
        *retCur ← retA;
        retCur ← retCur + retOne;
        *retCur ← retOne;
        retCur ← retCur + retOne;
        *retCur ← retC0;
        retCur ← retCur + retOne;
        *retCur ← retK;
        retCur ← retCur + retOne;
        retFlag ← #0
      ];
      retRem ← retR - retTwo;
      ⟪copyPairsCode⟫;
      retTmp ← *retSrc;
      *retCur ← retTmp;
      retSrc ← retSrc + retOne;
      retCur ← retCur + retOne;
      if retFlag = retZero then [
        *retCur ← retOne;
        retCur ← retCur + retOne
      ] else [
        retTmp ← *retSrc;
        retTmp ← retTmp + retOne;
        *retCur ← retTmp;
        retCur ← retCur + retOne
      ]
    ]
  ];
  retTmp ← retCur - retOutHdr;
  retTmp ← retTmp - retOne;
  *retOutHdr ← retTmp
]

/-- Compiled Word-RAM program for Lemma 13 (`lem:maw_in_constant_space`). -/
def retrieveRLEProgram : Program .standard 16 :=
  retrieveRLECode.program retOutHdr

private theorem slice_encodeRLE (rs : List (ℕ × ℕ)) {a k p r i j : ℕ}
    (hi : i ≤ j) (hj : j ≤ rs.length) :
    Block.HoldsList (5 + 2 * i) (encodeRLE (listSlice rs i j))
      (Data.init ([a, k, p, r] ++ encodeRLE rs) : Data 16).mem := by
  have hinit : Block.HoldsList 1 ([a, k, p, r] ++ encodeRLE rs)
      (Data.init ([a, k, p, r] ++ encodeRLE rs) : Data 16).mem :=
    Block.holdsList_init _
  have hrle : Block.HoldsList 5 (encodeRLE rs)
      (Data.init ([a, k, p, r] ++ encodeRLE rs) : Data 16).mem :=
    (Block.holdsList_append_iff.mp hinit).2
  rintro ⟨v, hv⟩
  have hlen_sl : (encodeRLE (listSlice rs i j)).length = 2 * (j - i) := by
    rw [length_encodeRLE, length_listSlice _ hj]
  have hv_lt : v < 2 * (j - i) := by rw [← hlen_sl]; exact hv
  have hget := hrle.get (2 * i + v) (by rw [length_encodeRLE]; omega)
  change (Data.init ([a, k, p, r] ++ encodeRLE rs) : Data 16).mem (5 + 2 * i + v) =
    (encodeRLE (listSlice rs i j))[v]
  rw [Nat.add_assoc, hget]
  have hlen_raw : (listSlice rs i j).length = j - i := length_listSlice _ hj
  rcases Nat.even_or_odd v with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hv_eq : v = 2 * q := by omega
    have hidx_eq : 2 * i + v = 2 * (i + q) := by omega
    have h1 : (encodeRLE rs)[2 * i + v]'(by rw [length_encodeRLE]; omega) =
        (rs[i + q]'(by omega)).1 := by
      have := getElem_encodeRLE_even rs (i + q) (by omega)
      simpa only [hidx_eq] using this
    have h2 : (encodeRLE (listSlice rs i j))[v]'hv =
        ((listSlice rs i j)[q]'(by omega)).1 := by
      have := getElem_encodeRLE_even (listSlice rs i j) q (by omega)
      simpa only [hv_eq] using this
    rw [h1, h2, getElem_listSlice rs i j q (by omega)]
  · have hv_eq : v = 2 * q + 1 := by omega
    have hidx_eq : 2 * i + v = 2 * (i + q) + 1 := by omega
    have h1 : (encodeRLE rs)[2 * i + v]'(by rw [length_encodeRLE]; omega) =
        (rs[i + q]'(by omega)).2 := by
      have := getElem_encodeRLE_odd rs (i + q) (by omega)
      simpa only [hidx_eq] using this
    have h2 : (encodeRLE (listSlice rs i j))[v]'hv =
        ((listSlice rs i j)[q]'(by omega)).2 := by
      have := getElem_encodeRLE_odd (listSlice rs i j) q (by omega)
      simpa only [hv_eq] using this
    rw [h1, h2, getElem_listSlice rs i j q (by omega)]

/-- **Lemma 13** (`lem:maw_in_constant_space`, `main.tex:659-673`): at every fitting word size `w`,
`retrieveRLEProgram` outputs `encodeRLE (decodeQuad rs q)` in `O(R(w))` Word-RAM instructions
(at most `20 * (decodeQuad rs q).length + 60` instructions). -/
theorem retrieveRLE_executesList {w : ℕ} {rs : List (ℕ × ℕ)} {q : MawQuad}
    (hvalid : 1 ≤ q.r → 1 ≤ q.p ∧ q.p - 1 + q.r ≤ rs.length)
    (hfit_mem : Fits w (5 + 2 * rs.length + 2 * (decodeQuad rs q).length + 1))
    (hfit_val : ∀ x ∈ retrieveRLEInput rs q, Fits w (x + 1))
    (hfit_five : Fits w 5) :
    ∃ n, ExecutesList w retrieveRLEProgram (.init (retrieveRLEInput rs q))
        (encodeRLE (decodeQuad rs q)) n ∧
      n ≤ 20 * (decodeQuad rs q).length + 60 := by
  have hinit_mem : Block.HoldsList 1 (retrieveRLEInput rs q)
      (Data.init (retrieveRLEInput rs q) : Data 16).mem := Block.holdsList_init _
  have hmem0 : (Data.init (retrieveRLEInput rs q) : Data 16).mem 0 = 4 + 2 * rs.length := by
    simp [Data.init, retrieveRLEInput, length_encodeRLE]; omega
  have hmem1 : (Data.init (retrieveRLEInput rs q) : Data 16).mem 1 = q.ch :=
    hinit_mem.get 0 (by simp [retrieveRLEInput])
  have hmem2 : (Data.init (retrieveRLEInput rs q) : Data 16).mem 2 = q.k :=
    hinit_mem.get 1 (by simp [retrieveRLEInput])
  have hmem3 : (Data.init (retrieveRLEInput rs q) : Data 16).mem 3 = q.p :=
    hinit_mem.get 2 (by simp [retrieveRLEInput])
  have hmem4 : (Data.init (retrieveRLEInput rs q) : Data 16).mem 4 = q.r :=
    hinit_mem.get 3 (by simp [retrieveRLEInput])
  have hrle_hold : Block.HoldsList 5 (encodeRLE rs)
      (Data.init (retrieveRLEInput rs q) : Data 16).mem :=
    (Block.holdsList_append_iff.mp hinit_mem).2
  set outHdr := 5 + 2 * rs.length with houtHdr_def
  set outCur := outHdr + 1 with houtCur_def
  have hstep : ∃ y, ExecWithin w retrieveRLECode (.init (retrieveRLEInput rs q)) y
      (20 * (decodeQuad rs q).length + 59) ∧
      outputList y.mem (y.regs retOutHdr) = encodeRLE (decodeQuad rs q) ∧
      y.regs retOutHdr = outHdr := by
    apply WP.exists_execWithin
    unfold retrieveRLECode
    by_cases hr0 : q.r = 0
    · -- Case r = 0: [(a, k)]
      have hdec : decodeQuad rs q = [(q.ch, q.k)] := by
        rcases q with ⟨a, k, p, r⟩; dsimp only at hr0; subst hr0; exact decodeQuad_r_zero rs a k p
      have hlen_dec : (decodeQuad rs q).length = 1 := by simp [hdec]
      have hfit_c : Fits w (5 + 2 * rs.length + 3) := by rw [hlen_dec] at hfit_mem; exact hfit_mem
      wram_exec [hmem0, hmem1, hmem2, hmem3, hmem4, hr0]
      refine ⟨?_, by wram_simp; omega⟩
      rw [outputList_eq_iff]
      refine ⟨by wram_simp [hdec]; simp [encodeRLE], ?_⟩
      have h0 : Block.HoldsList outCur [q.ch]
          (Function.update (Data.init (retrieveRLEInput rs q) : Data 16).mem outCur q.ch) := by
        simpa using (Block.holdsList_nil outCur _).append_one q.ch
      have h1 := h0.append_one q.k
      wram_simp [hdec]
      rw [show (4 + 2 * rs.length + 1 + 1) = outCur by omega]
      simp only [encodeRLE, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine h1.frame fun addr ha1 ha2 => ?_
      rw [Function.update_of_ne (by omega)]; rfl
    · -- Case r ≥ 1
      obtain ⟨hp1, hpr⟩ := hvalid (by omega)
      set idx := q.p - 1 with hidx_def
      have hidx_lt : idx < rs.length := by omega
      have hc0 : (Data.init (retrieveRLEInput rs q) : Data 16).mem (5 + 2 * idx) = rs[idx].1 := by
        have := hrle_hold.get (2 * idx) (by rw [length_encodeRLE]; omega)
        rwa [getElem_encodeRLE_even rs idx hidx_lt] at this
      have hc0' : (Data.init (retrieveRLEInput rs q) : Data 16).mem
          (q.p - 1 + (q.p - 1) + 5) = rs[idx].1 := by
        simpa only [show q.p - 1 + (q.p - 1) + 5 = 5 + 2 * idx by omega] using hc0
      have he0 : (Data.init (retrieveRLEInput rs q) : Data 16).mem (5 + 2 * idx + 1) =
          rs[idx].2 := by
        have := hrle_hold.get (2 * idx + 1) (by rw [length_encodeRLE]; omega)
        rw [getElem_encodeRLE_odd rs idx hidx_lt] at this
        simpa only [Nat.add_assoc] using this
      have he0' : (Data.init (retrieveRLEInput rs q) : Data 16).mem
          (q.p - 1 + (q.p - 1) + 5 + 1) = rs[idx].2 := by
        simpa only [show q.p - 1 + (q.p - 1) + 5 + 1 = 5 + 2 * idx + 1 by omega] using he0
      have hget0 : rs.getD idx (0, 0) = rs[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      by_cases hr1 : q.r = 1
      · -- Case r = 1: [(a, 1), (c0, 1)]
        have hdec : decodeQuad rs q = [(q.ch, 1), (rs[idx].1, 1)] := by
          rcases q with ⟨a, k, p, r⟩
          dsimp only at hr1 hidx_def hget0 ⊢
          subst hr1
          rw [decodeQuad_r_one, ← hidx_def, hget0]
        have hlen_dec : (decodeQuad rs q).length = 2 := by simp [hdec]
        have hfit_c : Fits w (5 + 2 * rs.length + 5) := by rw [hlen_dec] at hfit_mem; exact hfit_mem
        wram_exec [hmem0, hmem1, hmem2, hmem3, hmem4, hr0, hr1, hc0', he0']
        refine ⟨?_, by wram_simp; omega⟩
        rw [outputList_eq_iff]
        refine ⟨by wram_simp [hdec]; simp [encodeRLE], ?_⟩
        have h0 : Block.HoldsList outCur [q.ch]
            (Function.update (Data.init (retrieveRLEInput rs q) : Data 16).mem outCur q.ch) := by
          simpa using (Block.holdsList_nil outCur _).append_one q.ch
        have h1 := h0.append_one 1
        have h2 := h1.append_one rs[idx].1
        have h3 := h2.append_one 1
        wram_simp [hdec]
        rw [show (4 + 2 * rs.length + 1 + 1) = outCur by omega]
        simp only [encodeRLE, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.cons_append, List.nil_append]
        have h3' : Block.HoldsList outCur [q.ch, 1, rs[idx].1, 1]
            (Function.update (Function.update (Function.update (Function.update
              (Data.init (retrieveRLEInput rs q) : Data 16).mem outCur q.ch)
              (outCur + 1) 1) (outCur + 2) rs[idx].1) (outCur + 3) 1) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil, Nat.add_assoc] using h3
        refine h3'.frame fun addr ha1 ha2 => ?_
        rw [show outCur + 1 + 1 = outCur + 2 by omega]
        rw [show outCur + 2 + 1 = outCur + 3 by omega]
        rw [Function.update_of_ne (by omega)]
      · -- Case r ≥ 2
        have hr2 : 2 ≤ q.r := by omega
        have hlast_lt : idx + q.r - 1 < rs.length := by omega
        have hgetL : rs.getD (idx + q.r - 1) (0, 0) = rs[idx + q.r - 1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some]
        have hcl : (Data.init (retrieveRLEInput rs q) : Data 16).mem
            (5 + 2 * (idx + q.r - 1)) = rs[idx + q.r - 1].1 := by
          have := hrle_hold.get (2 * (idx + q.r - 1)) (by rw [length_encodeRLE]; omega)
          rwa [getElem_encodeRLE_even rs _ hlast_lt] at this
        have hel : (Data.init (retrieveRLEInput rs q) : Data 16).mem
            (5 + 2 * (idx + q.r - 1) + 1) = rs[idx + q.r - 1].2 := by
          have := hrle_hold.get (2 * (idx + q.r - 1) + 1) (by rw [length_encodeRLE]; omega)
          rw [getElem_encodeRLE_odd rs _ hlast_lt] at this
          simpa only [Nat.add_assoc] using this
        have hmid_hold := slice_encodeRLE rs (a := q.ch) (k := q.k) (p := q.p) (r := q.r)
          (i := idx + 1) (j := idx + q.r - 1) (by omega) (by omega)
        have hmid_len : (encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))).length =
            2 * (q.r - 2) := by
          rw [length_encodeRLE, length_listSlice _ (by omega)]; omega
        have hfe0 : Fits w (rs[idx].2 + 1) := by
          apply hfit_val
          simp only [retrieveRLEInput, List.mem_append]
          right
          have hmem_e := List.getElem_mem (l := encodeRLE rs) (n := 2 * idx + 1)
            (by rw [length_encodeRLE]; omega)
          rwa [getElem_encodeRLE_odd rs idx hidx_lt] at hmem_e
        have hfel : Fits w (rs[idx + q.r - 1].2 + 1) := by
          apply hfit_val
          simp only [retrieveRLEInput, List.mem_append]
          right
          have hmem_e := List.getElem_mem (l := encodeRLE rs) (n := 2 * (idx + q.r - 1) + 1)
            (by rw [length_encodeRLE]; omega)
          rwa [getElem_encodeRLE_odd rs _ hlast_lt] at hmem_e
        -- Split on the 3 subcases (a = c0 ∧ k = 0), (a = c0 ∧ k ≥ 1), (a ≠ c0)
        by_cases ha : q.ch = rs[idx].1
        · by_cases hk0 : q.k = 0
          · -- Subcase a = c0, k = 0
            have hdec : decodeQuad rs q =
                (q.ch, rs[idx].2 + 1) :: listSlice rs (idx + 1) (idx + q.r - 1) ++
                  [(rs[idx + q.r - 1].1, 1)] := by
              rcases q with ⟨a, k, p, r⟩
              dsimp only at hr2 ha hk0 hidx_def hget0 hgetL ⊢
              subst hk0
              rw [decodeQuad_r_ge_two_eq_zero rs hr2 (by rw [← hidx_def, hget0]; exact ha),
                ← hidx_def, hget0, hgetL]
            have hlen_dec : (decodeQuad rs q).length = q.r := by
              rw [hdec]
              simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]
              rw [length_listSlice rs (by omega)]; omega
            have hfit_c : Fits w (5 + 2 * rs.length + 2 * q.r + 1) := by
              rw [hlen_dec] at hfit_mem; exact hfit_mem
            wram_exec [hmem0, hmem1, hmem2, hmem3, hmem4, hr0, hr1, hc0', he0', ha, hk0]
            -- Now stopped at `⟪copyPairsCode⟫`
            apply WP.name; intro s hs
            have hs_src : s.regs retSrc = 5 + 2 * (idx + 1) := by rw [hs]; wram_simp; omega
            have hs_cur : s.regs retCur = outCur + 2 := by rw [hs]; wram_simp; omega
            have hs_rem : s.regs retRem = q.r - 2 := by rw [hs]; wram_simp
            have hs_0 : s.regs retZero = 0 := by rw [hs]; wram_simp
            have hs_1 : s.regs retOne = 1 := by rw [hs]; wram_simp
            have hs_flag : s.regs retFlag = 0 := by rw [hs]; wram_simp
            have hs_hdr : s.regs retOutHdr = outHdr := by rw [hs]; wram_simp; omega
            have hs_pref : Block.HoldsList outCur [q.ch, rs[idx].2 + 1] s.mem := by
              have h0 : Block.HoldsList outCur [q.ch]
                  (Function.update (Data.init (retrieveRLEInput rs q) : Data 16).mem
                    outCur q.ch) := by
                simpa using (Block.holdsList_nil outCur _).append_one q.ch
              have h1 := h0.append_one (rs[idx].2 + 1)
              have h1' : Block.HoldsList outCur [q.ch, rs[idx].2 + 1]
                  (Function.update (Function.update
                    (Data.init (retrieveRLEInput rs q) : Data 16).mem outCur q.ch)
                    (outCur + 1) (rs[idx].2 + 1)) := by
                simpa only [List.singleton_append, List.length_singleton] using h1
              refine h1'.frame fun addr ha1 ha2 => ?_
              rw [hs]; wram_simp
              rw [show (4 + 2 * rs.length + 1 + 1) = outCur by omega, ha]; rfl
            have hs_mid : Block.HoldsList (5 + 2 * (idx + 1))
                (encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) s.mem := by
              refine hmid_hold.frame fun addr ha1 ha2 => ?_
              rw [hs]; wram_simp; rfl
            obtain ⟨y, hy_exec, hy_src, hy_cur, -, hy_mid, hy_reg, hy_mem⟩ :=
              copyPairsCode_exec hs_0 hs_1 hs_src hs_cur hs_rem hs_mid hmid_len (by omega)
                (hfit_c.of_le (by omega))
            refine WP.of_execWithin hy_exec ?_
            have hy_0 : y.regs retZero = 0 := (hy_reg retZero (by decide) (by decide) (by decide)
              (by decide)).trans hs_0
            have hy_1 : y.regs retOne = 1 := (hy_reg retOne (by decide) (by decide) (by decide)
              (by decide)).trans hs_1
            have hy_flag : y.regs retFlag = 0 := (hy_reg retFlag (by decide) (by decide)
              (by decide) (by decide)).trans hs_flag
            have hy_hdr : y.regs retOutHdr = outHdr := (hy_reg retOutHdr (by decide) (by decide)
              (by decide) (by decide)).trans hs_hdr
            have hy_cl : y.mem (5 + 2 * (idx + 1) + 2 * (q.r - 2)) = rs[idx + q.r - 1].1 := by
              rw [hy_mem _ (Or.inl (by omega)), hs]; wram_simp
              simpa only [show 5 + 2 * (idx + 1) + 2 * (q.r - 2) = 5 + 2 * (idx + q.r - 1) by omega]
                using hcl
            wram_exec [hy_0, hy_1, hy_flag, hy_hdr, hy_src, hy_cur, hy_cl]
            refine ⟨?_, by wram_simp [hy_hdr]⟩
            rw [outputList_eq_iff]
            have hdec_enc : encodeRLE (decodeQuad rs q) =
                ([q.ch, rs[idx].2 + 1] ++
                  encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                [rs[idx + q.r - 1].1, 1] := by
              rw [hdec]; simp [encodeRLE]
            refine ⟨by wram_simp [hy_hdr, hy_cur, hdec_enc]; simp [hmid_len]; omega, ?_⟩
            wram_simp [hy_hdr, hy_cur, hdec_enc]
            have hpref_y : Block.HoldsList outCur [q.ch, rs[idx].2 + 1] y.mem :=
              hs_pref.frame fun addr ha1 ha2 => hy_mem addr (Or.inl (by omega))
            have hboth : Block.HoldsList outCur
                ([q.ch, rs[idx].2 + 1] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1)))
                y.mem :=
              hpref_y.append (by simpa only [List.length_cons, List.length_nil] using hy_mid)
            have hlen_both : ([q.ch, rs[idx].2 + 1] ++
                encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))).length =
                2 + 2 * (q.r - 2) := by simp [hmid_len]; omega
            have htail1 := hboth.append_one rs[idx + q.r - 1].1
            have htail2 := htail1.append_one 1
            have hfinal : Block.HoldsList outCur
                (([q.ch, rs[idx].2 + 1] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                  [rs[idx + q.r - 1].1, 1])
                (Function.update (Function.update y.mem (outCur + 2 + 2 * (q.r - 2))
                  rs[idx + q.r - 1].1) (outCur + 2 + 2 * (q.r - 2) + 1) 1) := by
              rw [hlen_both] at htail1 htail2
              have hlen1 : (([q.ch, rs[idx].2 + 1] ++
                  encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                  [rs[idx + q.r - 1].1]).length = 2 + 2 * (q.r - 2) + 1 := by
                rw [List.length_append, hlen_both, List.length_singleton]
              rw [hlen1] at htail2
              simpa only [List.append_assoc, List.singleton_append, Nat.add_assoc] using htail2
            exact hfinal.frame fun addr ha1 ha2 => by rw [Function.update_of_ne (by omega)]
          · -- Subcase a = c0, k ≥ 1
            have hk1 : 1 ≤ q.k := by omega
            have hdec : decodeQuad rs q =
                (q.ch, q.k) :: listSlice rs (idx + 1) (idx + q.r - 1) ++
                  [(rs[idx + q.r - 1].1, rs[idx + q.r - 1].2 + 1)] := by
              rcases q with ⟨a, k, p, r⟩
              dsimp only at hr2 ha hk1 hidx_def hget0 hgetL ⊢
              rw [decodeQuad_r_ge_two_eq_pos rs hr2 (by rw [← hidx_def, hget0]; exact ha) hk1,
                ← hidx_def, hgetL]
            have hlen_dec : (decodeQuad rs q).length = q.r := by
              rw [hdec]
              simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]
              rw [length_listSlice rs (by omega)]; omega
            have hfit_c : Fits w (5 + 2 * rs.length + 2 * q.r + 1) := by
              rw [hlen_dec] at hfit_mem; exact hfit_mem
            wram_exec [hmem0, hmem1, hmem2, hmem3, hmem4, hr0, hr1, hc0', he0', ha, hk0]
            apply WP.name; intro s hs
            have hs_src : s.regs retSrc = 5 + 2 * (idx + 1) := by rw [hs]; wram_simp; omega
            have hs_cur : s.regs retCur = outCur + 2 := by rw [hs]; wram_simp; omega
            have hs_rem : s.regs retRem = q.r - 2 := by rw [hs]; wram_simp
            have hs_0 : s.regs retZero = 0 := by rw [hs]; wram_simp
            have hs_1 : s.regs retOne = 1 := by rw [hs]; wram_simp
            have hs_flag : s.regs retFlag = 1 := by rw [hs]; wram_simp
            have hs_hdr : s.regs retOutHdr = outHdr := by rw [hs]; wram_simp; omega
            have hs_pref : Block.HoldsList outCur [q.ch, q.k] s.mem := by
              have h0 : Block.HoldsList outCur [q.ch]
                  (Function.update (Data.init (retrieveRLEInput rs q) : Data 16).mem
                    outCur q.ch) := by
                simpa using (Block.holdsList_nil outCur _).append_one q.ch
              have h1 := h0.append_one q.k
              have h1' : Block.HoldsList outCur [q.ch, q.k]
                  (Function.update (Function.update
                    (Data.init (retrieveRLEInput rs q) : Data 16).mem outCur q.ch)
                    (outCur + 1) q.k) := by
                simpa only [List.singleton_append, List.length_singleton] using h1
              refine h1'.frame fun addr ha1 ha2 => ?_
              rw [hs]; wram_simp
              rw [show (4 + 2 * rs.length + 1 + 1) = outCur by omega, ha]; rfl
            have hs_mid : Block.HoldsList (5 + 2 * (idx + 1))
                (encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) s.mem := by
              refine hmid_hold.frame fun addr ha1 ha2 => ?_
              rw [hs]; wram_simp; rfl
            obtain ⟨y, hy_exec, hy_src, hy_cur, -, hy_mid, hy_reg, hy_mem⟩ :=
              copyPairsCode_exec hs_0 hs_1 hs_src hs_cur hs_rem hs_mid hmid_len (by omega)
                (hfit_c.of_le (by omega))
            refine WP.of_execWithin hy_exec ?_
            have hy_0 : y.regs retZero = 0 := (hy_reg retZero (by decide) (by decide) (by decide)
              (by decide)).trans hs_0
            have hy_1 : y.regs retOne = 1 := (hy_reg retOne (by decide) (by decide) (by decide)
              (by decide)).trans hs_1
            have hy_flag : y.regs retFlag = 1 := (hy_reg retFlag (by decide) (by decide)
              (by decide) (by decide)).trans hs_flag
            have hy_hdr : y.regs retOutHdr = outHdr := (hy_reg retOutHdr (by decide) (by decide)
              (by decide) (by decide)).trans hs_hdr
            have hy_cl : y.mem (5 + 2 * (idx + 1) + 2 * (q.r - 2)) = rs[idx + q.r - 1].1 := by
              rw [hy_mem _ (Or.inl (by omega)), hs]; wram_simp
              simpa only [show 5 + 2 * (idx + 1) + 2 * (q.r - 2) = 5 + 2 * (idx + q.r - 1) by omega]
                using hcl
            have hy_el : y.mem (5 + 2 * (idx + 1) + 2 * (q.r - 2) + 1) = rs[idx + q.r - 1].2 := by
              rw [hy_mem _ (Or.inl (by omega)), hs]; wram_simp
              simpa only [show 5 + 2 * (idx + 1) + 2 * (q.r - 2) + 1 =
                5 + 2 * (idx + q.r - 1) + 1 by omega] using hel
            wram_exec [hy_0, hy_1, hy_flag, hy_hdr, hy_src, hy_cur, hy_cl, hy_el]
            refine ⟨?_, by wram_simp [hy_hdr]⟩
            rw [outputList_eq_iff]
            have hdec_enc : encodeRLE (decodeQuad rs q) =
                ([q.ch, q.k] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                [rs[idx + q.r - 1].1, rs[idx + q.r - 1].2 + 1] := by
              rw [hdec]; simp [encodeRLE]
            refine ⟨by wram_simp [hy_hdr, hy_cur, hdec_enc]; simp [hmid_len]; omega, ?_⟩
            wram_simp [hy_hdr, hy_cur, hdec_enc]
            have hpref_y : Block.HoldsList outCur [q.ch, q.k] y.mem :=
              hs_pref.frame fun addr ha1 ha2 => hy_mem addr (Or.inl (by omega))
            have hboth : Block.HoldsList outCur
                ([q.ch, q.k] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) y.mem :=
              hpref_y.append (by simpa only [List.length_cons, List.length_nil] using hy_mid)
            have hlen_both : ([q.ch, q.k] ++
                encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))).length =
                2 + 2 * (q.r - 2) := by simp [hmid_len]; omega
            have htail1 := hboth.append_one rs[idx + q.r - 1].1
            have htail2 := htail1.append_one (rs[idx + q.r - 1].2 + 1)
            have hfinal : Block.HoldsList outCur
                (([q.ch, q.k] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                  [rs[idx + q.r - 1].1, rs[idx + q.r - 1].2 + 1])
                (Function.update (Function.update y.mem (outCur + 2 + 2 * (q.r - 2))
                  rs[idx + q.r - 1].1) (outCur + 2 + 2 * (q.r - 2) + 1)
                  (rs[idx + q.r - 1].2 + 1)) := by
              rw [hlen_both] at htail1 htail2
              have hlen1 : (([q.ch, q.k] ++
                  encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                  [rs[idx + q.r - 1].1]).length = 2 + 2 * (q.r - 2) + 1 := by
                rw [List.length_append, hlen_both, List.length_singleton]
              rw [hlen1] at htail2
              simpa only [List.append_assoc, List.singleton_append, Nat.add_assoc] using htail2
            exact hfinal.frame fun addr ha1 ha2 => by rw [Function.update_of_ne (by omega)]
        · -- Subcase a ≠ c0 (Types 3 and 4)
          have hdec : decodeQuad rs q =
              (q.ch, 1) :: (rs[idx].1, q.k) :: listSlice rs (idx + 1) (idx + q.r - 1) ++
                [(rs[idx + q.r - 1].1, 1)] := by
            rcases q with ⟨a, k, p, r⟩
            dsimp only at hr2 ha hidx_def hget0 hgetL ⊢
            rw [decodeQuad_r_ge_two_ne rs hr2 (by rw [← hidx_def, hget0]; exact ha),
              ← hidx_def, hget0, hgetL]
          have hlen_dec : (decodeQuad rs q).length = q.r + 1 := by
            rw [hdec]
            simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]
            rw [length_listSlice rs (by omega)]; omega
          have hfit_c : Fits w (5 + 2 * rs.length + 2 * (q.r + 1) + 1) := by
            rw [hlen_dec] at hfit_mem; exact hfit_mem
          wram_exec [hmem0, hmem1, hmem2, hmem3, hmem4, hr0, hr1, hc0', he0', ha]
          apply WP.name; intro s hs
          have hs_src : s.regs retSrc = 5 + 2 * (idx + 1) := by rw [hs]; wram_simp; omega
          have hs_cur : s.regs retCur = outCur + 4 := by rw [hs]; wram_simp; omega
          have hs_rem : s.regs retRem = q.r - 2 := by rw [hs]; wram_simp
          have hs_0 : s.regs retZero = 0 := by rw [hs]; wram_simp
          have hs_1 : s.regs retOne = 1 := by rw [hs]; wram_simp
          have hs_flag : s.regs retFlag = 0 := by rw [hs]; wram_simp
          have hs_hdr : s.regs retOutHdr = outHdr := by rw [hs]; wram_simp; omega
          have hs_pref : Block.HoldsList outCur [q.ch, 1, rs[idx].1, q.k] s.mem := by
            have h0 : Block.HoldsList outCur [q.ch]
                (Function.update (Data.init (retrieveRLEInput rs q) : Data 16).mem
                  outCur q.ch) := by
              simpa using (Block.holdsList_nil outCur _).append_one q.ch
            have h1 := h0.append_one 1
            have h2 := h1.append_one rs[idx].1
            have h3 := h2.append_one q.k
            have h3' : Block.HoldsList outCur [q.ch, 1, rs[idx].1, q.k]
                (Function.update (Function.update (Function.update (Function.update
                  (Data.init (retrieveRLEInput rs q) : Data 16).mem outCur q.ch)
                  (outCur + 1) 1) (outCur + 2) rs[idx].1) (outCur + 3) q.k) := by
              simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
                List.length_nil, Nat.add_assoc] using h3
            refine h3'.frame fun addr ha1 ha2 => ?_
            rw [hs]; wram_simp
            rw [show (4 + 2 * rs.length + 1 + 1) = outCur by omega]
            rw [show outCur + 1 + 1 = outCur + 2 by omega]
            rw [show outCur + 2 + 1 = outCur + 3 by omega]; rfl
          have hs_mid : Block.HoldsList (5 + 2 * (idx + 1))
              (encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) s.mem := by
            refine hmid_hold.frame fun addr ha1 ha2 => ?_
            rw [hs]; wram_simp; rfl
          obtain ⟨y, hy_exec, hy_src, hy_cur, -, hy_mid, hy_reg, hy_mem⟩ :=
            copyPairsCode_exec hs_0 hs_1 hs_src hs_cur hs_rem hs_mid hmid_len (by omega)
              (hfit_c.of_le (by omega))
          refine WP.of_execWithin hy_exec ?_
          have hy_0 : y.regs retZero = 0 := (hy_reg retZero (by decide) (by decide) (by decide)
            (by decide)).trans hs_0
          have hy_1 : y.regs retOne = 1 := (hy_reg retOne (by decide) (by decide) (by decide)
            (by decide)).trans hs_1
          have hy_flag : y.regs retFlag = 0 := (hy_reg retFlag (by decide) (by decide)
            (by decide) (by decide)).trans hs_flag
          have hy_hdr : y.regs retOutHdr = outHdr := (hy_reg retOutHdr (by decide) (by decide)
            (by decide) (by decide)).trans hs_hdr
          have hy_cl : y.mem (5 + 2 * (idx + 1) + 2 * (q.r - 2)) = rs[idx + q.r - 1].1 := by
            rw [hy_mem _ (Or.inl (by omega)), hs]; wram_simp
            simpa only [show 5 + 2 * (idx + 1) + 2 * (q.r - 2) = 5 + 2 * (idx + q.r - 1) by omega]
              using hcl
          wram_exec [hy_0, hy_1, hy_flag, hy_hdr, hy_src, hy_cur, hy_cl]
          refine ⟨?_, by wram_simp [hy_hdr]⟩
          rw [outputList_eq_iff]
          have hdec_enc : encodeRLE (decodeQuad rs q) =
              ([q.ch, 1, rs[idx].1, q.k] ++
                encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
              [rs[idx + q.r - 1].1, 1] := by
            rw [hdec]; simp [encodeRLE]
          refine ⟨by wram_simp [hy_hdr, hy_cur, hdec_enc]; simp [hmid_len]; omega, ?_⟩
          wram_simp [hy_hdr, hy_cur, hdec_enc]
          have hpref_y : Block.HoldsList outCur [q.ch, 1, rs[idx].1, q.k] y.mem :=
            hs_pref.frame fun addr ha1 ha2 => hy_mem addr (Or.inl (by omega))
          have hboth : Block.HoldsList outCur
              ([q.ch, 1, rs[idx].1, q.k] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1)))
              y.mem :=
            hpref_y.append (by simpa only [List.length_cons, List.length_nil] using hy_mid)
          have hlen_both : ([q.ch, 1, rs[idx].1, q.k] ++
              encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))).length =
              4 + 2 * (q.r - 2) := by simp [hmid_len]; omega
          have htail1 := hboth.append_one rs[idx + q.r - 1].1
          have htail2 := htail1.append_one 1
          have hfinal : Block.HoldsList outCur
              (([q.ch, 1, rs[idx].1, q.k] ++ encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                [rs[idx + q.r - 1].1, 1])
              (Function.update (Function.update y.mem (outCur + 4 + 2 * (q.r - 2))
                rs[idx + q.r - 1].1) (outCur + 4 + 2 * (q.r - 2) + 1) 1) := by
            rw [hlen_both] at htail1 htail2
            have hlen1 : (([q.ch, 1, rs[idx].1, q.k] ++
                encodeRLE (listSlice rs (idx + 1) (idx + q.r - 1))) ++
                [rs[idx + q.r - 1].1]).length = 4 + 2 * (q.r - 2) + 1 := by
              rw [List.length_append, hlen_both, List.length_singleton]
            rw [hlen1] at htail2
            simpa only [List.append_assoc, List.singleton_append, Nat.add_assoc] using htail2
          exact hfinal.frame fun addr ha1 ha2 => by rw [Function.update_of_ne (by omega)]
  obtain ⟨y, ⟨m, hm_le, hm_exec⟩, hout, hhdr⟩ := hstep
  refine ⟨m + 1, ?_, by omega⟩
  have hfit_out : Fits w (y.regs retOutHdr + (outputList y.mem (y.regs retOutHdr)).length) := by
    rw [hout, hhdr, length_encodeRLE]
    exact hfit_mem.of_le (by omega)
  change ExecutesList w (retrieveRLECode.program retOutHdr)
    ⟨0, Data.init (retrieveRLEInput rs q)⟩ (encodeRLE (decodeQuad rs q)) (m + 1)
  rw [← hout]
  exact hm_exec.executesList retOutHdr hfit_out

end RetrieveRLEWordRAM

end Papers.arxiv_2202_13591
