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

public import Papers.arxiv_2202_13591.RepM2

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-!
# Type-3 MAW Combinatorics, Observation 4, and Compact Decomposition

This module develops the combinatorial foundation for Section 5.3 of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`):

- Exact characterization of `ℳ₃(S)` via maximum left/right middle-run exponents
  `maxLeftExp` (`ℒ_c`) and `maxRightExp` (`ℛ_c`) (`mem_M3_iff_maxLeft_maxRight`).
- Formalization of **Observation 4** (`obs:type-3`, `main.tex:766-770`): a verified
  counterexample (`obs_type3_literal_counterexample`) showing that the literal wording of
  Observation 4 omits the bound `1 ≤ k < ℓ_max` in (i) and the negation `ac^k b ∉ ℬ𝒮_{acb}` in
  (ii), together with the sharp repaired equivalence (`obs_type3_repaired`).
- The canonical quadruple list `d3Quads S` and `O(m)` size/pair-count bounds feeding the
  Word-RAM enumeration algorithm in `RepM3.lean` (Lemma 16).

## Main definitions

- `bridge3`: type-3 bridge string `a c^k b`.
- `maxLeftExp`, `maxRightExp`, `rightRunPos`: maximum exponents and RLE witness indices for
  `ℒ_c` and `ℛ_c`.
- `BSOfTriple`, `IsCombinedBridge`: bridge-substring exponent set `ℬ𝒮_{acb}` and combined bridges
  `𝒞ℬ_c` (over `sentinelize S`).
- `d3LeftList`, `d3RightList`, `d3ActiveChars`, `d3PairExps`, `d3RowAdj`, `d3PairQuads`,
  `d3Quads`: sorted tables and canonical quadruple list for `ℳ₃(S)`.

## Main results

- `mem_M3_iff_maxLeft_maxRight`: exact `ℳ₃` characterization.
- `obs_type3_literal_counterexample`, `obs_type3_repaired`: Observation 4 refutation of literal
  wording and sharp repaired characterization.
- `d3Quads_represents`: `d3Quads S` faithfully represents `M3 S`.
- `sum_d3Left_le`, `sum_d3Right_le`, `sum_d3Exps_le`, `sum_d3Adj_le`, `sum_d3Pairs_le`:
  `O(m)` space and `O(m + |ℳ₃(S)|)` pair-count bounds for Lemma 16.
-/

public section

namespace Papers.arxiv_2202_13591

/-! ### Type-3 bridge strings and left/right maximum exponents -/

/-- Type-3 bridge string `a c^k b`. -/
@[expose] def bridge3 {α : Type*} (a c b : α) (k : ℕ) : List α :=
  a :: List.replicate k c ++ [b]

/-- RLE of `bridge3 a c b k` when `a ≠ c`, `b ≠ c`, and `1 ≤ k`. -/
theorem rle_bridge3 {α : Type*} [DecidableEq α] {a c b : α} {k : ℕ}
    (hac : a ≠ c) (hbc : b ≠ c) (hk : 1 ≤ k) :
    rle (bridge3 a c b k) = [(a, 1), (c, k), (b, 1)] := by
  have hval : IsValidRLE [(a, 1), (c, k), (b, 1)] := by
    refine ⟨?_, ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
    · simp [hac, hbc.symm]
  have hexp : expandRLE [(a, 1), (c, k), (b, 1)] = bridge3 a c b k := by
    simp [bridge3]
  rw [← hexp, rle_expandRLE hval]

/-- Every `bridge3 a c b k` with `a ≠ c`, `b ≠ c`, `1 ≤ k` has `IsType3`. -/
theorem isType3_bridge3 {α : Type*} [DecidableEq α] {a c b : α} {k : ℕ}
    (hac : a ≠ c) (hbc : b ≠ c) (hk : 1 ≤ k) :
    IsType3 (bridge3 a c b k) := by
  rw [isType3_iff, isBridge_iff_rle]
  have hr := rle_bridge3 hac hbc hk
  refine ⟨by simp [rleSize_eq_length_rle, hr], ⟨by simp [hr], by simp [hr], by simp [hr]⟩⟩

/-- Every type-3 string decomposes uniquely as `bridge3 a c b k` with `a ≠ c`, `b ≠ c`, `1 ≤ k`. -/
theorem exists_bridge3_of_isType3 {α : Type*} [DecidableEq α] {w : List α} (ht : IsType3 w) :
    ∃ a c b k, a ≠ c ∧ b ≠ c ∧ 1 ≤ k ∧ w = bridge3 a c b k := by
  rw [isType3_iff, isBridge_iff_rle] at ht
  obtain ⟨hsz, h2, hfirst, hlast⟩ := ht
  have hlen : (rle w).length = 3 := hsz
  match hr : rle w with
  | [p₀, p₁, p₂] =>
    have hval := isValidRLE_rle w
    have hp0 : p₀.2 = 1 := by simpa [hr] using hfirst
    have hp2 : p₂.2 = 1 := by simpa [hr] using hlast
    rw [hr] at hval
    have hp1 : 1 ≤ p₁.2 := hval.pos p₁ (by simp)
    have hch := hval.chain
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    refine ⟨p₀.1, p₁.1, p₂.1, p₁.2, hch.1, hch.2.symm, hp1, ?_⟩
    rw [← expandRLE_rle w, hr, expandRLE_cons, expandRLE_cons, expandRLE_singleton, hp0, hp2]
    simp [bridge3]
  | [] => rw [hr] at hlen; simp at hlen
  | [_] => rw [hr] at hlen; simp at hlen
  | [_, _] => rw [hr] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ => rw [hr] at hlen; simp at hlen

/-- `bridge3 a c b k <:+: S` iff some interior run `(c, k)` of `rle S` is flanked by `a` and `b`. -/
theorem bridge3_infix_iff {α : Type*} [DecidableEq α] {S : List α} {a c b : α} {k : ℕ}
    (hac : a ≠ c) (hbc : b ≠ c) (hk : 1 ≤ k) :
    bridge3 a c b k <:+: S ↔
      ∃ t, ∃ ht : t + 2 < (rle S).length,
        ((rle S)[t]'(by omega)).1 = a ∧
        (rle S)[t + 1]'(by omega) = (c, k) ∧
        ((rle S)[t + 2]'ht).1 = b := by
  have hvalS := isValidRLE_rle S
  have hr := rle_bridge3 hac hbc hk
  have hlhs : (bridge3 a c b k <:+: S) ↔
      (expandRLE (rle (bridge3 a c b k)) <:+: expandRLE (rle S)) := by
    rw [expandRLE_rle, expandRLE_rle]
  rw [hlhs, isInfix_expandRLE_ge_two_iff (isValidRLE_rle _) hvalS (by rw [hr]; simp)]
  simp only [hr, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨idx, hlen, -, hc0, hmid, hcl, -⟩
    refine ⟨idx, by omega, hc0, ?_, ?_⟩
    · have hm := hmid 1 (by omega) (by omega)
      simpa using hm
    · simpa using hcl
  · rintro ⟨t, ht, hc0, hm, hc2⟩
    refine ⟨t, by omega, hvalS.pos _ (List.getElem_mem _), hc0, ?_, by simpa using hc2,
      hvalS.pos _ (List.getElem_mem _)⟩
    intro j hj1 hj2
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa using hm

private theorem leftBridge3_infix_iff {α : Type*} [DecidableEq α] {S : List α} {a c : α} {k : ℕ}
    (hac : a ≠ c) (hk : 1 ≤ k) :
    a :: List.replicate k c <:+: S ↔
      ∃ t, ∃ ht : t + 1 < (rle S).length,
        ((rle S)[t]'(by omega)).1 = a ∧
        ((rle S)[t + 1]'ht).1 = c ∧
        k ≤ ((rle S)[t + 1]'ht).2 := by
  have hvalS := isValidRLE_rle S
  have hval2 : IsValidRLE [(a, 1), (c, k)] := by
    refine ⟨?_, by simp [hac]⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have hexp2 : expandRLE [(a, 1), (c, k)] = a :: List.replicate k c := by simp
  have hlhs : (a :: List.replicate k c <:+: S) ↔
      (expandRLE [(a, 1), (c, k)] <:+: expandRLE (rle S)) := by
    rw [hexp2, expandRLE_rle]
  rw [hlhs, isInfix_expandRLE_ge_two_iff hval2 hvalS (by simp)]
  constructor
  · rintro ⟨idx, hlen, -, hc0, -, hc1, hk1⟩
    exact ⟨idx, by simp at hlen; omega, hc0, by simpa using hc1, by simpa using hk1⟩
  · rintro ⟨t, ht, hc0, hc1, hkle⟩
    exact ⟨t, by simp; omega, hvalS.pos _ (List.getElem_mem _), hc0,
      fun j hj1 hj2 => by simp at hj2; omega, by simpa using hc1, by simpa using hkle⟩

private theorem rightBridge3_infix_iff {α : Type*} [DecidableEq α] {S : List α} {c b : α} {k : ℕ}
    (hbc : b ≠ c) (hk : 1 ≤ k) :
    List.replicate k c ++ [b] <:+: S ↔
      ∃ t, ∃ ht : t + 1 < (rle S).length,
        ((rle S)[t]'(by omega)).1 = c ∧
        k ≤ ((rle S)[t]'(by omega)).2 ∧
        ((rle S)[t + 1]'ht).1 = b := by
  have hvalS := isValidRLE_rle S
  have hval2 : IsValidRLE [(c, k), (b, 1)] := by
    refine ⟨?_, by simp [hbc.symm]⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have hexp2 : expandRLE [(c, k), (b, 1)] = List.replicate k c ++ [b] := by simp
  have hlhs : (List.replicate k c ++ [b] <:+: S) ↔
      (expandRLE [(c, k), (b, 1)] <:+: expandRLE (rle S)) := by
    rw [hexp2, expandRLE_rle]
  rw [hlhs, isInfix_expandRLE_ge_two_iff hval2 hvalS (by simp)]
  constructor
  · rintro ⟨idx, hlen, hk0, hc0, -, hc1, -⟩
    exact ⟨idx, by simp at hlen; omega, hc0, hk0, by simpa using hc1⟩
  · rintro ⟨t, ht, hc0, hkle, hc1⟩
    exact ⟨t, by simp; omega, hkle, hc0, fun j hj1 hj2 => by simp at hj2; omega,
      by simpa using hc1, hvalS.pos _ (List.getElem_mem _)⟩

/-- Maximum exponent `i` such that `a c^i` occurs as a two-run substring of `S` (`0` if none). -/
def maxLeftExp {α : Type*} [DecidableEq α] (S : List α) (c a : α) : ℕ :=
  (Finset.univ : Finset (Fin ((rle S).length - 1))).sup fun t =>
    if ((rle S)[t.val]'(by omega)).1 = a ∧ ((rle S)[t.val + 1]'(by omega)).1 = c then
      ((rle S)[t.val + 1]'(by omega)).2
    else 0

/-- Maximum exponent `j` such that `c^j b` occurs as a two-run substring of `S` (`0` if none). -/
def maxRightExp {α : Type*} [DecidableEq α] (S : List α) (c b : α) : ℕ :=
  (Finset.univ : Finset (Fin ((rle S).length - 1))).sup fun t =>
    if ((rle S)[t.val]'(by omega)).1 = c ∧ ((rle S)[t.val + 1]'(by omega)).1 = b then
      ((rle S)[t.val]'(by omega)).2
    else 0

private theorem maxLeftExp_spec {α : Type*} [DecidableEq α] {S : List α} {c a : α} :
    (∀ t (ht : t + 1 < (rle S).length),
      ((rle S)[t]'(by omega)).1 = a → ((rle S)[t + 1]'ht).1 = c →
      ((rle S)[t + 1]'ht).2 ≤ maxLeftExp S c a) ∧
    (0 < maxLeftExp S c a →
      ∃ t, ∃ ht : t + 1 < (rle S).length,
        ((rle S)[t]'(by omega)).1 = a ∧ ((rle S)[t + 1]'ht).1 = c ∧
        ((rle S)[t + 1]'ht).2 = maxLeftExp S c a) := by
  constructor
  · intro t ht h1 h2
    let f : Fin ((rle S).length - 1) → ℕ := fun u =>
      if ((rle S)[u.val]'(by omega)).1 = a ∧ ((rle S)[u.val + 1]'(by omega)).1 = c then
        ((rle S)[u.val + 1]'(by omega)).2
      else 0
    have hle : f ⟨t, by omega⟩ ≤ (Finset.univ : Finset _).sup f :=
      Finset.le_sup (f := f) (Finset.mem_univ _)
    simpa [f, h1, h2, maxLeftExp] using hle
  · intro hpos
    unfold maxLeftExp at hpos ⊢
    by_cases hne : (Finset.univ : Finset (Fin ((rle S).length - 1))).Nonempty
    · obtain ⟨t, -, htmax⟩ := Finset.exists_mem_eq_sup _ hne (fun u : Fin ((rle S).length - 1) =>
        if ((rle S)[u.val]'(by omega)).1 = a ∧ ((rle S)[u.val + 1]'(by omega)).1 = c then
          ((rle S)[u.val + 1]'(by omega)).2
        else 0)
      rw [htmax] at hpos ⊢
      split_ifs at hpos ⊢ with hcond
      · exact ⟨t.val, by omega, hcond.1, hcond.2, rfl⟩
      · omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hpos
      simp at hpos

private theorem maxRightExp_spec {α : Type*} [DecidableEq α] {S : List α} {c b : α} :
    (∀ t (ht : t + 1 < (rle S).length),
      ((rle S)[t]'(by omega)).1 = c → ((rle S)[t + 1]'ht).1 = b →
      ((rle S)[t]'(by omega)).2 ≤ maxRightExp S c b) ∧
    (0 < maxRightExp S c b →
      ∃ t, ∃ ht : t + 1 < (rle S).length,
        ((rle S)[t]'(by omega)).1 = c ∧ ((rle S)[t + 1]'ht).1 = b ∧
        ((rle S)[t]'(by omega)).2 = maxRightExp S c b) := by
  constructor
  · intro t ht h1 h2
    let f : Fin ((rle S).length - 1) → ℕ := fun u =>
      if ((rle S)[u.val]'(by omega)).1 = c ∧ ((rle S)[u.val + 1]'(by omega)).1 = b then
        ((rle S)[u.val]'(by omega)).2
      else 0
    have hle : f ⟨t, by omega⟩ ≤ (Finset.univ : Finset _).sup f :=
      Finset.le_sup (f := f) (Finset.mem_univ _)
    simpa [f, h1, h2, maxRightExp] using hle
  · intro hpos
    unfold maxRightExp at hpos ⊢
    by_cases hne : (Finset.univ : Finset (Fin ((rle S).length - 1))).Nonempty
    · obtain ⟨t, -, htmax⟩ := Finset.exists_mem_eq_sup _ hne (fun u : Fin ((rle S).length - 1) =>
        if ((rle S)[u.val]'(by omega)).1 = c ∧ ((rle S)[u.val + 1]'(by omega)).1 = b then
          ((rle S)[u.val]'(by omega)).2
        else 0)
      rw [htmax] at hpos ⊢
      split_ifs at hpos ⊢ with hcond
      · exact ⟨t.val, by omega, hcond.1, hcond.2, rfl⟩
      · omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hpos
      simp at hpos

/-- `a c^k <:+: S ↔ k ≤ maxLeftExp S c a` for `a ≠ c` and `1 ≤ k`. -/
theorem leftBridge3_infix_iff_maxLeftExp {α : Type*} [DecidableEq α] {S : List α} {a c : α}
    {k : ℕ} (hac : a ≠ c) (hk : 1 ≤ k) :
    a :: List.replicate k c <:+: S ↔ k ≤ maxLeftExp S c a := by
  rw [leftBridge3_infix_iff hac hk]
  constructor
  · rintro ⟨t, ht, h1, h2, hle⟩
    exact hle.trans (maxLeftExp_spec.1 t ht h1 h2)
  · intro hle
    obtain ⟨t, ht, h1, h2, heq⟩ := (maxLeftExp_spec (S := S) (c := c) (a := a)).2 (by omega)
    exact ⟨t, ht, h1, h2, by omega⟩

/-- `c^k b <:+: S ↔ k ≤ maxRightExp S c b` for `b ≠ c` and `1 ≤ k`. -/
theorem rightBridge3_infix_iff_maxRightExp {α : Type*} [DecidableEq α] {S : List α} {c b : α}
    {k : ℕ} (hbc : b ≠ c) (hk : 1 ≤ k) :
    List.replicate k c ++ [b] <:+: S ↔ k ≤ maxRightExp S c b := by
  rw [rightBridge3_infix_iff hbc hk]
  constructor
  · rintro ⟨t, ht, h1, hle, h2⟩
    exact hle.trans (maxRightExp_spec.1 t ht h1 h2)
  · intro hle
    obtain ⟨t, ht, h1, h2, heq⟩ := (maxRightExp_spec (S := S) (c := c) (b := b)).2 (by omega)
    exact ⟨t, ht, h1, by omega, h2⟩

/-- `maxLeftExp S c a ≤ S.length`. -/
theorem maxLeftExp_le_length {α : Type*} [DecidableEq α] (S : List α) (c a : α) :
    maxLeftExp S c a ≤ S.length := by
  by_cases h0 : maxLeftExp S c a = 0
  · omega
  · obtain ⟨t, ht, -, -, heq⟩ := (maxLeftExp_spec (S := S) (c := c) (a := a)).2 (by omega)
    rw [← heq]
    have hlen : S.length = ((rle S).map Prod.snd).sum := by
      rw [← length_expandRLE, expandRLE_rle]
    rw [hlen]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨(rle S)[t + 1]'ht, List.getElem_mem ht, rfl⟩)

/-- `maxRightExp S c b ≤ S.length`. -/
theorem maxRightExp_le_length {α : Type*} [DecidableEq α] (S : List α) (c b : α) :
    maxRightExp S c b ≤ S.length := by
  by_cases h0 : maxRightExp S c b = 0
  · omega
  · obtain ⟨t, ht, -, -, heq⟩ := (maxRightExp_spec (S := S) (c := c) (b := b)).2 (by omega)
    rw [← heq]
    have hlen : S.length = ((rle S).map Prod.snd).sum := by
      rw [← length_expandRLE, expandRLE_rle]
    rw [hlen]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨(rle S)[t]'(by omega), List.getElem_mem _, rfl⟩)

/-- Exact characterization of `ℳ₃(S)`: a type-3 bridge `a c^k b` (`a ≠ c`, `b ≠ c`, `k ≥ 1`)
belongs to `M3 S` iff it is absent from `S` and `k ≤ min (maxLeftExp S c a) (maxRightExp S c b)`. -/
theorem mem_M3_iff_maxLeft_maxRight {α : Type*} [DecidableEq α] [Fintype α] {S : List α}
    {a c b : α} {k : ℕ} (hac : a ≠ c) (hbc : b ≠ c) (hk : 1 ≤ k) :
    bridge3 a c b k ∈ M3 S ↔
      ¬ (bridge3 a c b k <:+: S) ∧ k ≤ min (maxLeftExp S c a) (maxRightExp S c b) := by
  rw [mem_M3_iff, and_iff_left (isType3_bridge3 hac hbc hk)]
  simp only [bridge3, isMAW_cons_append_singleton_iff]
  rw [leftBridge3_infix_iff_maxLeftExp hac hk, rightBridge3_infix_iff_maxRightExp hbc hk]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩

/-- 1-based RLE run index `p` (`1 ≤ p < rleSize S`) of the first occurrence of adjacent runs
`(c, _)` followed by `(b, _)` in `rle S`, or `0` if none exists. -/
def rightRunPos {α : Type*} [DecidableEq α] (S : List α) (c b : α) : ℕ :=
  match (List.range ((rle S).length - 1)).find? fun t =>
      if ht : t + 1 < (rle S).length then
        ((rle S)[t]'(by omega)).1 = c ∧ ((rle S)[t + 1]'ht).1 = b
      else false with
  | some t => t + 1
  | none => 0

/-- When `0 < maxRightExp S c b`, `rightRunPos S c b` gives a valid `r = 2` quadruple for every
`bridge3 a c b k` (`a ≠ c`, `1 ≤ k`). -/
theorem rightRunPos_spec {σ : ℕ} (S : List (Fin σ)) {c b : Fin σ}
    (hpos : 0 < maxRightExp S c b) :
    1 ≤ rightRunPos S c b ∧ rightRunPos S c b + 1 ≤ rleSize S ∧
    ∀ {a : Fin σ} {k : ℕ}, a ≠ c → 1 ≤ k →
      decodeQuad (rleNat S) ⟨a.val, k, rightRunPos S c b, 2⟩ = rleNat (bridge3 a c b k) := by
  obtain ⟨t₀, ht₀, hc₀, hb₀, -⟩ := maxRightExp_spec.2 hpos
  let pred : ℕ → Bool := fun t =>
    if ht : t + 1 < (rle S).length then
      decide (((rle S)[t]'(by omega)).1 = c ∧ ((rle S)[t + 1]'ht).1 = b)
    else false
  have hsome : ∃ t, (List.range ((rle S).length - 1)).find? pred = some t := by
    cases h : (List.range ((rle S).length - 1)).find? pred with
    | none =>
      have hfalse := (List.find?_eq_none.mp h) t₀ (List.mem_range.mpr (by omega))
      simp [pred, ht₀, hc₀, hb₀] at hfalse
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := hsome
  have ht_mem : t ∈ List.range ((rle S).length - 1) := List.mem_of_find?_eq_some ht
  have ht_lt : t + 1 < (rle S).length := by have := List.mem_range.mp ht_mem; omega
  have ht_pred : pred t = true := List.find?_some ht
  have hcb : ((rle S)[t]'(by omega)).1 = c ∧ ((rle S)[t + 1]'ht_lt).1 = b := by
    simpa [pred, ht_lt] using ht_pred
  have hpos_eq : rightRunPos S c b = t + 1 := by
    unfold rightRunPos
    change (match (List.range ((rle S).length - 1)).find? pred with
      | some t => t + 1 | none => 0) = t + 1
    rw [ht]
  have hne_bc : b ≠ c := by
    have hch := (List.isChain_iff_getElem.mp (isValidRLE_rle S).chain) t ht_lt
    rw [hcb.1, hcb.2] at hch
    exact hch.symm
  rw [hpos_eq]
  refine ⟨by omega, by rw [rleSize_eq_length_rle]; omega, fun {a k} hac hk => ?_⟩
  have hget0 : ((rleNat S).getD t (0, 0)).1 = c.val := by
    rw [getD_rleNat S (by omega)]; exact congrArg Fin.val hcb.1
  have hget1 : ((rleNat S).getD (t + 1) (0, 0)).1 = b.val := by
    rw [getD_rleNat S (by omega)]; exact congrArg Fin.val hcb.2
  have hne_a : a.val ≠ ((rleNat S).getD (t + 1 - 1) (0, 0)).1 := by
    simp only [Nat.add_sub_cancel, hget0]
    exact fun h => hac (Fin.ext h)
  rw [decodeQuad_r_ge_two_ne (rleNat S) le_rfl hne_a]
  simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega, hget0, hget1]
  have hslice : listSlice (rleNat S) (t + 1) (t + 1) = [] := by
    simp [listSlice_eq_drop_take]
  rw [hslice, rleNat_eq_map, rle_bridge3 hac hne_bc hk]
  simp

/-! ### Observation 4 (`obs:type-3`): Counterexample to literal statement and sharp repair -/

/-- Set `ℬ𝒮_{acb}(S)` of exponents `ℓ ≥ 1` such that `a c^ℓ b` is a bridge substring of `S`. -/
def BSOfTriple {α : Type*} [DecidableEq α] (S : List α) (a c b : α) : Finset ℕ :=
  (Finset.Icc 1 S.length).filter fun ℓ => bridge3 a c b ℓ <:+: S

/-- Membership in `BSOfTriple S a c b` is equivalent to `1 ≤ ℓ ∧ bridge3 a c b ℓ <:+: S`. -/
theorem mem_BSOfTriple_iff {α : Type*} [DecidableEq α] {S : List α} {a c b : α} {ℓ : ℕ} :
    ℓ ∈ BSOfTriple S a c b ↔ 1 ≤ ℓ ∧ bridge3 a c b ℓ <:+: S := by
  simp only [BSOfTriple, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, hinf⟩; exact ⟨h1, hinf⟩
  · rintro ⟨h1, hinf⟩
    have hlen := hinf.length_le
    simp only [bridge3, List.cons_append, List.length_cons, List.length_append,
      List.length_replicate] at hlen
    exact ⟨⟨h1, by omega⟩, hinf⟩

/-- Combined bridge predicate `a c^ℓ b ∈ 𝒞ℬ_c(S)` (`main.tex:758-762`), allowing sentinel `$`
endpoints (`none : Option α`) on `sentinelize S`. -/
def IsCombinedBridge {α : Type*} (S : List α) (a c b : α) (ℓ : ℕ) : Prop :=
  a ≠ c ∧ b ≠ c ∧ 1 ≤ ℓ ∧ ¬ (bridge3 a c b ℓ <:+: S) ∧
  ∃ (i j : ℕ) (b' a' : Option α),
    1 ≤ i ∧ 1 ≤ j ∧
    b' ≠ some b ∧ a' ≠ some a ∧ b' ≠ some c ∧ a' ≠ some c ∧
    bridge3 (some a) (some c) b' i <:+: sentinelize S ∧
    bridge3 a' (some c) (some b) j <:+: sentinelize S ∧
    ℓ = min i j

/-- Counterexample refuting the literal wording of **Observation 4** (`obs:type-3`,
`main.tex:766-770`): on `S = a c^3 b a c^5 d e c^5 b` over `Fin 5`:
1. `a c^3 b` is a substring of `S` (hence not in `ℳ₃(S)`), yet `a c^5 b ∈ 𝒞ℬ_c(S)` with `5 ≥ 3`,
   refuting the `←` direction of literal disjunct (ii).
2. `a c^{10} b` is not in `ℬ𝒮_{acb}(S)`, yet `a c^{10} b ∉ ℳ₃(S)`, refuting the `←` direction of
   literal disjunct (i).
3. Non-vacuity: `a c^1 b, a c^4 b, a c^5 b ∈ ℳ₃(S)`. -/
theorem obs_type3_literal_counterexample :
    let a : Fin 5 := 0
    let b : Fin 5 := 1
    let c : Fin 5 := 2
    let d : Fin 5 := 3
    let e : Fin 5 := 4
    let S : List (Fin 5) :=
      [a, c, c, c, b, a, c, c, c, c, c, d, e, c, c, c, c, c, b]
    bridge3 a c b 3 ∉ M3 S ∧
    (∃ k' ≥ 3, IsCombinedBridge S a c b k') ∧
    10 ∉ BSOfTriple S a c b ∧
    bridge3 a c b 10 ∉ M3 S ∧
    bridge3 a c b 1 ∈ M3 S ∧
    bridge3 a c b 4 ∈ M3 S ∧
    bridge3 a c b 5 ∈ M3 S := by
  intro a b c d e S
  have hcb5 : IsCombinedBridge S a c b 5 := by
    refine ⟨by decide, by decide, by omega, by decide,
      5, 5, some d, some e, by omega, by omega, by decide, by decide, by decide, by decide,
      by decide, by decide, by omega⟩
  have hL5 : maxLeftExp S c a = 5 := by
    apply le_antisymm
    · by_contra hgt
      have h6 : a :: List.replicate 6 c <:+: S :=
        (leftBridge3_infix_iff_maxLeftExp (by decide) (by omega)).mpr (by omega)
      exact absurd h6 (by decide)
    · exact (leftBridge3_infix_iff_maxLeftExp (by decide) (by omega)).mp (by decide)
  have hR5 : maxRightExp S c b = 5 := by
    apply le_antisymm
    · by_contra hgt
      have h6 : List.replicate 6 c ++ [b] <:+: S :=
        (rightBridge3_infix_iff_maxRightExp (by decide) (by omega)).mpr (by omega)
      exact absurd h6 (by decide)
    · exact (rightBridge3_infix_iff_maxRightExp (by decide) (by omega)).mp (by decide)
  refine ⟨?_, ⟨5, by omega, hcb5⟩, by decide, ?_, ?_, ?_, ?_⟩
  · rw [mem_M3_iff_maxLeft_maxRight (by decide) (by decide) (by omega)]
    rintro ⟨hnot, -⟩; exact hnot (by decide)
  · rw [mem_M3_iff_maxLeft_maxRight (by decide) (by decide) (by omega), hL5, hR5]
    omega
  · rw [mem_M3_iff_maxLeft_maxRight (by decide) (by decide) (by omega), hL5, hR5]
    exact ⟨by decide, by omega⟩
  · rw [mem_M3_iff_maxLeft_maxRight (by decide) (by decide) (by omega), hL5, hR5]
    exact ⟨by decide, by omega⟩
  · rw [mem_M3_iff_maxLeft_maxRight (by decide) (by decide) (by omega), hL5, hR5]
    exact ⟨by decide, by omega⟩

private theorem sentinelize_left_bridge {α : Type*} [DecidableEq α] {S : List α} {a c : α}
    {i : ℕ} (hac : a ≠ c) (hi : 1 ≤ i) (hmax : maxLeftExp S c a = i) :
    ∃ b' : Option α, b' ≠ some c ∧ bridge3 (some a) (some c) b' i <:+: sentinelize S := by
  obtain ⟨t, ht, h1, h2, heq⟩ := maxLeftExp_spec.2 (by omega : 0 < maxLeftExp S c a)
  have hS_ne : S ≠ [] := by
    intro hnil; rw [hnil] at ht; simp at ht
  have hvalS := isValidRLE_rle S
  have hrs := rle_sentinelize hS_ne
  by_cases hlast : t + 2 < (rle S).length
  · refine ⟨some ((rle S)[t + 2]'hlast).1, ?_, ?_⟩
    · have hch := (List.isChain_iff_getElem.mp hvalS.chain) (t + 1) hlast
      rw [h2] at hch
      intro h; exact hch (Option.some.inj h).symm
    · have hmap : bridge3 (some a) (some c) (some ((rle S)[t + 2]'hlast).1) i =
          (bridge3 a c ((rle S)[t + 2]'hlast).1 i).map some := by
        simp [bridge3]
      rw [hmap, map_some_isInfix_sentinelize_iff]
      have hch := (List.isChain_iff_getElem.mp hvalS.chain) (t + 1) hlast
      rw [h2] at hch
      rw [bridge3_infix_iff hac hch.symm hi]
      exact ⟨t, hlast, h1, Prod.ext h2 (heq.trans hmax), rfl⟩
  · refine ⟨none, by simp, ?_⟩
    have ht_eq : t + 1 = (rle S).length - 1 := by omega
    rw [bridge3_infix_iff (by simp [hac]) (by simp) hi]
    have hlen_rs : (rle (sentinelize S)).length = (rle S).length + 2 := by
      rw [hrs]; simp
    refine ⟨t + 1, by omega, ?_, ?_, ?_⟩
    · have hg : (rle (sentinelize S))[t + 1]'(by omega) =
          (some ((rle S)[t]'(by omega)).1, ((rle S)[t]'(by omega)).2) := by
        simp only [hrs, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      rw [hg, h1]
    · have hg : (rle (sentinelize S))[t + 1 + 1]'(by omega) =
          (some ((rle S)[t + 1]'ht).1, ((rle S)[t + 1]'ht).2) := by
        simp only [hrs, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      rw [hg, h2, heq, hmax]
    · have hg : (rle (sentinelize S))[t + 1 + 2]'(by omega) = (none, 1) := by
        simp only [hrs, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; omega)]
        simp [show t + 1 + 1 - (rle S).length = 0 by omega]
      rw [hg]

private theorem sentinelize_right_bridge {α : Type*} [DecidableEq α] {S : List α} {c b : α}
    {j : ℕ} (hbc : b ≠ c) (hj : 1 ≤ j) (hmax : maxRightExp S c b = j) :
    ∃ a' : Option α, a' ≠ some c ∧ bridge3 a' (some c) (some b) j <:+: sentinelize S := by
  obtain ⟨t, ht, h1, h2, heq⟩ := maxRightExp_spec.2 (by omega : 0 < maxRightExp S c b)
  have hS_ne : S ≠ [] := by
    intro hnil; rw [hnil] at ht; simp at ht
  have hvalS := isValidRLE_rle S
  have hrs := rle_sentinelize hS_ne
  by_cases h0 : t = 0
  · subst h0
    refine ⟨none, by simp, ?_⟩
    rw [bridge3_infix_iff (by simp) (by simp [hbc]) hj]
    have hlen_rs : (rle (sentinelize S)).length = (rle S).length + 2 := by
      rw [hrs]; simp
    refine ⟨0, by omega, ?_, ?_, ?_⟩
    · simp [hrs]
    · have hg : (rle (sentinelize S))[1]'(by omega) =
          (some ((rle S)[0]'(by omega)).1, ((rle S)[0]'(by omega)).2) := by
        simp only [hrs, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      rw [hg, h1, heq, hmax]
    · have hg : (rle (sentinelize S))[2]'(by omega) =
          (some ((rle S)[1]'ht).1, ((rle S)[1]'ht).2) := by
        simp only [hrs, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      rw [hg, h2]
  · refine ⟨some ((rle S)[t - 1]'(by omega)).1, ?_, ?_⟩
    · have hch := (List.isChain_iff_getElem.mp hvalS.chain) (t - 1) (by omega)
      have hidx : t - 1 + 1 = t := by omega
      simp only [hidx, h1] at hch
      intro h; exact hch (Option.some.inj h)
    · have hmap : bridge3 (some ((rle S)[t - 1]'(by omega)).1) (some c) (some b) j =
          (bridge3 ((rle S)[t - 1]'(by omega)).1 c b j).map some := by
        simp [bridge3]
      rw [hmap, map_some_isInfix_sentinelize_iff]
      have hch := (List.isChain_iff_getElem.mp hvalS.chain) (t - 1) (by omega)
      have hidx : t - 1 + 1 = t := by omega
      simp only [hidx, h1] at hch
      rw [bridge3_infix_iff hch hbc hj]
      refine ⟨t - 1, by omega, rfl, ?_, ?_⟩
      · have h1' : (rle S)[t - 1 + 1]'(by omega) = (rle S)[t]'(by omega) := by congr 1
        rw [h1']; exact Prod.ext h1 (heq.trans hmax)
      · have h2' : (rle S)[t - 1 + 2]'(by omega) = (rle S)[t + 1]'ht := by congr 1; omega
        rw [h2', h2]

/-- Sharp repaired **Observation 4** (`obs:type-3`, `main.tex:766-770`): for `a ≠ c`, `b ≠ c`,
and `1 ≤ k`, `a c^k b ∈ ℳ₃(S)` iff `k ∉ ℬ𝒮_{acb}(S)` and either some `ℓ > k` lies in
`ℬ𝒮_{acb}(S)` or some `k' ≥ k` realizes a combined bridge `a c^{k'} b ∈ 𝒞ℬ_c(S)`. -/
theorem obs_type3_repaired {α : Type*} [DecidableEq α] [Fintype α] {S : List α} {a c b : α}
    {k : ℕ} (hac : a ≠ c) (hbc : b ≠ c) (hk : 1 ≤ k) :
    bridge3 a c b k ∈ M3 S ↔
      k ∉ BSOfTriple S a c b ∧
      ((∃ ℓ ∈ BSOfTriple S a c b, k < ℓ) ∨ (∃ k' ≥ k, IsCombinedBridge S a c b k')) := by
  rw [mem_M3_iff_maxLeft_maxRight hac hbc hk, mem_BSOfTriple_iff]
  simp only [hk, true_and]
  constructor
  · rintro ⟨hnot, hkle⟩
    refine ⟨hnot, ?_⟩
    set i := maxLeftExp S c a
    set j := maxRightExp S c b
    have hi : 1 ≤ i := by omega
    have hj : 1 ≤ j := by omega
    obtain ⟨b', hb'c, hb'_inf⟩ := sentinelize_left_bridge hac hi rfl
    obtain ⟨a', ha'c, ha'_inf⟩ := sentinelize_right_bridge hbc hj rfl
    by_cases hmem_min : bridge3 a c b (min i j) <:+: S
    · left
      refine ⟨min i j, mem_BSOfTriple_iff.mpr ⟨by omega, hmem_min⟩, ?_⟩
      have hne : k ≠ min i j := fun heq => hnot (heq ▸ hmem_min)
      omega
    · by_cases hb'_eq : b' = some b
      · left
        subst hb'_eq
        have hmap : bridge3 (some a) (some c) (some b) i = (bridge3 a c b i).map some := by
          simp [bridge3]
        rw [hmap, map_some_isInfix_sentinelize_iff] at hb'_inf
        have hgt : min i j < i := by
          by_contra hle
          have heq : min i j = i := by omega
          rw [heq] at hmem_min
          exact hmem_min hb'_inf
        exact ⟨i, mem_BSOfTriple_iff.mpr ⟨hi, hb'_inf⟩, by omega⟩
      · by_cases ha'_eq : a' = some a
        · left
          subst ha'_eq
          have hmap : bridge3 (some a) (some c) (some b) j = (bridge3 a c b j).map some := by
            simp [bridge3]
          rw [hmap, map_some_isInfix_sentinelize_iff] at ha'_inf
          have hgt : min i j < j := by
            by_contra hle
            have heq : min i j = j := by omega
            rw [heq] at hmem_min
            exact hmem_min ha'_inf
          exact ⟨j, mem_BSOfTriple_iff.mpr ⟨hj, ha'_inf⟩, by omega⟩
        · right
          exact ⟨min i j, hkle, hac, hbc, by omega, hmem_min, i, j, b', a', hi, hj,
            hb'_eq, ha'_eq, hb'c, ha'c, hb'_inf, ha'_inf, rfl⟩
  · rintro ⟨hnot, hdisj⟩
    refine ⟨hnot, ?_⟩
    rcases hdisj with ⟨ℓ, hℓ, hkℓ⟩ | ⟨k', hkk', -, -, -, -, i, j, b', a', hi, hj,
        -, -, hb'c, ha'c, hbi, haj, rfl⟩
    · have hinf := (mem_BSOfTriple_iff.mp hℓ).2
      have hdl : a :: List.replicate ℓ c <:+: S :=
        (List.infix_append_left (l₁ := a :: List.replicate ℓ c) (l₂ := [b])).trans hinf
      have htl : List.replicate ℓ c ++ [b] <:+: S :=
        (List.infix_cons (List.infix_refl _)).trans hinf
      have h1 := (leftBridge3_infix_iff_maxLeftExp hac (by omega)).mp hdl
      have h2 := (rightBridge3_infix_iff_maxRightExp hbc (by omega)).mp htl
      omega
    · have hdl_s : (a :: List.replicate i c).map some <:+: sentinelize S := by
        have h1 : some a :: List.replicate i (some c) <:+: bridge3 (some a) (some c) b' i :=
          List.infix_append_left
        simpa [List.map_replicate] using h1.trans hbi
      have htl_s : (List.replicate j c ++ [b]).map some <:+: sentinelize S := by
        have h1 : List.replicate j (some c) ++ [some b] <:+: bridge3 a' (some c) (some b) j :=
          List.infix_cons (List.infix_refl _)
        simpa [List.map_replicate] using h1.trans haj
      rw [map_some_isInfix_sentinelize_iff] at hdl_s htl_s
      have h1 := (leftBridge3_infix_iff_maxLeftExp hac hi).mp hdl_s
      have h2 := (rightBridge3_infix_iff_maxRightExp hbc hj).mp htl_s
      omega

/-! ### Compact sorted tables and `O(m)` bounds for Lemma 16 -/

/-- Sorted list `ℒ_c` of left characters `a ≠ c` with `maxLeftExp S c a > 0`. -/
def d3LeftList {σ : ℕ} (S : List (Fin σ)) (c : Fin σ) : List (Fin σ) :=
  (presentChars S).filter fun a => a ≠ c ∧ 0 < maxLeftExp S c a

/-- Sorted list `ℛ_c` of right characters `b ≠ c` with `maxRightExp S c b > 0`. -/
def d3RightList {σ : ℕ} (S : List (Fin σ)) (c : Fin σ) : List (Fin σ) :=
  (presentChars S).filter fun b => b ≠ c ∧ 0 < maxRightExp S c b

/-- Sorted list of middle characters `c` for which both `ℒ_c` and `ℛ_c` are nonempty. -/
def d3ActiveChars {σ : ℕ} (S : List (Fin σ)) : List (Fin σ) :=
  (presentChars S).filter fun c =>
    0 < (d3LeftList S c).length ∧ 0 < (d3RightList S c).length

/-- Strictly increasing list of exponents `ℓ ∈ ℬ𝒮_{acb}(S)`. -/
def d3PairExps {σ : ℕ} (S : List (Fin σ)) (c a b : Fin σ) : List ℕ :=
  (BSOfTriple S a c b).sort (· ≤ ·)

/-- Sparse adjacency list for `(c, a)`: sorted pairs `(j, exps)` where `j < |ℛ_c|` and
`exps = d3PairExps S c a (ℛ_c[j])` is nonempty. -/
def d3RowAdj {σ : ℕ} (S : List (Fin σ)) (c a : Fin σ) : List (ℕ × List ℕ) :=
  ((List.range (d3RightList S c).length).filterMap fun j =>
    match (d3RightList S c)[j]? with
    | none => none
    | some b =>
      let exps := d3PairExps S c a b
      if exps.isEmpty then none else some (j, exps))

/-- Quadruples for `ℳ₃(S)` with fixed `(c, a, b)` in increasing order of
`k ∈ [1, min i_max j_max]`. -/
def d3PairQuads {σ : ℕ} (S : List (Fin σ)) (c a b : Fin σ) : List MawQuad :=
  let M := min (maxLeftExp S c a) (maxRightExp S c b)
  (((List.range M).map (· + 1)).filter fun k => k ∉ BSOfTriple S a c b).map fun k =>
    ⟨a.val, k, rightRunPos S c b, 2⟩

/-- Canonical quadruple list for `ℳ₃(S)`, ordered by `(c, a, b, k)`. -/
def d3Quads {σ : ℕ} (S : List (Fin σ)) : List MawQuad :=
  (d3ActiveChars S).flatMap fun c =>
    (d3LeftList S c).flatMap fun a =>
      (d3RightList S c).flatMap fun b =>
        d3PairQuads S c a b

/-- `d3PairExps S c a b` is strictly increasing and has the same elements as
`BSOfTriple S a c b`. -/
theorem d3PairExps_spec {σ : ℕ} (S : List (Fin σ)) (c a b : Fin σ) :
    (d3PairExps S c a b).Pairwise (· < ·) ∧
    (d3PairExps S c a b).length = (BSOfTriple S a c b).card ∧
    ∀ ℓ, ℓ ∈ d3PairExps S c a b ↔ ℓ ∈ BSOfTriple S a c b := by
  have hle := Finset.pairwise_sort (BSOfTriple S a c b) (· ≤ ·)
  have hnod := Finset.sort_nodup (BSOfTriple S a c b) (· ≤ ·)
  refine ⟨?_, Finset.length_sort (· ≤ ·), fun ℓ => Finset.mem_sort (· ≤ ·)⟩
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 : (d3PairExps S c a b)[i]'hi ≤ (d3PairExps S c a b)[j]'hj := hle i j hi hj hij
  have h2 : (d3PairExps S c a b)[i]'hi ≠ (d3PairExps S c a b)[j]'hj := fun heq =>
    (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnod).mp heq)
  omega

/-- `d3Quads S` faithfully represents `M3 S`. -/
theorem d3Quads_represents {σ : ℕ} (S : List (Fin σ)) :
    RepresentsMawSet S (M3 S) (d3Quads S) := by
  have hnod_pc : (presentChars S).Nodup := presentChars_nodup S
  have hnod_act : (d3ActiveChars S).Nodup := hnod_pc.filter _
  have hnod_L : ∀ c, (d3LeftList S c).Nodup := fun c => hnod_pc.filter _
  have hnod_R : ∀ c, (d3RightList S c).Nodup := fun c => hnod_pc.filter _
  have hmem_L : ∀ {c a}, a ∈ d3LeftList S c → a ≠ c ∧ 0 < maxLeftExp S c a := by
    intro c a h; simp only [d3LeftList, List.mem_filter, decide_eq_true_eq] at h; exact h.2
  have hmem_R : ∀ {c b}, b ∈ d3RightList S c → b ≠ c ∧ 0 < maxRightExp S c b := by
    intro c b h; simp only [d3RightList, List.mem_filter, decide_eq_true_eq] at h; exact h.2
  have hpair_dec : ∀ {c a b} (ha : a ∈ d3LeftList S c) (hb : b ∈ d3RightList S c)
      {q} (hq : q ∈ d3PairQuads S c a b),
      ∃ k, 1 ≤ k ∧ k ≤ min (maxLeftExp S c a) (maxRightExp S c b) ∧
        k ∉ BSOfTriple S a c b ∧
        q = ⟨a.val, k, rightRunPos S c b, 2⟩ ∧
        decodeQuad (rleNat S) q = rleNat (bridge3 a c b k) := by
    intro c a b ha hb q hq
    obtain ⟨hac, -⟩ := hmem_L ha
    obtain ⟨hbc, hRpos⟩ := hmem_R hb
    simp only [d3PairQuads, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    obtain ⟨k, ⟨⟨m, hm, rfl⟩, hnot⟩, rfl⟩ := hq
    exact ⟨m + 1, by omega, by omega, hnot, rfl, (rightRunPos_spec S hRpos).2.2 hac (by omega)⟩
  have hpair_nod : ∀ {c a b} (ha : a ∈ d3LeftList S c) (hb : b ∈ d3RightList S c),
      ((d3PairQuads S c a b).map (decodeQuad (rleNat S))).Nodup := by
    intro c a b ha hb
    obtain ⟨hac, -⟩ := hmem_L ha
    obtain ⟨hbc, hRpos⟩ := hmem_R hb
    unfold d3PairQuads
    rw [List.map_map]
    refine List.Nodup.map_on ?_ (((List.nodup_range.map (fun _ _ h => by omega))).filter _)
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hk₁ hk₂
    obtain ⟨⟨m₁, -, rfl⟩, -⟩ := hk₁
    obtain ⟨⟨m₂, -, rfl⟩, -⟩ := hk₂
    simp only [Function.comp_apply] at heq
    rw [(rightRunPos_spec S hRpos).2.2 hac (by omega),
      (rightRunPos_spec S hRpos).2.2 hac (by omega)] at heq
    have hlist := rleNat_injective heq
    have hlen := congrArg List.length hlist
    simp [bridge3] at hlen
    omega
  have hdec_inj_triple : ∀ {c₁ a₁ b₁ c₂ a₂ b₂ : Fin σ} {n₁ n₂ : ℕ},
      a₁ ≠ c₁ → b₁ ≠ c₁ → 1 ≤ n₁ → a₂ ≠ c₂ → b₂ ≠ c₂ → 1 ≤ n₂ →
      rleNat (bridge3 a₁ c₁ b₁ n₁) = rleNat (bridge3 a₂ c₂ b₂ n₂) →
      c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ n₁ = n₂ := by
    intro c₁ a₁ b₁ c₂ a₂ b₂ n₁ n₂ hac₁ hbc₁ hn₁ hac₂ hbc₂ hn₂ heq
    have hw := rleNat_injective heq
    have hr := congrArg rle hw
    rw [rle_bridge3 hac₁ hbc₁ hn₁, rle_bridge3 hac₂ hbc₂ hn₂] at hr
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hr
    exact ⟨hr.2.1.1, hr.1, hr.2.2, hr.2.1.2⟩
  have hmap_nod : ((d3Quads S).map (decodeQuad (rleNat S))).Nodup := by
    rw [d3Quads, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun b hb => hpair_nod ha hb, ?_⟩
        refine (hnod_R c).imp_of_mem fun {b₁ b₂} hb₁ hb₂ hne => ?_
        intro rs hrs₁ hrs₂
        rw [List.mem_map] at hrs₁ hrs₂
        obtain ⟨q₁, hq₁, rfl⟩ := hrs₁
        obtain ⟨q₂, hq₂, hdeq⟩ := hrs₂
        obtain ⟨k₁, hk₁, -, -, -, hd₁⟩ := hpair_dec ha hb₁ hq₁
        obtain ⟨k₂, hk₂, -, -, -, hd₂⟩ := hpair_dec ha hb₂ hq₂
        rw [hd₁, hd₂] at hdeq
        have h := hdec_inj_triple (hmem_L ha).1 (hmem_R hb₁).1 hk₁
          (hmem_L ha).1 (hmem_R hb₂).1 hk₂ hdeq.symm
        exact hne h.2.2.1
      · refine (hnod_L c).imp_of_mem fun {a₁ a₂} ha₁ ha₂ hne => ?_
        intro rs hrs₁ hrs₂
        dsimp only at hrs₁ hrs₂
        rw [List.map_flatMap, List.mem_flatMap] at hrs₁ hrs₂
        obtain ⟨b₁, hb₁, h1⟩ := hrs₁
        obtain ⟨b₂, hb₂, h2⟩ := hrs₂
        rw [List.mem_map] at h1 h2
        obtain ⟨q₁, hq₁, rfl⟩ := h1
        obtain ⟨q₂, hq₂, hdeq⟩ := h2
        obtain ⟨k₁, hk₁, -, -, -, hd₁⟩ := hpair_dec ha₁ hb₁ hq₁
        obtain ⟨k₂, hk₂, -, -, -, hd₂⟩ := hpair_dec ha₂ hb₂ hq₂
        rw [hd₁, hd₂] at hdeq
        have h := hdec_inj_triple (hmem_L ha₁).1 (hmem_R hb₁).1 hk₁
          (hmem_L ha₂).1 (hmem_R hb₂).1 hk₂ hdeq.symm
        exact hne h.2.1
    · refine hnod_act.imp_of_mem fun {c₁ c₂} _ _ hne => ?_
      intro rs hrs₁ hrs₂
      dsimp only at hrs₁ hrs₂
      rw [List.map_flatMap, List.mem_flatMap] at hrs₁ hrs₂
      obtain ⟨a₁, ha₁, h1⟩ := hrs₁
      obtain ⟨a₂, ha₂, h2⟩ := hrs₂
      rw [List.map_flatMap, List.mem_flatMap] at h1 h2
      obtain ⟨b₁, hb₁, h1⟩ := h1
      obtain ⟨b₂, hb₂, h2⟩ := h2
      rw [List.mem_map] at h1 h2
      obtain ⟨q₁, hq₁, rfl⟩ := h1
      obtain ⟨q₂, hq₂, hdeq⟩ := h2
      obtain ⟨k₁, hk₁, -, -, -, hd₁⟩ := hpair_dec ha₁ hb₁ hq₁
      obtain ⟨k₂, hk₂, -, -, -, hd₂⟩ := hpair_dec ha₂ hb₂ hq₂
      rw [hd₁, hd₂] at hdeq
      have h := hdec_inj_triple (hmem_L ha₁).1 (hmem_R hb₁).1 hk₁
        (hmem_L ha₂).1 (hmem_R hb₂).1 hk₂ hdeq.symm
      exact hne h.1
  have hchar_mem_present : ∀ {x : Fin σ}, x ∈ S → x ∈ presentChars S := by
    intro x hx
    rw [mem_presentChars_iff, mem_distinctChars_iff]
    exact hx
  refine ⟨List.Nodup.of_map _ hmap_nod, hmap_nod, ?_, ?_, ?_⟩
  · intro q hq
    rw [d3Quads, List.mem_flatMap] at hq
    obtain ⟨c, -, hq⟩ := hq
    rw [List.mem_flatMap] at hq
    obtain ⟨a, ha, hq⟩ := hq
    rw [List.mem_flatMap] at hq
    obtain ⟨b, hb, hq⟩ := hq
    obtain ⟨k, hk1, hkle, -, rfl, -⟩ := hpair_dec ha hb hq
    have hLlen := maxLeftExp_le_length S c a
    have hRspec := rightRunPos_spec S (hmem_R hb).2
    have hRp1 := hRspec.1
    have hRp2 := hRspec.2.1
    exact ⟨a.isLt, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · intro w
    constructor
    · intro hw
      have ht3 : IsType3 w := (mem_M3_iff.mp hw).2
      obtain ⟨a, c, b, k, hac, hbc, hk1, rfl⟩ := exists_bridge3_of_isType3 ht3
      obtain ⟨hnot, hkle⟩ := (mem_M3_iff_maxLeft_maxRight hac hbc hk1).mp hw
      have hLpos : 0 < maxLeftExp S c a := by omega
      have hRpos : 0 < maxRightExp S c b := by omega
      have haS : a ∈ S := by
        have hinf := (leftBridge3_infix_iff_maxLeftExp (S := S) hac hk1).mpr (by omega)
        exact hinf.subset (by simp)
      have hcS : c ∈ S := by
        have hinf := (leftBridge3_infix_iff_maxLeftExp (S := S) hac hk1).mpr (by omega)
        exact hinf.subset (List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
      have hbS : b ∈ S := by
        have hinf := (rightBridge3_infix_iff_maxRightExp (S := S) hbc hk1).mpr (by omega)
        exact hinf.subset (by simp)
      have haL : a ∈ d3LeftList S c := by
        simp only [d3LeftList, List.mem_filter, decide_eq_true_eq]
        exact ⟨hchar_mem_present haS, hac, hLpos⟩
      have hbR : b ∈ d3RightList S c := by
        simp only [d3RightList, List.mem_filter, decide_eq_true_eq]
        exact ⟨hchar_mem_present hbS, hbc, hRpos⟩
      have hcAct : c ∈ d3ActiveChars S := by
        simp only [d3ActiveChars, List.mem_filter, decide_eq_true_eq]
        exact ⟨hchar_mem_present hcS, List.length_pos_of_mem haL, List.length_pos_of_mem hbR⟩
      rw [d3Quads, List.map_flatMap, List.mem_flatMap]
      refine ⟨c, hcAct, ?_⟩
      rw [List.map_flatMap, List.mem_flatMap]
      refine ⟨a, haL, ?_⟩
      rw [List.map_flatMap, List.mem_flatMap]
      refine ⟨b, hbR, ?_⟩
      rw [List.mem_map]
      refine ⟨⟨a.val, k, rightRunPos S c b, 2⟩, ?_, (rightRunPos_spec S hRpos).2.2 hac hk1⟩
      simp only [d3PairQuads, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨k, ⟨⟨k - 1, by omega, by omega⟩, ?_⟩, rfl⟩
      rw [mem_BSOfTriple_iff]; push Not; intro _; exact hnot
    · intro hmem
      rw [d3Quads, List.map_flatMap, List.mem_flatMap] at hmem
      obtain ⟨c, -, hmem⟩ := hmem
      rw [List.map_flatMap, List.mem_flatMap] at hmem
      obtain ⟨a, ha, hmem⟩ := hmem
      rw [List.map_flatMap, List.mem_flatMap] at hmem
      obtain ⟨b, hb, hmem⟩ := hmem
      rw [List.mem_map] at hmem
      obtain ⟨q, hq, hdec⟩ := hmem
      obtain ⟨k, hk1, hkle, hnot, -, hd⟩ := hpair_dec ha hb hq
      have hweq : w = bridge3 a c b k := rleNat_injective (hdec.symm.trans hd)
      rw [hweq, mem_M3_iff_maxLeft_maxRight (hmem_L ha).1 (hmem_R hb).1 hk1]
      refine ⟨fun hinf => hnot (mem_BSOfTriple_iff.mpr ⟨hk1, hinf⟩), hkle⟩
  · intro rs hrs
    rw [d3Quads, List.map_flatMap, List.mem_flatMap] at hrs
    obtain ⟨c, -, hrs⟩ := hrs
    rw [List.map_flatMap, List.mem_flatMap] at hrs
    obtain ⟨a, ha, hrs⟩ := hrs
    rw [List.map_flatMap, List.mem_flatMap] at hrs
    obtain ⟨b, hb, hrs⟩ := hrs
    rw [List.mem_map] at hrs
    obtain ⟨q, hq, rfl⟩ := hrs
    obtain ⟨k, hk1, hkle, hnot, -, hd⟩ := hpair_dec ha hb hq
    refine ⟨bridge3 a c b k, ?_, hd.symm⟩
    rw [mem_M3_iff_maxLeft_maxRight (hmem_L ha).1 (hmem_R hb).1 hk1]
    exact ⟨fun hinf => hnot (mem_BSOfTriple_iff.mpr ⟨hk1, hinf⟩), hkle⟩

/-- `∑_{c ∈ d3ActiveChars S} |ℒ_c| ≤ rleSize S`. -/
theorem sum_d3Left_le {σ : ℕ} (S : List (Fin σ)) :
    ((d3ActiveChars S).map (fun c => (d3LeftList S c).length)).sum ≤ rleSize S := by
  have hnod_pc : (presentChars S).Nodup := presentChars_nodup S
  have hnod_act : (d3ActiveChars S).Nodup := hnod_pc.filter _
  let pairs := (d3ActiveChars S).flatMap fun c => (d3LeftList S c).map fun a => (a, c)
  have hlen : ((d3ActiveChars S).map (fun c => (d3LeftList S c).length)).sum = pairs.length := by
    simp [pairs, List.length_flatMap]
  have hnod : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => (hnod_pc.filter _).map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
    refine hnod_act.imp fun {c₁ c₂} hne => ?_
    intro p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨a₁, -, rfl⟩ := hp₁
    obtain ⟨a₂, -, heq⟩ := hp₂
    exact hne (Prod.mk.inj heq).2.symm
  have hsub : pairs.toFinset ⊆ presentBigrams S := by
    intro p hp
    rw [List.mem_toFinset] at hp
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨c, -, a, ha, rfl⟩ := hp
    simp only [d3LeftList, List.mem_filter, decide_eq_true_eq] at ha
    rw [← bigram_infix_iff_mem_presentBigrams S ha.2.1]
    have hinf := (leftBridge3_infix_iff_maxLeftExp (S := S) ha.2.1 (by omega : 1 ≤ 1)).mpr
      (by omega)
    simpa using hinf
  rw [hlen, ← List.toFinset_card_of_nodup hnod]
  exact (Finset.card_le_card hsub).trans (card_presentBigrams_le S)

/-- `∑_{c ∈ d3ActiveChars S} |ℛ_c| ≤ rleSize S`. -/
theorem sum_d3Right_le {σ : ℕ} (S : List (Fin σ)) :
    ((d3ActiveChars S).map (fun c => (d3RightList S c).length)).sum ≤ rleSize S := by
  have hnod_pc : (presentChars S).Nodup := presentChars_nodup S
  have hnod_act : (d3ActiveChars S).Nodup := hnod_pc.filter _
  let pairs := (d3ActiveChars S).flatMap fun c => (d3RightList S c).map fun b => (c, b)
  have hlen : ((d3ActiveChars S).map (fun c => (d3RightList S c).length)).sum = pairs.length := by
    simp [pairs, List.length_flatMap]
  have hnod : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => (hnod_pc.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine hnod_act.imp fun {c₁ c₂} hne => ?_
    intro p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨b₁, -, rfl⟩ := hp₁
    obtain ⟨b₂, -, heq⟩ := hp₂
    exact hne (Prod.mk.inj heq).1.symm
  have hsub : pairs.toFinset ⊆ presentBigrams S := by
    intro p hp
    rw [List.mem_toFinset] at hp
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨c, -, b, hb, rfl⟩ := hp
    simp only [d3RightList, List.mem_filter, decide_eq_true_eq] at hb
    rw [← bigram_infix_iff_mem_presentBigrams S hb.2.1.symm]
    have hinf := (rightBridge3_infix_iff_maxRightExp (S := S) hb.2.1 (by omega : 1 ≤ 1)).mpr
      (by omega)
    simpa using hinf
  rw [hlen, ← List.toFinset_card_of_nodup hnod]
  exact (Finset.card_le_card hsub).trans (card_presentBigrams_le S)

/-- Total number of `(c, a, b, ℓ)` entries across all `d3PairExps` is at most `rleSize S`. -/
theorem sum_d3Exps_le {σ : ℕ} (S : List (Fin σ)) :
    ((d3ActiveChars S).map fun c =>
      ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum).sum ≤
      rleSize S := by
  have hnod_pc : (presentChars S).Nodup := presentChars_nodup S
  have hnod_act : (d3ActiveChars S).Nodup := hnod_pc.filter _
  let quads := (d3ActiveChars S).flatMap fun c =>
    (d3LeftList S c).flatMap fun a =>
      (d3RightList S c).flatMap fun b =>
        (d3PairExps S c a b).map fun ℓ => (a, c, b, ℓ)
  have hlen : ((d3ActiveChars S).map fun c =>
      ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum).sum =
      quads.length := by
    simp only [quads, List.length_flatMap, List.length_map]
  have hnod : quads.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ => ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun b _ => ?_, ?_⟩
        · exact (Finset.sort_nodup (BSOfTriple S a c b) (· ≤ ·)).map fun _ _ h => by
            simp only [Prod.mk.injEq] at h; exact h.2.2.2
        · refine (hnod_pc.filter _).imp fun {b₁ b₂} hne => ?_
          intro x hx₁ hx₂
          simp only [List.mem_map] at hx₁ hx₂
          obtain ⟨ℓ₁, -, rfl⟩ := hx₁
          obtain ⟨ℓ₂, -, heq⟩ := hx₂
          simp only [Prod.mk.injEq] at heq
          exact hne heq.2.2.1.symm
      · refine (hnod_pc.filter _).imp fun {a₁ a₂} hne => ?_
        intro x hx₁ hx₂
        simp only [List.mem_flatMap, List.mem_map] at hx₁ hx₂
        obtain ⟨b₁, -, ℓ₁, -, rfl⟩ := hx₁
        obtain ⟨b₂, -, ℓ₂, -, heq⟩ := hx₂
        simp only [Prod.mk.injEq] at heq
        exact hne heq.1.symm
    · refine hnod_act.imp fun {c₁ c₂} hne => ?_
      intro x hx₁ hx₂
      simp only [List.mem_flatMap, List.mem_map] at hx₁ hx₂
      obtain ⟨a₁, -, b₁, -, ℓ₁, -, rfl⟩ := hx₁
      obtain ⟨a₂, -, b₂, -, ℓ₂, -, heq⟩ := hx₂
      simp only [Prod.mk.injEq] at heq
      exact hne heq.2.1.symm
  let triplesSet : Finset (Fin σ × Fin σ × Fin σ × ℕ) :=
    (Finset.univ : Finset (Fin ((rle S).length - 2))).image fun t =>
      (((rle S)[t.val]'(by omega)).1, ((rle S)[t.val + 1]'(by omega)).1,
        ((rle S)[t.val + 2]'(by omega)).1, ((rle S)[t.val + 1]'(by omega)).2)
  have hsub : quads.toFinset ⊆ triplesSet := by
    intro x hx
    rw [List.mem_toFinset] at hx
    simp only [quads, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨c, -, a, ha, b, hb, ℓ, hℓ, rfl⟩ := hx
    simp only [d3LeftList, List.mem_filter, decide_eq_true_eq] at ha
    simp only [d3RightList, List.mem_filter, decide_eq_true_eq] at hb
    have hmemBS : ℓ ∈ BSOfTriple S a c b := (d3PairExps_spec S c a b).2.2 ℓ |>.mp hℓ
    obtain ⟨hℓ1, hinf⟩ := mem_BSOfTriple_iff.mp hmemBS
    obtain ⟨t, ht, h0, h1, h2⟩ := (bridge3_infix_iff ha.2.1 hb.2.1 hℓ1).mp hinf
    simp only [triplesSet, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    refine ⟨⟨t, by omega⟩, h0, ?_, h2, ?_⟩
    · rw [h1]
    · rw [h1]
  rw [hlen, ← List.toFinset_card_of_nodup hnod]
  exact (Finset.card_le_card hsub).trans (by
    calc triplesSet.card
        ≤ (Finset.univ : Finset (Fin ((rle S).length - 2))).card := Finset.card_image_le
      _ = (rle S).length - 2 := by simp
      _ ≤ rleSize S := by rw [rleSize_eq_length_rle]; omega)

/-- Total number of nonempty sparse adjacency entries `(c, a, b)` is at most `rleSize S`. -/
theorem sum_d3Adj_le {σ : ℕ} (S : List (Fin σ)) :
    ((d3ActiveChars S).map fun c =>
      ((d3LeftList S c).map fun a => (d3RowAdj S c a).length).sum).sum ≤ rleSize S := by
  have hrow_le : ∀ c a, (d3RowAdj S c a).length ≤
      ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum := by
    intro c a
    have hgen : ∀ (l : List ℕ),
        (l.filterMap fun j =>
          match (d3RightList S c)[j]? with
          | none => none
          | some b =>
            if (d3PairExps S c a b).isEmpty then none else some (j, d3PairExps S c a b)).length ≤
        (l.map fun j =>
          match (d3RightList S c)[j]? with
          | none => 0
          | some b => (d3PairExps S c a b).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        cases hget : (d3RightList S c)[j]? with
        | none => simp only; omega
        | some b =>
          by_cases hemp : (d3PairExps S c a b).isEmpty
          · simp only [hemp, ↓reduceIte]; omega
          · have hpos : 1 ≤ (d3PairExps S c a b).length := by
              cases h : d3PairExps S c a b with
              | nil => simp [h] at hemp
              | cons _ _ => simp
            simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    have h1 := hgen (List.range (d3RightList S c).length)
    have hmap_eq : (List.range (d3RightList S c).length).map (fun j =>
        match (d3RightList S c)[j]? with
        | none => 0
        | some b => (d3PairExps S c a b).length) =
        (d3RightList S c).map (fun b => (d3PairExps S c a b).length) := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      have hj : j < (d3RightList S c).length := by simpa using hj₂
      simp [List.getElem?_eq_getElem hj]
    rw [hmap_eq] at h1
    exact h1
  have hsum_le : ∀ (l : List (Fin σ)) (f g : Fin σ → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega
  calc ((d3ActiveChars S).map fun c =>
        ((d3LeftList S c).map fun a => (d3RowAdj S c a).length).sum).sum
      ≤ ((d3ActiveChars S).map fun c =>
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum).sum :=
        hsum_le _ _ _ fun c _ => hsum_le _ _ _ fun a _ => hrow_le c a
    _ ≤ rleSize S := sum_d3Exps_le S

/-- Total number of `(c, a, b)` pairs across all active middle characters is at most
`rleSize S + |ℳ₃(S)|` (every pair either has a present bridge in `ℬ𝒮_{acb}` or emits at least
one type-3 MAW). -/
theorem sum_d3Pairs_le {σ : ℕ} (S : List (Fin σ)) :
    ((d3ActiveChars S).map fun c => (d3LeftList S c).length * (d3RightList S c).length).sum ≤
      rleSize S + (M3 S).card := by
  have hpair_ge : ∀ c a b, a ∈ d3LeftList S c → b ∈ d3RightList S c →
      1 ≤ (d3PairExps S c a b).length + (d3PairQuads S c a b).length := by
    intro c a b ha hb
    simp only [d3LeftList, List.mem_filter, decide_eq_true_eq] at ha
    simp only [d3RightList, List.mem_filter, decide_eq_true_eq] at hb
    by_cases hemp : BSOfTriple S a c b = ∅
    · have hlen_q : (d3PairQuads S c a b).length =
          min (maxLeftExp S c a) (maxRightExp S c b) := by
        unfold d3PairQuads
        rw [List.length_map]
        have hfilt : ((List.range (min (maxLeftExp S c a) (maxRightExp S c b))).map (· + 1)).filter
            (fun k => decide (k ∉ BSOfTriple S a c b)) =
            (List.range (min (maxLeftExp S c a) (maxRightExp S c b))).map (· + 1) := by
          rw [List.filter_eq_self]
          intro k _; simp [hemp]
        rw [hfilt, List.length_map, List.length_range]
      omega
    · have hpos : 0 < (BSOfTriple S a c b).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
      rw [(d3PairExps_spec S c a b).2.1]
      omega
  have hsum_add : ∀ (l : List (Fin σ)) (f g : Fin σ → ℕ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  have hsum_le : ∀ (l : List (Fin σ)) (f g : Fin σ → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega
  have hsum_const : ∀ (l : List (Fin σ)) (k : ℕ),
      (l.map fun _ => k).sum = l.length * k := by
    intro l k
    induction l with
    | nil => simp
    | cons x xs ih => simp [Nat.succ_mul]; omega
  have h1 :
      ((d3ActiveChars S).map fun c => (d3LeftList S c).length * (d3RightList S c).length).sum ≤
      ((d3ActiveChars S).map fun c =>
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b =>
            (d3PairExps S c a b).length + (d3PairQuads S c a b).length).sum).sum).sum := by
    refine hsum_le _ _ _ fun c _ => ?_
    rw [← hsum_const (d3LeftList S c) (d3RightList S c).length]
    refine hsum_le _ _ _ fun a ha => ?_
    have hlenR : (d3RightList S c).length = ((d3RightList S c).map fun _ => 1).sum := by
      rw [hsum_const]; omega
    rw [hlenR]
    exact hsum_le _ _ _ fun b hb => hpair_ge c a b ha hb
  have hsplit : ((d3ActiveChars S).map fun c =>
      ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b =>
          (d3PairExps S c a b).length + (d3PairQuads S c a b).length).sum).sum).sum =
      ((d3ActiveChars S).map fun c =>
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum).sum +
      ((d3ActiveChars S).map fun c =>
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum).sum).sum := by
    have hinner : ∀ c, ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b =>
          (d3PairExps S c a b).length + (d3PairQuads S c a b).length).sum).sum =
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum +
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum).sum := by
      intro c
      have hcongr : ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b =>
            (d3PairExps S c a b).length + (d3PairQuads S c a b).length).sum) =
          ((d3LeftList S c).map fun a =>
            ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum +
            ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum) := by
        refine List.map_congr_left fun a _ =>
          hsum_add (d3RightList S c) (fun b => (d3PairExps S c a b).length)
            (fun b => (d3PairQuads S c a b).length)
      rw [hcongr]
      exact hsum_add (d3LeftList S c)
        (fun a => ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum)
        (fun a => ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum)
    have hcongr2 : ((d3ActiveChars S).map fun c =>
        ((d3LeftList S c).map fun a =>
          ((d3RightList S c).map fun b =>
            (d3PairExps S c a b).length + (d3PairQuads S c a b).length).sum).sum) =
        ((d3ActiveChars S).map fun c =>
          ((d3LeftList S c).map fun a =>
            ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum +
          ((d3LeftList S c).map fun a =>
            ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum).sum) :=
      List.map_congr_left fun c _ => hinner c
    rw [hcongr2]
    exact hsum_add (d3ActiveChars S)
      (fun c => ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum)
      (fun c => ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum).sum)
  have hq_sum : ((d3ActiveChars S).map fun c =>
      ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b => (d3PairQuads S c a b).length).sum).sum).sum =
      (M3 S).card := by
    have hcard := (d3Quads_represents S).length_eq_card
    rw [← hcard]; simp [d3Quads, List.length_flatMap]
  have hexps_le := sum_d3Exps_le S
  omega

/-- Membership characterization for `d3LeftList S c`. -/
theorem mem_d3LeftList_iff {σ : ℕ} {S : List (Fin σ)} {c a : Fin σ} :
    a ∈ d3LeftList S c ↔ a ∈ presentChars S ∧ a ≠ c ∧ 0 < maxLeftExp S c a := by
  simp [d3LeftList]

/-- Membership characterization for `d3RightList S c`. -/
theorem mem_d3RightList_iff {σ : ℕ} {S : List (Fin σ)} {c b : Fin σ} :
    b ∈ d3RightList S c ↔ b ∈ presentChars S ∧ b ≠ c ∧ 0 < maxRightExp S c b := by
  simp [d3RightList]

/-- Membership characterization for `d3ActiveChars S`. -/
theorem mem_d3ActiveChars_iff {σ : ℕ} {S : List (Fin σ)} {c : Fin σ} :
    c ∈ d3ActiveChars S ↔
      c ∈ presentChars S ∧ 0 < (d3LeftList S c).length ∧ 0 < (d3RightList S c).length := by
  simp [d3ActiveChars]

/-- Number of active middle characters is at most `rleSize S`. -/
theorem length_d3ActiveChars_le {σ : ℕ} (S : List (Fin σ)) :
    (d3ActiveChars S).length ≤ rleSize S := by
  have h1 : (d3ActiveChars S).length ≤ (presentChars S).length := List.length_filter_le _ _
  have h2 : (presentChars S).length = (distinctChars S).card := by
    rw [← List.toFinset_card_of_nodup (presentChars_nodup S)]
    congr 1; ext x; simp [mem_presentChars_iff]
  have h3 := card_distinctChars_le_rleSize S
  omega

/-- Every exponent `ℓ ∈ d3PairExps S c a b` (for `a ≠ c`, `b ≠ c`) lies in
`[1, min (maxLeftExp S c a) (maxRightExp S c b)]`. -/
theorem d3PairExps_bounds {σ : ℕ} {S : List (Fin σ)} {c a b : Fin σ} {ℓ : ℕ}
    (hac : a ≠ c) (hbc : b ≠ c) (hℓ : ℓ ∈ d3PairExps S c a b) :
    1 ≤ ℓ ∧ ℓ ≤ min (maxLeftExp S c a) (maxRightExp S c b) := by
  obtain ⟨hℓ1, hinf⟩ := mem_BSOfTriple_iff.mp ((d3PairExps_spec S c a b).2.2 ℓ |>.mp hℓ)
  have hdl : a :: List.replicate ℓ c <:+: S :=
    (List.infix_append_left (l₁ := a :: List.replicate ℓ c) (l₂ := [b])).trans hinf
  have htl : List.replicate ℓ c ++ [b] <:+: S :=
    (List.infix_cons (List.infix_refl _)).trans hinf
  have h1 := (leftBridge3_infix_iff_maxLeftExp hac hℓ1).mp hdl
  have h2 := (rightBridge3_infix_iff_maxRightExp hbc hℓ1).mp htl
  exact ⟨hℓ1, Nat.le_min.mpr ⟨h1, h2⟩⟩

/-- Exact partition of `{1, ..., min (maxLeftExp S c a) (maxRightExp S c b)}` into present bridge
exponents `d3PairExps S c a b` and absent MAW exponents `d3PairQuads S c a b`. -/
theorem d3PairExps_add_d3PairQuads {σ : ℕ} {S : List (Fin σ)} {c a b : Fin σ}
    (hac : a ≠ c) (hbc : b ≠ c) :
    (d3PairExps S c a b).length + (d3PairQuads S c a b).length =
      min (maxLeftExp S c a) (maxRightExp S c b) := by
  set M := min (maxLeftExp S c a) (maxRightExp S c b)
  set xs := (List.range M).map (· + 1)
  have hpart : ∀ (l : List ℕ) (p : ℕ → Bool),
      (l.filter p).length + (l.filter fun k => !p k).length = l.length := by
    intro l p
    induction l with
    | nil => simp
    | cons x rest ih => cases hx : p x <;> simp [hx] <;> omega
  have hpart_xs := hpart xs (fun k => decide (k ∈ BSOfTriple S a c b))
  have hlen_xs : xs.length = M := by simp [xs]
  have hq : (d3PairQuads S c a b).length =
      (xs.filter fun k => !decide (k ∈ BSOfTriple S a c b)).length := by
    simp [d3PairQuads, xs, M]
  have he : (d3PairExps S c a b).length =
      (xs.filter fun k => decide (k ∈ BSOfTriple S a c b)).length := by
    have hnod_xs : xs.Nodup := List.nodup_range.map fun _ _ h => by omega
    have hnod_f : (xs.filter fun k => decide (k ∈ BSOfTriple S a c b)).Nodup := hnod_xs.filter _
    rw [(d3PairExps_spec S c a b).2.1, ← List.toFinset_card_of_nodup hnod_f]
    congr 1; ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range, xs,
      decide_eq_true_eq]
    constructor
    · intro hk
      have hb := d3PairExps_bounds hac hbc ((d3PairExps_spec S c a b).2.2 k |>.mpr hk)
      exact ⟨⟨k - 1, by omega, by omega⟩, hk⟩
    · rintro ⟨-, hk⟩; exact hk
  omega

/-- Expansion of `d3Quads S` as a triple `flatMap` over active middle, left, and right
characters. -/
theorem d3Quads_eq_flatMap {σ : ℕ} (S : List (Fin σ)) :
    d3Quads S =
      (d3ActiveChars S).flatMap fun c =>
        (d3LeftList S c).flatMap fun a =>
          (d3RightList S c).flatMap fun b =>
            d3PairQuads S c a b := by
  rfl

/-- Characterization of `d3PairQuads S c a b` in terms of `d3PairExps S c a b`. -/
theorem d3PairQuads_eq_filter {σ : ℕ} (S : List (Fin σ)) (c a b : Fin σ) :
    d3PairQuads S c a b =
      (((List.range (min (maxLeftExp S c a) (maxRightExp S c b))).map (· + 1)).filter
        fun k => k ∉ d3PairExps S c a b).map fun k =>
          ⟨a.val, k, rightRunPos S c b, 2⟩ := by
  unfold d3PairQuads
  dsimp only
  congr 1
  refine List.filter_congr fun k _ => ?_
  simp [(d3PairExps_spec S c a b).2.2 k]

/-- Exact characterization of the sparse row adjacency list `d3RowAdj S c a`:
its column indices are strictly increasing, each entry `(j, exps)` has `j < |ℛ_c|` and
`exps = d3PairExps S c a ℛ_c[j]` nonempty, every nonempty column appears, and the total number
of exponents equals `∑_{b ∈ ℛ_c} |d3PairExps S c a b|`. -/
theorem d3RowAdj_spec {σ : ℕ} (S : List (Fin σ)) (c a : Fin σ) :
    ((d3RowAdj S c a).map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ d3RowAdj S c a, ∃ hj : p.1 < (d3RightList S c).length,
      p.2 = d3PairExps S c a ((d3RightList S c)[p.1]'hj) ∧ p.2 ≠ []) ∧
    (∀ j (hj : j < (d3RightList S c).length),
      d3PairExps S c a ((d3RightList S c)[j]'hj) ≠ [] ↔
        (j, d3PairExps S c a ((d3RightList S c)[j]'hj)) ∈ d3RowAdj S c a) ∧
    ((d3RowAdj S c a).map fun p => p.2.length).sum =
      ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum := by
  set R := d3RightList S c
  let f : ℕ → Option (ℕ × List ℕ) := fun j =>
    match R[j]? with
    | none => none
    | some b => if (d3PairExps S c a b).isEmpty then none else some (j, d3PairExps S c a b)
  have hdef : d3RowAdj S c a = (List.range R.length).filterMap f := rfl
  have hf_fst : ∀ j p, f j = some p → p.1 = j := by
    intro j p hp
    simp only [f] at hp
    cases hget : R[j]? with
    | none => simp [hget] at hp
    | some b =>
      simp only [hget] at hp
      by_cases hemp : (d3PairExps S c a b).isEmpty
      · simp [hemp] at hp
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
        rw [← hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdef]
    have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) →
        ((l.filterMap f).map Prod.fst).Pairwise (· < ·) := by
      intro l hl
      induction l with
      | nil => simp
      | cons j js ih =>
        rw [List.pairwise_cons] at hl
        simp only [List.filterMap_cons]
        cases hfj : f j with
        | none => exact ih hl.2
        | some p =>
          simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih hl.2⟩
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨q, hq, rfl⟩ := hy
          rw [List.mem_filterMap] at hq
          obtain ⟨j', hj', hfq⟩ := hq
          rw [hf_fst j p hfj, hf_fst j' q hfq]
          exact hl.1 j' hj'
    exact hgen (List.range R.length) List.pairwise_lt_range
  · intro p hp
    rw [hdef, List.mem_filterMap] at hp
    obtain ⟨j, hj, hfj⟩ := hp
    rw [List.mem_range] at hj
    simp only [f, List.getElem?_eq_getElem hj] at hfj
    by_cases hemp : (d3PairExps S c a (R[j]'hj)).isEmpty
    · simp [hemp] at hfj
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfj
      subst hfj
      refine ⟨hj, rfl, fun hnil =>
        hemp (by rw [show d3PairExps S c a (R[j]'hj) = [] from hnil]; rfl)⟩
  · intro j hj
    rw [hdef, List.mem_filterMap]
    constructor
    · intro hne
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp [f, List.getElem?_eq_getElem hj, hne]
    · rintro ⟨j', hj', hfj'⟩
      have hjeq : j = j' := hf_fst j' _ hfj'
      subst hjeq
      rw [List.mem_range] at hj'
      simp only [f, List.getElem?_eq_getElem hj'] at hfj'
      intro hnil
      simp [hnil] at hfj'
  · rw [hdef]
    have hgen : ∀ (l : List ℕ),
        ((l.filterMap f).map fun p => p.2.length).sum =
        (l.map fun j => match R[j]? with
          | none => 0
          | some b => (d3PairExps S c a b).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        cases hget : R[j]? with
        | none =>
          have hfj : f j = none := by simp [f, hget]
          simp [hfj, ih]
        | some b =>
          by_cases hnil : d3PairExps S c a b = []
          · have hfj : f j = none := by simp [f, hget, hnil]
            simp [hfj, hnil, ih]
          · have hfj : f j = some (j, d3PairExps S c a b) := by simp [f, hget, hnil]
            simp [hfj, ih]
    rw [hgen]
    congr 1
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    have hj : j < R.length := by simpa using hj₂
    simp [List.getElem?_eq_getElem hj]

end Papers.arxiv_2202_13591
