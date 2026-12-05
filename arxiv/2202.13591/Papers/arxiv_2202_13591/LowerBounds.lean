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

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2202_13591.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on the Number of MAWs for RLE Strings (Section 4)

This module formalizes Section 4 (`main.tex:576-644`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`), establishing asymptotically tight lower
bounds for `|ℳ₂|`, `|ℳ₄|`, and `|ℳ₅|` matching the upper bounds of Section 3.

## Main definitions

- `lowerBoundM2String`: the string `0 1 ⋯ (σ' - 1)` over `Fin σ'` (`main.tex:590`).
- `lowerBoundM4RLE`, `lowerBoundM4String`: the ternary string of RLE size `m` achieving
  `|ℳ₄| ∈ Ω(m²)` (`main.tex:615`).
- `lowerBoundM5RLE`, `lowerBoundM5String`: the ternary string of RLE size `m` achieving
  `|ℳ₅| ∈ Ω(m)` (`main.tex:636`).

## Main results

- `M2_lowerbound`, `M2_lowerbound_int`, `M2_lowerbound_generalized` (Lemma 10, `M2_lowerbound`,
  `main.tex:586-606`): `|ℳ₂| = σ'(σ' - 2) + 1 = (σ' - 1)²` with `σ' = m`.
- `M4_lowerbound_exact`, `M4_lowerbound` (Lemma 11, `M4_lowerbound`, `main.tex:608-629`):
  for every `m ≥ 1`, there exists a ternary string `S` with `R(S) = m` and
  `|ℳ₄(S)| ≥ p(p - 1)/2` where `p = (m - 1) / 3` (`|ℳ₄| ∈ Ω(m²)`).
- `M5_lowerbound_exact`, `M5_lowerbound` (Lemma 12, `M5_lowerbound`, `main.tex:631-644`):
  for every `m ≥ 1`, there exists a ternary string `S` with `R(S) = m` and
  `|ℳ₅(S)| ≥ 2((m - 1) / 3 - 1)` (`|ℳ₅| ∈ Ω(m)`).
-/

public section

namespace Papers.arxiv_2202_13591

/-! ### Lemma 10 (`M2_lowerbound`, `main.tex:586-606`) -/

section Lemma10

/-- The string `0 1 2 ⋯ (σ - 1)` over `Fin σ` used in Lemma 10 (`main.tex:590`). -/
def lowerBoundM2String (σ : ℕ) : List (Fin σ) :=
  List.finRange σ

private theorem isValidRLE_finRange_ones (σ : ℕ) (p : Fin σ → ℕ) (hp : ∀ i, 1 ≤ p i) :
    IsValidRLE ((List.finRange σ).map fun i => (i, p i)) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rcases List.mem_map.mp hq with ⟨i, -, rfl⟩
    exact hp i
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange, ne_eq, Fin.ext_iff, Fin.val_cast]
    omega

private theorem lowerBoundM2String_eq_expandRLE (σ : ℕ) :
    lowerBoundM2String σ = expandRLE ((List.finRange σ).map fun i => (i, 1)) := by
  rw [lowerBoundM2String]
  have h : ∀ l : List (Fin σ), expandRLE (l.map fun i => (i, 1)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih => simp [expandRLE_cons, ih]
  exact (h (List.finRange σ)).symm

/-- `R(lowerBoundM2String σ) = σ`. -/
theorem rleSize_lowerBoundM2String (σ : ℕ) :
    rleSize (lowerBoundM2String σ) = σ := by
  rw [rleSize_eq_length_rle, lowerBoundM2String_eq_expandRLE,
    rle_expandRLE (isValidRLE_finRange_ones σ (fun _ => 1) fun _ => le_refl 1)]
  simp

/-- Every character of `Fin σ` occurs in `lowerBoundM2String σ`. -/
theorem card_distinctChars_lowerBoundM2String (σ : ℕ) :
    (distinctChars (lowerBoundM2String σ)).card = σ := by
  have heq : distinctChars (lowerBoundM2String σ) = Finset.univ := by
    ext a
    simp [mem_distinctChars_iff, lowerBoundM2String]
  rw [heq, Finset.card_univ, Fintype.card_fin]

private theorem pair_isInfix_expandRLE_finRange_iff {σ : ℕ} {p : Fin σ → ℕ}
    (hp : ∀ i, 1 ≤ p i) {a b : Fin σ} (hab : a ≠ b) :
    [a, b] <:+: expandRLE ((List.finRange σ).map fun i => (i, p i)) ↔ b.val = a.val + 1 := by
  have hval_ab : IsValidRLE [(a, 1), (b, 1)] :=
    ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> omega,
     List.isChain_cons_cons.mpr ⟨hab, List.IsChain.singleton _⟩⟩
  have hval_T := isValidRLE_finRange_ones σ p hp
  have hab_eq : [a, b] = expandRLE [(a, 1), (b, 1)] := by simp
  rw [hab_eq, isInfix_expandRLE_ge_two_iff hval_ab hval_T (by simp)]
  constructor
  · rintro ⟨idx, hlen, -, h0, -, hl, -⟩
    simp only [List.length_map, List.length_finRange, List.length_cons, List.length_nil] at hlen
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_zero,
      List.getElem_cons_succ, List.length_cons, List.length_nil] at h0 hl
    have ha : idx = a.val := congrArg Fin.val h0
    have hb : idx + 1 = b.val := congrArg Fin.val hl
    omega
  · intro hsucc
    refine ⟨a.val, by simp; omega, by simp [hp], by simp,
      fun j hj hj' => by simp at hj'; omega, by simp [Fin.ext_iff, hsucc], by simp [hp]⟩

private theorem singleton_infix_of_mem {β : Type*} {a : β} {l : List β} (h : a ∈ l) :
    [a] <:+: l := by
  rcases List.append_of_mem h with ⟨l₁, l₂, rfl⟩
  exact ⟨l₁, l₂, by simp⟩

/-- Generalization (`main.tex:606`): expanding each run `i` of `0 1 ⋯ (σ - 1)` to any positive
length `p i ≥ 1` preserves `ℳ₂`. -/
theorem M2_lowerbound_generalized (σ : ℕ) (p : Fin σ → ℕ) (hp : ∀ i, 1 ≤ p i) :
    M2 (expandRLE ((List.finRange σ).map fun i => (i, p i))) = M2 (lowerBoundM2String σ) := by
  ext w
  simp only [mem_M2_iff]
  have hmem_T : ∀ (q : Fin σ → ℕ), (∀ i, 1 ≤ q i) → ∀ a : Fin σ,
      a ∈ expandRLE ((List.finRange σ).map fun i => (i, q i)) := by
    intro q hq a
    rw [mem_expandRLE_iff (isValidRLE_finRange_ones σ q hq).pos]
    exact ⟨(a, q a), List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩, rfl⟩
  have hiff : ∀ (q : Fin σ → ℕ), (∀ i, 1 ≤ q i) →
      (IsMAW (expandRLE ((List.finRange σ).map fun i => (i, q i))) w ∧ IsType2 w ↔
        ∃ a b : Fin σ, a ≠ b ∧ b.val ≠ a.val + 1 ∧ w = [a, b]) := by
    intro q hq
    constructor
    · rintro ⟨hmaw, ht2⟩
      obtain ⟨a, b, hab, rfl⟩ := isType2_iff_pair.mp ht2
      refine ⟨a, b, hab, fun hsucc => hmaw.not_infix ?_, rfl⟩
      exact (pair_isInfix_expandRLE_finRange_iff hq hab).mpr hsucc
    · rintro ⟨a, b, hab, hnsucc, rfl⟩
      refine ⟨?_, isType2_iff_pair.mpr ⟨a, b, hab, rfl⟩⟩
      rw [isMAW_iff_dropLast_tail]
      refine ⟨by simp, fun hinf => hnsucc ((pair_isInfix_expandRLE_finRange_iff hq hab).mp hinf),
        ?_, ?_⟩
      · simpa using singleton_infix_of_mem (hmem_T q hq a)
      · simpa using singleton_infix_of_mem (hmem_T q hq b)
  rw [lowerBoundM2String_eq_expandRLE, hiff p hp, hiff (fun _ => 1) fun _ => le_refl 1]

/-- Exact cardinality `|ℳ₂(lowerBoundM2String σ)| = (σ - 1)²`. -/
theorem card_M2_lowerBoundM2String (σ : ℕ) :
    (M2 (lowerBoundM2String σ)).card = (σ - 1) ^ 2 := by
  set P : Finset (Fin σ × Fin σ) :=
    Finset.univ.filter fun p => p.1 ≠ p.2 ∧ p.2.val ≠ p.1.val + 1
  have hbij : (M2 (lowerBoundM2String σ)).card = P.card := by
    symm
    refine Finset.card_bij (fun p _ => [p.1, p.2]) ?_ ?_ ?_
    · intro p hp
      obtain ⟨-, hne, hnsucc⟩ := Finset.mem_filter.mp hp
      rw [mem_M2_iff]
      refine ⟨?_, isType2_iff_pair.mpr ⟨p.1, p.2, hne, rfl⟩⟩
      rw [isMAW_iff_dropLast_tail, lowerBoundM2String_eq_expandRLE]
      refine ⟨by simp, fun hinf => hnsucc ((pair_isInfix_expandRLE_finRange_iff
          (fun _ => le_refl 1) hne).mp hinf), ?_, ?_⟩
      · rw [← lowerBoundM2String_eq_expandRLE]
        simpa [lowerBoundM2String] using singleton_infix_of_mem (List.mem_finRange p.1)
      · rw [← lowerBoundM2String_eq_expandRLE]
        simpa [lowerBoundM2String] using singleton_infix_of_mem (List.mem_finRange p.2)
    · intro p₁ _ p₂ _ heq
      simp only [List.cons.injEq, and_true] at heq
      exact Prod.ext heq.1 heq.2
    · intro w hw
      obtain ⟨hmaw, ht2⟩ := mem_M2_iff.mp hw
      obtain ⟨a, b, hab, rfl⟩ := isType2_iff_pair.mp ht2
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, fun hsucc => ?_⟩, rfl⟩
      rw [lowerBoundM2String_eq_expandRLE] at hmaw
      exact hmaw.not_infix
        ((pair_isInfix_expandRLE_finRange_iff (fun _ => le_refl 1) hab).mpr hsucc)
  rw [hbij]
  set bad₁ : Finset (Fin σ × Fin σ) := Finset.univ.filter fun p => p.1 = p.2
  set bad₂ : Finset (Fin σ × Fin σ) := Finset.univ.filter fun p => p.2.val = p.1.val + 1
  have hdisj : Disjoint bad₁ bad₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; omega
  have hP_eq : P = Finset.univ \ (bad₁ ∪ bad₂) := by
    ext p
    simp [P, bad₁, bad₂, not_or]
  have hbad1_card : bad₁.card = σ := by
    have : bad₁.card = (Finset.univ : Finset (Fin σ)).card := by
      symm
      refine Finset.card_bij (fun a _ => (a, a)) ?_ ?_ ?_
      · intro a _; simp [bad₁]
      · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp; exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩
    simpa using this
  have hbad2_card : bad₂.card = σ - 1 := by
    have : bad₂.card = (Finset.range (σ - 1)).card := by
      symm
      refine Finset.card_bij (fun i hi =>
        (⟨i, by rw [Finset.mem_range] at hi; omega⟩,
         ⟨i + 1, by rw [Finset.mem_range] at hi; omega⟩)) ?_ ?_ ?_
      · intro i hi; simp [bad₂]
      · intro i₁ _ i₂ _ h
        have := congrArg (fun p => p.1.val) h; simpa using this
      · intro p hp
        have he := (Finset.mem_filter.mp hp).2
        refine ⟨p.1.val, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext he.symm)
    simpa using this
  rw [hP_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_union_of_disjoint hdisj,
    hbad1_card, hbad2_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  cases σ with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, sq]
    have h : (k + 1) * (k + 1) = (k + 1 + k) + k * k := by ring
    omega

/-- **Lemma 10** (`M2_lowerbound`, `main.tex:586-604`): for every `σ' ≥ 2`, there exists a string
`S` over `Fin σ'` with `R(S) = σ'` and `σ'` distinct characters such that
`|ℳ₂(S)| = σ'(σ' - 2) + 1`. -/
theorem M2_lowerbound {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ S : List (Fin σ),
      rleSize S = σ ∧ (distinctChars S).card = σ ∧ (M2 S).card = σ * (σ - 2) + 1 := by
  refine ⟨lowerBoundM2String σ, rleSize_lowerBoundM2String σ,
    card_distinctChars_lowerBoundM2String σ, ?_⟩
  rw [card_M2_lowerBoundM2String]
  have h : (σ - 1) ^ 2 = σ * (σ - 2) + 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hσ
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, sq]
    ring
  exact h

/-- **Lemma 10** (`M2_lowerbound`), integer form valid for all `σ' ≥ 1`:
`(|ℳ₂(S)| : ℤ) = σ'(σ' - 2) + 1`. -/
theorem M2_lowerbound_int {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ S : List (Fin σ),
      rleSize S = σ ∧ (distinctChars S).card = σ ∧
        ((M2 S).card : ℤ) = (σ : ℤ) * ((σ : ℤ) - 2) + 1 := by
  refine ⟨lowerBoundM2String σ, rleSize_lowerBoundM2String σ,
    card_distinctChars_lowerBoundM2String σ, ?_⟩
  rw [card_M2_lowerBoundM2String]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hσ
  push_cast
  ring

end Lemma10

/-! ### Lemma 11 (`M4_lowerbound`, `main.tex:608-629`) -/

section Lemma11

/-- RLE of the ternary string of RLE size `m` achieving `|ℳ₄| ≥ p(p - 1)/2` where
`p = (m - 1) / 3` (`main.tex:615`), encoding `a = 0, b = 1, c = 2`. -/
def lowerBoundM4RLE (m : ℕ) : List (Fin 3 × ℕ) :=
  let p := (m - 1) / 3
  (List.range m).map fun t =>
    (⟨t % 3, Nat.mod_lt t (by decide)⟩,
     if t / 3 < p then
       if t % 3 = 1 then t / 3 + 1
       else if t % 3 = 2 then p - t / 3
       else 1
     else 1)

/-- The ternary string of RLE size `m` for Lemma 11 (`main.tex:615`). -/
def lowerBoundM4String (m : ℕ) : List (Fin 3) :=
  expandRLE (lowerBoundM4RLE m)

private theorem isValidRLE_lowerBoundM4RLE (m : ℕ) : IsValidRLE (lowerBoundM4RLE m) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · simp only [lowerBoundM4RLE, List.mem_map, List.mem_range] at hq
    obtain ⟨t, -, rfl⟩ := hq
    dsimp only
    split_ifs <;> omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [lowerBoundM4RLE, List.length_map, List.length_range] at hi
    simp only [lowerBoundM4RLE, List.getElem_map, List.getElem_range, ne_eq, Fin.ext_iff]
    omega

/-- `R(lowerBoundM4String m) = m` for every `m : ℕ`. -/
theorem rleSize_lowerBoundM4String (m : ℕ) : rleSize (lowerBoundM4String m) = m := by
  rw [rleSize_eq_length_rle, lowerBoundM4String, rle_expandRLE (isValidRLE_lowerBoundM4RLE m)]
  simp [lowerBoundM4RLE]

private theorem abca_mem_M4_lowerBoundM4String {m i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ (m - 1) / 3) :
    expandRLE [((0 : Fin 3), 1), ((1 : Fin 3), i), ((2 : Fin 3), j), ((0 : Fin 3), 1)] ∈
      M4 (lowerBoundM4String m) := by
  set p := (m - 1) / 3 with hp_def
  set w := expandRLE [((0 : Fin 3), 1), ((1 : Fin 3), i), ((2 : Fin 3), j), ((0 : Fin 3), 1)]
  have hval_w :
      IsValidRLE [((0 : Fin 3), 1), ((1 : Fin 3), i), ((2 : Fin 3), j), ((0 : Fin 3), 1)] :=
    ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> omega,
     by simp [List.isChain_cons_cons]⟩
  have hval_T := isValidRLE_lowerBoundM4RLE m
  have hrw : rle w = [(0, 1), (1, i), (2, j), (0, 1)] := rle_expandRLE hval_w
  rw [mem_M4_iff, isType4_iff]
  refine ⟨?_, by simp [rleSize_eq_length_rle, hrw],
    isBridge_iff_rle.mpr ⟨by simp [hrw], by simp [hrw], by simp [hrw]⟩⟩
  rw [isMAW_iff_dropLast_tail]
  refine ⟨by simp [w], ?_, ?_, ?_⟩
  · -- w does not occur in S
    rw [lowerBoundM4String, isInfix_expandRLE_ge_two_iff hval_w hval_T (by simp)]
    rintro ⟨idx, hlen, -, h0, hmid, -, -⟩
    simp only [lowerBoundM4RLE, List.length_map, List.length_range, List.length_cons,
      List.length_nil] at hlen
    have hm1 := hmid 1 (le_refl 1) (by simp)
    have hm2 := hmid 2 (by omega) (by simp)
    simp only [lowerBoundM4RLE, List.getElem_map, List.getElem_range, List.getElem_cons_zero,
      List.getElem_cons_succ, Fin.ext_iff, Prod.mk.injEq] at h0 hm1 hm2
    have hmod0 : idx % 3 = 0 := h0
    have hk_lt : idx / 3 < (m - 1) / 3 := by omega
    have hdiv1 : (idx + 1) / 3 = idx / 3 := by omega
    have hmod1 : (idx + 1) % 3 = 1 := by omega
    have hdiv2 : (idx + 2) / 3 = idx / 3 := by omega
    have hmod2 : (idx + 2) % 3 = 2 := by omega
    have hi_eq : idx / 3 + 1 = i := by simpa [hdiv1, hmod1, hk_lt] using hm1.2
    have hj_eq : (m - 1) / 3 - idx / 3 = j := by simpa [hdiv2, hmod2, hk_lt] using hm2.2
    omega
  · -- w.dropLast = a b^i c^j occurs at idx = 3 * (i - 1)
    have hdl : w.dropLast = expandRLE [(0, 1), (1, i), (2, j)] := by
      simp [w, List.dropLast_cons_of_ne_nil,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil (0 : Fin 3) [])]
    have hval_dl : IsValidRLE [((0 : Fin 3), 1), ((1 : Fin 3), i), ((2 : Fin 3), j)] :=
      ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> omega,
       by simp [List.isChain_cons_cons]⟩
    rw [hdl, lowerBoundM4String, isInfix_expandRLE_ge_two_iff hval_dl hval_T (by simp)]
    refine ⟨3 * (i - 1), by simp [lowerBoundM4RLE]; omega,
      by simp [lowerBoundM4RLE],
      by simp [lowerBoundM4RLE],
      fun r hr hr' => ?_,
      by simp [lowerBoundM4RLE],
      ?_⟩
    · have hr1 : r = 1 := by simp at hr'; omega
      subst hr1
      have hdiv : (3 * (i - 1) + 1) / 3 = i - 1 := by omega
      have hmod : (3 * (i - 1) + 1) % 3 = 1 := by omega
      have hlt : i - 1 < (m - 1) / 3 := by omega
      simp [lowerBoundM4RLE, hdiv, hmod, hlt]; omega
    · have hdiv : (3 * (i - 1) + 2) / 3 = i - 1 := by omega
      have hmod : (3 * (i - 1) + 2) % 3 = 2 := by omega
      have hlt : i - 1 < (m - 1) / 3 := by omega
      simp [lowerBoundM4RLE, hdiv, hmod, hlt]; omega
  · -- w.tail = b^i c^j a occurs at idx = 3 * (p - j) + 1
    have htl : w.tail = expandRLE [(1, i), (2, j), (0, 1)] := by simp [w]
    have hval_tl : IsValidRLE [((1 : Fin 3), i), ((2 : Fin 3), j), ((0 : Fin 3), 1)] :=
      ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> omega,
       by simp [List.isChain_cons_cons]⟩
    rw [htl, lowerBoundM4String, isInfix_expandRLE_ge_two_iff hval_tl hval_T (by simp)]
    refine ⟨3 * (p - j) + 1, by simp [lowerBoundM4RLE]; omega, ?_,
      by simp [lowerBoundM4RLE],
      fun r hr hr' => ?_,
      by simp [lowerBoundM4RLE, Fin.ext_iff]; omega,
      by simp [lowerBoundM4RLE]; split_ifs <;> omega⟩
    · have hdiv : (3 * (p - j) + 1) / 3 = p - j := by omega
      have hmod : (3 * (p - j) + 1) % 3 = 1 := by omega
      have hlt : p - j < (m - 1) / 3 := by omega
      simp [lowerBoundM4RLE, hdiv, hmod, hlt]; omega
    · have hr1 : r = 1 := by simp at hr'; omega
      subst hr1
      have hdiv : (3 * (p - j) + 1 + 1) / 3 = p - j := by omega
      have hmod : (3 * (p - j) + 1 + 1) % 3 = 2 := by omega
      have hlt : p - j < (m - 1) / 3 := by omega
      simp [lowerBoundM4RLE, hdiv, hmod, hlt]; omega

/-- **Lemma 11** (`M4_lowerbound`, `main.tex:608-629`), exact constructive bound for every `m : ℕ`:
`lowerBoundM4String m` has `R(S) = m` and `|ℳ₄(S)| ≥ p(p - 1) / 2` where `p = (m - 1) / 3`. -/
theorem M4_lowerbound_exact (m : ℕ) :
    rleSize (lowerBoundM4String m) = m ∧
      ((m - 1) / 3) * ((m - 1) / 3 - 1) / 2 ≤ (M4 (lowerBoundM4String m)).card := by
  refine ⟨rleSize_lowerBoundM4String m, ?_⟩
  set p := (m - 1) / 3
  set P : Finset (ℕ × ℕ) := ((Finset.Icc 1 p) ×ˢ (Finset.Icc 1 p)).filter fun q => q.1 + q.2 ≤ p
  have hle : P.card ≤ (M4 (lowerBoundM4String m)).card := by
    refine Finset.card_le_card_of_injOn
      (fun q => expandRLE [((0 : Fin 3), 1), ((1 : Fin 3), q.1), ((2 : Fin 3), q.2),
        ((0 : Fin 3), 1)]) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe] at hq ⊢
      obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hmem
      exact abca_mem_M4_lowerBoundM4String (Finset.mem_Icc.mp hq1).1
        (Finset.mem_Icc.mp hq2).1 hsum
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_coe] at hq₁ hq₂
      have h1 : 1 ≤ q₁.1 ∧ 1 ≤ q₁.2 :=
        ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).1,
         (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).2).1⟩
      have h2 : 1 ≤ q₂.1 ∧ 1 ≤ q₂.2 :=
        ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1).1,
         (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).2).1⟩
      have hv1 : IsValidRLE [((0 : Fin 3), 1), ((1 : Fin 3), q₁.1), ((2 : Fin 3), q₁.2),
          ((0 : Fin 3), 1)] :=
        ⟨by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      have hv2 : IsValidRLE [((0 : Fin 3), 1), ((1 : Fin 3), q₂.1), ((2 : Fin 3), q₂.2),
          ((0 : Fin 3), 1)] :=
        ⟨by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      have hr := congrArg rle heq
      rw [rle_expandRLE hv1, rle_expandRLE hv2] at hr
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hr
      exact Prod.ext hr.1 hr.2
  have hcard : P.card = p * (p - 1) / 2 := by
    have haux : ∀ n : ℕ,
        (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun q => q.1 + q.2 ≤ n).card =
          n * (n - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        set A := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun q => q.1 + q.2 ≤ n
        set B := (Finset.Icc 1 n).image fun i => (i, n + 1 - i)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro q hA hB
          have hleA := (Finset.mem_filter.mp hA).2
          rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
          have := (Finset.mem_Icc.mp hi).2
          omega
        have hunion :
            (((Finset.Icc 1 (n + 1)) ×ˢ (Finset.Icc 1 (n + 1))).filter
              fun q => q.1 + q.2 ≤ n + 1) = A ∪ B := by
          ext q
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hsum⟩
            by_cases heq : q.1 + q.2 = n + 1
            · right; refine ⟨q.1, ⟨h1, by omega⟩, Prod.ext rfl (by omega)⟩
            · left; exact ⟨⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩, by omega⟩
          · rintro (⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hsum⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
            · exact ⟨⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩, by omega⟩
            · exact ⟨⟨⟨hi1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
        have hBcard : B.card = n := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hBcard]
        have h2 : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k - 1), by ring⟩
          · exact ⟨(2 * k + 1) * k, by simp; ring⟩
        have hstep : (n + 1) * n = n * (n - 1) + 2 * n := by
          cases n with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; ring
        rw [Nat.add_sub_cancel, hstep, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    exact haux p
  omega

/-- **Lemma 11** (`M4_lowerbound`, `main.tex:608-612`): asymptotic `Ω(m²)` lower bound for all
sufficiently large `m`: for all `m ≥ 10`, there exists a ternary string `S` with `R(S) = m` and
`m² ≤ 64 * |ℳ₄(S)|`. -/
theorem M4_lowerbound {m : ℕ} (hm : 10 ≤ m) :
    ∃ S : List (Fin 3), rleSize S = m ∧ m ^ 2 ≤ 64 * (M4 S).card := by
  refine ⟨lowerBoundM4String m, rleSize_lowerBoundM4String m, ?_⟩
  have h := (M4_lowerbound_exact m).2
  set p := (m - 1) / 3
  have hp3 : 3 ≤ p := by omega
  have hm_le : m ≤ 3 * p + 3 := by omega
  have h2 : 2 ∣ p * (p - 1) := by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (p - 1), by rw [hk]; ring⟩
    · exact ⟨p * k, by rw [hk]; simp; ring⟩
  have hmul : p * (p - 1) ≤ 2 * (M4 (lowerBoundM4String m)).card := by omega
  have hsq : m ^ 2 ≤ 32 * (p * (p - 1)) := by
    have h1 : m ≤ 4 * p := by omega
    have h2' : p ≤ 2 * (p - 1) := by omega
    calc m ^ 2
        ≤ (4 * p) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 16 * (p * p) := by ring
      _ ≤ 16 * (p * (2 * (p - 1))) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left p h2')
      _ = 32 * (p * (p - 1)) := by ring
  omega

end Lemma11

/-! ### Lemma 12 (`M5_lowerbound`, `main.tex:631-644`) -/

section Lemma12

/-- RLE of the ternary string of RLE size `m` achieving `|ℳ₅| ∈ Ω(m)` (`main.tex:636`), encoding
`a = 0, b = 1, c = 2`. -/
def lowerBoundM5RLE (m : ℕ) : List (Fin 3 × ℕ) :=
  let p := (m - 1) / 3
  (List.range m).map fun t =>
    (⟨t % 3, Nat.mod_lt t (by decide)⟩,
     if t / 3 < p then
       if t % 3 = 0 then 1 else t / 3 + 1
     else 1)

/-- The ternary string of RLE size `m` for Lemma 12 (`main.tex:636`). -/
def lowerBoundM5String (m : ℕ) : List (Fin 3) :=
  expandRLE (lowerBoundM5RLE m)

private theorem isValidRLE_lowerBoundM5RLE (m : ℕ) : IsValidRLE (lowerBoundM5RLE m) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · simp only [lowerBoundM5RLE, List.mem_map, List.mem_range] at hq
    obtain ⟨t, -, rfl⟩ := hq
    dsimp only
    split_ifs <;> omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [lowerBoundM5RLE, List.length_map, List.length_range] at hi
    simp only [lowerBoundM5RLE, List.getElem_map, List.getElem_range, ne_eq, Fin.ext_iff]
    omega

/-- `R(lowerBoundM5String m) = m` for every `m : ℕ`. -/
theorem rleSize_lowerBoundM5String (m : ℕ) : rleSize (lowerBoundM5String m) = m := by
  rw [rleSize_eq_length_rle, lowerBoundM5String, rle_expandRLE (isValidRLE_lowerBoundM5RLE m)]
  simp [lowerBoundM5RLE]

private theorem famA_mem_M5_lowerBoundM5String {m k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k + 1 ≤ (m - 1) / 3) :
    expandRLE [((1 : Fin 3), k + 1), ((2 : Fin 3), k), ((0 : Fin 3), 1)] ∈
      M5 (lowerBoundM5String m) := by
  set p := (m - 1) / 3 with hp_def
  set w := expandRLE [((1 : Fin 3), k + 1), ((2 : Fin 3), k), ((0 : Fin 3), 1)]
  have hval_w : IsValidRLE [((1 : Fin 3), k + 1), ((2 : Fin 3), k), ((0 : Fin 3), 1)] :=
    ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> omega,
     by simp [List.isChain_cons_cons]⟩
  have hval_T := isValidRLE_lowerBoundM5RLE m
  have hrw : rle w = [(1, k + 1), (2, k), (0, 1)] := rle_expandRLE hval_w
  rw [mem_M5_iff, isType5_iff]
  refine ⟨?_, by simp [rleSize_eq_length_rle, hrw], by simp [w]; omega, fun hbr => ?_⟩
  · rw [isMAW_iff_dropLast_tail]
    refine ⟨by simp [w], ?_, ?_, ?_⟩
    · -- w does not occur in S
      rw [lowerBoundM5String, isInfix_expandRLE_ge_two_iff hval_w hval_T (by simp)]
      rintro ⟨idx, hlen, hkle, h0, hmid, -, -⟩
      simp only [lowerBoundM5RLE, List.length_map, List.length_range, List.length_cons,
        List.length_nil] at hlen
      have hm1 := hmid 1 (le_refl 1) (by simp)
      simp only [lowerBoundM5RLE, List.getElem_map, List.getElem_range, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.ext_iff, Prod.mk.injEq] at hkle h0 hm1
      have hmod1 : idx % 3 = 1 := h0
      have hr_lt : idx / 3 < (m - 1) / 3 := by omega
      have hdiv1 : (idx + 1) / 3 = idx / 3 := by omega
      have hmod2 : (idx + 1) % 3 = 2 := by omega
      have hk_eq : idx / 3 + 1 = k := by simpa [hdiv1, hmod2, hr_lt] using hm1.2
      have hle' : k + 1 ≤ idx / 3 + 1 := by simpa [hmod1, hr_lt] using hkle
      omega
    · -- w.dropLast = b^(k+1) c^k occurs at idx = 3 * k + 1
      have hdl : w.dropLast = expandRLE [(1, k + 1), (2, k)] := by
        simp [w, List.dropLast_append_of_ne_nil (List.cons_ne_nil (0 : Fin 3) [])]
      have hval_dl : IsValidRLE [((1 : Fin 3), k + 1), ((2 : Fin 3), k)] :=
        ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      rw [hdl, lowerBoundM5String, isInfix_expandRLE_ge_two_iff hval_dl hval_T (by simp)]
      have hdiv1 : (3 * k + 1) / 3 = k := by omega
      have hmod1 : (3 * k + 1) % 3 = 1 := by omega
      have hdiv2 : (3 * k + 2) / 3 = k := by omega
      have hmod2 : (3 * k + 2) % 3 = 2 := by omega
      have hlt : k < (m - 1) / 3 := by omega
      refine ⟨3 * k + 1, by simp [lowerBoundM5RLE]; omega,
        by simp [lowerBoundM5RLE, hdiv1, hmod1, hlt],
        by simp [lowerBoundM5RLE, hmod1],
        fun r hr hr' => by simp at hr'; omega,
        by simp [lowerBoundM5RLE, hmod2],
        by simp [lowerBoundM5RLE, hdiv2, hmod2, hlt]⟩
    · -- w.tail = b^k c^k a occurs at idx = 3 * (k - 1) + 1
      have htl : w.tail = expandRLE [(1, k), (2, k), (0, 1)] := by
        simp [w, List.replicate_succ]
      have hval_tl : IsValidRLE [((1 : Fin 3), k), ((2 : Fin 3), k), ((0 : Fin 3), 1)] :=
        ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      rw [htl, lowerBoundM5String, isInfix_expandRLE_ge_two_iff hval_tl hval_T (by simp)]
      have hdiv1 : (3 * (k - 1) + 1) / 3 = k - 1 := by omega
      have hmod1 : (3 * (k - 1) + 1) % 3 = 1 := by omega
      have hdiv2 : (3 * (k - 1) + 1 + 1) / 3 = k - 1 := by omega
      have hmod2 : (3 * (k - 1) + 1 + 1) % 3 = 2 := by omega
      have hmod3 : (3 * (k - 1) + 1 + 2) % 3 = 0 := by omega
      have hlt : k - 1 < (m - 1) / 3 := by omega
      refine ⟨3 * (k - 1) + 1, by simp [lowerBoundM5RLE]; omega,
        by simp [lowerBoundM5RLE, hdiv1, hmod1, hlt]; omega,
        by simp [lowerBoundM5RLE, hmod1],
        fun r hr hr' => ?_,
        by simp [lowerBoundM5RLE, hmod3],
        by simp [lowerBoundM5RLE]; split_ifs <;> omega⟩
      have hr1 : r = 1 := by simp at hr'; omega
      subst hr1
      simp [lowerBoundM5RLE, hdiv2, hmod2, hlt]; omega
  · have hf := (isBridge_iff_rle.mp hbr).2.1
    simp [hrw] at hf; omega

private theorem famB_mem_M5_lowerBoundM5String {m k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k + 1 ≤ (m - 1) / 3) :
    expandRLE [((0 : Fin 3), 1), ((1 : Fin 3), k), ((2 : Fin 3), k + 1)] ∈
      M5 (lowerBoundM5String m) := by
  set p := (m - 1) / 3 with hp_def
  set w := expandRLE [((0 : Fin 3), 1), ((1 : Fin 3), k), ((2 : Fin 3), k + 1)]
  have hval_w : IsValidRLE [((0 : Fin 3), 1), ((1 : Fin 3), k), ((2 : Fin 3), k + 1)] :=
    ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> omega,
     by simp [List.isChain_cons_cons]⟩
  have hval_T := isValidRLE_lowerBoundM5RLE m
  have hrw : rle w = [(0, 1), (1, k), (2, k + 1)] := rle_expandRLE hval_w
  rw [mem_M5_iff, isType5_iff]
  refine ⟨?_, by simp [rleSize_eq_length_rle, hrw], by simp [w]; omega, fun hbr => ?_⟩
  · rw [isMAW_iff_dropLast_tail]
    refine ⟨by simp [w], ?_, ?_, ?_⟩
    · -- w does not occur in S
      rw [lowerBoundM5String, isInfix_expandRLE_ge_two_iff hval_w hval_T (by simp)]
      rintro ⟨idx, hlen, -, h0, hmid, -, hlast_le⟩
      simp only [lowerBoundM5RLE, List.length_map, List.length_range, List.length_cons,
        List.length_nil] at hlen
      have hm1 := hmid 1 (le_refl 1) (by simp)
      simp only [lowerBoundM5RLE, List.getElem_map, List.getElem_range, List.getElem_cons_zero,
        List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.ext_iff,
        Prod.mk.injEq] at h0 hm1 hlast_le
      have hmod0 : idx % 3 = 0 := h0
      have hdiv1 : (idx + 1) / 3 = idx / 3 := by omega
      have hmod1 : (idx + 1) % 3 = 1 := by omega
      have hdiv2 : (idx + 2) / 3 = idx / 3 := by omega
      have hmod2 : (idx + 2) % 3 = 2 := by omega
      by_cases hlt : idx / 3 < (m - 1) / 3
      · have hk_eq : idx / 3 + 1 = k := by simpa [hdiv1, hmod1, hlt] using hm1.2
        have hle' : k + 1 ≤ idx / 3 + 1 := by simpa [hdiv2, hmod2, hlt] using hlast_le
        omega
      · have hle' : k + 1 ≤ 1 := by simpa [hdiv2, hmod2, hlt] using hlast_le
        omega
    · -- w.dropLast = a b^k c^k occurs at idx = 3 * (k - 1)
      have hdl : w.dropLast = expandRLE [(0, 1), (1, k), (2, k)] := by
        simp [w, List.dropLast_cons_of_ne_nil, List.replicate_succ',
          List.dropLast_append_of_ne_nil (List.cons_ne_nil (2 : Fin 3) [])]
      have hval_dl : IsValidRLE [((0 : Fin 3), 1), ((1 : Fin 3), k), ((2 : Fin 3), k)] :=
        ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      rw [hdl, lowerBoundM5String, isInfix_expandRLE_ge_two_iff hval_dl hval_T (by simp)]
      have hdiv1 : (3 * (k - 1) + 1) / 3 = k - 1 := by omega
      have hmod1 : (3 * (k - 1) + 1) % 3 = 1 := by omega
      have hdiv2 : (3 * (k - 1) + 2) / 3 = k - 1 := by omega
      have hmod2 : (3 * (k - 1) + 2) % 3 = 2 := by omega
      have hlt : k - 1 < (m - 1) / 3 := by omega
      refine ⟨3 * (k - 1), by simp [lowerBoundM5RLE]; omega,
        by simp [lowerBoundM5RLE],
        by simp [lowerBoundM5RLE],
        fun r hr hr' => ?_,
        by simp [lowerBoundM5RLE, hmod2],
        by simp [lowerBoundM5RLE, hdiv2, hmod2, hlt]; omega⟩
      have hr1 : r = 1 := by simp at hr'; omega
      subst hr1
      simp [lowerBoundM5RLE, hdiv1, hmod1, hlt]; omega
    · -- w.tail = b^k c^(k+1) occurs at idx = 3 * k + 1
      have htl : w.tail = expandRLE [(1, k), (2, k + 1)] := by simp [w]
      have hval_tl : IsValidRLE [((1 : Fin 3), k), ((2 : Fin 3), k + 1)] :=
        ⟨by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      rw [htl, lowerBoundM5String, isInfix_expandRLE_ge_two_iff hval_tl hval_T (by simp)]
      have hdiv1 : (3 * k + 1) / 3 = k := by omega
      have hmod1 : (3 * k + 1) % 3 = 1 := by omega
      have hdiv2 : (3 * k + 2) / 3 = k := by omega
      have hmod2 : (3 * k + 2) % 3 = 2 := by omega
      have hlt : k < (m - 1) / 3 := by omega
      refine ⟨3 * k + 1, by simp [lowerBoundM5RLE]; omega,
        by simp [lowerBoundM5RLE, hdiv1, hmod1, hlt],
        by simp [lowerBoundM5RLE, hmod1],
        fun r hr hr' => by simp at hr'; omega,
        by simp [lowerBoundM5RLE, hmod2],
        by simp [lowerBoundM5RLE, hdiv2, hmod2, hlt]⟩
  · have hl := (isBridge_iff_rle.mp hbr).2.2
    simp [hrw] at hl; omega

/-- **Lemma 12** (`M5_lowerbound`, `main.tex:631-644`), exact constructive bound for every `m : ℕ`:
`lowerBoundM5String m` has `R(S) = m` and `|ℳ₅(S)| ≥ 2((m - 1) / 3 - 1)`. -/
theorem M5_lowerbound_exact (m : ℕ) :
    rleSize (lowerBoundM5String m) = m ∧
      2 * ((m - 1) / 3 - 1) ≤ (M5 (lowerBoundM5String m)).card := by
  refine ⟨rleSize_lowerBoundM5String m, ?_⟩
  set p := (m - 1) / 3
  set fA : ℕ → List (Fin 3) :=
    fun k => expandRLE [((1 : Fin 3), k + 1), ((2 : Fin 3), k), ((0 : Fin 3), 1)]
  set fB : ℕ → List (Fin 3) :=
    fun k => expandRLE [((0 : Fin 3), 1), ((1 : Fin 3), k), ((2 : Fin 3), k + 1)]
  set A := (Finset.Icc 1 (p - 1)).image fA
  set B := (Finset.Icc 1 (p - 1)).image fB
  have hsubA : A ⊆ M5 (lowerBoundM5String m) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    exact famA_mem_M5_lowerBoundM5String hk1 (by omega)
  have hsubB : B ⊆ M5 (lowerBoundM5String m) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    exact famB_mem_M5_lowerBoundM5String hk1 (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hA hB
    rcases Finset.mem_image.mp hA with ⟨k₁, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨k₂, -, heq⟩
    have h0 := congrArg (fun l => l[0]?) heq
    simp [fA, fB, List.replicate_succ] at h0
  have hcardA : A.card = p - 1 := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
      have := congrArg List.length h
      simp only [fA, length_expandRLE, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at this
      omega), Nat.card_Icc]
    omega
  have hcardB : B.card = p - 1 := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
      have := congrArg List.length h
      simp only [fB, length_expandRLE, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at this
      omega), Nat.card_Icc]
    omega
  have hle : (A ∪ B).card ≤ (M5 (lowerBoundM5String m)).card :=
    Finset.card_le_card (Finset.union_subset hsubA hsubB)
  rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB] at hle
  omega

/-- **Lemma 12** (`M5_lowerbound`, `main.tex:631-633`): asymptotic `Ω(m)` lower bound for all
`m ≥ 7`: there exists a ternary string `S` with `R(S) = m` and `m ≤ 6 * |ℳ₅(S)|`. -/
theorem M5_lowerbound {m : ℕ} (hm : 7 ≤ m) :
    ∃ S : List (Fin 3), rleSize S = m ∧ m ≤ 6 * (M5 S).card := by
  refine ⟨lowerBoundM5String m, rleSize_lowerBoundM5String m, ?_⟩
  have h := (M5_lowerbound_exact m).2
  omega

end Lemma12

end Papers.arxiv_2202_13591
