module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.Combinatorics
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refutation of the Single-Pass $O(d + q)$ Working-Space Sub-Claim (`arXiv:2206.10383`)

In Theorem 1(a) (`main.tex:127`) and Appendix A (`main.tex:436-443`) of *The Complexity of the
Co-Occurrence Problem* (`arXiv:2206.10383`), the authors claim that their single-pass
preprocessing algorithm uses $O(d + q)$ working space in addition to the input string $S$.

This module proves unconditionally under standard Lean axioms that **no** deterministic or
Las Vegas (zero-error randomized) single-pass preprocessing algorithm can compute a valid
`lmco` or `co` data structure using $o(\sqrt{n})$ bits of working space, even when $q = 2$ and
$d = 5$ are fixed constants:

* For every $M \ge 5$, we construct $2^{M - 2}$ strings $S(x, x) = S_1(x) \cdot S_2(x)$ of fixed
  length $n = 8 M (M - 2)$ over $Q = \{A, B\}$ ($q = 2$) such that $\delta_{S(x, x)}$ telescopes
  completely to $d_{S(x, x), Q} = 5$ (`spFullString_paramD`).
* For any distinct $x \ne y$, the cross-string $S(y, x) = S_1(y) \cdot S_2(x)$ disagrees with
  $S(x, x)$ on both `lmco` and `co` (`spCross_lmco_ne`, `spCross_co_ne`).
* Consequently, any deterministic single-pass algorithm requires at least $M - 2$ bits of working
  space at the midpoint on some $d = 5, q = 2$ input (`det_singlePass_space_lower_bound`), and
  any Las Vegas zero-error single-pass algorithm requires expected peak working space at least
  $(M - 4) / 2$ bits (`lasVegas_singlePass_space_lower_bound`), refuting any
  $O((d + q) \log n)$-bit single-pass bound (`refute_singlePass_O_d_plus_q_space`).

The sharp repair (`singlePass_preprocessing_sharp` in `Preprocessing.lean`) retains $O(d)$ final
data-structure space, $O(\log\log n)$ query time, and $O(n)$ expected preprocessing time with
$O(d_{\mathrm{cand}} + q) \subseteq O(\sqrt{nq})$ single-pass working space.
-/

public section

namespace Papers.arxiv_2206_10383

open Finset

/-! ## Telescoping Block Gadget Construction -/

/-- Three-character alphabet `{A, B, pad}` for the single-pass working-space lower bound. -/
inductive SpAlpha
  | A | B | pad
  deriving DecidableEq

/-- Query set `Q = {A, B}` (`|Q| = 2`). -/
def spQ : Finset SpAlpha := {.A, .B}

theorem spQ_card : spQ.card = 2 := by decide

/-- Block `R(e) = A B pad^{e-2} A pad^{4M - e - 1}` of length `L = 4M` (`3 ≤ e ≤ 2M - 2`). -/
def spBlock (M e : ℕ) : List SpAlpha :=
  [.A, .B] ++ List.replicate (e - 2) .pad ++ [.A] ++ List.replicate (4 * M - e - 1) .pad

theorem spBlock_length {M e : ℕ} (he1 : 3 ≤ e) (he2 : e ≤ 2 * M - 2) :
    (spBlock M e).length = 4 * M := by
  simp only [spBlock, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- Character lookup inside a single block `spBlock M e` at 1-indexed position `t ∈ [1, 4M]`. -/
theorem charAt_spBlock {M e t : ℕ} (he1 : 3 ≤ e)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 4 * M) :
    charAt (spBlock M e) t =
      if t = 1 then some .A
      else if t = 2 then some .B
      else if t = e + 1 then some .A
      else some .pad := by
  simp only [spBlock]
  rw [charAt_append, charAt_append, charAt_append]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  by_cases ht_1 : t = 1
  · subst ht_1
    have h1 : 1 ≤ 0 + 1 + 1 + (e - 2) + (0 + 1) := by omega
    have h2 : 1 ≤ 0 + 1 + 1 + (e - 2) := by omega
    have h3 : 1 ≤ 0 + 1 + 1 := by omega
    simp [h1, h2, h3]
  · by_cases ht_2 : t = 2
    · subst ht_2
      have h1 : 2 ≤ 0 + 1 + 1 + (e - 2) + (0 + 1) := by omega
      have h2 : 2 ≤ 0 + 1 + 1 + (e - 2) := by omega
      simp [h1, h2]
    · by_cases ht_e : t ≤ e
      · have hle1 : t ≤ 0 + 1 + 1 + (e - 2) + (0 + 1) := by omega
        have hle2 : t ≤ 0 + 1 + 1 + (e - 2) := by omega
        have hgt2 : ¬ t ≤ 0 + 1 + 1 := by omega
        have hne_e1 : t ≠ e + 1 := by omega
        simp only [hle1, hle2, hgt2, ht_1, ht_2, hne_e1, ↓reduceIte]
        cases hk : t - (0 + 1 + 1) with
        | zero => omega
        | succ m =>
          rw [charAt_succ, List.getElem?_replicate]
          have hm : m < e - 2 := by omega
          simp [hm]
      · by_cases ht_e1 : t = e + 1
        · subst ht_e1
          have hle1 : e + 1 ≤ 0 + 1 + 1 + (e - 2) + (0 + 1) := by omega
          have hgt2 : ¬ e + 1 ≤ 0 + 1 + 1 + (e - 2) := by omega
          have hsub : e + 1 - (0 + 1 + 1 + (e - 2)) = 1 := by omega
          simp [hle1, hgt2, ht_2, hsub]
        · have hgt1 : ¬ t ≤ 0 + 1 + 1 + (e - 2) + (0 + 1) := by omega
          simp only [hgt1, ht_1, ht_2, ht_e1, ↓reduceIte]
          cases hk : t - (0 + 1 + 1 + (e - 2) + (0 + 1)) with
          | zero => omega
          | succ m =>
            rw [charAt_succ, List.getElem?_replicate]
            have hm : m < 4 * M - e - 1 := by omega
            simp [hm]

/-- Concatenation of blocks `R(e_0) ⋯ R(e_{k-1})` for a list of parameters `es`. -/
def spConcat (M : ℕ) (es : List ℕ) : List SpAlpha :=
  (es.map (spBlock M)).flatten

theorem spConcat_append (M : ℕ) (es₁ es₂ : List ℕ) :
    spConcat M (es₁ ++ es₂) = spConcat M es₁ ++ spConcat M es₂ := by
  simp [spConcat, List.map_append, List.flatten_append]

theorem spConcat_length {M : ℕ} {es : List ℕ}
    (hes : ∀ e ∈ es, 3 ≤ e ∧ e ≤ 2 * M - 2) :
    (spConcat M es).length = es.length * (4 * M) := by
  induction es with
  | nil => simp [spConcat]
  | cons e rest ih =>
    have he := hes e List.mem_cons_self
    have hrest := ih (fun x hx => hes x (List.mem_cons_of_mem e hx))
    simp only [spConcat, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [spBlock_length he.1 he.2]
    change 4 * M + (spConcat M rest).length = (rest.length + 1) * (4 * M)
    rw [hrest]
    ring

/-- Character lookup inside `spConcat M es` at 1-indexed position `t = j * (4M) + r`
(`j < es.length`, `1 ≤ r ≤ 4M`). -/
theorem charAt_spConcat {M : ℕ} {es : List ℕ}
    (hes : ∀ e ∈ es, 3 ≤ e ∧ e ≤ 2 * M - 2)
    {j r : ℕ} (hj : j < es.length) (hr1 : 1 ≤ r) (hr2 : r ≤ 4 * M) :
    charAt (spConcat M es) (j * (4 * M) + r) = charAt (spBlock M (es[j]'hj)) r := by
  induction es generalizing j with
  | nil => cases hj
  | cons e rest ih =>
    have he := hes e List.mem_cons_self
    have hrest : ∀ x ∈ rest, 3 ≤ x ∧ x ≤ 2 * M - 2 :=
      fun x hx => hes x (List.mem_cons_of_mem e hx)
    simp only [spConcat, List.map_cons, List.flatten_cons]
    rw [charAt_append, spBlock_length he.1 he.2]
    cases j with
    | zero =>
      simp only [zero_mul, zero_add, hr2, ↓reduceIte, List.getElem_cons_zero]
    | succ j' =>
      have hgt : ¬ (j' + 1) * (4 * M) + r ≤ 4 * M := by nlinarith
      have hsub : (j' + 1) * (4 * M) + r - 4 * M = j' * (4 * M) + r := by
        have : (j' + 1) * (4 * M) = j' * (4 * M) + 4 * M := by ring
        omega
      simp only [hgt, ↓reduceIte, hsub, List.getElem_cons_succ]
      exact ih hrest (Nat.lt_of_succ_lt_succ hj)

/-- Complete characterization of `.A` and `.B` positions in `spConcat M es`. -/
private theorem spConcat_charAt_decompose {M : ℕ} {es : List ℕ}
    (hM : 5 ≤ M) (hes : ∀ e ∈ es, 3 ≤ e ∧ e ≤ 2 * M - 2)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ (spConcat M es).length) :
    let j := (t - 1) / (4 * M)
    let r := (t - 1) % (4 * M) + 1
    ∃ hj : j < es.length,
      t = j * (4 * M) + r ∧ 1 ≤ r ∧ r ≤ 4 * M ∧
      charAt (spConcat M es) t =
        if r = 1 then some .A
        else if r = 2 then some .B
        else if r = es[j]'hj + 1 then some .A
        else some .pad := by
  have hlen := spConcat_length hes
  have h4M : 0 < 4 * M := by omega
  let j := (t - 1) / (4 * M)
  let r := (t - 1) % (4 * M) + 1
  have hj : j < es.length := by
    rw [Nat.div_lt_iff_lt_mul h4M]
    omega
  have ht_eq : t = j * (4 * M) + r := by
    have hdm : (4 * M) * j + (t - 1) % (4 * M) = t - 1 := Nat.div_add_mod (t - 1) (4 * M)
    have hmul : (4 * M) * j = j * (4 * M) := Nat.mul_comm _ _
    dsimp only [r]
    omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 4 * M := by
    have := Nat.mod_lt (t - 1) h4M
    omega
  refine ⟨hj, ht_eq, hr1, hr2, ?_⟩
  conv_lhs => rw [ht_eq]
  rw [charAt_spConcat hes hj hr1 hr2]
  have he := hes (es[j]'hj) (List.getElem_mem hj)
  exact charAt_spBlock he.1 hr1 hr2

/-- Exact characterization of minimal co-occurrences of `spQ` in `spConcat M es`: they are
precisely the `2 * es.length` intra-block intervals `[o_j + 1, o_j + 2]` and
`[o_j + 2, o_j + es[j] + 1]`. -/
theorem isMinimal_spConcat_iff {M : ℕ} {es : List ℕ}
    (hM : 5 ≤ M) (hes : ∀ e ∈ es, 3 ≤ e ∧ e ≤ 2 * M - 2) (a b : ℕ) :
    IsMinimal (spConcat M es) spQ a b ↔
      ∃ (j : ℕ) (hj : j < es.length),
        (a = j * (4 * M) + 1 ∧ b = j * (4 * M) + 2) ∨
        (a = j * (4 * M) + 2 ∧ b = j * (4 * M) + es[j]'hj + 1) := by
  have hlen := spConcat_length hes
  have hQne : spQ.Nonempty := ⟨.A, by simp [spQ]⟩
  have hA : SpAlpha.A ∈ spQ := by simp [spQ]
  have hB : SpAlpha.B ∈ spQ := by simp [spQ]
  constructor
  · intro hmin
    have hco := hmin.isCoOccurrence
    have ha1 := hco.one_le_left
    have hab := hco.left_le_right
    have hb_len := hco.right_le_length
    have hlt := hco.lt_of_two_le_card (by rw [spQ_card])
    -- Left and right endpoints are distinct characters in `{A, B}`, with neither repeating inside.
    obtain ⟨ca, hcaQ, hca_at, hca_uniq⟩ := hmin.isLeftMinimal.left_char_mem_and_unique hQne
    obtain ⟨cb, hcbQ, hcb_at, hcb_uniq⟩ := hmin.right_char_mem_and_unique hQne
    obtain ⟨ja, hja_eq, hra1, hra2, hchar_a⟩ :=
      spConcat_charAt_decompose hM hes ha1 (le_trans hab hb_len)
    obtain ⟨jb, hjb_eq, hrb1, hrb2, hchar_b⟩ :=
      spConcat_charAt_decompose hM hes (by omega) hb_len
    set ja_idx := (a - 1) / (4 * M)
    set ra := (a - 1) % (4 * M) + 1
    set jb_idx := (b - 1) / (4 * M)
    set rb := (b - 1) % (4 * M) + 1
    have hea := hes (es[ja_idx]'ja) (List.getElem_mem ja)
    have heb := hes (es[jb_idx]'jb) (List.getElem_mem jb)
    -- `ca` and `cb` are `.A` or `.B`, and cannot be equal (otherwise unique-char fails).
    have hca_ne_cb : ca ≠ cb := by
      intro heq; subst heq
      exact hca_uniq b (by omega) le_rfl hcb_at
    -- Case 1: `ca = .A`, `cb = .B`.
    -- Case 2: `ca = .B`, `cb = .A`.
    have hcases : (ca = .A ∧ cb = .B) ∨ (ca = .B ∧ cb = .A) := by
      simp only [spQ, mem_insert, mem_singleton] at hcaQ hcbQ
      rcases hcaQ with rfl | rfl <;> rcases hcbQ with rfl | rfl
      · exact absurd rfl hca_ne_cb
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hca_ne_cb
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `charAt a = some .A`, `charAt b = some .B`.
      -- From `hchar_b` and `hcb_at`, `rb = 2`.
      have hrb_eq : rb = 2 := by
        rw [hcb_at] at hchar_b
        split_ifs at hchar_b <;> simp at hchar_b
        assumption
      have hj_eq : ja_idx = jb_idx := by
        by_contra hne
        have hle : ja_idx ≤ jb_idx := by
          by_contra hgt
          have hstep : (jb_idx + 1) * (4 * M) ≤ ja_idx * (4 * M) :=
            Nat.mul_le_mul_right (4 * M) (by omega)
          have hstep' : (jb_idx + 1) * (4 * M) = jb_idx * (4 * M) + 4 * M := by ring
          omega
        have hlt_j : ja_idx < jb_idx := by omega
        have hA_mid : charAt (spConcat M es) (jb_idx * (4 * M) + 1) = some .A := by
          rw [charAt_spConcat hes jb (by omega) (by omega),
            charAt_spBlock heb.1 (by omega) (by omega)]
          simp
        have ha_lt_mid : a + 1 ≤ jb_idx * (4 * M) + 1 := by
          have hstep : (ja_idx + 1) * (4 * M) ≤ jb_idx * (4 * M) :=
            Nat.mul_le_mul_right (4 * M) (by omega)
          have hstep' : (ja_idx + 1) * (4 * M) = ja_idx * (4 * M) + 4 * M := by ring
          omega
        have hmid_le_b : jb_idx * (4 * M) + 1 ≤ b := by omega
        exact hca_uniq (jb_idx * (4 * M) + 1) ha_lt_mid hmid_le_b hA_mid
      have hra_eq : ra = 1 := by rw [hj_eq] at hja_eq; omega
      exact ⟨jb_idx, jb, Or.inl ⟨by rw [hja_eq, hj_eq, hra_eq], by rw [hjb_eq, hrb_eq]⟩⟩
    · have hra_eq : ra = 2 := by
        rw [hca_at] at hchar_a
        split_ifs at hchar_a <;> simp at hchar_a
        assumption
      have hA_end : charAt (spConcat M es) (ja_idx * (4 * M) + (es[ja_idx]'ja + 1)) = some .A := by
        rw [charAt_spConcat hes ja (by omega) (by omega),
          charAt_spBlock hea.1 (by omega) (by omega)]
        have h1 : es[ja_idx]'ja + 1 ≠ 1 := by omega
        have h2 : es[ja_idx]'ja + 1 ≠ 2 := by omega
        simp only [h1, h2, ↓reduceIte]
      have hb_le_tA : b ≤ ja_idx * (4 * M) + (es[ja_idx]'ja + 1) := by
        by_contra hgt
        exact hcb_uniq (ja_idx * (4 * M) + (es[ja_idx]'ja + 1)) (by omega) (by omega) hA_end
      have hj_eq : jb_idx = ja_idx := by
        by_contra hne
        have hge : ja_idx ≤ jb_idx := by
          by_contra hlt'
          have hstep : (jb_idx + 1) * (4 * M) ≤ ja_idx * (4 * M) :=
            Nat.mul_le_mul_right (4 * M) (by omega)
          have hstep' : (jb_idx + 1) * (4 * M) = jb_idx * (4 * M) + 4 * M := by ring
          omega
        have hstep : (ja_idx + 1) * (4 * M) ≤ jb_idx * (4 * M) :=
          Nat.mul_le_mul_right (4 * M) (by omega)
        have hstep' : (ja_idx + 1) * (4 * M) = ja_idx * (4 * M) + 4 * M := by ring
        omega
      have hrb_eq : rb = es[ja_idx]'ja + 1 := by
        rw [hcb_at] at hchar_b
        have hrb_gt2 : 2 < rb := by rw [hj_eq] at hjb_eq; omega
        have hrb_ne1 : rb ≠ 1 := by omega
        have hrb_ne2 : rb ≠ 2 := by omega
        simp only [hrb_ne1, hrb_ne2, ↓reduceIte] at hchar_b
        split_ifs at hchar_b with h
        · have hidx : (b - 1) / (4 * M) = ja_idx := hj_eq
          exact h.trans (by simp [hidx])
        · simp at hchar_b
      refine ⟨ja_idx, ja, Or.inr ⟨by rw [hja_eq, hra_eq], ?_⟩⟩
      rw [hjb_eq, hj_eq, hrb_eq]
      omega
  · -- Converse: both intra-block interval types are minimal co-occurrences.
    rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have he := hes (es[j]'hj) (List.getElem_mem hj)
      have hchar1 : charAt (spConcat M es) (j * (4 * M) + 1) = some .A := by
        rw [charAt_spConcat hes hj (by omega) (by omega),
          charAt_spBlock he.1 (by omega) (by omega)]; simp
      have hchar2 : charAt (spConcat M es) (j * (4 * M) + 2) = some .B := by
        rw [charAt_spConcat hes hj (by omega) (by omega),
          charAt_spBlock he.1 (by omega) (by omega)]; simp
      rw [isMinimal_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [isCoOccurrence_iff]
        refine ⟨by omega, by omega, by
          rw [hlen]
          have hstep : (j + 1) * (4 * M) ≤ es.length * (4 * M) := Nat.mul_le_mul_right (4 * M) hj
          have : (j + 1) * (4 * M) = j * (4 * M) + 4 * M := by ring
          omega, fun c hc => ?_⟩
        simp only [spQ, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨j * (4 * M) + 1, le_rfl, by omega, hchar1⟩
        · exact ⟨j * (4 * M) + 2, by omega, le_rfl, hchar2⟩
      · intro hco
        have := hco.lt_of_two_le_card (by rw [spQ_card])
        omega
      · intro hco
        have := hco.lt_of_two_le_card (by rw [spQ_card])
        omega
    · have he := hes (es[j]'hj) (List.getElem_mem hj)
      have hchar2 : charAt (spConcat M es) (j * (4 * M) + 2) = some .B := by
        rw [charAt_spConcat hes hj (by omega) (by omega),
          charAt_spBlock he.1 (by omega) (by omega)]; simp
      have hcharE : charAt (spConcat M es) (j * (4 * M) + (es[j]'hj + 1)) = some .A := by
        rw [charAt_spConcat hes hj (by omega) (by omega),
          charAt_spBlock he.1 (by omega) (by omega)]
        have h1 : es[j]'hj + 1 ≠ 1 := by omega
        have h2 : es[j]'hj + 1 ≠ 2 := by omega
        simp only [h1, h2, ↓reduceIte]
      have hcharE' : charAt (spConcat M es) (j * (4 * M) + es[j]'hj + 1) = some .A := by
        rwa [Nat.add_assoc]
      have hmid_pad : ∀ t, j * (4 * M) + 3 ≤ t → t ≤ j * (4 * M) + es[j]'hj →
          charAt (spConcat M es) t = some .pad := by
        intro t ht1 ht2
        have ht_eq : t = j * (4 * M) + (t - j * (4 * M)) := by omega
        rw [ht_eq, charAt_spConcat hes hj (by omega) (by omega),
          charAt_spBlock he.1 (by omega) (by omega)]
        have h1 : t - j * (4 * M) ≠ 1 := by omega
        have h2 : t - j * (4 * M) ≠ 2 := by omega
        have h3 : t - j * (4 * M) ≠ es[j]'hj + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      rw [isMinimal_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [isCoOccurrence_iff]
        refine ⟨by omega, by omega, by
          rw [hlen]
          have hstep : (j + 1) * (4 * M) ≤ es.length * (4 * M) := Nat.mul_le_mul_right (4 * M) hj
          have : (j + 1) * (4 * M) = j * (4 * M) + 4 * M := by ring
          omega, fun c hc => ?_⟩
        simp only [spQ, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨j * (4 * M) + es[j]'hj + 1, by omega, le_rfl, hcharE'⟩
        · exact ⟨j * (4 * M) + 2, le_rfl, by omega, hchar2⟩
      · intro hco
        obtain ⟨t, ht1, ht2, htB⟩ := hco.exists_charAt hB
        by_cases hte : t = j * (4 * M) + es[j]'hj + 1
        · subst hte; rw [hcharE'] at htB; simp at htB
        · rw [hmid_pad t (by omega) (by omega)] at htB; simp at htB
      · intro hco
        obtain ⟨t, ht1, ht2, htA⟩ := hco.exists_charAt hA
        by_cases ht2' : t = j * (4 * M) + 2
        · subst ht2'; rw [hchar2] at htA; simp at htA
        · rw [hmid_pad t (by omega) (by omega)] at htA; simp at htA

/-- Exact minimal-co-occurrence enumeration for `spConcat M es`:
`numMinimal = 2 * es.length`, `minLeft`/`minRight` at `2*j` and `2*j + 1`. -/
theorem spConcat_minimalList_eq {M : ℕ} {es : List ℕ}
    (hM : 5 ≤ M) (hes : ∀ e ∈ es, 3 ≤ e ∧ e ≤ 2 * M - 2) :
    numMinimal (spConcat M es) spQ = 2 * es.length ∧
    (∀ j (hj : j < es.length),
      minLeft (spConcat M es) spQ (2 * j) = j * (4 * M) + 1 ∧
      minRight (spConcat M es) spQ (2 * j) = j * (4 * M) + 2 ∧
      minLeft (spConcat M es) spQ (2 * j + 1) = j * (4 * M) + 2 ∧
      minRight (spConcat M es) spQ (2 * j + 1) = j * (4 * M) + es[j]'hj + 1) := by
  let S := spConcat M es
  -- Build the explicit strictly-right-increasing list `L` of length `2 * es.length`.
  let L : List (ℕ × ℕ) :=
    (List.range es.length).flatMap fun j =>
      [(j * (4 * M) + 1, j * (4 * M) + 2),
       (j * (4 * M) + 2, j * (4 * M) + es.getD j 0 + 1)]
  have hL_len : L.length = 2 * es.length := by
    simp [L, List.length_flatMap]; ring
  have hL_get : ∀ j (hj : j < es.length),
      L[2 * j]'(by rw [hL_len]; omega) = (j * (4 * M) + 1, j * (4 * M) + 2) ∧
      L[2 * j + 1]'(by rw [hL_len]; omega) = (j * (4 * M) + 2, j * (4 * M) + es[j]'hj + 1) := by
    have hgen : ∀ (k : ℕ) (f : ℕ → (ℕ × ℕ) × (ℕ × ℕ)) (j : ℕ), j < k →
        ((List.range k).flatMap (fun i => [(f i).1, (f i).2]))[2 * j]? = some (f j).1 ∧
        ((List.range k).flatMap (fun i => [(f i).1, (f i).2]))[2 * j + 1]? = some (f j).2 := by
      intro k f
      induction k with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlen_m : ((List.range m).flatMap (fun i => [(f i).1, (f i).2])).length = 2 * m := by
          simp [List.length_flatMap]; ring
        by_cases hjm : j < m
        · constructor
          · rw [List.getElem?_append_left (by omega)]; exact (ih j hjm).1
          · rw [List.getElem?_append_left (by omega)]; exact (ih j hjm).2
        · have hjeq : j = m := by omega
          subst hjeq
          constructor
          · rw [List.getElem?_append_right (by omega), hlen_m]; simp
          · rw [List.getElem?_append_right (by omega), hlen_m]; simp
    intro j hj
    have hspec := hgen es.length (fun i =>
      ((i * (4 * M) + 1, i * (4 * M) + 2),
       (i * (4 * M) + 2, i * (4 * M) + es.getD i 0 + 1))) j hj
    have hget : es.getD j 0 = es[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    constructor
    · have h1 := hspec.1
      change L[2 * j]? = some (j * (4 * M) + 1, j * (4 * M) + 2) at h1
      rw [List.getElem?_eq_getElem (by rw [hL_len]; omega)] at h1
      exact Option.some.inj h1
    · have h2 := hspec.2
      change L[2 * j + 1]? = some (j * (4 * M) + 2, j * (4 * M) + es.getD j 0 + 1) at h2
      rw [List.getElem?_eq_getElem (by rw [hL_len]; omega), hget] at h2
      exact Option.some.inj h2
  have hL_pw : L.Pairwise (fun p q => p.2 < q.2) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hja : a / 2 < es.length := by rw [hL_len] at ha; omega
    have hjb : b / 2 < es.length := by rw [hL_len] at hb; omega
    have hea := hes (es[a / 2]'hja) (List.getElem_mem hja)
    have heb := hes (es[b / 2]'hjb) (List.getElem_mem hjb)
    have ha_get := hL_get (a / 2) hja
    have hb_get := hL_get (b / 2) hjb
    rcases Nat.even_or_odd' a with ⟨ka, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨kb, rfl | rfl⟩
    · have hka : 2 * ka / 2 = ka := by omega
      have hkb : 2 * kb / 2 = kb := by omega
      have hstep : (ka + 1) * (4 * M) ≤ kb * (4 * M) := Nat.mul_le_mul_right (4 * M) (by omega)
      have hstep' : (ka + 1) * (4 * M) = ka * (4 * M) + 4 * M := by ring
      simp only [hka] at ha_get; simp only [hkb] at hb_get
      rw [ha_get.1, hb_get.1]; dsimp only; omega
    · have hka : 2 * ka / 2 = ka := by omega
      have hkb : (2 * kb + 1) / 2 = kb := by omega
      have hstep : ka * (4 * M) ≤ kb * (4 * M) := Nat.mul_le_mul_right (4 * M) (by omega)
      simp only [hka] at ha_get; simp only [hkb] at hb_get
      have heb' : 3 ≤ es[kb]'(by omega) ∧ es[kb]'(by omega) ≤ 2 * M - 2 :=
        hes (es[kb]'(by omega)) (List.getElem_mem _)
      rw [ha_get.1, hb_get.2]; dsimp only; omega
    · have hka : (2 * ka + 1) / 2 = ka := by omega
      have hkb : 2 * kb / 2 = kb := by omega
      have hstep : (ka + 1) * (4 * M) ≤ kb * (4 * M) := Nat.mul_le_mul_right (4 * M) (by omega)
      have hstep' : (ka + 1) * (4 * M) = ka * (4 * M) + 4 * M := by ring
      simp only [hka] at ha_get; simp only [hkb] at hb_get
      have hea' : 3 ≤ es[ka]'(by omega) ∧ es[ka]'(by omega) ≤ 2 * M - 2 :=
        hes (es[ka]'(by omega)) (List.getElem_mem _)
      rw [ha_get.2, hb_get.1]; dsimp only; omega
    · have hka : (2 * ka + 1) / 2 = ka := by omega
      have hkb : (2 * kb + 1) / 2 = kb := by omega
      have hstep : (ka + 1) * (4 * M) ≤ kb * (4 * M) := Nat.mul_le_mul_right (4 * M) (by omega)
      have hstep' : (ka + 1) * (4 * M) = ka * (4 * M) + 4 * M := by ring
      simp only [hka] at ha_get; simp only [hkb] at hb_get
      have hea' : 3 ≤ es[ka]'(by omega) ∧ es[ka]'(by omega) ≤ 2 * M - 2 :=
        hes (es[ka]'(by omega)) (List.getElem_mem _)
      have heb' : 3 ≤ es[kb]'(by omega) ∧ es[kb]'(by omega) ≤ 2 * M - 2 :=
        hes (es[kb]'(by omega)) (List.getElem_mem _)
      rw [ha_get.2, hb_get.2]; dsimp only; omega
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ minimalList S spQ := by
    intro p
    rw [mem_minimalList, isMinimal_spConcat_iff hM hes]
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨j, hj, rfl | rfl⟩
      · exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
      · have hget : es.getD j 0 = es[j]'hj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact ⟨j, hj, Or.inr ⟨rfl, by rw [hget]⟩⟩
    · rintro ⟨j, hj, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
      · exact ⟨j, hj, Or.inl (Prod.ext hp1 hp2)⟩
      · have hget : es.getD j 0 = es[j]'hj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact ⟨j, hj, Or.inr (Prod.ext hp1 (by rw [hp2, hget]))⟩
  -- Two lists with the same membership, both strictly increasing in `.2`, are equal!
  have hmin_pw : (minimalList S spQ).Pairwise (fun p q => p.2 < q.2) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < numMinimal S spQ := by rw [← minimalList_length]; exact ha
    have hb' : b < numMinimal S spQ := by rw [← minimalList_length]; exact hb
    rw [minimalList_getElem_eq S spQ ha', minimalList_getElem_eq S spQ hb']
    exact minRight_strictMono S spQ hab hb'
  have hlist_eq : minimalList S spQ = L := by
    -- Induction on two lists sorted by `<` on `.2` with identical elements.
    have huniq : ∀ (A B : List (ℕ × ℕ)),
        A.Pairwise (fun p q => p.2 < q.2) →
        B.Pairwise (fun p q => p.2 < q.2) →
        (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
      intro A
      induction A with
      | nil =>
        intro B _ _ hiff
        cases B with
        | nil => rfl
        | cons b _ => exfalso; exact absurd ((hiff b).mpr List.mem_cons_self) (List.not_mem_nil)
      | cons a as ih =>
        intro B hA hB hiff
        cases B with
        | nil => exfalso; exact absurd ((hiff a).mp List.mem_cons_self) (List.not_mem_nil)
        | cons b bs =>
          rw [List.pairwise_cons] at hA hB
          have hab_eq : a = b := by
            have haB := (hiff a).mp List.mem_cons_self
            have hbA := (hiff b).mpr List.mem_cons_self
            rcases List.mem_cons.mp haB with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp hbA with rfl | hb_as
              · rfl
              · have h1 := hB.1 a ha_bs
                have h2 := hA.1 b hb_as
                omega
          subst hab_eq
          congr 1
          refine ih bs hA.2 hB.2 fun x => ?_
          have hx := hiff x
          simp only [List.mem_cons] at hx
          constructor
          · intro hxa
            rcases hx.mp (Or.inr hxa) with rfl | hxb
            · exfalso; have := hA.1 x hxa; omega
            · exact hxb
          · intro hxb
            rcases hx.mpr (Or.inr hxb) with rfl | hxa
            · exfalso; have := hB.1 x hxb; omega
            · exact hxa
    exact huniq _ _ hmin_pw hL_pw (fun x => (hL_mem x).symm)
  have hnum : numMinimal S spQ = 2 * es.length := by
    rw [← minimalList_length, hlist_eq, hL_len]
  refine ⟨hnum, fun j hj => ?_⟩
  have h0 : 2 * j < numMinimal S spQ := by omega
  have h1 : 2 * j + 1 < numMinimal S spQ := by omega
  have hg0 := minimalList_getElem_eq S spQ h0
  have hg1 := minimalList_getElem_eq S spQ h1
  have hL0 := (hL_get j hj).1
  have hL1 := (hL_get j hj).2
  have heq0 : (minLeft S spQ (2 * j), minRight S spQ (2 * j)) =
      (j * (4 * M) + 1, j * (4 * M) + 2) := by
    rw [← hg0]; simpa [hlist_eq] using hL0
  have heq1 : (minLeft S spQ (2 * j + 1), minRight S spQ (2 * j + 1)) =
      (j * (4 * M) + 2, j * (4 * M) + es[j]'hj + 1) := by
    rw [← hg1]; simpa [hlist_eq] using hL1
  exact ⟨congrArg Prod.fst heq0, congrArg Prod.snd heq0,
    congrArg Prod.fst heq1, congrArg Prod.snd heq1⟩

/-- Auxiliary: counting occurrences of `target` in `l` via `Finset.range l.length`. -/
private theorem sum_range_getD_eq_count (l : List ℕ) (target : ℕ) :
    (∑ j ∈ Finset.range l.length, if l.getD j 0 = target then (1 : ℤ) else 0) =
      (l.count target : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.count_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, beq_iff_eq]
    rw [ih]
    by_cases h : a = target
    · subst h; simp
    · simp [h]

/-- Exact `delta` formula for `spConcat M es` (`es` nonempty, `M ≥ 5`, `3 ≤ e ≤ 2M - 2`):
for every `w ∈ [3, 2M - 1]`, `delta(w) = #{j | es[j] = w} - #{j | es[j] + 1 = w}`,
and for `w ∉ {2, 4M, 4M + 1} ∪ [3, 2M - 1]`, `delta(w) = 0`! -/
theorem delta_spConcat {M : ℕ} {es : List ℕ}
    (hM : 5 ≤ M) (hne : 2 ≤ es.length)
    (hes : ∀ e ∈ es, 3 ≤ e ∧ e ≤ 2 * M - 2) {w : ℕ} (hw : 2 ≤ w) :
    delta (spConcat M es) spQ w =
      if w = 2 then (es.length : ℤ)
      else if 3 ≤ w ∧ w ≤ 2 * M - 1 then
        ((es.count w : ℕ) : ℤ) - ((es.count (w - 1) : ℕ) : ℤ)
      else if w = 4 * M then -1
      else if w = 4 * M + 1 then -((es.length - 1 : ℕ) : ℤ)
      else 0 := by
  let S := spConcat M es
  obtain ⟨hnum, hmin⟩ := spConcat_minimalList_eq hM hes
  have hlen : S.length = es.length * (4 * M) := spConcat_length hes
  rw [delta_eq_sum_minimal S hw, hnum]
  have hpair_sum : ∀ (m : ℕ) (f : ℕ → ℤ),
      ∑ i ∈ Finset.range (2 * m), f i =
        ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
    intro m f
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  rw [hpair_sum]
  have hterm : ∀ j ∈ Finset.range es.length,
      let f := fun i =>
        (if intervalLen (minLeft S spQ i) (minRight S spQ i) = w then (1 : ℤ) else 0) -
        (if intervalLen (minLeft S spQ i) (minRight S spQ (i + 1)) = w then 1 else 0)
      f (2 * j) + f (2 * j + 1) =
        (if w = 2 then (1 : ℤ) else 0) +
        (if es.getD j 0 = w then (1 : ℤ) else 0) -
        (if es.getD j 0 + 1 = w then (1 : ℤ) else 0) -
        (if j + 1 < es.length then (if w = 4 * M + 1 then (1 : ℤ) else 0)
         else (if w = 4 * M then (1 : ℤ) else 0)) := by
    intro j hj
    have hj' : j < es.length := Finset.mem_range.mp hj
    have he := hes (es[j]'hj') (List.getElem_mem hj')
    have hget : es.getD j 0 = es[j]'hj' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    obtain ⟨hl0, hr0, hl1, hr1⟩ := hmin j hj'
    have hlen_00 : intervalLen (minLeft S spQ (2 * j)) (minRight S spQ (2 * j)) = 2 := by
      rw [hl0, hr0, intervalLen_of_le (by omega)]; omega
    have hlen_01 : intervalLen (minLeft S spQ (2 * j)) (minRight S spQ (2 * j + 1)) =
        es[j]'hj' + 1 := by
      rw [hl0, hr1, intervalLen_of_le (by omega)]; omega
    have hlen_11 : intervalLen (minLeft S spQ (2 * j + 1)) (minRight S spQ (2 * j + 1)) =
        es[j]'hj' := by
      rw [hl1, hr1, intervalLen_of_le (by omega)]; omega
    have hlen_12 : intervalLen (minLeft S spQ (2 * j + 1)) (minRight S spQ (2 * j + 2)) =
        if j + 1 < es.length then 4 * M + 1 else 4 * M := by
      have hmul_step : (j + 1) * (4 * M) = j * (4 * M) + 4 * M := by ring
      by_cases hsucc : j + 1 < es.length
      · have hr2 := (hmin (j + 1) hsucc).2.1
        have heq_idx : 2 * j + 2 = 2 * (j + 1) := by ring
        rw [hl1, heq_idx, hr2, intervalLen_of_le (by omega)]
        simp only [hsucc, ↓reduceIte]
        omega
      · have hjeq : es.length = j + 1 := by omega
        have hge : numMinimal S spQ ≤ 2 * j + 2 := by rw [hnum]; omega
        rw [hl1, minRight_of_ge S spQ (i := 2 * j + 2) hge, hlen, hjeq,
          intervalLen_of_le (by omega)]
        simp only [lt_self_iff_false, ↓reduceIte]
        omega
    dsimp only
    rw [hlen_00, hlen_01, hlen_11, hlen_12, hget]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm]
  have hcount_sub : ∀ target : ℕ, 1 ≤ target →
      (∑ j ∈ Finset.range es.length, if es.getD j 0 + 1 = target then (1 : ℤ) else 0) =
        (es.count (target - 1) : ℤ) := by
    intro target ht1
    rw [← sum_range_getD_eq_count es (target - 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : es.getD j 0 + 1 = target ↔ es.getD j 0 = target - 1 := by omega
    simp only [hiff]
  by_cases hw2 : w = 2
  · subst hw2
    conv_rhs => simp only [↓reduceIte]
    trans (∑ _j ∈ Finset.range es.length, (1 : ℤ))
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have he := hes (es[j]'hj') (List.getElem_mem hj')
      have hget : es.getD j 0 = es[j]'hj' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [hget]; split_ifs <;> omega
    · simp
  · by_cases hwmid : 3 ≤ w ∧ w ≤ 2 * M - 1
    · conv_rhs => simp only [hw2, hwmid, and_self, ↓reduceIte]
      trans (∑ j ∈ Finset.range es.length,
        ((if es.getD j 0 = w then (1 : ℤ) else 0) -
         (if es.getD j 0 + 1 = w then (1 : ℤ) else 0)))
      · refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> omega
      · rw [Finset.sum_sub_distrib, sum_range_getD_eq_count es w, hcount_sub w (by omega)]
    · by_cases hw4M : w = 4 * M
      · subst hw4M
        conv_rhs => simp only [hw2, hwmid, ↓reduceIte]
        trans (∑ j ∈ Finset.range es.length, if j = es.length - 1 then (-1 : ℤ) else 0)
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have he := hes (es[j]'hj') (List.getElem_mem hj')
          have hget : es.getD j 0 = es[j]'hj' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          rw [hget]; split_ifs <;> omega
        · rw [Finset.sum_ite_eq']
          simp [show es.length - 1 < es.length by omega]
      · by_cases hw4M1 : w = 4 * M + 1
        · subst hw4M1
          conv_rhs => simp only [hw2, hwmid, hw4M, ↓reduceIte]
          trans (∑ j ∈ Finset.range es.length, if j < es.length - 1 then (-1 : ℤ) else 0)
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            have he := hes (es[j]'hj') (List.getElem_mem hj')
            have hget : es.getD j 0 = es[j]'hj' := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
            rw [hget]; split_ifs <;> omega
          · rw [← Finset.sum_filter]
            have hfilt : (Finset.range es.length).filter (fun j => j < es.length - 1) =
                Finset.range (es.length - 1) := by
              ext j; simp only [mem_filter, mem_range]; omega
            rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        · conv_rhs => simp only [hw2, hwmid, hw4M, hw4M1, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have he := hes (es[j]'hj') (List.getElem_mem hj')
          have hget : es.getD j 0 = es[j]'hj' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          rw [hget]; split_ifs <;> omega

/-! ## Paired Bit-Vector Family (`2^(M - 2)` Fooling Strings with `d = 5, q = 2`) -/

/-- Prefix parameter list `es₁(x)` for a bit-vector `x : Fin (M - 2) → Bool`:
pair `i` contributes `2 * i + 4` if `x i = true`, else `2 * i + 3`. -/
def spPrefixParams (M : ℕ) (x : Fin (M - 2) → Bool) : List ℕ :=
  (List.finRange (M - 2)).map (fun i => if x i then 2 * i.val + 4 else 2 * i.val + 3)

/-- Suffix parameter list `es₂(x)`: pair `i` contributes the complementary element of
`{2 * i + 3, 2 * i + 4}`. -/
def spSuffixParams (M : ℕ) (x : Fin (M - 2) → Bool) : List ℕ :=
  (List.finRange (M - 2)).map (fun i => if x i then 2 * i.val + 3 else 2 * i.val + 4)

/-- Prefix string `S₁(x)` of length `(M - 2) * (4M)`. -/
def spPrefixStr (M : ℕ) (x : Fin (M - 2) → Bool) : List SpAlpha :=
  spConcat M (spPrefixParams M x)

/-- Suffix string `S₂(x)` of length `(M - 2) * (4M)`. -/
def spSuffixStr (M : ℕ) (x : Fin (M - 2) → Bool) : List SpAlpha :=
  spConcat M (spSuffixParams M x)

/-- Combined string `S(x, y) = S₁(x) ++ S₂(y)` of fixed length `8 * M * (M - 2)`. -/
def spCombinedStr (M : ℕ) (x y : Fin (M - 2) → Bool) : List SpAlpha :=
  spPrefixStr M x ++ spSuffixStr M y

theorem spCombinedParams_valid {M : ℕ} (x y : Fin (M - 2) → Bool) :
    ∀ e ∈ spPrefixParams M x ++ spSuffixParams M y, 3 ≤ e ∧ e ≤ 2 * M - 2 := by
  intro e he
  simp only [spPrefixParams, spSuffixParams, List.mem_append, List.mem_map,
    List.mem_finRange, true_and] at he
  rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> split_ifs <;> omega

theorem spCombinedStr_length {M : ℕ} (x y : Fin (M - 2) → Bool) :
    (spCombinedStr M x y).length = 8 * M * (M - 2) := by
  rw [spCombinedStr, spPrefixStr, spSuffixStr, ← spConcat_append,
    spConcat_length (spCombinedParams_valid x y)]
  simp only [List.length_append, spPrefixParams, spSuffixParams, List.length_map,
    List.length_finRange]
  ring

/-- Multiplicity of `v` in `spPrefixParams M x` (either `0` or `1`). -/
private theorem count_spPrefixParams {M : ℕ} (x : Fin (M - 2) → Bool) (v : ℕ) :
    (spPrefixParams M x).count v =
      if ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v then 1
      else 0 := by
  let f : Fin (M - 2) → ℕ := fun i => if x i then 2 * i.val + 4 else 2 * i.val + 3
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f] at hij
    apply Fin.ext
    split_ifs at hij <;> omega
  have hnd : (spPrefixParams M x).Nodup :=
    (List.nodup_finRange (M - 2)).map hf_inj
  by_cases hmem : v ∈ spPrefixParams M x
  · have hex : ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v := by
      simpa [spPrefixParams] using hmem
    simp only [hex, ↓reduceIte]
    rw [List.Nodup.count hnd]
    simp [hmem]
  · have hnot : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v := by
      simpa [spPrefixParams] using hmem
    simp only [hnot, ↓reduceIte]
    exact List.count_eq_zero.mpr hmem

private theorem count_spSuffixParams {M : ℕ} (x : Fin (M - 2) → Bool) (v : ℕ) :
    (spSuffixParams M x).count v =
      if ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v then 1
      else 0 := by
  let f : Fin (M - 2) → ℕ := fun i => if x i then 2 * i.val + 3 else 2 * i.val + 4
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f] at hij
    apply Fin.ext
    split_ifs at hij <;> omega
  have hnd : (spSuffixParams M x).Nodup :=
    (List.nodup_finRange (M - 2)).map hf_inj
  by_cases hmem : v ∈ spSuffixParams M x
  · have hex : ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v := by
      simpa [spSuffixParams] using hmem
    simp only [hex, ↓reduceIte]
    rw [List.Nodup.count hnd]
    simp [hmem]
  · have hnot : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v := by
      simpa [spSuffixParams] using hmem
    simp only [hnot, ↓reduceIte]
    exact List.count_eq_zero.mpr hmem

/-- On every matched string `S(x, x)`, each integer `v ∈ [3, 2M - 2]` occurs once in
`es₁(x) ++ es₂(x)`. -/
private theorem count_spMatchedParams {M : ℕ} (hM : 5 ≤ M) (x : Fin (M - 2) → Bool) (v : ℕ) :
    (spPrefixParams M x ++ spSuffixParams M x).count v =
      if 3 ≤ v ∧ v ≤ 2 * M - 2 then 1 else 0 := by
  rw [List.count_append, count_spPrefixParams, count_spSuffixParams]
  by_cases hv : 3 ≤ v ∧ v ≤ 2 * M - 2
  · simp only [hv, and_self, ↓reduceIte]
    let idx : Fin (M - 2) := ⟨(v - 3) / 2, by omega⟩
    have hpar : v = 2 * idx.val + 3 ∨ v = 2 * idx.val + 4 := by
      dsimp only [idx]; omega
    rcases hpar with hv3 | hv4
    · cases hx : x idx
      · have h1 : ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v :=
          ⟨idx, by simp [hx, hv3]⟩
        have h2 : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v := by
          rintro ⟨i, hi⟩
          have hieq : i = idx := by apply Fin.ext; split_ifs at hi <;> omega
          subst hieq; simp [hx] at hi; omega
        simp [h1, h2]
      · have h1 : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v := by
          rintro ⟨i, hi⟩
          have hieq : i = idx := by apply Fin.ext; split_ifs at hi <;> omega
          subst hieq; simp [hx] at hi; omega
        have h2 : ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v :=
          ⟨idx, by simp [hx, hv3]⟩
        simp [h1, h2]
    · cases hx : x idx
      · have h1 : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v := by
          rintro ⟨i, hi⟩
          have hieq : i = idx := by apply Fin.ext; split_ifs at hi <;> omega
          subst hieq; simp [hx] at hi; omega
        have h2 : ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v :=
          ⟨idx, by simp [hx, hv4]⟩
        simp [h1, h2]
      · have h1 : ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v :=
          ⟨idx, by simp [hx, hv4]⟩
        have h2 : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v := by
          rintro ⟨i, hi⟩
          have hieq : i = idx := by apply Fin.ext; split_ifs at hi <;> omega
          subst hieq; simp [hx] at hi; omega
        simp [h1, h2]
  · simp only [hv, ↓reduceIte]
    have h1 : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 4 else 2 * i.val + 3) = v := by
      rintro ⟨i, hi⟩; split_ifs at hi <;> omega
    have h2 : ¬ ∃ i : Fin (M - 2), (if x i then 2 * i.val + 3 else 2 * i.val + 4) = v := by
      rintro ⟨i, hi⟩; split_ifs at hi <;> omega
    simp [h1, h2]

/-- **Constant sparsity (`d = 5`)**: for every `M ≥ 5` and every bit-vector `x : Fin (M - 2) →
Bool`, the matched string `S(x, x)` has `Z_{S(x, x), spQ} = {2, 3, 2M - 1, 4M, 4M + 1}` and
hence `paramD (spCombinedStr M x x) spQ = 5`! -/
theorem spMatched_paramD {M : ℕ} (hM : 5 ≤ M) (x : Fin (M - 2) → Bool) :
    paramD (spCombinedStr M x x) spQ = 5 := by
  have hlen : (spCombinedStr M x x).length = 8 * M * (M - 2) := spCombinedStr_length x x
  have hes_len : 2 ≤ (spPrefixParams M x ++ spSuffixParams M x).length := by
    simp only [List.length_append, spPrefixParams, spSuffixParams, List.length_map,
      List.length_finRange]
    omega
  have hZ : nonzeroSet (spCombinedStr M x x) spQ = {2, 3, 2 * M - 1, 4 * M, 4 * M + 1} := by
    ext w
    rw [mem_nonzeroSet, spCombinedStr, spPrefixStr, spSuffixStr, ← spConcat_append]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw2, _, hne⟩
      rw [delta_spConcat hM hes_len (spCombinedParams_valid x x) hw2] at hne
      by_cases h2 : w = 2
      · exact Or.inl h2
      · by_cases hmid : 3 ≤ w ∧ w ≤ 2 * M - 1
        · simp only [h2, hmid, and_self, ↓reduceIte,
            count_spMatchedParams hM x w, count_spMatchedParams hM x (w - 1)] at hne
          by_cases h3 : w = 3
          · exact Or.inr (Or.inl h3)
          · by_cases htop : w = 2 * M - 1
            · exact Or.inr (Or.inr (Or.inl htop))
            · exfalso
              have h1 : 3 ≤ w ∧ w ≤ 2 * M - 2 := by omega
              have h2' : 3 ≤ w - 1 ∧ w - 1 ≤ 2 * M - 2 := by omega
              simp [h1, h2'] at hne
        · simp only [h2, hmid, ↓reduceIte] at hne
          by_cases h4M : w = 4 * M
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4M)))
          · by_cases h4M1 : w = 4 * M + 1
            · exact Or.inr (Or.inr (Or.inr (Or.inr h4M1)))
            · simp [h4M, h4M1] at hne
    · have hlen_cat : (spConcat M (spPrefixParams M x ++ spSuffixParams M x)).length =
          8 * M * (M - 2) := by
        rw [spConcat_length (spCombinedParams_valid x x)]
        simp only [List.length_append, spPrefixParams, spSuffixParams, List.length_map,
          List.length_finRange]
        ring
      have hM2 : 3 ≤ M - 2 := by omega
      have hbig : 4 * M + 1 ≤ 8 * M * (M - 2) := by nlinarith
      rintro (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨by omega, by rw [hlen_cat]; omega, ?_⟩
        rw [delta_spConcat hM hes_len (spCombinedParams_valid x x) (by omega)]
        simp only [↓reduceIte]; omega
      · refine ⟨by omega, by rw [hlen_cat]; omega, ?_⟩
        rw [delta_spConcat hM hes_len (spCombinedParams_valid x x) (by omega)]
        have hmid : (3 : ℕ) ≤ 3 ∧ 3 ≤ 2 * M - 1 := by omega
        simp only [show (3 : ℕ) ≠ 2 by omega, hmid, and_self, ↓reduceIte,
          count_spMatchedParams hM x 3, count_spMatchedParams hM x 2]
        have h1 : (3 : ℕ) ≤ 3 ∧ 3 ≤ 2 * M - 2 := by omega
        have h2 : ¬ ((3 : ℕ) ≤ 2 ∧ 2 ≤ 2 * M - 2) := by omega
        simp only [h1, h2, ↓reduceIte]; decide
      · refine ⟨by omega, by rw [hlen_cat]; omega, ?_⟩
        rw [delta_spConcat hM hes_len (spCombinedParams_valid x x) (by omega)]
        have hmid : 3 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M - 1 := by omega
        simp only [show 2 * M - 1 ≠ 2 by omega, hmid, and_self, ↓reduceIte,
          count_spMatchedParams hM x (2 * M - 1), count_spMatchedParams hM x (2 * M - 1 - 1)]
        have h1 : ¬ (2 * M - 1 ≤ 2 * M - 2) := by omega
        have h2 : 3 ≤ 2 * M - 1 - 1 ∧ 2 * M - 1 - 1 ≤ 2 * M - 2 := by omega
        simp only [h1, h2, and_false, true_and, ↓reduceIte]; omega
      · refine ⟨by omega, by rw [hlen_cat]; omega, ?_⟩
        rw [delta_spConcat hM hes_len (spCombinedParams_valid x x) (by omega)]
        have hnot : ¬ (3 ≤ 4 * M ∧ 4 * M ≤ 2 * M - 1) := by omega
        simp [show 4 * M ≠ 2 by omega, hnot]
      · refine ⟨by omega, by rw [hlen_cat]; omega, ?_⟩
        rw [delta_spConcat hM hes_len (spCombinedParams_valid x x) (by omega)]
        have hnot : ¬ (3 ≤ 4 * M + 1 ∧ 4 * M + 1 ≤ 2 * M - 1) := by omega
        simp only [show 4 * M + 1 ≠ 2 by omega, hnot, show 4 * M + 1 ≠ 4 * M by omega, ↓reduceIte]
        omega
  rw [paramD_eq_card, hZ]
  rw [Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-- Every combined string `S(x, y)` has `firstRightEndpoint = 2`. -/
theorem spCombined_firstRightEndpoint {M : ℕ} (hM : 5 ≤ M) (x y : Fin (M - 2) → Bool) :
    firstRightEndpoint (spCombinedStr M x y) spQ = 2 := by
  rw [firstRightEndpoint_eq, spCombinedStr, spPrefixStr, spSuffixStr, ← spConcat_append]
  have hpos : 0 < (spPrefixParams M x ++ spSuffixParams M y).length := by
    simp only [List.length_append, spPrefixParams, spSuffixParams, List.length_map,
      List.length_finRange]; omega
  have h := (spConcat_minimalList_eq hM (spCombinedParams_valid x y)).2 0 hpos
  simpa using h.2.1

/-- **Distinguishability on `lmco` and `co`**: whenever `x ≠ y`, the matched string `S(x, x)`
and the cross-string `S(y, x)` disagree on BOTH `lmco` and `co` at some `w ≤ 8 * M * (M - 2)`. -/
theorem spCross_distinguish {M : ℕ} (hM : 5 ≤ M) {x y : Fin (M - 2) → Bool} (hxy : x ≠ y) :
    (∃ w ≤ (spCombinedStr M x x).length,
      lmco (spCombinedStr M x x) spQ w ≠ lmco (spCombinedStr M y x) spQ w) ∧
    (∃ w ≤ (spCombinedStr M x x).length,
      co (spCombinedStr M x x) spQ w ≠ co (spCombinedStr M y x) spQ w) := by
  have hex : ∃ i : Fin (M - 2), x i ≠ y i := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  obtain ⟨i, hi⟩ := hex
  let w₀ := 2 * i.val + 4
  have hw₀_ge3 : 3 ≤ w₀ := by omega
  have hw₀_le : w₀ ≤ 2 * M - 2 := by omega
  have hw₀_len : w₀ ≤ (spCombinedStr M x x).length := by
    rw [spCombinedStr_length]
    have hM2 : 3 ≤ M - 2 := by omega
    have hmul : 8 * M * 3 ≤ 8 * M * (M - 2) := Nat.mul_le_mul_left (8 * M) hM2
    omega
  have hes_len : ∀ a b : Fin (M - 2) → Bool,
      2 ≤ (spPrefixParams M a ++ spSuffixParams M b).length := fun a b => by
    simp only [List.length_append, spPrefixParams, spSuffixParams, List.length_map,
      List.length_finRange]; omega
  -- In `S(x, x)`, `delta w₀ = 0`.
  have hdelta_xx : delta (spCombinedStr M x x) spQ w₀ = 0 := by
    rw [spCombinedStr, spPrefixStr, spSuffixStr, ← spConcat_append,
      delta_spConcat hM (hes_len x x) (spCombinedParams_valid x x) (by omega)]
    have hmid : 3 ≤ w₀ ∧ w₀ ≤ 2 * M - 1 := by omega
    simp only [show w₀ ≠ 2 by omega, hmid, and_self, ↓reduceIte,
      count_spMatchedParams hM x w₀, count_spMatchedParams hM x (w₀ - 1)]
    have h1 : 3 ≤ w₀ ∧ w₀ ≤ 2 * M - 2 := by omega
    have h2 : 3 ≤ w₀ - 1 ∧ w₀ - 1 ≤ 2 * M - 2 := by omega
    simp [h1, h2]
  -- In `S(y, x)`, `delta w₀ = ±2 ≠ 0`.
  have hdelta_yx : delta (spCombinedStr M y x) spQ w₀ ≠ 0 := by
    rw [spCombinedStr, spPrefixStr, spSuffixStr, ← spConcat_append,
      delta_spConcat hM (hes_len y x) (spCombinedParams_valid y x) (by omega)]
    have hmid : 3 ≤ w₀ ∧ w₀ ≤ 2 * M - 1 := by omega
    simp only [show w₀ ≠ 2 by omega, hmid, and_self, ↓reduceIte,
      List.count_append, count_spPrefixParams, count_spSuffixParams]
    have huniq_idx : ∀ (z : Fin (M - 2) → Bool) (a : Fin (M - 2)) (c : ℕ),
        (c = 2 * i.val + 4 ∨ c = 2 * i.val + 3) →
        ((if z a then 2 * a.val + 4 else 2 * a.val + 3) = c ∨
         (if z a then 2 * a.val + 3 else 2 * a.val + 4) = c) → a = i := by
      intro z a c hc h
      apply Fin.ext
      rcases hc with rfl | rfl <;> rcases h with h | h <;> split_ifs at h <;> omega
    cases hx : x i <;> cases hy : y i
    · exact absurd (hx.trans hy.symm) hi
    · -- `x i = false, y i = true`: `w₀ = 2i+4` occurs twice, `w₀ - 1 = 2i+3` occurs zero times.
      have hpy : ∃ a : Fin (M - 2), (if y a then 2 * a.val + 4 else 2 * a.val + 3) = w₀ :=
        ⟨i, by simp [hy, w₀]⟩
      have hsx : ∃ a : Fin (M - 2), (if x a then 2 * a.val + 3 else 2 * a.val + 4) = w₀ :=
        ⟨i, by simp [hx, w₀]⟩
      have hpy' : ¬ ∃ a : Fin (M - 2),
          (if y a then 2 * a.val + 4 else 2 * a.val + 3) = w₀ - 1 := by
        rintro ⟨a, ha⟩
        have := huniq_idx y a (w₀ - 1) (Or.inr (by omega)) (Or.inl ha)
        subst this; simp [hy, w₀] at ha
      have hsx' : ¬ ∃ a : Fin (M - 2),
          (if x a then 2 * a.val + 3 else 2 * a.val + 4) = w₀ - 1 := by
        rintro ⟨a, ha⟩
        have := huniq_idx x a (w₀ - 1) (Or.inr (by omega)) (Or.inr ha)
        subst this; simp [hx, w₀] at ha
      simp [hpy, hsx, hpy', hsx']
    · -- `x i = true, y i = false`: `w₀ = 2i+4` occurs zero times, `w₀ - 1 = 2i+3` occurs twice.
      have hpy : ¬ ∃ a : Fin (M - 2), (if y a then 2 * a.val + 4 else 2 * a.val + 3) = w₀ := by
        rintro ⟨a, ha⟩
        have := huniq_idx y a w₀ (Or.inl rfl) (Or.inl ha)
        subst this; simp [hy, w₀] at ha
      have hsx : ¬ ∃ a : Fin (M - 2), (if x a then 2 * a.val + 3 else 2 * a.val + 4) = w₀ := by
        rintro ⟨a, ha⟩
        have := huniq_idx x a w₀ (Or.inl rfl) (Or.inr ha)
        subst this; simp [hx, w₀] at ha
      have hpy' : ∃ a : Fin (M - 2),
          (if y a then 2 * a.val + 4 else 2 * a.val + 3) = w₀ - 1 :=
        ⟨i, by simp [hy, w₀]⟩
      have hsx' : ∃ a : Fin (M - 2),
          (if x a then 2 * a.val + 3 else 2 * a.val + 4) = w₀ - 1 :=
        ⟨i, by simp [hx, w₀]⟩
      simp [hpy, hsx, hpy', hsx']
    · exact absurd (hx.trans hy.symm) hi
  -- Since `delta` differs at `w₀`, `lmco` differs at `w₀` or `w₀ - 1`.
  have hlm_ne : ∃ w ≤ (spCombinedStr M x x).length,
      lmco (spCombinedStr M x x) spQ w ≠ lmco (spCombinedStr M y x) spQ w := by
    by_contra hall; push Not at hall
    have h1 := hall w₀ hw₀_len
    have h2 := hall (w₀ - 1) (by omega)
    rw [delta_of_two_le _ _ (by omega), h1, h2, ← delta_of_two_le _ _ (by omega)] at hdelta_xx
    exact hdelta_yx hdelta_xx
  refine ⟨hlm_ne, ?_⟩
  -- Since `firstRightEndpoint = 2` in both strings, `co` must also differ!
  by_contra hall; push Not at hall
  obtain ⟨w, hw_len, hne_w⟩ := hlm_ne
  have hlen_yx : (spCombinedStr M y x).length = (spCombinedStr M x x).length := by
    rw [spCombinedStr_length, spCombinedStr_length]
  by_cases hw0 : w = 0
  · subst hw0; simp at hne_w
  · have hw1 : 1 ≤ w := by omega
    have hr1_xx := spCombined_firstRightEndpoint hM x x
    have hr1_yx := spCombined_firstRightEndpoint hM y x
    have hQ2 : 2 ≤ spQ.card := by rw [spQ_card]
    have h1 := lmco_eq_co_sub_add_indicator (spCombinedStr M x x) hQ2 hw1 hw_len
    have h2 := lmco_eq_co_sub_add_indicator (spCombinedStr M y x) hQ2 hw1 (by omega)
    rw [hr1_xx] at h1; rw [hr1_yx] at h2
    rw [hall w hw_len, hall (w - 1) (by omega)] at h1
    exact hne_w (Int.ofNat.inj (h1.trans h2.symm))

/-! ## Single-Pass Streaming Preprocessing Models & Lower Bounds -/

/-- A deterministic single-pass preprocessing algorithm over alphabet `α` with bit-string working
states (`List Bool`): it reads `S` left-to-right via `step`, then builds a query oracle `finish`
for `lmco` or `co`. -/
structure DetSinglePassAlgo (α : Type*) where
  /-- Initial working state (as a bit-string). -/
  init : List Bool
  /-- Single-character transition reading the next character of `S`. -/
  step : List Bool → α → List Bool
  /-- Post-pass extraction of the query function `ℕ → ℕ`. -/
  finish : List Bool → (ℕ → ℕ)

/-- State of `A` after reading prefix `S` in a single left-to-right pass. -/
def DetSinglePassAlgo.stateAfter {α : Type*} (A : DetSinglePassAlgo α) (S : List α) : List Bool :=
  S.foldl A.step A.init

theorem DetSinglePassAlgo.stateAfter_eq {α : Type*} (A : DetSinglePassAlgo α) (S : List α) :
    A.stateAfter S = S.foldl A.step A.init := by rfl

theorem DetSinglePassAlgo.stateAfter_append {α : Type*} (A : DetSinglePassAlgo α)
    (S₁ S₂ : List α) :
    A.stateAfter (S₁ ++ S₂) = S₂.foldl A.step (A.stateAfter S₁) := by
  simp [DetSinglePassAlgo.stateAfter, List.foldl_append]

/-- Peak bit-space used by `A` during its single pass over `S`. -/
def DetSinglePassAlgo.peakBits {α : Type*} (A : DetSinglePassAlgo α) (S : List α) : ℕ :=
  (Finset.range (S.length + 1)).sup (fun t => (A.stateAfter (S.take t)).length)

theorem DetSinglePassAlgo.stateAfter_prefix_le_peakBits {α : Type*} (A : DetSinglePassAlgo α)
    (S₁ S₂ : List α) :
    (A.stateAfter S₁).length ≤ A.peakBits (S₁ ++ S₂) := by
  have ht : S₁.length ∈ Finset.range ((S₁ ++ S₂).length + 1) := by
    rw [mem_range, List.length_append]; omega
  have htake : (S₁ ++ S₂).take S₁.length = S₁ := by simp
  calc (A.stateAfter S₁).length
      = (A.stateAfter ((S₁ ++ S₂).take S₁.length)).length := by rw [htake]
    _ ≤ A.peakBits (S₁ ++ S₂) :=
        Finset.le_sup (f := fun t => (A.stateAfter ((S₁ ++ S₂).take t)).length) ht

/-- Number of bit-strings of length at most `B` is strictly less than `2 ^ (B + 1)`. -/
private theorem card_bitstrings_le_lt_pow (B : ℕ) :
    ∀ (T : Finset (List Bool)), (∀ s ∈ T, s.length ≤ B) → T.card < 2 ^ (B + 1) := by
  induction B with
  | zero =>
    intro T hT
    have hsub : T ⊆ {[]} := fun s hs => by
      rw [mem_singleton]; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hT s hs))
    have hle := Finset.card_le_card hsub
    simp at hle ⊢; omega
  | succ k ih =>
    intro T hT
    -- Partition `T` into `[]`, `false :: rest`, and `true :: rest`.
    let T0 := (T.filter (fun s => s.head? = some false)).image List.tail
    let T1 := (T.filter (fun s => s.head? = some true)).image List.tail
    have hT0 : ∀ s ∈ T0, s.length ≤ k := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      simp only [mem_filter] at ha
      cases a with
      | nil => simp at ha
      | cons b t => have := hT (b :: t) ha.1; simp at this ⊢; omega
    have hT1 : ∀ s ∈ T1, s.length ≤ k := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      simp only [mem_filter] at ha
      cases a with
      | nil => simp at ha
      | cons b t => have := hT (b :: t) ha.1; simp at this ⊢; omega
    have hc0 : T0.card < 2 ^ (k + 1) := ih T0 hT0
    have hc1 : T1.card < 2 ^ (k + 1) := ih T1 hT1
    -- Bound `T.card ≤ 1 + T0.card + T1.card`.
    have hsplit : T.card ≤ 1 + T0.card + T1.card := by
      let U := ({[]} : Finset (List Bool)) ∪
        (T0.image (List.cons false)) ∪ (T1.image (List.cons true))
      have hsub : T ⊆ U := by
        intro s hs
        simp only [U, mem_union, mem_singleton, mem_image]
        cases s with
        | nil => exact Or.inl (Or.inl rfl)
        | cons b t =>
          cases b
          · exact Or.inl (Or.inr ⟨t, Finset.mem_image.mpr
              ⟨false :: t, mem_filter.mpr ⟨hs, rfl⟩, rfl⟩, rfl⟩)
          · exact Or.inr ⟨t, Finset.mem_image.mpr
              ⟨true :: t, mem_filter.mpr ⟨hs, rfl⟩, rfl⟩, rfl⟩
      calc T.card ≤ U.card := Finset.card_le_card hsub
        _ ≤ ({[]} ∪ T0.image (List.cons false)).card + (T1.image (List.cons true)).card :=
            Finset.card_union_le _ _
        _ ≤ ({[]} : Finset (List Bool)).card + (T0.image (List.cons false)).card +
            (T1.image (List.cons true)).card := by
            have := Finset.card_union_le ({[]} : Finset (List Bool)) (T0.image (List.cons false))
            omega
        _ ≤ 1 + T0.card + T1.card := by
            have h1 := Finset.card_image_le (s := T0) (f := List.cons false)
            have h2 := Finset.card_image_le (s := T1) (f := List.cons true)
            simp only [Finset.card_singleton]; omega
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

/-- **Deterministic single-pass lower bound** (`Ω(√n)` bits at `d = 5, q = 2`):
Any deterministic single-pass algorithm computing `lmco` (or `co`) on all strings of length
`n = 8 * M * (M - 2)` over `spQ = {A, B}` must use at least `M - 2` working bits on some
string with `paramD = 5` and `spQ.card = 2`. -/
theorem det_singlePass_space_lower_bound {M : ℕ} (hM : 5 ≤ M)
    (A : DetSinglePassAlgo SpAlpha)
    (hcorrect :
      (∀ S : List SpAlpha, S.length = 8 * M * (M - 2) →
        ∀ w ≤ S.length, A.finish (A.stateAfter S) w = lmco S spQ w) ∨
      (∀ S : List SpAlpha, S.length = 8 * M * (M - 2) →
        ∀ w ≤ S.length, A.finish (A.stateAfter S) w = co S spQ w)) :
    ∃ S : List SpAlpha,
      S.length = 8 * M * (M - 2) ∧
      paramD S spQ = 5 ∧
      M - 2 ≤ A.peakBits S := by
  -- First show `x ↦ A.stateAfter (spPrefixStr M x)` is injective on `Fin (M - 2) → Bool`.
  have hinj :
      Function.Injective (fun x : Fin (M - 2) → Bool => A.stateAfter (spPrefixStr M x)) := by
    intro x y heq
    by_contra hne
    have hsame : A.stateAfter (spCombinedStr M x x) = A.stateAfter (spCombinedStr M y x) := by
      simp only [spCombinedStr, DetSinglePassAlgo.stateAfter_append, heq]
    obtain ⟨⟨wl, hwl, hne_l⟩, ⟨wc, hwc, hne_c⟩⟩ := spCross_distinguish hM hne
    rcases hcorrect with hlm | hco
    · have h1 := hlm (spCombinedStr M x x) (spCombinedStr_length x x) wl hwl
      have h2 := hlm (spCombinedStr M y x) (spCombinedStr_length y x) wl
        (by rw [spCombinedStr_length]; rw [spCombinedStr_length] at hwl; exact hwl)
      rw [hsame] at h1
      exact hne_l (h1.symm.trans h2)
    · have h1 := hco (spCombinedStr M x x) (spCombinedStr_length x x) wc hwc
      have h2 := hco (spCombinedStr M y x) (spCombinedStr_length y x) wc
        (by rw [spCombinedStr_length]; rw [spCombinedStr_length] at hwc; exact hwc)
      rw [hsame] at h1
      exact hne_c (h1.symm.trans h2)
  -- If every `S(x, x)` had `peakBits < M - 2`, all `2^(M - 2)` midpoint states would have
  -- length `≤ M - 3`, contradicting `card_bitstrings_le_lt_pow (M - 3)`.
  by_contra hall
  push Not at hall
  let img := (Finset.univ : Finset (Fin (M - 2) → Bool)).image
    (fun x => A.stateAfter (spPrefixStr M x))
  have himg_card : img.card = 2 ^ (M - 2) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have himg_len : ∀ s ∈ img, s.length ≤ M - 3 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    have hpk := hall (spCombinedStr M x x) (spCombinedStr_length x x) (spMatched_paramD hM x)
    have hle := A.stateAfter_prefix_le_peakBits (spPrefixStr M x) (spSuffixStr M x)
    change (A.stateAfter (spPrefixStr M x)).length ≤ A.peakBits (spCombinedStr M x x) at hle
    omega
  have hlt := card_bitstrings_le_lt_pow (M - 3) img himg_len
  have hM3 : M - 3 + 1 = M - 2 := by omega
  rw [himg_card, hM3] at hlt
  exact lt_irrefl _ hlt

/-- **Las Vegas (zero-error randomized) single-pass lower bound** (`Ω(√n)` expected bits at
`d = 5, q = 2`): for any finite probability distribution `μ : PMF Ω` over deterministic single-pass
algorithms `algo : Ω → DetSinglePassAlgo SpAlpha` that are zero-error (`ω ∈ μ.support` always
computes exact `lmco` or `co`), if every `d = 5` input of length `8 * M * (M - 2)` has expected
peak working bit-space `≤ E`, then `M - 4 ≤ 2 * E`. -/
theorem lasVegas_singlePass_space_lower_bound {Ω : Type*} [Fintype Ω]
    {M : ℕ} (hM : 5 ≤ M)
    (μ : PMF Ω) (algo : Ω → DetSinglePassAlgo SpAlpha)
    (hzeroErr : ∀ ω ∈ μ.support,
      (∀ S : List SpAlpha, S.length = 8 * M * (M - 2) →
        ∀ w ≤ S.length, (algo ω).finish ((algo ω).stateAfter S) w = lmco S spQ w) ∨
      (∀ S : List SpAlpha, S.length = 8 * M * (M - 2) →
        ∀ w ≤ S.length, (algo ω).finish ((algo ω).stateAfter S) w = co S spQ w))
    {E : ℝ}
    (hE : ∀ S : List SpAlpha, S.length = 8 * M * (M - 2) → paramD S spQ = 5 →
      (∑ ω : Ω, (μ ω).toReal * ((algo ω).peakBits S : ℝ)) ≤ E) :
    ((M - 4 : ℕ) : ℝ) ≤ 2 * E := by
  -- Average over uniform `x : Fin (M - 2) → Bool` to extract one good tape `ω* ∈ μ.support`.
  let X := Fin (M - 2) → Bool
  have hXcard : Fintype.card X = 2 ^ (M - 2) := by
    simp [X]
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := by
    rw [hXcard]; positivity
  -- Sum over `x : X` of expected peak bits on `S(x, x)` is `≤ |X| * E`.
  have hsum_le : ∑ ω : Ω, (μ ω).toReal *
      (∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ)) ≤
      (Fintype.card X : ℝ) * E := by
    calc
      ∑ ω : Ω, (μ ω).toReal * (∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ))
        = ∑ ω : Ω, ∑ x : X, (μ ω).toReal * ((algo ω).peakBits (spCombinedStr M x x) : ℝ) := by
            refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
      _ = ∑ x : X, ∑ ω : Ω, (μ ω).toReal * ((algo ω).peakBits (spCombinedStr M x x) : ℝ) :=
            Finset.sum_comm
      _ ≤ ∑ _x : X, E := Finset.sum_le_sum fun x _ =>
            hE (spCombinedStr M x x) (spCombinedStr_length x x) (spMatched_paramD hM x)
      _ = (Fintype.card X : ℝ) * E := by simp
  -- Since `∑ ω, (μ ω).toReal = 1`, there exists `ω* ∈ μ.support` with
  -- `∑ x : X, (algo ω*).peakBits S(x, x) ≤ |X| * E`.
  have hμ_sum : ∑ ω : Ω, (μ ω).toReal = 1 := by
    have hts := μ.tsum_coe
    rw [tsum_fintype] at hts
    have hto := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun ω _ => μ.apply_ne_top ω), ENNReal.toReal_one] at hto
    exact hto
  have hex_ω : ∃ ω ∈ μ.support,
      (∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ)) ≤ (Fintype.card X : ℝ) * E := by
    by_contra hall
    push Not at hall
    have hstrict : (Fintype.card X : ℝ) * E <
        ∑ ω : Ω, (μ ω).toReal * (∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ)) := by
      have hne_supp : ∃ ω₀ : Ω, ω₀ ∈ μ.support := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ ω : Ω, (μ ω).toReal = 0 := Finset.sum_eq_zero fun ω _ => by
          have : μ ω = 0 := by
            by_contra hne; exact hnone ω (by rw [PMF.mem_support_iff]; exact hne)
          simp [this]
        linarith
      obtain ⟨ω₀, hω₀⟩ := hne_supp
      have hlt_terms : ∑ ω : Ω, (μ ω).toReal * ((Fintype.card X : ℝ) * E) <
          ∑ ω : Ω, (μ ω).toReal * (∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ)) := by
        refine Finset.sum_lt_sum ?_ ⟨ω₀, mem_univ _, ?_⟩
        · intro ω _
          by_cases hω : ω ∈ μ.support
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hall ω hω)) ENNReal.toReal_nonneg
          · have h0 : μ ω = 0 := by
              by_contra hne; exact hω (by rw [PMF.mem_support_iff]; exact hne)
            simp [h0]
        · have hpos : 0 < (μ ω₀).toReal :=
            ENNReal.toReal_pos (by rwa [← PMF.mem_support_iff]) (μ.apply_ne_top ω₀)
          exact mul_lt_mul_of_pos_left (hall ω₀ hω₀) hpos
      rw [← Finset.sum_mul, hμ_sum, one_mul] at hlt_terms
      exact hlt_terms
    linarith
  obtain ⟨ω, hω_supp, hω_avg⟩ := hex_ω
  -- On this fixed tape `ω`, `x ↦ (algo ω).stateAfter (spPrefixStr M x)` is injective!
  have hinj : Function.Injective
      (fun x : X => (algo ω).stateAfter (spPrefixStr M x)) := by
    intro x y heq
    by_contra hne
    have hsame : (algo ω).stateAfter (spCombinedStr M x x) =
        (algo ω).stateAfter (spCombinedStr M y x) := by
      simp only [spCombinedStr, DetSinglePassAlgo.stateAfter_append, heq]
    obtain ⟨⟨wl, hwl, hne_l⟩, ⟨wc, hwc, hne_c⟩⟩ := spCross_distinguish hM hne
    rcases hzeroErr ω hω_supp with hlm | hco
    · have h1 := hlm (spCombinedStr M x x) (spCombinedStr_length x x) wl hwl
      have h2 := hlm (spCombinedStr M y x) (spCombinedStr_length y x) wl
        (by rw [spCombinedStr_length]; rw [spCombinedStr_length] at hwl; exact hwl)
      rw [hsame] at h1
      exact hne_l (h1.symm.trans h2)
    · have h1 := hco (spCombinedStr M x x) (spCombinedStr_length x x) wc hwc
      have h2 := hco (spCombinedStr M y x) (spCombinedStr_length y x) wc
        (by rw [spCombinedStr_length]; rw [spCombinedStr_length] at hwc; exact hwc)
      rw [hsame] at h1
      exact hne_c (h1.symm.trans h2)
  -- Nonnegativity of `E`.
  have hE_nonneg : 0 ≤ E := by
    have hsum_nn : 0 ≤ ∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ) :=
      Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
    nlinarith
  -- By Markov's inequality on `ω`, let `B = ⌊2 * E⌋₊`; at least `|X| / 2` inputs have
  -- `peakBits ≤ B`.
  let B := Nat.floor (2 * E)
  let good := (Finset.univ : Finset X).filter
    (fun x => (algo ω).peakBits (spCombinedStr M x x) ≤ B)
  have hgood_card : 2 ^ (M - 3) ≤ good.card := by
    let bad := (Finset.univ : Finset X).filter
      (fun x => ¬ (algo ω).peakBits (spCombinedStr M x x) ≤ B)
    have hbad_bound : (bad.card : ℝ) * (2 * E) < (Fintype.card X : ℝ) * E ∨
        bad.card = 0 := by
      by_cases hbad0 : bad.card = 0
      · exact Or.inr hbad0
      · left
        have hbad_pos : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
        have hlt_each : ∀ x ∈ bad, 2 * E < ((algo ω).peakBits (spCombinedStr M x x) : ℝ) := by
          intro x hx
          have hgt : B < (algo ω).peakBits (spCombinedStr M x x) := by
            simp only [bad, mem_filter, not_le] at hx; exact hx.2
          have hfloor : 2 * E < (B : ℝ) + 1 := Nat.lt_floor_add_one (2 * E)
          have hle_cast : (B : ℝ) + 1 ≤ ((algo ω).peakBits (spCombinedStr M x x) : ℝ) := by
            exact_mod_cast hgt
          linarith
        calc (bad.card : ℝ) * (2 * E)
            = ∑ _x ∈ bad, (2 * E) := by simp
          _ < ∑ x ∈ bad, ((algo ω).peakBits (spCombinedStr M x x) : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hbad_pos hlt_each
          _ ≤ ∑ x : X, ((algo ω).peakBits (spCombinedStr M x x) : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg (fun x => Nat.cast_nonneg _)
          _ ≤ (Fintype.card X : ℝ) * E := hω_avg
    have hpart : good.card + bad.card = Fintype.card X := by
      rw [← Finset.card_union_of_disjoint]
      · have : good ∪ bad = Finset.univ := by
          ext x; simp only [good, bad, mem_union, mem_filter, mem_univ, true_and, iff_true]
          exact em _
        rw [this, Finset.card_univ]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [good, bad, mem_filter] at hx1 hx2
        exact hx2.2 hx1.2
    have hbad_lt : 2 * bad.card ≤ Fintype.card X := by
      rcases hbad_bound with hlt | h0
      · have hEpos : 0 < E := by
          by_contra hle
          have hE0 : E = 0 := le_antisymm (not_lt.mp hle) hE_nonneg
          rw [hE0] at hlt; linarith
        have hle_real : (2 * bad.card : ℝ) < (Fintype.card X : ℝ) := by nlinarith
        exact le_of_lt (by exact_mod_cast hle_real)
      · omega
    have hpow : 2 ^ (M - 2) = 2 * 2 ^ (M - 3) := by
      have : M - 2 = (M - 3) + 1 := by omega
      rw [this, pow_succ']
    omega
  -- Injectivity on `good` gives `2^(M - 3) ≤ good.card < 2^(B + 1)`, so `M - 3 ≤ B ≤ 2 * E`!
  let img := good.image (fun x => (algo ω).stateAfter (spPrefixStr M x))
  have himg_card : img.card = good.card :=
    Finset.card_image_of_injective good hinj
  have himg_len : ∀ s ∈ img, s.length ≤ B := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    have hpk : (algo ω).peakBits (spCombinedStr M x x) ≤ B := (mem_filter.mp hx).2
    exact le_trans ((algo ω).stateAfter_prefix_le_peakBits (spPrefixStr M x) (spSuffixStr M x)) hpk
  have hlt_pow : img.card < 2 ^ (B + 1) := card_bitstrings_le_lt_pow B img himg_len
  have hpow_lt : 2 ^ (M - 3) < 2 ^ (B + 1) := lt_of_le_of_lt (himg_card ▸ hgood_card) hlt_pow
  have hM3_le_B : M - 3 ≤ B := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  have hB_le : (B : ℝ) ≤ 2 * E := Nat.floor_le (by linarith)
  have hM4_le : ((M - 4 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show M - 4 ≤ B by omega)
  linarith

/-- **Explicit refutation of the paper's `O(d + q)`-word single-pass working-space claim**
(`main.tex:127,443`): for every constant `C : ℕ`, there exists an instance length `n` such that
NO deterministic single-pass algorithm computing `lmco` (or `co`) on all length-`n` strings over
`spQ` (`q = 2`) can stay within `C * (d + q) * (Nat.clog 2 (n + 2))` working bits on all inputs. -/
theorem refute_singlePass_O_d_plus_q_space (C : ℕ) :
    ∃ n : ℕ, ∃ S_wit : List SpAlpha,
      S_wit.length = n ∧ paramD S_wit spQ = 5 ∧ spQ.card = 2 ∧
      ∀ A : DetSinglePassAlgo SpAlpha,
        ((∀ S : List SpAlpha, S.length = n →
            ∀ w ≤ S.length, A.finish (A.stateAfter S) w = lmco S spQ w) ∨
         (∀ S : List SpAlpha, S.length = n →
            ∀ w ≤ S.length, A.finish (A.stateAfter S) w = co S spQ w)) →
        ∃ S : List SpAlpha, S.length = n ∧ paramD S spQ = 5 ∧
          C * (paramD S spQ + spQ.card) * Nat.clog 2 (n + 2) < A.peakBits S := by
  -- Pick `M` large enough that `C * 7 * Nat.clog 2 (8 * M^2 + 2) < M - 2`.
  -- Since `Nat.clog 2 (8 * M^2 + 2) ≤ 2 * Nat.clog 2 (M + 1) + 4` and `clog ≤ √M + 2`,
  -- choosing `M = (100 * (C + 1))^2 + 10` easily suffices.
  let K := 100 * (C + 1)
  let M := K * K + 10
  have hM : 5 ≤ M := by omega
  let x0 : Fin (M - 2) → Bool := fun _ => false
  refine ⟨8 * M * (M - 2), spCombinedStr M x0 x0, spCombinedStr_length x0 x0,
    spMatched_paramD hM x0, spQ_card, fun A hcorr => ?_⟩
  obtain ⟨S, hSlen, hSd, hSpk⟩ := det_singlePass_space_lower_bound hM A hcorr
  refine ⟨S, hSlen, hSd, ?_⟩
  rw [hSd, spQ_card]
  -- Bound `Nat.clog 2 (8 * M * (M - 2) + 2) ≤ 2 * K + 6`.
  have hpow_le : 8 * M * (M - 2) + 2 ≤ 2 ^ (2 * K + 6) := by
    have hK_ge : 100 ≤ K := by omega
    have hK_pow : ∀ t : ℕ, 4 ≤ t → t * t ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
        by_cases hm4 : m < 4
        · have : m = 3 := by omega
          subst this; decide
        · have hm := ih (by omega)
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          nlinarith
    have hM_le : M ≤ 2 * (K * K) := by dsimp only [M]; nlinarith
    have hM2 : 8 * M * (M - 2) + 2 ≤ 32 * ((K * K) * (K * K)) := by
      have h1 : 8 * M * (M - 2) + 16 * M = 8 * M * M := by
        have : M - 2 + 2 = M := by omega
        calc 8 * M * (M - 2) + 16 * M
            = 8 * M * (M - 2 + 2) := by ring
          _ = 8 * M * M := by rw [this]
      have h2 : M * M ≤ (2 * (K * K)) * (2 * (K * K)) := Nat.mul_le_mul hM_le hM_le
      have h3 : 8 * M * M ≤ 32 * ((K * K) * (K * K)) := by
        calc 8 * M * M = 8 * (M * M) := by ring
          _ ≤ 8 * ((2 * (K * K)) * (2 * (K * K))) := Nat.mul_le_mul_left 8 h2
          _ = 32 * ((K * K) * (K * K)) := by ring
      omega
    have hK2 : K * K ≤ 2 ^ K := hK_pow K (by omega)
    have hK4 : (K * K) * (K * K) ≤ 2 ^ (2 * K) := by
      have : 2 ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [← pow_add]; congr 1; omega
      rw [this]
      exact Nat.mul_le_mul hK2 hK2
    have h2pow : 2 ^ (2 * K + 6) = 64 * 2 ^ (2 * K) := by
      rw [pow_add]; ring
    omega
  have hclog : Nat.clog 2 (8 * M * (M - 2) + 2) ≤ 2 * K + 6 :=
    Nat.clog_le_of_le_pow hpow_le
  have hbound : C * (5 + 2) * (2 * K + 6) < M - 2 := by
    have hC_le : 100 * C ≤ K := by dsimp only [K]; omega
    have h1 : C * (5 + 2) * (2 * K + 6) ≤ 14 * C * K + 42 * C := by ring_nf; omega
    have h2 : 14 * C * K + 42 * C < K * K + 8 := by nlinarith
    dsimp only [M]
    omega
  have hmul : C * (5 + 2) * Nat.clog 2 (8 * M * (M - 2) + 2) ≤ C * (5 + 2) * (2 * K + 6) :=
    Nat.mul_le_mul_left _ hclog
  omega

end Papers.arxiv_2206_10383
