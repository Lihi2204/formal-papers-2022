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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Increment Gadget and `Ω(d)` Space Lower Bound (`arXiv:2206.10383`, Sections 4.1–4.2)

This module formalizes Sections 4.1 and 4.2 of Philip Bille, Inge Li Gørtz, and Tord Stordalen,
*The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`,
`main.tex`):

* **Lemma 5** (`lem:increment_gadget`, `main.tex:314-346`): the increment gadget
  $G_i = A\, \$^{i-2} B\, \$^u$, proving $\delta(e_i) = c_i$, $\delta(e) = 0$ on $U \setminus E$,
  $m \le d \le 8m$, and $n \le 2uC$ (`increment_gadget_lemma`), plus a fixed-length padded version
  (`incStringPad_delta_and_paramD`).
* **Section 4.2** (`main.tex:348-359`): $\Omega(d \log u)$ bits ($\Omega(d)$ words) space lower
  bound for any static representation supporting `lmco` or `co` queries (`space_lower_bound_d`).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset

/-! ## Part 1: Lemma 5 — The Increment Gadget (`main.tex:307-346`) -/

/-- Three-character alphabet `{A, B, pad}` for the increment gadget (`main.tex:308`). -/
inductive IncAlpha
  | A | B | pad
  deriving DecidableEq

/-- Query set `Q = {A, B}` (`|Q| = 2`, `main.tex:308`). -/
def incQ : Finset IncAlpha := {.A, .B}

theorem incQ_card : incQ.card = 2 := by decide

/-- Increment gadget `G_i = A pad^{i - 2} B pad^u` of length `i + u` (`2 ≤ i ≤ u`,
`main.tex:310`). -/
def incGadget (u i : ℕ) : List IncAlpha :=
  [.A] ++ List.replicate (i - 2) .pad ++ [.B] ++ List.replicate u .pad

theorem incGadget_length {u i : ℕ} (hi : 2 ≤ i) :
    (incGadget u i).length = i + u := by
  simp only [incGadget, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

/-- Character lookup inside `incGadget u i` at 1-indexed position `t ∈ [1, i + u]`. -/
theorem charAt_incGadget {u i t : ℕ} (hi : 2 ≤ i) (ht1 : 1 ≤ t) (ht2 : t ≤ i + u) :
    charAt (incGadget u i) t =
      if t = 1 then some .A
      else if t = i then some .B
      else some .pad := by
  simp only [incGadget]
  rw [charAt_append, charAt_append, charAt_append]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  by_cases h1 : t = 1
  · subst h1
    have ha : 1 ≤ 0 + 1 + (i - 2) + (0 + 1) := by omega
    have hb : 1 ≤ 0 + 1 + (i - 2) := by omega
    simp [ha, hb]
  · by_cases hmid : t < i
    · have ha : t ≤ 0 + 1 + (i - 2) + (0 + 1) := by omega
      have hb : t ≤ 0 + 1 + (i - 2) := by omega
      have hc : ¬ t ≤ 0 + 1 := by omega
      have hni : t ≠ i := by omega
      simp only [ha, hb, hc, h1, hni, ↓reduceIte]
      cases hk : t - (0 + 1) with
      | zero => omega
      | succ m =>
        rw [charAt_succ, List.getElem?_replicate]
        have hm : m < i - 2 := by omega
        simp [hm]
    · by_cases hti : t = i
      · subst hti
        have ha : t ≤ 0 + 1 + (t - 2) + (0 + 1) := by omega
        have hb : ¬ t ≤ 0 + 1 + (t - 2) := by omega
        have hsub : t - (0 + 1 + (t - 2)) = 1 := by omega
        simp [ha, hb, h1, hsub]
      · have ha : ¬ t ≤ 0 + 1 + (i - 2) + (0 + 1) := by omega
        simp only [ha, h1, hti, ↓reduceIte]
        cases hk : t - (0 + 1 + (i - 2) + (0 + 1)) with
        | zero => omega
        | succ m =>
          rw [charAt_succ, List.getElem?_replicate]
          have hm : m < u := by omega
          simp [hm]

/-- Concatenation of increment gadgets `G_{gs[0]} ⋯ G_{gs[C-1]}` followed by `padLen` trailing
padding characters (`padLen = 0` gives the literal unpadded string of Lemma 5). -/
def incStringPad (u : ℕ) (gs : List ℕ) (padLen : ℕ) : List IncAlpha :=
  (gs.map (incGadget u)).flatten ++ List.replicate padLen .pad

/-- Unpadded gadget concatenation of Lemma 5 (`main.tex:318`). -/
def incString (u : ℕ) (gs : List ℕ) : List IncAlpha :=
  incStringPad u gs 0

/-- Starting 0-based offset of the `k`-th gadget in `incStringPad u gs padLen`. -/
def incOffset (u : ℕ) (gs : List ℕ) (k : ℕ) : ℕ :=
  ((gs.take k).map (fun g => g + u)).sum

theorem incOffset_zero (u : ℕ) (gs : List ℕ) : incOffset u gs 0 = 0 := by
  simp [incOffset]

theorem incOffset_succ (u : ℕ) (gs : List ℕ) {k : ℕ} (hk : k < gs.length) :
    incOffset u gs (k + 1) = incOffset u gs k + (gs[k]'hk + u) := by
  simp only [incOffset, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

theorem incOffset_strictMono {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g)
    {a b : ℕ} (hab : a < b) (hb : b ≤ gs.length) :
    incOffset u gs a < incOffset u gs b := by
  induction b with
  | zero => omega
  | succ k ih =>
    have hstep := incOffset_succ u gs (by omega : k < gs.length)
    have hgk := hgs (gs[k]'(by omega)) (List.getElem_mem _)
    by_cases hak : a = k
    · subst hak; omega
    · have := ih (by omega) (by omega); omega

theorem incOffset_mono {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ gs.length) :
    incOffset u gs a ≤ incOffset u gs b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (incOffset_strictMono hgs hlt hb)

theorem incStringPad_length {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g) (padLen : ℕ) :
    (incStringPad u gs padLen).length = incOffset u gs gs.length + padLen := by
  have hflat : ∀ (l : List ℕ), (∀ g ∈ l, 2 ≤ g) →
      ((l.map (incGadget u)).flatten).length = (l.map (fun g => g + u)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      have ht := ih (fun g hg => hl g (List.mem_cons_of_mem a hg))
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
      rw [incGadget_length ha, ht]
  simp only [incStringPad, List.length_append, List.length_replicate, incOffset, List.take_length]
  rw [hflat gs hgs]

theorem incOffset_le_two_mul {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, g ≤ u) :
    incOffset u gs gs.length ≤ 2 * u * gs.length := by
  simp only [incOffset, List.take_length]
  induction gs with
  | nil => simp
  | cons a t ih =>
    have ha := hgs a List.mem_cons_self
    have ht := ih (fun g hg => hgs g (List.mem_cons_of_mem a hg))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    linarith

/-- Character lookup inside `incStringPad u gs padLen`: for `k < gs.length` and
`1 ≤ r ≤ gs[k] + u`, position `incOffset u gs k + r` equals `charAt (incGadget u gs[k]) r`. -/
theorem charAt_incStringPad_gadget {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g) (padLen : ℕ)
    {k r : ℕ} (hk : k < gs.length) (hr1 : 1 ≤ r) (hr2 : r ≤ gs[k]'hk + u) :
    charAt (incStringPad u gs padLen) (incOffset u gs k + r) =
      charAt (incGadget u (gs[k]'hk)) r := by
  have hsplit : gs = gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1) := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  have htake_len : (((gs.take k).map (incGadget u)).flatten).length = incOffset u gs k := by
    have h1 := incStringPad_length (u := u) (gs := gs.take k)
      (fun g hg => hgs g (List.mem_of_mem_take hg)) 0
    simp only [incStringPad, List.replicate_zero, List.append_nil, add_zero, incOffset,
      List.take_length] at h1
    exact h1
  have hgk : 2 ≤ gs[k]'hk := hgs (gs[k]'hk) (List.getElem_mem hk)
  have hstr_eq : incStringPad u gs padLen =
      ((gs.take k).map (incGadget u)).flatten ++
        (incGadget u (gs[k]'hk) ++
          (((gs.drop (k + 1)).map (incGadget u)).flatten ++ List.replicate padLen .pad)) := by
    unfold incStringPad
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hstr_eq, charAt_append, htake_len]
  have hgt : ¬ incOffset u gs k + r ≤ incOffset u gs k := by omega
  simp only [hgt, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [charAt_append, incGadget_length hgk]
  simp only [hr2, ↓reduceIte]

/-- Trailing padding characters beyond `incOffset u gs gs.length` are all `.pad`. -/
theorem charAt_incStringPad_tail {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g) (padLen : ℕ)
    {t : ℕ} (ht1 : incOffset u gs gs.length < t) (ht2 : t ≤ incOffset u gs gs.length + padLen) :
    charAt (incStringPad u gs padLen) t = some .pad := by
  have hflat_len : ((gs.map (incGadget u)).flatten).length = incOffset u gs gs.length := by
    have h1 := incStringPad_length (u := u) hgs 0
    simp only [incStringPad, List.replicate_zero, List.append_nil, add_zero] at h1
    exact h1
  unfold incStringPad
  rw [charAt_append, hflat_len]
  have hgt : ¬ t ≤ incOffset u gs gs.length := by omega
  simp only [hgt, ↓reduceIte]
  cases hk : t - incOffset u gs gs.length with
  | zero => omega
  | succ m =>
    rw [charAt_succ, List.getElem?_replicate]
    have hm : m < padLen := by omega
    simp [hm]

/-- Every non-`.pad` position `t` in `incStringPad u gs padLen` lies in a unique gadget `k`
either at `incOffset u gs k + 1` (`.A`) or at `incOffset u gs k + gs[k]` (`.B`). -/
private theorem incStringPad_pos_of_A_or_B {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g)
    (padLen : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ (incStringPad u gs padLen).length) :
    (t ≤ incOffset u gs gs.length →
      ∃ (k : ℕ) (hk : k < gs.length),
        incOffset u gs k + 1 ≤ t ∧ t ≤ incOffset u gs (k + 1) ∧
        charAt (incStringPad u gs padLen) t =
          if t = incOffset u gs k + 1 then some .A
          else if t = incOffset u gs k + gs[k]'hk then some .B
          else some .pad) := by
  intro ht_le
  have hgs_pos : 0 < gs.length := by
    by_contra h0
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [incOffset] at ht_le; omega
  let S := (Finset.range gs.length).filter (fun k => incOffset u gs k < t)
  have hne : S.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr hgs_pos, by rw [incOffset_zero]; omega⟩⟩
  let k := S.max' hne
  have hk_mem : k ∈ S := Finset.max'_mem S hne
  simp only [S, mem_filter, mem_range] at hk_mem
  have hk_lt : k < gs.length := hk_mem.1
  have hk_lo : incOffset u gs k < t := hk_mem.2
  have hk_hi : t ≤ incOffset u gs (k + 1) := by
    by_contra hgt
    by_cases hsucc : k + 1 < gs.length
    · have hmem' : k + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hsucc, by omega⟩
      have := Finset.le_max' S (k + 1) hmem'
      omega
    · have hkeq : k + 1 = gs.length := by omega
      rw [hkeq] at hgt; omega
  have hgk : 2 ≤ gs[k]'hk_lt := hgs (gs[k]'hk_lt) (List.getElem_mem hk_lt)
  have hsucc_eq := incOffset_succ u gs hk_lt
  refine ⟨k, hk_lt, by omega, hk_hi, ?_⟩
  let r := t - incOffset u gs k
  have ht_eq : t = incOffset u gs k + r := by omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ gs[k]'hk_lt + u := by omega
  conv_lhs => rw [ht_eq]
  rw [charAt_incStringPad_gadget hgs padLen hk_lt hr1 hr2, charAt_incGadget hgk hr1 hr2]
  have hiff1 : r = 1 ↔ t = incOffset u gs k + 1 := by omega
  have hiff2 : r = gs[k]'hk_lt ↔ t = incOffset u gs k + gs[k]'hk_lt := by omega
  simp only [hiff1, hiff2]

/-- Exact characterization of minimal co-occurrences of `incQ` in `incStringPad u gs padLen`:
they are precisely the `2 * gs.length - 1` consecutive alternating pairs
`[off k + 1, off k + gs[k]]` (`k < gs.length`) and `[off k + gs[k], off (k + 1) + 1]`
(`k + 1 < gs.length`). -/
theorem isMinimal_incStringPad_iff {u : ℕ} {gs : List ℕ} (hgs : ∀ g ∈ gs, 2 ≤ g)
    (padLen : ℕ) (a b : ℕ) :
    IsMinimal (incStringPad u gs padLen) incQ a b ↔
      (∃ (k : ℕ) (hk : k < gs.length),
        a = incOffset u gs k + 1 ∧ b = incOffset u gs k + gs[k]'hk) ∨
      (∃ (k : ℕ) (hk : k + 1 < gs.length),
        a = incOffset u gs k + gs[k]'(by omega) ∧ b = incOffset u gs (k + 1) + 1) := by
  let S := incStringPad u gs padLen
  have hlen := incStringPad_length (u := u) hgs padLen
  have hQne : incQ.Nonempty := ⟨.A, by simp [incQ]⟩
  have hA : IncAlpha.A ∈ incQ := by simp [incQ]
  have hB : IncAlpha.B ∈ incQ := by simp [incQ]
  have hcharA : ∀ k (hk : k < gs.length), charAt S (incOffset u gs k + 1) = some .A := by
    intro k hk
    have hgk := hgs (gs[k]'hk) (List.getElem_mem hk)
    rw [charAt_incStringPad_gadget hgs padLen hk (by omega) (by omega),
      charAt_incGadget hgk (by omega) (by omega)]
    simp
  have hcharB : ∀ k (hk : k < gs.length), charAt S (incOffset u gs k + gs[k]'hk) = some .B := by
    intro k hk
    have hgk := hgs (gs[k]'hk) (List.getElem_mem hk)
    rw [charAt_incStringPad_gadget hgs padLen hk (by omega) (by omega),
      charAt_incGadget hgk (by omega) (by omega)]
    simp [show gs[k]'hk ≠ 1 by omega]
  constructor
  · intro hmin
    have hco := hmin.isCoOccurrence
    have ha1 := hco.one_le_left
    have hab := hco.left_le_right
    have hb_len := hco.right_le_length
    have hlt := hco.lt_of_two_le_card (by rw [incQ_card])
    obtain ⟨ca, hcaQ, hca_at, hca_uniq⟩ := hmin.isLeftMinimal.left_char_mem_and_unique hQne
    obtain ⟨cb, hcbQ, hcb_at, hcb_uniq⟩ := hmin.right_char_mem_and_unique hQne
    have ha_le_off : a ≤ incOffset u gs gs.length := by
      by_contra hgt
      have hpad := charAt_incStringPad_tail (u := u) (t := a) hgs padLen (by omega) (by omega)
      rw [hca_at] at hpad
      simp only [incQ, mem_insert, mem_singleton] at hcaQ
      rcases hcaQ with rfl | rfl <;> simp at hpad
    have hb_le_off : b ≤ incOffset u gs gs.length := by
      by_contra hgt
      have hpad := charAt_incStringPad_tail (u := u) (t := b) hgs padLen (by omega) (by omega)
      rw [hcb_at] at hpad
      simp only [incQ, mem_insert, mem_singleton] at hcbQ
      rcases hcbQ with rfl | rfl <;> simp at hpad
    obtain ⟨ka, hka, hka1, hka2, hcha⟩ :=
      incStringPad_pos_of_A_or_B hgs padLen ha1 (le_trans hab hb_len) ha_le_off
    obtain ⟨kb, hkb, hkb1, hkb2, hchb⟩ :=
      incStringPad_pos_of_A_or_B hgs padLen (by omega) hb_len hb_le_off
    have hca_ne_cb : ca ≠ cb := fun heq => hca_uniq b (by omega) le_rfl (heq ▸ hcb_at)
    have hcases : (ca = .A ∧ cb = .B) ∨ (ca = .B ∧ cb = .A) := by
      simp only [incQ, mem_insert, mem_singleton] at hcaQ hcbQ
      rcases hcaQ with rfl | rfl <;> rcases hcbQ with rfl | rfl
      · exact absurd rfl hca_ne_cb
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hca_ne_cb
    have hka_le_kb : ka ≤ kb := by
      by_contra hgt
      have hmo := incOffset_mono (u := u) hgs (by omega : kb + 1 ≤ ka) (by omega)
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha_eq : a = incOffset u gs ka + 1 := by
        rw [hca_at] at hcha; split_ifs at hcha <;> simp at hcha; assumption
      have hb_eq : b = incOffset u gs kb + gs[kb]'hkb := by
        rw [hcb_at] at hchb; split_ifs at hchb <;> simp at hchb; assumption
      have hkeq : ka = kb := by
        by_contra hne
        have hka_succ := incOffset_succ u gs hka
        have hmo := incOffset_mono (u := u) hgs (by omega : ka + 1 ≤ kb) (by omega)
        have hgk := hgs (gs[ka]'hka) (List.getElem_mem hka)
        exact hcb_uniq (incOffset u gs ka + gs[ka]'hka) (by omega) (by omega) (hcharB ka hka)
      subst hkeq
      exact Or.inl ⟨ka, hka, ha_eq, hb_eq⟩
    · have ha_eq : a = incOffset u gs ka + gs[ka]'hka := by
        rw [hca_at] at hcha; split_ifs at hcha <;> simp at hcha; assumption
      have hb_eq : b = incOffset u gs kb + 1 := by
        rw [hcb_at] at hchb; split_ifs at hchb <;> simp at hchb; assumption
      have hka_lt_kb : ka < kb := by
        by_contra hle
        have hkeq : ka = kb := by omega
        subst hkeq
        have hgk := hgs (gs[ka]'hka) (List.getElem_mem hka)
        omega
      have hkb_eq : kb = ka + 1 := by
        by_contra hne
        have hlt_k : ka + 1 < kb := by omega
        have hst := incOffset_strictMono (u := u) hgs hlt_k (by omega)
        have hka_succ := incOffset_succ u gs hka
        exact hcb_uniq (incOffset u gs (ka + 1) + 1) (by omega) (by omega)
          (hcharA (ka + 1) (by omega))
      subst hkb_eq
      exact Or.inr ⟨ka, hkb, ha_eq, hb_eq⟩
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · have hgk := hgs (gs[k]'hk) (List.getElem_mem hk)
      have hsucc := incOffset_succ u gs hk
      have hmo := incOffset_mono (u := u) hgs (by omega : k + 1 ≤ gs.length) le_rfl
      rw [isMinimal_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [isCoOccurrence_iff]
        refine ⟨by omega, by omega, by rw [hlen]; omega, fun c hc => ?_⟩
        simp only [incQ, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨incOffset u gs k + 1, le_rfl, by omega, hcharA k hk⟩
        · exact ⟨incOffset u gs k + gs[k]'hk, by omega, le_rfl, hcharB k hk⟩
      · intro hco
        obtain ⟨t, ht1, ht2, htA⟩ := hco.exists_charAt hA
        have ht_eq : t = incOffset u gs k + (t - incOffset u gs k) := by omega
        rw [ht_eq, charAt_incStringPad_gadget hgs padLen hk (by omega) (by omega),
          charAt_incGadget hgk (by omega) (by omega)] at htA
        split_ifs at htA <;> simp at htA; omega
      · intro hco
        obtain ⟨t, ht1, ht2, htB⟩ := hco.exists_charAt hB
        have ht_eq : t = incOffset u gs k + (t - incOffset u gs k) := by omega
        rw [ht_eq, charAt_incStringPad_gadget hgs padLen hk (by omega) (by omega),
          charAt_incGadget hgk (by omega) (by omega)] at htB
        split_ifs at htB <;> simp at htB; omega
    · have hk0 : k < gs.length := by omega
      have hgk := hgs (gs[k]'hk0) (List.getElem_mem hk0)
      have hgk1 := hgs (gs[k + 1]'hk) (List.getElem_mem hk)
      have hsucc := incOffset_succ u gs hk0
      have hsucc1 := incOffset_succ u gs hk
      have hmo := incOffset_mono (u := u) hgs (by omega : (k + 1) + 1 ≤ gs.length) le_rfl
      have hmid_pad : ∀ t, incOffset u gs k + gs[k]'hk0 < t → t ≤ incOffset u gs (k + 1) →
          charAt S t = some .pad := by
        intro t ht1 ht2
        have ht_eq : t = incOffset u gs k + (t - incOffset u gs k) := by omega
        rw [ht_eq, charAt_incStringPad_gadget hgs padLen hk0 (by omega) (by omega),
          charAt_incGadget hgk (by omega) (by omega)]
        have h1 : t - incOffset u gs k ≠ 1 := by omega
        have h2 : t - incOffset u gs k ≠ gs[k]'hk0 := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [isMinimal_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [isCoOccurrence_iff]
        refine ⟨by omega, by omega, by rw [hlen]; omega, fun c hc => ?_⟩
        simp only [incQ, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨incOffset u gs (k + 1) + 1, by omega, le_rfl, hcharA (k + 1) hk⟩
        · exact ⟨incOffset u gs k + gs[k]'hk0, le_rfl, by omega, hcharB k hk0⟩
      · intro hco
        obtain ⟨t, ht1, ht2, htB⟩ := hco.exists_charAt hB
        by_cases hte : t = incOffset u gs (k + 1) + 1
        · subst hte; rw [hcharA (k + 1) hk] at htB; simp at htB
        · rw [hmid_pad t (by omega) (by omega)] at htB; simp at htB
      · intro hco
        obtain ⟨t, ht1, ht2, htA⟩ := hco.exists_charAt hA
        by_cases hts : t = incOffset u gs k + gs[k]'hk0
        · subst hts; rw [hcharB k hk0] at htA; simp at htA
        · rw [hmid_pad t (by omega) (by omega)] at htA; simp at htA

/-- Auxiliary: counting occurrences of `w` in `gs` via `Finset.range gs.length`. -/
theorem sum_range_getElem_eq_count (l : List ℕ) (target : ℕ) :
    (∑ k ∈ Finset.range l.length, if l.getD k 0 = target then (1 : ℤ) else 0) =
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

/-- Exact `delta` evaluation on `U = [2, u]` and sparsity bound for `incStringPad u gs padLen`
(`main.tex:314-346`, works for any gadget list `gs` with entries in `[2, u]` and any
trailing padding `padLen`). -/
theorem incStringPad_delta_and_paramD {u : ℕ} {gs : List ℕ}
    (hgs : ∀ g ∈ gs, 2 ≤ g ∧ g ≤ u) (padLen : ℕ) :
    (∀ w, 2 ≤ w → w ≤ u → delta (incStringPad u gs padLen) incQ w = (gs.count w : ℤ)) ∧
    gs.toFinset.card ≤ paramD (incStringPad u gs padLen) incQ ∧
    paramD (incStringPad u gs padLen) incQ ≤ 2 * gs.toFinset.card + 2 ∧
    (incStringPad u gs padLen).length ≤ 2 * u * gs.length + padLen := by
  cases gs with
  | nil =>
    have hnum0 : numMinimal (incStringPad u [] padLen) incQ = 0 := by
      rw [numMinimal_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_minimalSet, isMinimal_incStringPad_iff (fun g hg => (hgs g hg).1) padLen] at hp
      rcases hp with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> simp at hk
    have hZ : nonzeroSet (incStringPad u [] padLen) incQ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases mem_nonzeroSet.mp hw with ⟨hw2, _, hne⟩
      rw [delta_eq_sum_minimal _ hw2, hnum0] at hne
      simp at hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw2 _
      rw [delta_eq_sum_minimal _ hw2, hnum0]
      simp
    · simp [paramD_eq_card, hZ]
    · simp [paramD_eq_card, hZ]
    · rw [incStringPad_length (fun g hg => (hgs g hg).1) padLen]
      simp [incOffset]
  | cons g0 gs' =>
    let gs := g0 :: gs'
    let S := incStringPad u gs padLen
    have hgs2 : ∀ g ∈ gs, 2 ≤ g := fun g hg => (hgs g hg).1
    have hgsu : ∀ g ∈ gs, g ≤ u := fun g hg => (hgs g hg).2
    have hlen_le : S.length ≤ 2 * u * gs.length + padLen := by
      rw [incStringPad_length hgs2 padLen]
      have := incOffset_le_two_mul (u := u) hgsu
      omega
    have hnext_gt_u : ∀ i (hi : i < numMinimal S incQ),
        u < intervalLen (minLeft S incQ i) (minRight S incQ (i + 1)) := by
      intro i hi
      have hmin := isMinimal_minLeft_minRight S incQ hi
      rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin with
          ⟨k, hk, hl, hr⟩ | ⟨k, hk, hl, hr⟩
      · by_cases hsucc : k + 1 < gs.length
        · have hge_next : incOffset u gs (k + 1) + 1 ≤ minRight S incQ (i + 1) := by
            by_cases hi1 : i + 1 < numMinimal S incQ
            · have hmin1 := isMinimal_minLeft_minRight S incQ hi1
              have hrlt : minRight S incQ i < minRight S incQ (i + 1) :=
                minRight_lt_succ S incQ hi
              rw [hr] at hrlt
              rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin1 with
                  ⟨k', hk', _, hr'⟩ | ⟨k', hk', _, hr'⟩
              · have hkk' : k < k' := by
                  by_contra hle
                  by_cases heq : k' = k
                  · subst heq; omega
                  · have hmo := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                    have hsk' := incOffset_succ u gs hk'
                    omega
                have hmo := incOffset_mono (u := u) hgs2 (by omega : k + 1 ≤ k') (by omega)
                have hgk' := hgs2 (gs[k']'hk') (List.getElem_mem hk')
                omega
              · have hkk' : k ≤ k' := by
                  by_contra hgt
                  have hmo := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                  have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
                  omega
                have hmo := incOffset_mono (u := u) hgs2 (by omega : k + 1 ≤ k' + 1) (by omega)
                omega
            · rw [minRight_of_ge S incQ (i := i + 1) (by omega), incStringPad_length hgs2 padLen]
              have hmo := incOffset_mono (u := u) hgs2 (by omega : k + 1 ≤ gs.length) le_rfl
              omega
          have hsk := incOffset_succ u gs hk
          have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
          rw [hl, intervalLen_of_le (by omega)]
          omega
        · have hlast : ¬ i + 1 < numMinimal S incQ := by
            intro hi1
            have hmin1 := isMinimal_minLeft_minRight S incQ hi1
            have hrlt := minRight_lt_succ S incQ hi
            rw [hr] at hrlt
            rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin1 with
                ⟨k', hk', _, hr'⟩ | ⟨k', hk', _, hr'⟩
            · by_cases heq : k' = k
              · subst heq; omega
              · have hmo := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                have hsk' := incOffset_succ u gs hk'
                omega
            · have hmo := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
              have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
              omega
          rw [hl, minRight_of_ge S incQ (i := i + 1) (by omega), incStringPad_length hgs2 padLen]
          have hkeq : k + 1 = gs.length := by omega
          have hsk := incOffset_succ u gs hk
          have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
          rw [← hkeq, hsk, intervalLen_of_le (by omega)]
          omega
      · have hsk := incOffset_succ u gs (by omega : k < gs.length)
        have hrlt := minRight_lt_succ S incQ hi
        rw [hl, intervalLen_of_le (by omega)]
        omega
    have hdelta_U : ∀ w, 2 ≤ w → w ≤ u → delta S incQ w = (gs.count w : ℤ) := by
      intro w hw2 hwu
      rw [delta_eq_sum_minimal S hw2]
      have hdrop : ∑ i ∈ Finset.range (numMinimal S incQ),
          ((if intervalLen (minLeft S incQ i) (minRight S incQ i) = w then (1 : ℤ) else 0) -
           (if intervalLen (minLeft S incQ i) (minRight S incQ (i + 1)) = w then 1 else 0)) =
          ∑ i ∈ Finset.range (numMinimal S incQ),
            if intervalLen (minLeft S incQ i) (minRight S incQ i) = w then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hgt := hnext_gt_u i (Finset.mem_range.mp hi)
        simp [show intervalLen (minLeft S incQ i) (minRight S incQ (i + 1)) ≠ w by omega]
      rw [hdrop, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_eq : ((Finset.range (numMinimal S incQ)).filter
          (fun i => intervalLen (minLeft S incQ i) (minRight S incQ i) = w)).card =
          ((Finset.range gs.length).filter (fun k => gs.getD k 0 = w)).card := by
        symm
        refine Finset.card_bij
          (fun k hk =>
            Classical.choose (exists_index_of_isMinimal (S := S) (Q := incQ)
              ((isMinimal_incStringPad_iff hgs2 padLen _ _).mpr
                (Or.inl ⟨k, (mem_range.mp (mem_filter.mp hk).1), rfl, rfl⟩)))) ?_ ?_ ?_
        · intro k hk
          have hk' : k < gs.length := mem_range.mp (mem_filter.mp hk).1
          have hkw : gs.getD k 0 = w := (mem_filter.mp hk).2
          have hget : gs.getD k 0 = gs[k]'hk' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
          have hspec := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := incQ)
            ((isMinimal_incStringPad_iff hgs2 padLen _ _).mpr (Or.inl ⟨k, hk', rfl, rfl⟩)))
          rw [mem_filter, mem_range]
          refine ⟨hspec.1, ?_⟩
          have hgk := hgs2 (gs[k]'hk') (List.getElem_mem hk')
          rw [hspec.2.1, hspec.2.2, intervalLen_of_le (by omega)]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : k₁ < gs.length := mem_range.mp (mem_filter.mp hk₁).1
          have hk₂' : k₂ < gs.length := mem_range.mp (mem_filter.mp hk₂).1
          have hs₁ := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := incQ)
            ((isMinimal_incStringPad_iff hgs2 padLen _ _).mpr (Or.inl ⟨k₁, hk₁', rfl, rfl⟩)))
          have hs₂ := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := incQ)
            ((isMinimal_incStringPad_iff hgs2 padLen _ _).mpr (Or.inl ⟨k₂, hk₂', rfl, rfl⟩)))
          have hl_eq : incOffset u gs k₁ + 1 = incOffset u gs k₂ + 1 := by
            rw [← hs₁.2.1, ← hs₂.2.1, heq]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := incOffset_strictMono (u := u) hgs2 hlt (by omega); omega
          · have := incOffset_strictMono (u := u) hgs2 hgt (by omega); omega
        · intro i hi
          rw [mem_filter, mem_range] at hi
          have hmin := isMinimal_minLeft_minRight S incQ hi.1
          rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin with
              ⟨k, hk, hl, hr⟩ | ⟨k, hk, hl, hr⟩
          · have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
            have hget : gs.getD k 0 = gs[k]'hk := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            have hlen_w : gs[k]'hk = w := by
              have h1 := hi.2
              rw [hl, hr, intervalLen_of_le (by omega)] at h1
              omega
            refine ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, by omega⟩, ?_⟩
            have hs := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := incQ)
              ((isMinimal_incStringPad_iff hgs2 padLen _ _).mpr (Or.inl ⟨k, hk, rfl, rfl⟩)))
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := minLeft_strictMono S incQ hlt hi.1; omega
            · have := minLeft_strictMono S incQ hgt hs.1; omega
          · exfalso
            have hsk := incOffset_succ u gs (by omega : k < gs.length)
            have h1 := hi.2
            rw [hl, hr, intervalLen_of_le (by omega)] at h1
            omega
      rw [hcard_eq, ← sum_range_getElem_eq_count gs w, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hlow : gs.toFinset.card ≤ paramD S incQ := by
      rw [paramD_eq_card]
      refine Finset.card_le_card fun e he => ?_
      have he_mem : e ∈ gs := List.mem_toFinset.mp he
      have heb := hgs e he_mem
      rw [mem_nonzeroSet]
      have hlen_ge : e ≤ S.length := by
        rw [incStringPad_length hgs2 padLen]
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hsk := incOffset_succ u gs hk
        have hmo := incOffset_mono (u := u) hgs2 (by omega : k + 1 ≤ gs.length) le_rfl
        omega
      refine ⟨heb.1, hlen_ge, ?_⟩
      rw [hdelta_U e heb.1 heb.2]
      have hpos : 0 < gs.count e := List.count_pos_iff.mpr he_mem
      omega
    have hupp : paramD S incQ ≤ 2 * gs.toFinset.card + 2 := by
      rw [paramD_eq_card]
      let lastVal := gs.getD (gs.length - 1) 0 + u + 1 + padLen
      let cover : Finset ℕ :=
        gs.toFinset ∪ (gs.toFinset.image (fun g => g + u + 1)) ∪ {u + 2, lastVal}
      have hsub : nonzeroSet S incQ ⊆ cover := by
        intro w hw
        rcases mem_nonzeroSet.mp hw with ⟨hw2, _, hne⟩
        have hex_i : ∃ i < numMinimal S incQ,
            intervalLen (minLeft S incQ i) (minRight S incQ i) = w ∨
            intervalLen (minLeft S incQ i) (minRight S incQ (i + 1)) = w := by
          by_contra hall
          push Not at hall
          rw [delta_eq_sum_minimal S hw2] at hne
          apply hne
          refine Finset.sum_eq_zero fun i hi => ?_
          have h := hall i (mem_range.mp hi)
          simp [h.1, h.2]
        rcases hex_i with ⟨i, hi, hlen1 | hlen2⟩
        · rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp
              (isMinimal_minLeft_minRight S incQ hi) with ⟨k, hk, hl, hr⟩ | ⟨k, hk, hl, hr⟩
          · have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
            rw [hl, hr, intervalLen_of_le (by omega)] at hlen1
            simp only [cover, mem_union, List.mem_toFinset]
            left; left
            have : w = gs[k]'hk := by omega
            rw [this]
            exact List.getElem_mem hk
          · have hsk := incOffset_succ u gs (by omega : k < gs.length)
            rw [hl, hr, intervalLen_of_le (by omega)] at hlen1
            simp only [cover, mem_union, mem_insert, mem_singleton]
            right; left; omega
        · have hmin := isMinimal_minLeft_minRight S incQ hi
          rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin with
              ⟨k, hk, hl, hr⟩ | ⟨k, hk, hl, hr⟩
          · by_cases hsucc : k + 1 < gs.length
            · have hr_next : minRight S incQ (i + 1) = incOffset u gs (k + 1) + 1 := by
                have hmin_t2 : IsMinimal S incQ (incOffset u gs k + gs[k]'hk)
                    (incOffset u gs (k + 1) + 1) :=
                  (isMinimal_incStringPad_iff hgs2 padLen _ _).mpr (Or.inr ⟨k, hsucc, rfl, rfl⟩)
                obtain ⟨j, hj, _, hrj⟩ := exists_index_of_isMinimal hmin_t2
                have hij : i < j := by
                  by_contra hle
                  have hmo := minRight_mono S incQ (by omega : j ≤ i)
                  have hsk := incOffset_succ u gs hk
                  omega
                have hle1 : minRight S incQ (i + 1) ≤ incOffset u gs (k + 1) + 1 := by
                  rw [← hrj]; exact minRight_mono S incQ (by omega)
                have hi1 : i + 1 < numMinimal S incQ := by omega
                have hge1 : incOffset u gs (k + 1) + 1 ≤ minRight S incQ (i + 1) := by
                  have hmin1 := isMinimal_minLeft_minRight S incQ hi1
                  have hrlt := minRight_lt_succ S incQ hi
                  rw [hr] at hrlt
                  rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin1 with
                      ⟨k', hk', _, hr'⟩ | ⟨k', hk', _, hr'⟩
                  · have hkk' : k < k' := by
                      by_contra hle
                      by_cases heq : k' = k
                      · subst heq; omega
                      · have hsk' := incOffset_succ u gs hk'
                        have := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                        omega
                    have := incOffset_mono (u := u) hgs2 (by omega : k + 1 ≤ k') (by omega)
                    have := hgs2 (gs[k']'hk') (List.getElem_mem hk')
                    omega
                  · have hkk' : k ≤ k' := by
                      by_contra hgt
                      have := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                      have := hgs2 (gs[k]'hk) (List.getElem_mem hk)
                      omega
                    have := incOffset_mono (u := u) hgs2 (by omega : k + 1 ≤ k' + 1) (by omega)
                    omega
                omega
              have hsk := incOffset_succ u gs hk
              have hgk := hgs2 (gs[k]'hk) (List.getElem_mem hk)
              rw [hl, hr_next, intervalLen_of_le (by omega)] at hlen2
              simp only [cover, mem_union, mem_image, List.mem_toFinset]
              left; right
              exact ⟨gs[k]'hk, List.getElem_mem hk, by omega⟩
            · have hkeq : k = gs.length - 1 := by omega
              have hlast : numMinimal S incQ ≤ i + 1 := by
                by_contra hlt
                have hi1 : i + 1 < numMinimal S incQ := by omega
                have hmin1 := isMinimal_minLeft_minRight S incQ hi1
                have hrlt := minRight_lt_succ S incQ hi
                rw [hr] at hrlt
                rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin1 with
                    ⟨k', hk', _, hr'⟩ | ⟨k', hk', _, hr'⟩
                · by_cases heq : k' = k
                  · subst heq; omega
                  · have hsk' := incOffset_succ u gs hk'
                    have := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                    omega
                · have := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k) (by omega)
                  have := hgs2 (gs[k]'hk) (List.getElem_mem hk)
                  omega
              rw [hl, minRight_of_ge S incQ (i := i + 1) hlast,
                incStringPad_length hgs2 padLen] at hlen2
              have hsk := incOffset_succ u gs hk
              have hlen_eq : gs.length = k + 1 := by omega
              have hget : gs.getD (gs.length - 1) 0 = gs[k]'hk := by
                rw [← hkeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
              rw [hlen_eq, hsk, intervalLen_of_le (by omega)] at hlen2
              simp only [cover, lastVal, hget, mem_union, mem_insert, mem_singleton]
              right; right; omega
          · have hr_next : minRight S incQ (i + 1) = incOffset u gs (k + 1) + gs[k + 1]'hk := by
              have hmin_t1 : IsMinimal S incQ (incOffset u gs (k + 1) + 1)
                  (incOffset u gs (k + 1) + gs[k + 1]'hk) :=
                (isMinimal_incStringPad_iff hgs2 padLen _ _).mpr (Or.inl ⟨k + 1, hk, rfl, rfl⟩)
              obtain ⟨j, hj, _, hrj⟩ := exists_index_of_isMinimal hmin_t1
              have hgk1 := hgs2 (gs[k + 1]'hk) (List.getElem_mem hk)
              have hij : i < j := by
                by_contra hle
                have hmo := minRight_mono S incQ (by omega : j ≤ i)
                omega
              have hle1 : minRight S incQ (i + 1) ≤ incOffset u gs (k + 1) + gs[k + 1]'hk := by
                rw [← hrj]; exact minRight_mono S incQ (by omega)
              have hi1 : i + 1 < numMinimal S incQ := by omega
              have hge1 : incOffset u gs (k + 1) + gs[k + 1]'hk ≤ minRight S incQ (i + 1) := by
                have hmin1 := isMinimal_minLeft_minRight S incQ hi1
                have hrlt := minRight_lt_succ S incQ hi
                rw [hr] at hrlt
                rcases (isMinimal_incStringPad_iff hgs2 padLen _ _).mp hmin1 with
                    ⟨k', hk', _, hr'⟩ | ⟨k', hk', _, hr'⟩
                · have hkk' : k + 1 ≤ k' := by
                    by_contra hlt'
                    have hsk' := incOffset_succ u gs hk'
                    have := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k + 1) (by omega)
                    omega
                  by_cases heq : k' = k + 1
                  · subst heq; omega
                  · have hsk1 := incOffset_succ u gs hk
                    have := incOffset_mono (u := u) hgs2 (by omega : (k + 1) + 1 ≤ k') (by omega)
                    have := hgs2 (gs[k']'hk') (List.getElem_mem hk')
                    omega
                · have hkk' : k + 1 ≤ k' := by
                    by_contra hlt'
                    have := incOffset_mono (u := u) hgs2 (by omega : k' + 1 ≤ k + 1) (by omega)
                    omega
                  have hsk1 := incOffset_succ u gs hk
                  have := incOffset_mono (u := u) hgs2 (by omega : (k + 1) + 1 ≤ k' + 1) (by omega)
                  omega
              omega
            have hsk := incOffset_succ u gs (by omega : k < gs.length)
            have hgk1 := hgs2 (gs[k + 1]'hk) (List.getElem_mem hk)
            rw [hl, hr_next, intervalLen_of_le (by omega)] at hlen2
            simp only [cover, mem_union, mem_image, List.mem_toFinset]
            left; right
            exact ⟨gs[k + 1]'hk, List.getElem_mem hk, by omega⟩
      have hcard_cov : cover.card ≤ 2 * gs.toFinset.card + 2 := by
        calc cover.card
            ≤ (gs.toFinset ∪ gs.toFinset.image (fun g => g + u + 1)).card +
                ({u + 2, lastVal} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ gs.toFinset.card + (gs.toFinset.image (fun g => g + u + 1)).card +
                ({u + 2, lastVal} : Finset ℕ).card := by
                have := Finset.card_union_le gs.toFinset
                  (gs.toFinset.image (fun g => g + u + 1))
                omega
          _ ≤ gs.toFinset.card + gs.toFinset.card + 2 := by
                have h1 := Finset.card_image_le (s := gs.toFinset) (f := fun g => g + u + 1)
                have h2 : ({u + 2, lastVal} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                omega
          _ = 2 * gs.toFinset.card + 2 := by ring
      exact le_trans (Finset.card_le_card hsub) hcard_cov
    exact ⟨hdelta_U, hlow, hupp, hlen_le⟩

/-- **Lemma 5** (`lem:increment_gadget`, `main.tex:314-346`):
For distinct `e₁, ..., e_m ∈ [2, u]` and positive multiplicities `c₁, ..., c_m > 0`, concatenating
`c_i` copies of `G_{e_i}` gives `delta(e_i) = c_i`, `delta(e) = 0` on `[2, u] \ E`,
`m ≤ d ≤ 8 * m`, and `n ≤ 2 * u * ∑ c_i`. -/
theorem increment_gadget_lemma {u : ℕ} (runs : List (ℕ × ℕ))
    (hE_nd : (runs.map Prod.fst).Nodup)
    (hE_range : ∀ p ∈ runs, 2 ≤ p.1 ∧ p.1 ≤ u)
    (hc_pos : ∀ p ∈ runs, 0 < p.2) :
    let gs := (runs.map (fun p => List.replicate p.2 p.1)).flatten
    let S := incString u gs
    let E := (runs.map Prod.fst).toFinset
    (∀ p ∈ runs, delta S incQ p.1 = (p.2 : ℤ)) ∧
    (∀ e, 2 ≤ e → e ≤ u → e ∉ E → delta S incQ e = 0) ∧
    E.card ≤ paramD S incQ ∧
    paramD S incQ ≤ 8 * E.card ∧
    S.length ≤ 2 * u * (runs.map Prod.snd).sum := by
  intro gs S E
  have hgs_mem : ∀ g, g ∈ gs ↔ g ∈ E := by
    intro g
    simp only [gs, E, List.mem_flatten, List.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨l, ⟨p, hp, rfl⟩, hg⟩
      have hgp := List.eq_of_mem_replicate hg
      exact ⟨p, hp, hgp.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨List.replicate p.2 p.1, ⟨p, hp, rfl⟩,
        List.mem_replicate.mpr ⟨Nat.ne_of_gt (hc_pos p hp), rfl⟩⟩
  have hgs_valid : ∀ g ∈ gs, 2 ≤ g ∧ g ≤ u := by
    intro g hg
    have hgE := (hgs_mem g).mp hg
    simp only [E, List.mem_toFinset, List.mem_map] at hgE
    rcases hgE with ⟨p, hp, rfl⟩
    exact hE_range p hp
  have hgs_toFin : gs.toFinset = E := by
    ext g; simp [hgs_mem]
  have hgs_len : gs.length = (runs.map Prod.snd).sum := by
    simp only [gs, List.length_flatten, List.map_map]
    congr 1; ext p; simp
  have hgs_count : ∀ e, gs.count e =
      match runs.find? (fun p => decide (p.1 = e)) with
      | some p => p.2
      | none => 0 := by
    intro e
    clear S E hgs_mem hgs_valid hgs_toFin hgs_len hc_pos hE_range
    induction runs with
    | nil => simp [gs]
    | cons a t ih =>
      rw [List.map_cons, List.nodup_cons] at hE_nd
      simp only [gs, List.map_cons, List.flatten_cons, List.count_append, List.count_replicate,
        List.find?_cons]
      by_cases hae : a.1 = e
      · subst hae
        have hnot : ∀ l ∈ t.map (fun p => List.replicate p.2 p.1), a.1 ∉ l := by
          intro l hl
          rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
          intro hmem
          have hpa := List.eq_of_mem_replicate hmem
          exact hE_nd.1 (List.mem_map.mpr ⟨p, hp, hpa.symm⟩)
        have hcount_rest : (t.map (fun p => List.replicate p.2 p.1)).flatten.count a.1 = 0 :=
          List.count_eq_zero.mpr (by
            simp only [List.mem_flatten, not_exists, not_and]
            exact fun l hl => hnot l hl)
        simp [hcount_rest]
      · simp only [hae, decide_false, ↓reduceIte, beq_iff_eq, zero_add]
        exact ih hE_nd.2
  obtain ⟨hdelta, hlow, hupp, hlen⟩ := incStringPad_delta_and_paramD hgs_valid 0
  rw [hgs_toFin] at hlow hupp
  rw [hgs_len, add_zero] at hlen
  dsimp only [S, incString]
  refine ⟨?_, ?_, hlow, ?_, hlen⟩
  · intro p hp
    have hpr := hE_range p hp
    rw [hdelta p.1 hpr.1 hpr.2, hgs_count p.1]
    obtain ⟨q, hq⟩ : ∃ q, runs.find? (fun r => decide (r.1 = p.1)) = some q :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨p, hp, by simp⟩)
    have hq_mem : q ∈ runs := List.mem_of_find?_eq_some hq
    have hq_fst : q.1 = p.1 := by simpa using List.find?_some hq
    have hqp : q = p := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq_mem
      have hij : j = i := by
        have hmap : (runs.map Prod.fst)[j]'(by simp [hj]) =
            (runs.map Prod.fst)[i]'(by simp [hi]) := by simpa using hq_fst
        exact (List.Nodup.getElem_inj_iff hE_nd).mp hmap
      subst hij; rfl
    rw [hq, hqp]
  · intro e he1 he2 hnotE
    rw [hdelta e he1 he2, hgs_count e]
    have hnone : runs.find? (fun p => decide (p.1 = e)) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp only [decide_eq_true_eq]
      intro hpe
      exact hnotE (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hpe⟩))
    rw [hnone]; rfl
  · cases hE0 : E.card with
    | zero =>
      have hnil : runs = [] := by
        cases runs with
        | nil => rfl
        | cons a t =>
          have : a.1 ∈ E := List.mem_toFinset.mpr (by simp)
          have := Finset.card_pos.mpr ⟨a.1, this⟩
          omega
      have hgs0 : gs = [] := by simp [gs, hnil]
      have hnum0 : numMinimal (incStringPad u gs 0) incQ = 0 := by
        rw [numMinimal_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_minimalSet, isMinimal_incStringPad_iff (fun g hg => (hgs_valid g hg).1) 0] at hp
        rcases hp with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> simp [hgs0] at hk
      have hZ0 : nonzeroSet (incStringPad u gs 0) incQ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases mem_nonzeroSet.mp hw with ⟨hw2, _, hne⟩
        rw [delta_eq_sum_minimal _ hw2, hnum0] at hne
        simp at hne
      simp [paramD_eq_card, hZ0]
    | succ m => omega

/-! ## Part 2: Section 4.2 — `Ω(d)` Space Lower Bound (`main.tex:348-359`) -/

/-- Sequence encoding string `S(P)` of Section 4.2 (`main.tex:351`), padded with `.pad` to fixed
length `N = 2 * u * u * (m - 1)` for `P : Fin (m - 1) → Fin (u - 1)` (`2 ≤ m ≤ u`). -/
def spaceDString (u m : ℕ) (P : Fin (m - 1) → Fin (u - 1)) : List IncAlpha :=
  let gs := ((List.finRange (m - 1)).map
    (fun i => List.replicate ((P i).val + 2) (i.val + 2))).flatten
  let rawLen := incOffset u gs gs.length
  incStringPad u gs (2 * u * u * (m - 1) - rawLen)

/-- **Section 4.2 / Theorem 1(b) space lower bound** (`main.tex:129,348-359`):
For any `2 ≤ m ≤ u`, every static `B`-bit representation (in particular any `Cslib.CellProbe.Mem`
with `cells * wordBits = B`) supporting `lmco` OR `co` queries on strings of length
`N = 2 * u² * (m - 1)` with `q = 2` and `d ≤ 8 * (m - 1)` satisfies
`(u - 1) ^ (m - 1) ≤ 2 ^ B` (i.e., `B ≥ (m - 1) log₂(u - 1) = Ω(d log u)` bits, or `Ω(d)` words). -/
theorem space_lower_bound_d {u m B : ℕ} (hm : 2 ≤ m) (hmu : m ≤ u)
    (enc : List IncAlpha → Fin (2 ^ B))
    (dec : Fin (2 ^ B) → ℕ → ℕ)
    (hcorrect :
      (∀ S : List IncAlpha, S.length = 2 * u * u * (m - 1) →
        paramD S incQ ≤ 8 * (m - 1) →
        ∀ w ≤ S.length, dec (enc S) w = lmco S incQ w) ∨
      (∀ S : List IncAlpha, S.length = 2 * u * u * (m - 1) →
        paramD S incQ ≤ 8 * (m - 1) →
        ∀ w ≤ S.length, dec (enc S) w = co S incQ w)) :
    (u - 1) ^ (m - 1) ≤ 2 ^ B := by
  let N := 2 * u * u * (m - 1)
  have hprop : ∀ P : Fin (m - 1) → Fin (u - 1),
      (spaceDString u m P).length = N ∧
      paramD (spaceDString u m P) incQ ≤ 8 * (m - 1) ∧
      firstRightEndpoint (spaceDString u m P) incQ = 2 ∧
      ∀ i : Fin (m - 1), delta (spaceDString u m P) incQ (i.val + 2) = ((P i).val + 2 : ℤ) := by
    intro P
    let gs := ((List.finRange (m - 1)).map
      (fun i => List.replicate ((P i).val + 2) (i.val + 2))).flatten
    have hgs_valid : ∀ g ∈ gs, 2 ≤ g ∧ g ≤ u := by
      intro g hg
      simp only [gs, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hg
      rcases hg with ⟨_, ⟨i, rfl⟩, hg'⟩
      have hge := List.eq_of_mem_replicate hg'
      omega
    have hgs_len_le : gs.length ≤ u * (m - 1) := by
      simp only [gs, List.length_flatten, List.map_map]
      have hsum : ((List.finRange (m - 1)).map
          (fun i : Fin (m - 1) => (List.replicate ((P i).val + 2) (i.val + 2)).length)).sum ≤
          ((List.finRange (m - 1)).map (fun _ : Fin (m - 1) => u)).sum := by
        have hgen : ∀ (l : List (Fin (m - 1))) (f g : Fin (m - 1) → ℕ),
            (∀ x, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
          intro l f g hfg
          induction l with
          | nil => simp
          | cons a t ih => simp; have := hfg a; omega
        exact hgen _ _ _ fun i => by simp; omega
      have hconst : ((List.finRange (m - 1)).map (fun _ : Fin (m - 1) => u)).sum =
          (m - 1) * u := by
        have hgen : ∀ (l : List (Fin (m - 1))), (l.map (fun _ => u)).sum = l.length * u := by
          intro l; induction l with | nil => simp | cons a t _ => simp; ring
        rw [hgen, List.length_finRange]
      rw [hconst, Nat.mul_comm] at hsum
      exact hsum
    have hoff_le : incOffset u gs gs.length ≤ N := by
      have h1 := incOffset_le_two_mul (u := u) (fun g hg => (hgs_valid g hg).2)
      calc incOffset u gs gs.length
          ≤ 2 * u * gs.length := h1
        _ ≤ 2 * u * (u * (m - 1)) := Nat.mul_le_mul_left _ hgs_len_le
        _ = N := by dsimp only [N]; ring
    have hgs_fin_le : gs.toFinset.card ≤ m - 1 := by
      have hsub : gs.toFinset ⊆ (Finset.range (m - 1)).image (· + 2) := by
        intro g hg
        have hg' := List.mem_toFinset.mp hg
        simp only [gs, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hg'
        rcases hg' with ⟨_, ⟨i, rfl⟩, hmem⟩
        rw [List.eq_of_mem_replicate hmem]
        exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, rfl⟩
      calc gs.toFinset.card
          ≤ ((Finset.range (m - 1)).image (· + 2)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (m - 1)).card := Finset.card_image_le
        _ = m - 1 := Finset.card_range _
    obtain ⟨hdelta, _, hupp, _⟩ :=
      incStringPad_delta_and_paramD hgs_valid (N - incOffset u gs gs.length)
    have hcount : ∀ i : Fin (m - 1), gs.count (i.val + 2) = (P i).val + 2 := by
      intro i
      have hgen : ∀ (L : List (Fin (m - 1))), L.Nodup → i ∈ L →
          ((L.map (fun j => List.replicate ((P j).val + 2) (j.val + 2))).flatten).count
            (i.val + 2) = (P i).val + 2 := by
        intro L hnd hmem
        induction L with
        | nil => cases hmem
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_replicate]
          by_cases hai : a = i
          · subst hai
            have hrest0 :
                ((t.map (fun j => List.replicate ((P j).val + 2) (j.val + 2))).flatten).count
                  (a.val + 2) = 0 := by
              rw [List.count_eq_zero]
              simp only [List.mem_flatten, List.mem_map, not_exists, not_and]
              rintro _ ⟨j, hj, rfl⟩ hmem'
              have hval := List.eq_of_mem_replicate hmem'
              have : j = a := Fin.ext (by omega)
              exact hnd.1 (this ▸ hj)
            simp [hrest0]
          · have hne_val : a.val + 2 ≠ i.val + 2 := fun h => hai (Fin.ext (by omega))
            have hmem' : i ∈ t := by
              rcases List.mem_cons.mp hmem with rfl | ht
              · exact absurd rfl hai
              · exact ht
            simp only [beq_iff_eq, hne_val, ↓reduceIte, zero_add]
            exact ih hnd.2 hmem'
      exact hgen (List.finRange (m - 1)) (List.nodup_finRange _) (List.mem_finRange i)
    have hlen_eq : (spaceDString u m P).length = N := by
      change (incStringPad u gs (N - incOffset u gs gs.length)).length = N
      rw [incStringPad_length (fun g hg => (hgs_valid g hg).1)]
      omega
    have hr1 : firstRightEndpoint (spaceDString u m P) incQ = 2 := by
      have hgs_ne : 0 < gs.length := by
        have h0 : 0 < m - 1 := by omega
        have hc2 : gs.count 2 = (P ⟨0, h0⟩).val + 2 := by simpa using hcount ⟨0, h0⟩
        have hmem : 2 ∈ gs := List.count_pos_iff.mp (by omega)
        exact List.length_pos_of_mem hmem
      have hgs0 : gs[0]'hgs_ne = 2 := by
        have hhead : gs.head? = some 2 := by
          have hfin : (List.finRange (m - 1)).head? = some ⟨0, by omega⟩ := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
            congr 1; exact Fin.ext (by simp)
          cases hfr : List.finRange (m - 1) with
          | nil => rw [hfr] at hfin; simp at hfin
          | cons a t =>
            rw [hfr] at hfin
            have ha0 : a = ⟨0, by omega⟩ := Option.some.inj hfin
            subst ha0
            simp only [gs, hfr, List.map_cons, List.flatten_cons, List.replicate_succ,
              List.cons_append, List.head?_cons]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hgs_ne] at hhead
        exact Option.some.inj hhead
      have hmin1 : IsMinimal (spaceDString u m P) incQ 1 2 := by
        rw [spaceDString, isMinimal_incStringPad_iff (fun g hg => (hgs_valid g hg).1)]
        left
        refine ⟨0, hgs_ne, ?_, ?_⟩
        · simp [incOffset_zero]
        · simp [incOffset_zero, hgs0]
      have hle2 : firstRightEndpoint (spaceDString u m P) incQ ≤ 2 :=
        firstRightEndpoint_le_of_isMinimal hmin1
      have hge2 : 2 ≤ firstRightEndpoint (spaceDString u m P) incQ := by
        by_cases hpos : 0 < numMinimal (spaceDString u m P) incQ
        · rw [firstRightEndpoint_eq]
          have hco := (isMinimal_minLeft_minRight _ _ hpos).isCoOccurrence
          have h1 := hco.one_le_left
          have hlt := hco.lt_of_two_le_card (by rw [incQ_card])
          omega
        · rw [firstRightEndpoint_eq, minRight_of_ge _ _ (by omega), hlen_eq]
          have h1 : 1 ≤ m - 1 := by omega
          have h2 : 2 ≤ u := by omega
          have hN2 : 2 ≤ N := by dsimp only [N]; nlinarith
          omega
      omega
    refine ⟨hlen_eq, ?_, hr1, ?_⟩
    · change paramD (incStringPad u gs (N - incOffset u gs gs.length)) incQ ≤ 8 * (m - 1)
      omega
    · intro i
      have hi1 : 2 ≤ i.val + 2 := by omega
      have hi2 : i.val + 2 ≤ u := by omega
      change delta (incStringPad u gs (N - incOffset u gs gs.length)) incQ (i.val + 2) = _
      rw [hdelta (i.val + 2) hi1 hi2, hcount i]
      push_cast; rfl
  have hinj :
      Function.Injective (fun P : Fin (m - 1) → Fin (u - 1) => enc (spaceDString u m P)) := by
    intro P₁ P₂ heq
    dsimp only at heq
    by_contra hne
    have hex : ∃ i : Fin (m - 1), P₁ i ≠ P₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨hlen1, hd1, hr1_1, hdel1⟩ := hprop P₁
    obtain ⟨hlen2, hd2, hr1_2, hdel2⟩ := hprop P₂
    have hw_le : i.val + 2 ≤ N := by
      have hm1 : 1 ≤ m - 1 := by omega
      have hu2 : 2 ≤ u := by omega
      have huN : u ≤ 2 * u * u := by nlinarith
      have hNge : 2 * u * u ≤ N := by
        dsimp only [N]
        exact Nat.le_mul_of_pos_right _ hm1
      omega
    have hlm_eq : ∀ w ≤ N,
        lmco (spaceDString u m P₁) incQ w = lmco (spaceDString u m P₂) incQ w := by
      intro w hw
      rcases hcorrect with hlm | hco
      · have h1 := hlm (spaceDString u m P₁) hlen1 hd1 w (by omega)
        have h2 := hlm (spaceDString u m P₂) hlen2 hd2 w (by omega)
        rw [heq] at h1
        exact h1.symm.trans h2
      · by_cases hw0 : w = 0
        · subst hw0; simp
        · have h1 := lmco_eq_co_sub_add_indicator (w := w) (spaceDString u m P₁)
            (by rw [incQ_card]) (by omega) (by rw [hlen1]; exact hw)
          have h2 := lmco_eq_co_sub_add_indicator (w := w) (spaceDString u m P₂)
            (by rw [incQ_card]) (by omega) (by rw [hlen2]; exact hw)
          have hc1 := hco (spaceDString u m P₁) hlen1 hd1 w (by rw [hlen1]; exact hw)
          have hc2 := hco (spaceDString u m P₂) hlen2 hd2 w (by rw [hlen2]; exact hw)
          have hc1' := hco (spaceDString u m P₁) hlen1 hd1 (w - 1) (by rw [hlen1]; omega)
          have hc2' := hco (spaceDString u m P₂) hlen2 hd2 (w - 1) (by rw [hlen2]; omega)
          rw [heq] at hc1 hc1'
          rw [hr1_1, ← hc1, hc2, ← hc1', hc2'] at h1
          rw [hr1_2] at h2
          exact Int.ofNat.inj (h1.trans h2.symm)
    have hdeq : delta (spaceDString u m P₁) incQ (i.val + 2) =
        delta (spaceDString u m P₂) incQ (i.val + 2) := by
      rw [delta_of_two_le _ _ (by omega), delta_of_two_le _ _ (by omega),
        hlm_eq (i.val + 2) hw_le, hlm_eq (i.val + 2 - 1) (by omega)]
    rw [hdel1 i, hdel2 i] at hdeq
    exact hi (Fin.ext (by omega))
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_fun, Fintype.card_fin] using hcard

end Papers.arxiv_2206_10383
