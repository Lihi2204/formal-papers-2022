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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Ω(√(nq))` Bits Space Lower Bound (`arXiv:2206.10383`, Section 4.3)

This module formalizes Section 4.3 (`main.tex:361-422`) and the lower-bound half of
Theorem 1(c) (`main.tex:131`) of Philip Bille, Inge Li Gørtz, and Tord Stordalen,
*The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`):

* `nqBlock` & `nqConcat`: gadget blocks encoding subsets $T \subseteq V_{k,\alpha}$ of even
  integers in $[k + 1, k\alpha]$ into length-$6k\alpha$ blocks over an alphabet of $k$ query
  characters plus a separator character.
* `nqConcat_delta_on_universe`: exact evaluation of $\delta(v)$ on $V_{k,\alpha}$ and
  `firstRightEndpoint = k`.
* `space_lower_bound_sqrt_nq`: $\Omega(\sqrt{nq})$-bit lower bound (`k * α / 4 ≤ B`) for any
  static representation supporting `lmco` or `co` queries, including arbitrary-$|T|$ even-integer
  padding (`main.tex:421`).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset

/-- Query set `Q = {some 0, ..., some (k - 1)} ⊆ Option (Fin k)` of cardinality `k`
(`main.tex:377`, with `none` representing the non-query character `$`). -/
def nqQ (k : ℕ) : Finset (Option (Fin k)) :=
  Finset.univ.image some

theorem nqQ_card (k : ℕ) : (nqQ k).card = k := by
  rw [nqQ, Finset.card_image_of_injective _ (Option.some_injective (Fin k)),
    Finset.card_univ, Fintype.card_fin]

/-- Universe `V_{k, α}` of Section 4.3 (`main.tex:364`): all even integers in `[k + 1, k * α]`. -/
def nqUniverse (k α : ℕ) : Finset ℕ :=
  (Finset.Icc (k + 1) (k * α)).filter Even

theorem nqUniverse_card_ge {k α : ℕ} (hk : 2 ≤ k) (hα : 4 ≤ α) :
    k * α / 4 ≤ (nqUniverse k α).card := by
  let R := Finset.Icc (k / 2 + 1) (k * α / 2)
  have hsub : R.image (2 * ·) ⊆ nqUniverse k α := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    rw [mem_Icc] at hr
    rw [nqUniverse, mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨r, by ring⟩⟩
  have hcard : (R.image (2 * ·)).card = R.card :=
    Finset.card_image_of_injective R (fun a b h => by omega)
  have hRcard : R.card = k * α / 2 - k / 2 := by
    rw [Nat.card_Icc]; omega
  have hle := Finset.card_le_card hsub
  rw [hcard, hRcard] at hle
  have hkα : 4 * k ≤ k * α := by nlinarith
  omega

/-- Single gadget block `R_j` of length `L = 6 * k * α` encoding a strictly increasing list
`es` of `k - 1` even integers in `[k + 1, 4 * k * α]` (`main.tex:377-383`):
positions `1..k` hold `C_0..C_{k-1}`, position `i + 1 + es[i]` holds `C_i` for `i < k - 1`,
and all other positions hold `none` (`$`). -/
def nqBlock (k α : ℕ) (es : List ℕ) : List (Option (Fin k)) :=
  (List.range (6 * k * α)).map fun idx =>
    let t := idx + 1
    if ht : t ≤ k then
      some ⟨t - 1, by omega⟩
    else
      match (List.finRange (k - 1)).find? (fun i => decide (i.val + 1 + es.getD i.val 0 = t)) with
      | some i => some ⟨i.val, by omega⟩
      | none => none

theorem nqBlock_length (k α : ℕ) (es : List ℕ) :
    (nqBlock k α es).length = 6 * k * α := by
  simp [nqBlock]

/-- Exact character lookup inside `nqBlock k α es` (`1 ≤ t ≤ 6 * k * α`). -/
theorem charAt_nqBlock {k α : ℕ} {es : List ℕ} (hk : 2 ≤ k)
    (hlen : es.length = k - 1)
    (hsorted : es.Pairwise (· < ·))
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 6 * k * α) :
    charAt (nqBlock k α es) t =
      if ht : t ≤ k then
        some (some ⟨t - 1, by omega⟩)
      else
        if h : ∃ i : Fin (k - 1), i.val + 1 + es.getD i.val 0 = t then
          some (some ⟨(Classical.choose h).val, by omega⟩)
        else some none := by
  have hmono : ∀ a b (ha : a < k - 1) (hb : b < k - 1), a < b →
      a + 1 + es.getD a 0 < b + 1 + es.getD b 0 := by
    intro a b ha hb hab
    have ha' : a < es.length := by omega
    have hb' : b < es.length := by omega
    have hga : es.getD a 0 = es[a]'ha' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']
    have hgb : es.getD b 0 = es[b]'hb' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']
    rw [hga, hgb]
    have := (List.pairwise_iff_getElem.mp hsorted) a b ha' hb' hab
    omega
  have huniq : ∀ i j : Fin (k - 1),
      i.val + 1 + es.getD i.val 0 = j.val + 1 + es.getD j.val 0 → i = j := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono i.val j.val i.isLt j.isLt hlt; omega
    · have := hmono j.val i.val j.isLt i.isLt hgt; omega
  have ht_pos : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rcases ht_pos with ⟨m, rfl⟩
  rw [charAt_succ, nqBlock, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some]
  by_cases htk : m + 1 ≤ k
  · simp [htk]
  · simp only [htk, ↓reduceDIte]
    by_cases hex : ∃ i : Fin (k - 1), i.val + 1 + es.getD i.val 0 = m + 1
    · simp only [hex, ↓reduceDIte]
      have hchoose := Classical.choose_spec hex
      have hex' := hex
      rcases hex' with ⟨i, hi⟩
      have hfind : ∃ j, (List.finRange (k - 1)).find?
          (fun j => decide (j.val + 1 + es.getD j.val 0 = m + 1)) = some j :=
        Option.isSome_iff_exists.mp (List.find?_isSome.mpr
          ⟨i, List.mem_finRange i, by simp only [decide_eq_true_eq]; exact hi⟩)
      obtain ⟨j, hj⟩ := hfind
      rw [hj]
      have hj_eq : j.val + 1 + es.getD j.val 0 = m + 1 := by simpa using List.find?_some hj
      have hjeq : j.val = (Classical.choose hex).val :=
        congrArg Fin.val (huniq j (Classical.choose hex) (hj_eq.trans hchoose.symm))
      dsimp only
      congr 1; congr 1
      exact Fin.ext hjeq
    · simp only [hex, ↓reduceDIte]
      have hnone : (List.finRange (k - 1)).find?
          (fun j => decide (j.val + 1 + es.getD j.val 0 = m + 1)) = none := by
        rw [List.find?_eq_none]
        intro j _
        simp only [decide_eq_true_eq]
        intro hj; exact hex ⟨j, hj⟩
      rw [hnone]

/-- Concatenation of `nqBlock` gadgets plus trailing `none` padding. -/
def nqConcat (k α : ℕ) (blocks : List (List ℕ)) (padLen : ℕ) : List (Option (Fin k)) :=
  (blocks.map (nqBlock k α)).flatten ++ List.replicate padLen none

theorem nqConcat_length (k α : ℕ) (blocks : List (List ℕ)) (padLen : ℕ) :
    (nqConcat k α blocks padLen).length = blocks.length * (6 * k * α) + padLen := by
  have hflat : ((blocks.map (nqBlock k α)).flatten).length = blocks.length * (6 * k * α) := by
    induction blocks with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        nqBlock_length]
      rw [ih]; ring
  simp only [nqConcat, List.length_append, List.length_replicate, hflat]

theorem charAt_nqConcat_block (k α : ℕ) (blocks : List (List ℕ)) (padLen : ℕ)
    {j r : ℕ} (hj : j < blocks.length) (hr1 : 1 ≤ r) (hr2 : r ≤ 6 * k * α) :
    charAt (nqConcat k α blocks padLen) (j * (6 * k * α) + r) =
      charAt (nqBlock k α (blocks[j]'hj)) r := by
  have hsplit : blocks = blocks.take j ++ [blocks[j]'hj] ++ blocks.drop (j + 1) := by
    rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
  have htake_len : (((blocks.take j).map (nqBlock k α)).flatten).length = j * (6 * k * α) := by
    have h1 := nqConcat_length k α (blocks.take j) 0
    simp only [nqConcat, List.replicate_zero, List.append_nil, add_zero, List.length_take,
      Nat.min_eq_left (le_of_lt hj)] at h1
    exact h1
  have hstr_eq : nqConcat k α blocks padLen =
      ((blocks.take j).map (nqBlock k α)).flatten ++
        (nqBlock k α (blocks[j]'hj) ++
          (((blocks.drop (j + 1)).map (nqBlock k α)).flatten ++ List.replicate padLen none)) := by
    unfold nqConcat
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hstr_eq, charAt_append, htake_len]
  have hgt : ¬ j * (6 * k * α) + r ≤ j * (6 * k * α) := by omega
  simp only [hgt, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [charAt_append, nqBlock_length]
  simp only [hr2, ↓reduceIte]

theorem charAt_nqConcat_tail (k α : ℕ) (blocks : List (List ℕ)) (padLen : ℕ)
    {t : ℕ} (ht1 : blocks.length * (6 * k * α) < t)
    (ht2 : t ≤ blocks.length * (6 * k * α) + padLen) :
    charAt (nqConcat k α blocks padLen) t = some none := by
  have hflat : ((blocks.map (nqBlock k α)).flatten).length = blocks.length * (6 * k * α) := by
    have h1 := nqConcat_length k α blocks 0
    simp only [nqConcat, List.replicate_zero, List.append_nil, add_zero] at h1
    exact h1
  unfold nqConcat
  rw [charAt_append, hflat]
  have hgt : ¬ t ≤ blocks.length * (6 * k * α) := by omega
  simp only [hgt, ↓reduceIte]
  cases hk : t - blocks.length * (6 * k * α) with
  | zero => omega
  | succ m =>
    rw [charAt_succ, List.getElem?_replicate]
    have hm : m < padLen := by omega
    simp [hm]

/-- Validity condition for a list of gadget chunks in Section 4.3 (`main.tex:377-383,421`). -/
def ValidNqBlock (k α : ℕ) (es : List ℕ) : Prop :=
  es.length = k - 1 ∧ es.Pairwise (· < ·) ∧
    ∀ e ∈ es, k + 1 ≤ e ∧ e ≤ 4 * k * α ∧ Even e

/-- Core Section 4.3 gadget analysis (`main.tex:406-421`):
for any list of valid even-integer gadget chunks `blocks`, every `v ∈ nqUniverse k α` satisfies
`delta (nqConcat k α blocks padLen) (nqQ k) v = ∑ b ∈ blocks, b.count v`, and when `blocks` is
nonempty `firstRightEndpoint = k`. -/
theorem nqConcat_delta_on_universe {k α : ℕ} (hk : 2 ≤ k) (hα : 4 ≤ α)
    {blocks : List (List ℕ)} (hvalid : ∀ b ∈ blocks, ValidNqBlock k α b)
    (padLen : ℕ) :
    (∀ v ∈ nqUniverse k α,
      delta (nqConcat k α blocks padLen) (nqQ k) v =
        (((blocks.map (fun b => b.count v)).sum : ℕ) : ℤ)) ∧
    (0 < blocks.length → firstRightEndpoint (nqConcat k α blocks padLen) (nqQ k) = k) := by
  let S := nqConcat k α blocks padLen
  let Q := nqQ k
  let L := 6 * k * α
  have hL_def : L = 6 * k * α := rfl
  have hQcard : Q.card = k := nqQ_card k
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hLpos : 0 < L := by dsimp only [L]; nlinarith
  have hkα : k < k * α := by nlinarith
  have hL_split : L = 4 * k * α + 2 * (k * α) := by dsimp only [L]; ring
  have hk2_le_L : k + 2 ≤ L := by dsimp only [L]; nlinarith
  have hchar_pos : ∀ j (hj : j < blocks.length) (c : Fin k),
      charAt S (j * L + (c.val + 1)) = some (some c) := by
    intro j hj c
    have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
    have hc_le : c.val + 1 ≤ 6 * k * α := by have := c.isLt; omega
    rw [charAt_nqConcat_block k α blocks padLen hj (by omega) hc_le,
      charAt_nqBlock hk hb.1 hb.2.1 (by omega) hc_le]
    have hle : c.val + 1 ≤ k := c.isLt
    simp only [hle, ↓reduceDIte, Nat.add_sub_cancel]
  have hchar_second : ∀ j (hj : j < blocks.length) (i : Fin (k - 1)),
      charAt S (j * L + (i.val + 1 + (blocks[j]'hj).getD i.val 0)) =
        some (some ⟨i.val, by omega⟩) := by
    intro j hj i
    have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
    have hi_len : i.val < (blocks[j]'hj).length := by rw [hb.1]; exact i.isLt
    have hget : (blocks[j]'hj).getD i.val 0 = (blocks[j]'hj)[i.val]'hi_len := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
    have heb := hb.2.2 _ (List.getElem_mem hi_len)
    have hr_gt_k : ¬ i.val + 1 + (blocks[j]'hj).getD i.val 0 ≤ k := by omega
    have hr_le_L : i.val + 1 + (blocks[j]'hj).getD i.val 0 ≤ 6 * k * α := by omega
    rw [charAt_nqConcat_block k α blocks padLen hj (by omega) hr_le_L,
      charAt_nqBlock hk hb.1 hb.2.1 (by omega) hr_le_L]
    simp only [hr_gt_k, ↓reduceDIte]
    have hex : ∃ i' : Fin (k - 1), i'.val + 1 + (blocks[j]'hj).getD i'.val 0 =
        i.val + 1 + (blocks[j]'hj).getD i.val 0 := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    have huniq : Classical.choose hex = i := by
      have hspec := Classical.choose_spec hex
      apply Fin.ext
      by_contra hne
      have hlt_mono : ∀ a b (ha : a < k - 1) (hb' : b < k - 1), a < b →
          a + 1 + (blocks[j]'hj).getD a 0 < b + 1 + (blocks[j]'hj).getD b 0 := by
        intro a b ha hb' hab
        have ha' : a < (blocks[j]'hj).length := by rw [hb.1]; exact ha
        have hb'' : b < (blocks[j]'hj).length := by rw [hb.1]; exact hb'
        have hga : (blocks[j]'hj).getD a 0 = (blocks[j]'hj)[a]'ha' := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']
        have hgb : (blocks[j]'hj).getD b 0 = (blocks[j]'hj)[b]'hb'' := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb'']
        rw [hga, hgb]
        have := (List.pairwise_iff_getElem.mp hb.2.1) a b ha' hb'' hab
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hlt_mono _ _ (Classical.choose hex).isLt i.isLt hlt; omega
      · have := hlt_mono _ _ i.isLt (Classical.choose hex).isLt hgt; omega
    have hval : (Classical.choose hex).val = i.val := congrArg Fin.val huniq
    congr 1; congr 1
    exact Fin.ext hval
  have hchar_in_block : ∀ j (hj : j < blocks.length) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L)
      (c : Fin k), charAt S (j * L + r) = some (some c) →
        r = c.val + 1 ∨ (∃ hc : c.val < k - 1, r = c.val + 1 + (blocks[j]'hj).getD c.val 0) := by
    intro j hj r hr1 hr2 c hch
    have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
    rw [charAt_nqConcat_block k α blocks padLen hj hr1 hr2,
      charAt_nqBlock hk hb.1 hb.2.1 hr1 hr2] at hch
    by_cases hrk : r ≤ k
    · simp only [hrk, ↓reduceDIte] at hch
      left
      have hfin := Option.some.inj (Option.some.inj hch)
      have hval := congrArg Fin.val hfin
      dsimp only at hval; omega
    · simp only [hrk, ↓reduceDIte] at hch
      by_cases hex : ∃ i : Fin (k - 1), i.val + 1 + (blocks[j]'hj).getD i.val 0 = r
      · simp only [hex, ↓reduceDIte] at hch
        right
        have hfin := Option.some.inj (Option.some.inj hch)
        have hval : (Classical.choose hex).val = c.val := congrArg Fin.val hfin
        have hc_lt : c.val < k - 1 := by rw [← hval]; exact (Classical.choose hex).isLt
        refine ⟨hc_lt, ?_⟩
        have hspec := Classical.choose_spec hex
        rw [hval] at hspec; exact hspec.symm
      · simp only [hex, ↓reduceDIte] at hch
        cases hch
  have hmin_first : ∀ j (hj : j < blocks.length), IsMinimal S Q (j * L + 1) (j * L + k) := by
    intro j hj
    rw [isMinimal_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isCoOccurrence_iff]
      refine ⟨by omega, by omega, ?_, fun x hx => ?_⟩
      · rw [nqConcat_length, ← hL_def]
        have hstep : (j + 1) * L ≤ blocks.length * L := Nat.mul_le_mul_right L hj
        have hstep' : (j + 1) * L = j * L + L := by ring
        omega
      · rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
        exact ⟨j * L + (c.val + 1), by omega, by omega, hchar_pos j hj c⟩
    · intro hco
      obtain ⟨t, ht1, ht2, ht0⟩ :=
        hco.exists_charAt (Finset.mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩)
      have ht_eq : t = j * L + (t - j * L) := by omega
      rw [ht_eq] at ht0
      rcases hchar_in_block j hj (t - j * L) (by omega) (by omega) ⟨0, by omega⟩ ht0 with
          h1 | ⟨_, h2⟩
      · dsimp only at h1; omega
      · dsimp only at h2
        have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
        have h0 : 0 < (blocks[j]'hj).length := by rw [hb.1]; omega
        have hget : (blocks[j]'hj).getD 0 0 = (blocks[j]'hj)[0]'h0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
        have heb := hb.2.2 _ (List.getElem_mem h0)
        omega
    · intro hco
      obtain ⟨t, ht1, ht2, htk⟩ :=
        hco.exists_charAt (Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, mem_univ _, rfl⟩)
      have ht_eq : t = j * L + (t - j * L) := by omega
      rw [ht_eq] at htk
      rcases hchar_in_block j hj (t - j * L) (by omega) (by omega)
          ⟨k - 1, by omega⟩ htk with h1 | ⟨hc, _⟩
      · dsimp only at h1; omega
      · dsimp only at hc; omega
  have hmin_ith : ∀ j (hj : j < blocks.length) (i : Fin (k - 1)),
      IsMinimal S Q (j * L + (i.val + 2))
        (j * L + (i.val + 1 + (blocks[j]'hj).getD i.val 0)) := by
    intro j hj i
    have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
    have hi_len : i.val < (blocks[j]'hj).length := by rw [hb.1]; exact i.isLt
    have hget : (blocks[j]'hj).getD i.val 0 = (blocks[j]'hj)[i.val]'hi_len := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
    have heb := hb.2.2 _ (List.getElem_mem hi_len)
    have hmono : ∀ a b (ha : a < k - 1) (hb' : b < k - 1), a < b →
        a + 1 + (blocks[j]'hj).getD a 0 < b + 1 + (blocks[j]'hj).getD b 0 := by
      intro a b ha hb' hab
      have ha' : a < (blocks[j]'hj).length := by rw [hb.1]; exact ha
      have hb'' : b < (blocks[j]'hj).length := by rw [hb.1]; exact hb'
      have hga : (blocks[j]'hj).getD a 0 = (blocks[j]'hj)[a]'ha' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']
      have hgb : (blocks[j]'hj).getD b 0 = (blocks[j]'hj)[b]'hb'' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb'']
      rw [hga, hgb]
      have := (List.pairwise_iff_getElem.mp hb.2.1) a b ha' hb'' hab
      omega
    have hr_le_L : i.val + 1 + (blocks[j]'hj).getD i.val 0 ≤ L := by omega
    rw [isMinimal_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isCoOccurrence_iff]
      refine ⟨by omega, by omega, ?_, fun x hx => ?_⟩
      · rw [nqConcat_length, ← hL_def]
        have hstep : (j + 1) * L ≤ blocks.length * L := Nat.mul_le_mul_right L hj
        have hstep' : (j + 1) * L = j * L + L := by ring
        omega
      · rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
        by_cases hci : c.val ≤ i.val
        · have hc_lt : c.val < k - 1 := by omega
          have hpos_le : c.val + 1 + (blocks[j]'hj).getD c.val 0 ≤
              i.val + 1 + (blocks[j]'hj).getD i.val 0 := by
            rcases eq_or_lt_of_le hci with heq | hlt
            · simp [heq]
            · exact le_of_lt (hmono c.val i.val hc_lt i.isLt hlt)
          have hc_len : c.val < (blocks[j]'hj).length := by rw [hb.1]; exact hc_lt
          have hgc : (blocks[j]'hj).getD c.val 0 = (blocks[j]'hj)[c.val]'hc_len := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_len]
          have hcb := hb.2.2 _ (List.getElem_mem hc_len)
          exact ⟨j * L + (c.val + 1 + (blocks[j]'hj).getD c.val 0), by omega, by omega,
            hchar_second j hj ⟨c.val, hc_lt⟩⟩
        · exact ⟨j * L + (c.val + 1), by omega, by omega, hchar_pos j hj c⟩
    · intro hco
      obtain ⟨t, ht1, ht2, htc⟩ :=
        hco.exists_charAt (Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_univ _, rfl⟩)
      have ht_eq : t = j * L + (t - j * L) := by omega
      rw [ht_eq] at htc
      rcases hchar_in_block j hj (t - j * L) (by omega) (by omega) ⟨i.val + 1, by omega⟩ htc with
          h1 | ⟨hc_lt, h2⟩
      · dsimp only at h1; omega
      · dsimp only at hc_lt h2
        have hgt := hmono i.val (i.val + 1) i.isLt hc_lt (Nat.lt_succ_self _)
        omega
    · intro hco
      obtain ⟨t, ht1, ht2, htc⟩ :=
        hco.exists_charAt (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, mem_univ _, rfl⟩)
      have ht_eq : t = j * L + (t - j * L) := by omega
      rw [ht_eq] at htc
      rcases hchar_in_block j hj (t - j * L) (by omega) (by omega) ⟨i.val, by omega⟩ htc with
          h1 | ⟨_, h2⟩
      · dsimp only at h1; omega
      · dsimp only at h2; omega
  have hshort_classify : ∀ a b, IsMinimal S Q a b → intervalLen a b ≤ k * α →
      ∃ (j : ℕ) (hj : j < blocks.length),
        (a = j * L + 1 ∧ b = j * L + k) ∨
        (∃ i : Fin (k - 1),
          a = j * L + (i.val + 2) ∧ b = j * L + (i.val + 1 + (blocks[j]'hj).getD i.val 0)) := by
    intro a b hmin hlen_le
    have hco := hmin.isCoOccurrence
    have ha1 := hco.one_le_left
    have hab := hco.left_le_right
    have hb_len := hco.right_le_length
    obtain ⟨ca, hcaQ, hca_at, _⟩ := hmin.isLeftMinimal.left_char_mem_and_unique hQne
    have ha_le_flat : a ≤ blocks.length * L := by
      by_contra hgt
      have hpad := charAt_nqConcat_tail k α blocks padLen (t := a) (by rw [← hL_def]; omega)
        (by rw [nqConcat_length, ← hL_def] at hb_len; rw [← hL_def]; omega)
      rw [hca_at] at hpad
      rcases Finset.mem_image.mp hcaQ with ⟨c, _, rfl⟩
      simp at hpad
    let j := (a - 1) / L
    let ra := (a - 1) % L + 1
    have hj : j < blocks.length := by
      rw [Nat.div_lt_iff_lt_mul hLpos]; omega
    have ha_eq : a = j * L + ra := by
      have hdm := Nat.div_add_mod (a - 1) L
      have hmul : L * ((a - 1) / L) = ((a - 1) / L) * L := Nat.mul_comm _ _
      dsimp only [j, ra]; omega
    have hra1 : 1 ≤ ra := by omega
    have hra2 : ra ≤ L := by have := Nat.mod_lt (a - 1) hLpos; omega
    have hra_le_k : ra ≤ k := by
      by_contra hgt_k
      rcases Finset.mem_image.mp hcaQ with ⟨c, _, rfl⟩
      have hra_le_5 : ra ≤ 5 * k * α := by
        rw [ha_eq] at hca_at
        rcases hchar_in_block j hj ra hra1 hra2 c hca_at with h1 | ⟨hc_lt, h2⟩
        · have : 5 * k * α = 5 * (k * α) := by ring
          omega
        · have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
          have hc_len : c.val < (blocks[j]'hj).length := by rw [hb.1]; exact hc_lt
          have hgc : (blocks[j]'hj).getD c.val 0 = (blocks[j]'hj)[c.val]'hc_len := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_len]
          have hcb := hb.2.2 _ (List.getElem_mem hc_len)
          have h5 : 5 * k * α = 4 * k * α + k * α := by ring
          omega
      obtain ⟨t, ht1, ht2, htk⟩ :=
        hco.exists_charAt (Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, mem_univ _, rfl⟩)
      have ht_gt_block : (j + 1) * L < t := by
        by_contra hle_blk
        have hstep : (j + 1) * L = j * L + L := by ring
        have ht_eq : t = j * L + (t - j * L) := by omega
        rw [ht_eq] at htk
        rcases hchar_in_block j hj (t - j * L) (by omega) (by omega) ⟨k - 1, by omega⟩ htk with
            h1 | ⟨hc_lt, _⟩
        · dsimp only at h1; omega
        · dsimp only at hc_lt; omega
      have hstep : (j + 1) * L = j * L + L := by ring
      have h65 : L = 5 * k * α + k * α := by dsimp only [L]; ring
      rw [intervalLen_of_le hab] at hlen_le
      omega
    by_cases hra1_eq : ra = 1
    · have hm := hmin_first j hj
      have ha' : a = j * L + 1 := by omega
      have hb' : b = j * L + k := by
        by_contra hne
        have hpair_ne : (a, b) ≠ (j * L + 1, j * L + k) := fun h => hne (congrArg Prod.snd h)
        rcases minimal_order hmin hm hpair_ne with ⟨hlt, _⟩ | ⟨hgt, _⟩ <;> omega
      exact ⟨j, hj, Or.inl ⟨ha', hb'⟩⟩
    · let idx : Fin (k - 1) := ⟨ra - 2, by omega⟩
      have hm := hmin_ith j hj idx
      have ha' : a = j * L + (idx.val + 2) := by dsimp only [idx]; omega
      have hb' : b = j * L + (idx.val + 1 + (blocks[j]'hj).getD idx.val 0) := by
        by_contra hne
        have hpair_ne : (a, b) ≠ (j * L + (idx.val + 2),
            j * L + (idx.val + 1 + (blocks[j]'hj).getD idx.val 0)) :=
          fun h => hne (congrArg Prod.snd h)
        rcases minimal_order hmin hm hpair_ne with ⟨hlt, _⟩ | ⟨hgt, _⟩ <;> omega
      exact ⟨j, hj, Or.inr ⟨idx, ha', hb'⟩⟩
  have hno_neg_in_V : ∀ i (hi : i < numMinimal S Q) (v : ℕ), v ∈ nqUniverse k α →
      intervalLen (minLeft S Q i) (minRight S Q (i + 1)) ≠ v := by
    intro i hi v hv hlen_eq
    rw [nqUniverse, mem_filter, mem_Icc] at hv
    rcases hv with ⟨⟨hv1, hv2⟩, hv_even⟩
    have hmin := isMinimal_minLeft_minRight S Q hi
    have hco := hmin.isCoOccurrence
    have hrlt := minRight_lt_succ S Q hi
    have hshort : intervalLen (minLeft S Q i) (minRight S Q i) ≤ k * α := by
      have hle_lr : minLeft S Q i ≤ minRight S Q i := hco.left_le_right
      have hlt_len : intervalLen (minLeft S Q i) (minRight S Q i) <
          intervalLen (minLeft S Q i) (minRight S Q (i + 1)) := by
        rw [intervalLen_of_le hle_lr, intervalLen_of_le (by omega)]
        omega
      omega
    obtain ⟨j, hj, ⟨hl, hr⟩ | ⟨idx, hl, hr⟩⟩ := hshort_classify _ _ hmin hshort
    · have h0 : 0 < k - 1 := by omega
      have hm_next := hmin_ith j hj ⟨0, h0⟩
      obtain ⟨i', hi', hli', hri'⟩ := exists_index_of_isMinimal hm_next
      dsimp only at hli' hri'
      have hii' : i < i' := by
        by_contra hle
        have hmo : minLeft S Q i' ≤ minLeft S Q i := by
          rcases eq_or_lt_of_le (by omega : i' ≤ i) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (minLeft_strictMono S Q hlt hi)
        omega
      have hi1_eq : i + 1 = i' := by
        by_contra hne
        have hlt1 : i + 1 < i' := by omega
        have h1 := minLeft_strictMono S Q (by omega : i < i + 1) (lt_trans hlt1 hi')
        have h2 := minLeft_strictMono S Q hlt1 hi'
        omega
      have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
      have h0len : 0 < (blocks[j]'hj).length := by rw [hb.1]; exact h0
      have hget : (blocks[j]'hj).getD 0 0 = (blocks[j]'hj)[0]'h0len := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0len]
      have heb := hb.2.2 _ (List.getElem_mem h0len)
      rw [hi1_eq, hl, hri', hget, intervalLen_of_le (by omega)] at hlen_eq
      rcases heb.2.2 with ⟨r, hr_eq⟩
      rcases hv_even with ⟨s, hs_eq⟩
      omega
    · by_cases hnext_idx : idx.val + 1 < k - 1
      · have hm_next := hmin_ith j hj ⟨idx.val + 1, hnext_idx⟩
        obtain ⟨i', hi', hli', hri'⟩ := exists_index_of_isMinimal hm_next
        dsimp only at hli' hri'
        have hii' : i < i' := by
          by_contra hle
          have hmo : minLeft S Q i' ≤ minLeft S Q i := by
            rcases eq_or_lt_of_le (by omega : i' ≤ i) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (minLeft_strictMono S Q hlt hi)
          omega
        have hi1_eq : i + 1 = i' := by
          by_contra hne
          have hlt1 : i + 1 < i' := by omega
          have h1 := minLeft_strictMono S Q (by omega : i < i + 1) (lt_trans hlt1 hi')
          have h2 := minLeft_strictMono S Q hlt1 hi'
          omega
        have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
        have hlen1 : idx.val + 1 < (blocks[j]'hj).length := by rw [hb.1]; exact hnext_idx
        have hget : (blocks[j]'hj).getD (idx.val + 1) 0 = (blocks[j]'hj)[idx.val + 1]'hlen1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen1]
        have heb := hb.2.2 _ (List.getElem_mem hlen1)
        rw [hi1_eq, hl, hri', hget, intervalLen_of_le (by omega)] at hlen_eq
        rcases heb.2.2 with ⟨r, hr_eq⟩
        rcases hv_even with ⟨s, hs_eq⟩
        omega
      · have hgt_blk : (j + 1) * L < minRight S Q (i + 1) := by
          by_cases hi1 : i + 1 < numMinimal S Q
          · have hmin1 := isMinimal_minLeft_minRight S Q hi1
            have hll := minLeft_strictMono S Q (by omega : i < i + 1) hi1
            have h1_le := hmin1.isCoOccurrence.left_le_right
            obtain ⟨t, ht1, ht2, htk⟩ := hmin1.isCoOccurrence.exists_charAt
              (Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, mem_univ _, rfl⟩)
            by_contra hle_blk
            have hstep : (j + 1) * L = j * L + L := by ring
            have ht_eq : t = j * L + (t - j * L) := by omega
            rw [ht_eq] at htk
            rcases hchar_in_block j hj (t - j * L) (by omega) (by omega) ⟨k - 1, by omega⟩ htk with
                h1 | ⟨hc_lt, _⟩
            · dsimp only at h1; omega
            · dsimp only at hc_lt; omega
          · rw [minRight_of_ge S Q (i := i + 1) (by omega), nqConcat_length, ← hL_def]
            have hstep : (j + 1) * L ≤ blocks.length * L := Nat.mul_le_mul_right L hj
            omega
        have hstep : (j + 1) * L = j * L + L := by ring
        rw [hl, intervalLen_of_le (by omega)] at hlen_eq
        omega
  constructor
  · intro v hv
    have hv_mem := hv
    rw [nqUniverse, mem_filter, mem_Icc] at hv_mem
    have hv2 : 2 ≤ v := by omega
    rw [delta_eq_sum_minimal S hv2]
    have hdrop : ∑ i ∈ Finset.range (numMinimal S Q),
        ((if intervalLen (minLeft S Q i) (minRight S Q i) = v then (1 : ℤ) else 0) -
         (if intervalLen (minLeft S Q i) (minRight S Q (i + 1)) = v then 1 else 0)) =
        ∑ i ∈ Finset.range (numMinimal S Q),
          if intervalLen (minLeft S Q i) (minRight S Q i) = v then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne := hno_neg_in_V i (Finset.mem_range.mp hi) v hv
      simp [hne]
    rw [hdrop, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    let pairs := ((Finset.range blocks.length) ×ˢ (Finset.univ : Finset (Fin (k - 1)))).filter
      (fun p => (blocks.getD p.1 []).getD p.2.val 0 = v)
    have hcard_bij : ((Finset.range (numMinimal S Q)).filter
        (fun i => intervalLen (minLeft S Q i) (minRight S Q i) = v)).card = pairs.card := by
      symm
      refine Finset.card_bij
        (fun p hp =>
          Classical.choose (exists_index_of_isMinimal (S := S) (Q := Q)
            (hmin_ith p.1 (mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1) p.2))) ?_ ?_ ?_
      · intro p hp
        have hj : p.1 < blocks.length := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
        have hpv : (blocks.getD p.1 []).getD p.2.val 0 = v := (mem_filter.mp hp).2
        have hgetb : blocks.getD p.1 [] = blocks[p.1]'hj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hs := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := Q)
          (hmin_ith p.1 hj p.2))
        rw [mem_filter, mem_range]
        refine ⟨hs.1, ?_⟩
        rw [hs.2.1, hs.2.2, ← hgetb, hpv, intervalLen_of_le (by omega)]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have hj₁ : p₁.1 < blocks.length := mem_range.mp (mem_product.mp (mem_filter.mp hp₁).1).1
        have hj₂ : p₂.1 < blocks.length := mem_range.mp (mem_product.mp (mem_filter.mp hp₂).1).1
        have hs₁ := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := Q)
          (hmin_ith p₁.1 hj₁ p₁.2))
        have hs₂ := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := Q)
          (hmin_ith p₂.1 hj₂ p₂.2))
        have hl_eq : p₁.1 * L + (p₁.2.val + 2) = p₂.1 * L + (p₂.2.val + 2) := by
          rw [← hs₁.2.1, ← hs₂.2.1, heq]
        have hp1_eq : p₁.1 = p₂.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hst : (p₁.1 + 1) * L ≤ p₂.1 * L := Nat.mul_le_mul_right L hlt
            have hst' : (p₁.1 + 1) * L = p₁.1 * L + L := by ring
            omega
          · have hst : (p₂.1 + 1) * L ≤ p₁.1 * L := Nat.mul_le_mul_right L hgt
            have hst' : (p₂.1 + 1) * L = p₂.1 * L + L := by ring
            omega
        have hp2_eq : p₁.2 = p₂.2 := Fin.ext (by rw [hp1_eq] at hl_eq; omega)
        exact Prod.ext hp1_eq hp2_eq
      · intro i hi
        rw [mem_filter, mem_range] at hi
        have hmin := isMinimal_minLeft_minRight S Q hi.1
        obtain ⟨j, hj, ⟨hl, hr⟩ | ⟨idx, hl, hr⟩⟩ :=
          hshort_classify _ _ hmin (by rw [hi.2]; exact hv_mem.1.2)
        · exfalso
          have h1 := hi.2
          rw [hl, hr, intervalLen_of_le (by omega)] at h1
          omega
        · have hgetb : blocks.getD j [] = blocks[j]'hj := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          have hval : (blocks[j]'hj).getD idx.val 0 = v := by
            have h1 := hi.2
            have hb := hvalid (blocks[j]'hj) (List.getElem_mem hj)
            have hi_len : idx.val < (blocks[j]'hj).length := by rw [hb.1]; exact idx.isLt
            have hge : (blocks[j]'hj).getD idx.val 0 = (blocks[j]'hj)[idx.val]'hi_len := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
            have heb := hb.2.2 _ (List.getElem_mem hi_len)
            rw [hl, hr, intervalLen_of_le (by omega)] at h1
            omega
          refine ⟨(j, idx), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj, mem_univ _⟩,
            by rw [hgetb, hval]⟩, ?_⟩
          have hs := Classical.choose_spec (exists_index_of_isMinimal (S := S) (Q := Q)
            (hmin_ith j hj idx))
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := minLeft_strictMono S Q hlt hi.1; omega
          · have := minLeft_strictMono S Q hgt hs.1; omega
    have hpairs_card : pairs.card = (blocks.map (fun b => b.count v)).sum := by
      rw [Finset.card_filter, Finset.sum_product]
      have hinner : ∀ j ∈ Finset.range blocks.length,
          (∑ idx : Fin (k - 1), if (blocks.getD j []).getD idx.val 0 = v then 1 else 0) =
            (blocks.getD j []).count v := by
        intro j hj
        have hj' := mem_range.mp hj
        have hgetb : blocks.getD j [] = blocks[j]'hj' := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
        rw [hgetb]
        have hblen : (blocks[j]'hj').length = k - 1 := (hvalid _ (List.getElem_mem hj')).1
        have hcount_fin : ∀ (l : List ℕ) (m : ℕ), l.length = m →
            (∑ idx : Fin m, if l.getD idx.val 0 = v then 1 else 0) = l.count v := by
          intro l
          induction l with
          | nil =>
            intro m hm; subst hm; simp
          | cons a t ih =>
            intro m hm
            cases m with
            | zero => simp at hm
            | succ m' =>
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
                ih m' (by simpa using hm), List.count_cons, beq_iff_eq]
              split_ifs <;> omega
        exact hcount_fin (blocks[j]'hj') (k - 1) hblen
      rw [Finset.sum_congr rfl hinner]
      have hlist_sum : ∀ (l : List (List ℕ)),
          (∑ j ∈ Finset.range l.length, (l.getD j []).count v) =
            (l.map (fun b => b.count v)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.length_cons, List.map_cons, List.sum_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
      exact hlist_sum blocks
    rw [hcard_bij, hpairs_card]
  · intro hpos
    have hm1 := hmin_first 0 hpos
    simp only [zero_mul, zero_add] at hm1
    have hle : firstRightEndpoint S Q ≤ k := firstRightEndpoint_le_of_isMinimal hm1
    have hge : k ≤ firstRightEndpoint S Q := by
      by_cases hnum : 0 < numMinimal S Q
      · rw [firstRightEndpoint_eq]
        have hco := (isMinimal_minLeft_minRight S Q hnum).isCoOccurrence
        have hsub : Q ⊆ (Finset.Icc (minLeft S Q 0) (minRight S Q 0)).image
            (fun t => (charAt S t).getD none) := by
          intro x hx
          obtain ⟨t, ht1, ht2, hct⟩ := hco.exists_charAt hx
          exact mem_image.mpr ⟨t, mem_Icc.mpr ⟨ht1, ht2⟩, by simp [hct]⟩
        have hc := Finset.card_le_card hsub
        have himg := Finset.card_image_le (s := Finset.Icc (minLeft S Q 0) (minRight S Q 0))
          (f := fun t => (charAt S t).getD none)
        rw [hQcard] at hc
        rw [Nat.card_Icc] at himg
        have h1 := hco.one_le_left
        omega
      · rw [firstRightEndpoint_eq, minRight_of_ge S Q (by omega), nqConcat_length, ← hL_def]
        have : L ≤ blocks.length * L := Nat.le_mul_of_pos_left L hpos
        omega
    change firstRightEndpoint S Q = k
    omega

/-- Partition a list `xs` into chunks of exact size `s` (`s ≥ 1`). -/
private def chunkList (s : ℕ) (xs : List ℕ) : List (List ℕ) :=
  match s, xs with
  | 0, _ => []
  | _, [] => []
  | s' + 1, a :: t => (a :: t).take (s' + 1) :: chunkList (s' + 1) ((a :: t).drop (s' + 1))
termination_by xs.length
decreasing_by
  simp_wf; omega

private theorem chunkList_props {s : ℕ} (hs : 0 < s) (xs : List ℕ) (hdiv : s ∣ xs.length) :
    (chunkList s xs).length * s = xs.length ∧
    (chunkList s xs).flatten = xs ∧
    (∀ b ∈ chunkList s xs, b.length = s) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind len ih =>
    cases xs with
    | nil =>
      subst hn
      cases s with
      | zero => omega
      | succ s' =>
        simp [chunkList]
    | cons a t =>
      have hlen_ge : s ≤ (a :: t).length := Nat.le_of_dvd (by simp) hdiv
      have hdrop_len : ((a :: t).drop s).length = (a :: t).length - s := List.length_drop
      have hdrop_div : s ∣ ((a :: t).drop s).length := by
        rw [hdrop_len]; exact Nat.dvd_sub hdiv (dvd_refl s)
      have hrec := ih ((a :: t).drop s).length (by omega) ((a :: t).drop s) hdrop_div rfl
      have hunfold : chunkList s (a :: t) = (a :: t).take s :: chunkList s ((a :: t).drop s) := by
        cases s with
        | zero => omega
        | succ s' =>
          conv_lhs => rw [chunkList]
      rw [hunfold]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons]
        have : ((chunkList s ((a :: t).drop s)).length + 1) * s =
            (chunkList s ((a :: t).drop s)).length * s + s := by ring
        rw [this, hrec.1, hdrop_len]; omega
      · simp only [List.flatten_cons, hrec.2.1, List.take_append_drop]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · rw [List.length_take, Nat.min_eq_left hlen_ge]
        · exact hrec.2.2 b hb'

/-- **Section 4.3 / Theorem 1(c) space lower bound** (`main.tex:131,361-422`):
For any `2 ≤ k` and `4 ≤ α`, every static `B`-bit representation (in particular any
`Cslib.CellProbe.Mem` with `cells * wordBits = B`) supporting `lmco` OR `co` queries on strings of
fixed length `N = (α + 2) * (6 * k * α)` with `|Q| = k` satisfies `k * α / 4 ≤ B`, hence
`Ω(√(N * k))` bits. -/
theorem space_lower_bound_sqrt_nq {k α B : ℕ} (hk : 2 ≤ k) (hα : 4 ≤ α)
    (enc : List (Option (Fin k)) → Fin (2 ^ B))
    (dec : Fin (2 ^ B) → ℕ → ℕ)
    (hcorrect :
      (∀ S : List (Option (Fin k)), S.length = (α + 2) * (6 * k * α) →
        ∀ w ≤ S.length, dec (enc S) w = lmco S (nqQ k) w) ∨
      (∀ S : List (Option (Fin k)), S.length = (α + 2) * (6 * k * α) →
        ∀ w ≤ S.length, dec (enc S) w = co S (nqQ k) w)) :
    (nqUniverse k α).card ≤ B ∧ k * α / 4 ≤ B := by
  let N := (α + 2) * (6 * k * α)
  let V := nqUniverse k α
  have hk_le_kα : k ≤ k * α := by nlinarith
  have h4kα : 4 * k * α = 2 * (k * α) + 2 * (k * α) := by ring
  let dummyBlk : List ℕ := (List.range (k - 1)).map (fun i => 2 * (k * α + 1 + i))
  have hdummy_valid : ValidNqBlock k α dummyBlk := by
    refine ⟨by simp [dummyBlk], ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range (n := k - 1)).imp (by intro a b h; omega)
    · intro e he
      rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      exact ⟨by omega, by omega, ⟨k * α + 1 + i, by ring⟩⟩
  let encodeT : { T : Finset ℕ // T ⊆ V } → List (Option (Fin k)) := fun ⟨T, _⟩ =>
    let rem := ((k - 1) - (T.card % (k - 1))) % (k - 1)
    let padSet : Finset ℕ := (Finset.range rem).image (fun i => 2 * (k * α + 1 + i))
    let sorted := (T ∪ padSet).sort (· ≤ ·)
    let blocks := dummyBlk :: chunkList (k - 1) sorted
    nqConcat k α blocks (N - blocks.length * (6 * k * α))
  have henc_prop : ∀ x : { T : Finset ℕ // T ⊆ V },
      (encodeT x).length = N ∧
      firstRightEndpoint (encodeT x) (nqQ k) = k ∧
      ∀ v ∈ V, delta (encodeT x) (nqQ k) v = if v ∈ x.1 then 1 else 0 := by
    rintro ⟨T, hTV⟩
    let rem := ((k - 1) - (T.card % (k - 1))) % (k - 1)
    let padSet : Finset ℕ := (Finset.range rem).image (fun i => 2 * (k * α + 1 + i))
    let sorted := (T ∪ padSet).sort (· ≤ ·)
    let blocks := dummyBlk :: chunkList (k - 1) sorted
    have hrem_lt : rem < k - 1 := Nat.mod_lt _ (by omega)
    have hdisj : Disjoint T padSet := by
      rw [Finset.disjoint_left]
      intro a haT haP
      have haV := hTV haT
      dsimp only [V] at haV
      rw [nqUniverse, mem_filter, mem_Icc] at haV
      rcases Finset.mem_image.mp haP with ⟨i, _, rfl⟩
      omega
    have hpad_card : padSet.card = rem := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hsort_len : sorted.length = T.card + rem := by
      rw [Finset.length_sort, Finset.card_union_of_disjoint hdisj, hpad_card]
    have hdiv : (k - 1) ∣ sorted.length := by
      rw [hsort_len]
      have h1 : (T.card + rem) % (k - 1) = 0 := by
        dsimp only [rem]
        have hmod := Nat.mod_lt T.card (by omega : 0 < k - 1)
        by_cases h0 : T.card % (k - 1) = 0
        · simp [h0]
        · have hsub : (k - 1 - T.card % (k - 1)) % (k - 1) = k - 1 - T.card % (k - 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hsub, Nat.add_mod, hsub]
          have : T.card % (k - 1) + (k - 1 - T.card % (k - 1)) = k - 1 := by omega
          rw [this, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero h1
    obtain ⟨hch_len, hch_flat, hch_blks⟩ := chunkList_props (by omega : 0 < k - 1) sorted hdiv
    have hsort_pw : sorted.Pairwise (· < ·) := by
      have hle := (T ∪ padSet).pairwise_sort (· ≤ ·)
      have hnd := (T ∪ padSet).sort_nodup (· ≤ ·)
      exact (hle.and hnd).imp (by intro a b ⟨hab, hne⟩; omega)
    have hsort_valid_elem : ∀ e ∈ sorted, k + 1 ≤ e ∧ e ≤ 4 * k * α ∧ Even e := by
      intro e he
      rw [Finset.mem_sort, mem_union] at he
      rcases he with heT | heP
      · have heV := hTV heT
        dsimp only [V] at heV
        rw [nqUniverse, mem_filter, mem_Icc] at heV
        exact ⟨heV.1.1, by omega, heV.2⟩
      · rcases Finset.mem_image.mp heP with ⟨i, hi, rfl⟩
        rw [mem_range] at hi
        exact ⟨by omega, by omega, ⟨k * α + 1 + i, by ring⟩⟩
    have hblks_valid : ∀ b ∈ blocks, ValidNqBlock k α b := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hdummy_valid
      · refine ⟨hch_blks b hb', ?_, fun e he => hsort_valid_elem e (by
          rw [← hch_flat]; exact List.mem_flatten.mpr ⟨b, hb', he⟩)⟩
        have hpw_flat := List.pairwise_flatten.mp (hch_flat.symm ▸ hsort_pw)
        exact hpw_flat.1 b hb'
    have hV_card_le : V.card ≤ (k * α) / 2 := by
      let E := (Finset.Icc 1 (k * α / 2)).image (2 * ·)
      have hsub : V ⊆ E := by
        intro e he
        dsimp only [V] at he
        rw [nqUniverse, mem_filter, mem_Icc] at he
        rcases he.2 with ⟨r, hr⟩
        exact mem_image.mpr ⟨r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      calc V.card ≤ E.card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (k * α / 2)).card := Finset.card_image_le
        _ = k * α / 2 := by rw [Nat.card_Icc]; omega
    have hblks_len_le : blocks.length ≤ α + 2 := by
      have hT_le : T.card ≤ k * α / 2 := le_trans (Finset.card_le_card hTV) hV_card_le
      have hmul : (chunkList (k - 1) sorted).length * (k - 1) ≤ (α + 1) * (k - 1) := by
        rw [hch_len, hsort_len]
        have hk2 : k ≤ 2 * (k - 1) := by omega
        have h1 : k * α ≤ 2 * (α * (k - 1)) := by nlinarith
        have h2 : (α + 1) * (k - 1) = α * (k - 1) + (k - 1) := by ring
        omega
      have hch_le : (chunkList (k - 1) sorted).length ≤ α + 1 :=
        Nat.le_of_mul_le_mul_right hmul (by omega)
      simp only [blocks, List.length_cons]; omega
    have hlen_le_N : blocks.length * (6 * k * α) ≤ N :=
      Nat.mul_le_mul_right _ hblks_len_le
    obtain ⟨hdelta, hr1⟩ :=
      nqConcat_delta_on_universe hk hα hblks_valid (N - blocks.length * (6 * k * α))
    refine ⟨?_, hr1 (by simp [blocks]), ?_⟩
    · change (nqConcat k α blocks (N - blocks.length * (6 * k * α))).length = N
      rw [nqConcat_length]; omega
    · intro v hv
      change delta (nqConcat k α blocks (N - blocks.length * (6 * k * α))) (nqQ k) v = _
      rw [hdelta v hv]
      have hv_le : v ≤ k * α := (mem_Icc.mp (mem_filter.mp hv).1).2
      have hdummy0 : dummyBlk.count v = 0 := by
        rw [List.count_eq_zero]
        intro hmem; rcases List.mem_map.mp hmem with ⟨i, _, hi⟩; omega
      have hsum_count : ∀ (ls : List (List ℕ)), (ls.map (fun b => b.count v)).sum =
          ls.flatten.count v := by
        intro ls
        induction ls with
        | nil => simp
        | cons a t ih => simp [List.count_append, ih]
      have hnat : (blocks.map (fun b => b.count v)).sum = sorted.count v := by
        simp only [blocks, List.map_cons, List.sum_cons, hdummy0, zero_add, hsum_count, hch_flat]
      rw [hnat]
      have hnd_sort : sorted.Nodup := (T ∪ padSet).sort_nodup (· ≤ ·)
      have hv_not_pad : v ∉ padSet := by
        intro hp; rcases Finset.mem_image.mp hp with ⟨i, _, hi⟩; omega
      have hmem_iff : v ∈ sorted ↔ v ∈ T := by
        rw [Finset.mem_sort, mem_union]; simp [hv_not_pad]
      by_cases hvT : v ∈ T
      · have hcount1 : sorted.count v = 1 := by
          rw [List.Nodup.count hnd_sort]
          simp [hmem_iff.mpr hvT]
        simp [hvT, hcount1]
      · have hcount0 : sorted.count v = 0 :=
          List.count_eq_zero.mpr (fun h => hvT (hmem_iff.mp h))
        simp [hvT, hcount0]
  have hinj : Function.Injective (fun x : V.powerset =>
      enc (encodeT ⟨x.1, Finset.mem_powerset.mp x.2⟩)) := by
    rintro ⟨T₁, h1⟩ ⟨T₂, h2⟩ heq
    dsimp only at heq
    have h1' : T₁ ⊆ V := Finset.mem_powerset.mp h1
    have h2' : T₂ ⊆ V := Finset.mem_powerset.mp h2
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ V
    · obtain ⟨hlen1, hr1_1, hdel1⟩ := henc_prop ⟨T₁, h1'⟩
      obtain ⟨hlen2, hr1_2, hdel2⟩ := henc_prop ⟨T₂, h2'⟩
      have hv_bounds := mem_Icc.mp (mem_filter.mp hv).1
      have hv_le_N : v ≤ N := by
        have h1'' : k * α ≤ 6 * k * α := by
          have : 6 * k * α = 6 * (k * α) := by ring
          omega
        have h2'' : 6 * k * α ≤ N := by
          dsimp only [N]
          exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hlm_eq : ∀ w ≤ N, lmco (encodeT ⟨T₁, h1'⟩) (nqQ k) w =
          lmco (encodeT ⟨T₂, h2'⟩) (nqQ k) w := by
        intro w hw
        rcases hcorrect with hlm | hco
        · have ha := hlm (encodeT ⟨T₁, h1'⟩) hlen1 w (by rw [hlen1]; exact hw)
          have hb := hlm (encodeT ⟨T₂, h2'⟩) hlen2 w (by rw [hlen2]; exact hw)
          rw [heq] at ha; exact ha.symm.trans hb
        · by_cases hw0 : w = 0
          · subst hw0; simp
          · have hQ2 : 2 ≤ (nqQ k).card := by rw [nqQ_card]; exact hk
            have ha := lmco_eq_co_sub_add_indicator (w := w) (encodeT ⟨T₁, h1'⟩) hQ2
              (by omega) (by rw [hlen1]; exact hw)
            have hb := lmco_eq_co_sub_add_indicator (w := w) (encodeT ⟨T₂, h2'⟩) hQ2
              (by omega) (by rw [hlen2]; exact hw)
            have hc1 := hco (encodeT ⟨T₁, h1'⟩) hlen1 w (by rw [hlen1]; exact hw)
            have hc2 := hco (encodeT ⟨T₂, h2'⟩) hlen2 w (by rw [hlen2]; exact hw)
            have hc1' := hco (encodeT ⟨T₁, h1'⟩) hlen1 (w - 1) (by rw [hlen1]; omega)
            have hc2' := hco (encodeT ⟨T₂, h2'⟩) hlen2 (w - 1) (by rw [hlen2]; omega)
            rw [heq] at hc1 hc1'
            rw [hr1_1, ← hc1, hc2, ← hc1', hc2'] at ha
            rw [hr1_2] at hb
            exact Int.ofNat.inj (ha.trans hb.symm)
      have hdeq : delta (encodeT ⟨T₁, h1'⟩) (nqQ k) v = delta (encodeT ⟨T₂, h2'⟩) (nqQ k) v := by
        rw [delta_of_two_le _ _ (by omega), delta_of_two_le _ _ (by omega),
          hlm_eq v hv_le_N, hlm_eq (v - 1) (by omega)]
      rw [hdel1 v hv, hdel2 v hv] at hdeq
      by_cases hT1 : v ∈ T₁ <;> by_cases hT2 : v ∈ T₂ <;> simp [hT1, hT2] at hdeq ⊢
    · exact ⟨fun h => absurd (h1' h) hv, fun h => absurd (h2' h) hv⟩
  have hpow_le : 2 ^ V.card ≤ 2 ^ B := by
    have hle := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_coe, Finset.card_powerset, Fintype.card_fin] at hle
  have hV_le_B : V.card ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  exact ⟨hV_le_B, le_trans (nqUniverse_card_ge hk hα) hV_le_B⟩

end Papers.arxiv_2206_10383
