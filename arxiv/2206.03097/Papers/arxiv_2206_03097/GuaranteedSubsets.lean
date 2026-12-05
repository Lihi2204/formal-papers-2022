module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Mingfu Shao, "Locality-sensitive
   bucketing functions for the edit distance", arXiv:2206.03097,
   https://arxiv.org/abs/2206.03097, DOI: https://doi.org/10.4230/LIPIcs.WABI.2022.22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import Papers.arxiv_2206_03097.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Guaranteed Subsets: Full Space, Hierarchy, and Lower Bounds (Sections 4.1–4.2)

Formalization of Sections 4.1 and 4.2 (`sec:r-guarantee`) of Ke Chen and Mingfu Shao,
*Locality-sensitive bucketing functions for the edit distance* (`arXiv:2206.03097`).

## Main definitions

* `Papers.arxiv_2206_03097.GuaranteedMonotoneConjecture`: the Section 4.2 Conjecture (lines
  675–677) that every `(r, r)`-guaranteed subset of `α^n` is `(r + 1, r + 1)`-guaranteed,
  expressed strictly as a `Prop`.

## Main results

* `Papers.arxiv_2206_03097.univ_isGuaranteed_even`,
  `Papers.arxiv_2206_03097.univ_isGuaranteed_odd`: **Lemma 6 (`lem:int-1-injective`)** —
  `α^n` is `(2r, r)`-guaranteed for even `r` and `(2r - 1, r)`-guaranteed for odd `r`.
* `Papers.arxiv_2206_03097.inter_neighborhood_nonempty_odd_gap_iff` and
  `Papers.arxiv_2206_03097.exists_odd_gap_pair`: exact characterization of the odd-`r` gap at
  distance `2r` (Section 4.1, lines 642–645; Section 6, lines 1189–1198).
* `Papers.arxiv_2206_03097.IsGuaranteed.add_two`: **Lemma 7 (`lem:r-implies-rplus2`)** —
  `(r, r)`-guaranteed implies `(r + 2, r + 2)`-guaranteed.
* `Papers.arxiv_2206_03097.IsGuaranteed.of_one_one`: **Lemma 8 (`lem:1-implies-all`)** —
  `(1, 1)`-guaranteed implies `(r, r)`-guaranteed for all `r ≥ 1`.
* `Papers.arxiv_2206_03097.IsGuaranteed.card_inter_neighborhood_one_ge` and
  `Papers.arxiv_2206_03097.IsGuaranteed.card_ge_pow_sub_one`: **Lemma 9 (`lem:tau1`)** —
  lower bounds on `|N_n^1(s) ∩ B|` and `|B| ≥ |α|^{n - 1}` for any `(1, 1)`-guaranteed subset `B`.
-/

public section

namespace Papers.arxiv_2206_03097

open Cslib.Algorithms.Lean.EditDistance

section FullSpace

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma 6 (`lem:int-1-injective`, even case)**: If `r` is even, then the full sequence space
`B = α^n` is `(2r, r)`-guaranteed. -/
theorem univ_isGuaranteed_even {n r : ℕ} (hr : Even r) :
    IsGuaranteed (Finset.univ : Finset (Fin n → α)) (2 * r) r := by
  rw [isGuaranteed_iff]
  obtain ⟨m, rfl⟩ := hr
  intro s t hdist
  obtain ⟨D, S, hsum, hsplit⟩ := exists_seq_split s t
  by_cases hD : m ≤ D
  · obtain ⟨v, h1, h2⟩ := hsplit m 0 hD (Nat.zero_le S)
    refine ⟨v, Finset.mem_univ v, ?_, ?_⟩
    · omega
    · rw [seqEditDist_comm]; omega
  · obtain ⟨v, h1, h2⟩ := hsplit D (min S (m + m - 2 * D)) le_rfl (min_le_left _ _)
    refine ⟨v, Finset.mem_univ v, ?_, ?_⟩
    · omega
    · rw [seqEditDist_comm]; omega

/-- **Lemma 6 (`lem:int-1-injective`, odd case)**: If `r` is odd, then the full sequence space
`B = α^n` is `(2r - 1, r)`-guaranteed. -/
theorem univ_isGuaranteed_odd {n r : ℕ} (hr : Odd r) :
    IsGuaranteed (Finset.univ : Finset (Fin n → α)) (2 * r - 1) r := by
  rw [isGuaranteed_iff]
  obtain ⟨m, rfl⟩ := hr
  intro s t hdist
  obtain ⟨D, S, hsum, hsplit⟩ := exists_seq_split s t
  by_cases hD : m ≤ D
  · obtain ⟨v, h1, h2⟩ := hsplit m 0 hD (Nat.zero_le S)
    refine ⟨v, Finset.mem_univ v, ?_, ?_⟩
    · omega
    · rw [seqEditDist_comm]; omega
  · obtain ⟨v, h1, h2⟩ := hsplit D (min S (2 * m - 2 * D)) le_rfl (min_le_left _ _)
    refine ⟨v, Finset.mem_univ v, ?_, ?_⟩
    · omega
    · rw [seqEditDist_comm]; omega

/-- Immediate LSB corollary of Lemma 6 (even case): `f^r_{α^n}` is `(2r, 2r + 1)`-sensitive for
even `r` (Section 4.1, lines 638–639; Table 1). -/
theorem isLSB_neighborhoodBucketing_univ_even {n r : ℕ} (hr : Even r) :
    IsLSB (neighborhoodBucketing (Finset.univ : Finset (Fin n → α)) r) (2 * r) (2 * r + 1) :=
  isLSB_neighborhoodBucketing_iff.mpr (univ_isGuaranteed_even hr)

/-- Immediate LSB corollary of Lemma 6 (odd case): `f^r_{α^n}` is `(2r - 1, 2r + 1)`-sensitive
for odd `r` (Section 4.1, lines 638–639; Table 1). -/
theorem isLSB_neighborhoodBucketing_univ_odd {n r : ℕ} (hr : Odd r) :
    IsLSB (neighborhoodBucketing (Finset.univ : Finset (Fin n → α)) r) (2 * r - 1) (2 * r + 1) :=
  isLSB_neighborhoodBucketing_iff.mpr (univ_isGuaranteed_odd hr)

omit [Fintype α] in
/-- A script is an indel script (`EditScript.IsIndel`) if and only if `numSubNe σ = 0`. -/
private theorem isIndel_iff_numSubNe_eq_zero (σ : EditScript α) :
    σ.IsIndel ↔ numSubNe σ = 0 := by
  induction σ with
  | nil =>
    simp [EditScript.isIndel_nil]
  | cons op σ ih =>
    rw [EditScript.isIndel_cons]
    cases op with
    | del a =>
      simp [ih]
    | ins b =>
      simp [ih]
    | sub a b =>
      simp only [numSubNe_cons_sub, EditOp.sub.injEq]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · simp [hab]

/-- Section 4.1 (lines 642–645) and Section 6 (lines 1189–1198) gap characterization: for odd `r`
and `s, t ∈ α^n` at edit distance `2r`, `N_n^r(s) ∩ N_n^r(t)` is nonempty if and only if some
optimal edit script from `s` to `t` uses at least one non-identity substitution (i.e., is not an
indel-only script). -/
theorem inter_neighborhood_nonempty_odd_gap_iff {n r : ℕ} (hr : Odd r) {s t : Fin n → α}
    (hdist : seqEditDist s t = 2 * r) :
    (neighborhood n r s ∩ neighborhood n r t).Nonempty ↔
      ∃ σ : EditScript α,
        EditScript.src σ = List.ofFn s ∧
        EditScript.tgt σ = List.ofFn t ∧
        EditScript.cost Costs.unit σ = 2 * r ∧
        ¬ σ.IsIndel := by
  obtain ⟨m, rfl⟩ := hr
  constructor
  · rintro ⟨v, hv⟩
    simp only [Finset.mem_inter, mem_neighborhood_iff] at hv
    obtain ⟨hsv, htv⟩ := hv
    have hvt : seqEditDist v t ≤ 2 * m + 1 := by rwa [seqEditDist_comm]
    have htri := seqEditDist_triangle s v t
    have hsv_eq : seqEditDist s v = 2 * m + 1 := by omega
    have hvt_eq : seqEditDist v t = 2 * m + 1 := by omega
    let σ₁ := optScript Costs.unit (List.ofFn s) (List.ofFn v)
    let σ₂ := optScript Costs.unit (List.ofFn v) (List.ofFn t)
    have hcompat : EditScript.tgt σ₁ = EditScript.src σ₂ := by
      rw [tgt_optScript, src_optScript]
    obtain ⟨hs, ht, hcle⟩ := compScript_spec σ₁ σ₂ hcompat
    have hc1 : EditScript.cost Costs.unit σ₁ = 2 * m + 1 :=
      (cost_optScript _ _ _).trans ((seqEditDist_eq_editDist s v).symm.trans hsv_eq)
    have hc2 : EditScript.cost Costs.unit σ₂ = 2 * m + 1 :=
      (cost_optScript _ _ _).trans ((seqEditDist_eq_editDist v t).symm.trans hvt_eq)
    have hdist_le := editDist_le_cost Costs.unit (compScript σ₁ σ₂)
    rw [hs, ht, src_optScript, tgt_optScript, ← seqEditDist_eq_editDist] at hdist_le
    have hcost_eq : EditScript.cost Costs.unit (compScript σ₁ σ₂) =
        EditScript.cost Costs.unit σ₁ + EditScript.cost Costs.unit σ₂ := by
      omega
    have hsub_add := numSubNe_compScript_of_cost_eq σ₁ σ₂ hcompat hcost_eq
    have hdi1 : numDel σ₁ = numIns σ₁ := by
      have hlen := length_src_add_numIns σ₁
      have h1 := src_optScript Costs.unit (List.ofFn s) (List.ofFn v)
      have h2 := tgt_optScript Costs.unit (List.ofFn s) (List.ofFn v)
      change (EditScript.src σ₁).length + _ = (EditScript.tgt σ₁).length + _ at hlen
      rw [h1, h2] at hlen
      simp only [List.length_ofFn] at hlen
      omega
    have hsum1 := cost_unit_eq_numDel_add_numIns_add_numSubNe σ₁
    refine ⟨compScript σ₁ σ₂, ?_, ?_, by omega, ?_⟩
    · rw [hs, src_optScript]
    · rw [ht, tgt_optScript]
    · rw [isIndel_iff_numSubNe_eq_zero]
      omega
  · rintro ⟨σ, hsrc, htgt, hcost, hnotIndel⟩
    rw [isIndel_iff_numSubNe_eq_zero] at hnotIndel
    have hlen : (EditScript.src σ).length = (EditScript.tgt σ).length := by
      rw [hsrc, htgt]; simp
    have hdi : numDel σ = numIns σ := by
      have := length_src_add_numIns σ
      omega
    have hsum := cost_unit_eq_numDel_add_numIns_add_numSubNe σ
    have hD_le : numDel σ ≤ 2 * m := by omega
    let d := min (numDel σ) m
    let k := 2 * m + 1 - 2 * d
    have hd_le : d ≤ numDel σ := min_le_left _ _
    have hk_le : k ≤ numSubNe σ := by omega
    obtain ⟨w, hwlen, h1, h2⟩ := exists_split_of_script hlen hd_le hk_le
    have hwn : w.length = n := by rw [hwlen, hsrc, List.length_ofFn]
    let v : Fin n → α := fun i ↦ w[i.1]'(by omega)
    have hv : List.ofFn v = w := by
      apply List.ext_getElem (by simp [hwn])
      intro i hi1 hi2
      simp [v]
    refine ⟨v, Finset.mem_inter.mpr ⟨mem_neighborhood_iff.mpr ?_, mem_neighborhood_iff.mpr ?_⟩⟩
    · rw [seqEditDist_eq_editDist, hv, ← hsrc]; omega
    · rw [seqEditDist_comm, seqEditDist_eq_editDist, hv, ← htgt]; omega

/-- Witness that the odd-`r` gap at `2r` is genuinely nonempty (Section 4.1, lines 642–645):
for any alphabet with `|α| > 1`, there exist `s, t ∈ α^3` with `edit(s, t) = 2` and
`N_3^1(s) ∩ N_3^1(t) = ∅`. -/
theorem exists_odd_gap_pair (hα : 1 < Fintype.card α) :
    ∃ s t : Fin 3 → α, seqEditDist s t = 2 ∧
      neighborhood 3 1 s ∩ neighborhood 3 1 t = ∅ := by
  have hcard : 1 < (Finset.univ : Finset α).card := by simpa using hα
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard
  let s : Fin 3 → α := ![a, b, a]
  let t : Fin 3 → α := ![b, a, b]
  have hham : hammingDist s t = 3 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ s i ≠ t i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [s, t, hab, Ne.symm hab]
    rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]
  have hdist_ge : 2 ≤ seqEditDist s t := by
    by_contra hlt
    have h1 : hammingDist s t ≤ 1 := seqEditDist_le_one_iff_hammingDist_le_one.mp (by omega)
    omega
  have hdist_le : seqEditDist s t ≤ 2 := by
    let σ : EditScript α := [.del a, .sub b b, .sub a a, .ins b]
    have hle := editDist_le_cost Costs.unit σ
    have hsrc : EditScript.src σ = List.ofFn s := by
      simp [σ, s, List.ofFn_succ, EditOp.src]
    have htgt : EditScript.tgt σ = List.ofFn t := by
      simp [σ, t, List.ofFn_succ, EditOp.tgt]
    have hcost : EditScript.cost Costs.unit σ = 2 := by
      simp [σ, EditOp.cost, Costs.unit_del, Costs.unit_ins]
    rw [seqEditDist_eq_editDist, ← hsrc, ← htgt]
    omega
  refine ⟨s, t, by omega, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [Finset.mem_inter, mem_neighborhood_iff,
    seqEditDist_le_one_iff_hammingDist_le_one] at hv
  have htri : hammingDist s t ≤ hammingDist s v + hammingDist v t := hammingDist_triangle s v t
  rw [hammingDist_comm v t] at htri
  omega

end FullSpace

/-! ### Properties of `(r, r)`-guaranteed subsets (Section 4.2) -/

/-- **Conjecture (Section 4.2, lines 675–677)**: If `B ⊆ α^n` is `(r, r)`-guaranteed, then `B` is
also `(r + 1, r + 1)`-guaranteed. Formulated strictly as a `Prop` (never as an axiom). -/
def GuaranteedMonotoneConjecture (α : Type*) [Fintype α] [DecidableEq α] (n r : ℕ) : Prop :=
  ∀ B : Finset (Fin n → α), IsGuaranteed B r r → IsGuaranteed B (r + 1) (r + 1)

section GuaranteedProperties

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma 7 (`lem:r-implies-rplus2`)**: If `B ⊆ α^n` is `(r, r)`-guaranteed, then `B` is
`(r + 2, r + 2)`-guaranteed. -/
theorem IsGuaranteed.add_two {n r : ℕ} {B : Finset (Fin n → α)} (hB : IsGuaranteed B r r) :
    IsGuaranteed B (r + 2) (r + 2) := by
  rw [isGuaranteed_iff] at hB ⊢
  intro s t hdist
  have hex_mid : ∃ m : Fin n → α, seqEditDist s m ≤ r ∧ seqEditDist m t ≤ 2 := by
    by_cases hle2 : seqEditDist s t ≤ 2
    · exact ⟨s, by simp, hle2⟩
    · obtain ⟨D, S, hsum, hsplit⟩ := exists_seq_split s t
      by_cases hD : 1 ≤ D
      · obtain ⟨m, h1, h2⟩ := hsplit (D - 1) S (by omega) le_rfl
        exact ⟨m, by omega, by omega⟩
      · obtain ⟨m, h1, h2⟩ := hsplit D (S - 2) le_rfl (by omega)
        exact ⟨m, by omega, by omega⟩
  obtain ⟨m, hsm, hmt⟩ := hex_mid
  obtain ⟨v, hvB, hsv, hmv⟩ := hB s m hsm
  refine ⟨v, hvB, by omega, ?_⟩
  have htri := seqEditDist_triangle t m v
  rw [seqEditDist_comm t m] at htri
  omega

/-- Strengthening of the `r = 1 → 2` step (used in both Lemma 8 and Theorem 2): if `B` is
`(1, 1)`-guaranteed and `edit(s, t) ≤ 2`, then there exists `v ∈ B` with `edit(s, v) ≤ 1` and
`edit(t, v) ≤ 2`. -/
theorem IsGuaranteed.exists_dist_le_one_two {n : ℕ} {B : Finset (Fin n → α)}
    (hB : IsGuaranteed B 1 1) {s t : Fin n → α} (hdist : seqEditDist s t ≤ 2) :
    ∃ v ∈ B, seqEditDist s v ≤ 1 ∧ seqEditDist t v ≤ 2 := by
  rw [isGuaranteed_iff] at hB
  by_cases hle1 : seqEditDist s t ≤ 1
  · obtain ⟨v, hvB, hsv, htv⟩ := hB s t hle1
    exact ⟨v, hvB, hsv, by omega⟩
  have hdist2 : seqEditDist s t = 2 := by omega
  have hne_st : s ≠ t := by
    intro h; subst h; simp at hdist2
  have hex_diff : ∀ a : α, ∃ c : α, c ≠ a := by
    have ⟨j, hj⟩ : ∃ j : Fin n, s j ≠ t j := by
      by_contra hall
      push Not at hall
      exact hne_st (funext hall)
    intro a
    by_cases hsa : s j = a
    · exact ⟨t j, by rwa [← hsa, ne_comm]⟩
    · exact ⟨s j, hsa⟩
  let σ := optScript Costs.unit (List.ofFn s) (List.ofFn t)
  have hsrc : EditScript.src σ = List.ofFn s := src_optScript _ _ _
  have htgt : EditScript.tgt σ = List.ofFn t := tgt_optScript _ _ _
  have hcost : EditScript.cost Costs.unit σ = 2 :=
    (cost_optScript _ _ _).trans ((seqEditDist_eq_editDist s t).symm.trans hdist2)
  have hdi : numDel σ = numIns σ := by
    have hlen := length_src_add_numIns σ
    rw [hsrc, htgt] at hlen
    simp only [List.length_ofFn] at hlen
    omega
  by_cases hdel0 : numDel σ = 0
  · -- Case 1: both edits are substitutions.
    have hham_st : hammingDist s t ≤ 2 := by
      have hle := hammingDist_le_cost_of_no_indel σ hdel0 (by omega) s t hsrc htgt
      omega
    obtain ⟨i, hi⟩ : ∃ i : Fin n, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hne_st (funext hall)
    let m : Fin n → α := Function.update s i (t i)
    have hsm : seqEditDist s m ≤ 1 := seqEditDist_update_self_le_one s i (t i)
    obtain ⟨v, hvB, hsv, hmv⟩ := hB s m hsm
    have hv_upd : v = Function.update s i (v i) :=
      eq_update_of_seqEditDist_le_one_update (Ne.symm hi) hsv hmv
    have hsub_ham : (Finset.univ.filter fun k : Fin n ↦ v k ≠ t k) ⊆
        Finset.univ.filter fun k : Fin n ↦ s k ≠ t k := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki; exact hi
      · rw [hv_upd, Function.update_of_ne hki] at hk
        exact hk
    have hham_vt : hammingDist v t ≤ 2 :=
      (Finset.card_le_card hsub_ham).trans hham_st
    refine ⟨v, hvB, hsv, ?_⟩
    rw [seqEditDist_comm]
    exact (seqEditDist_le_hammingDist v t).trans hham_vt
  · -- Case 2: one deletion and one insertion.
    have hdel_pos : 0 < numDel σ := by omega
    obtain ⟨k, hklt, hset⟩ := exists_del_idx_set σ hdel_pos
    have hkn : k < n := by rw [hsrc, List.length_ofFn] at hklt; exact hklt
    let i : Fin n := ⟨k, hkn⟩
    obtain ⟨c, hc⟩ := hex_diff (s i)
    let m : Fin n → α := Function.update s i c
    have hsm : seqEditDist s m ≤ 1 := seqEditDist_update_self_le_one s i c
    obtain ⟨v, hvB, hsv, hmv⟩ := hB s m hsm
    have hv_upd : v = Function.update s i (v i) :=
      eq_update_of_seqEditDist_le_one_update hc hsv hmv
    obtain ⟨σ', hs', ht', hc'⟩ := hset (v i)
    have hlist_eq : List.ofFn v = (List.ofFn s).set k (v i) := by
      rw [hv_upd]
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      have hjn : j < n := by simpa only [List.length_ofFn] using hj1
      rw [List.getElem_ofFn, List.getElem_set]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have : (⟨j, hjn⟩ : Fin n) = i := Fin.ext rfl
        rw [this, Function.update_self]
      · have hne : (⟨j, hjn⟩ : Fin n) ≠ i := fun h ↦ hjk (congrArg Fin.val h)
        simp [Ne.symm hjk, Function.update_of_ne hne]
    have hvt : seqEditDist v t ≤ 2 := by
      have hle := editDist_le_cost Costs.unit σ'
      rw [hs', ht', hsrc, htgt, ← hlist_eq, hc', hcost] at hle
      rw [seqEditDist_eq_editDist]
      exact hle
    refine ⟨v, hvB, hsv, ?_⟩
    rwa [seqEditDist_comm]

/-- The `r = 1` case of the Section 4.2 Conjecture holds unconditionally. -/
theorem guaranteedMonotoneConjecture_one (n : ℕ) :
    GuaranteedMonotoneConjecture α n 1 := by
  intro B hB
  rw [isGuaranteed_iff]
  intro s t hdist
  obtain ⟨v, hvB, hsv, htv⟩ := hB.exists_dist_le_one_two hdist
  exact ⟨v, hvB, by omega, htv⟩

/-- **Lemma 8 (`lem:1-implies-all`)**: If `B ⊆ α^n` is `(1, 1)`-guaranteed, then `B` is
`(r, r)`-guaranteed for all `r ≥ 1`. -/
theorem IsGuaranteed.of_one_one {n : ℕ} {B : Finset (Fin n → α)} (hB : IsGuaranteed B 1 1)
    {r : ℕ} (hr : 1 ≤ r) : IsGuaranteed B r r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => omega
    | 1 => exact hB
    | 2 => exact guaranteedMonotoneConjecture_one n B hB
    | r' + 3 =>
      have hprev : IsGuaranteed B (r' + 1) (r' + 1) := ih (r' + 1) (by omega) (by omega)
      exact hprev.add_two

/-- **Lemma 9(i) (`lem:tau1`)**: If `B ⊆ α^n` is `(1, 1)`-guaranteed, then for every `s ∈ α^n`,
`|N_n^1(s) ∩ B| ≥ 1` if `s ∈ B`, and `|N_n^1(s) ∩ B| ≥ n` if `s ∉ B`. -/
theorem IsGuaranteed.card_inter_neighborhood_one_ge {n : ℕ} {B : Finset (Fin n → α)}
    (hB : IsGuaranteed B 1 1) (s : Fin n → α) :
    (if s ∈ B then 1 else n) ≤ (neighborhood n 1 s ∩ B).card := by
  split_ifs with hsB
  · exact Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨self_mem_neighborhood s, hsB⟩⟩
  · rw [isGuaranteed_iff] at hB
    obtain ⟨v₀, hv₀B, _, _⟩ := hB s s (by simp)
    have hv₀ne : v₀ ≠ s := fun h ↦ hsB (h ▸ hv₀B)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v₀ i₀ ≠ s i₀ := by
      by_contra hall; push Not at hall; exact hv₀ne (funext hall)
    have hex_diff : ∀ i : Fin n, ∃ c : α, c ≠ s i := fun i ↦ by
      by_cases hsi : s i = v₀ i₀
      · exact ⟨s i₀, by rw [hsi]; exact Ne.symm hi₀⟩
      · exact ⟨v₀ i₀, Ne.symm hsi⟩
    have hex_nbr : ∀ i : Fin n, ∃ v ∈ neighborhood n 1 s ∩ B,
        v = Function.update s i (v i) ∧ v i ≠ s i := by
      intro i
      obtain ⟨c, hc⟩ := hex_diff i
      let t := Function.update s i c
      obtain ⟨v, hvB, hsv, htv⟩ := hB s t (seqEditDist_update_self_le_one s i c)
      have hv_upd : v = Function.update s i (v i) :=
        eq_update_of_seqEditDist_le_one_update hc hsv htv
      have hvi_ne : v i ≠ s i := by
        intro heq
        have hvs : v = s := by rw [hv_upd, heq, Function.update_eq_self]
        exact hsB (hvs ▸ hvB)
      exact ⟨v, Finset.mem_inter.mpr ⟨mem_neighborhood_iff.mpr hsv, hvB⟩, hv_upd, hvi_ne⟩
    choose f hf_mem hf_upd hf_ne using hex_nbr
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hval := congrFun hij i
      rw [hf_upd i, hf_upd j, Function.update_self, Function.update_of_ne hne] at hval
      exact hf_ne i hval
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (neighborhood n 1 s ∩ B).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact hf_mem i

/-- **Lemma 9(ii) (`lem:tau1`, division-free form)**: If `B ⊆ α^n` is `(1, 1)`-guaranteed over a
nonempty finite alphabet `α`, then `|α|^n ≤ |α| * |B|`. -/
theorem IsGuaranteed.card_alphabet_mul_card_ge [Nonempty α] {n : ℕ} {B : Finset (Fin n → α)}
    (hB : IsGuaranteed B 1 1) :
    Fintype.card α ^ n ≤ Fintype.card α * B.card := by
  cases n with
  | zero =>
    rw [pow_zero]
    obtain ⟨v, hvB, _, _⟩ := (isGuaranteed_iff.mp hB) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (by simp)
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨v, hvB⟩
    have hαpos : 0 < Fintype.card α := Fintype.card_pos
    exact Nat.mul_pos hαpos hBpos
  | succ m =>
    have hdouble : ∑ s : Fin (m + 1) → α, (neighborhood (m + 1) 1 s ∩ B).card =
        ((m + 1) * (Fintype.card α - 1) + 1) * B.card := by
      calc ∑ s : Fin (m + 1) → α, (neighborhood (m + 1) 1 s ∩ B).card
          = ∑ s : Fin (m + 1) → α, ∑ v ∈ B, if seqEditDist s v ≤ 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext v
            simp [mem_neighborhood_iff, and_comm]
        _ = ∑ v ∈ B, ∑ s : Fin (m + 1) → α, if seqEditDist s v ≤ 1 then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ v ∈ B, (neighborhood (m + 1) 1 v).card := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext s
            simp [mem_neighborhood_iff, seqEditDist_comm]
        _ = ∑ _v ∈ B, ((m + 1) * (Fintype.card α - 1) + 1) :=
            Finset.sum_congr rfl fun v _ ↦ card_neighborhood_one (m + 1) v
        _ = ((m + 1) * (Fintype.card α - 1) + 1) * B.card := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hlow : B.card + (m + 1) * (Fintype.card α ^ (m + 1) - B.card) ≤
        ∑ s : Fin (m + 1) → α, (neighborhood (m + 1) 1 s ∩ B).card := by
      calc B.card + (m + 1) * (Fintype.card α ^ (m + 1) - B.card)
          = ∑ s ∈ B, 1 + ∑ s ∈ Finset.univ \ B, (m + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul,
              Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, Nat.mul_comm]
        _ = ∑ s : Fin (m + 1) → α, if s ∈ B then 1 else (m + 1) := by
            have hite : ∀ (f g : (Fin (m + 1) → α) → ℕ),
                ∑ s : Fin (m + 1) → α, (if s ∈ B then f s else g s) =
                  ∑ s ∈ B, f s + ∑ s ∈ Finset.univ \ B, g s := by
              intro f g
              have hpart : (Finset.univ : Finset (Fin (m + 1) → α)) = B ∪ (Finset.univ \ B) :=
                (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
              conv_lhs => rw [hpart]
              rw [Finset.sum_union Finset.disjoint_sdiff]
              congr 1
              · exact Finset.sum_congr rfl fun s hs ↦ by simp [hs]
              · exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_sdiff.mp hs).2]
            exact (hite (fun _ ↦ 1) (fun _ ↦ m + 1)).symm
        _ ≤ ∑ s : Fin (m + 1) → α, (neighborhood (m + 1) 1 s ∩ B).card :=
            Finset.sum_le_sum fun s _ ↦ hB.card_inter_neighborhood_one_ge s
    have hB_le : B.card ≤ Fintype.card α ^ (m + 1) := by
      calc B.card ≤ (Finset.univ : Finset (Fin (m + 1) → α)).card :=
            Finset.card_le_card (Finset.subset_univ B)
        _ = Fintype.card α ^ (m + 1) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hα_pos : 1 ≤ Fintype.card α := Fintype.card_pos
    have hcomb : (m + 1) * Fintype.card α ^ (m + 1) ≤
        (m + 1) * (Fintype.card α * B.card) := by
      have h1 : B.card + (m + 1) * (Fintype.card α ^ (m + 1) - B.card) ≤
          ((m + 1) * (Fintype.card α - 1) + 1) * B.card := hlow.trans_eq hdouble
      zify [hB_le, hα_pos] at h1 ⊢
      linarith
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.succ_pos m)

/-- **Lemma 9(ii) (`lem:tau1`)**: If `B ⊆ α^n` is `(1, 1)`-guaranteed over a nonempty finite
alphabet `α`, then `|B| ≥ |α|^{n - 1}`. -/
theorem IsGuaranteed.card_ge_pow_sub_one [Nonempty α] {n : ℕ} {B : Finset (Fin n → α)}
    (hB : IsGuaranteed B 1 1) :
    Fintype.card α ^ (n - 1) ≤ B.card := by
  cases n with
  | zero =>
    obtain ⟨v, hvB, _, _⟩ := (isGuaranteed_iff.mp hB) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (by simp)
    simpa using Finset.card_pos.mpr ⟨v, hvB⟩
  | succ m =>
    have hmul := hB.card_alphabet_mul_card_ge
    rw [pow_succ'] at hmul
    rw [Nat.add_sub_cancel]
    exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos

end GuaranteedProperties

end Papers.arxiv_2206_03097
