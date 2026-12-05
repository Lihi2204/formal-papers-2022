module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Distribution of runs and
   patterns in four state trials", arXiv:2211.00774v2, https://arxiv.org/abs/2211.00774, DOI:
   https://doi.org/10.5666/KMJ.2024.64.2.287. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00774.MultinomialRunSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Longest and Shortest Run-Length Distributions and Joint Multiplicities

This module formalizes Section 4 of Jungtaek Oh,
*"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`):

1. **Longest run-length distribution (`prob_longestRunRV_eq`, Theorem 4.1)**: exact probability mass
   function of $L_n$, the longest contiguous run of `B`'s in $n$ i.i.d. four-state trials,
   together with a concrete four-state kernel witness (`witness_longestRunRV_eq`).
2. **Joint distribution of longest run length and multiplicity
   (`prob_longestRunRV_and_freq_eq`, `prob_longestRunRV_zero_and_freq_eq`,
   `prob_longestRunRV_and_freq_zero_eq`, Theorem 4.2)**: exact joint probability mass function of
   $(L_n, NL_n)$ for $1 \le \ell$ and $1 \le x$ (repaired by removing the invalid trailing-run
   restriction $i \le n - x(\ell + 1)$), together with companion boundary lemmas for $\ell = 0$
   and $x = 0$.
3. **Shortest run-length distribution (`prob_shortestRunRV_eq`, `prob_shortestRunRV_zero_eq`,
   Theorem 4.3)**: exact probability mass function of $M_n$, the shortest contiguous run of `B`'s,
   for both $1 \le s$ and the zero-run case $s = 0$ (repaired by restoring the prefactor $P_b^n$
   and summing exponents over all $t \in \{1\} \cup \{s + 1, \dots, n\}$ rather than truncating at
   $n - s$).
4. **Joint distribution of shortest run length and multiplicity
   (`prob_shortestRunRV_and_freq_eq`, `prob_shortestRunRV_zero_and_freq_eq`,
   `prob_shortestRunRV_and_freq_zero_eq`, Theorem 4.4)**: exact joint probability mass function of
   $(M_n, NM_n)$ for $1 \le s$ and $1 \le x$ (repaired with trailing-run range
   $i \in \{0, s, s + 1, \dots, n\}$ and ratio factor $(P_d / P_b)^{\sum z_t}$), together with
   companion boundary lemmas for $s = 0$ and $x = 0$.

## Main declarations

- `prob_longestRunRV_eq`, `witness_longestRunRV_eq`.
- `prob_longestRunRV_and_freq_eq`, `prob_longestRunRV_zero_and_freq_eq`,
  `prob_longestRunRV_and_freq_zero_eq`.
- `prob_shortestRunRV_eq`, `prob_shortestRunRV_zero_eq`.
- `prob_shortestRunRV_and_freq_eq`, `prob_shortestRunRV_zero_and_freq_eq`,
  `prob_shortestRunRV_and_freq_zero_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2211_00774

private lemma foldr_max_le_iff (tokens : List SepToken) (l : ℕ) :
    (tokens.map Prod.fst).foldr max 0 ≤ l ↔ ∀ p ∈ tokens, p.1 ≤ l := by
  induction tokens with
  | nil => simp
  | cons p ts ih =>
    simp only [List.map_cons, List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

private lemma one_le_count_iff {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    1 ≤ xs.count a ↔ a ∈ xs :=
  ⟨fun h ↦ List.count_pos_iff.mp (by omega), fun h ↦ Nat.succ_le_of_lt (List.count_pos_iff.mpr h)⟩

private lemma exists_fst_eq_of_foldr_max_eq (tokens : List SepToken) {l : ℕ} (hl : 1 ≤ l)
    (hfold : (tokens.map Prod.fst).foldr max 0 = l) :
    ∃ p ∈ tokens, p.1 = l := by
  induction tokens with
  | nil => simp at hfold; omega
  | cons p ts ih =>
    simp only [List.map_cons, List.foldr_cons] at hfold
    by_cases hpl : p.1 = l
    · exact ⟨p, List.mem_cons_self, hpl⟩
    · have hle : max p.1 ((ts.map Prod.fst).foldr max 0) ≤ l := le_of_eq hfold
      rcases Nat.max_le.mp hle with ⟨hp_le, hts_le⟩
      have hts_eq : (ts.map Prod.fst).foldr max 0 = l := by omega
      obtain ⟨q, hq, hql⟩ := ih hts_eq
      exact ⟨q, List.mem_cons_of_mem p hq, hql⟩

private lemma foldr_max_eq_iff (tokens : List SepToken) (i l : ℕ) :
    max ((tokens.map Prod.fst).foldr max 0) i = l ↔
      (∀ p ∈ tokens, p.1 ≤ l) ∧ i ≤ l ∧
        (1 ≤ (tokens.map Prod.fst).count l ∨ i = l) := by
  have hle_iff := foldr_max_le_iff tokens l
  have hmem_iff : 1 ≤ (tokens.map Prod.fst).count l ↔ ∃ p ∈ tokens, p.1 = l := by
    rw [one_le_count_iff, List.mem_map]
  constructor
  · intro hmax
    have h1 : (tokens.map Prod.fst).foldr max 0 ≤ l :=
      (Nat.max_le.mp (le_of_eq hmax)).1
    have h2 : i ≤ l :=
      (Nat.max_le.mp (le_of_eq hmax)).2
    refine ⟨hle_iff.mp h1, h2, ?_⟩
    by_cases hil : i = l
    · exact Or.inr hil
    · left
      rw [hmem_iff]
      have hfold_eq : (tokens.map Prod.fst).foldr max 0 = l := by omega
      exact exists_fst_eq_of_foldr_max_eq tokens (by omega) hfold_eq
  · rintro ⟨hall, hil, hhit⟩
    have h1 : (tokens.map Prod.fst).foldr max 0 ≤ l := hle_iff.mpr hall
    rcases hhit with hcnt | rfl
    · obtain ⟨p, hp, rfl⟩ := hmem_iff.mp hcnt
      have hge : p.1 ≤ (tokens.map Prod.fst).foldr max 0 :=
        (foldr_max_le_iff tokens ((tokens.map Prod.fst).foldr max 0)).mp le_rfl p hp
      omega
    · exact Nat.max_eq_right h1

private lemma foldr_min_eq_iff (rs : List ℕ) (acc s : ℕ) :
    rs.foldr min acc = s ↔ (s ≤ acc ∧ ∀ u ∈ rs, s ≤ u) ∧ (acc = s ∨ s ∈ rs) := by
  induction rs with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      or_false]
    omega
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hle : s ≤ min x (xs.foldr min acc) := ge_of_eq h
      rcases Nat.le_min.mp hle with ⟨hsx, hsfold⟩
      by_cases hxs : xs.foldr min acc = s
      · obtain ⟨⟨hsacc, hsall⟩, hhit⟩ := ih.mp hxs
        exact ⟨⟨hsacc, hsx, hsall⟩, hhit.imp_right Or.inr⟩
      · have hx_eq : x = s := by omega
        have hsall : ∀ u ∈ xs, s ≤ u := fun u hu ↦ by
          have : xs.foldr min acc ≤ u := by
            clear h hx_eq hle hsx hsfold hxs ih
            induction xs with
            | nil => cases hu
            | cons y ys ih2 =>
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hu with rfl | hys
              · exact Nat.min_le_left _ _
              · exact (Nat.min_le_right _ _).trans (ih2 hys)
          omega
        have hsacc : s ≤ acc := by
          have : xs.foldr min acc ≤ acc := by
            clear h hx_eq hle hsx hsfold hxs ih hsall
            induction xs with
            | nil => exact le_rfl
            | cons y ys ih2 =>
              simp only [List.foldr_cons]
              exact (Nat.min_le_right _ _).trans ih2
          omega
        exact ⟨⟨hsacc, hsx, hsall⟩, Or.inr (Or.inl hx_eq.symm)⟩
    · rintro ⟨⟨hsacc, hsx, hsall⟩, hhit⟩
      rcases hhit with hacc_eq | hx_eq | hmem
      · have hfold : xs.foldr min acc = s := (ih.mpr ⟨⟨by omega, hsall⟩, Or.inl hacc_eq⟩)
        rw [hfold]
        exact Nat.min_eq_right hsx
      · have hfold_ge : s ≤ xs.foldr min acc := by
          clear hsx hx_eq ih
          induction xs with
          | nil => exact hsacc
          | cons y ys ih_xs =>
            simp only [List.foldr_cons]
            exact Nat.le_min.mpr ⟨hsall y List.mem_cons_self,
              ih_xs fun u hu ↦ hsall u (List.mem_cons_of_mem y hu)⟩
        rw [← hx_eq]
        exact Nat.min_eq_left hfold_ge
      · have hfold : xs.foldr min acc = s := (ih.mpr ⟨⟨hsacc, hsall⟩, Or.inr hmem⟩)
        rw [hfold]
        exact Nat.min_eq_right hsx

private lemma shortestRun_reconstructFromTokens_eq_iff {tokens : List SepToken} {i s : ℕ}
    (hs : 1 ≤ s) :
    List.shortestRun .B (List.reconstructFromTokens TrialState.B tokens i) = s ↔
      (∀ p ∈ tokens, p.1 = 0 ∨ s ≤ p.1) ∧ (i = 0 ∨ s ≤ i) ∧
        (1 ≤ (tokens.map Prod.fst).count s ∨ i = s) := by
  rw [List.shortestRun_reconstructFromTokens]
  let L : List ℕ := (tokens.filterMap fun p ↦ if p.1 = 0 then none else some p.1) ++
    (if i = 0 then [] else [i])
  change (match L with | [] => 0 | r :: rs => rs.foldr min r) = s ↔ _
  have hmatch : (match L with | [] => 0 | r :: rs => rs.foldr min r) = s ↔
      (∀ u ∈ L, s ≤ u) ∧ s ∈ L := by
    rcases L with _ | ⟨r, rs⟩
    · simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, iff_false]
      omega
    · rw [foldr_min_eq_iff]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto
  have hmem_L : ∀ u : ℕ, u ∈ L ↔ (∃ p ∈ tokens, p.1 ≠ 0 ∧ p.1 = u) ∨ (i ≠ 0 ∧ i = u) := by
    intro u
    simp only [L, List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
      Option.some.injEq]
    constructor
    · rintro (⟨p, hp, hp0, rfl⟩ | hi)
      · exact Or.inl ⟨p, hp, hp0, rfl⟩
      · by_cases hi0 : i = 0
        · simp [hi0] at hi
        · simp only [hi0, ↓reduceIte, List.mem_singleton] at hi
          exact Or.inr ⟨hi0, hi.symm⟩
    · rintro (⟨p, hp, hp0, rfl⟩ | ⟨hi0, rfl⟩)
      · exact Or.inl ⟨p, hp, hp0, rfl⟩
      · exact Or.inr (by simp [hi0])
  rw [hmatch]
  have hall_iff : (∀ u ∈ L, s ≤ u) ↔ (∀ p ∈ tokens, p.1 = 0 ∨ s ≤ p.1) ∧ (i = 0 ∨ s ≤ i) := by
    constructor
    · intro hall
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · by_cases hp0 : p.1 = 0
        · exact Or.inl hp0
        · exact Or.inr (hall p.1 ((hmem_L p.1).mpr (Or.inl ⟨p, hp, hp0, rfl⟩)))
      · by_cases hi0 : i = 0
        · exact Or.inl hi0
        · exact Or.inr (hall i ((hmem_L i).mpr (Or.inr ⟨hi0, rfl⟩)))
    · rintro ⟨htok, hi⟩ u hu
      rcases (hmem_L u).mp hu with ⟨p, hp, hp0, rfl⟩ | ⟨hi0, rfl⟩
      · rcases htok p hp with h0 | hle
        · exact absurd h0 hp0
        · exact hle
      · rcases hi with h0 | hle
        · exact absurd h0 hi0
        · exact hle
  have hs_mem_iff : s ∈ L ↔ 1 ≤ (tokens.map Prod.fst).count s ∨ i = s := by
    rw [hmem_L, one_le_count_iff, List.mem_map]
    constructor
    · rintro (⟨p, hp, _, rfl⟩ | ⟨_, rfl⟩)
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨p, hp, rfl⟩ | rfl)
      · exact Or.inl ⟨p, hp, by omega, rfl⟩
      · exact Or.inr ⟨by omega, rfl⟩
  rw [hall_iff, hs_mem_iff, and_assoc]

private lemma longestRunFreq_eq_zero_iff (w : List TrialState) :
    List.longestRunFreq .B w = 0 ↔ List.longestRun .B w = 0 := by
  set tokens := List.separatorTokens TrialState.B w
  set i := List.trailingRun TrialState.B w
  have hw : List.reconstructFromTokens TrialState.B tokens i = w :=
    List.reconstructFromTokens_separatorTokens TrialState.B w
  rw [← hw, List.longestRun_reconstructFromTokens, List.longestRunFreq_reconstructFromTokens]
  dsimp only
  set l := max ((tokens.map Prod.fst).foldr max 0) i with hl_def
  by_cases hl0 : l = 0
  · simp [hl0]
  · rw [ite_eq_right hl0]
    have hhit := ((foldr_max_eq_iff tokens i l).mp hl_def.symm).2.2
    have hpos : 1 ≤ (tokens.map Prod.fst).count l + if i = l then 1 else 0 := by
      rcases hhit with hcnt | hil
      · omega
      · simp [hil]
    constructor
    · intro h0; omega
    · intro h0; exact absurd h0 hl0

private lemma shortestRunFreq_eq_zero_iff (w : List TrialState) :
    List.shortestRunFreq .B w = 0 ↔ List.shortestRun .B w = 0 := by
  set tokens := List.separatorTokens TrialState.B w
  set i := List.trailingRun TrialState.B w
  have hw : List.reconstructFromTokens TrialState.B tokens i = w :=
    List.reconstructFromTokens_separatorTokens TrialState.B w
  rw [← hw, List.shortestRunFreq_reconstructFromTokens]
  dsimp only
  set s := List.shortestRun .B (List.reconstructFromTokens TrialState.B tokens i) with hs_def
  by_cases hs0 : s = 0
  · simp [hs0]
  · rw [ite_eq_right hs0]
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hhit := ((shortestRun_reconstructFromTokens_eq_iff hs1).mp hs_def.symm).2.2
    have hpos : 1 ≤ (tokens.map Prod.fst).count s + if i = s then 1 else 0 := by
      rcases hhit with hcnt | his
      · omega
      · simp [his]
    constructor
    · intro h0; omega
    · intro h0; exact absurd h0 hs0

private lemma prob_noB_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ} {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (n : ℕ) :
    P.real {ω | TrialState.B ∉ prefixWord X n ω} = (1 - Pb) ^ n := by
  have hev : {ω | TrialState.B ∉ prefixWord X n ω} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), (X i.1) ⁻¹' ({TrialState.B}ᶜ : Set TrialState) := by
    ext ω
    simp [prefixWord_def]
  have hfin : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X i.1) P :=
    hIndep.precomp Fin.val_injective
  have hmeas_set : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MeasurableSet ({TrialState.B}ᶜ : Set TrialState) := fun _ _ ↦
    (measurableSet_singleton TrialState.B).compl
  rw [hev, measureReal_def, hfin.measure_inter_preimage_eq_mul Finset.univ hmeas_set,
    ENNReal.toReal_prod]
  have hsingle : ∀ i : Fin n,
      (P ((X i.1) ⁻¹' ({TrialState.B}ᶜ : Set TrialState))).toReal = 1 - Pb := by
    intro i
    have hcomp : (X i.1) ⁻¹' ({TrialState.B}ᶜ : Set TrialState) =
        ((X i.1) ⁻¹' ({TrialState.B} : Set TrialState))ᶜ := rfl
    rw [hcomp, measure_compl (hMeas i.1 (measurableSet_singleton TrialState.B))
        (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have heqB : ((X i.1) ⁻¹' ({TrialState.B} : Set TrialState)) = {ω | X i.1 ω = .B} := rfl
    rw [heqB, ← measureReal_def, hIdent i.1 .B, stateProb_B]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 1. Distribution of the Longest Run Length (Section 4.1, Theorem 4.1) -/

/-- Exact probability mass function of $L_n$, the maximum length of a contiguous run of `B`'s
in $n$ i.i.d. four-state trials (`arXiv:2211.00774v2`, Section 4.1, Theorem 4.1). -/
theorem prob_longestRunRV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    (n l : ℕ) :
    P.real {ω | longestRunRV n X ω = l} =
      Pb ^ n * ∑ i ∈ Finset.Icc 0 l,
        ∑ p ∈ tripleProfiles (l + 1) n (fun x' y' z' ↦
          (∑ j : Fin (l + 1), (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
            (1 ≤ x' ⟨l, Nat.lt_succ_self l⟩ ∨ 1 ≤ y' ⟨l, Nat.lt_succ_self l⟩ ∨
              1 ≤ z' ⟨l, Nat.lt_succ_self l⟩ ∨ i = l)),
          (tripleMultinomial p.1 p.2.1 p.2.2 : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | longestRunRV n X ω = l} =
      {ω | List.longestRun .B (prefixWord X n ω) = l} := rfl
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := fun w ↦ List.longestRun .B w = l)]
  refine sum_sepToken_fibers hPb n (l + 1) (Finset.Icc 0 l)
    (fun i x' y' z' ↦
      (∑ j : Fin (l + 1), (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
        (1 ≤ x' ⟨l, Nat.lt_succ_self l⟩ ∨ 1 ≤ y' ⟨l, Nat.lt_succ_self l⟩ ∨
          1 ≤ z' ⟨l, Nat.lt_succ_self l⟩ ∨ i = l))
    (fun w ↦ List.longestRun .B w = l)
    (fun _ _ _ _ _ h ↦ h.1) ?_
  intro tokens i hlen
  rw [List.length_reconstructFromTokens] at hlen
  rw [List.longestRun_reconstructFromTokens, foldr_max_eq_iff]
  constructor
  · rintro ⟨hall, hil, hhit⟩
    have hi_mem : i ∈ Finset.Icc 0 l := Finset.mem_Icc.mpr ⟨Nat.zero_le i, hil⟩
    have hlt : ∀ p ∈ tokens, p.1 < l + 1 := fun p hp ↦ Nat.lt_succ_of_le (hall p hp)
    obtain ⟨x', y', z', htok⟩ := exists_sepProfile_of_lt tokens hlt
    have hlen' : (∑ j : Fin (l + 1), (j.1 + 1) * (x' j + y' j + z' j)) + i = n := by
      have hl := length_reconstructFromTokens_of_mem_sepTokensOfProfile htok i
      rw [List.length_reconstructFromTokens] at hl
      omega
    rw [count_fst_of_mem_sepTokensOfProfile htok l, dite_eq_left (Nat.lt_succ_self l)] at hhit
    have hdisj : 1 ≤ x' ⟨l, Nat.lt_succ_self l⟩ ∨ 1 ≤ y' ⟨l, Nat.lt_succ_self l⟩ ∨
        1 ≤ z' ⟨l, Nat.lt_succ_self l⟩ ∨ i = l := by
      rcases hhit with hsum | rfl
      · omega
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact ⟨hi_mem, x', y', z', htok, hlen', hdisj⟩
  · rintro ⟨hi_mem, x', y', z', htok, _, hdisj⟩
    have hil : i ≤ l := (Finset.mem_Icc.mp hi_mem).2
    have hsupp := (List.mem_wordsWithCount.mp htok).1
    have hall : ∀ p ∈ tokens, p.1 ≤ l := fun p hp ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (hsupp p hp)).1)
    rw [count_fst_of_mem_sepTokensOfProfile htok l, dite_eq_left (Nat.lt_succ_self l)]
    refine ⟨hall, hil, ?_⟩
    rcases hdisj with hx | hy | hz | rfl
    · left; omega
    · left; omega
    · left; omega
    · right; rfl

/-- Concrete four-state kernel witness instantiating Theorem 4.1 (`prob_longestRunRV_eq`) on
`canonicalMeasure` at $(n, \ell) = (2, 1)$ with $(P_a, P_b, P_c, P_d) = (1/10, 1/5, 3/10, 2/5)$:
$P(L_2 = 1) = 2 \cdot (1/5) \cdot (1/10 + 3/10 + 2/5) = 8/25$. -/
theorem witness_longestRunRV_eq :
    (canonicalMeasure (Pa := 1 / 10) (Pb := 1 / 5) (Pc := 3 / 10) (Pd := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).real
        {ω | longestRunRV 2 canonicalTrial ω = 1} = 8 / 25 := by
  rw [prob_longestRunRV_eq (Pa := 1 / 10) (Pb := 1 / 5) (Pc := 3 / 10) (Pd := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    measurable_canonicalTrial
    (iIndepFun_canonicalTrial (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (prob_canonicalTrial_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    2 1]
  let e0 : Fin (1 + 1) → ℕ := fun j ↦ if j.1 = 0 then 1 else 0
  let e1 : Fin (1 + 1) → ℕ := fun j ↦ if j.1 = 1 then 1 else 0
  let z0 : Fin (1 + 1) → ℕ := fun _ ↦ 0
  have he0_0 : e0 0 = 1 := rfl
  have he0_1 : e0 1 = 0 := rfl
  have he1_0 : e1 0 = 0 := rfl
  have he1_1 : e1 1 = 1 := rfl
  have hz0_0 : z0 0 = 0 := rfl
  have hz0_1 : z0 1 = 0 := rfl
  have hforall2 : ∀ (P : Fin (1 + 1) → Prop), (∀ j : Fin (1 + 1), P j) ↔ P 0 ∧ P 1 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ⟨j, hj⟩ ↦ by
      match j, hj with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | _ + 2, h => omega⟩
  have hsum2 : ∀ (f : Fin (1 + 1) → ℕ), (∑ j : Fin (1 + 1), f j) = f 0 + f 1 :=
    fun f ↦ Fin.sum_univ_two f
  have hprod2 : ∀ (f : Fin (1 + 1) → ℕ), (∏ j : Fin (1 + 1), f j) = f 0 * f 1 :=
    fun f ↦ Fin.prod_univ_two f
  have hv0 : (0 : Fin (1 + 1)).1 = 0 := rfl
  have hv1 : (1 : Fin (1 + 1)).1 = 1 := rfl
  have hf1 : (⟨1, Nat.lt_succ_self 1⟩ : Fin (1 + 1)) = 1 := rfl
  have hprof0 : tripleProfiles (1 + 1) 2 (fun x' y' z' ↦
      (∑ j : Fin (1 + 1), (j.1 + 1) * (x' j + y' j + z' j)) + 0 = 2 ∧
        (1 ≤ x' ⟨1, Nat.lt_succ_self 1⟩ ∨ 1 ≤ y' ⟨1, Nat.lt_succ_self 1⟩ ∨
          1 ≤ z' ⟨1, Nat.lt_succ_self 1⟩ ∨ (0 : ℕ) = 1)) =
      {(e1, z0, z0), (z0, e1, z0), (z0, z0, e1)} := by
    ext ⟨x', y', z'⟩
    simp only [mem_tripleProfiles, hsum2, hv0, hv1, hf1,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, funext_iff, hforall2,
      he1_0, he1_1, hz0_0, hz0_1]
    omega
  have hprof1 : tripleProfiles (1 + 1) 2 (fun x' y' z' ↦
      (∑ j : Fin (1 + 1), (j.1 + 1) * (x' j + y' j + z' j)) + 1 = 2 ∧
        (1 ≤ x' ⟨1, Nat.lt_succ_self 1⟩ ∨ 1 ≤ y' ⟨1, Nat.lt_succ_self 1⟩ ∨
          1 ≤ z' ⟨1, Nat.lt_succ_self 1⟩ ∨ (1 : ℕ) = 1)) =
      {(e0, z0, z0), (z0, e0, z0), (z0, z0, e0)} := by
    ext ⟨x', y', z'⟩
    simp only [mem_tripleProfiles, hsum2, hv0, hv1, hf1,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, funext_iff, hforall2,
      he0_0, he0_1, hz0_0, hz0_1]
    constructor
    · rintro ⟨_, _, _, hsum, -⟩
      have h0 : x' 0 + y' 0 + z' 0 = 1 := by omega
      have h1 : x' 1 = 0 := by omega
      have h2 : y' 1 = 0 := by omega
      have h3 : z' 1 = 0 := by omega
      rcases (by omega : x' 0 = 1 ∨ y' 0 = 1 ∨ z' 0 = 1) with hx | hy | hz
      · left; exact ⟨⟨hx, h1⟩, ⟨by omega, h2⟩, ⟨by omega, h3⟩⟩
      · right; left; exact ⟨⟨by omega, h1⟩, ⟨hy, h2⟩, ⟨by omega, h3⟩⟩
      · right; right; exact ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩, ⟨hz, h3⟩⟩
    · rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ |
        ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩) <;>
        (simp only [h1, h2, h3, h4, h5, h6]; decide)
  have hm_unit : ∀ (a b c : Fin (1 + 1) → ℕ),
      (∏ j : Fin (1 + 1), ((a j).factorial * (b j).factorial * (c j).factorial)) = 1 →
      (∑ j : Fin (1 + 1), (a j + b j + c j)) = 1 →
      tripleMultinomial a b c = 1 := fun a b c hprod hsum ↦ by
    have h := tripleMultinomial_mul_prod_factorial a b c
    rw [hprod, hsum, mul_one, Nat.factorial_one] at h
    exact h
  have hm_e0_1 : tripleMultinomial e0 z0 z0 = 1 :=
    hm_unit e0 z0 z0 (by simp [hprod2, he0_0, he0_1, hz0_0, hz0_1])
      (by simp [hsum2, he0_0, he0_1, hz0_0, hz0_1])
  have hm_e0_2 : tripleMultinomial z0 e0 z0 = 1 :=
    hm_unit z0 e0 z0 (by simp [hprod2, he0_0, he0_1, hz0_0, hz0_1])
      (by simp [hsum2, he0_0, he0_1, hz0_0, hz0_1])
  have hm_e0_3 : tripleMultinomial z0 z0 e0 = 1 :=
    hm_unit z0 z0 e0 (by simp [hprod2, he0_0, he0_1, hz0_0, hz0_1])
      (by simp [hsum2, he0_0, he0_1, hz0_0, hz0_1])
  have hm_e1_1 : tripleMultinomial e1 z0 z0 = 1 :=
    hm_unit e1 z0 z0 (by simp [hprod2, he1_0, he1_1, hz0_0, hz0_1])
      (by simp [hsum2, he1_0, he1_1, hz0_0, hz0_1])
  have hm_e1_2 : tripleMultinomial z0 e1 z0 = 1 :=
    hm_unit z0 e1 z0 (by simp [hprod2, he1_0, he1_1, hz0_0, hz0_1])
      (by simp [hsum2, he1_0, he1_1, hz0_0, hz0_1])
  have hm_e1_3 : tripleMultinomial z0 z0 e1 = 1 :=
    hm_unit z0 z0 e1 (by simp [hprod2, he1_0, he1_1, hz0_0, hz0_1])
      (by simp [hsum2, he1_0, he1_1, hz0_0, hz0_1])
  have hs_e0 : (∑ j : Fin (1 + 1), e0 j) = 1 := by simp [hsum2, he0_0, he0_1]
  have hs_e1 : (∑ j : Fin (1 + 1), e1 j) = 1 := by simp [hsum2, he1_0, he1_1]
  have hs_z0 : (∑ j : Fin (1 + 1), z0 j) = 0 := by simp [hsum2, hz0_0, hz0_1]
  have hne01 : (e0, z0, z0) ∉ ({(z0, e0, z0), (z0, z0, e0)} :
      Finset ((Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ by have := congrFun h.1 0; simp [he0_0, hz0_0] at this,
      fun h ↦ by have := congrFun h.1 0; simp [he0_0, hz0_0] at this⟩
  have hne02 : (z0, e0, z0) ∉ ({(z0, z0, e0)} :
      Finset ((Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ))) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    intro h
    have := congrFun h.2.1 0
    simp [he0_0, hz0_0] at this
  have hne11 : (e1, z0, z0) ∉ ({(z0, e1, z0), (z0, z0, e1)} :
      Finset ((Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ by have := congrFun h.1 1; simp [he1_1, hz0_1] at this,
      fun h ↦ by have := congrFun h.1 1; simp [he1_1, hz0_1] at this⟩
  have hne12 : (z0, e1, z0) ∉ ({(z0, z0, e1)} :
      Finset ((Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ) × (Fin (1 + 1) → ℕ))) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    intro h
    have := congrFun h.2.1 1
    simp [he1_1, hz0_1] at this
  have hIcc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hprof0, hprof1,
    Finset.sum_insert hne11, Finset.sum_insert hne12, Finset.sum_singleton,
    Finset.sum_insert hne01, Finset.sum_insert hne02, Finset.sum_singleton]
  simp only [hm_e0_1, hm_e0_2, hm_e0_3, hm_e1_1, hm_e1_2, hm_e1_3,
    hs_e0, hs_e1, hs_z0, ratioWeight_def]
  norm_num

/-! ### 2. Joint Distribution of Longest Run Length and Multiplicity (Section 4.2, Theorem 4.2) -/

/-- Exact joint probability mass function of $(L_n, NL_n)$, the maximum `B`-run length and its
multiplicity, for $1 \le \ell$ and $1 \le x$ (`arXiv:2211.00774v2`, Section 4.2, Theorem 4.2;
repaired without the invalid upper bound $i \le n - x(\ell + 1)$). -/
theorem prob_longestRunRV_and_freq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    (n : ℕ) {l x : ℕ} (hl : 1 ≤ l) (hx : 1 ≤ x) :
    P.real {ω | longestRunRV n X ω = l ∧ longestRunFreqRV n X ω = x} =
      Pb ^ n * ∑ i ∈ Finset.Icc 0 l,
        ∑ p ∈ tripleProfiles (l + 1) n (fun x' y' z' ↦
          (∑ j : Fin (l + 1), (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
            x' ⟨l, Nat.lt_succ_self l⟩ + y' ⟨l, Nat.lt_succ_self l⟩ +
              z' ⟨l, Nat.lt_succ_self l⟩ + (if i = l then 1 else 0) = x),
          (tripleMultinomial p.1 p.2.1 p.2.2 : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | longestRunRV n X ω = l ∧ longestRunFreqRV n X ω = x} =
      {ω | List.longestRun .B (prefixWord X n ω) = l ∧
        List.longestRunFreq .B (prefixWord X n ω) = x} := rfl
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := fun w ↦ List.longestRun .B w = l ∧ List.longestRunFreq .B w = x)]
  refine sum_sepToken_fibers hPb n (l + 1) (Finset.Icc 0 l)
    (fun i x' y' z' ↦
      (∑ j : Fin (l + 1), (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
        x' ⟨l, Nat.lt_succ_self l⟩ + y' ⟨l, Nat.lt_succ_self l⟩ +
          z' ⟨l, Nat.lt_succ_self l⟩ + (if i = l then 1 else 0) = x)
    (fun w ↦ List.longestRun .B w = l ∧ List.longestRunFreq .B w = x)
    (fun _ _ _ _ _ h ↦ h.1) ?_
  intro tokens i hlen
  rw [List.length_reconstructFromTokens] at hlen
  rw [List.longestRun_reconstructFromTokens, List.longestRunFreq_reconstructFromTokens,
    foldr_max_eq_iff]
  constructor
  · rintro ⟨⟨hall, hil, hhit⟩, hfreq⟩
    dsimp only at hfreq
    have hmax : max ((tokens.map Prod.fst).foldr max 0) i = l :=
      (foldr_max_eq_iff tokens i l).mpr ⟨hall, hil, hhit⟩
    rw [hmax, ite_eq_right (by omega)] at hfreq
    have hi_mem : i ∈ Finset.Icc 0 l := Finset.mem_Icc.mpr ⟨Nat.zero_le i, hil⟩
    have hlt : ∀ p ∈ tokens, p.1 < l + 1 := fun p hp ↦ Nat.lt_succ_of_le (hall p hp)
    obtain ⟨x', y', z', htok⟩ := exists_sepProfile_of_lt tokens hlt
    have hlen' : (∑ j : Fin (l + 1), (j.1 + 1) * (x' j + y' j + z' j)) + i = n := by
      have hl' := length_reconstructFromTokens_of_mem_sepTokensOfProfile htok i
      rw [List.length_reconstructFromTokens] at hl'
      omega
    rw [count_fst_of_mem_sepTokensOfProfile htok l, dite_eq_left (Nat.lt_succ_self l)] at hfreq
    exact ⟨hi_mem, x', y', z', htok, hlen', hfreq⟩
  · rintro ⟨hi_mem, x', y', z', htok, _, hfreq⟩
    have hil : i ≤ l := (Finset.mem_Icc.mp hi_mem).2
    have hsupp := (List.mem_wordsWithCount.mp htok).1
    have hall : ∀ p ∈ tokens, p.1 ≤ l := fun p hp ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (hsupp p hp)).1)
    have hhit : 1 ≤ (tokens.map Prod.fst).count l ∨ i = l := by
      rw [count_fst_of_mem_sepTokensOfProfile htok l, dite_eq_left (Nat.lt_succ_self l)]
      by_cases hil_eq : i = l
      · exact Or.inr hil_eq
      · left; simp [hil_eq] at hfreq; omega
    have hmax : max ((tokens.map Prod.fst).foldr max 0) i = l :=
      (foldr_max_eq_iff tokens i l).mpr ⟨hall, hil, hhit⟩
    refine ⟨⟨hall, hil, hhit⟩, ?_⟩
    dsimp only
    rw [hmax, ite_eq_right (by omega), count_fst_of_mem_sepTokensOfProfile htok l,
      dite_eq_left (Nat.lt_succ_self l)]
    exact hfreq

/-- Boundary case $\ell = 0$ of Theorem 4.2: when $L_n = 0$ (no `B`'s occur), the multiplicity
$NL_n$ is $0$, giving $P(L_n = 0 \wedge NL_n = x) = (1 - P_b)^n$ if $x = 0$ and $0$ otherwise. -/
theorem prob_longestRunRV_zero_and_freq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ} {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (n x : ℕ) :
    P.real {ω | longestRunRV n X ω = 0 ∧ longestRunFreqRV n X ω = x} =
      if x = 0 then (1 - Pb) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl]
    have hev : {ω | longestRunRV n X ω = 0 ∧ longestRunFreqRV n X ω = 0} =
        {ω | TrialState.B ∉ prefixWord X n ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        exact (List.longestRun_eq_zero_iff TrialState.B (prefixWord X n ω)).mp h.1
      · intro h
        have h0 : longestRunRV n X ω = 0 :=
          (List.longestRun_eq_zero_iff TrialState.B (prefixWord X n ω)).mpr h
        exact ⟨h0, (longestRunFreq_eq_zero_iff (prefixWord X n ω)).mpr h0⟩
    rw [hev]
    exact prob_noB_eq hMeas hIndep hIdent n
  · rw [ite_eq_right hx]
    have hemp : {ω | longestRunRV n X ω = 0 ∧ longestRunFreqRV n X ω = x} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0 hfreq
      have hf0 : longestRunFreqRV n X ω = 0 :=
        (longestRunFreq_eq_zero_iff (prefixWord X n ω)).mpr h0
      exact hx (hfreq.symm.trans hf0)
    rw [hemp, measureReal_empty]

/-- Boundary case $x = 0$ of Theorem 4.2: $NL_n = 0$ occurs if and only if $L_n = 0$, giving
$P(L_n = \ell \wedge NL_n = 0) = (1 - P_b)^n$ if $\ell = 0$ and $0$ otherwise. -/
theorem prob_longestRunRV_and_freq_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ} {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (n l : ℕ) :
    P.real {ω | longestRunRV n X ω = l ∧ longestRunFreqRV n X ω = 0} =
      if l = 0 then (1 - Pb) ^ n else 0 := by
  by_cases hl : l = 0
  · subst hl
    simpa using prob_longestRunRV_zero_and_freq_eq hMeas hIndep hIdent n 0
  · rw [ite_eq_right hl]
    have hemp : {ω | longestRunRV n X ω = l ∧ longestRunFreqRV n X ω = 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hl_eq hf0
      have hl0 : longestRunRV n X ω = 0 :=
        (longestRunFreq_eq_zero_iff (prefixWord X n ω)).mp hf0
      exact hl (hl_eq.symm.trans hl0)
    rw [hemp, measureReal_empty]

/-! ### 3. Distribution of the Shortest Run Length (Section 4.3, Theorem 4.3) -/

/-- Exact probability mass function of $M_n$, the minimum length of a contiguous run of `B`'s
in $n$ i.i.d. four-state trials, for $1 \le s$ (`arXiv:2211.00774v2`, Section 4.3, Theorem 4.3;
repaired with overall factor $P_b^n$ and exponent sums over
$t \in \{1\} \cup \{s + 1, \dots, n\}$). -/
theorem prob_shortestRunRV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    P.real {ω | shortestRunRV n X ω = s} =
      Pb ^ n * ∑ i ∈ insert 0 (Finset.Icc s n),
        ∑ p ∈ tripleProfiles n n (fun x' y' z' ↦
          (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
            (∀ j : Fin n, j.1 ≠ 0 → s ≤ j.1 ∨ (x' j = 0 ∧ y' j = 0 ∧ z' j = 0)) ∧
            ((if hsn : s < n then 1 ≤ x' ⟨s, hsn⟩ + y' ⟨s, hsn⟩ + z' ⟨s, hsn⟩ else False) ∨
              i = s)),
          (tripleMultinomial p.1 p.2.1 p.2.2 : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | shortestRunRV n X ω = s} =
      {ω | List.shortestRun .B (prefixWord X n ω) = s} := rfl
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := fun w ↦ List.shortestRun .B w = s)]
  refine sum_sepToken_fibers hPb n n (insert 0 (Finset.Icc s n))
    (fun i x' y' z' ↦
      (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
        (∀ j : Fin n, j.1 ≠ 0 → s ≤ j.1 ∨ (x' j = 0 ∧ y' j = 0 ∧ z' j = 0)) ∧
        ((if hsn : s < n then 1 ≤ x' ⟨s, hsn⟩ + y' ⟨s, hsn⟩ + z' ⟨s, hsn⟩ else False) ∨
          i = s))
    (fun w ↦ List.shortestRun .B w = s)
    (fun _ _ _ _ _ h ↦ h.1) ?_
  intro tokens i hlen
  rw [List.length_reconstructFromTokens] at hlen
  rw [shortestRun_reconstructFromTokens_eq_iff hs]
  constructor
  · rintro ⟨hall, hi, hhit⟩
    have hi_mem : i ∈ insert 0 (Finset.Icc s n) := by
      rcases hi with rfl | hsi
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hsi, by omega⟩)
    have hlt : ∀ p ∈ tokens, p.1 < n := by
      intro p hp
      have hle : p.1 + 1 ≤ (tokens.map fun q ↦ q.1 + 1).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact Nat.lt_of_succ_le (hle.trans (Nat.le.intro hlen))
    obtain ⟨x', y', z', htok⟩ := exists_sepProfile_of_lt tokens hlt
    have hlen' : (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n := by
      have hl' := length_reconstructFromTokens_of_mem_sepTokensOfProfile htok i
      rw [List.length_reconstructFromTokens] at hl'
      omega
    have hsupp : ∀ j : Fin n, j.1 ≠ 0 → s ≤ j.1 ∨ (x' j = 0 ∧ y' j = 0 ∧ z' j = 0) := by
      intro j hj0
      by_cases hsj : s ≤ j.1
      · exact Or.inl hsj
      · right
        have hcnt_zero : (tokens.map Prod.fst).count j.1 = 0 := by
          rw [List.count_eq_zero, List.mem_map]
          rintro ⟨p, hp, hpj⟩
          rcases hall p hp with hp0 | hsp
          · exact hj0 (hpj ▸ hp0)
          · exact hsj (hpj ▸ hsp)
        rw [count_fst_of_mem_sepTokensOfProfile htok j.1, dite_eq_left j.2] at hcnt_zero
        change x' j + y' j + z' j = 0 at hcnt_zero
        omega
    rw [count_fst_of_mem_sepTokensOfProfile htok s] at hhit
    have hhit' : (if hsn : s < n then 1 ≤ x' ⟨s, hsn⟩ + y' ⟨s, hsn⟩ + z' ⟨s, hsn⟩ else False) ∨
        i = s := by
      by_cases hsn : s < n
      · rw [dite_eq_left hsn] at hhit
        simpa [hsn] using hhit
      · rw [dite_eq_right hsn] at hhit
        simpa [hsn] using hhit
    exact ⟨hi_mem, x', y', z', htok, hlen', hsupp, hhit'⟩
  · rintro ⟨hi_mem, x', y', z', htok, _, hsupp, hhit'⟩
    have hi : i = 0 ∨ s ≤ i := by
      rcases Finset.mem_insert.mp hi_mem with rfl | hIcc
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_Icc.mp hIcc).1
    have htok_supp := (List.mem_wordsWithCount.mp htok).1
    have hall : ∀ p ∈ tokens, p.1 = 0 ∨ s ≤ p.1 := by
      intro p hp
      by_cases hp0 : p.1 = 0
      · exact Or.inl hp0
      · have hpn : p.1 < n := Finset.mem_range.mp (Finset.mem_product.mp (htok_supp p hp)).1
        rcases hsupp ⟨p.1, hpn⟩ hp0 with hsp | ⟨hx0, hy0, hz0⟩
        · exact Or.inr hsp
        · exfalso
          have hpos : 1 ≤ (tokens.map Prod.fst).count p.1 := by
            rw [one_le_count_iff, List.mem_map]
            exact ⟨p, hp, rfl⟩
          rw [count_fst_of_mem_sepTokensOfProfile htok p.1, dite_eq_left hpn] at hpos
          omega
    rw [count_fst_of_mem_sepTokensOfProfile htok s]
    have hhit : (if hsn : s < n then x' ⟨s, hsn⟩ + y' ⟨s, hsn⟩ + z' ⟨s, hsn⟩ else 0) ≥ 1 ∨
        i = s := by
      by_cases hsn : s < n
      · simp only [hsn, ↓reduceDIte] at hhit' ⊢
        exact hhit'
      · simp only [hsn, ↓reduceDIte] at hhit' ⊢
        rcases hhit' with hfalse | rfl
        · exact False.elim hfalse
        · exact Or.inr rfl
    exact ⟨hall, hi, hhit⟩

/-- Boundary case $s = 0$ of Theorem 4.3: $M_n = 0$ occurs if and only if no `B`'s appear in the
first $n$ trials, giving $P(M_n = 0) = (1 - P_b)^n$. -/
theorem prob_shortestRunRV_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ} {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (n : ℕ) :
    P.real {ω | shortestRunRV n X ω = 0} = (1 - Pb) ^ n := by
  have hev : {ω | shortestRunRV n X ω = 0} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), (X i.1) ⁻¹' ({TrialState.B}ᶜ : Set TrialState) := by
    ext ω
    simp [shortestRunRV_def, prefixWord_def]
  have hfin : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X i.1) P :=
    hIndep.precomp Fin.val_injective
  have hmeas_set : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MeasurableSet ({TrialState.B}ᶜ : Set TrialState) := fun _ _ ↦
    (measurableSet_singleton TrialState.B).compl
  rw [hev, measureReal_def, hfin.measure_inter_preimage_eq_mul Finset.univ hmeas_set,
    ENNReal.toReal_prod]
  have hsingle : ∀ i : Fin n,
      (P ((X i.1) ⁻¹' ({TrialState.B}ᶜ : Set TrialState))).toReal = 1 - Pb := by
    intro i
    have hcomp : (X i.1) ⁻¹' ({TrialState.B}ᶜ : Set TrialState) =
        ((X i.1) ⁻¹' ({TrialState.B} : Set TrialState))ᶜ := rfl
    rw [hcomp, measure_compl (hMeas i.1 (measurableSet_singleton TrialState.B))
        (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have heqB : ((X i.1) ⁻¹' ({TrialState.B} : Set TrialState)) = {ω | X i.1 ω = .B} := rfl
    rw [heqB, ← measureReal_def, hIdent i.1 .B, stateProb_B]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 4. Joint Distribution of Shortest Run Length and Multiplicity (Section 4.4, Theorem 4.4) -/

/-- Exact joint probability mass function of $(M_n, NM_n)$, the minimum `B`-run length and its
multiplicity, for $1 \le s$ and $1 \le x$ (`arXiv:2211.00774v2`, Section 4.4, Theorem 4.4;
repaired with trailing-run range $i \in \{0, s, s + 1, \dots, n\}$ and ratio factor
$(P_d / P_b)^{\sum z_t}$). -/
theorem prob_shortestRunRV_and_freq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    (n : ℕ) {s x : ℕ} (hs : 1 ≤ s) (hx : 1 ≤ x) :
    P.real {ω | shortestRunRV n X ω = s ∧ shortestRunFreqRV n X ω = x} =
      Pb ^ n * ∑ i ∈ insert 0 (Finset.Icc s n),
        ∑ p ∈ tripleProfiles n n (fun x' y' z' ↦
          (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
            (∀ j : Fin n, j.1 ≠ 0 → s ≤ j.1 ∨ (x' j = 0 ∧ y' j = 0 ∧ z' j = 0)) ∧
            (if hsn : s < n then x' ⟨s, hsn⟩ + y' ⟨s, hsn⟩ + z' ⟨s, hsn⟩ else 0) +
              (if i = s then 1 else 0) = x),
          (tripleMultinomial p.1 p.2.1 p.2.2 : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | shortestRunRV n X ω = s ∧ shortestRunFreqRV n X ω = x} =
      {ω | List.shortestRun .B (prefixWord X n ω) = s ∧
        List.shortestRunFreq .B (prefixWord X n ω) = x} := rfl
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := fun w ↦ List.shortestRun .B w = s ∧ List.shortestRunFreq .B w = x)]
  refine sum_sepToken_fibers hPb n n (insert 0 (Finset.Icc s n))
    (fun i x' y' z' ↦
      (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
        (∀ j : Fin n, j.1 ≠ 0 → s ≤ j.1 ∨ (x' j = 0 ∧ y' j = 0 ∧ z' j = 0)) ∧
        (if hsn : s < n then x' ⟨s, hsn⟩ + y' ⟨s, hsn⟩ + z' ⟨s, hsn⟩ else 0) +
          (if i = s then 1 else 0) = x)
    (fun w ↦ List.shortestRun .B w = s ∧ List.shortestRunFreq .B w = x)
    (fun _ _ _ _ _ h ↦ h.1) ?_
  intro tokens i hlen
  rw [List.length_reconstructFromTokens] at hlen
  rw [shortestRun_reconstructFromTokens_eq_iff hs, List.shortestRunFreq_reconstructFromTokens]
  constructor
  · rintro ⟨⟨hall, hi, hhit⟩, hfreq⟩
    dsimp only at hfreq
    have hmin_eq : List.shortestRun .B (List.reconstructFromTokens TrialState.B tokens i) = s :=
      (shortestRun_reconstructFromTokens_eq_iff hs).mpr ⟨hall, hi, hhit⟩
    rw [hmin_eq, ite_eq_right (by omega)] at hfreq
    have hi_mem : i ∈ insert 0 (Finset.Icc s n) := by
      rcases hi with rfl | hsi
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hsi, by omega⟩)
    have hlt : ∀ p ∈ tokens, p.1 < n := by
      intro p hp
      have hle : p.1 + 1 ≤ (tokens.map fun q ↦ q.1 + 1).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact Nat.lt_of_succ_le (hle.trans (Nat.le.intro hlen))
    obtain ⟨x', y', z', htok⟩ := exists_sepProfile_of_lt tokens hlt
    have hlen' : (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n := by
      have hl' := length_reconstructFromTokens_of_mem_sepTokensOfProfile htok i
      rw [List.length_reconstructFromTokens] at hl'
      omega
    have hsupp : ∀ j : Fin n, j.1 ≠ 0 → s ≤ j.1 ∨ (x' j = 0 ∧ y' j = 0 ∧ z' j = 0) := by
      intro j hj0
      by_cases hsj : s ≤ j.1
      · exact Or.inl hsj
      · right
        have hcnt_zero : (tokens.map Prod.fst).count j.1 = 0 := by
          rw [List.count_eq_zero, List.mem_map]
          rintro ⟨p, hp, hpj⟩
          rcases hall p hp with hp0 | hsp
          · exact hj0 (hpj ▸ hp0)
          · exact hsj (hpj ▸ hsp)
        rw [count_fst_of_mem_sepTokensOfProfile htok j.1, dite_eq_left j.2] at hcnt_zero
        change x' j + y' j + z' j = 0 at hcnt_zero
        omega
    rw [count_fst_of_mem_sepTokensOfProfile htok s] at hfreq
    exact ⟨hi_mem, x', y', z', htok, hlen', hsupp, hfreq⟩
  · rintro ⟨hi_mem, x', y', z', htok, _, hsupp, hfreq⟩
    have hi : i = 0 ∨ s ≤ i := by
      rcases Finset.mem_insert.mp hi_mem with rfl | hIcc
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_Icc.mp hIcc).1
    have htok_supp := (List.mem_wordsWithCount.mp htok).1
    have hall : ∀ p ∈ tokens, p.1 = 0 ∨ s ≤ p.1 := by
      intro p hp
      by_cases hp0 : p.1 = 0
      · exact Or.inl hp0
      · have hpn : p.1 < n := Finset.mem_range.mp (Finset.mem_product.mp (htok_supp p hp)).1
        rcases hsupp ⟨p.1, hpn⟩ hp0 with hsp | ⟨hx0, hy0, hz0⟩
        · exact Or.inr hsp
        · exfalso
          have hpos : 1 ≤ (tokens.map Prod.fst).count p.1 := by
            rw [one_le_count_iff, List.mem_map]
            exact ⟨p, hp, rfl⟩
          rw [count_fst_of_mem_sepTokensOfProfile htok p.1, dite_eq_left hpn] at hpos
          omega
    have hhit : 1 ≤ (tokens.map Prod.fst).count s ∨ i = s := by
      rw [count_fst_of_mem_sepTokensOfProfile htok s]
      by_cases his : i = s
      · exact Or.inr his
      · left; simp [his] at hfreq; omega
    have hmin : List.shortestRun .B (List.reconstructFromTokens TrialState.B tokens i) = s :=
      (shortestRun_reconstructFromTokens_eq_iff hs).mpr ⟨hall, hi, hhit⟩
    refine ⟨⟨hall, hi, hhit⟩, ?_⟩
    dsimp only
    rw [hmin, ite_eq_right (by omega), count_fst_of_mem_sepTokensOfProfile htok s]
    exact hfreq

/-- Boundary case $s = 0$ of Theorem 4.4: when $M_n = 0$ (no `B`'s occur), the multiplicity
$NM_n$ is $0$, giving $P(M_n = 0 \wedge NM_n = x) = (1 - P_b)^n$ if $x = 0$ and $0$ otherwise. -/
theorem prob_shortestRunRV_zero_and_freq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ} {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (n x : ℕ) :
    P.real {ω | shortestRunRV n X ω = 0 ∧ shortestRunFreqRV n X ω = x} =
      if x = 0 then (1 - Pb) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl]
    have hev : {ω | shortestRunRV n X ω = 0 ∧ shortestRunFreqRV n X ω = 0} =
        {ω | shortestRunRV n X ω = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro h0
      exact (shortestRunFreq_eq_zero_iff (prefixWord X n ω)).mpr h0
    rw [hev]
    exact prob_shortestRunRV_zero_eq hMeas hIndep hIdent n
  · rw [ite_eq_right hx]
    have hemp : {ω | shortestRunRV n X ω = 0 ∧ shortestRunFreqRV n X ω = x} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0 hfreq
      have hf0 : shortestRunFreqRV n X ω = 0 :=
        (shortestRunFreq_eq_zero_iff (prefixWord X n ω)).mpr h0
      exact hx (hfreq.symm.trans hf0)
    rw [hemp, measureReal_empty]

/-- Boundary case $x = 0$ of Theorem 4.4: $NM_n = 0$ occurs if and only if $M_n = 0$, giving
$P(M_n = s \wedge NM_n = 0) = (1 - P_b)^n$ if $s = 0$ and $0$ otherwise. -/
theorem prob_shortestRunRV_and_freq_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ} {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (n s : ℕ) :
    P.real {ω | shortestRunRV n X ω = s ∧ shortestRunFreqRV n X ω = 0} =
      if s = 0 then (1 - Pb) ^ n else 0 := by
  by_cases hs : s = 0
  · subst hs
    simpa using prob_shortestRunRV_zero_and_freq_eq hMeas hIndep hIdent n 0
  · rw [ite_eq_right hs]
    have hemp : {ω | shortestRunRV n X ω = s ∧ shortestRunFreqRV n X ω = 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs_eq hf0
      have hs0 : shortestRunRV n X ω = 0 :=
        (shortestRunFreq_eq_zero_iff (prefixWord X n ω)).mp hf0
      exact hs (hs_eq.symm.trans hs0)
    rw [hemp, measureReal_empty]

end Papers.arxiv_2211_00774
