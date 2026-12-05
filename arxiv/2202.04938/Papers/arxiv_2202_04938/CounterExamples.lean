module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2202_04938.MainCharacterization

/-!
# Counterexamples and Minimal DFAs for Bertrand Numeration Systems

This module formalizes Example 2 (`\label{Ex : CounterExampleBertrand}`) and Figures 1 and 2 of
Charlier–Cisternino–Stipulanti, exhibiting the canonical and non-canonical Bertrand numeration
systems associated with integer base $3$ and the golden ratio $\varphi = (1 + \sqrt{5}) / 2$,
constructing their explicit minimal DFAs (modeled over `Option` types whose `none` state is an
absorbing sink replacing omitted rejecting edges in the partial automata of Figures 1–2), proving
failure of the original Bertrand–Mathis recurrence with $d_\beta^*(1)$, and providing non-vacuity
witnesses for `thm_new_bertrand_canonical` and `thm_new_bertrand_nonCanonical`.

## Main declarations

- `betaExpansion_three_one`, `quasiGreedyBetaExpansion_three`,
  `canonicalBase3DFA`, `nonCanonicalBase3DFA`, `accepts_canonicalBase3DFA`,
  `accepts_nonCanonicalBase3DFA`,
  `not_satisfiesBertrandRecurrence_quasiGreedy_nonCanonicalBase3`: base-$3$ canonical and
  non-canonical systems, Figure 1 DFAs, and counterexample to `Eq : Bertrand` with $d_3^*(1)$.
- `betaExpansion_goldenRatio_one`, `quasiGreedyBetaExpansion_goldenRatio`,
  `canonicalPhiDFA`, `nonCanonicalPhiDFA`, `accepts_canonicalPhiDFA`,
  `accepts_nonCanonicalPhiDFA`,
  `not_satisfiesBertrandRecurrence_quasiGreedy_nonCanonicalPhiSeq`: golden-ratio canonical and
  non-canonical systems, Figure 2 DFAs, and counterexample to `Eq : Bertrand` with $d_\varphi^*(1)$.
- `nonVacuity_thm_new_bertrand_canonical_zeckendorf`,
  `nonVacuity_thm_new_bertrand_nonCanonical_base3`: joint non-vacuity witnesses for
  `\label{Thm : NewBertrand}`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 3:
- `\label{Ex : CounterExampleBertrand}` (lines 147–257) and Figures 1–2
  (`\label{Fig : SubCanonical3}`, `\label{Fig : SubNonCanonical3}`, `\label{Fig : SubCanonicalPhi}`,
  `\label{Fig : SubNonCanonicalPhi}`).

-/

public section

namespace Papers.arxiv_2202_04938

open SymbolicDynamics.FullShift

section Example2Base3

private lemma bertrand_spec_of_recurrence {U a : ℕ → ℕ} (ha0 : 1 ≤ a 0)
    (hshift : ∀ m ≥ 1, toLex (shift m a) ≤ toLex a) (hrec : SatisfiesBertrandRecurrence a U) :
    IsPositionalNumeration U ∧ IsBertrandNumeration U ∧
      numerationLanguage U =
        infSetFactors {w : ℕ → ℕ | ∀ i : ℕ, toLex (shift i w) ≤ toLex a} := by
  rw [eq_bertrandSeqOfWord_of_satisfiesBertrandRecurrence hrec]
  exact ⟨isPositionalNumeration_bertrandSeqOfWord ha0 hshift,
    isBertrandNumeration_bertrandSeqOfWord ha0 hshift,
    numerationLanguage_bertrandSeqOfWord ha0 hshift⟩

private lemma betaExpansion_zero_from {β x : ℝ} {k₀ : ℕ} (hr : betaRemainder β x k₀ = 0)
    {k : ℕ} (hk : k₀ ≤ k) : betaRemainder β x k = 0 ∧ betaExpansion β x k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rw [Nat.add_zero, hr, betaExpansion_apply, hr]; simp
  | succ m ih =>
    obtain ⟨ihr, _⟩ := ih (Nat.le_add_right k₀ m)
    have hr' : betaRemainder β x (k₀ + (m + 1)) = 0 := by
      rw [← Nat.add_assoc, betaRemainder_succ, betaExpansion_apply, ihr]; simp
    exact ⟨hr', by rw [betaExpansion_apply, hr']; simp⟩

private lemma evalFrom_none_of_step_none {S : Type*} (M : DFA ℕ (Option S))
    (hnone : ∀ d, M.step none d = none) (w : List ℕ) : M.evalFrom none w = none := by
  induction w with | nil => rfl | cons _ _ ih => rw [DFA.evalFrom_cons, hnone, ih]

private lemma dfa_evalFrom_append {α σ : Type*} (M : DFA α σ) (s : σ) (u v : List α) :
    M.evalFrom s (u ++ v) = M.evalFrom (M.evalFrom s u) v := by
  induction u generalizing s with | nil => rfl | cons _ _ ih => simp [DFA.evalFrom_cons, ih]

private lemma evalFrom_loop_mem_accept {S : Type*} (M : DFA ℕ (Option S)) (s₀ : Option S)
    (P : ℕ → Prop) [DecidablePred P] (hs₀ : s₀ ∈ M.accept) (hnone_acc : none ∉ M.accept)
    (hnone : ∀ d, M.step none d = none)
    (hstep : ∀ d, M.step s₀ d = if P d then s₀ else none) (w : List ℕ) :
    M.evalFrom s₀ w ∈ M.accept ↔ ∀ d ∈ w, P d := by
  induction w with
  | nil => simpa using hs₀
  | cons d w ih =>
    rw [DFA.evalFrom_cons, hstep]
    by_cases hd : P d
    · rw [ite_eq_left hd, ih]; simp [hd]
    · rw [ite_eq_right hd, evalFrom_none_of_step_none M hnone]; simp [hnone_acc, hd]

private lemma exists_bad_index_of_not_suff {a : ℕ → ℕ} {w : List ℕ} {i : ℕ} (hi : i ≤ w.length)
    (hnot : ¬ wordLexLe (w.drop (w.length - i)) (List.infPrefix a i)) :
    ∃ (j : ℕ) (hj : j < i), (∀ (k : ℕ) (hk : k < j), a k = w[w.length - i + k]'(by omega)) ∧
      a j < w[w.length - i + j]'(by omega) := by
  rw [not_wordLexLe_iff_wordLexLt (by simp [List.length_drop, Nat.sub_sub_self hi])] at hnot
  rcases wordLexLt_iff_exists_getElem.mp hnot with ⟨_, j, hj, _, hpre, hjlt⟩
  rw [List.length_infPrefix] at hj
  simp only [List.getElem_infPrefix, List.getElem_drop] at hpre hjlt
  exact ⟨j, hj, hpre, hjlt⟩

/-- The greedy `3`-expansion of `1` is `30^ω`. -/
lemma betaExpansion_three_one :
    betaExpansion (3 : ℝ) 1 = fun j : ℕ ↦ if j = 0 then 3 else 0 := by
  have hr1 : betaRemainder (3 : ℝ) 1 1 = 0 := by
    rw [betaRemainder_succ, betaRemainder_zero, betaExpansion_apply, betaRemainder_zero, mul_one]
    norm_num
  ext j; cases j with
  | zero => rw [betaExpansion_one_zero_eq_floor]; norm_num
  | succ k => simp [(betaExpansion_zero_from hr1 (Nat.succ_pos k)).2]

/-- The quasi-greedy `3`-expansion of `1` is `2^ω`. -/
lemma quasiGreedyBetaExpansion_three :
    quasiGreedyBetaExpansion (3 : ℝ) = fun _ : ℕ ↦ 2 := by
  have hqg := quasiGreedyBetaExpansion_of_isSimpleParry (β := (3 : ℝ)) (n := 1) (by norm_num)
    le_rfl (by rw [betaExpansion_three_one]; decide)
    (fun i hi ↦ by rw [betaExpansion_three_one]; simp [show i ≠ 0 by omega])
  ext i; rw [hqg]; simp [betaExpansion_three_one, Nat.mod_one]

/-- Canonical base-`3` sequence `fun i ↦ 3 ^ i` is a positional numeration system. -/
theorem isPositionalNumeration_pow_three : IsPositionalNumeration (fun i : ℕ ↦ 3 ^ i) :=
  (bertrand_spec_of_recurrence (by decide) (fun _ _ ↦ le_rfl)
    satisfiesBertrandRecurrence_canonicalBase3).1

/-- Canonical base-`3` sequence `fun i ↦ 3 ^ i` is a Bertrand numeration system. -/
theorem isBertrandNumeration_pow_three : IsBertrandNumeration (fun i : ℕ ↦ 3 ^ i) :=
  (bertrand_spec_of_recurrence (by decide) (fun _ _ ↦ le_rfl)
    satisfiesBertrandRecurrence_canonicalBase3).2.1

/-- Numeration language of `fun i ↦ 3 ^ i` equals `infSetFactors (canonicalBetaShiftSet 3)`. -/
theorem numerationLanguage_pow_three_eq_factors :
    numerationLanguage (fun i : ℕ ↦ 3 ^ i) = infSetFactors (canonicalBetaShiftSet 3) := by
  rw [(bertrand_spec_of_recurrence (by decide) (fun _ _ ↦ le_rfl)
    satisfiesBertrandRecurrence_canonicalBase3).2.2,
    canonicalBetaShiftSet_eq_of_one_lt (by norm_num : (1 : ℝ) < 3), quasiGreedyBetaExpansion_three]

/-- Elementwise characterization of `numerationLanguage (fun i ↦ 3 ^ i)`: `{0, 1, 2}^*`. -/
theorem mem_numerationLanguage_pow_three_iff (w : List ℕ) :
    w ∈ numerationLanguage (fun i : ℕ ↦ 3 ^ i) ↔ ∀ d ∈ w, d < 3 := by
  rw [numerationLanguage_pow_three_eq_factors,
    canonicalBetaShiftSet_eq_of_one_lt (by norm_num : (1 : ℝ) < 3),
    quasiGreedyBetaExpansion_three, mem_infSetFactors_shiftMax_iff (by decide)]
  refine ⟨fun h d hd ↦ Nat.lt_succ_of_le (digit_le_zero_of_wordLexLe_suff h hd), fun h i hi ↦ ?_⟩
  by_contra hnot; obtain ⟨j, hj, _, hjlt⟩ := exists_bad_index_of_not_suff hi hnot
  have := h _ (List.getElem_mem (show w.length - i + j < w.length by omega)); omega

/-- Minimal DFA for canonical base `3` (Figure 1a): states `some ()` (accept) and `none` (sink). -/
def canonicalBase3DFA : DFA ℕ (Option Unit) where
  step s d := match s with | some () => if d < 3 then some () else none | none => none
  start := some ()
  accept := {some ()}

/-- Initial state of `canonicalBase3DFA`. -/
@[simp] lemma canonicalBase3DFA_start : canonicalBase3DFA.start = some () := by rfl

/-- Accepting states of `canonicalBase3DFA`. -/
@[simp] lemma canonicalBase3DFA_accept : canonicalBase3DFA.accept = {some ()} := by rfl

/-- Transition from the active state of `canonicalBase3DFA`. -/
@[simp] lemma canonicalBase3DFA_step_some (d : ℕ) :
    canonicalBase3DFA.step (some ()) d = if d < 3 then some () else none := by rfl

/-- Sink transition of `canonicalBase3DFA`. -/
@[simp] lemma canonicalBase3DFA_step_none (d : ℕ) : canonicalBase3DFA.step none d = none := by rfl

/-- `canonicalBase3DFA` accepts `{0, 1, 2}^* = numerationLanguage (fun i ↦ 3 ^ i)`. -/
theorem accepts_canonicalBase3DFA :
    canonicalBase3DFA.accepts = numerationLanguage (fun i : ℕ ↦ 3 ^ i) := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, canonicalBase3DFA_start, mem_numerationLanguage_pow_three_iff]
  exact evalFrom_loop_mem_accept canonicalBase3DFA (some ()) (· < 3)
    (by simp) (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl) w

/-- `canonicalBase3DFA` accepts `infSetFactors (canonicalBetaShiftSet 3)`. -/
theorem accepts_canonicalBase3DFA_eq_factors :
    canonicalBase3DFA.accepts = infSetFactors (canonicalBetaShiftSet 3) :=
  accepts_canonicalBase3DFA.trans numerationLanguage_pow_three_eq_factors

private lemma shiftMax_three_zero :
    ∀ m ≥ 1, toLex (shift m (fun j : ℕ ↦ if j = 0 then 3 else 0)) ≤
      toLex (fun j : ℕ ↦ if j = 0 then 3 else 0) := by
  rw [← betaExpansion_three_one]
  exact fun m hm ↦ le_of_lt (toLex_shift_betaExpansion_one_lt (by norm_num : (1 : ℝ) < 3) hm)

/-- `nonCanonicalBase3` is a positional numeration system. -/
theorem isPositionalNumeration_nonCanonicalBase3 : IsPositionalNumeration nonCanonicalBase3 :=
  (bertrand_spec_of_recurrence (by decide) shiftMax_three_zero
    satisfiesBertrandRecurrence_nonCanonicalBase3).1

/-- `nonCanonicalBase3` is a Bertrand numeration system. -/
theorem isBertrandNumeration_nonCanonicalBase3 : IsBertrandNumeration nonCanonicalBase3 :=
  (bertrand_spec_of_recurrence (by decide) shiftMax_three_zero
    satisfiesBertrandRecurrence_nonCanonicalBase3).2.1

/-- Numeration language of `nonCanonicalBase3` equals
`infSetFactors (nonCanonicalBetaShiftSet 3)`. -/
theorem numerationLanguage_nonCanonicalBase3_eq_factors :
    numerationLanguage nonCanonicalBase3 = infSetFactors (nonCanonicalBetaShiftSet 3) := by
  rw [(bertrand_spec_of_recurrence (by decide) shiftMax_three_zero
    satisfiesBertrandRecurrence_nonCanonicalBase3).2.2,
    nonCanonicalBetaShiftSet_eq 3, betaExpansion_three_one]

/-- Explicit characterization `{0, 1, 2}^* ∪ {0, 1, 2}^* 3 0^*` of
`numerationLanguage nonCanonicalBase3`. -/
theorem mem_numerationLanguage_nonCanonicalBase3_iff (w : List ℕ) :
    w ∈ numerationLanguage nonCanonicalBase3 ↔
      (∀ d ∈ w, d < 3) ∨
        ∃ u : List ℕ, ∃ k : ℕ, (∀ d ∈ u, d < 3) ∧ w = u ++ 3 :: List.replicate k 0 := by
  rw [numerationLanguage_nonCanonicalBase3_eq_factors, nonCanonicalBetaShiftSet_eq 3,
    betaExpansion_three_one, mem_infSetFactors_shiftMax_iff (by decide)]
  refine ⟨fun hsuff ↦ ?_, fun h i hi ↦ ?_⟩
  · have hd : ∀ d ∈ w, d ≤ 3 := fun _ h ↦ digit_le_zero_of_wordLexLe_suff hsuff h
    by_cases hlt : ∀ d ∈ w, d < 3
    · exact Or.inl hlt
    · push Not at hlt
      have hex : ∃ p : ℕ, ∃ hp : p < w.length, w[p] = 3 := by
        obtain ⟨d, hdm, _⟩ := hlt; obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hdm
        exact ⟨p, hp, by have := hd _ hdm; omega⟩
      classical
      let p := Nat.find hex; obtain ⟨hp, hwp⟩ := Nat.find_spec hex
      refine Or.inr ⟨w.take p, w.length - p - 1, fun d hdm ↦ ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hdm; rw [List.length_take] at hj
        have := hd _ (List.getElem_mem (by omega : j < w.length))
        have hne : w[j]'(by omega) ≠ 3 := fun h3 ↦ Nat.find_min hex (by omega) ⟨by omega, h3⟩
        simp only [List.getElem_take]; omega
      · have h1 := hsuff (w.length - p) (Nat.sub_le _ _)
        rw [show w.length - (w.length - p) = p by omega] at h1
        have heq : w.drop p =
            List.infPrefix (fun j ↦ if j = 0 then 3 else 0) (w.length - p) := by
          rcases wordLexLe_iff.mp h1 with h | hlt'
          · exact h
          · rcases wordLexLt_iff_exists_getElem.mp hlt' with ⟨_, j, _, _, _, hjlt⟩
            simp only [List.getElem_drop, List.getElem_infPrefix] at hjlt
            cases j with
            | zero => rw [show w[p + 0] = 3 from hwp] at hjlt; exact absurd hjlt (by decide)
            | succ j => simp at hjlt
        have hinf : List.infPrefix (fun j ↦ if j = 0 then 3 else 0) (w.length - p) =
            3 :: List.replicate (w.length - p - 1) 0 := List.ext_getElem (by simp; omega)
          fun j hj _ ↦ by
            rw [List.length_infPrefix] at hj; cases j <;> simp [List.getElem_replicate]
        conv_lhs => rw [← List.take_append_drop p w, heq, hinf]
  · cases i with | zero => simp | succ i =>
      rcases h with hlt | ⟨u, k, hu, rfl⟩
      · exact (wordLexLt_iff_exists_getElem.mpr ⟨by simp; omega, 0, by simp; omega,
          by simp, fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _),
          by simpa using hlt _ (List.getElem_mem (show w.length - (i + 1) < w.length by omega))⟩).le
      · set s := (u ++ 3 :: List.replicate k 0).length - (i + 1)
        have hs_lt : s < (u ++ 3 :: List.replicate k 0).length := by dsimp only [s]; simp at hi ⊢
        have hlen : ((u ++ 3 :: List.replicate k 0).drop s).length =
            (List.infPrefix (fun j ↦ if j = 0 then 3 else 0) (i + 1)).length := by
          dsimp only [s]; simp at hi ⊢; omega
        rcases eq_or_ne s u.length with hsu | hne
        · refine wordLexLe_iff.mpr (Or.inl (List.ext_getElem hlen fun j hj _ ↦ ?_))
          simp only [List.length_drop] at hj; simp only [List.getElem_drop, List.getElem_infPrefix]
          rw [List.getElem_append_right (by omega : u.length ≤ s + j)]
          cases j with | zero => simp [hsu] | succ j => simp [hsu]
        · have hlt3 : (u ++ 3 :: List.replicate k 0)[s] < 3 := by
            rcases lt_or_gt_of_ne hne with h | h
            · rw [List.getElem_append_left h]; exact hu _ (List.getElem_mem h)
            · rw [List.getElem_append_right (by omega)]
              simp [List.getElem_cons, show s - u.length ≠ 0 by omega]
          exact (wordLexLt_iff_exists_getElem.mpr ⟨hlen, 0, by rw [List.length_drop]; omega,
            by simp, fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _), by simpa using hlt3⟩).le

/-- Minimal DFA for non-canonical base `3` (Figure 1b): states `some 0` (initial, reads `< 3`),
`some 1` (after reading `3`, reads `0`), and `none` (sink). -/
def nonCanonicalBase3DFA : DFA ℕ (Option (Fin 2)) where
  step s d := match s with
    | some 0 => if d < 3 then some 0 else if d = 3 then some 1 else none
    | some 1 => if d = 0 then some 1 else none
    | none => none
  start := some 0
  accept := {some 0, some 1}

/-- Initial state of `nonCanonicalBase3DFA`. -/
@[simp] lemma nonCanonicalBase3DFA_start : nonCanonicalBase3DFA.start = some 0 := by rfl

/-- Accepting states of `nonCanonicalBase3DFA`. -/
@[simp] lemma nonCanonicalBase3DFA_accept :
    nonCanonicalBase3DFA.accept = {some 0, some 1} := by rfl

/-- Transition from state `some 0` of `nonCanonicalBase3DFA`. -/
@[simp] lemma nonCanonicalBase3DFA_step_zero (d : ℕ) :
    nonCanonicalBase3DFA.step (some 0) d =
      if d < 3 then some 0 else if d = 3 then some 1 else none := by rfl

/-- Transition from state `some 1` of `nonCanonicalBase3DFA`. -/
@[simp] lemma nonCanonicalBase3DFA_step_one (d : ℕ) :
    nonCanonicalBase3DFA.step (some 1) d = if d = 0 then some 1 else none := by rfl

/-- Sink transition of `nonCanonicalBase3DFA`. -/
@[simp] lemma nonCanonicalBase3DFA_step_none (d : ℕ) : nonCanonicalBase3DFA.step none d = none := by
  rfl

private lemma nonCanonBase3DFA_eval_lt3 {u : List ℕ} (hu : ∀ d ∈ u, d < 3) :
    nonCanonicalBase3DFA.evalFrom (some 0) u = some 0 := by
  induction u with | nil => rfl | cons d u ih =>
    rw [DFA.evalFrom_cons, nonCanonicalBase3DFA_step_zero, ite_eq_left (hu d List.mem_cons_self)]
    exact ih fun x hx ↦ hu x (List.mem_cons_of_mem d hx)

/-- `nonCanonicalBase3DFA` accepts `numerationLanguage nonCanonicalBase3`. -/
theorem accepts_nonCanonicalBase3DFA :
    nonCanonicalBase3DFA.accepts = numerationLanguage nonCanonicalBase3 := by
  ext w; rw [DFA.mem_accepts, DFA.eval, nonCanonicalBase3DFA_start,
    mem_numerationLanguage_nonCanonicalBase3_iff]
  have h1 := evalFrom_loop_mem_accept nonCanonicalBase3DFA (some 1) (· = 0)
    (by simp) (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨?_, ?_⟩
  · induction w with
    | nil => intro _; exact Or.inl fun _ h ↦ absurd h (by simp)
    | cons d w ih =>
      rw [DFA.evalFrom_cons, nonCanonicalBase3DFA_step_zero]
      by_cases hd3 : d < 3
      · rw [ite_eq_left hd3]; intro hw; rcases ih hw with h | ⟨u, k, hu, rfl⟩
        · exact Or.inl fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hd3) (h x)
        · exact Or.inr ⟨d :: u, k,
            fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hd3) (hu x), rfl⟩
      · by_cases hdeq : d = 3
        · subst hdeq; rw [ite_eq_right hd3, ite_eq_left rfl, h1]
          exact fun hw0 ↦ Or.inr ⟨[], w.length, by simp,
            congrArg (3 :: ·) (List.eq_replicate_iff.mpr ⟨rfl, hw0⟩)⟩
        · rw [ite_eq_right hd3, ite_eq_right hdeq, evalFrom_none_of_step_none _ (fun _ ↦ rfl)]
          simp
  · rintro (hlt | ⟨u, k, hu, rfl⟩)
    · rw [nonCanonBase3DFA_eval_lt3 hlt]; simp
    · rw [show u ++ 3 :: List.replicate k 0 = u ++ (3 :: List.replicate k 0) by rfl,
        dfa_evalFrom_append, nonCanonBase3DFA_eval_lt3 hu, DFA.evalFrom_cons,
        nonCanonicalBase3DFA_step_zero, ite_eq_right (by decide : ¬ 3 < 3), ite_eq_left rfl, h1]
      intro d hd; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; rfl

/-- `nonCanonicalBase3DFA` accepts `infSetFactors (nonCanonicalBetaShiftSet 3)`. -/
theorem accepts_nonCanonicalBase3DFA_eq_factors :
    nonCanonicalBase3DFA.accepts = infSetFactors (nonCanonicalBetaShiftSet 3) :=
  accepts_nonCanonicalBase3DFA.trans numerationLanguage_nonCanonicalBase3_eq_factors

/-- `nonCanonicalBase3` does NOT satisfy the Bertrand recurrence with `d^*_3(1) = 2^ω`
(`\label{Ex : CounterExampleBertrand}`). -/
theorem not_satisfiesBertrandRecurrence_quasiGreedy_nonCanonicalBase3 :
    ¬ SatisfiesBertrandRecurrence (quasiGreedyBetaExpansion 3) nonCanonicalBase3 := by
  intro hrec; have h1 := hrec 1; rw [quasiGreedyBetaExpansion_three] at h1
  simp [nonCanonicalBase3_succ, nonCanonicalBase3_zero] at h1

end Example2Base3

section Example2Phi

/-- The greedy `φ`-expansion of `1` for the golden ratio `φ = (1 + √5) / 2` is `110^ω`. -/
lemma betaExpansion_goldenRatio_one :
    betaExpansion Real.goldenRatio 1 = fun j : ℕ ↦ if j < 2 then 1 else 0 := by
  have h1 := Real.one_lt_goldenRatio; have h2 := Real.goldenRatio_lt_two
  have hd0 : betaExpansion Real.goldenRatio 1 0 = 1 := by
    rw [betaExpansion_one_zero_eq_floor, Nat.floor_eq_iff (by linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hmul1 : Real.goldenRatio * betaRemainder Real.goldenRatio 1 1 = 1 := by
    rw [betaRemainder_succ, betaRemainder_zero, hd0, mul_one, Nat.cast_one,
      mul_sub_left_distrib, mul_one, ← sq, Real.goldenRatio_sq]; ring
  have hd1 : betaExpansion Real.goldenRatio 1 1 = 1 := by
    rw [betaExpansion_apply, hmul1, Nat.floor_one]
  have hr2 : betaRemainder Real.goldenRatio 1 2 = 0 := by
    rw [betaRemainder_succ, hmul1, hd1]; norm_num
  ext j; match j with
  | 0 => simpa using hd0
  | 1 => simpa using hd1
  | k + 2 =>
    simpa [show ¬ k + 2 < 2 by omega] using (betaExpansion_zero_from hr2 (by omega : 2 ≤ k + 2)).2

/-- The quasi-greedy `φ`-expansion of `1` is `(10)^ω`. -/
lemma quasiGreedyBetaExpansion_goldenRatio :
    quasiGreedyBetaExpansion Real.goldenRatio = fun i : ℕ ↦ if i % 2 = 0 then 1 else 0 := by
  have hqg := quasiGreedyBetaExpansion_of_isSimpleParry Real.one_lt_goldenRatio (n := 2)
    (by decide) (by rw [betaExpansion_goldenRatio_one]; decide)
    (fun i hi ↦ by rw [betaExpansion_goldenRatio_one]; simp [show ¬ i < 2 by omega])
  ext i; rw [hqg]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, betaExpansion_goldenRatio_one]

private lemma shiftMax_phi_quasiGreedy :
    ∀ m ≥ 1, toLex (shift m (fun j : ℕ ↦ if j % 2 = 0 then 1 else 0)) ≤
      toLex (fun j : ℕ ↦ if j % 2 = 0 then 1 else 0) := by
  rw [← quasiGreedyBetaExpansion_goldenRatio]
  exact fun m _ ↦ toLex_shift_quasiGreedyBetaExpansion_le Real.one_lt_goldenRatio m

/-- `zeckendorfSeq` is a positional numeration system. -/
theorem isPositionalNumeration_zeckendorf : IsPositionalNumeration zeckendorfSeq :=
  (bertrand_spec_of_recurrence (by decide) shiftMax_phi_quasiGreedy
    satisfiesBertrandRecurrence_zeckendorf).1

/-- `zeckendorfSeq` is a Bertrand numeration system. -/
theorem isBertrandNumeration_zeckendorf : IsBertrandNumeration zeckendorfSeq :=
  (bertrand_spec_of_recurrence (by decide) shiftMax_phi_quasiGreedy
    satisfiesBertrandRecurrence_zeckendorf).2.1

/-- Numeration language of `zeckendorfSeq` equals
`infSetFactors (canonicalBetaShiftSet Real.goldenRatio)`. -/
theorem numerationLanguage_zeckendorf_eq_factors :
    numerationLanguage zeckendorfSeq =
      infSetFactors (canonicalBetaShiftSet Real.goldenRatio) := by
  rw [(bertrand_spec_of_recurrence (by decide) shiftMax_phi_quasiGreedy
    satisfiesBertrandRecurrence_zeckendorf).2.2,
    canonicalBetaShiftSet_eq_of_one_lt Real.one_lt_goldenRatio,
    quasiGreedyBetaExpansion_goldenRatio]

private def IsZeckWord (w : List ℕ) : Prop :=
  (∀ d ∈ w, d ≤ 1) ∧ ∀ (p : ℕ) (hp : p + 1 < w.length), ¬ (w[p] = 1 ∧ w[p + 1] = 1)

private lemma isZeckWord_cons_zero (w : List ℕ) : IsZeckWord (0 :: w) ↔ IsZeckWord w := by
  refine ⟨fun ⟨hw, h11⟩ ↦ ⟨fun x hx ↦ hw x (List.mem_cons_of_mem 0 hx),
      fun p hp ↦ h11 (p + 1) (Nat.succ_lt_succ hp)⟩,
    fun ⟨hw, h11⟩ ↦ ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; omega) (hw x),
      fun p hp ↦ by
        cases p with | zero => simp | succ p => exact h11 p (Nat.lt_of_succ_lt_succ hp)⟩⟩

private lemma isZeckWord_cons_one (w : List ℕ) :
    IsZeckWord (1 :: w) ↔ IsZeckWord w ∧ ∀ (h0 : 0 < w.length), w[0] = 0 := by
  refine ⟨fun ⟨hw, h11⟩ ↦ ⟨⟨fun x hx ↦ hw x (List.mem_cons_of_mem 1 hx),
      fun p hp ↦ h11 (p + 1) (Nat.succ_lt_succ hp)⟩, fun h0 ↦ ?_⟩,
    fun ⟨⟨hw, h11⟩, hhead⟩ ↦ ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; omega) (hw x),
      fun p hp ↦ by cases p with
        | zero => simp [hhead (Nat.lt_of_succ_lt_succ hp)]
        | succ p => exact h11 p (Nat.lt_of_succ_lt_succ hp)⟩⟩
  have := hw _ (List.mem_cons_of_mem 1 (List.getElem_mem h0))
  have hne : w[0] ≠ 1 := fun h ↦ h11 0 (Nat.succ_lt_succ h0) ⟨rfl, h⟩; omega

private lemma mem_zeckendorf_aux (w : List ℕ) :
    w ∈ numerationLanguage zeckendorfSeq ↔ IsZeckWord w := by
  rw [numerationLanguage_zeckendorf_eq_factors,
    canonicalBetaShiftSet_eq_of_one_lt Real.one_lt_goldenRatio,
    quasiGreedyBetaExpansion_goldenRatio, mem_infSetFactors_shiftMax_iff (by decide)]
  refine ⟨fun hsuff ↦ ⟨fun d hd ↦ digit_le_zero_of_wordLexLe_suff hsuff hd,
      fun p hp ⟨hw1, hw2⟩ ↦ ?_⟩, fun ⟨hd, h11⟩ i hi ↦ ?_⟩
  · have h1 := hsuff (w.length - p) (Nat.sub_le _ _)
    rw [show w.length - (w.length - p) = p by omega] at h1
    have h2 := wordLexLe_take h1 2
    have hdrop : (w.drop p).take 2 = [1, 1] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hp, hw1, hw2]; rfl
    have hpref : (List.infPrefix (fun j : ℕ ↦ if j % 2 = 0 then 1 else 0)
        (w.length - p)).take 2 = [1, 0] := by
      rw [List.infPrefix_take, min_eq_left (by omega)]; decide
    rw [hdrop, hpref, wordLexLe_cons_cons_iff, wordLexLe_cons_cons_iff] at h2; simp at h2
  · by_contra hnot; obtain ⟨j, hj, hpre, hjlt⟩ := exists_bad_index_of_not_suff hi hnot
    have hle1 := hd _ (List.getElem_mem (show w.length - i + j < w.length by omega))
    have haj0 : (if j % 2 = 0 then 1 else 0) = 0 := by omega
    have hjmod : j % 2 ≠ 0 := fun hm ↦ by simp [hm] at haj0
    have hpre1 := hpre (j - 1) (by omega)
    simp only [show (j - 1) % 2 = 0 by omega, ↓reduceIte] at hpre1
    have hidx : w.length - i + (j - 1) + 1 = w.length - i + j := by omega
    have hw1 : w[w.length - i + j] = 1 := by omega
    exact h11 (w.length - i + (j - 1)) (by omega) ⟨hpre1.symm, by simp only [hidx]; exact hw1⟩

/-- Explicit characterization of `numerationLanguage zeckendorfSeq`: binary words avoiding `11`. -/
theorem mem_numerationLanguage_zeckendorf_iff (w : List ℕ) :
    w ∈ numerationLanguage zeckendorfSeq ↔ (∀ d ∈ w, d ≤ 1) ∧ ¬ [1, 1] <:+: w := by
  rw [mem_zeckendorf_aux, IsZeckWord]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨s, t, hst⟩ ↦ ?_, fun h p hp ⟨h1, h2⟩ ↦ h ?_⟩
  · refine h s.length (by rw [← hst]; simp) ⟨?_, ?_⟩ <;> (subst hst; simp)
  · refine ⟨w.take p, w.drop (p + 2), ?_⟩
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      show (1 :: 1 :: w.drop (p + 2)) = w[p] :: w[p + 1] :: w.drop (p + 2) by rw [h1, h2],
      (List.drop_eq_getElem_cons hp).symm,
      (List.drop_eq_getElem_cons (by omega : p < w.length)).symm, List.take_append_drop]

/-- Minimal DFA for canonical golden ratio / Zeckendorf (Figure 2a): states `some 0` (initial),
`some 1` (just read `1`), and `none` (sink). -/
def canonicalPhiDFA : DFA ℕ (Option (Fin 2)) where
  step s d := match s with
    | some 0 => if d = 0 then some 0 else if d = 1 then some 1 else none
    | some 1 => if d = 0 then some 0 else none
    | none => none
  start := some 0
  accept := {some 0, some 1}

/-- Initial state of `canonicalPhiDFA`. -/
@[simp] lemma canonicalPhiDFA_start : canonicalPhiDFA.start = some 0 := by rfl

/-- Accepting states of `canonicalPhiDFA`. -/
@[simp] lemma canonicalPhiDFA_accept : canonicalPhiDFA.accept = {some 0, some 1} := by rfl

/-- Transition from state `some 0` of `canonicalPhiDFA`. -/
@[simp] lemma canonicalPhiDFA_step_zero (d : ℕ) :
    canonicalPhiDFA.step (some 0) d =
      if d = 0 then some 0 else if d = 1 then some 1 else none := by rfl

/-- Transition from state `some 1` of `canonicalPhiDFA`. -/
@[simp] lemma canonicalPhiDFA_step_one (d : ℕ) :
    canonicalPhiDFA.step (some 1) d = if d = 0 then some 0 else none := by rfl

/-- Sink transition of `canonicalPhiDFA`. -/
@[simp] lemma canonicalPhiDFA_step_none (d : ℕ) : canonicalPhiDFA.step none d = none := by rfl

private lemma evalFrom_canonicalPhiDFA_iff (w : List ℕ) :
    (canonicalPhiDFA.evalFrom (some 0) w ∈ canonicalPhiDFA.accept ↔ IsZeckWord w) ∧
    (canonicalPhiDFA.evalFrom (some 1) w ∈ canonicalPhiDFA.accept ↔
      IsZeckWord w ∧ ∀ (h0 : 0 < w.length), w[0] = 0) := by
  induction w with | nil => simp [IsZeckWord] | cons d w ih =>
    constructor
    · rw [DFA.evalFrom_cons, canonicalPhiDFA_step_zero]
      by_cases hd0 : d = 0
      · subst hd0; rw [ite_eq_left rfl, ih.1, isZeckWord_cons_zero]
      · by_cases hd1 : d = 1
        · subst hd1; rw [ite_eq_right hd0, ite_eq_left rfl, ih.2, isZeckWord_cons_one]
        · rw [ite_eq_right hd0, ite_eq_right hd1, evalFrom_none_of_step_none _ (fun _ ↦ rfl)]
          rw [eq_false (by simp : none ∉ canonicalPhiDFA.accept), false_iff]
          exact fun ⟨hw, _⟩ ↦ by have := hw d List.mem_cons_self; omega
    · rw [DFA.evalFrom_cons, canonicalPhiDFA_step_one]
      by_cases hd0 : d = 0
      · subst hd0; rw [ite_eq_left rfl, ih.1, isZeckWord_cons_zero]
        exact ⟨fun h ↦ ⟨h, fun _ ↦ rfl⟩, fun h ↦ h.1⟩
      · rw [ite_eq_right hd0, evalFrom_none_of_step_none _ (fun _ ↦ rfl)]
        rw [eq_false (by simp : none ∉ canonicalPhiDFA.accept), false_iff]
        exact fun ⟨_, hh⟩ ↦ hd0 (hh (Nat.succ_pos _))

/-- `canonicalPhiDFA` accepts `numerationLanguage zeckendorfSeq`. -/
theorem accepts_canonicalPhiDFA :
    canonicalPhiDFA.accepts = numerationLanguage zeckendorfSeq := by
  ext w; rw [DFA.mem_accepts, DFA.eval, canonicalPhiDFA_start, mem_zeckendorf_aux]
  exact (evalFrom_canonicalPhiDFA_iff w).1

/-- `canonicalPhiDFA` accepts `infSetFactors (canonicalBetaShiftSet Real.goldenRatio)`. -/
theorem accepts_canonicalPhiDFA_eq_factors :
    canonicalPhiDFA.accepts = infSetFactors (canonicalBetaShiftSet Real.goldenRatio) :=
  accepts_canonicalPhiDFA.trans numerationLanguage_zeckendorf_eq_factors

private lemma shiftMax_phi_greedy :
    ∀ m ≥ 1, toLex (shift m (fun j : ℕ ↦ if j < 2 then 1 else 0)) ≤
      toLex (fun j : ℕ ↦ if j < 2 then 1 else 0) := by
  rw [← betaExpansion_goldenRatio_one]
  exact fun m hm ↦ le_of_lt (toLex_shift_betaExpansion_one_lt Real.one_lt_goldenRatio hm)

/-- `nonCanonicalPhiSeq` is a positional numeration system. -/
theorem isPositionalNumeration_nonCanonicalPhiSeq : IsPositionalNumeration nonCanonicalPhiSeq :=
  (bertrand_spec_of_recurrence (by decide) shiftMax_phi_greedy
    satisfiesBertrandRecurrence_nonCanonicalPhi).1

/-- `nonCanonicalPhiSeq` is a Bertrand numeration system. -/
theorem isBertrandNumeration_nonCanonicalPhiSeq : IsBertrandNumeration nonCanonicalPhiSeq :=
  (bertrand_spec_of_recurrence (by decide) shiftMax_phi_greedy
    satisfiesBertrandRecurrence_nonCanonicalPhi).2.1

/-- Numeration language of `nonCanonicalPhiSeq` equals
`infSetFactors (nonCanonicalBetaShiftSet Real.goldenRatio)`. -/
theorem numerationLanguage_nonCanonicalPhiSeq_eq_factors :
    numerationLanguage nonCanonicalPhiSeq =
      infSetFactors (nonCanonicalBetaShiftSet Real.goldenRatio) := by
  rw [(bertrand_spec_of_recurrence (by decide) shiftMax_phi_greedy
    satisfiesBertrandRecurrence_nonCanonicalPhi).2.2,
    nonCanonicalBetaShiftSet_eq Real.goldenRatio, betaExpansion_goldenRatio_one]

private def IsNonCanonPhiWord (w : List ℕ) : Prop :=
  (∀ d ∈ w, d ≤ 1) ∧
    ∀ (p : ℕ) (hp : p + 1 < w.length), w[p] = 1 → w[p + 1] = 1 →
      ∀ (k : ℕ) (hk : k < w.length), p + 2 ≤ k → w[k] = 0

private def Head1Zero (w : List ℕ) : Prop :=
  ∀ (h0 : 0 < w.length), w[0] = 1 → ∀ (k : ℕ) (hk : k < w.length), 1 ≤ k → w[k] = 0

private lemma isNonCanonPhiWord_cons_zero (w : List ℕ) :
    IsNonCanonPhiWord (0 :: w) ↔ IsNonCanonPhiWord w := by
  refine ⟨fun ⟨hw, h110⟩ ↦ ⟨fun x hx ↦ hw x (List.mem_cons_of_mem 0 hx),
      fun p hp h1 h2 k hk hpk ↦ h110 (p + 1) (Nat.succ_lt_succ hp) h1 h2 (k + 1)
        (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hpk)⟩,
    fun ⟨hw, h110⟩ ↦ ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; omega) (hw x),
      fun p hp h1 h2 k hk hpk ↦ ?_⟩⟩
  cases p with | zero => simp at h1 | succ p => cases k with | zero => omega | succ k =>
    exact h110 p (Nat.lt_of_succ_lt_succ hp) h1 h2 k (Nat.lt_of_succ_lt_succ hk) (by omega)

private lemma isNonCanonPhiWord_cons_one (w : List ℕ) :
    IsNonCanonPhiWord (1 :: w) ↔ IsNonCanonPhiWord w ∧ Head1Zero w := by
  refine ⟨fun ⟨hw, h110⟩ ↦ ⟨⟨fun x hx ↦ hw x (List.mem_cons_of_mem 1 hx),
        fun p hp h1 h2 k hk hpk ↦ h110 (p + 1) (Nat.succ_lt_succ hp) h1 h2 (k + 1)
          (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hpk)⟩,
      fun h0 hw0 k hk hk1 ↦ h110 0 (Nat.succ_lt_succ h0) rfl hw0 (k + 1)
        (Nat.succ_lt_succ hk) (by omega)⟩,
    fun ⟨⟨hw, h110⟩, hhead⟩ ↦
      ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; omega) (hw x),
        fun p hp h1 h2 k hk hpk ↦ ?_⟩⟩
  cases k with | zero => omega | succ k => cases p with
    | zero => exact hhead (Nat.lt_of_succ_lt_succ hp) h2 k (Nat.lt_of_succ_lt_succ hk) (by omega)
    | succ p =>
      exact h110 p (Nat.lt_of_succ_lt_succ hp) h1 h2 k (Nat.lt_of_succ_lt_succ hk) (by omega)

private lemma mem_nonCanonicalPhiSeq_aux (w : List ℕ) :
    w ∈ numerationLanguage nonCanonicalPhiSeq ↔ IsNonCanonPhiWord w := by
  rw [numerationLanguage_nonCanonicalPhiSeq_eq_factors,
    nonCanonicalBetaShiftSet_eq Real.goldenRatio, betaExpansion_goldenRatio_one,
    mem_infSetFactors_shiftMax_iff (by decide)]
  refine ⟨fun hsuff ↦ ⟨fun d hd ↦ digit_le_zero_of_wordLexLe_suff hsuff hd,
      fun p hp hwp hwp1 k hk hpk ↦ ?_⟩, fun ⟨hd, h110⟩ i hi ↦ ?_⟩
  · have h1 := hsuff (w.length - p) (Nat.sub_le _ _)
    rw [show w.length - (w.length - p) = p by omega] at h1
    rcases wordLexLe_iff.mp h1 with heq | hlt
    · have hget := congrArg (fun l : List ℕ ↦ l[k - p]?) heq
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
        at hget
      simp only [List.getElem_drop, List.getElem_infPrefix, Option.some.injEq,
        show ¬ k - p < 2 by omega, ↓reduceIte, show p + (k - p) = k by omega] at hget
      exact hget
    · rcases wordLexLt_iff_exists_getElem.mp hlt with ⟨_, j, _, _, _, hjlt⟩
      simp only [List.getElem_drop, List.getElem_infPrefix] at hjlt
      cases j with | zero => simp [hwp] at hjlt | succ j => cases j with
        | zero => simp [hwp1] at hjlt | succ k => simp [show ¬ k + 1 + 1 < 2 by omega] at hjlt
  · by_contra hnot; obtain ⟨j, hj, hpre, hjlt⟩ := exists_bad_index_of_not_suff hi hnot
    have hle1 := hd _ (List.getElem_mem (show w.length - i + j < w.length by omega))
    have hbj0 : (if j < 2 then 1 else 0) = 0 := by omega
    have hj2 : 2 ≤ j := by by_contra hlt2; simp [show j < 2 by omega] at hbj0
    have hw0 : w[w.length - i] = 1 := by simpa using (hpre 0 (by omega)).symm
    have hw1 : w[w.length - i + 1] = 1 := by simpa using (hpre 1 (by omega)).symm
    have hk0 := h110 (w.length - i) (by omega) hw0 hw1 (w.length - i + j) (by omega) (by omega)
    omega

/-- Explicit characterization of `numerationLanguage nonCanonicalPhiSeq`
(`{0, 10}^* ∪ {0, 10}^* 1 ∪ {0, 10}^* 11 0^*`): binary words in which any factor `11` is followed
exclusively by `0`s. -/
theorem mem_numerationLanguage_nonCanonicalPhiSeq_iff (w : List ℕ) :
    w ∈ numerationLanguage nonCanonicalPhiSeq ↔
      (∀ d ∈ w, d ≤ 1) ∧
        ∀ (p : ℕ) (hp : p + 1 < w.length), w[p] = 1 → w[p + 1] = 1 →
          ∀ (k : ℕ) (hk : k < w.length), p + 2 ≤ k → w[k] = 0 :=
  mem_nonCanonicalPhiSeq_aux w

/-- Minimal DFA for non-canonical golden ratio (Figure 2b): states `some 0` (initial),
`some 1` (just read `1`), `some 2` (just read `11`, reads `0`), and `none` (sink). -/
def nonCanonicalPhiDFA : DFA ℕ (Option (Fin 3)) where
  step s d := match s with
    | some 0 => if d = 0 then some 0 else if d = 1 then some 1 else none
    | some 1 => if d = 0 then some 0 else if d = 1 then some 2 else none
    | some 2 => if d = 0 then some 2 else none
    | none => none
  start := some 0
  accept := {some 0, some 1, some 2}

/-- Initial state of `nonCanonicalPhiDFA`. -/
@[simp] lemma nonCanonicalPhiDFA_start : nonCanonicalPhiDFA.start = some 0 := by rfl

/-- Accepting states of `nonCanonicalPhiDFA`. -/
@[simp] lemma nonCanonicalPhiDFA_accept :
    nonCanonicalPhiDFA.accept = {some 0, some 1, some 2} := by rfl

/-- Transition from state `some 0` of `nonCanonicalPhiDFA`. -/
@[simp] lemma nonCanonicalPhiDFA_step_zero (d : ℕ) :
    nonCanonicalPhiDFA.step (some 0) d =
      if d = 0 then some 0 else if d = 1 then some 1 else none := by rfl

/-- Transition from state `some 1` of `nonCanonicalPhiDFA`. -/
@[simp] lemma nonCanonicalPhiDFA_step_one (d : ℕ) :
    nonCanonicalPhiDFA.step (some 1) d =
      if d = 0 then some 0 else if d = 1 then some 2 else none := by rfl

/-- Transition from state `some 2` of `nonCanonicalPhiDFA`. -/
@[simp] lemma nonCanonicalPhiDFA_step_two (d : ℕ) :
    nonCanonicalPhiDFA.step (some 2) d = if d = 0 then some 2 else none := by rfl

/-- Sink transition of `nonCanonicalPhiDFA`. -/
@[simp] lemma nonCanonicalPhiDFA_step_none (d : ℕ) :
    nonCanonicalPhiDFA.step none d = none := by rfl

private lemma head1Zero_cons_one_iff (w : List ℕ) :
    (∀ x ∈ w, x = 0) ↔ IsNonCanonPhiWord (1 :: w) ∧ Head1Zero (1 :: w) := by
  refine ⟨fun hw0 ↦ ⟨⟨fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; omega)
        (fun h ↦ by rw [hw0 x h]; decide), fun p hp _ h2 ↦ ?_⟩, fun _ _ k hk hk1 ↦ ?_⟩,
    fun ⟨_, hh⟩ x hx ↦ ?_⟩
  · have := hw0 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hp)); simp_all
  · cases k with | zero => omega | succ k => exact hw0 _ (List.getElem_mem (by simpa using hk))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hh (Nat.succ_pos _) rfl (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_le_succ (Nat.zero_le k))

private lemma evalFrom_nonCanonicalPhiDFA_iff (w : List ℕ) :
    (nonCanonicalPhiDFA.evalFrom (some 0) w ∈ nonCanonicalPhiDFA.accept ↔ IsNonCanonPhiWord w) ∧
    (nonCanonicalPhiDFA.evalFrom (some 1) w ∈ nonCanonicalPhiDFA.accept ↔
      IsNonCanonPhiWord w ∧ Head1Zero w) := by
  have h2 := evalFrom_loop_mem_accept nonCanonicalPhiDFA (some 2) (· = 0)
    (by simp) (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)
  induction w with | nil => simp [IsNonCanonPhiWord, Head1Zero] | cons d w ih =>
    constructor
    · rw [DFA.evalFrom_cons, nonCanonicalPhiDFA_step_zero]
      by_cases hd0 : d = 0
      · subst hd0; rw [ite_eq_left rfl, ih.1, isNonCanonPhiWord_cons_zero]
      · by_cases hd1 : d = 1
        · subst hd1; rw [ite_eq_right hd0, ite_eq_left rfl, ih.2, isNonCanonPhiWord_cons_one]
        · rw [ite_eq_right hd0, ite_eq_right hd1, evalFrom_none_of_step_none _ (fun _ ↦ rfl)]
          rw [eq_false (by simp : none ∉ nonCanonicalPhiDFA.accept), false_iff]
          exact fun ⟨hw, _⟩ ↦ by have := hw d List.mem_cons_self; omega
    · rw [DFA.evalFrom_cons, nonCanonicalPhiDFA_step_one]
      by_cases hd0 : d = 0
      · subst hd0; rw [ite_eq_left rfl, ih.1, isNonCanonPhiWord_cons_zero]
        exact ⟨fun h ↦ ⟨h, fun _ h1 ↦ by simp at h1⟩, fun h ↦ h.1⟩
      · by_cases hd1 : d = 1
        · subst hd1; rw [ite_eq_right hd0, ite_eq_left rfl, h2, head1Zero_cons_one_iff]
        · rw [ite_eq_right hd0, ite_eq_right hd1, evalFrom_none_of_step_none _ (fun _ ↦ rfl)]
          rw [eq_false (by simp : none ∉ nonCanonicalPhiDFA.accept), false_iff]
          exact fun ⟨⟨hw, _⟩, _⟩ ↦ by have := hw d List.mem_cons_self; omega

/-- `nonCanonicalPhiDFA` accepts `numerationLanguage nonCanonicalPhiSeq`. -/
theorem accepts_nonCanonicalPhiDFA :
    nonCanonicalPhiDFA.accepts = numerationLanguage nonCanonicalPhiSeq := by
  ext w; rw [DFA.mem_accepts, DFA.eval, nonCanonicalPhiDFA_start, mem_nonCanonicalPhiSeq_aux]
  exact (evalFrom_nonCanonicalPhiDFA_iff w).1

/-- `nonCanonicalPhiDFA` accepts `infSetFactors (nonCanonicalBetaShiftSet Real.goldenRatio)`. -/
theorem accepts_nonCanonicalPhiDFA_eq_factors :
    nonCanonicalPhiDFA.accepts = infSetFactors (nonCanonicalBetaShiftSet Real.goldenRatio) :=
  accepts_nonCanonicalPhiDFA.trans numerationLanguage_nonCanonicalPhiSeq_eq_factors

/-- `nonCanonicalPhiSeq` does NOT satisfy the Bertrand recurrence with `d^*_φ(1) = (10)^ω`
(`\label{Ex : CounterExampleBertrand}`). -/
theorem not_satisfiesBertrandRecurrence_quasiGreedy_nonCanonicalPhiSeq :
    ¬ SatisfiesBertrandRecurrence (quasiGreedyBetaExpansion Real.goldenRatio)
      nonCanonicalPhiSeq := by
  intro hrec; have h2 := hrec 2; rw [quasiGreedyBetaExpansion_goldenRatio] at h2
  simp [Finset.sum_range_succ] at h2

end Example2Phi

section NonVacuity

/-- Non-vacuity check instantiating `thm_new_bertrand_canonical` on `(zeckendorfSeq, φ)`. -/
theorem nonVacuity_thm_new_bertrand_canonical_zeckendorf :
    (∀ β' : ℝ, 1 < β' →
        numerationLanguage zeckendorfSeq = infSetFactors (canonicalBetaShiftSet β') →
        β' = Real.goldenRatio) ∧
      alphabetSet zeckendorfSeq = Set.Iio (Nat.ceil Real.goldenRatio) ∧
      SatisfiesBertrandRecurrence (quasiGreedyBetaExpansion Real.goldenRatio) zeckendorfSeq ∧
      Filter.Tendsto (fun i : ℕ ↦ (zeckendorfSeq (i + 1) : ℝ) / (zeckendorfSeq i : ℝ))
        Filter.atTop (nhds Real.goldenRatio) :=
  let h := thm_new_bertrand_canonical isBertrandNumeration_zeckendorf Real.one_lt_goldenRatio
    numerationLanguage_zeckendorf_eq_factors
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

/-- Non-vacuity check instantiating `thm_new_bertrand_nonCanonical` on `(nonCanonicalBase3, 3)`. -/
theorem nonVacuity_thm_new_bertrand_nonCanonical_base3 :
    (∀ β' : ℝ, 1 < β' →
        numerationLanguage nonCanonicalBase3 = infSetFactors (nonCanonicalBetaShiftSet β') →
        β' = 3) ∧
      alphabetSet nonCanonicalBase3 = Set.Iic (Nat.floor (3 : ℝ)) ∧
      SatisfiesBertrandRecurrence (betaExpansion 3 1) nonCanonicalBase3 ∧
      Filter.Tendsto (fun i : ℕ ↦ (nonCanonicalBase3 (i + 1) : ℝ) / (nonCanonicalBase3 i : ℝ))
        Filter.atTop (nhds (3 : ℝ)) :=
  let h := thm_new_bertrand_nonCanonical isBertrandNumeration_nonCanonicalBase3
    (by norm_num : (1 : ℝ) < 3) numerationLanguage_nonCanonicalBase3_eq_factors
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

end NonVacuity

end Papers.arxiv_2202_04938
