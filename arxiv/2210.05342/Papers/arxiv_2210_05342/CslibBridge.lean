module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwing Hei Li, "Formalizing May's Theorem",
   arXiv:2210.05342, https://arxiv.org/abs/2210.05342. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.SocialChoice.May
public import Papers.arxiv_2210_05342.Defs
import Mathlib.GroupTheory.Perm.Sign

/-!
# Bridge to `CslibFrontier.GameTheory.SocialChoice.May`

Establishes a canonical equivalence between the `Option Bool` preference representation of
`arXiv:2210.05342` and the two-alternative weak-ranking model `WeakSocialWelfareFunction V Bool`
in `CslibFrontier.GameTheory.SocialChoice.May`, proving exact correspondence of anonymity,
neutrality, monotonicity / positive responsiveness, and simple majority rule, and recalling the
upstream general two-alternative May's theorem.

## Main definitions

* `Papers.arxiv_2210_05342.candidateEquivWeakRanking`: canonical bijection
  `Candidate ≃ Cslib.GameTheory.SocialChoice.WeakRanking Bool`.
* `preferencesEquivWeakProfile`, `scfEquivWeakSWF`: induced bijections on preference profiles
  and social choice functions.

## Main results

* `isAnonymous_iff_cslib`, `isNeutral_iff_cslib`, `isMonotone_iff_cslib_of_isNeutral`:
  exact equivalence of May's axioms across the two models.
* `scfEquivWeakSWF_majorityElection`: `majorityElection` corresponds to
  `Cslib.GameTheory.SocialChoice.WeakSocialWelfareFunction.twoAltMajority`.
* `mays_thm_weakSocialWelfareFunction`: direct recall of the upstream two-alternative May's
  theorem on weak rankings (`CslibFrontier.GameTheory.SocialChoice.May`).
-/

public section

namespace Papers.arxiv_2210_05342

open Cslib.GameTheory.SocialChoice

universe u

variable {V : Type u}

/-! ### Canonical Equivalence `Candidate ≃ WeakRanking Bool` -/

/-- Convert a two-candidate preference (`Option Bool`) to a `WeakRanking Bool`, where `true`
represents candidate `x` and `false` represents candidate `y`. -/
@[expose] def candidateToWeakRanking (c : Candidate) : WeakRanking Bool :=
  match c with
  | some true =>
    { AtLeast := fun a b ↦ a = b ∨ a = true
      total := fun a b ↦ by cases a <;> cases b <;> simp
      trans := fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp }
  | some false =>
    { AtLeast := fun a b ↦ a = b ∨ a = false
      total := fun a b ↦ by cases a <;> cases b <;> simp
      trans := fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp }
  | none =>
    { AtLeast := fun _ _ ↦ True
      total := fun _ _ ↦ Or.inl trivial
      trans := fun _ _ _ _ _ ↦ trivial }

/-- Convert a `WeakRanking Bool` back to a two-candidate preference (`Option Bool`). -/
@[expose] noncomputable def weakRankingToCandidate (R : WeakRanking Bool) : Candidate := by
  classical
  exact if R.Prefers true false then some true
    else if R.Prefers false true then some false
    else none

/-- Strict preference of `true` over `false` in `candidateToWeakRanking c` holds iff
`c = some true`. -/
@[simp] theorem candidateToWeakRanking_prefers_true_false (c : Candidate) :
    (candidateToWeakRanking c).Prefers true false ↔ c = some true := by
  cases c with
  | none => simp [candidateToWeakRanking, WeakRanking.Prefers]
  | some b => cases b <;> simp [candidateToWeakRanking, WeakRanking.Prefers]

/-- Strict preference of `false` over `true` in `candidateToWeakRanking c` holds iff
`c = some false`. -/
@[simp] theorem candidateToWeakRanking_prefers_false_true (c : Candidate) :
    (candidateToWeakRanking c).Prefers false true ↔ c = some false := by
  cases c with
  | none => simp [candidateToWeakRanking, WeakRanking.Prefers]
  | some b => cases b <;> simp [candidateToWeakRanking, WeakRanking.Prefers]

/-- Weak preference `AtLeast true false` in `candidateToWeakRanking c` holds iff
`c = some true ∨ c = none`. -/
theorem candidateToWeakRanking_atLeast_true_false (c : Candidate) :
    (candidateToWeakRanking c).AtLeast true false ↔ c = some true ∨ c = none := by
  cases c with
  | none => simp [candidateToWeakRanking]
  | some b => cases b <;> simp [candidateToWeakRanking]

/-- Weak preference `AtLeast false true` in `candidateToWeakRanking c` holds iff
`c = some false ∨ c = none`. -/
theorem candidateToWeakRanking_atLeast_false_true (c : Candidate) :
    (candidateToWeakRanking c).AtLeast false true ↔ c = some false ∨ c = none := by
  cases c with
  | none => simp [candidateToWeakRanking]
  | some b => cases b <;> simp [candidateToWeakRanking]

/-- Canonical bijection between `Candidate` (`Option Bool`) and `WeakRanking Bool`. -/
@[expose] noncomputable def candidateEquivWeakRanking : Candidate ≃ WeakRanking Bool where
  toFun := candidateToWeakRanking
  invFun := weakRankingToCandidate
  left_inv c := by
    cases c with
    | none => simp [weakRankingToCandidate]
    | some b => cases b <;> simp [weakRankingToCandidate]
  right_inv R := by
    classical
    ext a b
    have htot := R.total true false
    by_cases htf : R.Prefers true false
    · have hntf : ¬ R.AtLeast false true := htf
      have hatf : R.AtLeast true false := htot.resolve_right hntf
      simp only [weakRankingToCandidate, htf, ↓reduceIte, candidateToWeakRanking]
      cases a <;> cases b <;> simp [R.refl, hatf, hntf]
    · by_cases hft : R.Prefers false true
      · have hnft : ¬ R.AtLeast true false := hft
        have haft : R.AtLeast false true := htot.resolve_left hnft
        simp only [weakRankingToCandidate, htf, hft, ↓reduceIte, candidateToWeakRanking]
        cases a <;> cases b <;> simp [R.refl, haft, hnft]
      · have hatf : R.AtLeast true false := by
          by_contra h
          exact hft h
        have haft : R.AtLeast false true := by
          by_contra h
          exact htf h
        simp only [weakRankingToCandidate, htf, hft, ↓reduceIte, candidateToWeakRanking]
        cases a <;> cases b <;> simp [R.refl, hatf, haft]

/-- `candidateEquivWeakRanking` sends `flip c` to `relabel (Equiv.swap true false)`. -/
theorem candidateEquivWeakRanking_flip (c : Candidate) :
    candidateEquivWeakRanking (flip c) =
      (candidateEquivWeakRanking c).relabel (Equiv.swap true false) := by
  ext a b
  cases c with
  | none =>
    simp [candidateEquivWeakRanking, candidateToWeakRanking, WeakRanking.relabel_atLeast]
  | some d =>
    cases d <;> cases a <;> cases b <;>
      simp [candidateEquivWeakRanking, candidateToWeakRanking, WeakRanking.relabel_atLeast]

/-- Induced equivalence between `Preferences V` and `WeakProfile V Bool`. -/
@[expose] noncomputable def preferencesEquivWeakProfile :
    Preferences V ≃ WeakProfile V Bool :=
  Equiv.arrowCongr (Equiv.refl V) candidateEquivWeakRanking

/-- Pointwise evaluation of `preferencesEquivWeakProfile`. -/
@[simp] theorem preferencesEquivWeakProfile_apply (p : Preferences V) (v : V) :
    preferencesEquivWeakProfile p v = candidateEquivWeakRanking (p v) := rfl

/-- Pointwise evaluation of `preferencesEquivWeakProfile.symm`. -/
@[simp] theorem preferencesEquivWeakProfile_symm_apply (P : WeakProfile V Bool) (v : V) :
    preferencesEquivWeakProfile.symm P v = candidateEquivWeakRanking.symm (P v) := rfl

/-- Induced equivalence between `SocialChoiceFunction V` and `WeakSocialWelfareFunction V Bool`. -/
@[expose] noncomputable def scfEquivWeakSWF :
    SocialChoiceFunction V ≃ WeakSocialWelfareFunction V Bool :=
  Equiv.arrowCongr preferencesEquivWeakProfile candidateEquivWeakRanking

/-- Evaluation of `scfEquivWeakSWF scf` on a `Preferences V` profile. -/
theorem scfEquivWeakSWF_apply_preferences (scf : SocialChoiceFunction V) (p : Preferences V) :
    scfEquivWeakSWF scf (preferencesEquivWeakProfile p) =
      candidateEquivWeakRanking (scf p) := by
  simp [scfEquivWeakSWF]

/-! ### Equivalence of Anonymity, Neutrality, Monotonicity, and Majority Rule -/

/-- Every permutation of `Bool` is either the identity `1` or `Equiv.swap true false`. -/
private theorem perm_bool_eq_one_or_swap (e : Equiv.Perm Bool) :
    e = 1 ∨ e = Equiv.swap true false := by
  cases ht : e true with
  | true =>
    left
    ext b
    cases b with
    | true => exact ht
    | false =>
      cases hf : e false with
      | false => rfl
      | true =>
        have h := e.injective (hf.trans ht.symm)
        cases h
  | false =>
    right
    ext b
    cases b with
    | true => simpa using ht
    | false =>
      cases hf : e false with
      | true => simp
      | false =>
        have h := e.injective (hf.trans ht.symm)
        cases h

/-- `IsAnonymous scf` is equivalent to `WeakSocialWelfareFunction.IsAnonymous` on
`scfEquivWeakSWF scf` for any finite electorate `V`. -/
theorem isAnonymous_iff_cslib [Finite V] [DecidableEq V] (scf : SocialChoiceFunction V) :
    IsAnonymous scf ↔ (scfEquivWeakSWF scf).IsAnonymous := by
  constructor
  · intro ha σ P
    have hcomp : ∀ (τ : Equiv.Perm V) (p : Preferences V), scf (p ∘ τ) = scf p := by
      intro τ
      induction τ using Equiv.Perm.swap_induction_on' with
      | one => intro p; rfl
      | mul_swap f x y _ ih =>
        intro p
        have hstep : p ∘ ⇑(f * Equiv.swap x y) = swap x y (p ∘ f) := by
          funext v
          rw [swap_eq_comp_equivSwap]
          rfl
        rw [hstep, ← ha (p ∘ f) x y, ih p]
    have hP : P ∘ σ = preferencesEquivWeakProfile (preferencesEquivWeakProfile.symm P ∘ σ) := by
      funext v
      simp
    rw [hP, scfEquivWeakSWF_apply_preferences, hcomp σ,
      ← scfEquivWeakSWF_apply_preferences, Equiv.apply_symm_apply]
  · intro ha p v1 v2
    have h1 := ha (Equiv.swap v1 v2) (preferencesEquivWeakProfile p)
    have hsw : preferencesEquivWeakProfile p ∘ Equiv.swap v1 v2 =
        preferencesEquivWeakProfile (swap v1 v2 p) := by
      funext v
      simp [swap_eq_comp_equivSwap]
    rw [hsw, scfEquivWeakSWF_apply_preferences, scfEquivWeakSWF_apply_preferences] at h1
    exact (candidateEquivWeakRanking.injective h1).symm

/-- `IsNeutral scf` is equivalent to `WeakSocialWelfareFunction.IsNeutral` on
`scfEquivWeakSWF scf`. -/
theorem isNeutral_iff_cslib (scf : SocialChoiceFunction V) :
    IsNeutral scf ↔ (scfEquivWeakSWF scf).IsNeutral := by
  constructor
  · intro hn e P
    rcases perm_bool_eq_one_or_swap e with rfl | rfl
    · have hid : ∀ R : WeakRanking Bool, R.relabel (1 : Equiv.Perm Bool) = R := fun R ↦ by
        ext a b
        simp [Equiv.Perm.one_def]
      simp [hid]
    · set p := preferencesEquivWeakProfile.symm P
      have hP : P = preferencesEquivWeakProfile p := (Equiv.apply_symm_apply _ P).symm
      have hrel : (fun i ↦ (P i).relabel (Equiv.swap true false)) =
          preferencesEquivWeakProfile (flipVote p) := by
        funext i
        rw [hP]
        simp [candidateEquivWeakRanking_flip]
      rw [hrel, scfEquivWeakSWF_apply_preferences, hP, scfEquivWeakSWF_apply_preferences,
        hn.apply_flipVote p, candidateEquivWeakRanking_flip]
  · intro hn p
    have h1 := hn (Equiv.swap true false) (preferencesEquivWeakProfile p)
    have hrel : (fun i ↦ (preferencesEquivWeakProfile p i).relabel (Equiv.swap true false)) =
        preferencesEquivWeakProfile (flipVote p) := by
      funext i
      simp [candidateEquivWeakRanking_flip]
    rw [hrel, scfEquivWeakSWF_apply_preferences, scfEquivWeakSWF_apply_preferences,
      ← candidateEquivWeakRanking_flip] at h1
    have h2 : scf (flipVote p) = flip (scf p) := candidateEquivWeakRanking.injective h1
    rw [h2, flip_flip]

/-- Under neutrality, the paper's one-sided `IsMonotone` is equivalent to two-sided
`WeakSocialWelfareFunction.IsPositivelyResponsive` on `scfEquivWeakSWF scf`. -/
theorem isMonotone_iff_cslib_of_isNeutral [DecidableEq V] {scf : SocialChoiceFunction V}
    (hn : IsNeutral scf) :
    IsMonotone scf ↔ (scfEquivWeakSWF scf).IsPositivelyResponsive := by
  constructor
  · intro hm P Q a b i hPQ himp hGP
    set p := preferencesEquivWeakProfile.symm P
    set q := preferencesEquivWeakProfile.symm Q
    have hP : P = preferencesEquivWeakProfile p := (Equiv.apply_symm_apply _ P).symm
    have hQ : Q = preferencesEquivWeakProfile q := (Equiv.apply_symm_apply _ Q).symm
    have hq_upd : q = update i (q i) p := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [update_of_ne hj]
        exact candidateEquivWeakRanking.injective (by simpa [p, q] using (hPQ j hj).symm)
    rw [hP, scfEquivWeakSWF_apply_preferences] at hGP
    rw [hQ, scfEquivWeakSWF_apply_preferences]
    have hstep_tf : ∀ (p0 : Preferences V) (c : Candidate),
        (scf p0 = some true ∨ scf p0 = none) →
        ((p0 i ≠ some true ∧ c = some true) ∨ (p0 i = some false ∧ c ≠ some false)) →
        scf (update i c p0) = some true := by
      intro p0 c h0 hc
      obtain ⟨h1, h2, h3⟩ := hm p0 h0
      cases hp0 : p0 i with
      | none =>
        rcases hc with ⟨_, rfl⟩ | ⟨hcontra, _⟩
        · exact h3 i hp0
        · rw [hp0] at hcontra; cases hcontra
      | some b0 =>
        cases b0 with
        | true =>
          rcases hc with ⟨hcontra, _⟩ | ⟨hcontra, _⟩
          · exact absurd hp0 hcontra
          · rw [hp0] at hcontra; cases hcontra
        | false =>
          rcases hc with ⟨_, rfl⟩ | ⟨_, hne⟩
          · exact h2 i hp0
          · cases c with
            | none => exact h1 i hp0
            | some b1 =>
              cases b1 with
              | true => exact h2 i hp0
              | false => exact absurd rfl hne
    cases a <;> cases b
    · rcases himp with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h ((Q i).prefers_irrefl false)
      · exact absurd h ((P i).prefers_irrefl false)
    · -- `(a, b) = (false, true)`: reduce to `(true, false)` via neutrality.
      have hGP' : scf p = some false ∨ scf p = none :=
        (candidateToWeakRanking_atLeast_false_true (scf p)).mp hGP
      have hflip_p : scf (flipVote p) = some true ∨ scf (flipVote p) = none := by
        rw [hn.apply_flipVote p]
        rcases hGP' with h | h <;> simp [h]
      have himp' : (flipVote p i ≠ some true ∧ flip (q i) = some true) ∨
          (flipVote p i = some false ∧ flip (q i) ≠ some false) := by
        rw [hP, hQ] at himp
        simpa [candidateEquivWeakRanking, flipVote_apply, flip_eq_some_true_iff,
          flip_eq_some_false_iff] using himp
      have hres := hstep_tf (flipVote p) (flip (q i)) hflip_p himp'
      rw [← flipVote_update, ← hq_upd, hn.apply_flipVote q, flip_eq_some_true_iff] at hres
      exact (candidateToWeakRanking_prefers_false_true (scf q)).mpr hres
    · -- `(a, b) = (true, false)`: direct application of `IsMonotone`.
      have hGP' : scf p = some true ∨ scf p = none :=
        (candidateToWeakRanking_atLeast_true_false (scf p)).mp hGP
      have himp' : (p i ≠ some true ∧ q i = some true) ∨
          (p i = some false ∧ q i ≠ some false) := by
        rw [hP, hQ] at himp
        simpa [candidateEquivWeakRanking] using himp
      have hres := hstep_tf p (q i) hGP' himp'
      rw [← hq_upd] at hres
      exact (candidateToWeakRanking_prefers_true_false (scf q)).mpr hres
    · rcases himp with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h ((Q i).prefers_irrefl true)
      · exact absurd h ((P i).prefers_irrefl true)
  · intro hpr p hp
    have hGP : (scfEquivWeakSWF scf (preferencesEquivWeakProfile p)).AtLeast true false := by
      rw [scfEquivWeakSWF_apply_preferences]
      exact (candidateToWeakRanking_atLeast_true_false (scf p)).mpr hp
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hres := hpr (preferencesEquivWeakProfile p)
        (preferencesEquivWeakProfile (update v none p)) true false v
        (fun j hj ↦ by simp [hj])
        (Or.inr ⟨by simp [candidateEquivWeakRanking, hv], by simp [candidateEquivWeakRanking]⟩)
        hGP
      rw [scfEquivWeakSWF_apply_preferences] at hres
      exact (candidateToWeakRanking_prefers_true_false _).mp hres
    · intro v hv
      have hres := hpr (preferencesEquivWeakProfile p)
        (preferencesEquivWeakProfile (update v (some true) p)) true false v
        (fun j hj ↦ by simp [hj])
        (Or.inl ⟨by simp [candidateEquivWeakRanking, hv], by simp [candidateEquivWeakRanking]⟩)
        hGP
      rw [scfEquivWeakSWF_apply_preferences] at hres
      exact (candidateToWeakRanking_prefers_true_false _).mp hres
    · intro v hv
      have hres := hpr (preferencesEquivWeakProfile p)
        (preferencesEquivWeakProfile (update v (some true) p)) true false v
        (fun j hj ↦ by simp [hj])
        (Or.inl ⟨by simp [candidateEquivWeakRanking, hv], by simp [candidateEquivWeakRanking]⟩)
        hGP
      rw [scfEquivWeakSWF_apply_preferences] at hres
      exact (candidateToWeakRanking_prefers_true_false _).mp hres

/-- `count isSomeTrue p` equals `weakSupport (preferencesEquivWeakProfile p) true false`. -/
theorem count_isSomeTrue_eq_weakSupport [Fintype V] (p : Preferences V) :
    count isSomeTrue p = weakSupport (preferencesEquivWeakProfile p) true false := by
  classical
  rw [count_eq_card_filter]
  simp only [weakSupport, preferencesEquivWeakProfile_apply, candidateEquivWeakRanking]
  congr 1
  ext v
  simp

/-- `count isSomeFalse p` equals `weakSupport (preferencesEquivWeakProfile p) false true`. -/
theorem count_isSomeFalse_eq_weakSupport [Fintype V] (p : Preferences V) :
    count isSomeFalse p = weakSupport (preferencesEquivWeakProfile p) false true := by
  classical
  rw [count_eq_card_filter]
  simp only [weakSupport, preferencesEquivWeakProfile_apply, candidateEquivWeakRanking]
  congr 1
  ext v
  simp

/-- Under `scfEquivWeakSWF`, `majorityElection` coincides with
`Cslib.GameTheory.SocialChoice.WeakSocialWelfareFunction.twoAltMajority`. -/
theorem scfEquivWeakSWF_majorityElection [Fintype V] :
    scfEquivWeakSWF (majorityElection (V := V)) =
      WeakSocialWelfareFunction.twoAltMajority
        (eq_or_eq_of_card_le_two (A := Bool) (by decide)) := by
  ext P a b
  set p := preferencesEquivWeakProfile.symm P
  have hP : P = preferencesEquivWeakProfile p := (Equiv.apply_symm_apply _ P).symm
  rw [hP, scfEquivWeakSWF_apply_preferences]
  change (candidateToWeakRanking (majorityElection p)).AtLeast a b ↔
    a = b ∨ weakSupport (preferencesEquivWeakProfile p) b a ≤
      weakSupport (preferencesEquivWeakProfile p) a b
  cases a <;> cases b
  · simp [(candidateToWeakRanking (majorityElection p)).refl false]
  · rw [← count_isSomeTrue_eq_weakSupport p, ← count_isSomeFalse_eq_weakSupport p,
      candidateToWeakRanking_atLeast_false_true, majorityElection_eq_some_false_iff,
      majorityElection_eq_none_iff]
    simp only [Bool.false_eq_true, false_or]
    omega
  · rw [← count_isSomeTrue_eq_weakSupport p, ← count_isSomeFalse_eq_weakSupport p,
      candidateToWeakRanking_atLeast_true_false, majorityElection_eq_some_true_iff,
      majorityElection_eq_none_iff]
    simp only [Bool.true_eq_false, false_or]
    omega
  · simp [(candidateToWeakRanking (majorityElection p)).refl true]

/-- Direct recall of May's theorem on weak individual rankings over any two-element alternative
type `A` from `CslibFrontier.GameTheory.SocialChoice.May`. -/
theorem mays_thm_weakSocialWelfareFunction {A : Type*} [Fintype V] [Fintype A]
    (h2 : Fintype.card A = 2) (G : WeakSocialWelfareFunction V A) :
    G.IsAnonymous ∧ G.IsNeutral ∧ G.IsPositivelyResponsive ↔
      G = WeakSocialWelfareFunction.twoAltMajority (eq_or_eq_of_card_le_two h2.le) :=
  WeakSocialWelfareFunction.isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff h2

end Papers.arxiv_2210_05342
