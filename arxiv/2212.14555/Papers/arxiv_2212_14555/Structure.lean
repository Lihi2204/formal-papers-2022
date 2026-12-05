module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v1),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Basic

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Structural Concepts for Relative Probability Functions (`arXiv:2212.14555v1`)

Formalization of Section 5 ("Concepts for Relative Probability Functions", including
`fig:flow_chart`, `\subsection{Absolute Probability as a Special Case}`,
`\subsection{Comparability, Possibility, and Anchors}`, `\subsection{Mutual Possibility}`, and
`\subsection{Possibility Classes}`) of Max Sklar, *Relative Probability on Finite Outcome Spaces: A
Systematic Examination of its Axiomatization, Properties, and Applications*
(`main.tex`, `arXiv:2212.14555v1`, lines 429–925).

## Main declarations

- `RelProbFun.TotallyComparable`, `RelProbFun.totallyComparable_ofPMF_iff`: total comparability
  and characterization for `RelProbFun.ofPMF`.
- `RelProbFun.Impossible`, `RelProbFun.Possible`, `RelProbFun.IsAnchor`, `RelProbFun.Anchored`,
  `RelProbFun.anchored_ofPMF`, `RelProbFun.totallyComparable_anchored`: possibility, anchors,
  anchoring of `PMF`s, and
  anchoring of nonempty finite totally comparable RPFs.
- `RelProbFun.MatchedBy`, `RelProbFun.anchorToPMF`, `RelProbFun.matchedBy_ofPMF_anchorToPMF`:
  matching relation and absolute-probability formula for anchored RPFs.
- `RelProbFun.MutuallyPossible`, `RelProbFun.equivalence_mutuallyPossible`,
  `RelProbFun.mutuallyPossibleSetoid`, `RelProbFun.TotallyMutuallyPossible`,
  `RelProbFun.eq_ofPMF_anchorToPMF_of_totallyMutuallyPossible`,
  `RelProbFun.exists_pmf_eq_of_totallyMutuallyPossible`: mutual possibility equivalence relation,
  total mutual possibility, and canonical `PMF`
  representation.
- `RelProbFun.possiblePreorder`, `RelProbFun.PossibilityClass`,
  `RelProbFun.instPartialOrderPossibilityClass`, `RelProbFun.linearOrderPossibilityClass`,
  `RelProbFun.eq_on_possibilityClass`: possibility preorder, quotient partial order of possibility
  classes, total order under total comparability, and constancy of inter-class ratios.
- Flowchart relationships:
  `RelProbFun.totallyMutuallyPossible_totallyComparable`,
  `RelProbFun.totallyMutuallyPossible_anchored`, `RelProbFun.totallyMutuallyPossible_uniform`,
  `RelProbFun.totallyMutuallyPossible_unit`, `RelProbFun.totallyMutuallyPossible_finiteGeometric`,
  `RelProbFun.totallyComparable_finiteGeometric`, `RelProbFun.totallyMutuallyPossible_binomial`,
  `RelProbFun.totallyComparable_binomial`, `RelProbFun.not_anchored_indeterminate`,
  `RelProbFun.finiteGeometric_two_zero_eq_ofPMF_pure`,
  `RelProbFun.finiteGeometric_two_top_eq_ofPMF_pure`,
  `RelProbFun.finiteGeometric_zero_not_mem_range_ofPMF`, and
  `RelProbFun.finiteGeometric_top_not_mem_range_ofPMF`.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v1`, Section 5, lines 429–925):
  - Subtype roadmap (`main.tex:435–518`): `section Flowchart` inclusions
    and boundary separations.
  - Comparability, possibility, and anchors (`main.tex:538–622`): `TotallyComparable`,
    `totallyComparable_ofPMF_iff`,
    `Impossible`, `Possible`, `IsAnchor`, `Anchored`, `anchored_ofPMF`,
    `totallyComparable_anchored`, `MatchedBy`, `anchorToPMF`, `matchedBy_ofPMF_anchorToPMF`.
  - Mutual possibility (`main.tex:623–689`): `MutuallyPossible`, `equivalence_mutuallyPossible`,
    `TotallyMutuallyPossible`, `exists_pmf_eq_of_totallyMutuallyPossible`.
  - Possibility classes (`main.tex:690–925`): `possiblePreorder`, `PossibilityClass`,
    `instPartialOrderPossibilityClass`, `linearOrderPossibilityClass`, `eq_on_possibilityClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal BigOperators

namespace RelProbFun

section TotalComparability

variable {Ω : Type*}

/-! ### Total Comparability -/

/-- An RPF `P` is totally comparable if every pair of outcomes is comparable
(`P h₁ h₂ ≠ .wildcard`). -/
def TotallyComparable (P : RelProbFun Ω) : Prop :=
  ∀ h₁ h₂ : Ω, P.Comparable h₁ h₂

/-- Unfolding formula for `RelProbFun.TotallyComparable`. -/
theorem totallyComparable_def (P : RelProbFun Ω) :
    P.TotallyComparable = (∀ h₁ h₂ : Ω, P.Comparable h₁ h₂) := rfl

/-- Characterization of `RelProbFun.TotallyComparable`. -/
@[simp, grind =] theorem totallyComparable_iff (P : RelProbFun Ω) :
    P.TotallyComparable ↔ ∀ h₁ h₂ : Ω, P h₁ h₂ ≠ .wildcard := by
  simp only [TotallyComparable, comparable_iff]

/-- An RPF induced by an absolute probability distribution `P : PMF Ω` is totally comparable if
and only if `P h = 0` holds for at most one outcome `h`. -/
theorem totallyComparable_ofPMF_iff (P : PMF Ω) :
    (RelProbFun.ofPMF P).TotallyComparable ↔ Set.Subsingleton {h : Ω | P h = 0} := by
  rw [totallyComparable_iff]
  constructor
  · intro hcomp h₁ h1 h₂ h2
    by_contra hne
    have hwc := hcomp h₁ h₂
    rw [ne_eq, RelProbFun.ofPMF_apply_of_ne P hne, WildcardMagnitude.div_eq_wildcard_iff] at hwc
    apply hwc
    right; right; left
    exact ⟨by simpa [WildcardMagnitude.val_eq_zero] using h1,
      by simpa [WildcardMagnitude.val_eq_zero] using h2⟩
  · intro hsub h₁ h₂
    by_cases heq : h₁ = h₂
    · subst heq; rw [RelProbFun.ofPMF_apply_self]; exact WildcardMagnitude.one_ne_wildcard
    · rw [ne_eq, RelProbFun.ofPMF_apply_of_ne P heq, WildcardMagnitude.div_eq_wildcard_iff]
      rintro (h | h | ⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact WildcardMagnitude.val_ne_wildcard (P h₁) h
      · exact WildcardMagnitude.val_ne_wildcard (P h₂) h
      · rw [WildcardMagnitude.val_eq_zero] at h1 h2
        exact heq (hsub h1 h2)
      · rw [WildcardMagnitude.val_eq_top] at h1
        exact P.apply_ne_top h₁ h1

/-- On any outcome type with at least two distinct outcomes, `RelProbFun.indeterminate Ω` is not
totally comparable. -/
theorem not_totallyComparable_indeterminate (Ω : Type*) [Nontrivial Ω] :
    ¬ (RelProbFun.indeterminate Ω).TotallyComparable := by
  obtain ⟨h₁, h₂, hne⟩ := exists_pair_ne Ω
  rw [totallyComparable_iff]
  intro hcomp
  exact hcomp h₁ h₂ (RelProbFun.indeterminate_apply_of_ne Ω hne)

end TotalComparability

section PossibilityAndAnchors

variable {Ω : Type*}

/-! ### Possibility, Impossibility, and Anchors -/

/-- Outcome `h₁` is impossible with respect to `h₂` under `P` when `P h₁ h₂ = 0`. -/
def Impossible (P : RelProbFun Ω) (h₁ h₂ : Ω) : Prop := P h₁ h₂ = 0

/-- Unfolding formula for `RelProbFun.Impossible`. -/
theorem impossible_def (P : RelProbFun Ω) (h₁ h₂ : Ω) : P.Impossible h₁ h₂ = (P h₁ h₂ = 0) := rfl

/-- Characterization of `RelProbFun.Impossible`. -/
@[simp, grind =] theorem impossible_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Impossible h₁ h₂ ↔ P h₁ h₂ = 0 := Iff.rfl

/-- `P.Impossible h₁ h₂` holds if and only if `P h₂ h₁ = ⊤`. -/
theorem impossible_iff_symm_eq_top (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Impossible h₁ h₂ ↔ P h₂ h₁ = ⊤ :=
  P.eq_zero_iff_symm_eq_top h₁ h₂

/-- No outcome is impossible with respect to itself. -/
theorem not_impossible_self (P : RelProbFun Ω) (h : Ω) : ¬ P.Impossible h h := by
  simp [WildcardMagnitude.one_ne_zero]

/-- Outcome `h₁` is possible with respect to `h₂` under `P` when `0 < P h₁ h₂`. In
`WildcardMagnitude`, strict positivity already forces `P h₁ h₂ ≠ .wildcard`. -/
def Possible (P : RelProbFun Ω) (h₁ h₂ : Ω) : Prop := 0 < P h₁ h₂

/-- Unfolding formula for `RelProbFun.Possible`. -/
theorem possible_def (P : RelProbFun Ω) (h₁ h₂ : Ω) : P.Possible h₁ h₂ = (0 < P h₁ h₂) := rfl

/-- Characterization of `RelProbFun.Possible`. -/
@[simp, grind =] theorem possible_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Possible h₁ h₂ ↔ 0 < P h₁ h₂ := Iff.rfl

/-- Possibility implies comparability. -/
theorem possible_implies_comparable {P : RelProbFun Ω} {h₁ h₂ : Ω} (h : P.Possible h₁ h₂) :
    P.Comparable h₁ h₂ :=
  WildcardMagnitude.ne_wildcard_of_pos h

/-- `h₁` is possible with respect to `h₂` if and only if `P h₂ h₁ < ⊤`. -/
theorem possible_iff_inv_lt_top (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Possible h₁ h₂ ↔ P h₂ h₁ < ⊤ :=
  P.pos_iff_symm_lt_top h₁ h₂

/-- Every outcome is possible with respect to itself. -/
theorem possible_self (P : RelProbFun Ω) (h : Ω) : P.Possible h h := by
  rw [possible_iff, P.apply_self, ← WildcardMagnitude.val_one, WildcardMagnitude.zero_lt_val]
  exact zero_lt_one

/-- Possibility is transitive. -/
theorem possible_trans {P : RelProbFun Ω} {h₁ h₂ h₃ : Ω}
    (h12 : P.Possible h₁ h₂) (h23 : P.Possible h₂ h₃) : P.Possible h₁ h₃ := by
  have hmul : 0 < P h₁ h₂ * P h₂ h₃ := WildcardMagnitude.mul_pos_of_pos h12 h23
  have hne : P h₁ h₂ * P h₂ h₃ ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_pos hmul
  rw [possible_iff, P.eq_mul_of_ne_wildcard hne]
  exact hmul

/-- If `h₁` is impossible with respect to `h₂`, it is not possible with respect to `h₂`. -/
theorem not_possible_of_impossible {P : RelProbFun Ω} {h₁ h₂ : Ω} (h : P.Impossible h₁ h₂) :
    ¬ P.Possible h₁ h₂ := by
  rw [possible_iff, (P.impossible_iff h₁ h₂).mp h]
  exact lt_irrefl 0

/-- Every comparable pair of outcomes satisfies either `Possible` or `Impossible`. -/
theorem possible_or_impossible_of_comparable {P : RelProbFun Ω} {h₁ h₂ : Ω}
    (hc : P.Comparable h₁ h₂) : P.Possible h₁ h₂ ∨ P.Impossible h₁ h₂ := by
  rw [comparable_iff, WildcardMagnitude.ne_wildcard_iff_exists_val] at hc
  obtain ⟨x, hx⟩ := hc
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inr (by simpa [Impossible] using hx)
  · exact Or.inl (by rw [possible_iff, hx, WildcardMagnitude.zero_lt_val]; exact hx0.bot_lt)

/-- An outcome `a` is an anchor of `P` if `a` is possible with respect to every outcome `h : Ω`. -/
def IsAnchor (P : RelProbFun Ω) (a : Ω) : Prop := ∀ h : Ω, P.Possible a h

/-- Unfolding formula for `RelProbFun.IsAnchor`. -/
theorem isAnchor_def (P : RelProbFun Ω) (a : Ω) : P.IsAnchor a = (∀ h : Ω, P.Possible a h) := rfl

/-- Characterization of `RelProbFun.IsAnchor`. -/
@[simp, grind =] theorem isAnchor_iff (P : RelProbFun Ω) (a : Ω) :
    P.IsAnchor a ↔ ∀ h : Ω, 0 < P a h := Iff.rfl

/-- An outcome `a` is an anchor of `P` if and only if `P h a < ⊤` for all `h : Ω`. -/
theorem isAnchor_iff_forall_lt_top (P : RelProbFun Ω) (a : Ω) :
    P.IsAnchor a ↔ ∀ h : Ω, P h a < ⊤ :=
  forall_congr' fun h ↦ P.possible_iff_inv_lt_top a h

/-- An RPF `P` is anchored if it admits at least one anchor outcome. -/
def Anchored (P : RelProbFun Ω) : Prop := ∃ a : Ω, P.IsAnchor a

/-- Unfolding formula for `RelProbFun.Anchored`. -/
theorem anchored_def (P : RelProbFun Ω) : P.Anchored = ∃ a : Ω, P.IsAnchor a := rfl

/-- Characterization of `RelProbFun.Anchored`. -/
@[simp, grind =] theorem anchored_iff (P : RelProbFun Ω) : P.Anchored ↔ ∃ a : Ω, P.IsAnchor a :=
  Iff.rfl

/-- Every anchored RPF is on a nonempty outcome space. -/
theorem anchored_nonempty {P : RelProbFun Ω} (hP : P.Anchored) : Nonempty Ω :=
  let ⟨a, _⟩ := hP; ⟨a⟩

/-- Every certain RPF is anchored (its certain outcome is an anchor). -/
theorem isCertain_anchored {P : RelProbFun Ω} (hP : P.IsCertain) : P.Anchored := by
  obtain ⟨hC, hhC⟩ := hP
  refine ⟨hC, fun h ↦ ?_⟩
  by_cases heq : h = hC
  · subst heq; exact P.possible_self h
  · rw [possible_iff, hhC h heq, ← WildcardMagnitude.val_top, WildcardMagnitude.zero_lt_val]
    exact ENNReal.zero_lt_top

/-- Under `RelProbFun.ofPMF P`, an outcome `a` is an anchor if and only if `P a ≠ 0`. -/
theorem isAnchor_ofPMF_iff (P : PMF Ω) (a : Ω) :
    (RelProbFun.ofPMF P).IsAnchor a ↔ P a ≠ 0 := by
  constructor
  · intro ha h0
    obtain ⟨b, hb⟩ := P.support_nonempty
    have hne : a ≠ b := fun heq ↦ hb (heq ▸ h0)
    have hpos := ha b
    rw [possible_iff, RelProbFun.ofPMF_apply_of_ne P hne, h0, WildcardMagnitude.val_zero,
      ← WildcardMagnitude.val_zero, WildcardMagnitude.div_val,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
        rintro (⟨_, hb0⟩ | ⟨h0t, _⟩)
        · exact hb hb0
        · exact ENNReal.zero_ne_top h0t)),
      ENNReal.zero_div, WildcardMagnitude.val_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro ha h
    by_cases heq : a = h
    · subst heq; exact (RelProbFun.ofPMF P).possible_self a
    · rw [possible_iff, RelProbFun.ofPMF_apply_of_ne P heq]
      exact WildcardMagnitude.div_pos_of_pos_of_lt_top
        (WildcardMagnitude.zero_lt_val.mpr ha.bot_lt)
        (WildcardMagnitude.val_lt_top.mpr (P.apply_lt_top h))

/-- Every RPF derived from an absolute probability distribution `P : PMF Ω` is anchored. -/
theorem anchored_ofPMF (P : PMF Ω) : (RelProbFun.ofPMF P).Anchored :=
  let ⟨a, ha⟩ := P.support_nonempty
  ⟨a, (isAnchor_ofPMF_iff P a).mpr ha⟩

/-- Every nonempty finite totally comparable RPF is anchored. -/
theorem totallyComparable_anchored [Finite Ω] [Nonempty Ω] {P : RelProbFun Ω}
    (hP : P.TotallyComparable) : P.Anchored := by
  classical
  have := Fintype.ofFinite Ω
  by_contra hno
  have hstep : ∀ h : Ω, ∃ h' : Ω, P h h' = 0 := by
    intro h
    have hna : ¬ P.IsAnchor h := fun ha ↦ hno ⟨h, ha⟩
    simp only [isAnchor_iff, not_forall] at hna
    obtain ⟨h', hh'⟩ := hna
    rcases P.possible_or_impossible_of_comparable (hP h h') with hpos | himp
    · exact absurd hpos hh'
    · exact ⟨h', himp⟩
  choose f hf using hstep
  have hzero : ∀ (x : Ω) (m : ℕ), P x (f^[m + 1] x) = 0 := by
    intro x m
    induction m with
    | zero => simpa using hf x
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hne : P x (f^[m + 1] x) * P (f^[m + 1] x) (f (f^[m + 1] x)) ≠ .wildcard := by
        rw [ih, hf, WildcardMagnitude.zero_mul_zero]
        exact WildcardMagnitude.zero_ne_wildcard
      rw [P.eq_mul_of_ne_wildcard hne, ih, hf, WildcardMagnitude.zero_mul_zero]
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hlt : Fintype.card Ω < Fintype.card (Fin (Fintype.card Ω + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card Ω + 1) ↦
    f^[k.1] x₀) hlt
  have hcontra : ∀ {i j : ℕ}, i < j → f^[i] x₀ = f^[j] x₀ → False := by
    intro i j hij heq'
    set m : ℕ := j - i - 1
    have hj : j = i + (m + 1) := by omega
    have h0 : P (f^[i] x₀) (f^[j] x₀) = 0 := by
      rw [hj, add_comm, Function.iterate_add_apply]
      exact hzero (f^[i] x₀) m
    rw [heq', P.apply_self] at h0
    exact WildcardMagnitude.one_ne_zero h0
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
  · exact hcontra hlt' heq
  · exact hcontra hgt' heq.symm

/-- `P₁` is matched by `P₂` if `P₁ h₁ h₂ :≅ P₂ h₁ h₂` for all outcomes `h₁, h₂ : Ω`. -/
def MatchedBy (P₁ P₂ : RelProbFun Ω) : Prop :=
  ∀ h₁ h₂ : Ω, P₁ h₁ h₂ :≅ P₂ h₁ h₂

/-- Unfolding formula for `RelProbFun.MatchedBy`. -/
theorem matchedBy_def (P₁ P₂ : RelProbFun Ω) :
    P₁.MatchedBy P₂ = (∀ h₁ h₂ : Ω, P₁ h₁ h₂ :≅ P₂ h₁ h₂) := rfl

/-- Characterization of `RelProbFun.MatchedBy`. -/
@[simp, grind =] theorem matchedBy_iff (P₁ P₂ : RelProbFun Ω) :
    P₁.MatchedBy P₂ ↔ ∀ h₁ h₂ : Ω, P₁ h₁ h₂ :≅ P₂ h₁ h₂ := Iff.rfl

/-- `MatchedBy` is reflexive. -/
theorem matchedBy_refl (P : RelProbFun Ω) : P.MatchedBy P :=
  fun _ _ ↦ WildcardMagnitude.matchedBy_refl _

/-- `MatchedBy` is transitive. -/
theorem matchedBy_trans {P₁ P₂ P₃ : RelProbFun Ω} (h12 : P₁.MatchedBy P₂) (h23 : P₂.MatchedBy P₃) :
    P₁.MatchedBy P₃ :=
  fun h₁ h₂ ↦ WildcardMagnitude.matchedBy_trans (h12 h₁ h₂) (h23 h₁ h₂)

/-- `MatchedBy` is antisymmetric. -/
theorem matchedBy_antisymm {P₁ P₂ : RelProbFun Ω} (h12 : P₁.MatchedBy P₂) (h21 : P₂.MatchedBy P₁) :
    P₁ = P₂ := by
  ext h₁ h₂
  exact WildcardMagnitude.matchedBy_antisymm (h12 h₁ h₂) (h21 h₁ h₂)

private theorem toENNReal_lt_top_of_isAnchor {P : RelProbFun Ω} {a : Ω} (ha : P.IsAnchor a)
    (h : Ω) : (P h a).toENNReal < ⊤ := by
  have hlt : P h a < ⊤ := (isAnchor_iff_forall_lt_top P a).mp ha h
  obtain ⟨x, hx, hxt⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp hlt
  rw [hx, WildcardMagnitude.toENNReal_val]
  exact hxt

private theorem sum_toENNReal_pos [Fintype Ω] (P : RelProbFun Ω) (a : Ω) :
    0 < ∑ h' : Ω, (P h' a).toENNReal := by
  have h1 : (1 : ℝ≥0∞) ≤ ∑ h' : Ω, (P h' a).toENNReal := by
    calc (1 : ℝ≥0∞) = (P a a).toENNReal := by simp [WildcardMagnitude.toENNReal_one]
      _ ≤ ∑ h' : Ω, (P h' a).toENNReal :=
        Finset.single_le_sum (f := fun h' ↦ (P h' a).toENNReal) (fun _ _ ↦ zero_le)
          (Finset.mem_univ a)
  exact lt_of_lt_of_le zero_lt_one h1

private theorem sum_toENNReal_lt_top_of_isAnchor [Fintype Ω] {P : RelProbFun Ω} {a : Ω}
    (ha : P.IsAnchor a) : ∑ h' : Ω, (P h' a).toENNReal < ⊤ :=
  ENNReal.sum_lt_top.mpr fun h' _ ↦ toENNReal_lt_top_of_isAnchor ha h'

/-- The absolute probability distribution associated to an anchor `a` of an RPF `P` on a finite
outcome space `Ω`, given by `Q h = (P h a).toENNReal / ∑ h', (P h' a).toENNReal`. -/
noncomputable def anchorToPMF [Fintype Ω] (P : RelProbFun Ω) {a : Ω} (ha : P.IsAnchor a) :
    PMF Ω :=
  PMF.ofFintype (fun h ↦ (P h a).toENNReal / ∑ h' : Ω, (P h' a).toENNReal) (by
    set S : ℝ≥0∞ := ∑ h' : Ω, (P h' a).toENNReal
    have hS0 : S ≠ 0 := (sum_toENNReal_pos P a).ne'
    have hSt : S ≠ ⊤ := (sum_toENNReal_lt_top_of_isAnchor ha).ne
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact ENNReal.mul_inv_cancel hS0 hSt)

/-- Pointwise evaluation formula for `RelProbFun.anchorToPMF`. -/
@[simp] theorem anchorToPMF_apply [Fintype Ω] (P : RelProbFun Ω) {a : Ω} (ha : P.IsAnchor a)
    (h : Ω) : P.anchorToPMF ha h = (P h a).toENNReal / ∑ h' : Ω, (P h' a).toENNReal := rfl

/-- `P.anchorToPMF ha h > 0` if and only if `P.Possible h a`. -/
theorem anchorToPMF_pos_iff [Fintype Ω] (P : RelProbFun Ω) {a : Ω} (ha : P.IsAnchor a)
    (h : Ω) : 0 < P.anchorToPMF ha h ↔ P.Possible h a := by
  have hlt : P h a < ⊤ := (isAnchor_iff_forall_lt_top P a).mp ha h
  obtain ⟨x, hx, _⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp hlt
  have hSt : ∑ h' : Ω, (P h' a).toENNReal < ⊤ := sum_toENNReal_lt_top_of_isAnchor ha
  rw [anchorToPMF_apply, hx, WildcardMagnitude.toENNReal_val, ENNReal.div_pos_iff,
    possible_iff, hx, WildcardMagnitude.zero_lt_val]
  constructor
  · rintro ⟨hx0, _⟩; exact hx0.bot_lt
  · intro hx0; exact ⟨hx0.ne', hSt.ne⟩

/-- Every anchored RPF on a finite outcome space is matched by the RPF derived from
`P.anchorToPMF ha`. -/
theorem matchedBy_ofPMF_anchorToPMF [Fintype Ω] (P : RelProbFun Ω) {a : Ω} (ha : P.IsAnchor a) :
    P.MatchedBy (RelProbFun.ofPMF (P.anchorToPMF ha)) := by
  intro h₁ h₂
  by_cases heq : h₁ = h₂
  · subst heq; rw [P.apply_self, RelProbFun.ofPMF_apply_self]
  · rw [RelProbFun.ofPMF_apply_of_ne _ heq]
    set S : ℝ≥0∞ := ∑ h' : Ω, (P h' a).toENNReal
    have hS0 : S ≠ 0 := (sum_toENNReal_pos P a).ne'
    have hSt : S ≠ ⊤ := (sum_toENNReal_lt_top_of_isAnchor ha).ne
    have hval : ∀ h : Ω, WildcardMagnitude.val (P.anchorToPMF ha h) = P h a / .val S := by
      intro h
      have hne : P h a ≠ .wildcard :=
        WildcardMagnitude.ne_wildcard_of_lt_top ((isAnchor_iff_forall_lt_top P a).mp ha h)
      have hdiv : WildcardMagnitude.val ((P h a).toENNReal / S) =
          .val (P h a).toENNReal / .val S := by
        rw [WildcardMagnitude.div_val, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
          rintro (⟨_, hs⟩ | ⟨_, hs⟩) <;> exact absurd hs (by assumption)))]
      rw [anchorToPMF_apply, hdiv, WildcardMagnitude.val_toENNReal_of_ne_wildcard hne]
    have hSinv_pos : (0 : WildcardMagnitude) < (WildcardMagnitude.val S)⁻¹ := by
      rw [WildcardMagnitude.inv_pos_iff, WildcardMagnitude.val_lt_top]
      exact Ne.lt_top hSt
    have hSinv_lt : (WildcardMagnitude.val S)⁻¹ < ⊤ := by
      rw [WildcardMagnitude.inv_lt_top_iff, WildcardMagnitude.zero_lt_val]
      exact hS0.bot_lt
    rw [hval h₁, hval h₂, WildcardMagnitude.div_eq_mul_inv (P h₁ a),
      WildcardMagnitude.div_eq_mul_inv (P h₂ a),
      WildcardMagnitude.mul_div_mul_cancel_of_pos_of_lt_top _ _ hSinv_pos hSinv_lt,
      WildcardMagnitude.div_eq_mul_inv, P.inv_apply h₂ a]
    exact P.apply_comp h₁ a h₂

end PossibilityAndAnchors

section MutualPossibility

variable {Ω : Type*}

/-! ### Mutual Possibility -/

/-- Outcomes `h₁` and `h₂` are mutually possible under `P` if `0 < P h₁ h₂` and `P h₁ h₂ < ⊤`. -/
def MutuallyPossible (P : RelProbFun Ω) (h₁ h₂ : Ω) : Prop :=
  0 < P h₁ h₂ ∧ P h₁ h₂ < ⊤

/-- Unfolding formula for `RelProbFun.MutuallyPossible`. -/
theorem mutuallyPossible_def (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.MutuallyPossible h₁ h₂ = (0 < P h₁ h₂ ∧ P h₁ h₂ < ⊤) := rfl

/-- Characterization of `RelProbFun.MutuallyPossible`. -/
@[simp, grind =] theorem mutuallyPossible_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.MutuallyPossible h₁ h₂ ↔ 0 < P h₁ h₂ ∧ P h₁ h₂ < ⊤ := Iff.rfl

/-- `h₁` and `h₂` are mutually possible if and only if each is possible with respect to the
other. -/
theorem mutuallyPossible_iff_possible_and_possible (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.MutuallyPossible h₁ h₂ ↔ P.Possible h₁ h₂ ∧ P.Possible h₂ h₁ := by
  rw [mutuallyPossible_iff, possible_iff, P.possible_iff_inv_lt_top h₂ h₁]

/-- Every outcome is mutually possible with itself. -/
theorem mutuallyPossible_self (P : RelProbFun Ω) (h : Ω) : P.MutuallyPossible h h := by
  rw [mutuallyPossible_iff_possible_and_possible]
  exact ⟨P.possible_self h, P.possible_self h⟩

/-- Mutual possibility is symmetric. -/
theorem mutuallyPossible_symm {P : RelProbFun Ω} {h₁ h₂ : Ω} (h : P.MutuallyPossible h₁ h₂) :
    P.MutuallyPossible h₂ h₁ := by
  rw [mutuallyPossible_iff_possible_and_possible] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Mutual possibility is transitive. -/
theorem mutuallyPossible_trans {P : RelProbFun Ω} {h₁ h₂ h₃ : Ω}
    (h12 : P.MutuallyPossible h₁ h₂) (h23 : P.MutuallyPossible h₂ h₃) :
    P.MutuallyPossible h₁ h₃ := by
  rw [mutuallyPossible_iff_possible_and_possible] at h12 h23 ⊢
  exact ⟨P.possible_trans h12.1 h23.1, P.possible_trans h23.2 h12.2⟩

/-- Mutual possibility is an equivalence relation on `Ω`. -/
theorem equivalence_mutuallyPossible (P : RelProbFun Ω) : Equivalence P.MutuallyPossible where
  refl := P.mutuallyPossible_self
  symm := P.mutuallyPossible_symm
  trans := P.mutuallyPossible_trans

/-- Setoid of mutually possible outcomes induced by `P`. -/
def mutuallyPossibleSetoid (P : RelProbFun Ω) : Setoid Ω where
  r := P.MutuallyPossible
  iseqv := P.equivalence_mutuallyPossible

/-- Relation evaluation lemma for `mutuallyPossibleSetoid`. -/
@[simp] theorem mutuallyPossibleSetoid_r (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.mutuallyPossibleSetoid.r h₁ h₂ ↔ P.MutuallyPossible h₁ h₂ := Iff.rfl

/-- An RPF `P` is totally mutually possible if all pairs of outcomes are mutually possible. -/
def TotallyMutuallyPossible (P : RelProbFun Ω) : Prop :=
  ∀ h₁ h₂ : Ω, P.MutuallyPossible h₁ h₂

/-- Unfolding formula for `RelProbFun.TotallyMutuallyPossible`. -/
theorem totallyMutuallyPossible_def (P : RelProbFun Ω) :
    P.TotallyMutuallyPossible = (∀ h₁ h₂ : Ω, P.MutuallyPossible h₁ h₂) := rfl

/-- Characterization of `RelProbFun.TotallyMutuallyPossible`. -/
@[simp, grind =] theorem totallyMutuallyPossible_iff (P : RelProbFun Ω) :
    P.TotallyMutuallyPossible ↔ ∀ h₁ h₂ : Ω, 0 < P h₁ h₂ ∧ P h₁ h₂ < ⊤ := Iff.rfl

/-- An RPF is totally mutually possible if and only if every outcome is an anchor. -/
theorem totallyMutuallyPossible_iff_forall_isAnchor (P : RelProbFun Ω) :
    P.TotallyMutuallyPossible ↔ ∀ h : Ω, P.IsAnchor h := by
  constructor
  · intro hP h₁ h₂
    exact ((P.mutuallyPossible_iff_possible_and_possible h₁ h₂).mp (hP h₁ h₂)).1
  · intro hP h₁ h₂
    exact (P.mutuallyPossible_iff_possible_and_possible h₁ h₂).mpr ⟨hP h₁ h₂, hP h₂ h₁⟩

/-- A finite totally mutually possible RPF equals `RelProbFun.ofPMF (P.anchorToPMF _)` for any
chosen outcome `a`. -/
theorem eq_ofPMF_anchorToPMF_of_totallyMutuallyPossible [Fintype Ω] {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) (a : Ω) :
    P = RelProbFun.ofPMF
      (P.anchorToPMF ((totallyMutuallyPossible_iff_forall_isAnchor P).mp hP a)) := by
  have ha : P.IsAnchor a := (totallyMutuallyPossible_iff_forall_isAnchor P).mp hP a
  set Q : PMF Ω := P.anchorToPMF ha
  have hmatch := P.matchedBy_ofPMF_anchorToPMF ha
  ext h₁ h₂
  apply WildcardMagnitude.eq_of_matchedBy_of_ne_wildcard (hmatch h₁ h₂)
  by_cases heq : h₁ = h₂
  · subst heq; rw [RelProbFun.ofPMF_apply_self]; exact WildcardMagnitude.one_ne_wildcard
  · rw [ne_eq, RelProbFun.ofPMF_apply_of_ne Q heq, WildcardMagnitude.div_eq_wildcard_iff]
    have hqpos : ∀ h : Ω, Q h ≠ 0 := fun h ↦
      ((P.anchorToPMF_pos_iff ha h).mpr ((hP h a).1)).ne'
    rintro (h | h | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact WildcardMagnitude.val_ne_wildcard (Q h₁) h
    · exact WildcardMagnitude.val_ne_wildcard (Q h₂) h
    · rw [WildcardMagnitude.val_eq_zero] at h1; exact hqpos h₁ h1
    · rw [WildcardMagnitude.val_eq_top] at h1; exact Q.apply_ne_top h₁ h1

/-- For any finite totally mutually possible RPF, the anchor-induced PMF satisfies the
anchor-independent formula $Q(h) = \left(\sum_{h' \in \Omega} P(h', h)\right)^{-1}$. -/
theorem anchorToPMF_eq_inv_sum_of_totallyMutuallyPossible [Fintype Ω] {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) (a h : Ω) :
    P.anchorToPMF ((totallyMutuallyPossible_iff_forall_isAnchor P).mp hP a) h =
      (∑ h' : Ω, (P h' h).toENNReal)⁻¹ := by
  have ha : P.IsAnchor a := (totallyMutuallyPossible_iff_forall_isAnchor P).mp hP a
  set Q : PMF Ω := P.anchorToPMF ha
  have hPeq : P = RelProbFun.ofPMF Q := eq_ofPMF_anchorToPMF_of_totallyMutuallyPossible hP a
  have hqpos : Q h ≠ 0 := ((P.anchorToPMF_pos_iff ha h).mpr ((hP h a).1)).ne'
  have hterm : ∀ h' : Ω, (P h' h).toENNReal = Q h' / Q h := by
    intro h'
    rw [hPeq, RelProbFun.ofPMF_apply_eq_val_div Q (Or.inr hqpos), WildcardMagnitude.toENNReal_val]
  calc Q h = (Q h)⁻¹⁻¹ := (inv_inv (Q h)).symm
    _ = ((1 : ℝ≥0∞) / Q h)⁻¹ := by rw [one_div]
    _ = ((∑ h' : Ω, Q h') / Q h)⁻¹ := by
      congr 2; exact (pmfEventProb_univ Q).symm
    _ = (∑ h' : Ω, Q h' / Q h)⁻¹ := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ = (∑ h' : Ω, (P h' h).toENNReal)⁻¹ := by
      congr 1; exact Finset.sum_congr rfl fun h' _ ↦ (hterm h').symm

/-- Every nonempty finite totally mutually possible RPF equals `RelProbFun.ofPMF Q` for the
canonical PMF `Q h = (∑ h', (P h' h).toENNReal)⁻¹`. -/
theorem exists_pmf_eq_of_totallyMutuallyPossible [Fintype Ω] [Nonempty Ω] {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) :
    ∃ Q : PMF Ω, P = RelProbFun.ofPMF Q ∧ ∀ h, Q h = (∑ h', (P h' h).toENNReal)⁻¹ := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  exact ⟨P.anchorToPMF ((totallyMutuallyPossible_iff_forall_isAnchor P).mp hP a),
    eq_ofPMF_anchorToPMF_of_totallyMutuallyPossible hP a,
    fun h ↦ anchorToPMF_eq_inv_sum_of_totallyMutuallyPossible hP a h⟩

end MutualPossibility

section PossibilityClasses

variable {Ω : Type*}

/-! ### Possibility Preorder and Possibility Classes -/

/-- The possibility preorder on `Ω` induced by `P`, where `h₁ ≤ h₂` means `P.Possible h₂ h₁`.
In this orientation, anchors are maximal elements. -/
@[instance_reducible]
def possiblePreorder (P : RelProbFun Ω) : Preorder Ω where
  le h₁ h₂ := P.Possible h₂ h₁
  le_refl h := P.possible_self h
  le_trans _ _ _ h12 h23 := P.possible_trans h23 h12

/-- Unfolding formula for `≤` under `RelProbFun.possiblePreorder`. -/
theorem possiblePreorder_le_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.possiblePreorder.le h₁ h₂ ↔ P.Possible h₂ h₁ := Iff.rfl

/-- Strict inequality under `RelProbFun.possiblePreorder` holds iff `P h₁ h₂ = 0`. -/
theorem possiblePreorder_lt_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.possiblePreorder.lt h₁ h₂ ↔ P h₁ h₂ = 0 := by
  rw [P.possiblePreorder.lt_iff_le_not_ge]
  change (P.Possible h₂ h₁ ∧ ¬ P.Possible h₁ h₂) ↔ P h₁ h₂ = 0
  constructor
  · rintro ⟨h21, hn12⟩
    have hlt : P h₁ h₂ < ⊤ := (P.possible_iff_inv_lt_top h₂ h₁).mp h21
    obtain ⟨x, hx, _⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp hlt
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using hx
    · exfalso; apply hn12; rw [possible_iff, hx, WildcardMagnitude.zero_lt_val]; exact hx0.bot_lt
  · intro h0
    refine ⟨?_, fun h12 ↦ P.not_possible_of_impossible h0 h12⟩
    rw [possible_iff, (P.eq_zero_iff_symm_eq_top h₁ h₂).mp h0,
      ← WildcardMagnitude.val_top, WildcardMagnitude.zero_lt_val]
    exact ENNReal.zero_lt_top

/-- An outcome `a` is an anchor iff it is maximal in `P.possiblePreorder`. -/
theorem isAnchor_iff_forall_le_possiblePreorder (P : RelProbFun Ω) (a : Ω) :
    P.IsAnchor a ↔ ∀ h : Ω, P.possiblePreorder.le h a := Iff.rfl

/-- Equivalence classes of mutually possible outcomes under `P`. -/
def PossibilityClass (P : RelProbFun Ω) : Type _ :=
  Quotient P.mutuallyPossibleSetoid

namespace PossibilityClass

/-- Canonical quotient map from `Ω` to `P.PossibilityClass`. -/
def mk (P : RelProbFun Ω) (h : Ω) : P.PossibilityClass :=
  Quotient.mk P.mutuallyPossibleSetoid h

/-- Induction principle on `P.PossibilityClass`. -/
theorem ind {P : RelProbFun Ω} {motive : P.PossibilityClass → Prop}
    (h : ∀ x : Ω, motive (mk P x)) (c : P.PossibilityClass) : motive c :=
  Quotient.ind h c

/-- Soundness for `PossibilityClass.mk`. -/
theorem sound {P : RelProbFun Ω} {h₁ h₂ : Ω} (h : P.MutuallyPossible h₁ h₂) :
    mk P h₁ = mk P h₂ :=
  Quotient.sound h

/-- Equality of possibility classes holds iff their representatives are mutually possible. -/
@[simp] theorem mk_eq_mk_iff {P : RelProbFun Ω} (h₁ h₂ : Ω) :
    mk P h₁ = mk P h₂ ↔ P.MutuallyPossible h₁ h₂ :=
  Quotient.eq

/-- Partial order on `P.PossibilityClass` where `⟦h₁⟧ ≤ ⟦h₂⟧` means `P.Possible h₂ h₁`. -/
instance instPartialOrderPossibilityClass (P : RelProbFun Ω) : PartialOrder P.PossibilityClass where
  le := Quotient.lift₂ (fun h₁ h₂ ↦ P.Possible h₂ h₁) (fun h₁ h₂ h₁' h₂' h1 h2 ↦ by
    have h1p := (P.mutuallyPossible_iff_possible_and_possible h₁ h₁').mp h1
    have h2p := (P.mutuallyPossible_iff_possible_and_possible h₂ h₂').mp h2
    exact propext ⟨fun h ↦ P.possible_trans h2p.2 (P.possible_trans h h1p.1),
      fun h ↦ P.possible_trans h2p.1 (P.possible_trans h h1p.2)⟩)
  le_refl c := Quotient.inductionOn c fun h ↦ P.possible_self h
  le_trans c₁ c₂ c₃ := Quotient.inductionOn₃ c₁ c₂ c₃ fun _ _ _ h12 h23 ↦
    P.possible_trans h23 h12
  le_antisymm c₁ c₂ := Quotient.inductionOn₂ c₁ c₂ fun h₁ h₂ h12 h21 ↦
    Quotient.sound ((P.mutuallyPossible_iff_possible_and_possible h₁ h₂).mpr ⟨h21, h12⟩)

/-- Characterization of `≤` on `PossibilityClass.mk`. -/
theorem mk_le_mk_iff {P : RelProbFun Ω} (h₁ h₂ : Ω) :
    mk P h₁ ≤ mk P h₂ ↔ P.Possible h₂ h₁ := Iff.rfl

/-- Characterization of `<` on `PossibilityClass.mk`. -/
theorem mk_lt_mk_iff {P : RelProbFun Ω} (h₁ h₂ : Ω) :
    mk P h₁ < mk P h₂ ↔ P h₁ h₂ = 0 := by
  rw [lt_iff_le_not_ge, mk_le_mk_iff, mk_le_mk_iff]
  exact P.possiblePreorder_lt_iff h₁ h₂

/-- An outcome `a` is an anchor iff its possibility class `mk P a` is top in
`P.PossibilityClass`. -/
theorem isAnchor_iff_forall_le {P : RelProbFun Ω} (a : Ω) :
    P.IsAnchor a ↔ ∀ c : P.PossibilityClass, c ≤ mk P a := by
  constructor
  · intro ha c
    induction c using ind with
    | h x => exact ha x
  · intro hc x
    exact hc (mk P x)

end PossibilityClass

/-- When `P` is totally comparable, `P.PossibilityClass` carries a linear order extending
`instPartialOrderPossibilityClass P`. -/
@[instance_reducible]
noncomputable def linearOrderPossibilityClass {P : RelProbFun Ω} (hP : P.TotallyComparable) :
    LinearOrder P.PossibilityClass :=
  { PossibilityClass.instPartialOrderPossibilityClass P with
    le_total := fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun h₁ h₂ ↦ by
      rcases P.possible_or_impossible_of_comparable (hP h₁ h₂) with hpos | himp
      · exact Or.inr hpos
      · refine Or.inl ?_
        change P.Possible h₂ h₁
        rw [possible_iff, (P.eq_zero_iff_symm_eq_top h₁ h₂).mp himp,
          ← WildcardMagnitude.val_top, WildcardMagnitude.zero_lt_val]
        exact ENNReal.zero_lt_top
    toDecidableLE := Classical.decRel _ }

private theorem eq_zero_of_mutuallyPossible_endpoints {P : RelProbFun Ω} {h₁ h₁' h₂ h₂' : Ω}
    (h1 : P.MutuallyPossible h₁ h₁') (h2 : P.MutuallyPossible h₂ h₂') (hz : P h₁ h₂ = 0) :
    P h₁' h₂' = 0 := by
  obtain ⟨a, ha, ha0, _⟩ := (WildcardMagnitude.pos_and_lt_top_iff _).mp h1
  obtain ⟨b, hb, _, hbt⟩ := (WildcardMagnitude.pos_and_lt_top_iff _).mp h2
  have h12' : P h₁ h₂' = 0 := by
    have hmul : P h₁ h₂ * P h₂ h₂' = 0 := by
      rw [hz, hb, ← WildcardMagnitude.val_zero,
        WildcardMagnitude.val_mul_val_of_ne_top ENNReal.zero_ne_top hbt.ne, zero_mul]
    exact (P.eq_mul_of_ne_wildcard (hmul ▸ WildcardMagnitude.zero_ne_wildcard)).trans hmul
  have ha' : P h₁' h₁ = .val a⁻¹ := by rw [P.apply_inv h₁' h₁, ha, WildcardMagnitude.inv_val]
  have hmul' : P h₁' h₁ * P h₁ h₂' = 0 := by
    rw [ha', h12', ← WildcardMagnitude.val_zero,
      WildcardMagnitude.val_mul_val_of_ne_top (ENNReal.inv_ne_top.mpr ha0.ne') ENNReal.zero_ne_top,
      mul_zero]
  exact (P.eq_mul_of_ne_wildcard (hmul' ▸ WildcardMagnitude.zero_ne_wildcard)).trans hmul'

private theorem eq_top_of_mutuallyPossible_endpoints {P : RelProbFun Ω} {h₁ h₁' h₂ h₂' : Ω}
    (h1 : P.MutuallyPossible h₁ h₁') (h2 : P.MutuallyPossible h₂ h₂') (ht : P h₁ h₂ = ⊤) :
    P h₁' h₂' = ⊤ := by
  have hinv : P h₂ h₁ = 0 := (P.eq_top_iff_symm_eq_zero h₁ h₂).mp ht
  exact (P.eq_top_iff_symm_eq_zero h₁' h₂').mpr
    (eq_zero_of_mutuallyPossible_endpoints h2 h1 hinv)

/-- For two outcomes `h₁, h₂` not in the same possibility class, the relative probability
`P h₁' h₂'` is constant across all pairs `(h₁', h₂')` from their respective possibility classes and
lies in `{0, ⊤, .wildcard}`. -/
theorem eq_on_possibilityClass {P : RelProbFun Ω} {h₁ h₁' h₂ h₂' : Ω}
    (hne : ¬ P.MutuallyPossible h₁ h₂) (h1 : P.MutuallyPossible h₁ h₁')
    (h2 : P.MutuallyPossible h₂ h₂') :
    P h₁' h₂' = P h₁ h₂ ∧ (P h₁ h₂ = 0 ∨ P h₁ h₂ = ⊤ ∨ P h₁ h₂ = .wildcard) := by
  have hval : P h₁ h₂ = 0 ∨ P h₁ h₂ = ⊤ ∨ P h₁ h₂ = .wildcard := by
    rcases WildcardMagnitude.eq_val_or_eq_wildcard (P h₁ h₂) with ⟨x, hx⟩ | hwc
    · rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inl (by simpa using hx)
      · rcases eq_or_ne x ⊤ with rfl | hxt
        · exact Or.inr (Or.inl (by simpa using hx))
        · exfalso; apply hne
          rw [mutuallyPossible_iff, hx, WildcardMagnitude.zero_lt_val, WildcardMagnitude.val_lt_top]
          exact ⟨hx0.bot_lt, hxt.lt_top⟩
    · exact Or.inr (Or.inr hwc)
  refine ⟨?_, hval⟩
  rcases hval with hz | ht | hwc
  · exact (eq_zero_of_mutuallyPossible_endpoints h1 h2 hz).trans hz.symm
  · exact (eq_top_of_mutuallyPossible_endpoints h1 h2 ht).trans ht.symm
  · rw [hwc]
    by_contra hne'
    have hne'' : ¬ P.MutuallyPossible h₁' h₂' := fun h12' ↦
      hne (P.mutuallyPossible_trans h1 (P.mutuallyPossible_trans h12' (P.mutuallyPossible_symm h2)))
    rcases WildcardMagnitude.eq_val_or_eq_wildcard (P h₁' h₂') with ⟨x, hx⟩ | hwc'
    · rcases eq_or_ne x 0 with rfl | hx0
      · have h0 : P h₁ h₂ = 0 := eq_zero_of_mutuallyPossible_endpoints
          (P.mutuallyPossible_symm h1) (P.mutuallyPossible_symm h2) (by simpa using hx)
        exact WildcardMagnitude.zero_ne_wildcard (h0.symm.trans hwc)
      · rcases eq_or_ne x ⊤ with rfl | hxt
        · have ht : P h₁ h₂ = ⊤ := eq_top_of_mutuallyPossible_endpoints
            (P.mutuallyPossible_symm h1) (P.mutuallyPossible_symm h2) (by simpa using hx)
          exact WildcardMagnitude.top_ne_wildcard (ht.symm.trans hwc)
        · apply hne''
          rw [mutuallyPossible_iff, hx, WildcardMagnitude.zero_lt_val, WildcardMagnitude.val_lt_top]
          exact ⟨hx0.bot_lt, hxt.lt_top⟩
    · exact hne' hwc'

end PossibilityClasses

section Flowchart

variable {Ω : Type*}

/-! ### Subtype Relationships from the Flowchart (`fig:flow_chart`) -/

/-- Every totally mutually possible RPF is totally comparable. -/
theorem totallyMutuallyPossible_totallyComparable {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) : P.TotallyComparable :=
  fun h₁ h₂ ↦ WildcardMagnitude.ne_wildcard_of_pos (hP h₁ h₂).1

/-- Every nonempty totally mutually possible RPF is anchored. -/
theorem totallyMutuallyPossible_anchored [Nonempty Ω] {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) : P.Anchored :=
  let ⟨a⟩ := ‹Nonempty Ω›
  ⟨a, (totallyMutuallyPossible_iff_forall_isAnchor P).mp hP a⟩

/-- The uniform RPF on any outcome type is totally mutually possible. -/
theorem totallyMutuallyPossible_uniform (Ω : Type*) :
    (RelProbFun.uniform Ω).TotallyMutuallyPossible := by
  intro h₁ h₂
  rw [mutuallyPossible_iff, uniform_apply, ← WildcardMagnitude.val_one,
    WildcardMagnitude.zero_lt_val, WildcardMagnitude.val_lt_top]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

/-- The unit RPF on any `Unique` outcome type is totally mutually possible. -/
theorem totallyMutuallyPossible_unit (Ω : Type*) [Unique Ω] :
    (RelProbFun.unit Ω).TotallyMutuallyPossible := by
  rw [unit_eq_uniform]
  exact totallyMutuallyPossible_uniform Ω

private theorem val_zpow_ne_wildcard (a : ℝ≥0∞) (k : ℤ) :
    (WildcardMagnitude.val a) ^ k ≠ .wildcard := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, WildcardMagnitude.zpow_natCast, WildcardMagnitude.pow_val]
    exact WildcardMagnitude.val_ne_wildcard _
  | negSucc n =>
    rw [_root_.zpow_negSucc, WildcardMagnitude.pow_val, WildcardMagnitude.inv_val]
    exact WildcardMagnitude.val_ne_wildcard _

private theorem ennreal_zpow_pos_lt_top {a : ℝ≥0∞} (ha0 : 0 < a) (hat : a < ⊤) (k : ℤ) :
    0 < a ^ k ∧ a ^ k < ⊤ := by
  lift a to ℝ≥0 using hat.ne
  have ha_ne : a ≠ 0 := (ENNReal.coe_pos.1 ha0).ne'
  rw [← ENNReal.coe_zpow ha_ne]
  exact ⟨ENNReal.coe_pos.mpr (zpow_pos (ENNReal.coe_pos.1 ha0) k), ENNReal.coe_lt_top⟩

/-- The finite geometric RPF with `0 < r < ⊤` is totally mutually possible. -/
theorem totallyMutuallyPossible_finiteGeometric (K : ℕ) {r : ℝ≥0∞} (hr0 : 0 < r) (hrt : r < ⊤) :
    (RelProbFun.finiteGeometric K r).TotallyMutuallyPossible := by
  intro i j
  rw [mutuallyPossible_iff, finiteGeometric_apply, WildcardMagnitude.zpow_val hr0 hrt,
    WildcardMagnitude.zero_lt_val, WildcardMagnitude.val_lt_top]
  exact ennreal_zpow_pos_lt_top hr0 hrt _

/-- The finite geometric RPF is totally comparable for every `r : ℝ≥0∞` (including `0` and `⊤`). -/
theorem totallyComparable_finiteGeometric (K : ℕ) (r : ℝ≥0∞) :
    (RelProbFun.finiteGeometric K r).TotallyComparable := by
  intro i j
  rw [comparable_iff, finiteGeometric_apply]
  exact val_zpow_ne_wildcard r _

/-- The binomial RPF with `0 < (p : ℝ) < 1` is totally mutually possible. -/
theorem totallyMutuallyPossible_binomial (n : ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    (RelProbFun.binomial n p).TotallyMutuallyPossible := by
  intro h₁ h₂
  have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_pos.mpr hp0
  have h1p_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - (p : ℝ)) :=
    ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)
  have hr0 : 0 < ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ)) :=
    ENNReal.div_pos hp_pos.ne' ENNReal.ofReal_ne_top
  have hrt : ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ)) < ⊤ :=
    ENNReal.div_lt_top ENNReal.ofReal_ne_top h1p_pos.ne'
  have hw1_pos : (0 : WildcardMagnitude) <
      .val ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞) :=
    WildcardMagnitude.zero_lt_val.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
  have hw1_lt : WildcardMagnitude.val ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞) <
      ⊤ :=
    WildcardMagnitude.val_lt_top.mpr (ENNReal.natCast_lt_top _)
  have hw2_pos : (0 : WildcardMagnitude) <
      .val ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) :=
    WildcardMagnitude.zero_lt_val.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
  have hw2_lt : WildcardMagnitude.val ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) <
      ⊤ :=
    WildcardMagnitude.val_lt_top.mpr (ENNReal.natCast_lt_top _)
  have hpow := ennreal_zpow_pos_lt_top hr0 hrt ((h₁ : ℤ) - (h₂ : ℤ))
  rw [mutuallyPossible_iff, binomial_apply, WildcardMagnitude.zpow_val hr0 hrt]
  refine ⟨WildcardMagnitude.mul_pos_of_pos
      (WildcardMagnitude.div_pos_of_pos_of_lt_top hw2_pos hw1_lt)
      (WildcardMagnitude.zero_lt_val.mpr hpow.1),
    WildcardMagnitude.mul_lt_top_of_lt_top
      (WildcardMagnitude.div_lt_top_of_lt_top_of_pos hw2_lt hw1_pos)
      (WildcardMagnitude.val_lt_top.mpr hpow.2)⟩

/-- The binomial RPF is totally comparable for every `p : unitInterval` (including `p = 0` and
`p = 1`). -/
theorem totallyComparable_binomial (n : ℕ) (p : unitInterval) :
    (RelProbFun.binomial n p).TotallyComparable := by
  intro h₁ h₂
  rw [comparable_iff, binomial_apply]
  have hw1_pos : (0 : ℝ≥0∞) < ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hw2_pos : (0 : ℝ≥0∞) < ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hw1_lt : ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞) < ⊤ :=
    ENNReal.natCast_lt_top _
  have hw2_lt : ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) < ⊤ :=
    ENNReal.natCast_lt_top _
  have hdiv : WildcardMagnitude.val ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) /
      WildcardMagnitude.val ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞) =
      .val (((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) /
        ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞)) := by
    rw [WildcardMagnitude.div_val, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
      rintro (⟨_, h0⟩ | ⟨ht, _⟩)
      · exact hw1_pos.ne' h0
      · exact hw2_lt.ne ht))]
  obtain ⟨y, hy⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val _).mp
    (val_zpow_ne_wildcard (ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ)))
      ((h₁ : ℤ) - (h₂ : ℤ)))
  rw [hdiv, hy, WildcardMagnitude.val_mul_val_of_pos_of_ne_top
    (ENNReal.div_pos hw2_pos.ne' hw1_lt.ne) (ENNReal.div_lt_top hw2_lt.ne hw1_pos.ne').ne]
  exact WildcardMagnitude.val_ne_wildcard _

/-- On any nontrivial outcome space, `RelProbFun.indeterminate Ω` is not anchored. -/
theorem not_anchored_indeterminate (Ω : Type*) [Nontrivial Ω] :
    ¬ (RelProbFun.indeterminate Ω).Anchored := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := exists_ne a
  have hpos : 0 < RelProbFun.indeterminate Ω a b := ha b
  rw [RelProbFun.indeterminate_apply_of_ne Ω hb.symm] at hpos
  exact WildcardMagnitude.not_lt_wildcard 0 hpos

/-- For $K = 2$, the limit finite geometric RPF with ratio $r = 0$ coincides with the facet
categorical distribution `RelProbFun.ofPMF (PMF.pure 0)`. -/
theorem finiteGeometric_two_zero_eq_ofPMF_pure :
    RelProbFun.finiteGeometric 2 0 = RelProbFun.ofPMF (PMF.pure (0 : Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · rw [finiteGeometric_apply, ofPMF_apply_of_ne _ (by decide)]
    change (WildcardMagnitude.val 0) ^ (-(1 : ℤ)) =
      WildcardMagnitude.val (PMF.pure (0 : Fin 2) 0) /
        WildcardMagnitude.val (PMF.pure (0 : Fin 2) 1)
    rw [WildcardMagnitude.zpow_neg, WildcardMagnitude.zpow_one]
    simp [PMF.pure_apply]
  · rw [finiteGeometric_apply, ofPMF_apply_of_ne _ (by decide)]
    change (WildcardMagnitude.val 0) ^ (1 : ℤ) =
      WildcardMagnitude.val (PMF.pure (0 : Fin 2) 1) /
        WildcardMagnitude.val (PMF.pure (0 : Fin 2) 0)
    rw [WildcardMagnitude.zpow_one]
    simp [PMF.pure_apply]
  · simp

/-- For $K = 2$, the limit finite geometric RPF with ratio $r = \top$ coincides with the facet
categorical distribution `RelProbFun.ofPMF (PMF.pure 1)`. -/
theorem finiteGeometric_two_top_eq_ofPMF_pure :
    RelProbFun.finiteGeometric 2 ⊤ = RelProbFun.ofPMF (PMF.pure (1 : Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · rw [finiteGeometric_apply, ofPMF_apply_of_ne _ (by decide)]
    change (WildcardMagnitude.val ⊤) ^ (-(1 : ℤ)) =
      WildcardMagnitude.val (PMF.pure (1 : Fin 2) 0) /
        WildcardMagnitude.val (PMF.pure (1 : Fin 2) 1)
    rw [WildcardMagnitude.zpow_neg, WildcardMagnitude.zpow_one]
    simp [PMF.pure_apply]
  · rw [finiteGeometric_apply, ofPMF_apply_of_ne _ (by decide)]
    change (WildcardMagnitude.val ⊤) ^ (1 : ℤ) =
      WildcardMagnitude.val (PMF.pure (1 : Fin 2) 1) /
        WildcardMagnitude.val (PMF.pure (1 : Fin 2) 0)
    rw [WildcardMagnitude.zpow_one]
    simp [PMF.pure_apply]
  · simp

/-- For $K > 2$, the limit finite geometric RPF with ratio $r = 0$ is not derived from any
categorical distribution `PMF (Fin K)`. -/
theorem finiteGeometric_zero_not_mem_range_ofPMF {K : ℕ} (hK : 2 < K) :
    RelProbFun.finiteGeometric K 0 ∉ Set.range (RelProbFun.ofPMF (Ω := Fin K)) := by
  rintro ⟨Q, hQ⟩
  have hsub : Set.Subsingleton {h : Fin K | Q h = 0} :=
    (totallyComparable_ofPMF_iff Q).mp (hQ ▸ totallyComparable_finiteGeometric K 0)
  let i₀ : Fin K := ⟨0, by omega⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  let i₂ : Fin K := ⟨2, hK⟩
  have hz : ∀ i : Fin K, (0 : ℕ) < (i : ℕ) → Q i = 0 := by
    intro i hi
    have hne : i ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hi
    have heq : RelProbFun.ofPMF Q i i₀ = RelProbFun.finiteGeometric K 0 i i₀ := by rw [hQ]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (i : ℕ) = m + 1 := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [ofPMF_apply_of_ne Q hne, finiteGeometric_apply] at heq
    have hpow : (WildcardMagnitude.val 0) ^ ((i : ℤ) - (i₀ : ℤ)) = 0 := by
      have hexp : (i : ℤ) - (i₀ : ℤ) = ((m + 1 : ℕ) : ℤ) := by
        change ((i : ℕ) : ℤ) - (0 : ℤ) = ((m + 1 : ℕ) : ℤ); omega
      rw [hexp, WildcardMagnitude.zpow_natCast, WildcardMagnitude.pow_val, zero_pow (by omega),
        WildcardMagnitude.val_zero]
    rw [hpow] at heq
    by_contra hQi
    have hpos : (0 : WildcardMagnitude) < .val (Q i) / .val (Q i₀) :=
      WildcardMagnitude.div_pos_of_pos_of_lt_top
        (WildcardMagnitude.zero_lt_val.mpr (pos_iff_ne_zero.mpr hQi))
        (WildcardMagnitude.val_lt_top.mpr (Q.apply_lt_top i₀))
    rw [heq] at hpos
    exact lt_irrefl 0 hpos
  have h12 : i₁ = i₂ := hsub (hz i₁ (by simp [i₁])) (hz i₂ (by simp [i₂]))
  exact absurd (congrArg Fin.val h12) (by simp [i₁, i₂])

/-- For $K > 2$, the limit finite geometric RPF with ratio $r = \top$ is not derived from any
categorical distribution `PMF (Fin K)`. -/
theorem finiteGeometric_top_not_mem_range_ofPMF {K : ℕ} (hK : 2 < K) :
    RelProbFun.finiteGeometric K ⊤ ∉ Set.range (RelProbFun.ofPMF (Ω := Fin K)) := by
  rintro ⟨Q, hQ⟩
  have hsub : Set.Subsingleton {h : Fin K | Q h = 0} :=
    (totallyComparable_ofPMF_iff Q).mp (hQ ▸ totallyComparable_finiteGeometric K ⊤)
  let i₀ : Fin K := ⟨0, by omega⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  let i₂ : Fin K := ⟨2, hK⟩
  have hz : ∀ i : Fin K, (i : ℕ) < 2 → Q i = 0 := by
    intro i hi
    have hne : i ≠ i₂ := fun h ↦ by subst h; simp [i₂] at hi
    have heq : RelProbFun.ofPMF Q i i₂ = RelProbFun.finiteGeometric K ⊤ i i₂ := by rw [hQ]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 - (i : ℕ) = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hi)
    rw [ofPMF_apply_of_ne Q hne, finiteGeometric_apply] at heq
    have hpow : (WildcardMagnitude.val ⊤) ^ ((i : ℤ) - (i₂ : ℤ)) = 0 := by
      have hexp : (i : ℤ) - (i₂ : ℤ) = -((m + 1 : ℕ) : ℤ) := by
        change ((i : ℕ) : ℤ) - (2 : ℤ) = -((m + 1 : ℕ) : ℤ); omega
      rw [hexp, WildcardMagnitude.zpow_neg, WildcardMagnitude.zpow_natCast,
        WildcardMagnitude.pow_val, ENNReal.top_pow (by omega), WildcardMagnitude.val_top,
        WildcardMagnitude.inv_top]
    rw [hpow] at heq
    by_contra hQi
    have hpos : (0 : WildcardMagnitude) < .val (Q i) / .val (Q i₂) :=
      WildcardMagnitude.div_pos_of_pos_of_lt_top
        (WildcardMagnitude.zero_lt_val.mpr (pos_iff_ne_zero.mpr hQi))
        (WildcardMagnitude.val_lt_top.mpr (Q.apply_lt_top i₂))
    rw [heq] at hpos
    exact lt_irrefl 0 hpos
  have h01 : i₀ = i₁ := hsub (hz i₀ (by simp [i₀])) (hz i₁ (by simp [i₁]))
  exact absurd (congrArg Fin.val h01) (by simp [i₀, i₁])

end Flowchart

end RelProbFun

end Papers.arxiv_2212_14555
