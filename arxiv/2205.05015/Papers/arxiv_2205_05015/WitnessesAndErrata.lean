module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Goseling, Milan Lopuhaä-Zwakenberg,
   "Robust Optimization for Local Differential Privacy", arXiv:2205.05015 (v1),
   https://arxiv.org/abs/2205.05015. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05015.Model
public import Papers.arxiv_2205_05015.RobustDuality
public import Papers.arxiv_2205_05015.RobustUtility
public import Papers.arxiv_2205_05015.ConditionalProjection

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Experimental Performance Metrics, Intended-Domain Witnesses, and Counterexamples

Formalization of Section `\ref{sec:experiments}` performance metrics (`D^*` and `\varepsilon^*`)
from Goseling and Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`), together with:

1. **Performance metrics (`actualDistortion`, `effectivePrivacyLevel`)**: exact definitions of
   actual distortion `D^* = E_{(S, U) ~ P^*_{SU}}[d(U, Y)]` and effective privacy level
   `\varepsilon^* = \log \max_{y, s_1, s_2} P_{y | s_1} / P_{y | s_2}` (with `0 / 0 = 1` and
   `\varepsilon^* = \top` on positive-numerator zero-denominator pairs), proved equivalent to
   `InformationTheory.IsPureDP` and guaranteed bounded by `(D, ε)` whenever `P^* ∈ F`.
2. **Intended-domain and sharpness witnesses (`rurp_joint_witness_fin3_fin5`,
   `theorem2_zero_radius_no_min_witness`)**: explicit non-degenerate instance on `S = Fin 3`,
   `U = Fin 5`, `Y = Fin 5`, `d(u, y) = (u - y)^2`, `ε = 1 / 2`, `B = 1 / 4` (Section
   `\ref{sec:experiments}`) jointly satisfying `IsProbDist P_hat`,
   `P_star ∈ chiSqUncertaintySet P_hat B` with `P_star ≠ P_hat`, and `IsFeasibleRURP`; and a
   sharpness witness at `B = 0` showing `0 < B` in `exists_supportFun_chiSqUncertaintySet_eq`
   cannot be weakened to `0 ≤ B`.
3. **Source-clarification counterexamples (`theorem1_nonconvex_counterexample`,
   `theorem3_diag_counterexample`, `eq_robpriv2_missing_neg_exp_counterexample`,
   `lem_appint_nonconvex_counterexample`, `lem_appsum_no_slater_counterexample`)**: explicit
   counterexamples showing that Theorem `\ref{th:rc_dual}` (`main.tex` lines 238–244) and Lemma
   `\ref{lem:appint}` (`main.tex` lines 1085–1090) require convexity, Theorem `\ref{th:proj_form}`
   (`main.tex` lines 344–352) requires `s₁ ≠ s₂`, equation `\eqref{eq:robpriv2}` (`main.tex` line
   373) requires the `-e^\varepsilon` factor on the second coordinate `(P_{y \mid s_2, u})`, and
   Lemma `\ref{lem:appsum}` (`main.tex` lines 1071–1079) requires Slater's qualification.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_05015

section ExperimentalMetrics

/-- Actual expected distortion `D^* = E_{(S, U) ~ P^*_{SU}}[d(U, Y)]` under the true joint
distribution `P_star` (Section `\ref{sec:experiments}`). -/
noncomputable def actualDistortion {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    (d : U → Y → ℝ) (P_star : S × U → ℝ) (P_Y : S × U → Y → ℝ) : ℝ :=
  expectedDistortion d P_star P_Y

/-- Unfolding formula for `actualDistortion`. -/
theorem actualDistortion_def {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    (d : U → Y → ℝ) (P_star : S × U → ℝ) (P_Y : S × U → Y → ℝ) :
    actualDistortion d P_star P_Y = expectedDistortion d P_star P_Y := by rfl

/-- Pairwise conditional output ratio `P_{y | s₁} / P_{y | s₂}` under `P_star`, interpreting
`0 / 0` as `1` (Section `\ref{sec:experiments}`). -/
noncomputable def pairwisePrivacyRatio {S U Y : Type*} [Fintype U]
    (P_star : S × U → ℝ) (P_Y : S × U → Y → ℝ) (s₁ s₂ : S) (y : Y) : ℝ :=
  if inducedOutputKernel P_star P_Y s₂ y = 0 then 1
  else inducedOutputKernel P_star P_Y s₁ y / inducedOutputKernel P_star P_Y s₂ y

/-- Predicate recording whether there exist `s₁, s₂, y` with positive sensitive marginals under
`P_star` such that `P_{y | s₂} = 0` and `P_{y | s₁} > 0`, giving `\varepsilon^* = \infty`. -/
def hasZeroDenominatorLeak {S U Y : Type*} [Fintype U]
    (P_star : S × U → ℝ) (P_Y : S × U → Y → ℝ) : Prop :=
  ∃ s₁ s₂ : S, ∃ y : Y,
    0 < marginalS P_star s₁ ∧ 0 < marginalS P_star s₂ ∧
    inducedOutputKernel P_star P_Y s₂ y = 0 ∧ 0 < inducedOutputKernel P_star P_Y s₁ y

/-- Effective privacy level `\varepsilon^* = \log \max_{y, s₁, s₂} (P_{y | s₁} / P_{y | s₂})`
under the true distribution `P_star` (Section `\ref{sec:experiments}`), with `0 / 0 = 1` and
`\varepsilon^* = \top` when `hasZeroDenominatorLeak P_star P_Y` holds. -/
noncomputable def effectivePrivacyLevel {S U Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty Y]
    (P_star : S × U → ℝ) (P_Y : S × U → Y → ℝ) : EReal := by
  classical
  exact if hasZeroDenominatorLeak P_star P_Y then ⊤
  else ((Real.log (Finset.univ.sup' Finset.univ_nonempty
    fun p : (S × S) × Y ↦ pairwisePrivacyRatio P_star P_Y p.1.1 p.1.2 p.2) : ℝ) : EReal)

private lemma one_le_sup'_pairwisePrivacyRatio {S U Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty Y]
    (P_star : S × U → ℝ) (P_Y : S × U → Y → ℝ) :
    1 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun p : (S × S) × Y ↦ pairwisePrivacyRatio P_star P_Y p.1.1 p.1.2 p.2 := by
  let s₀ : S := Classical.arbitrary S
  let y₀ : Y := Classical.arbitrary Y
  have hdiag : pairwisePrivacyRatio P_star P_Y s₀ s₀ y₀ = 1 := by
    dsimp [pairwisePrivacyRatio]
    split_ifs with h0
    · rfl
    · exact div_self h0
  calc
    (1 : ℝ) = pairwisePrivacyRatio P_star P_Y s₀ s₀ y₀ := hdiag.symm
    _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun p : (S × S) × Y ↦ pairwisePrivacyRatio P_star P_Y p.1.1 p.1.2 p.2) :=
      Finset.le_sup' (f := fun p : (S × S) × Y ↦ pairwisePrivacyRatio P_star P_Y p.1.1 p.1.2 p.2)
        (Finset.mem_univ ((s₀, s₀), y₀))

/-- Pure differential privacy of `inducedOutputKernel P_star P_Y` at level `ε ≥ 0` is equivalent
to `effectivePrivacyLevel P_star P_Y ≤ (ε : EReal)` when `P_star` has positive sensitive
marginals. -/
theorem isPureDP_inducedOutputKernel_iff_effectivePrivacyLevel_le {S U Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty Y]
    {P_star : S × U → ℝ} (hP_star : ProbabilityTheory.IsProbDist P_star)
    (hpos : ∀ s : S, 0 < marginalS P_star s)
    {P_Y : S × U → Y → ℝ} (hPY : ∀ p y, 0 ≤ P_Y p y) {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.IsPureDP (fun _ _ ↦ True) (inducedOutputKernel P_star P_Y) ε ↔
      effectivePrivacyLevel P_star P_Y ≤ (ε : EReal) := by
  classical
  rw [InformationTheory.isPureDP_iff_pointwise]
  have hnonneg : ∀ s y, 0 ≤ inducedOutputKernel P_star P_Y s y := fun s y ↦ by
    rw [inducedOutputKernel_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (condU_nonneg hP_star s u) (hPY (s, u) y)
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun p : (S × S) × Y ↦ pairwisePrivacyRatio P_star P_Y p.1.1 p.1.2 p.2) :=
    zero_lt_one.trans_le (one_le_sup'_pairwisePrivacyRatio P_star P_Y)
  refine ⟨fun hdp ↦ ?_, fun hle ↦ ?_⟩
  · have hnoleak : ¬hasZeroDenominatorLeak P_star P_Y := by
      rintro ⟨s₁, s₂, y, _, _, h0, h1pos⟩
      have hbound := hdp trivial y (x := s₁) (x' := s₂)
      rw [h0, mul_zero] at hbound
      linarith
    simp only [effectivePrivacyLevel, hnoleak, ↓reduceIte, EReal.coe_le_coe_iff]
    rw [Real.log_le_iff_le_exp hsup_pos]
    refine Finset.sup'_le _ _ fun ⟨⟨s₁, s₂⟩, y⟩ _ ↦ ?_
    dsimp [pairwisePrivacyRatio]
    split_ifs with h0
    · exact Real.one_le_exp hε
    · have h2pos : 0 < inducedOutputKernel P_star P_Y s₂ y :=
        (hnonneg s₂ y).lt_of_ne' h0
      rw [div_le_iff₀ h2pos]
      exact hdp trivial y (x := s₁) (x' := s₂)
  · have hnoleak : ¬hasZeroDenominatorLeak P_star P_Y := by
      intro hleak
      simp only [effectivePrivacyLevel, hleak, ↓reduceIte] at hle
      simp at hle
    simp only [effectivePrivacyLevel, hnoleak, ↓reduceIte, EReal.coe_le_coe_iff] at hle
    rw [Real.log_le_iff_le_exp hsup_pos] at hle
    intro s₁ s₂ _ y
    by_cases h0 : inducedOutputKernel P_star P_Y s₂ y = 0
    · have h1le : inducedOutputKernel P_star P_Y s₁ y ≤ 0 := by
        by_contra! h1pos
        exact hnoleak ⟨s₁, s₂, y, hpos s₁, hpos s₂, h0, h1pos⟩
      rw [h0, mul_zero]
      exact h1le
    · have h2pos : 0 < inducedOutputKernel P_star P_Y s₂ y :=
        (hnonneg s₂ y).lt_of_ne' h0
      have hrat := (Finset.le_sup'
        (f := fun p : (S × S) × Y ↦ pairwisePrivacyRatio P_star P_Y p.1.1 p.1.2 p.2)
        (Finset.mem_univ ((s₁, s₂), y))).trans hle
      simp only [pairwisePrivacyRatio, h0, ↓reduceIte, div_le_iff₀ h2pos] at hrat
      exact hrat

/-- Whenever the true distribution `P_star` belongs to the uncertainty set `F`, any protocol
`P_Y` satisfying `(ε, F)`-RLDP and robust distortion bound `D` achieves actual distortion
`D^* ≤ D` and effective privacy level `\varepsilon^* ≤ ε` (Section `\ref{sec:experiments}`). -/
theorem actual_guarantees_of_mem_uncertaintySet {S U Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty Y]
    {F : Set (S × U → ℝ)} {P_star : S × U → ℝ}
    (hP_star : ProbabilityTheory.IsProbDist P_star)
    (hpos : ∀ s : S, 0 < marginalS P_star s) (hmem : P_star ∈ F)
    (d : U → Y → ℝ) {P_Y : S × U → Y → ℝ} (hPY : ∀ p y, 0 ≤ P_Y p y)
    {ε D : ℝ} (hε : 0 ≤ ε)
    (hrldp : IsRLDP F P_Y ε) (hdist : ∀ P ∈ F, expectedDistortion d P P_Y ≤ D) :
    actualDistortion d P_star P_Y ≤ D ∧ effectivePrivacyLevel P_star P_Y ≤ (ε : EReal) := by
  refine ⟨hdist P_star hmem, ?_⟩
  rw [← isPureDP_inducedOutputKernel_iff_effectivePrivacyLevel_le hP_star hpos hPY hε]
  rw [InformationTheory.isPureDP_iff_pointwise]
  intro s₁ s₂ _ y
  exact (isRLDP_iff).1 hrldp P_star hmem s₁ s₂ (hpos s₁) (hpos s₂) y

end ExperimentalMetrics

section IntendedDomainWitness

/-- Intended-domain joint non-vacuity witness on the experimental setup of Section
`\ref{sec:experiments}` (`S = Fin 3`, `U = Fin 5`, `Y = Fin 5`, `d(u, y) = (u - y)^2`,
`ε = 1 / 2`, `B = 1 / 4`), exhibiting a non-uniform perturbed distribution
`P_star ∈ chiSqUncertaintySet P_hat (1 / 4)` (`P_star ≠ P_hat`) and a non-constant protocol `P_Y`
jointly satisfying `IsFeasibleRURP` as well as the actual-distribution guarantees
`actualDistortion ≤ 16` and `effectivePrivacyLevel ≤ 1 / 2`. -/
theorem rurp_joint_witness_fin3_fin5 :
    let d : Fin 5 → Fin 5 → ℝ := fun u y ↦ ((u.val : ℝ) - (y.val : ℝ)) ^ 2
    let P_hat : Fin 3 × Fin 5 → ℝ := fun _ ↦ 1 / 15
    let P_star : Fin 3 × Fin 5 → ℝ :=
      fun p ↦ if p = (0, 0) then 1 / 10 else if p = (0, 1) then 1 / 30 else 1 / 15
    let P_Y : Fin 3 × Fin 5 → Fin 5 → ℝ :=
      fun p y ↦ if y = p.2 then 3 / 11 else 2 / 11
    ProbabilityTheory.IsProbDist P_hat ∧
    ProbabilityTheory.IsProbDist P_star ∧
    P_star ≠ P_hat ∧
    P_star ∈ chiSqUncertaintySet P_hat (1 / 4) ∧
    IsFeasibleRURP (chiSqUncertaintySet P_hat (1 / 4)) d (1 / 2) P_Y 16 ∧
    actualDistortion d P_star P_Y ≤ 16 ∧
    effectivePrivacyLevel P_star P_Y ≤ ((1 / 2 : ℝ) : EReal) := by
  let d : Fin 5 → Fin 5 → ℝ := fun u y ↦ ((u.val : ℝ) - (y.val : ℝ)) ^ 2
  let P_hat : Fin 3 × Fin 5 → ℝ := fun _ ↦ 1 / 15
  let P_star : Fin 3 × Fin 5 → ℝ :=
    fun p ↦ if p = (0, 0) then 1 / 10 else if p = (0, 1) then 1 / 30 else 1 / 15
  let P_Y : Fin 3 × Fin 5 → Fin 5 → ℝ :=
    fun p y ↦ if y = p.2 then 3 / 11 else 2 / 11
  have hP_hat : ProbabilityTheory.IsProbDist P_hat :=
    ProbabilityTheory.isProbDist_iff.2 ⟨fun _ ↦ by norm_num [P_hat], by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num [P_hat]⟩
  have hP_star : ProbabilityTheory.IsProbDist P_star :=
    ProbabilityTheory.isProbDist_iff.2 ⟨fun p ↦ by
      rcases p with ⟨s, u⟩; fin_cases s <;> fin_cases u <;> norm_num [P_star], by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num [P_star]⟩
  have hne : P_star ≠ P_hat := fun heq ↦ by
    have h0 := congr_fun heq (0, 0); norm_num [P_star, P_hat] at h0
  have hmem : P_star ∈ chiSqUncertaintySet P_hat (1 / 4) := by
    rw [mem_chiSqUncertaintySet]
    refine ⟨hP_star, fun p hp0 ↦ ?_, ?_⟩
    · rcases p with ⟨s, u⟩; fin_cases s <;> fin_cases u <;> norm_num [P_star] at hp0
    · rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num [P_star, P_hat]
  have hPY : InformationTheory.IsDiscreteMarkovKernel P_Y := fun p ↦
    ProbabilityTheory.isProbDist_iff.2 ⟨fun y ↦ by
      by_cases h : y = p.2 <;> simp [P_Y, h] <;> norm_num, by
      rcases p with ⟨s, u⟩
      fin_cases u <;> rw [Fin.sum_univ_five] <;> simp [P_Y] <;> norm_num⟩
  have hrldp : IsRLDP (chiSqUncertaintySet P_hat (1 / 4)) P_Y (1 / 2) := by
    rw [isRLDP_iff]
    intro P hP s₁ s₂ hs₁ hs₂ y
    rw [mem_chiSqUncertaintySet] at hP
    have hlo : 2 / 11 ≤ inducedOutputKernel P P_Y s₂ y := by
      rw [inducedOutputKernel_apply]
      calc
        2 / 11 = (∑ u : Fin 5, condU P s₂ u) * (2 / 11) := by
          rw [sum_condU_eq_one hs₂.ne', one_mul]
        _ = ∑ u : Fin 5, condU P s₂ u * (2 / 11) := Finset.sum_mul _ _ _
        _ ≤ ∑ u : Fin 5, condU P s₂ u * P_Y (s₂, u) y := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (condU_nonneg hP.1 s₂ u)
          dsimp [P_Y]; split_ifs <;> norm_num
    have hhi : inducedOutputKernel P P_Y s₁ y ≤ 3 / 11 := by
      rw [inducedOutputKernel_apply]
      calc
        ∑ u : Fin 5, condU P s₁ u * P_Y (s₁, u) y ≤
            ∑ u : Fin 5, condU P s₁ u * (3 / 11) := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (condU_nonneg hP.1 s₁ u)
          dsimp [P_Y]; split_ifs <;> norm_num
        _ = (∑ u : Fin 5, condU P s₁ u) * (3 / 11) := (Finset.sum_mul _ _ _).symm
        _ = 3 / 11 := by rw [sum_condU_eq_one hs₁.ne', one_mul]
    have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    calc
      inducedOutputKernel P P_Y s₁ y ≤ 3 / 11 := hhi
      _ = (3 / 2) * (2 / 11) := by norm_num
      _ ≤ Real.exp (1 / 2) * inducedOutputKernel P P_Y s₂ y :=
        mul_le_mul hexp hlo (by norm_num) (Real.exp_pos _).le
  have hdist : ∀ P ∈ chiSqUncertaintySet P_hat (1 / 4), expectedDistortion d P P_Y ≤ 16 := by
    intro P hP
    rw [mem_chiSqUncertaintySet] at hP
    have hterm : ∀ p : Fin 3 × Fin 5, ∑ y : Fin 5, P p * P_Y p y * d p.2 y ≤ P p * 16 := by
      intro ⟨s, u⟩
      calc
        ∑ y : Fin 5, P (s, u) * P_Y (s, u) y * d u y ≤
            ∑ y : Fin 5, P (s, u) * P_Y (s, u) y * 16 := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hP.1.nonneg (s, u)) ((hPY (s, u)).nonneg y))
          fin_cases u <;> fin_cases y <;> norm_num [d]
        _ = P (s, u) * (∑ y : Fin 5, P_Y (s, u) y) * 16 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = P (s, u) * 16 := by rw [(hPY (s, u)).sum_eq_one, mul_one]
    rw [expectedDistortion_eq_sum_prod]
    calc
      ∑ p : Fin 3 × Fin 5, P p * ∑ y : Fin 5, P_Y p y * d p.2 y =
          ∑ p : Fin 3 × Fin 5, ∑ y : Fin 5, P p * P_Y p y * d p.2 y := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ p : Fin 3 × Fin 5, P p * 16 := Finset.sum_le_sum fun p _ ↦ hterm p
      _ = (∑ p : Fin 3 × Fin 5, P p) * 16 := (Finset.sum_mul _ _ _).symm
      _ = 16 := by rw [hP.1.sum_eq_one, one_mul]
  have hpos_star : ∀ s : Fin 3, 0 < marginalS P_star s := fun s ↦ by
    fin_cases s <;> simp [marginalS_apply, Fin.sum_univ_five, P_star]; norm_num
  have hguar := actual_guarantees_of_mem_uncertaintySet hP_star hpos_star hmem d
    (fun p y ↦ (hPY p).nonneg y) (by norm_num) hrldp hdist
  have hrurp : IsFeasibleRURP (chiSqUncertaintySet P_hat (1 / 4)) d (1 / 2) P_Y 16 :=
    (isFeasibleRURP_iff).2 ⟨hPY, hrldp, hdist⟩
  exact ⟨hP_hat, hP_star, hne, hmem, hrurp, hguar.1, hguar.2⟩

end IntendedDomainWitness

section SourceClarificationCounterexamples

/-- Counterexample demonstrating that Theorem `\ref{th:rc_dual}` (`main.tex` lines 238–244)
requires convexity of `\mathcal{A}`: on the non-convex union `A = (-2, -1) ∪ (1, 2)` in
`Fin 1 → ℝ` and the concave function `h(a) = 1 - a_0^2`, `∀ a ∈ A, h a ≤ 0` holds, yet
`supportFun A v > concaveConjugate h univ v` for every `v : Fin 1 → ℝ`. -/
theorem theorem1_nonconvex_counterexample :
    let A : Set (Fin 1 → ℝ) := {a | a 0 ∈ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2}
    let h : (Fin 1 → ℝ) → ℝ := fun a ↦ 1 - a 0 ^ 2
    A.Nonempty ∧
    (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ Set.univ).Nonempty ∧
    Continuous h ∧
    ConcaveOn ℝ Set.univ h ∧
    (∀ a ∈ A, h a ≤ 0) ∧
    ∀ v : Fin 1 → ℝ,
      VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (Fin 1)) h Set.univ v <
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) A v := by
  let A : Set (Fin 1 → ℝ) := {a | a 0 ∈ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2}
  let h : (Fin 1 → ℝ) → ℝ := fun a ↦ 1 - a 0 ^ 2
  have hA_ne : A.Nonempty := ⟨fun _ ↦ 3 / 2, Or.inr ⟨by norm_num, by norm_num⟩⟩
  have hri : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ Set.univ).Nonempty := by
    let x₀ : Fin 1 → ℝ := fun _ ↦ 3 / 2
    have hx₀_intA : x₀ ∈ interior A :=
      mem_interior.2 ⟨{a | a 0 ∈ Set.Ioo (1 : ℝ) 2},
        fun _ ha ↦ Or.inr ha, isOpen_Ioo.preimage (continuous_apply 0),
        ⟨by norm_num, by norm_num⟩⟩
    have hx₀_intU : x₀ ∈ interior (Set.univ : Set (Fin 1 → ℝ)) := by
      rw [interior_univ]; exact Set.mem_univ _
    exact ⟨x₀, interior_subset_intrinsicInterior hx₀_intA,
      interior_subset_intrinsicInterior hx₀_intU⟩
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hh_conc : ConcaveOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by linear_combination (a + b + 1) * hab
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  have hprimal : ∀ a ∈ A, h a ≤ 0 := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [h] <;> nlinarith
  have hdual_fail : ∀ v : Fin 1 → ℝ,
      VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (Fin 1)) h Set.univ v <
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) A v := by
    intro v
    have hconj_le :
        VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (Fin 1)) h Set.univ v ≤
          ((-1 : ℝ) : EReal) := by
      have h0 := VariationalAnalysis.concaveConjugate_le (TauCeti.piDotPairing (Fin 1)) h
        (Set.mem_univ (fun _ : Fin 1 ↦ (0 : ℝ))) v
      simpa [TauCeti.piDotPairing_apply, h] using h0
    have hsupp_ge :
        ((0 : ℝ) : EReal) ≤
          VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) A v := by
      by_cases hv : 0 ≤ v 0
      · have ha : (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) ∈ A := Or.inr ⟨by norm_num, by norm_num⟩
        have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1)) ha v
        have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) * v 0 := by nlinarith
        exact (EReal.coe_le_coe_iff.2 hpos).trans (by
          simpa [TauCeti.piDotPairing_apply] using hle)
      · have ha : (fun _ : Fin 1 ↦ (-3 / 2 : ℝ)) ∈ A := Or.inl ⟨by norm_num, by norm_num⟩
        have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1)) ha v
        have hpos : (0 : ℝ) ≤ (-3 / 2 : ℝ) * v 0 := by nlinarith
        exact (EReal.coe_le_coe_iff.2 hpos).trans (by
          simpa [TauCeti.piDotPairing_apply] using hle)
    exact lt_of_le_of_lt hconj_le (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num)) hsupp_ge)
  exact ⟨hA_ne, hri, hh_cont, hh_conc, hprimal, hdual_fail⟩

/-- Counterexample demonstrating that Theorem `\ref{th:proj_form}` (`main.tex` lines 344–352)
requires `s₁ ≠ s₂`: on the uniform nominal distribution `P_hat` on `Fin 2 × Fin 2` with `B = 1 / 2`
and `s₁ = s₂ = 0`, the distinct conditional distributions `R₁ = (3/4, 1/4)` and `R₂ = (1/4, 3/4)`
satisfy `(R₁, R₂) ∈ chiSqCondProjClosedForm P_hat (1 / 2) 0 0`, whereas
`(R₁, R₂) ∉ chiSqCondProj P_hat (1 / 2) 0 0` because any element `(condU P 0, condU P 0)` of the
diagonal projection has equal coordinates. -/
theorem theorem3_diag_counterexample :
    let P_hat : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    let R₁ : Fin 2 → ℝ := fun u ↦ if u = 0 then 3 / 4 else 1 / 4
    let R₂ : Fin 2 → ℝ := fun u ↦ if u = 0 then 1 / 4 else 3 / 4
    ProbabilityTheory.IsProbDist P_hat ∧
    (∀ s : Fin 2, 0 < marginalS P_hat s) ∧
    (R₁, R₂) ∈ chiSqCondProjClosedForm P_hat (1 / 2) 0 0 ∧
    (R₁, R₂) ∉ chiSqCondProj P_hat (1 / 2) 0 0 := by
  let P_hat : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  let R₁ : Fin 2 → ℝ := fun u ↦ if u = 0 then 3 / 4 else 1 / 4
  let R₂ : Fin 2 → ℝ := fun u ↦ if u = 0 then 1 / 4 else 3 / 4
  have hP_hat : ProbabilityTheory.IsProbDist P_hat :=
    ProbabilityTheory.isProbDist_iff.2
      ⟨fun _ ↦ by norm_num, by simp [P_hat]⟩
  have hm_pos : ∀ s : Fin 2, 0 < marginalS P_hat s := fun s ↦ by
    fin_cases s <;> simp [marginalS_apply, P_hat]
  have hm0 : marginalS P_hat 0 = 1 / 2 := by
    simp [marginalS_apply, P_hat]; norm_num
  have hR₁_prob : ProbabilityTheory.IsProbDist R₁ :=
    ProbabilityTheory.isProbDist_iff.2
      ⟨fun u ↦ by fin_cases u <;> simp [R₁]; norm_num,
        by simp [Fin.sum_univ_two, R₁]; norm_num⟩
  have hR₂_prob : ProbabilityTheory.IsProbDist R₂ :=
    ProbabilityTheory.isProbDist_iff.2
      ⟨fun u ↦ by fin_cases u <;> simp [R₂]; norm_num,
        by simp [Fin.sum_univ_two, R₂]; norm_num⟩
  have hinv1 : invWeightedSqrt (fun u ↦ P_hat (0, u)) R₁ = √(1 / 3) := by
    rw [invWeightedSqrt_apply]
    congr 1
    simp [Fin.sum_univ_two, P_hat, R₁]
    norm_num
  have hinv2 : invWeightedSqrt (fun u ↦ P_hat (0, u)) R₂ = √(1 / 3) := by
    rw [invWeightedSqrt_apply]
    congr 1
    simp [Fin.sum_univ_two, P_hat, R₂]
    norm_num
  have hmem_closed : (R₁, R₂) ∈ chiSqCondProjClosedForm P_hat (1 / 2) 0 0 := by
    refine (mem_chiSqCondProjClosedForm_iff).2 ⟨hR₁_prob, hR₂_prob,
      fun u hu ↦ by fin_cases u <;> simp [R₁] at hu,
      fun u hu ↦ by fin_cases u <;> simp [R₂] at hu, ?_⟩
    rw [hinv1, hinv2, hm0]
    have hnum : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [hnum]
    have hsq1 : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hnn1 : 0 ≤ √(1 / 3 : ℝ) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ √(3 / 2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hnot_mem : (R₁, R₂) ∉ chiSqCondProj P_hat (1 / 2) 0 0 := by
    intro hmem
    rcases (mem_chiSqCondProj_iff).1 hmem with ⟨P, _, hP12⟩
    rw [condPairProj_apply] at hP12
    have h12 : R₁ = R₂ := (congr_arg Prod.fst hP12).symm.trans (congr_arg Prod.snd hP12)
    have h0 := congr_fun h12 0
    simp [R₁, R₂] at h0
    norm_num at h0
  exact ⟨hP_hat, hm_pos, hmem_closed, hnot_mem⟩

/-- Counterexample demonstrating that equation `\eqref{eq:robpriv2}` (`main.tex` line 373)
requires the `-e^\varepsilon` factor on the second coordinate `(P_{y \mid s_2, u})`: on the
uniform nominal distribution `P_hat` on `Fin 2 × Fin 2` with `B = 1 / 2`, `ε = 0`, and
constant protocol `P_Y ≡ 1 / 2`, `P_Y` satisfies `(0, \mathcal{F})`-RLDP, whereas the
support function of `chiSqCondProj P_hat (1 / 2) 0 1` evaluated at
`(P_Y(0 \mid 0, \cdot), P_Y(0 \mid 1, \cdot))` (omitting the `-e^\varepsilon` sign) equals
`1 > 0`. -/
theorem eq_robpriv2_missing_neg_exp_counterexample :
    let P_hat : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    let P_Y : Fin 2 × Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    ProbabilityTheory.IsProbDist P_hat ∧
    InformationTheory.IsDiscreteMarkovKernel P_Y ∧
    IsRLDP (chiSqUncertaintySet P_hat (1 / 2)) P_Y 0 ∧
    (0 : EReal) < VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 2 ⊕ Fin 2))
      ((fun R : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Sum.elim R.1 R.2) ''
        chiSqCondProj P_hat (1 / 2) 0 1)
      (Sum.elim (fun u ↦ P_Y (0, u) 0) (fun u ↦ P_Y (1, u) 0)) := by
  let P_hat : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  let P_Y : Fin 2 × Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hP_hat : ProbabilityTheory.IsProbDist P_hat :=
    ProbabilityTheory.isProbDist_iff.2
      ⟨fun _ ↦ by norm_num, by simp [P_hat]⟩
  have hPY : InformationTheory.IsDiscreteMarkovKernel P_Y := fun _ ↦
    ProbabilityTheory.isProbDist_iff.2
      ⟨fun _ ↦ by norm_num, by simp [P_Y]⟩
  have hind : ∀ P : Fin 2 × Fin 2 → ℝ, ∀ s : Fin 2, 0 < marginalS P s →
      ∀ y : Fin 2, inducedOutputKernel P P_Y s y = 1 / 2 := fun P s hs y ↦ by
    rw [inducedOutputKernel_apply]
    calc
      ∑ u : Fin 2, condU P s u * P_Y (s, u) y =
          ∑ u : Fin 2, condU P s u * (1 / 2) := rfl
      _ = (∑ u : Fin 2, condU P s u) * (1 / 2) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 2 := by rw [sum_condU_eq_one hs.ne', one_mul]
  have hrldp : IsRLDP (chiSqUncertaintySet P_hat (1 / 2)) P_Y 0 := by
    rw [isRLDP_iff]
    intro P _ s₁ s₂ hs₁ hs₂ y
    rw [hind P s₁ hs₁ y, hind P s₂ hs₂ y, Real.exp_zero, one_mul]
  have hmem_F : P_hat ∈ chiSqUncertaintySet P_hat (1 / 2) :=
    self_mem_chiSqUncertaintySet hP_hat (by norm_num)
  have hmem_proj : (condU P_hat 0, condU P_hat 1) ∈ chiSqCondProj P_hat (1 / 2) 0 1 :=
    (mem_chiSqCondProj_iff).2 ⟨P_hat, hmem_F, condPairProj_def 0 1 P_hat⟩
  have hmem_img :
      Sum.elim (condU P_hat 0) (condU P_hat 1) ∈
        (fun R : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Sum.elim R.1 R.2) ''
          chiSqCondProj P_hat (1 / 2) 0 1 :=
    ⟨(condU P_hat 0, condU P_hat 1), hmem_proj, rfl⟩
  have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 2 ⊕ Fin 2))
    hmem_img (Sum.elim (fun u ↦ P_Y (0, u) 0) (fun u ↦ P_Y (1, u) 0))
  have hpair :
      TauCeti.piDotPairing (Fin 2 ⊕ Fin 2)
        (Sum.elim (condU P_hat 0) (condU P_hat 1))
        (Sum.elim (fun u ↦ P_Y (0, u) 0) (fun u ↦ P_Y (1, u) 0)) = 1 := by
    simp [TauCeti.piDotPairing_apply, Fintype.sum_sum_type, condU_apply, P_hat, P_Y]
    norm_num
  rw [hpair] at hle
  exact ⟨hP_hat, hPY, hrldp, lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 zero_lt_one) hle⟩

/-- Counterexample demonstrating that Lemma `\ref{lem:appint}` (`main.tex` lines 1085–1090)
requires convexity of `A` and `B`: on the closed sets `A = [-2, -1] ∪ [1, 2]` and
`B = [-2, 0]` in `Fin 1 → ℝ`, whose intrinsic interiors share `-3 / 2`, the intersection
`A ∩ B = [-2, -1]` has support function `-1` at `v = 1`, whereas `supportFun A t ≥ 0` and
`supportFun B w ≥ 0` for all `t, w`, so `supportFun A t + supportFun B w ≥ 0 > -1` whenever
`t + w = v`. -/
theorem lem_appint_nonconvex_counterexample :
    let A : Set (Fin 1 → ℝ) := {a | a 0 ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2}
    let B : Set (Fin 1 → ℝ) := {a | a 0 ∈ Set.Icc (-2 : ℝ) 0}
    let v : Fin 1 → ℝ := fun _ ↦ 1
    IsClosed A ∧
    IsClosed B ∧
    (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty ∧
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) (A ∩ B) v =
      ((-1 : ℝ) : EReal) ∧
    ∀ t w : Fin 1 → ℝ, t + w = v →
      ((0 : ℝ) : EReal) ≤
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) A t +
          VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) B w := by
  let A : Set (Fin 1 → ℝ) := {a | a 0 ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2}
  let B : Set (Fin 1 → ℝ) := {a | a 0 ∈ Set.Icc (-2 : ℝ) 0}
  let v : Fin 1 → ℝ := fun _ ↦ 1
  have hA_closed : IsClosed A :=
    (isClosed_Icc.union isClosed_Icc).preimage (continuous_apply 0)
  have hB_closed : IsClosed B :=
    isClosed_Icc.preimage (continuous_apply 0)
  have hri : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty := by
    let x₀ : Fin 1 → ℝ := fun _ ↦ -3 / 2
    have hx₀_intA : x₀ ∈ interior A :=
      mem_interior.2 ⟨{a | a 0 ∈ Set.Ioo (-2 : ℝ) (-1)},
        fun _ ha ↦ Or.inl (Set.Ioo_subset_Icc_self ha),
        isOpen_Ioo.preimage (continuous_apply 0), ⟨by norm_num, by norm_num⟩⟩
    have hx₀_intB : x₀ ∈ interior B :=
      mem_interior.2 ⟨{a | a 0 ∈ Set.Ioo (-2 : ℝ) 0},
        fun _ ha ↦ Set.Ioo_subset_Icc_self ha,
        isOpen_Ioo.preimage (continuous_apply 0), ⟨by norm_num, by norm_num⟩⟩
    exact ⟨x₀, interior_subset_intrinsicInterior hx₀_intA,
      interior_subset_intrinsicInterior hx₀_intB⟩
  have hsupp_inter :
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) (A ∩ B) v =
        ((-1 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine (VariationalAnalysis.supportFun_le_iff _).2 fun a ⟨haA, haB⟩ ↦ ?_
      rw [EReal.coe_le_coe_iff, TauCeti.piDotPairing_apply, Fin.sum_univ_one]
      rcases haA with ⟨_, ha1⟩ | ⟨ha1, _⟩
      · dsimp [v]; linarith
      · exact absurd (ha1.trans haB.2) (by norm_num)
    · have ha₁ : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ A ∩ B :=
        ⟨Or.inl ⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
      have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1)) ha₁ v
      simpa [TauCeti.piDotPairing_apply, v] using hle
  have hsupp_sum : ∀ t w : Fin 1 → ℝ, t + w = v →
      ((0 : ℝ) : EReal) ≤
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) A t +
          VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) B w := by
    intro t w _
    have hAt : ((0 : ℝ) : EReal) ≤
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) A t := by
      by_cases ht : 0 ≤ t 0
      · have ha : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ A := Or.inr ⟨by norm_num, le_rfl⟩
        have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1)) ha t
        have hpos : (0 : ℝ) ≤ 2 * t 0 := by nlinarith
        exact (EReal.coe_le_coe_iff.2 hpos).trans (by
          simpa [TauCeti.piDotPairing_apply] using hle)
      · have ha : (fun _ : Fin 1 ↦ (-2 : ℝ)) ∈ A := Or.inl ⟨le_rfl, by norm_num⟩
        have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1)) ha t
        have hpos : (0 : ℝ) ≤ (-2 : ℝ) * t 0 := by nlinarith
        exact (EReal.coe_le_coe_iff.2 hpos).trans (by
          simpa [TauCeti.piDotPairing_apply] using hle)
    have hBw : ((0 : ℝ) : EReal) ≤
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) B w := by
      have hb : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ B := ⟨by norm_num, le_rfl⟩
      have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1)) hb w
      simpa [TauCeti.piDotPairing_apply] using hle
    simpa using add_le_add hAt hBw
  exact ⟨hA_closed, hB_closed, hri, hsupp_inter, hsupp_sum⟩

/-- Sharpness witness showing that the strict positivity hypothesis `0 < B` in
`exists_supportFun_chiSqUncertaintySet_eq` (Theorem `\ref{th:F_support}`) cannot be weakened to
`0 ≤ B`: at `B = 0`, `chiSqUncertaintySet P_hat 0 = {P_hat}` gives support function `1 / 2` at
`v = (0, 1)`, whereas `chiSqSupportDualObj P_hat 0 v w c > 1 / 2` for every finite `(w, c)`
with `v ≤ w` and `0 ≤ c`. -/
theorem theorem2_zero_radius_no_min_witness :
    let P_hat : Fin 1 × Fin 2 → ℝ := fun _ ↦ 1 / 2
    let v : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 0 else 1
    ProbabilityTheory.IsProbDist P_hat ∧
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1 × Fin 2))
      (chiSqUncertaintySet P_hat 0) v = ((1 / 2 : ℝ) : EReal) ∧
    ∀ (w : Fin 1 × Fin 2 → ℝ) (c : ℝ), (∀ p, v p ≤ w p) → 0 ≤ c →
      (1 / 2 : ℝ) < chiSqSupportDualObj P_hat 0 v w c := by
  let P_hat : Fin 1 × Fin 2 → ℝ := fun _ ↦ 1 / 2
  let v : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 0 else 1
  have hP_hat : ProbabilityTheory.IsProbDist P_hat :=
    ProbabilityTheory.isProbDist_iff.2
      ⟨fun _ ↦ by norm_num, by simp [P_hat]⟩
  have hsupp :
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1 × Fin 2))
        (chiSqUncertaintySet P_hat 0) v = ((1 / 2 : ℝ) : EReal) := by
    rw [chiSqUncertaintySet_zero_eq_singleton hP_hat]
    refine le_antisymm ?_ ?_
    · refine (VariationalAnalysis.supportFun_le_iff _).2 fun P hP ↦ ?_
      rw [Set.mem_singleton_iff] at hP
      subst hP
      rw [EReal.coe_le_coe_iff, TauCeti.piDotPairing_apply, Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp [P_hat, v]
    · have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1 × Fin 2))
        (Set.mem_singleton P_hat) v
      have hpair : TauCeti.piDotPairing (Fin 1 × Fin 2) P_hat v = 1 / 2 := by
        simp [TauCeti.piDotPairing_apply, Fintype.sum_prod_type, Fin.sum_univ_two, P_hat, v]
      rwa [hpair] at hle
  have hstrict :
      ∀ (w : Fin 1 × Fin 2 → ℝ) (c : ℝ), (∀ p, v p ≤ w p) → 0 ≤ c →
        (1 / 2 : ℝ) < chiSqSupportDualObj P_hat 0 v w c := by
    intro w c hw hc
    by_contra! hle
    have hw00 : 0 ≤ w (0, 0) := by simpa [v] using hw (0, 0)
    have hw01 : 0 ≤ w (0, 1) - 1 := by
      have h := hw (0, 1)
      simp [v] at h
      linarith
    set a : ℝ := √(w (0, 0))
    set b : ℝ := √(w (0, 1) - 1)
    set sc : ℝ := √c
    set M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    have ha_sq : a ^ 2 = w (0, 0) := Real.sq_sqrt hw00
    have hb_sq : b ^ 2 = w (0, 1) - 1 := Real.sq_sqrt hw01
    have hc_sq : sc ^ 2 = c := Real.sq_sqrt hc
    have ha_le : a ^ 2 ≤ M := by
      rw [ha_sq]
      exact Finset.le_sup' w (Finset.mem_univ (0, 0))
    have hb_le : 1 + b ^ 2 ≤ M := by
      rw [hb_sq]
      linarith [Finset.le_sup' w (Finset.mem_univ (0, 1))]
    have hsum :
        (∑ p : Fin 1 × Fin 2, P_hat p * √(w p - v p)) = (a + b) / 2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp [P_hat, v, a, b]
      ring
    have hobj : chiSqSupportDualObj P_hat 0 v w c = -sc * (a + b) + M + c := by
      rw [chiSqSupportDualObj_apply, hsum]
      change -2 * sc * ((a + b) / 2) + M + c * (0 + 1) = -sc * (a + b) + M + c
      ring
    have hid :
        4 * (chiSqSupportDualObj P_hat 0 v w c - 1 / 2) =
          4 * (sc - (a + b) / 2) ^ 2 + 2 * (M - a ^ 2) +
            2 * (M - (1 + b ^ 2)) + (a - b) ^ 2 := by
      rw [hobj, ← hc_sq]
      ring
    have h4le :
        4 * (sc - (a + b) / 2) ^ 2 + 2 * (M - a ^ 2) +
          2 * (M - (1 + b ^ 2)) + (a - b) ^ 2 ≤ 0 := by
      linarith
    have hsqc : 0 ≤ (sc - (a + b) / 2) ^ 2 := sq_nonneg _
    have hsqab : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have hMa : M - a ^ 2 = 0 := by linarith
    have hMb : M - (1 + b ^ 2) = 0 := by linarith
    have hab0 : (a - b) ^ 2 = 0 := by linarith
    have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
    rw [hab] at hMa
    linarith
  exact ⟨hP_hat, hsupp, hstrict⟩

/-- Counterexample demonstrating that Lemma `\ref{lem:appsum}` (`main.tex` lines 1071–1079)
requires Slater's qualification: for `κ = Fin 1`, `ι = Fin 1`, `D _ = Set.univ`, and the closed
convex function `h _ x = (x 0) ^ 2`, `sublevelSet D h = {0}` is nonempty with support function `0`
at `v _ _ = 1`, whereas `sumSublevelDualTerm D h v c > 0` for every `c ≥ 0`. -/
theorem lem_appsum_no_slater_counterexample :
    let D : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ Set.univ
    let h : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ (x 0) ^ 2
    let v : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    (∀ j, Convex ℝ (D j)) ∧
    (∀ j, ConvexOn ℝ (D j) (h j)) ∧
    (∀ j, Continuous (h j)) ∧
    (sublevelSet D h).Nonempty ∧
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1 × Fin 1))
      (sublevelSet D h) (Function.uncurry v) = (0 : EReal) ∧
    ∀ c : ℝ, 0 ≤ c → (0 : EReal) < sumSublevelDualTerm D h v c := by
  let D : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ Set.univ
  let h : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ (x 0) ^ 2
  let v : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hD_conv : ∀ j, Convex ℝ (D j) := fun _ ↦ convex_univ
  have hh_conv : ∀ j, ConvexOn ℝ (D j) (h j) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by linear_combination (a + b + 1) * hab
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  have hh_cont : ∀ j, Continuous (h j) := fun _ ↦ by dsimp [h]; fun_prop
  have h0_mem : (0 : Fin 1 × Fin 1 → ℝ) ∈ sublevelSet D h := by
    rw [mem_sublevelSet_iff]
    exact ⟨fun _ ↦ Set.mem_univ _, by simp [h]⟩
  have hsub_eq : sublevelSet D h = {0} := by
    ext x
    rw [mem_sublevelSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hx ↦ hx ▸ (mem_sublevelSet_iff.1 h0_mem)⟩
    simp only [Fin.sum_univ_one, h] at hle
    have hx0 : x (0, 0) = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    ext ⟨j, i⟩
    fin_cases j; fin_cases i
    exact hx0
  have hsupp :
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1 × Fin 1))
        (sublevelSet D h) (Function.uncurry v) = (0 : EReal) := by
    rw [hsub_eq]
    refine le_antisymm ?_ ?_
    · refine (VariationalAnalysis.supportFun_le_iff _).2 fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.1 hx, map_zero, LinearMap.zero_apply, EReal.coe_zero]
    · have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1 × Fin 1))
        (Set.mem_singleton (0 : Fin 1 × Fin 1 → ℝ)) (Function.uncurry v)
      simpa using hle
  have hdual_pos : ∀ c : ℝ, 0 ≤ c → (0 : EReal) < sumSublevelDualTerm D h v c := by
    intro c hc
    rcases hc.eq_or_lt with rfl | hcpos
    · rw [sumSublevelDualTerm_zero, Fin.sum_univ_one]
      have htop : VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1))
          (D 0) (v 0) = ⊤ := by
        cases hval : VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1))
            (D 0) (v 0) with
        | top => rfl
        | bot =>
          have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1))
            (Set.mem_univ (0 : Fin 1 → ℝ)) (v 0)
          rw [hval] at hle; cases hle
        | coe M =>
          exfalso
          have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (Fin 1))
            (Set.mem_univ (fun _ : Fin 1 ↦ M + 1)) (v 0)
          simp only [TauCeti.piDotPairing_apply, Fin.sum_univ_one, v, mul_one] at hle
          change ((M + 1 : ℝ) : EReal) ≤
            VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 1)) (D 0) (v 0) at hle
          rw [hval, EReal.coe_le_coe_iff] at hle
          linarith
      rw [htop]
      exact EReal.coe_lt_top 0
    · rw [sumSublevelDualTerm_of_pos D h v hcpos, Fin.sum_univ_one]
      let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / (2 * c)
      have hle_bi := le_iSup₂ (f := fun (x : Fin 1 → ℝ) (_ : x ∈ D 0) ↦
        ((TauCeti.piDotPairing (Fin 1) x (c⁻¹ • v 0) - h 0 x : ℝ) : EReal))
        x₀ (Set.mem_univ x₀)
      have hval_x₀ : TauCeti.piDotPairing (Fin 1) x₀ (c⁻¹ • v 0) - h 0 x₀ =
          1 / (4 * c ^ 2) := by
        simp only [TauCeti.piDotPairing_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
          x₀, h, v, mul_one]
        field_simp [hcpos.ne']
        ring
      rw [hval_x₀] at hle_bi
      have hmul := mul_le_mul_of_nonneg_left hle_bi (EReal.coe_nonneg.2 hcpos.le)
      have hprod : (c : EReal) * ((1 / (4 * c ^ 2) : ℝ) : EReal) =
          ((1 / (4 * c) : ℝ) : EReal) := by
        rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
        field_simp [hcpos.ne']
      rw [hprod] at hmul
      have hpos_val : (0 : EReal) < ((1 / (4 * c) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (div_pos one_pos (by positivity))
      exact lt_of_lt_of_le hpos_val hmul
  exact ⟨hD_conv, hh_conv, hh_cont, ⟨0, h0_mem⟩, hsupp, hdual_pos⟩

end SourceClarificationCounterexamples

end Papers.arxiv_2205_05015
