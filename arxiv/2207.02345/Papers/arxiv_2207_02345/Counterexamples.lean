module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Random Variables with
   Measurability Constraints with Application to Opportunistic Scheduling", arXiv:2207.02345,
   https://arxiv.org/abs/2207.02345. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2207_02345.Kallenberg

import PaperLib.SetTheory.Descriptive.BorelCoding
import PaperLib.SetTheory.Descriptive.TotallyImperfect
import TauCeti.Probability.Independence.InfinitePi

/-!
# Descriptive-Set-Theoretic Counterexamples in Opportunistic Scheduling

This module formalizes the descriptive-set-theoretic counterexamples for opportunistic scheduling
on the standard unit-interval channel state space $([0, 1], \mathcal{B}([0, 1]))$ from Michael J.
Neely, *Random Variables with Measurability Constraints with Application to Opportunistic
Scheduling* (`arXiv:2207.02345`), proved under standard Lean axioms.

Working on the countable product probability space $([0, 1]^{\mathbb{N}}, \bigotimes_{n} \mu)$ with
auxiliary uniform randomization coordinate $U(\omega) = \omega_0$ and i.i.d. uniform channel states
$S_k(\omega) = \omega_{k+1}$, we establish two contrasting phenomena:
1. **Nonmeasurable policy strictly outperforming every measurable policy**: restricting a real
   Bernstein set to $[0, 1]$ yields a subset $A \subseteq [0, 1]$ whose measurable subsets and
   complement's measurable subsets all have Lebesgue measure $0$ (inner measure $0$, outer measure
   $1$). For the constraint correspondence $C(s) = \{0, 1\}$ if $s \in A$ and $C(s) = \{0, 2\}$ if
   $s \notin A$, a deterministic measurable selector exists ($\psi(s) = 0$) and the constraint sets
   are uniformly bounded and nonempty, while the constraint graph fails to be product-measurable.
   Every measurable (and hence every causally measurable) decision sequence $X_k \in C(S_k)$
   satisfies $X_k = 0$ almost surely for all $k$, so its Cesàro time averages converge almost surely
   to $0$, whereas the nonmeasurable policy selecting $1$ on $A$ and $2$ on $A^c$ satisfies
   $X_k \in C(S_k)$ everywhere and achieves $\liminf$ Cesàro time average at least $1$ on every
   sample path.
2. **Randomized choice without deterministic measurable choice**: using universal Borel coding on
   Baire space and Kuratowski Borel isomorphisms, we construct a Borel subset
   $A \subseteq [0, 1]^2$ with full first-coordinate projection $\pi_1(A) = [0, 1]$ admitting no
   measurable selector $\psi : [0, 1] \to [0, 1]$. For $C(s) = \{y \in [0, 1] : (s, y) \in A\}$,
   the constraint graph is Borel measurable while deterministic measurable choice fails; yet
   transporting the i.i.d. uniform sequence along a Borel isomorphism $[0, 1] \simeq A$ produces
   i.i.d. state-decision pairs $(S_k, X_k)$ with $X_k \in C(S_k)$ everywhere, a sure Kallenberg
   randomization representation $X_k = h_k(S_k, W_k)$ with $W_k \sim \mathcal{U}[0, 1]$ independent
   of $S_k$, and full-measure feasibility $P'[h_k(S', W') \in C(S')] = 1$ on every probability space
   carrying a pair $(S', W')$ of the same joint law as $(S_k, W_k)$.

## Main declarations

- **Canonical `[0, 1]^ℕ` product probability space and coordinate variables**:
  `canonicalSampleMeasure`, `canonicalSampleMeasure_def`,
  `instIsProbabilityMeasureCanonicalSampleMeasure`, `canonicalRandVar`, `canonicalRandVar_def`,
  `canonicalRandVar_apply`, `measurable_canonicalRandVar`, `canonicalChannelState`,
  `canonicalChannelState_def`, `canonicalChannelState_apply`, `measurable_canonicalChannelState`,
  `isUniformUnitInterval_canonicalRandVar`, `isUniformUnitInterval_canonicalChannelState`,
  `identDistrib_canonicalChannelState`, `iIndepFun_canonicalChannelState`,
  `indepFun_canonicalRandVar_canonicalChannelState`.
- **Bernstein subset of `[0, 1]` with inner measure `0` and outer measure `1`**:
  `bernsteinUnitIntervalSet`, `bernsteinUnitIntervalSet_def`, `mem_bernsteinUnitIntervalSet_iff`,
  `volume_eq_zero_of_measurableSet_subset_bernsteinUnitIntervalSet`,
  `volume_eq_zero_of_measurableSet_subset_compl_bernsteinUnitIntervalSet`,
  `outer_volume_bernsteinUnitIntervalSet_eq_one`,
  `outer_volume_compl_bernsteinUnitIntervalSet_eq_one`,
  `not_measurableSet_bernsteinUnitIntervalSet`.
- **Nonmeasurable-graph scheduling constraint and coordinate Bernstein events**:
  `nonmeasurablePolicyConstraint`, `nonmeasurablePolicyConstraint_def`,
  `nonmeasurablePolicyConstraint_of_mem`, `nonmeasurablePolicyConstraint_of_notMem`,
  `mem_nonmeasurablePolicyConstraint_iff`, `zero_mem_nonmeasurablePolicyConstraint`,
  `one_mem_nonmeasurablePolicyConstraint_iff`, `two_mem_nonmeasurablePolicyConstraint_iff`,
  `hasMeasurableChoice_nonmeasurablePolicyConstraint`,
  `isBoundedNonemptyConstraint_nonmeasurablePolicyConstraint`,
  `not_isMeasurableConstraintGraph_nonmeasurablePolicyConstraint`, `coordBernsteinEvent`,
  `coordBernsteinEvent_def`, `mem_coordBernsteinEvent_iff`,
  `canonicalSampleMeasure_eq_zero_of_subset_coordBernsteinEvent`,
  `canonicalSampleMeasure_eq_zero_of_subset_compl_coordBernsteinEvent`,
  `not_measurableSet_coordBernsteinEvent`.
- **Time-average separation between measurable and nonmeasurable policies**:
  `ae_eq_zero_of_measurable_mem_nonmeasurablePolicyConstraint`, `ae_eq_zero_of_measurable_policy`,
  `ae_eq_zero_of_causalMeasurable_policy`, `ae_tendsto_cesaro_zero_of_measurable_policy`,
  `ae_tendsto_cesaro_range_zero_of_measurable_policy`, `nonmeasurableSuperiorPolicy`,
  `nonmeasurableSuperiorPolicy_def`, `nonmeasurableSuperiorPolicy_of_mem`,
  `nonmeasurableSuperiorPolicy_of_notMem`, `nonmeasurableSuperiorPolicy_mem_constraint`,
  `one_le_nonmeasurableSuperiorPolicy`, `nonmeasurableSuperiorPolicy_le_two`,
  `nonmeasurableSuperiorPolicy_bounds`, `not_measurable_nonmeasurableSuperiorPolicy`,
  `one_le_cesaro_nonmeasurableSuperiorPolicy`, `cesaro_nonmeasurableSuperiorPolicy_le_two`,
  `one_le_cesaro_range_nonmeasurableSuperiorPolicy`,
  `cesaro_range_nonmeasurableSuperiorPolicy_le_two`,
  `isBoundedUnder_le_cesaro_nonmeasurableSuperiorPolicy`,
  `isBoundedUnder_ge_cesaro_nonmeasurableSuperiorPolicy`,
  `one_le_liminf_cesaro_nonmeasurableSuperiorPolicy`,
  `isBoundedUnder_le_cesaro_range_nonmeasurableSuperiorPolicy`,
  `isBoundedUnder_ge_cesaro_range_nonmeasurableSuperiorPolicy`,
  `one_le_liminf_cesaro_range_nonmeasurableSuperiorPolicy`,
  `exists_nonmeasurable_policy_outperforming_measurable_policies`.
- **Borel subset of `[0, 1]^2` without measurable selector and randomized choice**:
  `exists_measurableSet_unitInterval_prod_fst_univ_no_measurable_selector`, `noChoiceConstraint`,
  `noChoiceConstraint_def`, `mem_noChoiceConstraint_iff`,
  `isMeasurableConstraintGraph_noChoiceConstraint`, `not_hasMeasurableChoice_noChoiceConstraint`,
  `nonempty_noChoiceConstraint`, `not_countable_of_fst_image_eq_univ`,
  `nonempty_unitInterval_measurableEquiv_of_fst_image_eq_univ`,
  `not_forall_mem_noChoiceConstraint_of_measurable`,
  `exists_iid_randomized_representation_of_noChoiceConstraint`,
  `exists_randomized_choice_without_measurable_choice`.

## Source correspondence

- `random-variable-representation17.tex`:
  - Section V (`\label{section:counter-example}`, lines 901–955):
    - Canonical product probability space $([0, 1]^{\mathbb{N}}, \mathcal{F}, P)$, $U(\omega) =
      \omega_0$, and i.i.d. $\mathcal{U}[0, 1]$ channel states $S_k$ independent of $U$
      (lines 917–922):
      `canonicalSampleMeasure`, `canonicalRandVar`, `canonicalChannelState`,
      `isUniformUnitInterval_canonicalRandVar`, `isUniformUnitInterval_canonicalChannelState`,
      `identDistrib_canonicalChannelState`, `iIndepFun_canonicalChannelState`,
      `indepFun_canonicalRandVar_canonicalChannelState`.
    - Subsection V-A (`\label{section:nonmeasurable}`, lines 907–946):
      - Set $A \subseteq [0, 1]$ of inner measure $0$ and outer measure $1$ (line 924):
        `bernsteinUnitIntervalSet`,
        `volume_eq_zero_of_measurableSet_subset_bernsteinUnitIntervalSet`,
        `volume_eq_zero_of_measurableSet_subset_compl_bernsteinUnitIntervalSet`,
        `outer_volume_bernsteinUnitIntervalSet_eq_one`,
        `outer_volume_compl_bernsteinUnitIntervalSet_eq_one`,
        `not_measurableSet_bernsteinUnitIntervalSet`.
      - Constraint correspondence $C : [0, 1] \to \mathcal{P}(\mathbb{R})$, satisfaction of
        Assumption 1 (`\ref{assumption:1}`) and Assumption 3 (`\ref{assumption:3}`), and failure of
        Assumption 2 (`\ref{assumption:2}`) (lines 925–930):
        `nonmeasurablePolicyConstraint`, `hasMeasurableChoice_nonmeasurablePolicyConstraint`,
        `isBoundedNonemptyConstraint_nonmeasurablePolicyConstraint`,
        `not_isMeasurableConstraintGraph_nonmeasurablePolicyConstraint`.
      - Nullity of every $\mathcal{F}$-measurable subset of $D_k$ and $D_k^c$ (lines 934–945):
        `coordBernsteinEvent`, `canonicalSampleMeasure_eq_zero_of_subset_coordBernsteinEvent`,
        `canonicalSampleMeasure_eq_zero_of_subset_compl_coordBernsteinEvent`,
        `not_measurableSet_coordBernsteinEvent`.
      - Almost-sure vanishing of every measurable policy vs. everywhere $\ge 1$ Cesàro $\liminf$ of
        the nonmeasurable policy (lines 932–939):
        `ae_eq_zero_of_measurable_policy`, `ae_eq_zero_of_causalMeasurable_policy`,
        `ae_tendsto_cesaro_zero_of_measurable_policy`,
        `ae_tendsto_cesaro_range_zero_of_measurable_policy`, `nonmeasurableSuperiorPolicy`,
        `nonmeasurableSuperiorPolicy_mem_constraint`,
        `one_le_liminf_cesaro_nonmeasurableSuperiorPolicy`,
        `one_le_liminf_cesaro_range_nonmeasurableSuperiorPolicy`,
        `exists_nonmeasurable_policy_outperforming_measurable_policies`.
    - Subsection V-B (`\subsection{Randomization without deterministic measurable choice}`,
      lines 947–955):
      - Blackwell–Novikov–Sierpiński–Addison Borel set $A \subseteq [0, 1]^2$ with
        $\pi_1(A) = [0, 1]$ and no measurable selector (line 951):
        `exists_measurableSet_unitInterval_prod_fst_univ_no_measurable_selector`.
      - Section correspondence $C(s) = \{y : (s, y) \in A\}$ satisfying Assumption 2, failing
        Assumption 1, admitting i.i.d. pairs $(S_k, X_k) = b(U_k)$ with $X_k \in C(S_k)$ surely,
        sure Kallenberg representation $X_k = h_k(S_k, W_k)$, and $P'[h_k(S', W') \in C(S')] = 1$
        under identical joint law (lines 952–955):
        `noChoiceConstraint`, `isMeasurableConstraintGraph_noChoiceConstraint`,
        `not_hasMeasurableChoice_noChoiceConstraint`,
        `nonempty_unitInterval_measurableEquiv_of_fst_image_eq_univ`,
        `not_forall_mem_noChoiceConstraint_of_measurable`,
        `exists_iid_randomized_representation_of_noChoiceConstraint`,
        `exists_randomized_choice_without_measurable_choice`.
-/

@[expose] public section

open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2207_02345

/-! ### Canonical `[0, 1]^ℕ` product probability space and coordinate variables -/

/-- Countable product Lebesgue probability measure $\bigotimes_{n \in \mathbb{N}} \mu$ on the
sample space `ℕ → unitInterval`. -/
noncomputable def canonicalSampleMeasure : MeasureTheory.Measure (ℕ → unitInterval) :=
  MeasureTheory.Measure.infinitePi
    fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval)

/-- Definitional unfolding of `canonicalSampleMeasure`. -/
theorem canonicalSampleMeasure_def :
    canonicalSampleMeasure =
      MeasureTheory.Measure.infinitePi
        fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval) :=
  rfl

/-- The countable product measure `canonicalSampleMeasure` on `ℕ → unitInterval` is a probability
measure. -/
instance instIsProbabilityMeasureCanonicalSampleMeasure :
    MeasureTheory.IsProbabilityMeasure canonicalSampleMeasure := by
  rw [canonicalSampleMeasure_def]
  infer_instance

/-- Auxiliary randomization variable $U(\omega) = \omega_0$ on `ℕ → unitInterval`. -/
def canonicalRandVar (ω : ℕ → unitInterval) : unitInterval :=
  ω 0

/-- Definitional unfolding of `canonicalRandVar`. -/
theorem canonicalRandVar_def :
    canonicalRandVar = fun ω : ℕ → unitInterval ↦ ω 0 :=
  rfl

/-- Coordinate evaluation formula for `canonicalRandVar`. -/
@[simp, grind =]
theorem canonicalRandVar_apply (ω : ℕ → unitInterval) :
    canonicalRandVar ω = ω 0 :=
  rfl

/-- Product-measurability of `canonicalRandVar`. -/
theorem measurable_canonicalRandVar : Measurable canonicalRandVar :=
  measurable_pi_apply 0

/-- Channel state variable $S_k(\omega) = \omega_{k + 1}$ at step `k : ℕ` on `ℕ → unitInterval`. -/
def canonicalChannelState (k : ℕ) (ω : ℕ → unitInterval) : unitInterval :=
  ω (k + 1)

/-- Definitional unfolding of `canonicalChannelState`. -/
theorem canonicalChannelState_def (k : ℕ) :
    canonicalChannelState k = fun ω : ℕ → unitInterval ↦ ω (k + 1) :=
  rfl

/-- Coordinate evaluation formula for `canonicalChannelState`. -/
@[simp, grind =]
theorem canonicalChannelState_apply (k : ℕ) (ω : ℕ → unitInterval) :
    canonicalChannelState k ω = ω (k + 1) :=
  rfl

/-- Product-measurability of `canonicalChannelState k` for every step `k : ℕ`. -/
theorem measurable_canonicalChannelState (k : ℕ) : Measurable (canonicalChannelState k) :=
  measurable_pi_apply (k + 1)

/-- The randomization coordinate `canonicalRandVar` is uniformly distributed on `[0, 1]` under
`canonicalSampleMeasure`. -/
theorem isUniformUnitInterval_canonicalRandVar :
    IsUniformUnitInterval canonicalRandVar canonicalSampleMeasure := by
  rw [isUniformUnitInterval_iff]
  refine ⟨measurable_canonicalRandVar, ?_⟩
  rw [canonicalSampleMeasure_def, canonicalRandVar_def]
  exact MeasureTheory.Measure.infinitePi_map_eval _ 0

/-- Every channel state `canonicalChannelState k` is uniformly distributed on `[0, 1]` under
`canonicalSampleMeasure`. -/
theorem isUniformUnitInterval_canonicalChannelState (k : ℕ) :
    IsUniformUnitInterval (canonicalChannelState k) canonicalSampleMeasure := by
  rw [isUniformUnitInterval_iff]
  refine ⟨measurable_canonicalChannelState k, ?_⟩
  rw [canonicalSampleMeasure_def, canonicalChannelState_def]
  exact MeasureTheory.Measure.infinitePi_map_eval _ (k + 1)

/-- Any two channel states `canonicalChannelState j` and `canonicalChannelState k` are identically
distributed under `canonicalSampleMeasure`. -/
theorem identDistrib_canonicalChannelState (j k : ℕ) :
    ProbabilityTheory.IdentDistrib (canonicalChannelState j) (canonicalChannelState k)
      canonicalSampleMeasure canonicalSampleMeasure := by
  rw [canonicalSampleMeasure_def, canonicalChannelState_def, canonicalChannelState_def]
  exact MeasureTheory.Measure.identDistrib_eval_infinitePi MeasureTheory.volume (j + 1) (k + 1)

/-- The channel state sequence `(canonicalChannelState k)_{k : ℕ}` is mutually independent under
`canonicalSampleMeasure`. -/
theorem iIndepFun_canonicalChannelState :
    ProbabilityTheory.iIndepFun canonicalChannelState canonicalSampleMeasure := by
  rw [canonicalSampleMeasure_def]
  have hi :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
  exact hi.precomp (g := Nat.succ) Nat.succ_injective

/-- The randomization variable `canonicalRandVar` is independent of the entire channel state
sequence `ω ↦ (fun k ↦ canonicalChannelState k ω)` under `canonicalSampleMeasure`. -/
theorem indepFun_canonicalRandVar_canonicalChannelState :
    ProbabilityTheory.IndepFun canonicalRandVar
      (fun ω k ↦ canonicalChannelState k ω) canonicalSampleMeasure := by
  rw [canonicalSampleMeasure_def]
  let S : Set ℕ := {0}
  have hind :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
      (disjoint_compl_right (a := S))
  let φ : (S → unitInterval) → unitInterval := fun x ↦ x ⟨0, Set.mem_singleton 0⟩
  let ψ : (↥Sᶜ → unitInterval) → (ℕ → unitInterval) :=
    fun y k ↦ y ⟨k + 1, Nat.succ_ne_zero k⟩
  have hφ : Measurable φ := measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : S)
  have hψ : Measurable ψ := Measurable.of_eval fun k ↦
    measurable_pi_apply (⟨k + 1, Nat.succ_ne_zero k⟩ : ↥Sᶜ)
  exact hind.comp hφ hψ

/-! ### Bernstein subset of `[0, 1]` with inner measure `0` and outer measure `1` -/

/-- Intersection of the canonical real Bernstein set `Descriptive.bernsteinSetReal` with the unit
interval `unitInterval`. -/
noncomputable def bernsteinUnitIntervalSet : Set unitInterval :=
  (Subtype.val : unitInterval → ℝ) ⁻¹' Descriptive.bernsteinSetReal

/-- Definitional unfolding of `bernsteinUnitIntervalSet`. -/
theorem bernsteinUnitIntervalSet_def :
    bernsteinUnitIntervalSet =
      (Subtype.val : unitInterval → ℝ) ⁻¹' Descriptive.bernsteinSetReal :=
  rfl

/-- Membership equivalence for `bernsteinUnitIntervalSet`. -/
@[simp, grind =]
theorem mem_bernsteinUnitIntervalSet_iff {s : unitInterval} :
    s ∈ bernsteinUnitIntervalSet ↔ (s : ℝ) ∈ Descriptive.bernsteinSetReal :=
  Iff.rfl

/-- Inner Lebesgue measure `0` of `bernsteinUnitIntervalSet`: every Borel measurable subset
`B ⊆ bernsteinUnitIntervalSet` has `volume B = 0`. -/
theorem volume_eq_zero_of_measurableSet_subset_bernsteinUnitIntervalSet
    {B : Set unitInterval} (hB : MeasurableSet B) (hsub : B ⊆ bernsteinUnitIntervalSet) :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) B = 0 := by
  rw [unitInterval.volume_apply]
  have hB_img : MeasurableSet ((Subtype.val : unitInterval → ℝ) '' B) :=
    unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hB
  have himg_sub : (Subtype.val : unitInterval → ℝ) '' B ⊆ Descriptive.bernsteinSetReal := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_bernsteinUnitIntervalSet_iff.mp (hsub hs)
  exact Descriptive.isBernsteinSet_bernsteinSetReal.volume_eq_zero_of_measurableSet_subset
    hB_img himg_sub

/-- Inner Lebesgue measure `0` of `bernsteinUnitIntervalSetᶜ`: every Borel measurable subset
`B ⊆ bernsteinUnitIntervalSetᶜ` has `volume B = 0`. -/
theorem volume_eq_zero_of_measurableSet_subset_compl_bernsteinUnitIntervalSet
    {B : Set unitInterval} (hB : MeasurableSet B) (hsub : B ⊆ bernsteinUnitIntervalSetᶜ) :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) B = 0 := by
  rw [unitInterval.volume_apply]
  have hB_img : MeasurableSet ((Subtype.val : unitInterval → ℝ) '' B) :=
    unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hB
  have himg_sub : (Subtype.val : unitInterval → ℝ) '' B ⊆ Descriptive.bernsteinSetRealᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact mt mem_bernsteinUnitIntervalSet_iff.mpr (hsub hs)
  exact Descriptive.isBernsteinSet_bernsteinSetReal.compl.volume_eq_zero_of_measurableSet_subset
    hB_img himg_sub

/-- Outer Lebesgue measure `1` of `bernsteinUnitIntervalSet` on `unitInterval`. -/
theorem outer_volume_bernsteinUnitIntervalSet_eq_one :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) bernsteinUnitIntervalSet = 1 := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let H : Set unitInterval := MeasureTheory.toMeasurable μI bernsteinUnitIntervalSet
  have hH_meas : MeasurableSet H :=
    MeasureTheory.measurableSet_toMeasurable μI bernsteinUnitIntervalSet
  have hHc_sub : Hᶜ ⊆ bernsteinUnitIntervalSetᶜ :=
    Set.compl_subset_compl.mpr (MeasureTheory.subset_toMeasurable μI bernsteinUnitIntervalSet)
  have hHc_zero : μI Hᶜ = 0 :=
    volume_eq_zero_of_measurableSet_subset_compl_bernsteinUnitIntervalSet hH_meas.compl hHc_sub
  have hH_one : μI H = 1 := by
    have hsum := MeasureTheory.measure_add_measure_compl hH_meas (μ := μI)
    rw [hHc_zero, add_zero, MeasureTheory.measure_univ] at hsum
    exact hsum
  rw [← MeasureTheory.measure_toMeasurable bernsteinUnitIntervalSet]
  exact hH_one

/-- Outer Lebesgue measure `1` of `bernsteinUnitIntervalSetᶜ` on `unitInterval`. -/
theorem outer_volume_compl_bernsteinUnitIntervalSet_eq_one :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) bernsteinUnitIntervalSetᶜ = 1 := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let H : Set unitInterval := MeasureTheory.toMeasurable μI bernsteinUnitIntervalSetᶜ
  have hH_meas : MeasurableSet H :=
    MeasureTheory.measurableSet_toMeasurable μI bernsteinUnitIntervalSetᶜ
  have hHc_sub : Hᶜ ⊆ bernsteinUnitIntervalSet := by
    intro s hs
    by_contra hsB
    exact hs (MeasureTheory.subset_toMeasurable μI bernsteinUnitIntervalSetᶜ hsB)
  have hHc_zero : μI Hᶜ = 0 :=
    volume_eq_zero_of_measurableSet_subset_bernsteinUnitIntervalSet hH_meas.compl hHc_sub
  have hH_one : μI H = 1 := by
    have hsum := MeasureTheory.measure_add_measure_compl hH_meas (μ := μI)
    rw [hHc_zero, add_zero, MeasureTheory.measure_univ] at hsum
    exact hsum
  rw [← MeasureTheory.measure_toMeasurable bernsteinUnitIntervalSetᶜ]
  exact hH_one

/-- The subset `bernsteinUnitIntervalSet` is not Borel measurable in `unitInterval`. -/
theorem not_measurableSet_bernsteinUnitIntervalSet :
    ¬ MeasurableSet bernsteinUnitIntervalSet := by
  intro hmeas
  have h0 := volume_eq_zero_of_measurableSet_subset_bernsteinUnitIntervalSet hmeas Set.Subset.rfl
  rw [outer_volume_bernsteinUnitIntervalSet_eq_one] at h0
  exact one_ne_zero h0

/-! ### Nonmeasurable-graph scheduling constraint and coordinate Bernstein events -/

/-- Scheduling action constraint `C : unitInterval → Set ℝ` assigning `{0, 1}` to states in
`bernsteinUnitIntervalSet` and `{0, 2}` to states in its complement. -/
noncomputable def nonmeasurablePolicyConstraint (s : unitInterval) : Set ℝ := by
  classical
  exact if s ∈ bernsteinUnitIntervalSet then ({0, 1} : Set ℝ) else ({0, 2} : Set ℝ)

/-- Definitional unfolding of `nonmeasurablePolicyConstraint`. -/
theorem nonmeasurablePolicyConstraint_def (s : unitInterval) :
    nonmeasurablePolicyConstraint s = by
      classical
      exact if s ∈ bernsteinUnitIntervalSet then ({0, 1} : Set ℝ) else ({0, 2} : Set ℝ) :=
  rfl

/-- Evaluation of `nonmeasurablePolicyConstraint` on `bernsteinUnitIntervalSet`. -/
theorem nonmeasurablePolicyConstraint_of_mem {s : unitInterval}
    (hs : s ∈ bernsteinUnitIntervalSet) :
    nonmeasurablePolicyConstraint s = ({0, 1} : Set ℝ) := by
  classical
  simp [nonmeasurablePolicyConstraint, hs]

/-- Evaluation of `nonmeasurablePolicyConstraint` outside `bernsteinUnitIntervalSet`. -/
theorem nonmeasurablePolicyConstraint_of_notMem {s : unitInterval}
    (hs : s ∉ bernsteinUnitIntervalSet) :
    nonmeasurablePolicyConstraint s = ({0, 2} : Set ℝ) := by
  classical
  simp [nonmeasurablePolicyConstraint, hs]

/-- Pointwise membership characterization for `nonmeasurablePolicyConstraint`. -/
@[simp, grind =]
theorem mem_nonmeasurablePolicyConstraint_iff {s : unitInterval} {x : ℝ} :
    x ∈ nonmeasurablePolicyConstraint s ↔
      x = 0 ∨ (s ∈ bernsteinUnitIntervalSet ∧ x = 1) ∨
        (s ∉ bernsteinUnitIntervalSet ∧ x = 2) := by
  by_cases hs : s ∈ bernsteinUnitIntervalSet
  · rw [nonmeasurablePolicyConstraint_of_mem hs]
    simp [hs]
  · rw [nonmeasurablePolicyConstraint_of_notMem hs]
    simp [hs]

/-- The action `0` is feasible in `nonmeasurablePolicyConstraint s` for every state `s`. -/
theorem zero_mem_nonmeasurablePolicyConstraint (s : unitInterval) :
    (0 : ℝ) ∈ nonmeasurablePolicyConstraint s :=
  mem_nonmeasurablePolicyConstraint_iff.mpr (Or.inl rfl)

/-- The action `1` belongs to `nonmeasurablePolicyConstraint s` iff `s ∈ bernsteinUnitIntervalSet`.
-/
theorem one_mem_nonmeasurablePolicyConstraint_iff {s : unitInterval} :
    (1 : ℝ) ∈ nonmeasurablePolicyConstraint s ↔ s ∈ bernsteinUnitIntervalSet := by
  rw [mem_nonmeasurablePolicyConstraint_iff]
  norm_num

/-- The action `2` belongs to `nonmeasurablePolicyConstraint s` iff `s ∉ bernsteinUnitIntervalSet`.
-/
theorem two_mem_nonmeasurablePolicyConstraint_iff {s : unitInterval} :
    (2 : ℝ) ∈ nonmeasurablePolicyConstraint s ↔ s ∉ bernsteinUnitIntervalSet := by
  rw [mem_nonmeasurablePolicyConstraint_iff]
  norm_num

/-- The correspondence `nonmeasurablePolicyConstraint` admits a deterministic measurable selector
(witnessed by the constant zero selector `ψ(s) = 0`). -/
theorem hasMeasurableChoice_nonmeasurablePolicyConstraint :
    HasMeasurableChoice nonmeasurablePolicyConstraint := by
  rw [hasMeasurableChoice_iff]
  exact ⟨fun _ ↦ 0, measurable_const, zero_mem_nonmeasurablePolicyConstraint⟩

/-- The correspondence `nonmeasurablePolicyConstraint` has nonempty fibers uniformly bounded in
`[0, 2]`. -/
theorem isBoundedNonemptyConstraint_nonmeasurablePolicyConstraint :
    IsBoundedNonemptyConstraint nonmeasurablePolicyConstraint := by
  rw [isBoundedNonemptyConstraint_iff]
  refine ⟨Set.Icc (0 : ℝ) 2, Metric.isBounded_Icc 0 2, fun s ↦ ?_⟩
  refine ⟨⟨0, zero_mem_nonmeasurablePolicyConstraint s⟩, fun x hx ↦ ?_⟩
  rcases mem_nonmeasurablePolicyConstraint_iff.mp hx with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [Set.mem_Icc]

/-- The constraint graph `{(s, x) : unitInterval × ℝ | x ∈ nonmeasurablePolicyConstraint s}` is not
product-measurable. -/
theorem not_isMeasurableConstraintGraph_nonmeasurablePolicyConstraint :
    ¬ IsMeasurableConstraintGraph nonmeasurablePolicyConstraint := by
  intro hC
  have hmeas : MeasurableSet {s : unitInterval | (1 : ℝ) ∈ nonmeasurablePolicyConstraint s} :=
    hC.measurableSet_mem measurable_id measurable_const
  have heq : {s : unitInterval | (1 : ℝ) ∈ nonmeasurablePolicyConstraint s} =
      bernsteinUnitIntervalSet := by
    ext s
    exact one_mem_nonmeasurablePolicyConstraint_iff
  rw [heq] at hmeas
  exact not_measurableSet_bernsteinUnitIntervalSet hmeas

/-- Event $D_k = \{\omega \in [0, 1]^{\mathbb{N}} : S_k(\omega) \in A\}$ at channel step `k : ℕ`. -/
def coordBernsteinEvent (k : ℕ) : Set (ℕ → unitInterval) :=
  {ω : ℕ → unitInterval | canonicalChannelState k ω ∈ bernsteinUnitIntervalSet}

/-- Definitional unfolding of `coordBernsteinEvent`. -/
theorem coordBernsteinEvent_def (k : ℕ) :
    coordBernsteinEvent k =
      {ω : ℕ → unitInterval | canonicalChannelState k ω ∈ bernsteinUnitIntervalSet} :=
  rfl

/-- Membership characterization for `coordBernsteinEvent`. -/
@[simp, grind =]
theorem mem_coordBernsteinEvent_iff {k : ℕ} {ω : ℕ → unitInterval} :
    ω ∈ coordBernsteinEvent k ↔ canonicalChannelState k ω ∈ bernsteinUnitIntervalSet :=
  Iff.rfl

/-- Tonelli fiber-slicing helper: if every Borel subset of `A ⊆ unitInterval` has Lebesgue measure
`0`, then every product-measurable subset `Z ⊆ {ω | canonicalChannelState k ω ∈ A}` has
`canonicalSampleMeasure Z = 0`. -/
private theorem canonicalSampleMeasure_eq_zero_of_forall_fiber_zero
    {k : ℕ} {A : Set unitInterval}
    (hA : ∀ {B : Set unitInterval}, MeasurableSet B → B ⊆ A →
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval) B = 0)
    {Z : Set (ℕ → unitInterval)} (hZ : MeasurableSet Z)
    (hsub : ∀ ω ∈ Z, canonicalChannelState k ω ∈ A) :
    canonicalSampleMeasure Z = 0 := by
  let S : Set ℕ := {k + 1}
  let T : Set ℕ := Sᶜ
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let φ : (ℕ → unitInterval) → unitInterval × (T → unitInterval) :=
    fun ω ↦ (ω (k + 1), T.domRestrict ω)
  let ψ : unitInterval × (T → unitInterval) → (ℕ → unitInterval) :=
    fun p n ↦ if hn : n = k + 1 then p.1 else p.2 ⟨n, hn⟩
  have hφ : Measurable φ :=
    (measurable_pi_apply (k + 1)).prodMk (Set.measurable_restrict T)
  have hψ : Measurable ψ := by
    refine Measurable.of_eval fun n ↦ ?_
    by_cases hn : n = k + 1
    · simp only [ψ, hn, ↓reduceDIte]
      exact measurable_fst
    · simp only [ψ, hn, ↓reduceDIte]
      exact (measurable_pi_apply (⟨n, hn⟩ : ↥T)).comp measurable_snd
  have hψφ : ∀ ω : ℕ → unitInterval, ψ (φ ω) = ω := by
    intro ω
    ext n
    by_cases hn : n = k + 1
    · subst hn
      simp [ψ, φ]
    · simp [ψ, φ, hn]
  have hind : ProbabilityTheory.IndepFun (fun ω : ℕ → unitInterval ↦ ω (k + 1))
      (fun ω : ℕ → unitInterval ↦ T.domRestrict ω) canonicalSampleMeasure := by
    rw [canonicalSampleMeasure_def]
    have hdom :=
      TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μI)
        (disjoint_compl_right (a := S))
    exact hdom.comp (measurable_pi_apply ⟨k + 1, Set.mem_singleton (k + 1)⟩) measurable_id
  let ν : MeasureTheory.Measure (T → unitInterval) :=
    canonicalSampleMeasure.map (fun ω ↦ T.domRestrict ω)
  have _ : MeasureTheory.IsProbabilityMeasure ν :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      (Set.measurable_restrict T).aemeasurable).mpr inferInstance
  have hmap_φ : canonicalSampleMeasure.map φ = μI.prod ν := by
    rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply (k + 1)).aemeasurable
      (Set.measurable_restrict T).aemeasurable]
    congr 1
    exact (isUniformUnitInterval_canonicalChannelState k).map_eq
  let E : Set (unitInterval × (T → unitInterval)) := ψ ⁻¹' Z
  have hE : MeasurableSet E := hZ.preimage hψ
  have hpre : φ ⁻¹' E = Z := by
    ext ω
    simp [E, hψφ ω]
  calc canonicalSampleMeasure Z
      = canonicalSampleMeasure (φ ⁻¹' E) := by rw [hpre]
    _ = (canonicalSampleMeasure.map φ) E :=
        (MeasureTheory.Measure.map_apply hφ hE).symm
    _ = (μI.prod ν) E := by rw [hmap_φ]
    _ = ∫⁻ y, μI ((fun u ↦ (u, y)) ⁻¹' E) ∂ν :=
        MeasureTheory.Measure.prod_apply_symm hE
    _ = ∫⁻ _, 0 ∂ν := by
        refine MeasureTheory.lintegral_congr fun y ↦ ?_
        have hFy_meas : MeasurableSet ((fun u ↦ (u, y)) ⁻¹' E) :=
          hE.preimage (measurable_id.prodMk measurable_const)
        refine hA hFy_meas fun u hu ↦ ?_
        have hmemZ : ψ (u, y) ∈ Z := hu
        have hstate : canonicalChannelState k (ψ (u, y)) = u := by
          simp [canonicalChannelState, ψ]
        exact hstate ▸ hsub (ψ (u, y)) hmemZ
    _ = 0 := MeasureTheory.lintegral_zero

/-- Every product-measurable subset `Z ⊆ coordBernsteinEvent k` has `canonicalSampleMeasure Z = 0`.
-/
theorem canonicalSampleMeasure_eq_zero_of_subset_coordBernsteinEvent
    {k : ℕ} {Z : Set (ℕ → unitInterval)} (hZ : MeasurableSet Z)
    (hsub : Z ⊆ coordBernsteinEvent k) :
    canonicalSampleMeasure Z = 0 :=
  canonicalSampleMeasure_eq_zero_of_forall_fiber_zero
    volume_eq_zero_of_measurableSet_subset_bernsteinUnitIntervalSet hZ
    fun _ hω ↦ mem_coordBernsteinEvent_iff.mp (hsub hω)

/-- Every product-measurable subset `Z ⊆ (coordBernsteinEvent k)ᶜ` has
`canonicalSampleMeasure Z = 0`. -/
theorem canonicalSampleMeasure_eq_zero_of_subset_compl_coordBernsteinEvent
    {k : ℕ} {Z : Set (ℕ → unitInterval)} (hZ : MeasurableSet Z)
    (hsub : Z ⊆ (coordBernsteinEvent k)ᶜ) :
    canonicalSampleMeasure Z = 0 :=
  canonicalSampleMeasure_eq_zero_of_forall_fiber_zero
    volume_eq_zero_of_measurableSet_subset_compl_bernsteinUnitIntervalSet hZ
    fun _ hω ↦ hsub hω

/-- For every `k : ℕ`, `coordBernsteinEvent k` is not product-measurable in `ℕ → unitInterval`. -/
theorem not_measurableSet_coordBernsteinEvent (k : ℕ) :
    ¬ MeasurableSet (coordBernsteinEvent k) := by
  intro hmeas
  have h1 := canonicalSampleMeasure_eq_zero_of_subset_coordBernsteinEvent hmeas Set.Subset.rfl
  have h2 :=
    canonicalSampleMeasure_eq_zero_of_subset_compl_coordBernsteinEvent hmeas.compl Set.Subset.rfl
  have hsum := MeasureTheory.measure_add_measure_compl hmeas (μ := canonicalSampleMeasure)
  rw [h1, h2, add_zero, MeasureTheory.measure_univ] at hsum
  exact zero_ne_one hsum

/-! ### Time-average separation between measurable and nonmeasurable policies -/

/-- Any single-step measurable random variable `Xk : (ℕ → unitInterval) → ℝ` satisfying
`Xk ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)` everywhere vanishes almost
surely under `canonicalSampleMeasure`. -/
theorem ae_eq_zero_of_measurable_mem_nonmeasurablePolicyConstraint
    {k : ℕ} {Xk : (ℕ → unitInterval) → ℝ} (hXk : Measurable Xk)
    (hmem : ∀ ω, Xk ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)) :
    Xk =ᵐ[canonicalSampleMeasure] 0 := by
  let E₁ : Set (ℕ → unitInterval) := Xk ⁻¹' {(1 : ℝ)}
  let E₂ : Set (ℕ → unitInterval) := Xk ⁻¹' {(2 : ℝ)}
  have hE₁_meas : MeasurableSet E₁ := hXk (measurableSet_singleton 1)
  have hE₂_meas : MeasurableSet E₂ := hXk (measurableSet_singleton 2)
  have hE₁_zero : canonicalSampleMeasure E₁ = 0 := by
    refine canonicalSampleMeasure_eq_zero_of_subset_coordBernsteinEvent
      (k := k) hE₁_meas fun ω hω ↦ ?_
    have h1 : (1 : ℝ) ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω) := by
      have hX1 : Xk ω = 1 := hω
      exact hX1 ▸ hmem ω
    exact mem_coordBernsteinEvent_iff.mpr (one_mem_nonmeasurablePolicyConstraint_iff.mp h1)
  have hE₂_zero : canonicalSampleMeasure E₂ = 0 := by
    refine canonicalSampleMeasure_eq_zero_of_subset_compl_coordBernsteinEvent
      (k := k) hE₂_meas fun ω hω ↦ ?_
    have h2 : (2 : ℝ) ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω) := by
      have hX2 : Xk ω = 2 := hω
      exact hX2 ▸ hmem ω
    exact mt mem_coordBernsteinEvent_iff.mp (two_mem_nonmeasurablePolicyConstraint_iff.mp h2)
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun ω hω ↦ ?_)
    (MeasureTheory.measure_union_null hE₁_zero hE₂_zero)
  rcases mem_nonmeasurablePolicyConstraint_iff.mp (hmem ω) with h0 | ⟨-, h1⟩ | ⟨-, h2⟩
  · exact False.elim (hω h0)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Every measurable policy sequence `X : ℕ → (ℕ → unitInterval) → ℝ` satisfying
`X k ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)` everywhere satisfies
`X k =ᵐ[canonicalSampleMeasure] 0` at every step `k : ℕ`. -/
theorem ae_eq_zero_of_measurable_policy
    {X : ℕ → (ℕ → unitInterval) → ℝ} (hX : ∀ k, Measurable (X k))
    (hmem : ∀ k ω, X k ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)) (k : ℕ) :
    X k =ᵐ[canonicalSampleMeasure] 0 :=
  ae_eq_zero_of_measurable_mem_nonmeasurablePolicyConstraint (hX k) (hmem k)

/-- Every causally measurable policy sequence `X` (with respect to `canonicalChannelState` and any
sub-$\sigma$-algebra `G` of the product $\sigma$-algebra) feasible for
`nonmeasurablePolicyConstraint` vanishes almost surely at every step `k : ℕ`. -/
theorem ae_eq_zero_of_causalMeasurable_policy
    {G : MeasurableSpace (ℕ → unitInterval)}
    (hG : G ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → unitInterval)))
    {X : ℕ → (ℕ → unitInterval) → ℝ}
    (hX : IsCausalMeasurable canonicalChannelState G X)
    (hmem : ∀ k ω, X k ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)) (k : ℕ) :
    X k =ᵐ[canonicalSampleMeasure] 0 := by
  have hX_meas : ∀ j, @Measurable (ℕ → unitInterval) ℝ MeasurableSpace.pi _ (X j) := by
    intro j
    have hle : causalSigma canonicalChannelState G j ≤ MeasurableSpace.pi := by
      rw [causalSigma_def]
      exact sup_le (iSup_le fun i ↦ (measurable_canonicalChannelState i.1).comap_le) hG
    exact (isCausalMeasurable_iff.mp hX j).mono hle le_rfl
  exact ae_eq_zero_of_measurable_policy hX_meas hmem k

/-- For every measurable policy `X` feasible for `nonmeasurablePolicyConstraint`, the Cesàro time
averages `((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω` converge to `0` almost surely under
`canonicalSampleMeasure`. -/
theorem ae_tendsto_cesaro_zero_of_measurable_policy
    {X : ℕ → (ℕ → unitInterval) → ℝ} (hX : ∀ k, Measurable (X k))
    (hmem : ∀ k ω, X k ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)) :
    ∀ᵐ ω ∂canonicalSampleMeasure,
      Filter.Tendsto
        (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω)
        Filter.atTop (nhds 0) := by
  have hall : ∀ᵐ ω ∂canonicalSampleMeasure, ∀ i : ℕ, X i ω = 0 :=
    MeasureTheory.ae_all_iff.mpr (ae_eq_zero_of_measurable_policy hX hmem)
  filter_upwards [hall] with ω hω
  simp only [hω, Finset.sum_const_zero, mul_zero]
  exact tendsto_const_nhds

/-- Horizon-`k` Cesàro time-average convergence `(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω → 0`
almost surely for every measurable policy `X` feasible for `nonmeasurablePolicyConstraint`. -/
theorem ae_tendsto_cesaro_range_zero_of_measurable_policy
    {X : ℕ → (ℕ → unitInterval) → ℝ} (hX : ∀ k, Measurable (X k))
    (hmem : ∀ k ω, X k ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)) :
    ∀ᵐ ω ∂canonicalSampleMeasure,
      Filter.Tendsto
        (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω)
        Filter.atTop (nhds 0) := by
  have hall : ∀ᵐ ω ∂canonicalSampleMeasure, ∀ i : ℕ, X i ω = 0 :=
    MeasureTheory.ae_all_iff.mpr (ae_eq_zero_of_measurable_policy hX hmem)
  filter_upwards [hall] with ω hω
  simp only [hω, Finset.sum_const_zero, mul_zero]
  exact tendsto_const_nhds

/-- Nonmeasurable decision policy choosing `1` when `canonicalChannelState k ω` lies in
`bernsteinUnitIntervalSet` and `2` otherwise. -/
noncomputable def nonmeasurableSuperiorPolicy (k : ℕ) (ω : ℕ → unitInterval) : ℝ := by
  classical
  exact if canonicalChannelState k ω ∈ bernsteinUnitIntervalSet then 1 else 2

/-- Definitional unfolding of `nonmeasurableSuperiorPolicy`. -/
theorem nonmeasurableSuperiorPolicy_def (k : ℕ) (ω : ℕ → unitInterval) :
    nonmeasurableSuperiorPolicy k ω = by
      classical
      exact if canonicalChannelState k ω ∈ bernsteinUnitIntervalSet then 1 else 2 :=
  rfl

/-- Evaluation of `nonmeasurableSuperiorPolicy` when the channel state lies in
`bernsteinUnitIntervalSet`. -/
theorem nonmeasurableSuperiorPolicy_of_mem {k : ℕ} {ω : ℕ → unitInterval}
    (hω : canonicalChannelState k ω ∈ bernsteinUnitIntervalSet) :
    nonmeasurableSuperiorPolicy k ω = 1 := by
  classical
  rw [nonmeasurableSuperiorPolicy_def]
  split_ifs
  rfl

/-- Evaluation of `nonmeasurableSuperiorPolicy` when the channel state lies outside
`bernsteinUnitIntervalSet`. -/
theorem nonmeasurableSuperiorPolicy_of_notMem {k : ℕ} {ω : ℕ → unitInterval}
    (hω : canonicalChannelState k ω ∉ bernsteinUnitIntervalSet) :
    nonmeasurableSuperiorPolicy k ω = 2 := by
  classical
  rw [nonmeasurableSuperiorPolicy_def]
  split_ifs
  rfl

/-- The policy `nonmeasurableSuperiorPolicy` satisfies
`nonmeasurableSuperiorPolicy k ω ∈ nonmeasurablePolicyConstraint (canonicalChannelState k ω)` for
every `k` and every sample path `ω`. -/
theorem nonmeasurableSuperiorPolicy_mem_constraint (k : ℕ) (ω : ℕ → unitInterval) :
    nonmeasurableSuperiorPolicy k ω ∈
      nonmeasurablePolicyConstraint (canonicalChannelState k ω) := by
  by_cases hω : canonicalChannelState k ω ∈ bernsteinUnitIntervalSet
  · rw [nonmeasurableSuperiorPolicy_of_mem hω]
    exact one_mem_nonmeasurablePolicyConstraint_iff.mpr hω
  · rw [nonmeasurableSuperiorPolicy_of_notMem hω]
    exact two_mem_nonmeasurablePolicyConstraint_iff.mpr hω

/-- Pointwise lower bound `1 ≤ nonmeasurableSuperiorPolicy k ω` for all `k` and `ω`. -/
theorem one_le_nonmeasurableSuperiorPolicy (k : ℕ) (ω : ℕ → unitInterval) :
    1 ≤ nonmeasurableSuperiorPolicy k ω := by
  by_cases hω : canonicalChannelState k ω ∈ bernsteinUnitIntervalSet
  · rw [nonmeasurableSuperiorPolicy_of_mem hω]
  · rw [nonmeasurableSuperiorPolicy_of_notMem hω]
    norm_num

/-- Pointwise upper bound `nonmeasurableSuperiorPolicy k ω ≤ 2` for all `k` and `ω`. -/
theorem nonmeasurableSuperiorPolicy_le_two (k : ℕ) (ω : ℕ → unitInterval) :
    nonmeasurableSuperiorPolicy k ω ≤ 2 := by
  by_cases hω : canonicalChannelState k ω ∈ bernsteinUnitIntervalSet
  · rw [nonmeasurableSuperiorPolicy_of_mem hω]
    norm_num
  · rw [nonmeasurableSuperiorPolicy_of_notMem hω]

/-- Combined pointwise interval bounds `1 ≤ nonmeasurableSuperiorPolicy k ω ≤ 2`. -/
theorem nonmeasurableSuperiorPolicy_bounds (k : ℕ) (ω : ℕ → unitInterval) :
    1 ≤ nonmeasurableSuperiorPolicy k ω ∧ nonmeasurableSuperiorPolicy k ω ≤ 2 :=
  ⟨one_le_nonmeasurableSuperiorPolicy k ω, nonmeasurableSuperiorPolicy_le_two k ω⟩

/-- At every step `k : ℕ`, `nonmeasurableSuperiorPolicy k` is nonmeasurable on `ℕ → unitInterval`.
-/
theorem not_measurable_nonmeasurableSuperiorPolicy (k : ℕ) :
    ¬ Measurable (nonmeasurableSuperiorPolicy k) := by
  intro hmeas
  have hpre : nonmeasurableSuperiorPolicy k ⁻¹' {(1 : ℝ)} = coordBernsteinEvent k := by
    ext ω
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_coordBernsteinEvent_iff]
    by_cases hω : canonicalChannelState k ω ∈ bernsteinUnitIntervalSet
    · rw [nonmeasurableSuperiorPolicy_of_mem hω]
      exact ⟨fun _ ↦ hω, fun _ ↦ rfl⟩
    · rw [nonmeasurableSuperiorPolicy_of_notMem hω]
      exact ⟨fun h21 ↦ False.elim (by norm_num at h21), fun hmem ↦ False.elim (hω hmem)⟩
  exact not_measurableSet_coordBernsteinEvent k (hpre ▸ hmeas (measurableSet_singleton 1))

/-- Every `(k + 1)`-step Cesàro average of `nonmeasurableSuperiorPolicy` is at least `1`. -/
theorem one_le_cesaro_nonmeasurableSuperiorPolicy (k : ℕ) (ω : ℕ → unitInterval) :
    1 ≤ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : (k : ℝ) + 1 ≤ ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω := by
    calc (k : ℝ) + 1
        = ∑ _ ∈ Finset.range (k + 1), (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω :=
          Finset.sum_le_sum fun i _ ↦ one_le_nonmeasurableSuperiorPolicy i ω
  exact (le_inv_mul_iff₀ hpos).mpr (by linarith)

/-- Every `(k + 1)`-step Cesàro average of `nonmeasurableSuperiorPolicy` is at most `2`. -/
theorem cesaro_nonmeasurableSuperiorPolicy_le_two (k : ℕ) (ω : ℕ → unitInterval) :
    ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω ≤ 2 := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω ≤
      2 * ((k : ℝ) + 1) := by
    calc ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω
        ≤ ∑ _ ∈ Finset.range (k + 1), (2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ nonmeasurableSuperiorPolicy_le_two i ω
      _ = 2 * ((k : ℝ) + 1) := by
          simp [mul_comm]
  exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

/-- For every `k ≥ 1`, the `k`-step Cesàro average of `nonmeasurableSuperiorPolicy` is at least `1`.
-/
theorem one_le_cesaro_range_nonmeasurableSuperiorPolicy {k : ℕ} (hk : 1 ≤ k)
    (ω : ℕ → unitInterval) :
    1 ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, nonmeasurableSuperiorPolicy i ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.cast_add] using one_le_cesaro_nonmeasurableSuperiorPolicy m ω

/-- For every `k : ℕ`, the `k`-step Cesàro average of `nonmeasurableSuperiorPolicy` is at most `2`.
-/
theorem cesaro_range_nonmeasurableSuperiorPolicy_le_two (k : ℕ) (ω : ℕ → unitInterval) :
    (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, nonmeasurableSuperiorPolicy i ω ≤ 2 := by
  rcases k with _ | m
  · simp
  · simpa [Nat.cast_add] using cesaro_nonmeasurableSuperiorPolicy_le_two m ω

/-- Upper boundedness of the `(k + 1)`-step Cesàro averages of `nonmeasurableSuperiorPolicy` along
`Filter.atTop` (guarding `Filter.liminf`). -/
theorem isBoundedUnder_le_cesaro_nonmeasurableSuperiorPolicy (ω : ℕ → unitInterval) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω) :=
  Filter.isBoundedUnder_of ⟨2, fun k ↦ cesaro_nonmeasurableSuperiorPolicy_le_two k ω⟩

/-- Lower boundedness of the `(k + 1)`-step Cesàro averages of `nonmeasurableSuperiorPolicy` along
`Filter.atTop` (guarding `Filter.liminf`). -/
theorem isBoundedUnder_ge_cesaro_nonmeasurableSuperiorPolicy (ω : ℕ → unitInterval) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω) :=
  Filter.isBoundedUnder_of ⟨1, fun k ↦ one_le_cesaro_nonmeasurableSuperiorPolicy k ω⟩

/-- On every sample path `ω`, the `Filter.liminf` of the `(k + 1)`-step Cesàro averages of
`nonmeasurableSuperiorPolicy` is at least `1`. -/
theorem one_le_liminf_cesaro_nonmeasurableSuperiorPolicy (ω : ℕ → unitInterval) :
    (1 : ℝ) ≤ Filter.liminf
      (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), nonmeasurableSuperiorPolicy i ω)
      Filter.atTop :=
  Filter.le_liminf_of_le (isBoundedUnder_le_cesaro_nonmeasurableSuperiorPolicy ω).isCobounded_ge
    (Filter.Eventually.of_forall fun k ↦ one_le_cesaro_nonmeasurableSuperiorPolicy k ω)

/-- Upper boundedness of the `k`-step Cesàro averages of `nonmeasurableSuperiorPolicy` along
`Filter.atTop` (guarding `Filter.liminf`). -/
theorem isBoundedUnder_le_cesaro_range_nonmeasurableSuperiorPolicy (ω : ℕ → unitInterval) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, nonmeasurableSuperiorPolicy i ω) :=
  Filter.isBoundedUnder_of ⟨2, fun k ↦ cesaro_range_nonmeasurableSuperiorPolicy_le_two k ω⟩

/-- Lower boundedness of the `k`-step Cesàro averages of `nonmeasurableSuperiorPolicy` along
`Filter.atTop` (guarding `Filter.liminf`). -/
theorem isBoundedUnder_ge_cesaro_range_nonmeasurableSuperiorPolicy (ω : ℕ → unitInterval) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, nonmeasurableSuperiorPolicy i ω) := by
  refine ⟨1, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact one_le_cesaro_range_nonmeasurableSuperiorPolicy hk ω

/-- On every sample path `ω`, the `Filter.liminf` of the `k`-step Cesàro averages of
`nonmeasurableSuperiorPolicy` is at least `1`. -/
theorem one_le_liminf_cesaro_range_nonmeasurableSuperiorPolicy (ω : ℕ → unitInterval) :
    (1 : ℝ) ≤ Filter.liminf
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, nonmeasurableSuperiorPolicy i ω)
      Filter.atTop := by
  refine Filter.le_liminf_of_le
    (isBoundedUnder_le_cesaro_range_nonmeasurableSuperiorPolicy ω).isCobounded_ge ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact one_le_cesaro_range_nonmeasurableSuperiorPolicy hk ω

/-- Unconditional summary of the nonmeasurable-policy counterexample: on
`(ℕ → unitInterval, canonicalSampleMeasure)` with i.i.d. uniform channel states
`canonicalChannelState` and independent uniform randomization `canonicalRandVar`, there exists a
bounded nonempty constraint correspondence `C : unitInterval → Set ℝ` admitting a deterministic
measurable selector (but lacking a measurable constraint graph) such that every measurable policy
`X` with `X k ω ∈ C (canonicalChannelState k ω)` has Cesàro time averages converging almost surely
to `0`, whereas a nonmeasurable policy `X_sup` satisfies `X_sup k ω ∈ C (canonicalChannelState k ω)`
and achieves `liminf` Cesàro time average at least `1` everywhere. -/
theorem exists_nonmeasurable_policy_outperforming_measurable_policies :
    ∃ (C : unitInterval → Set ℝ) (X_sup : ℕ → (ℕ → unitInterval) → ℝ),
      HasMeasurableChoice C ∧
      IsBoundedNonemptyConstraint C ∧
      ¬ IsMeasurableConstraintGraph C ∧
      (∀ X : ℕ → (ℕ → unitInterval) → ℝ,
        (∀ k, Measurable (X k)) →
        (∀ k ω, X k ω ∈ C (canonicalChannelState k ω)) →
        (∀ k, X k =ᵐ[canonicalSampleMeasure] 0) ∧
        ∀ᵐ ω ∂canonicalSampleMeasure,
          Filter.Tendsto
            (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω)
            Filter.atTop (nhds 0)) ∧
      (∀ k, ¬ Measurable (X_sup k)) ∧
      (∀ k ω, X_sup k ω ∈ C (canonicalChannelState k ω)) ∧
      (∀ ω, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), X_sup i ω)) ∧
      (∀ ω, Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), X_sup i ω)) ∧
      (∀ ω, (1 : ℝ) ≤ Filter.liminf
        (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), X_sup i ω)
        Filter.atTop) :=
  ⟨nonmeasurablePolicyConstraint, nonmeasurableSuperiorPolicy,
    hasMeasurableChoice_nonmeasurablePolicyConstraint,
    isBoundedNonemptyConstraint_nonmeasurablePolicyConstraint,
    not_isMeasurableConstraintGraph_nonmeasurablePolicyConstraint,
    fun _ hX hmem ↦
      ⟨ae_eq_zero_of_measurable_policy hX hmem,
        ae_tendsto_cesaro_zero_of_measurable_policy hX hmem⟩,
    not_measurable_nonmeasurableSuperiorPolicy,
    nonmeasurableSuperiorPolicy_mem_constraint,
    isBoundedUnder_le_cesaro_nonmeasurableSuperiorPolicy,
    isBoundedUnder_ge_cesaro_nonmeasurableSuperiorPolicy,
    one_le_liminf_cesaro_nonmeasurableSuperiorPolicy⟩

/-! ### Borel subset of `[0, 1]^2` without measurable selector and randomized choice -/

/-- Baire space `ℕ → ℕ` is uncountable. -/
private theorem not_countable_baire : ¬ Countable (ℕ → ℕ) := by
  intro hcnt
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hg (fun k ↦ g k k + 1)
  have hdiag : g n n = g n n + 1 := congr_fun hn n
  omega

/-- The product space `Bool × (ℕ → ℕ)` is uncountable. -/
private theorem not_countable_bool_prod_baire : ¬ Countable (Bool × (ℕ → ℕ)) := by
  intro hcnt
  exact not_countable_baire
    (Function.Injective.countable (f := fun x : ℕ → ℕ ↦ (false, x))
      fun _ _ h ↦ (Prod.mk.inj h).2)

/-- Witness relation for non-well-foundedness of a Borel code `d : ℕ → ℕ`, consisting of pairs
`(d, α)` where `α` traces an infinite `0`-labeled path from some node `u : List ℕ`. -/
private def baireNonCodePathRel : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  ⋃ u : List ℕ, ⋂ n : ℕ,
    {p : (ℕ → ℕ) × (ℕ → ℕ) |
      p.1 (Encodable.encode (Descriptive.borelCodePathFrom u p.2 n)) = 0}

private theorem measurableSet_baireNonCodePathRel :
    MeasurableSet baireNonCodePathRel := by
  refine MeasurableSet.iUnion fun u ↦ MeasurableSet.iInter fun n ↦ ?_
  have hcont : Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦
      p.1 (Encodable.encode (Descriptive.borelCodePathFrom u p.2 n))) :=
    Descriptive.continuous_eval_nat.comp
      (continuous_fst.prodMk
        ((Descriptive.continuous_encode_borelCodePathFrom u n).comp continuous_snd))
  exact ((isClosed_discrete ({0} : Set ℕ)).preimage hcont).measurableSet

private theorem exists_baireNonCodePathRel_iff_notMem_borelCodeSet {d : ℕ → ℕ} :
    (∃ α : ℕ → ℕ, (d, α) ∈ baireNonCodePathRel) ↔ d ∉ Descriptive.borelCodeSet := by
  rw [Descriptive.mem_borelCodeSet_iff_forall_not_exists_path]
  simp only [baireNonCodePathRel, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  push Not
  exact exists_comm

/-- Diagonal Borel-code evaluation witness set `{(d, w) | IsBorelCodeWitness (ℕ → ℕ) d d w}` on
`(ℕ → ℕ) × (ℕ → ℕ)`. -/
private def baireDiagWitnessSet : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p : (ℕ → ℕ) × (ℕ → ℕ) | Descriptive.IsBorelCodeWitness (ℕ → ℕ) p.1 p.1 p.2}

private theorem measurableSet_baireDiagWitnessSet :
    MeasurableSet baireDiagWitnessSet := by
  let S₀ (u : List ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    {p | p.1 (Encodable.encode u) = 0}
  let Weq (u : List ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    {p | p.2 (Encodable.encode u) = 0}
  let Wne (u : List ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) := (Weq u)ᶜ
  let C (u : List ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    ⋃ i : ℕ, Weq (u ++ [i])
  let B (u : List ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    ⋃ k : ℕ,
      {p | p.1 (Encodable.encode u) = k + 1} ∩
        (Prod.fst ⁻¹' Descriptive.countableBasisEnum (ℕ → ℕ) k)
  have hS₀ (u : List ℕ) : MeasurableSet (S₀ u) :=
    (measurableSet_singleton 0).preimage
      ((measurable_pi_apply (Encodable.encode u)).comp measurable_fst)
  have hWeq (u : List ℕ) : MeasurableSet (Weq u) :=
    (measurableSet_singleton 0).preimage
      ((measurable_pi_apply (Encodable.encode u)).comp measurable_snd)
  have hWne (u : List ℕ) : MeasurableSet (Wne u) := (hWeq u).compl
  have hC (u : List ℕ) : MeasurableSet (C u) :=
    MeasurableSet.iUnion fun i ↦ hWeq (u ++ [i])
  have hB (u : List ℕ) : MeasurableSet (B u) := by
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
    · exact (measurableSet_singleton (k + 1)).preimage
        ((measurable_pi_apply (Encodable.encode u)).comp measurable_fst)
    · exact (Descriptive.isOpen_countableBasisEnum (Z := ℕ → ℕ) k).measurableSet.preimage
        measurable_fst
  have heq : baireDiagWitnessSet =
      ⋂ u : List ℕ,
        ((S₀ u)ᶜ ∪ (((Wne u)ᶜ ∪ C u) ∩ (Wne u ∪ (C u)ᶜ))) ∩
        (S₀ u ∪ (((Wne u)ᶜ ∪ B u) ∩ (Wne u ∪ (B u)ᶜ))) := by
    ext ⟨d, w⟩
    simp only [baireDiagWitnessSet, Descriptive.isBorelCodeWitness_iff, S₀, Wne, Weq, C, B,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_preimage, not_not]
    refine forall_congr' fun u ↦ ?_
    have hB_iff : (∃ k : ℕ, d (Encodable.encode u) = k + 1 ∧
        d ∈ Descriptive.countableBasisEnum (ℕ → ℕ) k) ↔
          d (Encodable.encode u) ≠ 0 ∧
            d ∈ Descriptive.countableBasisEnum (ℕ → ℕ) (d (Encodable.encode u) - 1) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, hx⟩
        rw [hk]
        exact ⟨Nat.succ_ne_zero k, hx⟩
      · rintro ⟨hne, hx⟩
        exact ⟨d (Encodable.encode u) - 1, (Nat.succ_pred_eq_of_ne_zero hne).symm, hx⟩
    rw [hB_iff]
    by_cases h0 : d (Encodable.encode u) = 0 <;> tauto
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ ?_
  exact (((hS₀ u).compl.union (((hWne u).compl.union (hC u)).inter
      ((hWne u).union (hC u).compl))).inter
    ((hS₀ u).union (((hWne u).compl.union (hB u)).inter
      ((hWne u).union (hB u).compl))))

/-- Borel subset of `(ℕ → ℕ) × (Bool × (ℕ → ℕ))` with full first projection and no Borel measurable
selector, constructed by diagonalizing separated universal $\boldsymbol{\Pi}^1_1$ Borel code
evaluations. -/
private theorem exists_measurableSet_baire_prod_fst_univ_no_measurable_selector :
    ∃ A₀ : Set ((ℕ → ℕ) × (Bool × (ℕ → ℕ))),
      MeasurableSet A₀ ∧
      Prod.fst '' A₀ = Set.univ ∧
      ¬ ∃ ψ₀ : (ℕ → ℕ) → Bool × (ℕ → ℕ), Measurable ψ₀ ∧ ∀ d, (d, ψ₀ d) ∈ A₀ := by
  let rootCode : ℕ := Encodable.encode ([] : List ℕ)
  let A₀ : Set ((ℕ → ℕ) × (Bool × (ℕ → ℕ))) :=
    {p |
      (p.2.1 = false ∧
        ((p.1, p.2.2) ∈ baireNonCodePathRel ∨
          ((p.1, p.2.2) ∈ baireDiagWitnessSet ∧ p.2.2 rootCode ≠ 0))) ∨
      (p.2.1 = true ∧
        (p.1, p.2.2) ∈ baireDiagWitnessSet ∧ p.2.2 rootCode = 0)}
  let pairProj : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) → (ℕ → ℕ) × (ℕ → ℕ) := fun p ↦ (p.1, p.2.2)
  have hpair : Measurable pairProj :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hroot_eq : MeasurableSet {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.2 rootCode = 0} :=
    (measurableSet_singleton 0).preimage
      ((measurable_pi_apply rootCode).comp (measurable_snd.comp measurable_snd))
  have hA₀_meas : MeasurableSet A₀ := by
    change MeasurableSet
      (({p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.1 = false} ∩
          ((pairProj ⁻¹' baireNonCodePathRel) ∪
            ((pairProj ⁻¹' baireDiagWitnessSet) ∩
              {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.2 rootCode = 0}ᶜ))) ∪
        ({p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.1 = true} ∩
          ((pairProj ⁻¹' baireDiagWitnessSet) ∩
            {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.2 rootCode = 0})))
    refine MeasurableSet.union ?_ ?_
    · refine MeasurableSet.inter
        ((measurableSet_singleton false).preimage (measurable_fst.comp measurable_snd)) ?_
      exact (measurableSet_baireNonCodePathRel.preimage hpair).union
        ((measurableSet_baireDiagWitnessSet.preimage hpair).inter hroot_eq.compl)
    · exact ((measurableSet_singleton true).preimage (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_baireDiagWitnessSet.preimage hpair).inter hroot_eq)
  have hA₀_fst : Prod.fst '' A₀ = Set.univ := by
    refine Set.eq_univ_of_forall fun d ↦ ?_
    by_cases hd : d ∈ Descriptive.borelCodeSet
    · let w : ℕ → ℕ := Descriptive.canonicalBorelCodeWitness (ℕ → ℕ) d d
      have hw : (d, w) ∈ baireDiagWitnessSet :=
        Descriptive.isBorelCodeWitness_canonicalBorelCodeWitness hd d
      by_cases h0 : w rootCode = 0
      · exact ⟨(d, (true, w)), Or.inr ⟨rfl, hw, h0⟩, rfl⟩
      · exact ⟨(d, (false, w)), Or.inl ⟨rfl, Or.inr ⟨hw, h0⟩⟩, rfl⟩
    · obtain ⟨α, hα⟩ := exists_baireNonCodePathRel_iff_notMem_borelCodeSet.mpr hd
      exact ⟨(d, (false, α)), Or.inl ⟨rfl, Or.inl hα⟩, rfl⟩
  refine ⟨A₀, hA₀_meas, hA₀_fst, ?_⟩
  rintro ⟨ψ₀, hψ₀_meas, hψ₀_mem⟩
  let B : Set (ℕ → ℕ) := {d : ℕ → ℕ | (ψ₀ d).1 = false}
  have hB_meas : MeasurableSet B :=
    (measurableSet_singleton false).preimage (measurable_fst.comp hψ₀_meas)
  obtain ⟨d₀, hd₀_code, hd₀_sec⟩ :=
    Descriptive.exists_borelCodeSet_borelCodeSection_eq hB_meas.compl
  have hmem₀ := hψ₀_mem d₀
  cases hb : (ψ₀ d₀).1
  · have hd₀_B : d₀ ∈ B := hb
    have hd₀_notEval : d₀ ∉ Descriptive.borelCodeEval (ℕ → ℕ) d₀ [] := by
      rw [← Descriptive.borelCodeSection_def, hd₀_sec]
      exact fun hc ↦ hc hd₀_B
    rcases hmem₀ with ⟨-, hpath | ⟨hwit, hne⟩⟩ | ⟨htrue, -⟩
    · exact exists_baireNonCodePathRel_iff_notMem_borelCodeSet.mp ⟨(ψ₀ d₀).2, hpath⟩ hd₀_code
    · exact hd₀_notEval ((hwit.ne_zero_iff_mem_borelCodeEval hd₀_code []).mp hne)
    · rw [hb] at htrue
      exact Bool.false_ne_true htrue
  · have hd₀_notB : d₀ ∉ B := by
      change (ψ₀ d₀).1 ≠ false
      rw [hb]
      exact Bool.false_ne_true.symm
    have hd₀_eval : d₀ ∈ Descriptive.borelCodeEval (ℕ → ℕ) d₀ [] := by
      rw [← Descriptive.borelCodeSection_def, hd₀_sec]
      exact hd₀_notB
    rcases hmem₀ with ⟨hfalse, -⟩ | ⟨-, hwit, heq0⟩
    · rw [hb] at hfalse
      exact Bool.false_ne_true.symm hfalse
    · exact ((hwit.ne_zero_iff_mem_borelCodeEval hd₀_code []).mpr hd₀_eval) heq0

/-- Existence of a Borel measurable subset `A ⊆ unitInterval × unitInterval` with full first
projection `Prod.fst '' A = Set.univ` and no Borel measurable selector
`ψ : unitInterval → unitInterval` satisfying `∀ s, (s, ψ s) ∈ A`
(Blackwell–Novikov–Sierpiński–Addison). -/
theorem exists_measurableSet_unitInterval_prod_fst_univ_no_measurable_selector :
    ∃ A : Set (unitInterval × unitInterval),
      MeasurableSet A ∧
      Prod.fst '' A = Set.univ ∧
      ¬ ∃ ψ : unitInterval → unitInterval, Measurable ψ ∧ ∀ s, (s, ψ s) ∈ A := by
  obtain ⟨A₀, hA₀_meas, hA₀_fst, hA₀_no⟩ :=
    exists_measurableSet_baire_prod_fst_univ_no_measurable_selector
  let e₁ : (ℕ → ℕ) ≃ᵐ unitInterval :=
    PolishSpace.measurableEquivOfNotCountable not_countable_baire not_countable_unitInterval
  let e₂ : Bool × (ℕ → ℕ) ≃ᵐ unitInterval :=
    PolishSpace.measurableEquivOfNotCountable
      not_countable_bool_prod_baire not_countable_unitInterval
  let e : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) ≃ᵐ unitInterval × unitInterval := e₁.prodCongr e₂
  let A : Set (unitInterval × unitInterval) := e.symm ⁻¹' A₀
  have hA_meas : MeasurableSet A := hA₀_meas.preimage e.symm.measurable
  have hA_fst : Prod.fst '' A = Set.univ := by
    refine Set.eq_univ_of_forall fun s ↦ ?_
    have hmem : e₁.symm s ∈ Prod.fst '' A₀ := by
      rw [hA₀_fst]
      exact Set.mem_univ _
    obtain ⟨⟨d, y⟩, hdyA₀, hd_eq⟩ := hmem
    refine ⟨(s, e₂ y), ?_, rfl⟩
    change (e₁.symm s, e₂.symm (e₂ y)) ∈ A₀
    rw [e₂.symm_apply_apply, ← hd_eq]
    exact hdyA₀
  refine ⟨A, hA_meas, hA_fst, ?_⟩
  rintro ⟨ψ, hψ_meas, hψ_mem⟩
  refine hA₀_no ⟨fun d ↦ e₂.symm (ψ (e₁ d)),
    e₂.symm.measurable.comp (hψ_meas.comp e₁.measurable), fun d ↦ ?_⟩
  have hmem := hψ_mem (e₁ d)
  change (e₁.symm (e₁ d), e₂.symm (ψ (e₁ d))) ∈ A₀ at hmem
  rwa [e₁.symm_apply_apply] at hmem

/-- Vertical-section constraint correspondence `C(s) = {y ∈ unitInterval | (s, y) ∈ A}` associated
with a planar subset `A ⊆ unitInterval × unitInterval`. -/
def noChoiceConstraint (A : Set (unitInterval × unitInterval)) (s : unitInterval) :
    Set unitInterval :=
  {y : unitInterval | (s, y) ∈ A}

/-- Definitional unfolding of `noChoiceConstraint`. -/
theorem noChoiceConstraint_def (A : Set (unitInterval × unitInterval)) (s : unitInterval) :
    noChoiceConstraint A s = {y : unitInterval | (s, y) ∈ A} :=
  rfl

/-- Membership characterization for `noChoiceConstraint`. -/
@[simp, grind =]
theorem mem_noChoiceConstraint_iff {A : Set (unitInterval × unitInterval)}
    {s y : unitInterval} :
    y ∈ noChoiceConstraint A s ↔ (s, y) ∈ A :=
  Iff.rfl

/-- Whenever `A ⊆ unitInterval × unitInterval` is Borel measurable, `noChoiceConstraint A` has a
measurable constraint graph. -/
theorem isMeasurableConstraintGraph_noChoiceConstraint
    {A : Set (unitInterval × unitInterval)} (hA : MeasurableSet A) :
    IsMeasurableConstraintGraph (noChoiceConstraint A) := by
  rw [isMeasurableConstraintGraph_iff]
  exact hA

/-- Whenever `A ⊆ unitInterval × unitInterval` admits no measurable selector,
`noChoiceConstraint A` fails `HasMeasurableChoice`. -/
theorem not_hasMeasurableChoice_noChoiceConstraint
    {A : Set (unitInterval × unitInterval)}
    (hno : ¬ ∃ ψ : unitInterval → unitInterval, Measurable ψ ∧ ∀ s, (s, ψ s) ∈ A) :
    ¬ HasMeasurableChoice (noChoiceConstraint A) := by
  rw [hasMeasurableChoice_iff]
  simpa using hno

/-- If `Prod.fst '' A = Set.univ`, every fiber `noChoiceConstraint A s` is nonempty. -/
theorem nonempty_noChoiceConstraint {A : Set (unitInterval × unitInterval)}
    (hfst : Prod.fst '' A = Set.univ) (s : unitInterval) :
    (noChoiceConstraint A s).Nonempty := by
  have hs : s ∈ Prod.fst '' A := by
    rw [hfst]
    exact Set.mem_univ s
  obtain ⟨⟨s', y⟩, hmem, hs_eq⟩ := hs
  subst hs_eq
  exact ⟨y, hmem⟩

/-- Any subset `A ⊆ unitInterval × unitInterval` with `Prod.fst '' A = Set.univ` is uncountable. -/
theorem not_countable_of_fst_image_eq_univ {A : Set (unitInterval × unitInterval)}
    (hfst : Prod.fst '' A = Set.univ) :
    ¬ A.Countable := by
  intro hcnt
  have huniv : (Set.univ : Set unitInterval).Countable := by
    rw [← hfst]
    exact hcnt.image Prod.fst
  exact not_countable_univ_unitInterval huniv

/-- Every Borel subset `A ⊆ unitInterval × unitInterval` with `Prod.fst '' A = Set.univ` is
measurably isomorphic to `unitInterval`. -/
theorem nonempty_unitInterval_measurableEquiv_of_fst_image_eq_univ
    {A : Set (unitInterval × unitInterval)} (hA : MeasurableSet A)
    (hfst : Prod.fst '' A = Set.univ) :
    Nonempty (unitInterval ≃ᵐ A) := by
  obtain ⟨e⟩ :=
    nonempty_measurableEquiv_unitInterval_of_not_countable hA
      (not_countable_of_fst_image_eq_univ hfst)
  exact ⟨e.symm⟩

/-- When `noChoiceConstraint A` fails `HasMeasurableChoice`, no measurable two-argument kernel
`v : unitInterval × unitInterval → unitInterval` can satisfy `v (s, w) ∈ noChoiceConstraint A s`
everywhere on `unitInterval × unitInterval`. -/
theorem not_forall_mem_noChoiceConstraint_of_measurable
    {A : Set (unitInterval × unitInterval)} (hno : ¬ HasMeasurableChoice (noChoiceConstraint A))
    {v : unitInterval × unitInterval → unitInterval} (hv : Measurable v) :
    ¬ ∀ s w, v (s, w) ∈ noChoiceConstraint A s := by
  intro hall
  refine hno (hasMeasurableChoice_iff.mpr ⟨fun s ↦ v (s, 0), ?_, fun s ↦ hall s 0⟩)
  exact hv.comp (measurable_id.prodMk measurable_const)

/-- For any Borel subset `A ⊆ unitInterval × unitInterval` with full first projection and no
measurable selector, `noChoiceConstraint A` has a measurable graph, fails `HasMeasurableChoice`,
and yet admits on `(ℕ → unitInterval, canonicalSampleMeasure)` an i.i.d. sequence of state-decision
pairs `(S k, X k)` satisfying `X k ω ∈ noChoiceConstraint A (S k ω)` everywhere, together with
measurable kernels `h k` and uniform `[0, 1]` variables `W k` independent of `S k` such that
`X k ω = h k (S k ω, W k ω)` everywhere and `P' {ω' | h k (S' ω', W' ω') ∈ noChoiceConstraint A
(S' ω')} = 1` on every probability space `(Ω', P')` carrying `(S', W')` with the same joint law as
`(S k, W k)`. -/
theorem exists_iid_randomized_representation_of_noChoiceConstraint.{u}
    {A : Set (unitInterval × unitInterval)} (hA : MeasurableSet A)
    (hfst : Prod.fst '' A = Set.univ)
    (hno : ¬ ∃ ψ : unitInterval → unitInterval, Measurable ψ ∧ ∀ s, (s, ψ s) ∈ A) :
    IsMeasurableConstraintGraph (noChoiceConstraint A) ∧
    ¬ HasMeasurableChoice (noChoiceConstraint A) ∧
    ∃ (S X : ℕ → (ℕ → unitInterval) → unitInterval)
      (h : ℕ → unitInterval × unitInterval → unitInterval)
      (W : ℕ → (ℕ → unitInterval) → unitInterval),
      (∀ k, Measurable (S k)) ∧
      (∀ k, Measurable (X k)) ∧
      ProbabilityTheory.iIndepFun (fun k ω ↦ (S k ω, X k ω)) canonicalSampleMeasure ∧
      (∀ j k, ProbabilityTheory.IdentDistrib
        (fun ω ↦ (S j ω, X j ω)) (fun ω ↦ (S k ω, X k ω))
        canonicalSampleMeasure canonicalSampleMeasure) ∧
      (∀ k ω, X k ω ∈ noChoiceConstraint A (S k ω)) ∧
      (∀ k, Measurable (h k)) ∧
      (∀ k, IsUniformUnitInterval (W k) canonicalSampleMeasure) ∧
      (∀ k, ProbabilityTheory.IndepFun (W k) (S k) canonicalSampleMeasure) ∧
      (∀ k ω, X k ω = h k (S k ω, W k ω)) ∧
      (∀ (k : ℕ) (Ω' : Type u) [MeasurableSpace Ω'] (P' : MeasureTheory.Measure Ω')
        [MeasureTheory.IsProbabilityMeasure P'] (S' W' : Ω' → unitInterval),
        Measurable S' → Measurable W' →
        P'.map (fun ω' ↦ (S' ω', W' ω')) =
          canonicalSampleMeasure.map (fun ω ↦ (S k ω, W k ω)) →
        P' {ω' : Ω' | h k (S' ω', W' ω') ∈ noChoiceConstraint A (S' ω')} = 1) := by
  have hgraph : IsMeasurableConstraintGraph (noChoiceConstraint A) :=
    isMeasurableConstraintGraph_noChoiceConstraint hA
  have hno_choice : ¬ HasMeasurableChoice (noChoiceConstraint A) :=
    not_hasMeasurableChoice_noChoiceConstraint hno
  obtain ⟨b⟩ := nonempty_unitInterval_measurableEquiv_of_fst_image_eq_univ hA hfst
  let bVal : unitInterval → unitInterval × unitInterval := Subtype.val ∘ b
  have hbVal : Measurable bVal := measurable_subtype_coe.comp b.measurable
  let S : ℕ → (ℕ → unitInterval) → unitInterval :=
    fun k ω ↦ (bVal (canonicalChannelState k ω)).1
  let X : ℕ → (ℕ → unitInterval) → unitInterval :=
    fun k ω ↦ (bVal (canonicalChannelState k ω)).2
  have hS : ∀ k, Measurable (S k) :=
    fun k ↦ measurable_fst.comp (hbVal.comp (measurable_canonicalChannelState k))
  have hX : ∀ k, Measurable (X k) :=
    fun k ↦ measurable_snd.comp (hbVal.comp (measurable_canonicalChannelState k))
  have hSX_eq : ∀ k : ℕ, (fun ω ↦ (S k ω, X k ω)) = bVal ∘ canonicalChannelState k := by
    intro k
    ext ω <;> rfl
  have hiid_indep : ProbabilityTheory.iIndepFun
      (fun k ω ↦ (S k ω, X k ω)) canonicalSampleMeasure := by
    have hcomp := iIndepFun_canonicalChannelState.comp (fun _ : ℕ ↦ bVal) (fun _ ↦ hbVal)
    exact hcomp
  have hiid_ident : ∀ j k : ℕ, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (S j ω, X j ω)) (fun ω ↦ (S k ω, X k ω))
      canonicalSampleMeasure canonicalSampleMeasure := by
    intro j k
    rw [hSX_eq j, hSX_eq k]
    exact (identDistrib_canonicalChannelState j k).comp hbVal
  have hXC : ∀ k ω, X k ω ∈ noChoiceConstraint A (S k ω) :=
    fun k ω ↦ (b (canonicalChannelState k ω)).2
  have hU_indep : ProbabilityTheory.IndepFun canonicalRandVar
      (fun ω k ↦ (S k ω, X k ω)) canonicalSampleMeasure := by
    have hmap : Measurable
        (fun (z : ℕ → unitInterval) (k : ℕ) ↦ bVal (z k)) :=
      Measurable.of_eval fun k ↦ hbVal.comp (measurable_pi_apply k)
    exact indepFun_canonicalRandVar_canonicalChannelState.comp measurable_id hmap
  obtain ⟨h, W, hh, hW_unif, hW_indep, -, hXh⟩ :=
    exists_seq_eq_measurable_of_indep_uniform canonicalSampleMeasure
      hS hX hXC isUniformUnitInterval_canonicalRandVar hU_indep
  refine ⟨hgraph, hno_choice, S, X, h, W, hS, hX, hiid_indep, hiid_ident, hXC,
    hh, hW_unif, hW_indep, fun k ω ↦ (hXh k ω).1, ?_⟩
  intro k Ω' _ P' _ S' W' hS' hW' hlaw
  let G : Set (unitInterval × unitInterval) :=
    {p : unitInterval × unitInterval | h k p ∈ noChoiceConstraint A p.1}
  have hG : MeasurableSet G := hgraph.measurableSet_mem measurable_fst (hh k)
  have hpre' : {ω' : Ω' | h k (S' ω', W' ω') ∈ noChoiceConstraint A (S' ω')} =
      (fun ω' ↦ (S' ω', W' ω')) ⁻¹' G := rfl
  have hpre_univ : (fun ω ↦ (S k ω, W k ω)) ⁻¹' G = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (hXh k ω).2
  calc P' {ω' : Ω' | h k (S' ω', W' ω') ∈ noChoiceConstraint A (S' ω')}
      = (P'.map (fun ω' ↦ (S' ω', W' ω'))) G := by
          rw [hpre', MeasureTheory.Measure.map_apply (hS'.prodMk hW') hG]
    _ = (canonicalSampleMeasure.map (fun ω ↦ (S k ω, W k ω))) G := by rw [hlaw]
    _ = canonicalSampleMeasure ((fun ω ↦ (S k ω, W k ω)) ⁻¹' G) :=
          MeasureTheory.Measure.map_apply ((hS k).prodMk (hW_unif k).measurable) hG
    _ = canonicalSampleMeasure Set.univ := by rw [hpre_univ]
    _ = 1 := MeasureTheory.measure_univ

/-- Unconditional existence of an opportunistic scheduling constraint `C : unitInterval →
Set unitInterval` with Borel measurable graph and no deterministic measurable selector that
nevertheless admits i.i.d. state-decision vectors `(S k, X k)` with `X k ω ∈ C (S k ω)` surely, a
sure Kallenberg representation `X k ω = h k (S k ω, W k ω)` with `W k` uniform on `[0, 1]` and
independent of `S k`, and full-measure constraint satisfaction `P' {ω' | h k (S' ω', W' ω') ∈
C (S' ω')} = 1` under any probability law matching the joint distribution of `(S k, W k)`. -/
theorem exists_randomized_choice_without_measurable_choice.{u} :
    ∃ (C : unitInterval → Set unitInterval)
      (S X : ℕ → (ℕ → unitInterval) → unitInterval)
      (h : ℕ → unitInterval × unitInterval → unitInterval)
      (W : ℕ → (ℕ → unitInterval) → unitInterval),
      IsMeasurableConstraintGraph C ∧
      ¬ HasMeasurableChoice C ∧
      (∀ s, (C s).Nonempty) ∧
      (∀ k, Measurable (S k)) ∧
      (∀ k, Measurable (X k)) ∧
      ProbabilityTheory.iIndepFun (fun k ω ↦ (S k ω, X k ω)) canonicalSampleMeasure ∧
      (∀ j k, ProbabilityTheory.IdentDistrib
        (fun ω ↦ (S j ω, X j ω)) (fun ω ↦ (S k ω, X k ω))
        canonicalSampleMeasure canonicalSampleMeasure) ∧
      (∀ k ω, X k ω ∈ C (S k ω)) ∧
      (∀ k, Measurable (h k)) ∧
      (∀ k, ¬ ∀ s w, h k (s, w) ∈ C s) ∧
      (∀ k, IsUniformUnitInterval (W k) canonicalSampleMeasure) ∧
      (∀ k, ProbabilityTheory.IndepFun (W k) (S k) canonicalSampleMeasure) ∧
      (∀ k ω, X k ω = h k (S k ω, W k ω)) ∧
      (∀ (k : ℕ) (Ω' : Type u) [MeasurableSpace Ω'] (P' : MeasureTheory.Measure Ω')
        [MeasureTheory.IsProbabilityMeasure P'] (S' W' : Ω' → unitInterval),
        Measurable S' → Measurable W' →
        P'.map (fun ω' ↦ (S' ω', W' ω')) =
          canonicalSampleMeasure.map (fun ω ↦ (S k ω, W k ω)) →
        P' {ω' : Ω' | h k (S' ω', W' ω') ∈ C (S' ω')} = 1) := by
  obtain ⟨A, hA, hfst, hno⟩ :=
    exists_measurableSet_unitInterval_prod_fst_univ_no_measurable_selector
  obtain ⟨hgraph, hno_choice, S, X, h, W, hS, hX, hiid_indep, hiid_ident, hXC,
    hh, hW_unif, hW_indep, hXh, hlaw⟩ :=
    exists_iid_randomized_representation_of_noChoiceConstraint.{u} hA hfst hno
  exact ⟨noChoiceConstraint A, S, X, h, W, hgraph, hno_choice,
    nonempty_noChoiceConstraint hfst, hS, hX, hiid_indep, hiid_ident, hXC, hh,
    fun k ↦ not_forall_mem_noChoiceConstraint_of_measurable hno_choice (hh k),
    hW_unif, hW_indep, hXh, hlaw⟩

end Papers.arxiv_2207_02345
