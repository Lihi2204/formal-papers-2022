module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v1),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.MarkovChain.ClosedClass
public import TauCeti.Probability.MarkovChain.Occupation
public import TauCeti.Probability.MarkovChain.Reachability
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.ReturnGapRenewal

import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Markov-Modulated Product Space, Return-Time Strong Law, and Symmetrization

This module formalizes the finite-state Markov chain preliminaries, canonical product space,
recurrent return-time strong law, conditional and unconditional Borel–Cantelli root tests,
reducible counterexample witness, and Lévy symmetrization inequalities needed for the convergence
analysis of Markov-modulated discounted reward series:
1. Finite-state transition kernels (`transitionKernel`), reachability (`Reaches`), initial-law
   accessibility (`IsAccessible`), essentiality (`IsEssential`), and
   `IsEssential Q l ↔ (transitionKernel Q).IsRecurrent l`.
2. Canonical product space `MarkovModulatedSpace κ := (ℕ → κ) × ((κ × ℕ) → ℝ)`, product measure
   `markovModulatedMeasure ν₀ Q μ`, and discounted partial sums `modulatedPartialSum γ K X n`.
3. Recurrent return-time strong law (`inv_meanReturnTime_toReal_pos_of_isRecurrent`,
   `ae_hitting_imp_tendsto_visitTime_div`), conditional and Dirac/irreducible Borel–Cantelli root
   tests (`ae_exists_eq_imp_forall_pos_exists_lt_mul_abs`), reducible witness
   `not_ae_exists_lt_mul_abs_reducible_witness`, and `levy_symmetrization` /
   `levy_symmetrization_nat` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_00081.transitionKernel`, `Papers.arxiv_2202_00081.Reaches`,
  `Papers.arxiv_2202_00081.IsAccessible`, `Papers.arxiv_2202_00081.IsEssential`,
  `Papers.arxiv_2202_00081.isEssential_iff_isRecurrent`.
* `Papers.arxiv_2202_00081.MarkovModulatedSpace`,
  `Papers.arxiv_2202_00081.markovModulatedMeasure`,
  `Papers.arxiv_2202_00081.modulatedPartialSum`.
* `Papers.arxiv_2202_00081.hittingAfter_ne_top_pos_of_isAccessible`,
  `Papers.arxiv_2202_00081.tsum_measure_mul_succ_bounds`,
  `Papers.arxiv_2202_00081.measurableSet_rootTestEvent`,
  `Papers.arxiv_2202_00081.ae_exists_eq_imp_forall_pos_exists_lt_mul_abs`,
  `Papers.arxiv_2202_00081.not_ae_exists_lt_mul_abs_reducible_witness`,
  `Papers.arxiv_2202_00081.levy_symmetrization`,
  `Papers.arxiv_2202_00081.levy_symmetrization_nat`.

## Source correspondence

* `on_solutions_to_distributional_bellmann_equations_arxiv.tex`,
  Section 3.1: `eq:construction-easy` and Proposition 1 (`prop:distribution_almost_sure`).

## Note on reducible chains

* In `arXiv:2202.00081v1` (Section 3.1), the proof of the convergence equivalence states that one
  may reduce without loss of generality to $(K_t)_t$ being irreducible and asserts that if an
  accessible essential state $l$ has $\mathbb{E}[\log^+|X_{lt}|] = \infty$, then
  $\mathbb{P}[\limsup_t \{|\gamma^t X_{K_t, t}|^{1/t} > \tilde{C}\}] = 1$ and $S_n$ diverges
  almost surely. For reducible chains whose initial law $\nu_0$ also charges another closed class,
  $0 < \mathbb{P}[\exists t, K_t = l] < 1$ and $S_n$ can converge on the complementary event with
  positive probability (`not_ae_exists_lt_mul_abs_reducible_witness`). Conditioning on
  $\{\exists t, K_t = l\}$ yields almost-sure divergence on that positive-probability event
  (`ae_exists_eq_imp_forall_pos_exists_lt_mul_abs`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### Finite-state transition kernels, accessibility, and essentiality -/

section MarkovBasics

variable {κ : Type*} [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Homogeneous Markov transition kernel on `κ` induced by `Q : κ → ProbabilityMeasure κ`. -/
noncomputable def transitionKernel (Q : κ → ProbabilityMeasure κ) : Kernel κ κ :=
  Kernel.ofFunOfCountable (fun k ↦ (Q k : Measure κ))

/-- Definitional evaluation of `transitionKernel Q` at a state `k : κ`. -/
@[simp, grind =]
theorem transitionKernel_apply (Q : κ → ProbabilityMeasure κ) (k : κ) :
    transitionKernel Q k = (Q k : Measure κ) := rfl

instance isMarkovKernel_transitionKernel (Q : κ → ProbabilityMeasure κ) :
    IsMarkovKernel (transitionKernel Q) := ⟨fun k ↦ (Q k).prop⟩

/-- Reachability between two states `i` and `j` under `transitionKernel Q`. -/
def Reaches (Q : κ → ProbabilityMeasure κ) (i j : κ) : Prop :=
  (transitionKernel Q).Reaches i j

/-- Definitional unfolding of `Reaches`. -/
theorem reaches_def (Q : κ → ProbabilityMeasure κ) (i j : κ) :
    Reaches Q i j ↔ (transitionKernel Q).Reaches i j := Iff.rfl

/-- Reachability is reflexive. -/
@[refl]
theorem reaches_refl (Q : κ → ProbabilityMeasure κ) (i : κ) : Reaches Q i i :=
  Kernel.Reaches.refl i

/-- Reachability is transitive. -/
theorem reaches_trans {Q : κ → ProbabilityMeasure κ} {i j k : κ} :
    Reaches Q i j → Reaches Q j k → Reaches Q i k :=
  Kernel.Reaches.trans

/-- State `l : κ` is accessible from `ν₀` under `Q` if some `t`-step marginal charges `{l}`. -/
def IsAccessible (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ) (l : κ) : Prop :=
  ∃ t : ℕ, 0 < (((transitionKernel Q) ^ t) ∘ₘ (ν₀ : Measure κ)) {l}

/-- Definitional unfolding of `IsAccessible`. -/
theorem isAccessible_def (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ) (l : κ) :
    IsAccessible ν₀ Q l ↔ ∃ t : ℕ, 0 < (((transitionKernel Q) ^ t) ∘ₘ (ν₀ : Measure κ)) {l} :=
  Iff.rfl

/-- Accessibility is equivalent to positive probability of visiting `l` at some time `t`. -/
theorem isAccessible_iff_markovChainLaw_pos (ν₀ : ProbabilityMeasure κ)
    (Q : κ → ProbabilityMeasure κ) (l : κ) :
    IsAccessible ν₀ Q l ↔
      ∃ t : ℕ, 0 < markovChainLaw (ν₀ : Measure κ) (transitionKernel Q) {w | w t = l} := by
  simp only [isAccessible_def, Measure.markovChainLaw_setOf_apply_eq_comp]

/-- Accessibility from `ν₀` is equivalent to reachability from some state charging `ν₀`. -/
theorem isAccessible_iff_exists_reaches (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ)
    (l : κ) :
    IsAccessible ν₀ Q l ↔ ∃ i : κ, 0 < (ν₀ : Measure κ) {i} ∧ Reaches Q i l := by
  have := Fintype.ofFinite κ
  simp only [isAccessible_def, reaches_def, Kernel.reaches_def]
  constructor
  · rintro ⟨t, ht⟩
    rw [Measure.bind_apply (measurableSet_singleton l) (Kernel.aemeasurable _),
      lintegral_fintype] at ht
    by_contra! h
    exact ht.ne' (Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : (ν₀ : Measure κ) {i} = 0
      · simp [hi]
      · simp [nonpos_iff_eq_zero.mp (h i (pos_iff_ne_zero.mpr hi) t)])
  · rintro ⟨i, hi, t, ht⟩
    refine ⟨t, ?_⟩
    rw [Measure.bind_apply (measurableSet_singleton l) (Kernel.aemeasurable _), lintegral_fintype]
    calc (0 : ℝ≥0∞) < ((transitionKernel Q ^ t) i) {l} * (ν₀ : Measure κ) {i} :=
          ENNReal.mul_pos ht.ne' hi.ne'
      _ ≤ ∑ j : κ, ((transitionKernel Q ^ t) j) {l} * (ν₀ : Measure κ) {j} :=
          Finset.single_le_sum
            (f := fun j : κ ↦ ((transitionKernel Q ^ t) j) {l} * (ν₀ : Measure κ) {j})
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- Accessibility of `l` is equivalent to positive probability of ever hitting `l`. -/
theorem isAccessible_iff_hittingAfter_pos (ν₀ : ProbabilityMeasure κ)
    (Q : κ → ProbabilityMeasure κ) (l : κ) :
    IsAccessible ν₀ Q l ↔
      0 < markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
        {w | hittingAfter (fun n w ↦ w n) {l} 0 w ≠ ⊤} := by
  rw [isAccessible_iff_markovChainLaw_pos, show
    {w : ℕ → κ | hittingAfter (fun n w ↦ w n) {l} 0 w ≠ ⊤} =
      ⋃ t : ℕ, {w : ℕ → κ | w t = l} from by ext w; simp [hittingAfter_eq_top_iff]]
  refine ⟨fun ⟨t, ht⟩ ↦ lt_of_lt_of_le ht
    (measure_mono (Set.subset_iUnion (fun t : ℕ ↦ {w : ℕ → κ | w t = l}) t)), fun hpos ↦ ?_⟩
  by_contra! hzero
  exact hpos.ne' (measure_iUnion_null fun t ↦ nonpos_iff_eq_zero.mp (hzero t))

/-- Almost every trajectory of the Markov chain occupies only accessible states at all times. -/
theorem ae_isAccessible_markovChainLaw (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ) :
    ∀ᵐ w ∂markovChainLaw (ν₀ : Measure κ) (transitionKernel Q),
      ∀ t : ℕ, IsAccessible ν₀ Q (w t) := by
  classical
  have := Fintype.ofFinite κ
  rw [ae_all_iff]
  intro t
  rw [ae_iff, show {w : ℕ → κ | ¬ IsAccessible ν₀ Q (w t)} =
    ⋃ l ∈ Finset.univ.filter (fun l ↦ ¬ IsAccessible ν₀ Q l),
      {w : ℕ → κ | w t = l} from by ext w; simp]
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun l hl ↦ ?_
  have hnot := (Finset.mem_filter.mp hl).2
  rw [isAccessible_iff_markovChainLaw_pos] at hnot
  push Not at hnot
  exact nonpos_iff_eq_zero.mp (hnot t)

/-- State `l : κ` is essential under `Q` if every state reachable from `l` can reach `l` back. -/
def IsEssential (Q : κ → ProbabilityMeasure κ) (l : κ) : Prop :=
  ∀ j, (transitionKernel Q).Reaches l j → (transitionKernel Q).Reaches j l

/-- Definitional unfolding of `IsEssential`. -/
theorem isEssential_def (Q : κ → ProbabilityMeasure κ) (l : κ) :
    IsEssential Q l ↔ ∀ j, (transitionKernel Q).Reaches l j → (transitionKernel Q).Reaches j l :=
  Iff.rfl

/-- Essentiality of `l` is equivalent to closedness of the communicating class of `l`. -/
theorem isEssential_iff_isClosedSet_communicatingClass (Q : κ → ProbabilityMeasure κ) (l : κ) :
    IsEssential Q l ↔
      (transitionKernel Q).IsClosedSet ((transitionKernel Q).communicatingClass l) :=
  ((transitionKernel Q).isClosedSet_communicatingClass_iff l).symm

/-- Every member of a closed communicating class is essential. -/
theorem isEssential_of_mem_isClosedSet_communicatingClass {Q : κ → ProbabilityMeasure κ}
    {x l : κ}
    (hclosed : (transitionKernel Q).IsClosedSet ((transitionKernel Q).communicatingClass x))
    (hl : l ∈ (transitionKernel Q).communicatingClass x) :
    IsEssential Q l := fun j hlj ↦ by
  have hcomm := (Kernel.mem_communicatingClass_iff x l).mp hl
  have hjmem := hclosed.mem_of_reaches ((transitionKernel Q).measurableSet_communicatingClass x)
    (by simp) (((Kernel.communicates_def x l).mp hcomm).1.trans hlj)
  exact ((Kernel.communicates_def x j).mp
    ((Kernel.mem_communicatingClass_iff x j).mp hjmem)).2.trans
    ((Kernel.communicates_def x l).mp hcomm).1

/-- On a finite state space, a state is essential if and only if it is recurrent. -/
theorem isEssential_iff_isRecurrent (Q : κ → ProbabilityMeasure κ) (l : κ) :
    IsEssential Q l ↔ (transitionKernel Q).IsRecurrent l := by
  refine ⟨fun hl ↦ ?_, fun hl _ hlj ↦ hl.reaches_of_reaches hlj⟩
  set κ' := transitionKernel Q
  obtain ⟨y, hly, hclosed⟩ := κ'.exists_reaches_isClosedSet_communicatingClass l
  have hmarkov : IsMarkovKernel (κ'.subtype (κ'.measurableSet_communicatingClass y)) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet _).mpr hclosed
  have hne : Nonempty (κ'.communicatingClass y) := ⟨⟨y, by simp⟩⟩
  obtain ⟨z, hz⟩ := Kernel.exists_isRecurrent
    (κ := κ'.subtype (κ'.measurableSet_communicatingClass y))
  exact (((Kernel.communicates_def l y).mpr ⟨hly, hl y hly⟩).trans
    ((Kernel.mem_communicatingClass_iff y z.val).mp z.property)).isRecurrent_iff.mpr
    ((κ'.isRecurrent_subtype_iff _ z).mp hz)

/-- Almost every trajectory eventually occupies only states that are accessible and essential. -/
theorem ae_eventually_isAccessible_and_isEssential (ν₀ : ProbabilityMeasure κ)
    (Q : κ → ProbabilityMeasure κ) :
    ∀ᵐ w ∂markovChainLaw (ν₀ : Measure κ) (transitionKernel Q),
      ∃ N : ℕ, ∀ t ≥ N, IsAccessible ν₀ Q (w t) ∧ IsEssential Q (w t) := by
  filter_upwards [ae_isAccessible_markovChainLaw ν₀ Q,
    (transitionKernel Q).ae_exists_forall_mem_isClosedSet_communicatingClass
      (ν₀ : Measure κ)] with w hacc ⟨N, hclosed, hmem⟩
  exact ⟨N, fun t ht ↦ ⟨hacc t,
    isEssential_of_mem_isClosedSet_communicatingClass hclosed (hmem t ht)⟩⟩

end MarkovBasics

/-! ### Canonical product space construction and discounted partial sums -/

section ProductSpace

/-- Canonical sample space `(ℕ → κ) × ((κ × ℕ) → ℝ)`. -/
abbrev MarkovModulatedSpace (κ : Type*) := (ℕ → κ) × ((κ × ℕ) → ℝ)

/-- Canonical product probability measure on `MarkovModulatedSpace κ`. -/
noncomputable def markovModulatedMeasure {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ)
    (μ : κ → ProbabilityMeasure ℝ) : Measure (MarkovModulatedSpace κ) :=
  (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)).prod
    (Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ)))

/-- Definitional unfolding of `markovModulatedMeasure`. -/
theorem markovModulatedMeasure_def {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ)
    (μ : κ → ProbabilityMeasure ℝ) :
    markovModulatedMeasure ν₀ Q μ =
      (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)).prod
        (Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))) := rfl

instance isProbabilityMeasure_markovModulatedMeasure {κ : Type*} [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (ν₀ : ProbabilityMeasure κ)
    (Q : κ → ProbabilityMeasure κ) (μ : κ → ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (markovModulatedMeasure ν₀ Q μ) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- Discounted partial sum $\sum_{t=0}^{n-1} \gamma^t X_{K_t, t}$ of a Markov-modulated array. -/
def modulatedPartialSum {Ω κ : Type*} (γ : ℝ) (K : ℕ → Ω → κ) (X : κ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.range n, γ ^ t * X (K t ω) t ω

/-- Definitional unfolding of `modulatedPartialSum`. -/
theorem modulatedPartialSum_def {Ω κ : Type*} (γ : ℝ) (K : ℕ → Ω → κ) (X : κ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    modulatedPartialSum γ K X n ω = ∑ t ∈ Finset.range n, γ ^ t * X (K t ω) t ω := rfl

/-- Base case `n = 0` of `modulatedPartialSum`. -/
@[simp, grind =]
theorem modulatedPartialSum_zero {Ω κ : Type*} (γ : ℝ) (K : ℕ → Ω → κ) (X : κ → ℕ → Ω → ℝ)
    (ω : Ω) : modulatedPartialSum γ K X 0 ω = 0 := by simp [modulatedPartialSum]

/-- Inductive step `n + 1` of `modulatedPartialSum`. -/
@[simp, grind =]
theorem modulatedPartialSum_succ {Ω κ : Type*} (γ : ℝ) (K : ℕ → Ω → κ) (X : κ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    modulatedPartialSum γ K X (n + 1) ω =
      modulatedPartialSum γ K X n ω + γ ^ n * X (K n ω) n ω := by
  simp [modulatedPartialSum, Finset.sum_range_succ]

/-- Measurability of `ω ↦ X (K ω) ω` on a finite state space with measurable singletons. -/
theorem measurable_modulatedTerm {Ω κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {K : Ω → κ} {X : κ → Ω → ℝ}
    (hK : Measurable K) (hX : ∀ l, Measurable (X l)) : Measurable (fun ω ↦ X (K ω) ω) := by
  classical
  have := Fintype.ofFinite κ
  rw [show (fun ω ↦ X (K ω) ω) = fun ω ↦ ∑ l : κ, if K ω = l then X l ω else 0 from by
    ext ω; simp]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    Measurable.ite ((measurableSet_singleton l).preimage hK) (hX l) measurable_const

/-- Almost-everywhere measurability of `ω ↦ X (K ω) ω` on a finite state space. -/
theorem aemeasurable_modulatedTerm {Ω κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : Measure Ω} {K : Ω → κ}
    {X : κ → Ω → ℝ} (hK : AEMeasurable K P) (hX : ∀ l, AEMeasurable (X l) P) :
    AEMeasurable (fun ω ↦ X (K ω) ω) P := by
  classical
  have := Fintype.ofFinite κ
  rw [show (fun ω ↦ X (K ω) ω) = fun ω ↦ ∑ l : κ, if K ω = l then X l ω else 0 from by
    ext ω; simp]
  refine Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦ ?_
  have hle : (fun ω ↦ if K ω = l then X l ω else 0) =ᵐ[P]
      fun ω ↦ if hK.mk K ω = l then (hX l).mk (X l) ω else 0 := by
    filter_upwards [hK.ae_eq_mk, (hX l).ae_eq_mk] with ω h1 h2; simp [h1, h2]
  exact (Measurable.ite ((measurableSet_singleton l).preimage hK.measurable_mk)
    (hX l).measurable_mk measurable_const).aemeasurable.congr hle.symm

/-- Measurability of discounted partial sums `modulatedPartialSum γ K X n`. -/
theorem measurable_modulatedPartialSum {Ω κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {γ : ℝ}
    {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : ∀ t, Measurable (K t)) (hX : ∀ l t, Measurable (X l t)) (n : ℕ) :
    Measurable (modulatedPartialSum γ K X n) :=
  Finset.measurable_sum (Finset.range n) fun t _ ↦
    measurable_const.mul (measurable_modulatedTerm (hK t) (fun l ↦ hX l t))

/-- Almost-everywhere measurability of discounted partial sums `modulatedPartialSum γ K X n`. -/
theorem aemeasurable_modulatedPartialSum {Ω κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ}
    {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : ∀ t, AEMeasurable (K t) P) (hX : ∀ l t, AEMeasurable (X l t) P) (n : ℕ) :
    AEMeasurable (modulatedPartialSum γ K X n) P :=
  Finset.aemeasurable_fun_sum (Finset.range n) fun t _ ↦
    aemeasurable_const.mul (aemeasurable_modulatedTerm (hK t) (fun l ↦ hX l t))

/-- Joint path-and-array law on `MarkovModulatedSpace κ` for any realization `(K, X)` on
`(Ω, P)`. -/
theorem hasLaw_prodMk_markovModulatedMeasure {Ω κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : HasLaw (fun ω t ↦ K t ω) (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)) P)
    (hX_indep : iIndepFun (fun p : κ × ℕ ↦ X p.1 p.2) P)
    (hKX : IndepFun (fun ω t ↦ K t ω) (fun ω (p : κ × ℕ) ↦ X p.1 p.2 ω) P)
    (hX_law : ∀ l t, HasLaw (X l t) (μ l) P) :
    HasLaw (fun ω ↦ ((fun t ↦ K t ω), (fun p : κ × ℕ ↦ X p.1 p.2 ω)))
      (markovModulatedMeasure ν₀ Q μ) P := by
  have : IsProbabilityMeasure P := hK.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod hK
    (hX_indep.hasLaw_infinitePi (fun (p : κ × ℕ) ↦ hX_law p.1 p.2)
      (aemeasurable_pi_iff.2 fun (p : κ × ℕ) ↦ (hX_law p.1 p.2).aemeasurable))).1 hKX

end ProductSpace

/-! ### Recurrent visit-time strong law, root-test divergence, and symmetrization -/

section ReturnTimeAndSymmetrization

private lemma tendsto_finset_sum_nat {α : Type*} {f : α → ℕ → ℝ} {c : α → ℝ} (s : Finset α)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (c a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, c a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma chapman_kolmogorov_visitCount_le {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (κ' : Kernel κ κ) [IsMarkovKernel κ'] {l y : κ} {a b : ℕ} :
    ((κ' ^ a) l).real {y} * ((κ' ^ b) y).real {l} * (κ'.meanReturnTime y)⁻¹.toReal ≤
      (κ'.meanReturnTime l)⁻¹.toReal := by
  set P_l := markovChainLaw (Measure.dirac l) κ'
  set P_y := markovChainLaw (Measure.dirac y) κ'
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ((κ' ^ a) l).real {y} * ((κ' ^ b) y).real {l} *
        (∫ ω, (visitCount (fun j ↦ ω (j + 1)) y n : ℝ) / n ∂P_y) ≤
      ((n + a + b : ℕ) : ℝ) / n *
        (∫ ω, (visitCount (fun j ↦ ω (j + 1)) l (n + a + b) : ℝ) / (n + a + b) ∂P_l) := by
    intro n hn
    have hsum_k : ∀ k : ℕ,
        ((κ' ^ a) l).real {y} * ((κ' ^ b) y).real {l} * ((κ' ^ (k + 1)) y).real {y} ≤
          ((κ' ^ (a + k + b + 1)) l).real {l} := fun k ↦ by
      have h1 := ProbabilityTheory.Kernel.pow_apply_singleton_mul_le_pow_add_apply
        κ' a (k + 1) l y (s := {y})
      have h2 := ProbabilityTheory.Kernel.pow_apply_singleton_mul_le_pow_add_apply
        κ' (a + (k + 1)) b l y (s := {l})
      have h3 : (κ' ^ a) l {y} * (κ' ^ b) y {l} * (κ' ^ (k + 1)) y {y} ≤
          (κ' ^ (a + k + b + 1)) l {l} := by
        rw [show (κ' ^ a) l {y} * (κ' ^ b) y {l} * (κ' ^ (k + 1)) y {y} =
            ((κ' ^ a) l {y} * (κ' ^ (k + 1)) y {y}) * (κ' ^ b) y {l} by ring,
          show a + k + b + 1 = a + (k + 1) + b by omega]
        exact (mul_le_mul_of_nonneg_right h1 zero_le).trans h2
      simpa only [Measure.real, ENNReal.toReal_mul] using
        ENNReal.toReal_mono (measure_ne_top _ _) h3
    have hsum_range : ∑ k ∈ Finset.range n, ((κ' ^ (a + k + b + 1)) l).real {l} ≤
        ∑ j ∈ Finset.range (n + a + b), ((κ' ^ (j + 1)) l).real {l} := by
      rw [show ∑ k ∈ Finset.range n, ((κ' ^ (a + k + b + 1)) l).real {l} =
          ∑ j ∈ (Finset.range n).image (fun k ↦ a + k + b), ((κ' ^ (j + 1)) l).real {l} from by
        rw [Finset.sum_image (fun k₁ _ k₂ _ hk ↦ by omega)]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ measureReal_nonneg)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at hk ⊢; omega
    rw [integral_div, κ'.integral_visitCount_succ_markovChainLaw_dirac y y n,
      integral_div, κ'.integral_visitCount_succ_markovChainLaw_dirac l l (n + a + b)]
    push_cast
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnab_pos : (0 : ℝ) < (n : ℝ) + a + b := by positivity
    have hmain : ((κ' ^ a) l).real {y} * ((κ' ^ b) y).real {l} *
        (∑ k ∈ Finset.range n, ((κ' ^ (k + 1)) y).real {y}) ≤
        ∑ j ∈ Finset.range (n + a + b), ((κ' ^ (j + 1)) l).real {l} := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun k _ ↦ hsum_k k).trans hsum_range
    calc ((κ' ^ a) l).real {y} * ((κ' ^ b) y).real {l} *
          ((∑ k ∈ Finset.range n, ((κ' ^ (k + 1)) y).real {y}) / n)
        = (((κ' ^ a) l).real {y} * ((κ' ^ b) y).real {l} *
            (∑ k ∈ Finset.range n, ((κ' ^ (k + 1)) y).real {y})) / n := by ring
      _ ≤ (∑ j ∈ Finset.range (n + a + b), ((κ' ^ (j + 1)) l).real {l}) / n :=
          div_le_div_of_nonneg_right hmain hn_pos.le
      _ = ((n : ℝ) + a + b) / n *
            ((∑ j ∈ Finset.range (n + a + b), ((κ' ^ (j + 1)) l).real {l}) /
              ((n : ℝ) + a + b)) := by field_simp
  have hlim_ratio : Tendsto (fun n : ℕ ↦ ((n + a + b : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((a + b : ℕ) : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat ((a + b : ℕ) : ℝ)
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((a + b : ℕ) : ℝ) / n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    refine h1.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    push_cast; field_simp; ring
  have hlim_sub : Tendsto (fun n : ℕ ↦
      ∫ ω, (visitCount (fun j ↦ ω (j + 1)) l (n + a + b) : ℝ) / ((n + a + b : ℕ) : ℝ) ∂P_l)
      atTop (𝓝 (κ'.meanReturnTime l)⁻¹.toReal) :=
    ((HasLaw.id (μ := P_l)).tendsto_integral_visitCount_div_markovChainLaw_dirac.comp
      (tendsto_add_atTop_nat (a + b))).congr fun n ↦ by
        simp only [Function.comp_apply, id_eq, Nat.add_assoc]
  exact le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul
      ((HasLaw.id (μ := P_y)).tendsto_integral_visitCount_div_markovChainLaw_dirac))
    (by simpa using hlim_ratio.mul hlim_sub) fun n ↦ by
      by_cases hn : 1 ≤ n
      · simpa only [id_eq, Nat.cast_add] using hbound n hn
      · obtain rfl : n = 0 := by omega
        simp

variable {κ : Type*} [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- For a recurrent state `l` of a finite-state Markov chain, the reciprocal extended mean return
time `((transitionKernel Q).meanReturnTime l)⁻¹.toReal` is strictly positive. -/
theorem inv_meanReturnTime_toReal_pos_of_isRecurrent {Q : κ → ProbabilityMeasure κ} {l : κ}
    (hl : (transitionKernel Q).IsRecurrent l) :
    0 < ((transitionKernel Q).meanReturnTime l)⁻¹.toReal := by
  classical
  have := Fintype.ofFinite κ
  set κ' := transitionKernel Q
  set P_l := markovChainLaw (Measure.dirac l) κ'
  have hsum_one : ∀ n : ℕ, 1 ≤ n →
      (∑ y : κ, ∫ x, (visitCount (fun k ↦ x (k + 1)) y n : ℝ) / (n : ℝ) ∂P_l) = 1 :=
    fun n hn ↦ by
      have hint : ∀ y ∈ (Finset.univ : Finset κ),
          Integrable (fun x : ℕ → κ ↦ (visitCount (fun k ↦ x (k + 1)) y n : ℝ) / (n : ℝ)) P_l :=
        fun y _ ↦ Integrable.of_bound ((Measurable.of_discrete.comp (measurable_visitCount_comp y n
          (measurableSet_singleton y) fun i _ ↦
            (measurable_pi_apply (i + 1) : Measurable fun x : ℕ → κ ↦ x (i + 1)))).div_const
          (n : ℝ)).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact (div_le_one (Nat.cast_pos.mpr hn)).2
              (by exact_mod_cast visitCount_le (fun k ↦ x (k + 1)) y n))
      rw [← integral_finsetSum Finset.univ hint]
      have hpt : ∀ x : ℕ → κ,
          (∑ y : κ, (visitCount (fun k ↦ x (k + 1)) y n : ℝ) / (n : ℝ)) = 1 := fun x ↦ by
        rw [← Finset.sum_div]
        have hcnt : ∑ y : κ, visitCount (fun k ↦ x (k + 1)) y n = n := by
          simp_rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
          rw [Finset.sum_comm]
          simp [Finset.sum_ite_eq]
        rw [(by exact_mod_cast hcnt :
          (∑ y : κ, (visitCount (fun k ↦ x (k + 1)) y n : ℝ)) = (n : ℝ)),
          div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]
      simp [hpt]
  have hsum_eq : (∑ y : κ, P_l.real {x | hittingAfter (fun n x ↦ x n) {y} 0 x ≠ ⊤} *
      (κ'.meanReturnTime y)⁻¹.toReal) = 1 :=
    tendsto_nhds_unique
      (tendsto_finset_sum_nat Finset.univ fun y _ ↦
        Measure.tendsto_integral_visitCount_div_markovChainLaw (Measure.dirac l) κ' y)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr'
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hsum_one n hn).symm))
  obtain ⟨y, _, hypos⟩ : ∃ y ∈ (Finset.univ : Finset κ),
      0 < P_l.real {x | hittingAfter (fun n x ↦ x n) {y} 0 x ≠ ⊤} *
        (κ'.meanReturnTime y)⁻¹.toReal := by
    by_contra! hnonpos; linarith [Finset.sum_nonpos fun y hy ↦ hnonpos y hy]
  have hpy : 0 < P_l.real {x | hittingAfter (fun n x ↦ x n) {y} 0 x ≠ ⊤} := by
    by_contra! hle; simp [le_antisymm hle measureReal_nonneg] at hypos
  have hmy : 0 < (κ'.meanReturnTime y)⁻¹.toReal := by
    by_contra! hle; simp [le_antisymm hle ENNReal.toReal_nonneg] at hypos
  have hpy_meas : 0 < P_l {x | hittingAfter (fun n x ↦ x n) {y} 0 x ≠ ⊤} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_l _)]; exact ENNReal.ofReal_pos.mpr hpy
  rw [show {x : ℕ → κ | hittingAfter (fun n x ↦ x n) {y} 0 x ≠ ⊤} =
      ⋃ a : ℕ, {x : ℕ → κ | x a = y} from by ext x; simp [hittingAfter_eq_top_iff]] at hpy_meas
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 0 < (κ' ^ a) l {y} := by
    by_contra! hzero
    refine hpy_meas.ne' (measure_iUnion_null fun a ↦ ?_)
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
    exact nonpos_iff_eq_zero.mp (hzero a)
  obtain ⟨b, hb⟩ := (Kernel.reaches_def y l).mp
    (hl.reaches_of_reaches ((Kernel.reaches_def l y).mpr ⟨a, ha⟩))
  exact lt_of_lt_of_le (mul_pos (mul_pos
    (ENNReal.toReal_pos ha.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos hb.ne' (measure_ne_top _ _))) hmy)
    (chapman_kolmogorov_visitCount_le κ')

/-- For a recurrent state `l` of a finite-state Markov chain, the extended mean return time is
finite (`≠ ⊤`). -/
theorem meanReturnTime_ne_top_of_isRecurrent {Q : κ → ProbabilityMeasure κ} {l : κ}
    (hl : (transitionKernel Q).IsRecurrent l) :
    (transitionKernel Q).meanReturnTime l ≠ ⊤ := fun htop ↦ by
  have hpos := inv_meanReturnTime_toReal_pos_of_isRecurrent hl
  simp [htop] at hpos

/-- For a recurrent state `l` of a finite-state Markov chain, the real-valued mean return time is
at least `1`. -/
theorem one_le_meanReturnTime_toReal {Q : κ → ProbabilityMeasure κ} {l : κ}
    (hl : (transitionKernel Q).IsRecurrent l) :
    1 ≤ ((transitionKernel Q).meanReturnTime l).toReal := by
  simpa using ENNReal.toReal_mono (meanReturnTime_ne_top_of_isRecurrent hl)
    (Kernel.one_le_meanReturnTime (κ := transitionKernel Q) (x := l))

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma tendsto_visitTime_div_of_infinite_of_tendsto {w : ℕ → κ} {l : κ} {r : ℝ}
    (hinf : {n | w n = l}.Infinite)
    (hlim : Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ w (k + 1)) l n : ℝ) / n)
      atTop (𝓝 r)) (hr : 0 < r) :
    Tendsto (fun j : ℕ ↦ (visitTime w l j : ℝ) / j) atTop (𝓝 r⁻¹) := by
  have hcomp := ((tendsto_visitCount_shift_iterate_div_iff w l 1 r).1 hlim).comp
    (visitTime_strictMono_of_infinite hinf).tendsto_atTop
  have hcnt : ∀ j : ℕ, visitCount w l (visitTime w l j) = j := fun j ↦ by
    obtain ⟨n, hn, hcn⟩ := exists_visitCount_of_infinite hinf j
    have hvn : visitTime w l j = n := by rw [← hcn]; exact visitTime_visitCount hn
    rw [hvn, hcn]
  exact ((hcomp.congr fun j ↦ by simp only [Function.comp_apply, hcnt j]).inv₀ hr.ne').congr
    fun j ↦ inv_div _ _

/-- Under `markovChainLaw (Measure.dirac l) (transitionKernel Q)` for a recurrent state `l`,
almost every trajectory `w` visits `l` infinitely often and satisfies
`visitTime w l j / j → ((transitionKernel Q).meanReturnTime l).toReal` as `j → ∞`. -/
theorem ae_tendsto_visitTime_div_dirac {Q : κ → ProbabilityMeasure κ} {l : κ}
    (hl : (transitionKernel Q).IsRecurrent l) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac l) (transitionKernel Q),
      {n | w n = l}.Infinite ∧
        Tendsto (fun j : ℕ ↦ (visitTime w l j : ℝ) / j) atTop
          (𝓝 ((transitionKernel Q).meanReturnTime l).toReal) := by
  have := Fintype.ofFinite κ
  set κ' := transitionKernel Q
  have hinv_eq : ((κ'.meanReturnTime l)⁻¹.toReal)⁻¹ = (κ'.meanReturnTime l).toReal := by
    rw [ENNReal.toReal_inv, inv_inv]
  filter_upwards [κ'.ae_infinite_setOf_eq_markovChainLaw_dirac (Kernel.isRecurrent_iff.mp hl),
    κ'.ae_tendsto_visitCount_div_markovChainLaw_dirac l] with w hwinf hwocc
  exact ⟨hwinf, hinv_eq ▸ tendsto_visitTime_div_of_infinite_of_tendsto hwinf hwocc
    (inv_meanReturnTime_toReal_pos_of_isRecurrent hl)⟩

/-- For any initial distribution `ν₀` and recurrent state `l`, almost every trajectory that hits
`l` visits `l` infinitely often and satisfies `visitTime w l j / j → c_l` as `j → ∞`. -/
theorem ae_hitting_imp_tendsto_visitTime_div {ν₀ : ProbabilityMeasure κ}
    {Q : κ → ProbabilityMeasure κ} {l : κ} (hl : (transitionKernel Q).IsRecurrent l) :
    ∀ᵐ w ∂markovChainLaw (ν₀ : Measure κ) (transitionKernel Q),
      hittingAfter (fun n w ↦ w n) {l} 0 w ≠ ⊤ →
        {n | w n = l}.Infinite ∧
          Tendsto (fun j : ℕ ↦ (visitTime w l j : ℝ) / j) atTop
            (𝓝 ((transitionKernel Q).meanReturnTime l).toReal) := by
  set κ' := transitionKernel Q
  set P := markovChainLaw (ν₀ : Measure κ) κ'
  set σ : (ℕ → κ) → WithTop ℕ := successiveVisit (fun n w ↦ w n) l 0
  set θ : (ℕ → κ) → (ℕ → κ) := stoppedValue (fun n ↦ (shift κ)^[n]) σ
  set A : Set (ℕ → κ) := {w | σ w ≠ ⊤}
  set c_l : ℝ := (κ'.meanReturnTime l).toReal
  set G : Set (ℕ → κ) := {w | {n | w n = l}.Infinite ∧
    Tendsto (fun j : ℕ ↦ (visitTime w l j : ℝ) / j) atTop (𝓝 c_l)}
  have hG_meas : MeasurableSet G :=
    (measurableSet_setOf_infinite_setOf_eq (fun n ↦ measurable_pi_apply n)
      (measurableSet_singleton l)).inter
      (measurableSet_tendsto (𝓝 c_l) fun j ↦
        (measurable_from_top.comp (measurable_visitTime l j
          (measurableSet_singleton l))).div_const (j : ℝ))
  have hθ_meas : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
      (Filtration.adapted_piLE.isStoppingTime_successiveVisit
        (measurableSet_singleton l) 0).measurable'
  have hmap_null : (P.restrict A) (θ ⁻¹' Gᶜ) = 0 := by
    have hnull_dirac : markovChainLaw (Measure.dirac l) κ' Gᶜ = 0 :=
      ae_iff.mp (ae_tendsto_visitTime_div_dirac hl)
    rw [← Measure.map_apply hθ_meas hG_meas.compl,
      Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul (ν₀ : Measure κ) κ' l 0,
      smul_apply, smul_eq_mul, hnull_dirac, mul_zero]
  have hae_θ : ∀ᵐ w ∂P, w ∈ A → θ w ∈ G :=
    (ae_restrict_iff' (measurableSet_setOf_successiveVisit_ne_top (fun n ↦ measurable_pi_apply n)
      (measurableSet_singleton l) 0)).1 (ae_iff.mpr hmap_null)
  filter_upwards [hae_θ] with w hw hhit
  have hwA : w ∈ A := by simpa only [A, σ, successiveVisit_zero, Set.mem_ofPred_eq] using hhit
  obtain ⟨hinf_z, hlim_z⟩ := hw hwA
  obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp hwA
  obtain ⟨_, hcnt₀⟩ := successiveVisit_eq_coe_iff.mp hn₀.symm
  have hθ_eq : θ w = (shift κ)^[n₀] w := by
    dsimp only [θ, stoppedValue]; rw [← hn₀]; rfl
  rw [hθ_eq] at hinf_z hlim_z
  set z : ℕ → κ := (shift κ)^[n₀] w
  have hz_apply : ∀ m : ℕ, z m = w (n₀ + m) := fun m ↦ by
    simp [z, shift_iterate_apply, Nat.add_comm]
  have hwinf : {n | w n = l}.Infinite :=
    (hinf_z.image (add_right_injective n₀).injOn).mono
      (by rintro _ ⟨m, hm, rfl⟩; simpa [hz_apply m] using hm)
  refine ⟨hwinf, ?_⟩
  have hvt : ∀ j : ℕ, visitTime w l j = n₀ + visitTime z l j := fun j ↦ by
    obtain ⟨m, hzm, hcm⟩ := exists_visitCount_of_infinite hinf_z j
    have hvm : visitTime z l j = m := by rw [← hcm]; exact visitTime_visitCount hzm
    have hcnt_w : visitCount w l (n₀ + m) = j := by
      rw [visitCount_add, show (fun i ↦ w (n₀ + i)) = z from funext fun i ↦ (hz_apply i).symm,
        hcnt₀, zero_add, hcm]
    rw [hvm, ← hcnt_w]
    exact visitTime_visitCount (by simpa [hz_apply m] using hzm)
  refine Tendsto.congr' (eventually_ge_atTop 1 |>.mono fun j _ ↦ ?_)
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (n₀ : ℝ)).add hlim_z)
  dsimp only
  rw [hvt j]; push_cast; rw [add_div]

/-- If `l` is accessible from `ν₀` and recurrent, then the event of ever hitting `l` has positive
probability under `markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)`. -/
theorem hittingAfter_ne_top_pos_of_isAccessible {ν₀ : ProbabilityMeasure κ}
    {Q : κ → ProbabilityMeasure κ} {l : κ} (hacc : IsAccessible ν₀ Q l)
    (_ : (transitionKernel Q).IsRecurrent l) :
    0 < markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
      {w | hittingAfter (fun n w ↦ w n) {l} 0 w ≠ ⊤} :=
  (isAccessible_iff_hittingAfter_pos ν₀ Q l).mp hacc

/-- Upper and lower `tsum` tail bounds for the `ℝ≥0∞`-integral of `max (Real.log |r|) 0 / α`. -/
theorem tsum_measure_mul_succ_bounds (μ : Measure ℝ) {α : ℝ} (hα : 0 < α) :
    (∑' j : ℕ, μ {r : ℝ | α * (j + 1 : ℕ) ≤ max (Real.log |r|) 0}) ≤
      ∫⁻ r, ENNReal.ofReal (max (Real.log |r|) 0 / α) ∂μ ∧
    ∫⁻ r, ENNReal.ofReal (max (Real.log |r|) 0 / α) ∂μ ≤
      (∑' j : ℕ, μ {r : ℝ | α * (j + 1 : ℕ) ≤ max (Real.log |r|) 0}) + μ Set.univ := by
  let g : ℝ → ℝ := fun r ↦ max (Real.log |r|) 0 / α
  have hg_nonneg : ∀ r : ℝ, 0 ≤ g r := fun r ↦ div_nonneg (le_max_right _ _) hα.le
  let T_set : ℕ → Set ℝ := fun j ↦ {r : ℝ | ((j + 1 : ℕ) : ℝ) ≤ g r}
  have hT_meas : ∀ j : ℕ, MeasurableSet (T_set j) := fun j ↦
    measurableSet_le measurable_const
      (((Real.measurable_log.comp continuous_abs.measurable).max measurable_const).div_const α)
  have heq_T : ∀ j : ℕ,
      {r : ℝ | α * (j + 1 : ℕ) ≤ max (Real.log |r|) 0} = T_set j := fun j ↦ by
    ext r; simp only [T_set, Set.mem_ofPred_eq, g, le_div_iff₀ hα, mul_comm]
  have hsum_eq_floor : ∀ r : ℝ,
      (∑' j : ℕ, (T_set j).indicator (fun _ ↦ (1 : ℝ≥0∞)) r) =
        (Nat.floor (g r) : ℝ≥0∞) := fun r ↦ by
    rw [tsum_eq_sum (fun j hj ↦ Set.indicator_of_notMem (fun hmem ↦ by
      have hle := Nat.le_floor (by simpa [T_set] using hmem : ((j + 1 : ℕ) : ℝ) ≤ g r)
      have hlt : ¬ (j < Nat.floor (g r)) := fun h ↦ hj (Finset.mem_range.mpr h)
      omega) _), Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem
        ((by exact_mod_cast Finset.mem_range.mp hj :
          ((j + 1 : ℕ) : ℝ) ≤ Nat.floor (g r)).trans (Nat.floor_le (hg_nonneg r))) _]
    simp
  have htsum_lint : (∑' j : ℕ, μ (T_set j)) = ∫⁻ r, (Nat.floor (g r) : ℝ≥0∞) ∂μ := by
    calc (∑' j : ℕ, μ (T_set j))
        = ∑' j : ℕ, ∫⁻ r, (T_set j).indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂μ :=
          tsum_congr fun j ↦ by rw [lintegral_indicator_const (hT_meas j), one_mul]
      _ = ∫⁻ r, (∑' j : ℕ, (T_set j).indicator (fun _ ↦ (1 : ℝ≥0∞)) r) ∂μ :=
          (lintegral_tsum fun j ↦ (measurable_const.indicator (hT_meas j)).aemeasurable).symm
      _ = ∫⁻ r, (Nat.floor (g r) : ℝ≥0∞) ∂μ := lintegral_congr hsum_eq_floor
  simp_rw [heq_T]
  rw [htsum_lint]
  refine ⟨lintegral_mono fun r ↦ ?_, ?_⟩
  · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.floor_le (hg_nonneg r))
  · calc ∫⁻ r, ENNReal.ofReal (g r) ∂μ
        ≤ ∫⁻ r, ((Nat.floor (g r) : ℝ≥0∞) + 1) ∂μ := lintegral_mono fun r ↦
          (ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one (g r)).le).trans_eq (by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one])
      _ = (∫⁻ r, (Nat.floor (g r) : ℝ≥0∞) ∂μ) + μ Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]

private lemma ae_infinite_root_test_along_path {κ : Type*} {μ : κ → ProbabilityMeasure ℝ}
    {l : κ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ))
    {w : ℕ → κ} (hwinf : {n | w n = l}.Infinite) {c_l : ℝ} (hcl : 1 ≤ c_l)
    (hwlim : Tendsto (fun j : ℕ ↦ (visitTime w l j : ℝ) / j) atTop (𝓝 c_l)) :
    ∀ᵐ x ∂Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ)),
      ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |x (w t, t)| := by
  set P_X := Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
  let t_ : ℕ → ℕ := visitTime w l
  have ht_strict := visitTime_strictMono_of_infinite hwinf
  have hlog_inv : 0 < Real.log (1 / γ) := by
    rw [one_div]; exact Real.log_pos ((one_lt_inv₀ hγ₀).mpr hγ₁)
  let α : ℝ := 3 * c_l * Real.log (1 / γ)
  have hα : 0 < α := by positivity
  let E : ℕ → Set ((κ × ℕ) → ℝ) :=
    fun j ↦ {x | α * (j + 1 : ℕ) ≤ max (Real.log |x (l, t_ j)|) 0}
  have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦
    measurableSet_le measurable_const
      (((Real.measurable_log.comp continuous_abs.measurable).comp
        (measurable_pi_apply (l, t_ j))).max measurable_const)
  have hE_indep : iIndepSet E P_X := by
    have hindep_coord : iIndepFun (fun j (x : (κ × ℕ) → ℝ) ↦ x (l, t_ j)) P_X :=
      (iIndepFun_infinitePi (P := fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
        (X := fun _ r ↦ r) (fun _ ↦ measurable_id)).precomp
        (fun j₁ j₂ h ↦ ht_strict.injective (Prod.ext_iff.mp h).2)
    exact (iIndepSet_iff_meas_biInter hE_meas).2 fun S ↦
      hindep_coord.meas_biInter fun j _ ↦ ⟨{r : ℝ | α * (j + 1 : ℕ) ≤ max (Real.log |r|) 0},
        measurableSet_le measurable_const
          ((Real.measurable_log.comp continuous_abs.measurable).max measurable_const), rfl⟩
  have hE_sum : (∑' j : ℕ, P_X (E j)) = ⊤ := by
    have hmeas_eq : ∀ j : ℕ, P_X (E j) =
        (μ l : Measure ℝ) {r : ℝ | α * (j + 1 : ℕ) ≤ max (Real.log |r|) 0} := fun j ↦ by
      rw [← Measure.infinitePi_map_eval (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ)) (l, t_ j),
        Measure.map_apply (measurable_pi_apply (l, t_ j)) (measurableSet_le measurable_const
          ((Real.measurable_log.comp continuous_abs.measurable).max measurable_const))]
      rfl
    simp_rw [hmeas_eq]
    have hg_meas : Measurable (fun r : ℝ ↦ max (Real.log |r|) 0 / α) :=
      ((Real.measurable_log.comp continuous_abs.measurable).max measurable_const).div_const α
    have hlint_top : ∫⁻ r, ENNReal.ofReal (max (Real.log |r|) 0 / α) ∂(μ l : Measure ℝ) = ⊤ := by
      by_contra hne
      have hint : Integrable (fun r : ℝ ↦ max (Real.log |r|) 0 / α) (μ l : Measure ℝ) :=
        ⟨hg_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦
          div_nonneg (le_max_right _ _) hα.le)).2 (lt_top_iff_ne_top.2 hne)⟩
      exact hlog ((funext fun r ↦ div_mul_cancel₀ _ hα.ne' :
        (fun r : ℝ ↦ (max (Real.log |r|) 0 / α) * α) = _) ▸ hint.mul_const α)
    have hle := (tsum_measure_mul_succ_bounds (μ l : Measure ℝ) hα).2
    rw [hlint_top, measure_univ, top_le_iff] at hle
    by_contra hne_top
    exact ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.one_ne_top⟩ hle
  have hae_inf : ∀ᵐ x ∂P_X, {j : ℕ | x ∈ E j}.Infinite := by
    have hlim_meas : MeasurableSet (limsup E atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
        MeasurableSet.iUnion fun (_ : n ≤ m) ↦ hE_meas m
    have hae : ∀ᵐ x ∂P_X, x ∈ limsup E atTop := ae_iff.mpr
      ((prob_compl_eq_zero_iff hlim_meas).2
        (ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep hE_sum))
    filter_upwards [hae] with x hx
    rw [limsup_eq_iInf_iSup_of_nat] at hx
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hx
    exact Set.infinite_of_forall_exists_gt fun n ↦
      let ⟨j, hj, hmem⟩ := hx (n + 1)
      ⟨j, hmem, by omega⟩
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (by
    filter_upwards [hwlim.eventually (gt_mem_nhds (by linarith : (c_l : ℝ) < 2 * c_l)),
      eventually_ge_atTop 1] with j hj hj1
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hj1)).mp hj).le)
  filter_upwards [hae_inf] with x hxinf M hM
  have hrate : 0 < c_l * Real.log (1 / γ) := mul_pos (by linarith) hlog_inv
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (Real.log M / (c_l * Real.log (1 / γ)))
  obtain ⟨j, hjmem, hjge⟩ := hxinf.exists_gt (max J₀ J₁)
  have htj_le : (t_ j : ℝ) ≤ 2 * c_l * j := hJ₀ j (le_trans (le_max_left J₀ J₁) hjge.le)
  have hlogM_le : Real.log M ≤ c_l * Real.log (1 / γ) * j :=
    ((div_lt_iff₀ hrate).mp (hJ₁.trans (Nat.cast_lt.mpr
      (lt_of_le_of_lt (le_max_right J₀ J₁) hjge)))).le.trans_eq (by ring)
  have hE_j : α * (j + 1 : ℕ) ≤ max (Real.log |x (l, t_ j)|) 0 := hjmem
  have hlog_pos : 0 < Real.log |x (l, t_ j)| := by
    by_contra! hle
    rw [max_eq_right hle] at hE_j
    exact (by positivity : 0 < α * (j + 1 : ℕ)).not_ge hE_j
  rw [max_eq_left hlog_pos.le] at hE_j
  have hbound_log : Real.log (M / γ ^ t_ j) < Real.log |x (l, t_ j)| := by
    rw [Real.log_div hM.ne' (pow_pos hγ₀ _).ne', Real.log_pow]
    have hlog_γ : - Real.log γ = Real.log (1 / γ) := by rw [one_div, Real.log_inv]
    calc Real.log M - (t_ j : ℝ) * Real.log γ
        = Real.log M + (t_ j : ℝ) * Real.log (1 / γ) := by rw [← hlog_γ]; ring
      _ ≤ c_l * Real.log (1 / γ) * j + (2 * c_l * j) * Real.log (1 / γ) :=
          add_le_add hlogM_le (mul_le_mul_of_nonneg_right htj_le hlog_inv.le)
      _ = α * j := by simp only [α]; ring
      _ < α * ((j + 1 : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self j) hα
      _ ≤ Real.log |x (l, t_ j)| := hE_j
  have hx_pos : 0 < |x (l, t_ j)| := by
    by_contra! hle0
    rw [le_antisymm hle0 (abs_nonneg _), Real.log_zero] at hE_j
    exact (by positivity : 0 < α * (j + 1 : ℕ)).not_ge hE_j
  have hdiv_lt : M / γ ^ t_ j < |x (l, t_ j)| := by
    by_contra! hle
    exact hbound_log.not_ge (Real.log_le_log hx_pos hle)
  refine ⟨t_ j, ?_⟩
  rw [apply_visitTime_of_infinite hwinf j, mul_comm]
  exact (div_lt_iff₀ (pow_pos hγ₀ _)).mp hdiv_lt

/-- Measurability of the conditional root-test divergence event on `MarkovModulatedSpace κ`. -/
theorem measurableSet_rootTestEvent (l : κ) (γ : ℝ) :
    MeasurableSet {ω : MarkovModulatedSpace κ |
      (∃ t₀ : ℕ, ω.1 t₀ = l) → ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)|} := by
  have heq : {ω : MarkovModulatedSpace κ |
      (∃ t₀ : ℕ, ω.1 t₀ = l) → ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)|} =
      {ω : MarkovModulatedSpace κ | ∃ t₀ : ℕ, ω.1 t₀ = l}ᶜ ∪
        {ω : MarkovModulatedSpace κ |
          ∀ m : ℕ, ∃ t : ℕ, (m : ℝ) < γ ^ t * |ω.2 (ω.1 t, t)|} := by
    ext ω
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [imp_iff_not_or]
    refine or_congr_right ⟨fun h m ↦ ?_, fun h M _ ↦ ?_⟩
    · obtain ⟨t, ht⟩ := h ((m : ℝ) + 1) (by positivity)
      exact ⟨t, lt_trans (by exact_mod_cast Nat.lt_succ_self m) ht⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt M
      obtain ⟨t, ht⟩ := h m
      exact ⟨t, hm.trans ht⟩
  rw [heq]
  have hhit_meas : MeasurableSet {ω : MarkovModulatedSpace κ | ∃ t₀ : ℕ, ω.1 t₀ = l} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun t₀ ↦
      (measurableSet_singleton l).preimage ((measurable_pi_apply t₀).comp measurable_fst)
  have hfor_meas : MeasurableSet {ω : MarkovModulatedSpace κ |
      ∀ m : ℕ, ∃ t : ℕ, (m : ℝ) < γ ^ t * |ω.2 (ω.1 t, t)|} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun t ↦
      measurableSet_lt measurable_const (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_modulatedTerm (X := fun j (ω : MarkovModulatedSpace κ) ↦ ω.2 (j, t))
          ((measurable_pi_apply t).comp measurable_fst)
          fun j ↦ (measurable_pi_apply (j, t)).comp measurable_snd)))
  exact hhit_meas.compl.union hfor_meas

/-- **Sharp conditional Borel–Cantelli root-test lemma.** If `l` is essential, `0 < γ < 1`, and
$\mathbb{E}[\log^+ |X_{l,t}|] = \infty$, then on the event that the chain ever visits `l`, almost
every sample path in `MarkovModulatedSpace κ` exceeds every threshold `M > 0` at some time `t`. -/
theorem ae_exists_eq_imp_forall_pos_exists_lt_mul_abs {ν₀ : ProbabilityMeasure κ}
    {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ} {l : κ} {γ : ℝ}
    (hl : IsEssential Q l) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ)) :
    ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ,
      (∃ t₀ : ℕ, ω.1 t₀ = l) → ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)| := by
  have := Fintype.ofFinite κ
  have hrec := (isEssential_iff_isRecurrent Q l).mp hl
  have hcl := one_le_meanReturnTime_toReal hrec
  set P_K := markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
  set P_X := Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
  let S : Set (MarkovModulatedSpace κ) :=
    {ω | (∃ t₀ : ℕ, ω.1 t₀ = l) → ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)|}
  have hS_meas : MeasurableSet S := measurableSet_rootTestEvent l γ
  change ∀ᵐ ω ∂(P_K.prod P_X), ω ∈ S
  rw [ae_iff, show {a | a ∉ S} = Sᶜ from rfl, Measure.prod_apply hS_meas.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas.compl)]
  filter_upwards [ae_hitting_imp_tendsto_visitTime_div (ν₀ := ν₀) hrec] with w hw
  rw [Pi.zero_apply, show Prod.mk w ⁻¹' Sᶜ = {x | ¬ ((w, x) ∈ S)} from rfl, ← ae_iff]
  by_cases hhit : ∃ t₀ : ℕ, w t₀ = l
  · obtain ⟨t₀, ht₀⟩ := hhit
    obtain ⟨hwinf, hwlim⟩ := hw (ne_top_of_le_ne_top WithTop.coe_ne_top
      (hittingAfter_le_of_mem (Nat.zero_le t₀) (Set.mem_singleton_iff.mpr ht₀)))
    filter_upwards [ae_infinite_root_test_along_path hγ₀ hγ₁ hlog hwinf hcl hwlim] with x hx
    exact fun _ ↦ hx
  · exact Eventually.of_forall fun _ h ↦ False.elim (hhit h)

/-- Unconditional Borel–Cantelli root-test lemma when `l` is visited almost surely under `ν₀`. -/
theorem ae_exists_lt_mul_abs_of_ae_exists_eq {ν₀ : ProbabilityMeasure κ}
    {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ} {l : κ} {γ : ℝ}
    (hhit : ∀ᵐ w ∂markovChainLaw (ν₀ : Measure κ) (transitionKernel Q), ∃ t₀ : ℕ, w t₀ = l)
    (hl : IsEssential Q l) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ)) :
    ∀ M > 0, ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)| :=
  fun M hM ↦ by
    filter_upwards [ae_exists_eq_imp_forall_pos_exists_lt_mul_abs hl hγ₀ hγ₁ hlog,
      Measure.quasiMeasurePreserving_fst.ae hhit] with ω hω hhitω
    exact hω hhitω M hM

/-- Unconditional Borel–Cantelli root-test lemma started at a Dirac state `l`. -/
theorem ae_exists_lt_mul_abs_dirac {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {l : κ} {γ : ℝ} (hl : IsEssential Q l) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ)) :
    ∀ M > 0, ∀ᵐ ω ∂markovModulatedMeasure ⟨Measure.dirac l, Measure.dirac.isProbabilityMeasure⟩
      Q μ, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)| :=
  ae_exists_lt_mul_abs_of_ae_exists_eq (by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (transitionKernel Q) l] with w hw
    exact ⟨0, hw⟩) hl hγ₀ hγ₁ hlog

/-- Unconditional Borel–Cantelli root-test lemma when `transitionKernel Q` is irreducible. -/
theorem ae_exists_lt_mul_abs_of_isIrreducible {ν₀ : ProbabilityMeasure κ}
    {Q : κ → ProbabilityMeasure κ} (hirr : Kernel.IsIrreducible Measure.count (transitionKernel Q))
    {μ : κ → ProbabilityMeasure ℝ} {l : κ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ)) :
    ∀ M > 0, ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)| := by
  have : Kernel.IsIrreducible Measure.count (transitionKernel Q) := hirr
  have hrec : (transitionKernel Q).IsRecurrent l := Kernel.isRecurrent_of_finite l
  refine ae_exists_lt_mul_abs_of_ae_exists_eq ?_ ((isEssential_iff_isRecurrent Q l).mpr hrec)
    hγ₀ hγ₁ hlog
  filter_upwards [hrec.ae_hittingAfter_ne_top_of_isIrreducible (ν₀ : Measure κ) l] with w hw
  rw [ne_eq, hittingAfter_eq_top_iff] at hw
  push Not at hw
  obtain ⟨t₀, _, ht₀⟩ := hw
  exact ⟨t₀, ht₀⟩

/-- On the event of visiting an accessible essential state `l` with infinite $\log^+$-moment,
`modulatedPartialSum` diverges almost surely; in particular, `modulatedPartialSum` cannot
converge almost surely. -/
theorem not_ae_tendsto_modulatedPartialSum_of_isAccessible_isEssential
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {l : κ} {γ : ℝ} (hacc : IsAccessible ν₀ Q l) (hl : IsEssential Q l)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ)) :
    ¬ ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ,
      ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ (fun t z ↦ z.1 t)
        (fun l' t z ↦ z.2 (l', t)) n ω) atTop (𝓝 s) := by
  intro hae_conv
  have hhit_pos := hittingAfter_ne_top_pos_of_isAccessible hacc
    ((isEssential_iff_isRecurrent Q l).mp hl)
  set P := markovModulatedMeasure ν₀ Q μ
  have hfalse : ∀ᵐ ω ∂P, ¬ (∃ t₀ : ℕ, ω.1 t₀ = l) := by
    filter_upwards [hae_conv, ae_exists_eq_imp_forall_pos_exists_lt_mul_abs
      (ν₀ := ν₀) (Q := Q) (μ := μ) hl hγ₀ hγ₁ hlog] with ω ⟨s, hs⟩ hunbdd hhitω
    have hdiff : Tendsto (fun t : ℕ ↦ γ ^ t * ω.2 (ω.1 t, t)) atTop (𝓝 0) := by
      simpa [Function.comp_def, modulatedPartialSum_succ] using
        (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff.eventually (Metric.ball_mem_nhds 0 one_pos))
    obtain ⟨t, ht⟩ := hunbdd hhitω
      (max 1 (∑ t ∈ Finset.range N, γ ^ t * |ω.2 (ω.1 t, t)|) + 1) (by positivity)
    by_cases htN : t < N
    · exact ht.not_ge ((Finset.single_le_sum (f := fun k ↦ γ ^ k * |ω.2 (ω.1 k, k)|)
        (fun k _ ↦ mul_nonneg (pow_nonneg hγ₀.le k) (abs_nonneg _))
        (Finset.mem_range.mpr htN)).trans (le_trans (le_max_right _ _) (by linarith)))
    · have hball : |γ ^ t * ω.2 (ω.1 t, t)| < 1 := by
        simpa [Real.dist_eq, sub_zero] using hN t (Nat.le_of_not_lt htN)
      rw [abs_mul, abs_of_pos (pow_pos hγ₀ t)] at hball
      exact ht.not_ge (hball.le.trans (le_trans (le_max_left _ _) (by linarith)))
  have hzero : markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
      {w | hittingAfter (fun n x ↦ x n) {l} 0 w ≠ ⊤} = 0 := by
    have hsub : {ω : MarkovModulatedSpace κ | ∃ t₀ : ℕ, ω.1 t₀ = l} =
        Prod.fst ⁻¹' {w : ℕ → κ | hittingAfter (fun n x ↦ x n) {l} 0 w ≠ ⊤} := by
      ext ω; simp [hittingAfter_eq_top_iff]
    have hnull : P {ω : MarkovModulatedSpace κ | ∃ t₀ : ℕ, ω.1 t₀ = l} = 0 := by
      simpa using ae_iff.mp hfalse
    rw [hsub, ← Measure.map_apply measurable_fst
      (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton l) 0)] at hnull
    simpa [P, markovModulatedMeasure_def, Measure.map_fst_prod] using hnull
  exact hhit_pos.ne' hzero

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- **Reducible separation witness for the Borel–Cantelli root test.** On the two-state reducible
identity chain on `Bool` with uniform initial law `ν₀`, `true` is accessible and essential and has
infinite $\log^+$-moment under a dyadic heavy-tailed distribution, yet on the event `{K₀ = false}`
of probability `1/2`, all terms vanish and `1 < (1/2)^t * |ω.2 (ω.1 t, t)|` fails for all `t`. -/
theorem not_ae_exists_lt_mul_abs_reducible_witness :
    ∃ (ν₀ : ProbabilityMeasure Bool) (Q : Bool → ProbabilityMeasure Bool)
      (μ : Bool → ProbabilityMeasure ℝ),
      IsAccessible ν₀ Q true ∧ IsEssential Q true ∧
        ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ true : Measure ℝ) ∧
        ¬ ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ,
          ∃ t : ℕ, (1 : ℝ) < (1 / 2 : ℝ) ^ t * |ω.2 (ω.1 t, t)| := by
  have hsum_half : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    calc (1 / 2 : ℝ≥0∞) * (1 - 1 / 2)⁻¹ = (1 / 2 : ℝ≥0∞) * (1 / 2)⁻¹ := by
          congr 2; rw [one_div]; exact ENNReal.one_sub_inv_two
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let ν₀ : ProbabilityMeasure Bool :=
    ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false,
      ⟨by
        simp only [one_div, Bool.univ_eq, add_apply, smul_apply, MeasurableSpace.measurableSet_top,
          Measure.dirac_apply', mem_insert_iff, Bool.true_eq_false, mem_singleton_iff, or_true,
          indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, Bool.false_eq_true, or_false]
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩⟩
  let Q : Bool → ProbabilityMeasure Bool :=
    fun b ↦ ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩
  have hpow_dirac : ∀ (b : Bool) (n : ℕ), ((transitionKernel Q ^ n) b) = Measure.dirac b := by
    intro b n
    induction n with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ n ih =>
      rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply, ih, Measure.dirac_bind
        (Kernel.measurable _)]
      rfl
  let μ_true_meas : Measure ℝ :=
    Measure.sum fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (Real.exp (2 ^ (n + 1)))
  have hμ_true_prob : IsProbabilityMeasure μ_true_meas :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; simpa using hsum_half⟩
  let μ : Bool → ProbabilityMeasure ℝ :=
    fun b ↦ if b then ⟨μ_true_meas, hμ_true_prob⟩
      else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  refine ⟨ν₀, Q, μ, ⟨0, by simp [ν₀, Kernel.one_def]⟩, ?_, ?_, ?_⟩
  · intro j hlj
    obtain ⟨t, ht⟩ := (Kernel.reaches_def true j).mp hlj
    rw [hpow_dirac true t] at ht
    obtain rfl : j = true := by by_contra hne; simp [hne] at ht
    exact reaches_refl Q true
  · intro hint
    have hmeas_f : Measurable (fun x : ℝ ↦ ENNReal.ofReal (max (Real.log |x|) 0)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((Real.measurable_log.comp continuous_abs.measurable).max measurable_const)
    have hfin := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ le_max_right _ _)).1
      hint.2
    change ∫⁻ x, ENNReal.ofReal (max (Real.log |x|) 0) ∂μ_true_meas < ⊤ at hfin
    rw [lintegral_sum_measure (fun x : ℝ ↦ ENNReal.ofReal (max (Real.log |x|) 0))] at hfin
    have hterm : ∀ n : ℕ,
        (∫⁻ x, ENNReal.ofReal (max (Real.log |x|) 0)
          ∂((1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (Real.exp (2 ^ (n + 1))))) = 1 := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_f,
        abs_of_pos (lt_of_lt_of_le zero_lt_one (Real.one_le_exp_iff.mpr (by positivity))),
        Real.log_exp, max_eq_left (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, smul_eq_mul, ← mul_pow, one_div,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    simp_rw [hterm] at hfin
    simp at hfin
  · intro hae
    have hchain_false : ∀ᵐ w ∂markovChainLaw (Measure.dirac false) (transitionKernel Q),
        ∀ t : ℕ, w t = false := by
      rw [ae_all_iff]
      refine fun t ↦ ae_iff.mpr ?_
      rw [show {a : ℕ → Bool | ¬a t = false} = {w : ℕ → Bool | w t = true} from by
          ext w; cases w t <;> simp,
        Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _),
        hpow_dirac false t]
      simp
    have hK_pos : 0 < markovChainLaw (ν₀ : Measure Bool) (transitionKernel Q)
        {w | ∀ t : ℕ, w t = false} := by
      have hset : MeasurableSet {w : ℕ → Bool | ∀ t : ℕ, w t = false} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun t ↦
          (measurableSet_singleton false).preimage (measurable_pi_apply t)
      rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hset (Kernel.aemeasurable _),
        lintegral_fintype]
      have hmeas_one : (transitionKernel Q).markovChainKernel false
          {w | ∀ t : ℕ, w t = false} = 1 := by
        rw [Kernel.markovChainKernel_apply]
        exact (prob_compl_eq_zero_iff hset).1 (ae_iff.mp hchain_false)
      calc (0 : ℝ≥0∞) < (ν₀ : Measure Bool) {false} * 1 := by simp [ν₀]
        _ = (ν₀ : Measure Bool) {false} := mul_one _
        _ = (transitionKernel Q).markovChainKernel false {w | ∀ t : ℕ, w t = false} *
              (ν₀ : Measure Bool) {false} := by rw [hmeas_one, one_mul]
        _ ≤ _ := Finset.single_le_sum (f := fun x : Bool ↦
              (transitionKernel Q).markovChainKernel x {w | ∀ t : ℕ, w t = false} *
                (ν₀ : Measure Bool) {x}) (fun x _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ _))
              (Finset.mem_univ false)
    have hsetX : MeasurableSet {x : (Bool × ℕ) → ℝ | ∀ t : ℕ, x (false, t) = 0} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun t ↦
        (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply (false, t))
    have hX_one : Measure.infinitePi (fun p : Bool × ℕ ↦ (μ p.1 : Measure ℝ))
        {x | ∀ t : ℕ, x (false, t) = 0} = 1 :=
      (prob_compl_eq_zero_iff hsetX).1 (ae_iff.mp (ae_all_iff.2 fun t ↦ ae_iff.mpr (by
        change (Measure.infinitePi (fun p : Bool × ℕ ↦ (μ p.1 : Measure ℝ)))
          ((fun x : (Bool × ℕ) → ℝ ↦ x (false, t)) ⁻¹' {(0 : ℝ)}ᶜ) = 0
        rw [← Measure.map_apply (measurable_pi_apply (false, t))
          (measurableSet_singleton (0 : ℝ)).compl, Measure.infinitePi_map_eval]
        simp [μ])))
    have hprod_pos : 0 < (markovModulatedMeasure ν₀ Q μ) {ω : MarkovModulatedSpace Bool |
        (∀ t : ℕ, ω.1 t = false) ∧ (∀ t : ℕ, ω.2 (false, t) = 0)} := by
      rw [show {ω : MarkovModulatedSpace Bool |
          (∀ t : ℕ, ω.1 t = false) ∧ (∀ t : ℕ, ω.2 (false, t) = 0)} =
          {w : ℕ → Bool | ∀ t : ℕ, w t = false} ×ˢ
            {x : (Bool × ℕ) → ℝ | ∀ t : ℕ, x (false, t) = 0} from by ext ω; simp,
        markovModulatedMeasure_def, Measure.prod_prod, hX_one, mul_one]
      exact hK_pos
    have hdisj : {ω : MarkovModulatedSpace Bool |
        (∀ t : ℕ, ω.1 t = false) ∧ (∀ t : ℕ, ω.2 (false, t) = 0)} ⊆
        {ω : MarkovModulatedSpace Bool |
          ¬ ∃ t : ℕ, (1 : ℝ) < (1 / 2 : ℝ) ^ t * |ω.2 (ω.1 t, t)|} := by
      rintro ω ⟨h1, h2⟩ ⟨t, ht⟩
      rw [h1 t, h2 t] at ht
      norm_num at ht
    exact hprod_pos.ne' (measure_mono_null hdisj (ae_iff.mp hae))

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- **Lévy's symmetrization inequality (finite-horizon `Fin n` form).** For independent symmetric
real random variables `Z : Fin n → Ω → ℝ`, the probability that the final sum exceeds `C` in norm
is at least half the probability that the maximal partial sum up to `n` exceeds `C` in norm. -/
theorem levy_symmetrization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Fin n → Ω → ℝ} (hSymm : ∀ t, IdentDistrib (Z t) (fun ω ↦ -Z t ω) P P)
    (hIndep : iIndepFun Z P) (C : ℝ) :
    (1 / 2 : ℝ) * P.real {ω | ∃ (k : ℕ) (hk : k ≤ n), C < ‖∑ t : Fin k, Z (Fin.castLE hk t) ω‖} ≤
      P.real {ω | C < ‖∑ t : Fin n, Z t ω‖} := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  by_cases hC : C < 0
  · have huniv : {ω : Ω | C < ‖∑ t : Fin n, Z t ω‖} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le hC (norm_nonneg _)
    rw [huniv, probReal_univ]
    linarith [measureReal_le_one (μ := P)
      (s := {ω | ∃ (k : ℕ) (hk : k ≤ n), C < ‖∑ t : Fin k, Z (Fin.castLE hk t) ω‖})]
  · push Not at hC
    let Φ : Ω → (Fin n → ℝ) := fun ω t ↦ Z t ω
    have hΦ_ae : AEMeasurable Φ P :=
      aemeasurable_pi_iff.2 fun t ↦ (hSymm t).aemeasurable_fst
    have hmap_eq : P.map Φ = Measure.pi (fun t : Fin n ↦ P.map (Z t)) :=
      hIndep.map_fun_eq_pi_map fun t ↦ (hSymm t).aemeasurable_fst
    set μ : Measure (Fin n → ℝ) := Measure.pi (fun t : Fin n ↦ P.map (Z t))
    have : ∀ t : Fin n, IsProbabilityMeasure (P.map (Z t)) := fun t ↦
      ⟨by rw [Measure.map_apply_of_aemeasurable (hSymm t).aemeasurable_fst MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    let partialSum : ℕ → (Fin n → ℝ) → ℝ :=
      fun k x ↦ ∑ t : Fin n, if t.1 < k then x t else 0
    have hpartialSum_meas : ∀ k : ℕ, Measurable (partialSum k) := fun k ↦
      Finset.measurable_sum Finset.univ fun t _ ↦
        Measurable.ite (by by_cases h : t.1 < k <;> simp [h])
          (measurable_pi_apply t) measurable_const
    have hcast_eq : ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ),
        (∑ t : Fin k, x (Fin.castLE hk t)) = partialSum k x := fun k hk x ↦ by
      symm
      dsimp only [partialSum]
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun (t : Fin n) ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun t₁ _ t₂ _ h ↦ by ext1; simpa using congrArg Fin.val h)
        (fun s _ ↦ ⟨Fin.castLE hk s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    let A : Set (Fin n → ℝ) := {x | ∃ k ≤ n, C < ‖partialSum k x‖}
    let B : Set (Fin n → ℝ) := {x | C < ‖partialSum n x‖}
    let Apiece : ℕ → Set (Fin n → ℝ) :=
      fun k ↦ {x | (∀ j < k, ‖partialSum j x‖ ≤ C) ∧ C < ‖partialSum k x‖}
    have hA_meas : MeasurableSet A := by
      have heqA : A = ⋃ k ∈ Finset.range (n + 1), {x : Fin n → ℝ | C < ‖partialSum k x‖} := by
        ext x; simp only [A, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
        exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, by omega, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, by omega, h⟩⟩
      rw [heqA]
      exact Finset.measurableSet_biUnion (Finset.range (n + 1)) fun k _ ↦
        measurableSet_lt measurable_const (continuous_norm.measurable.comp (hpartialSum_meas k))
    have hB_meas : MeasurableSet B :=
      measurableSet_lt measurable_const (continuous_norm.measurable.comp (hpartialSum_meas n))
    have hApiece_meas : ∀ k : ℕ, MeasurableSet (Apiece k) := fun k ↦ by
      have hm1 : MeasurableSet {x : Fin n → ℝ | ∀ j < k, ‖partialSum j x‖ ≤ C} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (continuous_norm.measurable.comp (hpartialSum_meas j)) measurable_const
      exact hm1.inter
        (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hpartialSum_meas k)))
    have hPA : P.real {ω | ∃ (k : ℕ) (hk : k ≤ n),
        C < ‖∑ t : Fin k, Z (Fin.castLE hk t) ω‖} = μ.real A := by
      have hpre : Φ ⁻¹' A = {ω | ∃ (k : ℕ) (hk : k ≤ n),
          C < ‖∑ t : Fin k, Z (Fin.castLE hk t) ω‖} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
        refine ⟨fun ⟨k, hk, hlt⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hlt⟩ ↦ ⟨k, hk, ?_⟩⟩
        · rw [hcast_eq k hk (Φ ω)]; exact hlt
        · rw [← hcast_eq k hk (Φ ω)]; exact hlt
      rw [← hpre, Measure.real, Measure.real, ← hmap_eq,
        Measure.map_apply_of_aemeasurable hΦ_ae hA_meas]
    have hPB : P.real {ω | C < ‖∑ t : Fin n, Z t ω‖} = μ.real B := by
      have hpre : Φ ⁻¹' B = {ω | C < ‖∑ t : Fin n, Z t ω‖} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
        rw [show (∑ t : Fin n, Z t ω) = partialSum n (Φ ω) from by
          simpa [Φ] using hcast_eq n le_rfl (Φ ω)]
      rw [← hpre, Measure.real, Measure.real, ← hmap_eq,
        Measure.map_apply_of_aemeasurable hΦ_ae hB_meas]
    have hpart : A = ⋃ k ∈ Finset.Icc 1 n, Apiece k := by
      classical
      ext x
      simp only [A, Apiece, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k₀, hk₀, hlt₀⟩ ↦ ?_, fun ⟨k, ⟨_, hk_le⟩, _, hk_spec⟩ ↦ ⟨k, hk_le, hk_spec⟩⟩
      have hex : ∃ j, C < ‖partialSum j x‖ := ⟨k₀, hlt₀⟩
      let k := Nat.find hex
      have hk_spec : C < ‖partialSum k x‖ := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra! hlt1
        have hk0 : k = 0 := by omega
        rw [hk0, show partialSum 0 x = 0 by simp [partialSum], norm_zero] at hk_spec
        exact hk_spec.not_ge hC
      exact ⟨k, ⟨hk_pos, (Nat.find_le hlt₀).trans hk₀⟩,
        fun j hj ↦ not_lt.mp (Nat.find_min hex hj), hk_spec⟩
    have hdisj : Set.Pairwise (↑(Finset.Icc 1 n)) (Function.onFun Disjoint Apiece) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx₁.2.not_ge (hx₂.1 k₁ hlt)
      · exact hx₂.2.not_ge (hx₁.1 k₂ hgt)
    let flip : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k x t ↦ if k ≤ t.1 then -x t else x t
    have hmp : ∀ k : ℕ, MeasurePreserving (flip k) μ μ := fun k ↦ by
      dsimp only [flip, μ]
      refine measurePreserving_pi (fun t : Fin n ↦ P.map (Z t))
        (fun t : Fin n ↦ P.map (Z t))
        (f := fun (t : Fin n) (x : ℝ) ↦ if k ≤ t.1 then -x else x) fun t ↦ ?_
      by_cases hkt : k ≤ t.1
      · simp only [hkt, ↓reduceIte]
        exact ⟨measurable_neg, by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
            (hSymm t).aemeasurable_fst]
          exact (hSymm t).map_eq.symm⟩
      · simp only [hkt, ↓reduceIte]
        exact MeasurePreserving.id _
    have hflip_prefix : ∀ (k j : ℕ), j ≤ k → ∀ x : Fin n → ℝ,
        partialSum j (flip k x) = partialSum j x := fun k j hjk x ↦
      Finset.sum_congr rfl fun t _ ↦ by
        split_ifs with htj
        · have hnot : ¬ (k ≤ t.1) := by omega
          simp [flip, hnot]
        · rfl
    have hflip_sum : ∀ (k : ℕ) (x : Fin n → ℝ),
        partialSum n x + partialSum n (flip k x) = 2 * partialSum k x := fun k x ↦ by
      simp only [partialSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [t.isLt, ↓reduceIte, flip]
      by_cases hkt : k ≤ t.1
      · have hnot : ¬ (t.1 < k) := by omega
        simp [hkt, hnot]
      · have hlt : t.1 < k := by omega
        simp [hkt, hlt]; ring
    have hpiece_le : ∀ k ∈ Finset.Icc 1 n, μ (Apiece k) ≤ 2 * μ (Apiece k ∩ B) := fun k _ ↦ by
      have hsub : Apiece k ⊆ (Apiece k ∩ B) ∪ (flip k ⁻¹' (Apiece k ∩ B)) := fun x hx ↦ by
        by_cases hxB : x ∈ B
        · exact Or.inl ⟨hx, hxB⟩
        · refine Or.inr ⟨⟨fun j hj ↦ (hflip_prefix k j hj.le x).symm ▸ hx.1 j hj,
            (hflip_prefix k k le_rfl x).symm ▸ hx.2⟩, ?_⟩
          simp only [B, Set.mem_ofPred_eq] at hxB ⊢
          push Not at hxB
          have htri := norm_add_le (partialSum n x) (partialSum n (flip k x))
          rw [hflip_sum k x, norm_mul, Real.norm_ofNat] at htri
          linarith [hx.2]
      calc μ (Apiece k)
          ≤ μ ((Apiece k ∩ B) ∪ (flip k ⁻¹' (Apiece k ∩ B))) := measure_mono hsub
        _ ≤ μ (Apiece k ∩ B) + μ (flip k ⁻¹' (Apiece k ∩ B)) := measure_union_le _ _
        _ = 2 * μ (Apiece k ∩ B) := by
            rw [(hmp k).measure_preimage ((hApiece_meas k).inter hB_meas).nullMeasurableSet,
              two_mul]
    have hμ_le : μ A ≤ 2 * μ B := by
      calc μ A
          = μ (⋃ k ∈ Finset.Icc 1 n, Apiece k) := by rw [hpart]
        _ = ∑ k ∈ Finset.Icc 1 n, μ (Apiece k) :=
            measure_biUnion_finset hdisj fun k _ ↦ hApiece_meas k
        _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * μ (Apiece k ∩ B) := Finset.sum_le_sum hpiece_le
        _ = 2 * ∑ k ∈ Finset.Icc 1 n, μ (Apiece k ∩ B) := (Finset.mul_sum _ _ _).symm
        _ = 2 * μ (⋃ k ∈ Finset.Icc 1 n, Apiece k ∩ B) := by
            rw [measure_biUnion_finset
              (hdisj.mono' fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left)
              fun k _ ↦ (hApiece_meas k).inter hB_meas]
        _ = 2 * μ (A ∩ B) := by
            congr 2; ext x
            simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, hpart]
        _ ≤ 2 * μ B := mul_le_mul_right (measure_mono Set.inter_subset_right) 2
    have hμ_real : μ.real A ≤ 2 * μ.real B := by
      simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) hμ_le
    rw [hPA, hPB]
    linarith

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- **Lévy's symmetrization inequality (`ℕ`-indexed `Finset.range` form).** -/
theorem levy_symmetrization_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hSymm : ∀ t, IdentDistrib (Z t) (fun ω ↦ -Z t ω) P P)
    (hIndep : iIndepFun Z P) (n : ℕ) (C : ℝ) :
    (1 / 2 : ℝ) * P.real {ω | ∃ k ≤ n, C < ‖∑ t ∈ Finset.range k, Z t ω‖} ≤
      P.real {ω | C < ‖∑ t ∈ Finset.range n, Z t ω‖} := by
  have hlevy := levy_symmetrization (fun t : Fin n ↦ hSymm t.1)
    (hIndep.precomp Fin.val_injective) C
  have hset1 : {ω : Ω | ∃ (k : ℕ) (hk : k ≤ n),
      C < ‖∑ t : Fin k, Z (Fin.castLE hk t).1 ω‖} =
      {ω : Ω | ∃ k ≤ n, C < ‖∑ t ∈ Finset.range k, Z t ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, hlt⟩ ↦ ⟨k, hk, by
        simpa only [Fin.val_castLE, Fin.sum_univ_eq_sum_range (fun t ↦ Z t ω) k] using hlt⟩,
      fun ⟨k, hk, hlt⟩ ↦ ⟨k, hk, by
        simpa only [Fin.val_castLE, Fin.sum_univ_eq_sum_range (fun t ↦ Z t ω) k] using hlt⟩⟩
  have hset2 : {ω : Ω | C < ‖∑ t : Fin n, Z t.1 ω‖} =
      {ω : Ω | C < ‖∑ t ∈ Finset.range n, Z t ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.sum_univ_eq_sum_range (fun t ↦ Z t ω) n]
  rwa [hset1, hset2] at hlevy

end ReturnTimeAndSymmetrization

end Papers.arxiv_2202_00081
