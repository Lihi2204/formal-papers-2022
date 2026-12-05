module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiu Hart, Yosef Rinott, "Posterior
   Probabilities: Dominance and Optimism", arXiv:2209.11601 (v1),
   https://arxiv.org/abs/2209.11601, DOI: https://doi.org/10.1016/j.econlet.2020.109352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11601.Defs
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary-Condition Counterexamples for Support and Zero-Measure Assumptions

Machine-checked counterexamples on `Fin 3` documenting the support boundary conditions in Section 2
and Subsection 2.1 of Sergiu Hart and Yosef Rinott, *"Posterior Probabilities: Dominance and
Optimism"*, `arXiv:2209.11601v1` (*Economics Letters* 194, September 2020, Article 109352), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_11601.IsMonotonicStrengthening.absolutelyContinuous`: every monotonic
  strengthening $\widetilde{\pi}$ of $\pi$ satisfies $\widetilde{\pi} \ll \pi$.
* `Papers.arxiv_2209_11601.prop4ErratumPrior`,
  `Papers.arxiv_2209_11601.prop4ErratumAltPrior`,
  `Papers.arxiv_2209_11601.not_mem_convexHull_prop4Erratum`,
  `Papers.arxiv_2209_11601.counterexample_prop4_without_abs_cont`: explicit counterexample on
  `Fin 3` ($\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, $\widetilde{\pi} = \delta_2$) where
  $\widetilde{\pi} \ge_{\mathrm{lr}} \pi$ holds under the cross-multiplication convention, while
  both membership in the upper-set conditioned convex hull and monotonic strengthening fail because
  $\widetilde{\pi}$ is not absolutely continuous with respect to $\pi$.
* `Papers.arxiv_2209_11601.twoSetsErratumPrior`,
  `Papers.arxiv_2209_11601.twoSetsErratumAltPrior`,
  `Papers.arxiv_2209_11601.twoSetsErratumGamma1`,
  `Papers.arxiv_2209_11601.twoSetsErratumGamma2`,
  `Papers.arxiv_2209_11601.counterexample_two_sets_without_symmDiff_pos`: explicit
  counterexample on `Fin 3` ($\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$,
  $\Gamma_1 = \{2\}$, $\Gamma_2 = \{1, 2\}$, $\widetilde{\pi} = \delta_2$) showing that distinct
  events $\Gamma_1 \neq \Gamma_2$ differing only on a $\pi$-null set allow simultaneous
  $\Gamma_1$-optimism and $\Gamma_2$-optimism with $\widetilde{\pi} \neq \pi$.
* `Papers.arxiv_2209_11601.bobCarrollErratumBobPrior`,
  `Papers.arxiv_2209_11601.counterexample_bob_carroll_without_abs_cont`: explicit counterexample
  on `Fin 3` ($\pi_A = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, uniform $\pi_B$,
  $\pi_C = \delta_2$, $\sigma = \mathrm{id}$, $\Gamma = \{1, 2\}$) where $\pi_C$ is a monotonic
  strengthening of $\pi_B$, yet signal $2$ has zero probability under $\pi_A$ and positive
  probability under $\pi_B$ and $\pi_C$, and likelihood-ratio dominance fails under prior-fallback
  off-path beliefs when `(σ ∘ₘ π_B) ≪ (σ ∘ₘ π_A)` is omitted.

## Source correspondence

* `2.tex`:
  - Two-set uniqueness remark in Subsection 2.1 (lines 369–372) →
    `counterexample_two_sets_without_symmDiff_pos`.
  - Proposition 4 (, lines 409–424) →
    `counterexample_prop4_without_abs_cont`.
  - Three-agent Bob–Carroll comparison in Subsection 2.1 (lines 458–471) →
    `counterexample_bob_carroll_without_abs_cont`.
* `3.tex`:
  - Full-support reduction `"without loss of generality that \pi(\theta) > 0 for all \theta \in
    \Theta"` in the proof of Proposition 4 (lines 240–243) →
    `IsMonotonicStrengthening.absolutelyContinuous`,
    `not_mem_convexHull_prop4Erratum`,
    `counterexample_prop4_without_abs_cont`.

## Formalization Notes

1. **Zero-prior state boundary condition in Proposition 4 (`2.tex:409-424`, `3.tex:240-243`)**:
   Under the cross-multiplication ratio order (`3.tex:240-241`), restricting to states with
   $\pi(\theta) > 0$ (`3.tex:242-243`) requires $\widetilde{\pi} \ll \pi$ (automatic when
   $\pi(\theta) > 0$ for all $\theta \in \Theta$). Without $\widetilde{\pi} \ll \pi$,
   `counterexample_prop4_without_abs_cont` exhibits probability measures $\pi, \widetilde{\pi}$ on
   `Fin 3` satisfying $\widetilde{\pi} \ge_{\mathrm{lr}} \pi$ (`(c)`) while failing both
   convex-hull membership (`(b)`) and monotonic strengthening (`(a)`).
2. **Non-null symmetric difference condition in the two-set optimism remark (`2.tex:369-372`)**:
   Simultaneous $\Gamma_1$-optimism and $\Gamma_2$-optimism forces $\widetilde{\pi} = \pi$ when
   $\pi(\Gamma_1 \triangle \Gamma_2) > 0$ (automatic under full support $\pi(\theta) > 0$ for
   distinct $\Gamma_1 \neq \Gamma_2$ with $0 < \pi(\Gamma_i) < 1$). When
   $\pi(\Gamma_1 \triangle \Gamma_2) = 0$, `counterexample_two_sets_without_symmDiff_pos` exhibits
   $\Gamma_1 \neq \Gamma_2$ with $\pi(\Gamma_1) = \pi(\Gamma_2) = 1/2$ and $\widetilde{\pi} \neq
   \pi$ simultaneously $\Gamma_1$-optimistic and $\Gamma_2$-optimistic.
3. **Signal-support condition in the three-agent comparison (`2.tex:458-471`)**:
   When Alice's prior assigns zero probability to a state given positive probability by Bob, a
   signal emitted in that state has zero probability under Alice's prior (leaving Bayes' formula
   undefined) while occurring with positive probability under Bob's and Carroll's priors;
   `counterexample_bob_carroll_without_abs_cont` verifies this off-path signal occurrence and the
   failure of likelihood-ratio dominance under prior-fallback off-path beliefs.
-/

public section

namespace Papers.arxiv_2209_11601

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

/-! ### Absolute continuity of monotonic strengthenings -/

/-- Every monotonic strengthening $\widetilde{\pi}$ of $\pi$ is absolutely continuous with respect
to $\pi$. -/
theorem IsMonotonicStrengthening.absolutelyContinuous {Θ : Type*} [MeasurableSpace Θ] [Preorder Θ]
    {π π' : Measure Θ} (h : IsMonotonicStrengthening π π') : π' ≪ π := by
  induction h with
  | refl => exact Measure.AbsolutelyContinuous.rfl
  | @step π₂ _ Γ _ _ _ hstep ih =>
    obtain ⟨a, _, rfl⟩ := isGammaStrengthening_iff.1 hstep
    refine Measure.AbsolutelyContinuous.mk fun A _ hπA ↦ ?_
    have h₂A : π₂ A = 0 := ih hπA
    have hcondA : (π₂[|Γ]) A = 0 := cond_absolutelyContinuous h₂A
    simp [add_apply, smul_apply, h₂A, hcondA]

/-! ### Counterexample 1: Proposition 4 without $\widetilde{\pi} \ll \pi$ -/

section Prop4Counterexample

/-- Alice's prior $\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `Fin 3`, assigning mass $0$
to state $2$. -/
noncomputable def prop4ErratumPrior : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `prop4ErratumPrior`. -/
lemma prop4ErratumPrior_def :
    prop4ErratumPrior =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

/-- Carroll's prior $\widetilde{\pi} = \delta_2$ on `Fin 3`, concentrated on the $\pi$-null state
$2$. -/
noncomputable def prop4ErratumAltPrior : Measure (Fin 3) :=
  Measure.dirac 2

/-- Definitional unfolding of `prop4ErratumAltPrior`. -/
lemma prop4ErratumAltPrior_def : prop4ErratumAltPrior = Measure.dirac 2 := by rfl

/-- `prop4ErratumPrior` is a probability measure on `Fin 3`. -/
instance isProbabilityMeasure_prop4ErratumPrior : IsProbabilityMeasure prop4ErratumPrior := by
  refine ⟨?_⟩
  rw [prop4ErratumPrior_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- `prop4ErratumAltPrior` is a probability measure on `Fin 3`. -/
instance isProbabilityMeasure_prop4ErratumAltPrior :
    IsProbabilityMeasure prop4ErratumAltPrior := by
  rw [prop4ErratumAltPrior_def]
  infer_instance

private lemma prop4ErratumPrior_real_vals :
    prop4ErratumPrior.real {0} = 1 / 2 ∧
    prop4ErratumPrior.real {1} = 1 / 2 ∧
    prop4ErratumPrior.real {2} = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : prop4ErratumPrior {0} = 1 / 2 := by
      rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
    rw [measureReal_def, h, ENNReal.toReal_div]; norm_num
  · have h : prop4ErratumPrior {1} = 1 / 2 := by
      rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
    rw [measureReal_def, h, ENNReal.toReal_div]; norm_num
  · have h : prop4ErratumPrior {2} = 0 := by
      rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
    rw [measureReal_def, h, ENNReal.toReal_zero]

private lemma prop4ErratumAltPrior_real_vals :
    prop4ErratumAltPrior.real {0} = 0 ∧
    prop4ErratumAltPrior.real {1} = 0 ∧
    prop4ErratumAltPrior.real {2} = 1 := by
  rw [prop4ErratumAltPrior_def]
  refine ⟨?_, ?_, ?_⟩ <;> simp [measureReal_def]

/-- `prop4ErratumAltPrior` is not absolutely continuous with respect to `prop4ErratumPrior`. -/
theorem not_absolutelyContinuous_prop4Erratum :
    ¬ (prop4ErratumAltPrior ≪ prop4ErratumPrior) := by
  intro habs
  have h0 : prop4ErratumPrior {2} = 0 := by
    rw [prop4ErratumPrior_def]
    simp [add_apply, smul_apply]
  have h2 : prop4ErratumAltPrior {2} = 0 := habs h0
  rw [prop4ErratumAltPrior_def, Measure.dirac_apply_of_mem (mem_singleton 2)] at h2
  exact one_ne_zero h2

/-- Under the cross-multiplication likelihood-ratio order, `prop4ErratumAltPrior` dominates
`prop4ErratumPrior`: $\delta_2 \ge_{\mathrm{lr}} \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$. -/
theorem lawLRDominated_prop4Erratum :
    LawLRDominated prop4ErratumPrior prop4ErratumAltPrior := by
  obtain ⟨h0, h1, h2⟩ := prop4ErratumPrior_real_vals
  obtain ⟨h0', h1', h2'⟩ := prop4ErratumAltPrior_real_vals
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  fin_cases x <;> fin_cases y <;> dsimp at hxy ⊢
  all_goals simp_all

/-- `prop4ErratumAltPrior` is not a monotonic strengthening of `prop4ErratumPrior`. -/
theorem not_isMonotonicStrengthening_prop4Erratum :
    ¬ IsMonotonicStrengthening prop4ErratumPrior prop4ErratumAltPrior :=
  fun h ↦ not_absolutelyContinuous_prop4Erratum h.absolutelyContinuous

/-- `pmfVec prop4ErratumAltPrior` does not belong to the convex hull of the upper-set conditioned
probability vectors `pmfVec (prop4ErratumPrior[|Γ])` (`Γ` upper set with
`prop4ErratumPrior Γ ≠ 0`). -/
theorem not_mem_convexHull_prop4Erratum :
    pmfVec prop4ErratumAltPrior ∉ convexHull ℝ
      {v : Fin 3 → ℝ | ∃ Γ : Set (Fin 3),
        IsUpperSet Γ ∧ prop4ErratumPrior Γ ≠ 0 ∧ v = pmfVec (prop4ErratumPrior[|Γ])} := by
  intro hmem
  let H : Set (Fin 3 → ℝ) := {v | v 2 = 0}
  have hH_conv : Convex ℝ H := fun u hu w hw a b _ _ _ ↦ by
    change a * u 2 + b * w 2 = 0
    rw [hu, hw, mul_zero, mul_zero, add_zero]
  have hp2 : prop4ErratumPrior {2} = 0 := by
    rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
  have hsub :
      {v : Fin 3 → ℝ | ∃ Γ : Set (Fin 3),
        IsUpperSet Γ ∧ prop4ErratumPrior Γ ≠ 0 ∧ v = pmfVec (prop4ErratumPrior[|Γ])} ⊆ H := by
    rintro v ⟨Γ, _, _, rfl⟩
    have hc2 : (prop4ErratumPrior[|Γ]) {2} = 0 := cond_absolutelyContinuous hp2
    simp [H, pmfVec_apply, measureReal_def, hc2]
  have hmemH : pmfVec prop4ErratumAltPrior ∈ H := convexHull_min hsub hH_conv hmem
  have hval : pmfVec prop4ErratumAltPrior 2 = 0 := hmemH
  rw [pmfVec_apply, prop4ErratumAltPrior_real_vals.2.2] at hval
  exact one_ne_zero hval

/-- Counterexample showing that without $\widetilde{\pi} \ll \pi$, likelihood-ratio dominance
$\widetilde{\pi} \ge_{\mathrm{lr}} \pi$ on `Fin 3` ($\pi = \frac{1}{2}\delta_0 +
\frac{1}{2}\delta_1$, $\widetilde{\pi} = \delta_2$) implies neither membership in the upper-set
conditioned convex hull nor `IsMonotonicStrengthening π π'`. -/
theorem counterexample_prop4_without_abs_cont :
    let π : Measure (Fin 3) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let π' : Measure (Fin 3) := Measure.dirac 2
    IsProbabilityMeasure π ∧ IsProbabilityMeasure π' ∧ ¬ (π' ≪ π) ∧
      LawLRDominated π π' ∧
      pmfVec π' ∉ convexHull ℝ
        {v : Fin 3 → ℝ | ∃ Γ : Set (Fin 3),
          IsUpperSet Γ ∧ π Γ ≠ 0 ∧ v = pmfVec (π[|Γ])} ∧
      ¬ IsMonotonicStrengthening π π' := by
  change IsProbabilityMeasure prop4ErratumPrior ∧
    IsProbabilityMeasure prop4ErratumAltPrior ∧
    ¬ (prop4ErratumAltPrior ≪ prop4ErratumPrior) ∧
    LawLRDominated prop4ErratumPrior prop4ErratumAltPrior ∧
    pmfVec prop4ErratumAltPrior ∉ convexHull ℝ
      {v : Fin 3 → ℝ | ∃ Γ : Set (Fin 3),
        IsUpperSet Γ ∧ prop4ErratumPrior Γ ≠ 0 ∧ v = pmfVec (prop4ErratumPrior[|Γ])} ∧
    ¬ IsMonotonicStrengthening prop4ErratumPrior prop4ErratumAltPrior
  exact ⟨isProbabilityMeasure_prop4ErratumPrior,
    isProbabilityMeasure_prop4ErratumAltPrior,
    not_absolutelyContinuous_prop4Erratum,
    lawLRDominated_prop4Erratum,
    not_mem_convexHull_prop4Erratum,
    not_isMonotonicStrengthening_prop4Erratum⟩

end Prop4Counterexample

/-! ### Counterexample 2: Two-set optimism without $\pi(\Gamma_1 \triangle \Gamma_2) > 0$ -/

section TwoSetsCounterexample

/-- Alice's prior $\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ on `Fin 3`, assigning mass $0$
to state $1$. -/
noncomputable def twoSetsErratumPrior : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional unfolding of `twoSetsErratumPrior`. -/
lemma twoSetsErratumPrior_def :
    twoSetsErratumPrior =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 := by rfl

/-- Carroll's prior $\widetilde{\pi} = \delta_2$ on `Fin 3`. -/
noncomputable def twoSetsErratumAltPrior : Measure (Fin 3) :=
  Measure.dirac 2

/-- Definitional unfolding of `twoSetsErratumAltPrior`. -/
lemma twoSetsErratumAltPrior_def : twoSetsErratumAltPrior = Measure.dirac 2 := by rfl

/-- First target event $\Gamma_1 = \{2\} \subseteq \mathrm{Fin}\,3$. -/
def twoSetsErratumGamma1 : Set (Fin 3) := {2}

/-- Definitional unfolding of `twoSetsErratumGamma1`. -/
lemma twoSetsErratumGamma1_def : twoSetsErratumGamma1 = ({2} : Set (Fin 3)) := by rfl

/-- Second target event $\Gamma_2 = \{1, 2\} \subseteq \mathrm{Fin}\,3$, differing from $\Gamma_1$
on the $\pi$-null state $1$. -/
def twoSetsErratumGamma2 : Set (Fin 3) := {1, 2}

/-- Definitional unfolding of `twoSetsErratumGamma2`. -/
lemma twoSetsErratumGamma2_def : twoSetsErratumGamma2 = ({1, 2} : Set (Fin 3)) := by rfl

/-- `twoSetsErratumPrior` is a probability measure on `Fin 3`. -/
instance isProbabilityMeasure_twoSetsErratumPrior : IsProbabilityMeasure twoSetsErratumPrior := by
  refine ⟨?_⟩
  rw [twoSetsErratumPrior_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- `twoSetsErratumAltPrior` is a probability measure on `Fin 3`. -/
instance isProbabilityMeasure_twoSetsErratumAltPrior :
    IsProbabilityMeasure twoSetsErratumAltPrior := by
  rw [twoSetsErratumAltPrior_def]
  infer_instance

/-- Both $\Gamma_1 = \{2\}$ and $\Gamma_2 = \{1, 2\}$ have non-trivial prior probability $1/2 \in
(0, 1)$ under `twoSetsErratumPrior`. -/
theorem twoSetsErratumPrior_real_gammas :
    twoSetsErratumPrior.real twoSetsErratumGamma1 = 1 / 2 ∧
    twoSetsErratumPrior.real twoSetsErratumGamma2 = 1 / 2 := by
  have hm1 : twoSetsErratumPrior twoSetsErratumGamma1 = 1 / 2 := by
    rw [twoSetsErratumPrior_def, twoSetsErratumGamma1_def]
    simp [add_apply, smul_apply]
  have hm2 : twoSetsErratumPrior twoSetsErratumGamma2 = 1 / 2 := by
    rw [twoSetsErratumPrior_def, twoSetsErratumGamma2_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp
  constructor
  · rw [measureReal_def, hm1, ENNReal.toReal_div]; norm_num
  · rw [measureReal_def, hm2, ENNReal.toReal_div]; norm_num

private lemma twoSetsErratum_cond_eq_dirac_two {Γ : Set (Fin 3)}
    (h0 : (0 : Fin 3) ∉ Γ) (h2 : (2 : Fin 3) ∈ Γ) :
    twoSetsErratumPrior[|Γ] = Measure.dirac 2 := by
  have hmΓ : twoSetsErratumPrior Γ = 1 / 2 := by
    rw [twoSetsErratumPrior_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp [h0, h2]
  have hmΓ_nz : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have hmΓ_nt : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  ext A hA
  rw [cond_apply (Set.toFinite Γ).measurableSet, hmΓ, Measure.dirac_apply' 2 hA]
  by_cases h2A : (2 : Fin 3) ∈ A
  · have hinter : twoSetsErratumPrior (Γ ∩ A) = 1 / 2 := by
      rw [twoSetsErratumPrior_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ ((Set.toFinite Γ).measurableSet.inter hA),
        Measure.dirac_apply' _ ((Set.toFinite Γ).measurableSet.inter hA)]
      simp [h0, h2, h2A]
    rw [hinter, indicator_of_mem h2A, Pi.one_apply]
    exact ENNReal.inv_mul_cancel hmΓ_nz hmΓ_nt
  · have hinter : twoSetsErratumPrior (Γ ∩ A) = 0 := by
      rw [twoSetsErratumPrior_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ ((Set.toFinite Γ).measurableSet.inter hA),
        Measure.dirac_apply' _ ((Set.toFinite Γ).measurableSet.inter hA)]
      simp [h0, h2, h2A]
    rw [hinter, indicator_of_notMem h2A, mul_zero]

private lemma lrDominated_posteriorLaw_of_cond_eq {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (σ : Kernel (Fin 3) S) [IsMarkovKernel σ]
    {Γ : Set (Fin 3)} (hΓ_pos : 0 < twoSetsErratumPrior.real Γ)
    (hcond : twoSetsErratumPrior[|Γ] = twoSetsErratumAltPrior) :
    LawLRDominated
      (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumPrior))
      (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumAltPrior)) := by
  classical
  let _ := Fintype.ofFinite S
  have hmul : ∀ q : ℝ,
      twoSetsErratumPrior.real Γ *
          (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumAltPrior)).real {q} =
        q * (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumPrior)).real {q} := by
    intro q
    rw [← hcond]
    have hΓ_nz : twoSetsErratumPrior Γ ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hΓ_pos
      exact lt_irrefl 0 hΓ_pos
    have _ : IsProbabilityMeasure (twoSetsErratumPrior[|Γ]) := cond_isProbabilityMeasure hΓ_nz
    rw [posteriorLaw_apply_singleton, posteriorLaw_apply_singleton,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsq : posteriorProb twoSetsErratumPrior σ Γ s = q
    · simp only [mem_ofPred_eq, hsq, indicator_of_mem]
      rw [← hsq, ← posteriorProb_mul_signal_eq]
    · simp [hsq]
  rw [lawLRDominated_iff_mul_le_mul]
  intro q₁ q₂ hq
  set m₁ := (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumPrior)).real {q₁}
  set m₂ := (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumPrior)).real {q₂}
  set n₁ := (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumAltPrior)).real {q₁}
  set n₂ := (posteriorLaw twoSetsErratumPrior σ Γ (σ ∘ₘ twoSetsErratumAltPrior)).real {q₂}
  have heq₁ : twoSetsErratumPrior.real Γ * n₁ = q₁ * m₁ := hmul q₁
  have heq₂ : twoSetsErratumPrior.real Γ * n₂ = q₂ * m₂ := hmul q₂
  have hprod : 0 ≤ m₁ * m₂ := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hq_mul := mul_le_mul_of_nonneg_right hq hprod
  have hscale :
      twoSetsErratumPrior.real Γ * (m₂ * n₁) ≤ twoSetsErratumPrior.real Γ * (m₁ * n₂) := by
    calc
      twoSetsErratumPrior.real Γ * (m₂ * n₁) = m₂ * (twoSetsErratumPrior.real Γ * n₁) := by ring
      _ = q₁ * (m₁ * m₂) := by rw [heq₁]; ring
      _ ≤ q₂ * (m₁ * m₂) := hq_mul
      _ = m₁ * (q₂ * m₂) := by ring
      _ = m₁ * (twoSetsErratumPrior.real Γ * n₂) := by rw [heq₂]
      _ = twoSetsErratumPrior.real Γ * (m₁ * n₂) := by ring
  exact le_of_mul_le_mul_left hscale hΓ_pos

/-- `twoSetsErratumAltPrior` is $\Gamma_1$-optimistic relative to `twoSetsErratumPrior`. -/
theorem isGammaOptimistic_twoSetsErratum_gamma1 :
    IsGammaOptimistic twoSetsErratumPrior twoSetsErratumAltPrior twoSetsErratumGamma1 := by
  rw [isGammaOptimistic_iff]
  intro S _ _ _ σ hmarkov
  have hpos : 0 < twoSetsErratumPrior.real twoSetsErratumGamma1 := by
    rw [twoSetsErratumPrior_real_gammas.1]; norm_num
  have hcond : twoSetsErratumPrior[|twoSetsErratumGamma1] = twoSetsErratumAltPrior := by
    rw [twoSetsErratumAltPrior_def]
    exact twoSetsErratum_cond_eq_dirac_two
      (by simp [twoSetsErratumGamma1_def]) (by simp [twoSetsErratumGamma1_def])
  exact lrDominated_posteriorLaw_of_cond_eq σ hpos hcond

/-- `twoSetsErratumAltPrior` is $\Gamma_2$-optimistic relative to `twoSetsErratumPrior`. -/
theorem isGammaOptimistic_twoSetsErratum_gamma2 :
    IsGammaOptimistic twoSetsErratumPrior twoSetsErratumAltPrior twoSetsErratumGamma2 := by
  rw [isGammaOptimistic_iff]
  intro S _ _ _ σ hmarkov
  have hpos : 0 < twoSetsErratumPrior.real twoSetsErratumGamma2 := by
    rw [twoSetsErratumPrior_real_gammas.2]; norm_num
  have hcond : twoSetsErratumPrior[|twoSetsErratumGamma2] = twoSetsErratumAltPrior := by
    rw [twoSetsErratumAltPrior_def]
    exact twoSetsErratum_cond_eq_dirac_two
      (by simp [twoSetsErratumGamma2_def]) (by simp [twoSetsErratumGamma2_def])
  exact lrDominated_posteriorLaw_of_cond_eq σ hpos hcond

/-- Counterexample showing that when $\pi(\Gamma_1 \triangle \Gamma_2) = 0$, two distinct events
$\Gamma_1 = \{2\}$ and $\Gamma_2 = \{1, 2\}$ on `Fin 3` (each with prior probability $1/2$) admit
a prior $\widetilde{\pi} = \delta_2 \neq \pi$ that is simultaneously $\Gamma_1$-optimistic and
$\Gamma_2$-optimistic. -/
theorem counterexample_two_sets_without_symmDiff_pos :
    let π : Measure (Fin 3) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    let π' : Measure (Fin 3) := Measure.dirac 2
    let Γ₁ : Set (Fin 3) := {2}
    let Γ₂ : Set (Fin 3) := {1, 2}
    IsProbabilityMeasure π ∧ IsProbabilityMeasure π' ∧
      π (symmDiff Γ₁ Γ₂) = 0 ∧ Γ₁ ≠ Γ₂ ∧
      IsGammaOptimistic π π' Γ₁ ∧ IsGammaOptimistic π π' Γ₂ ∧ π' ≠ π := by
  change IsProbabilityMeasure twoSetsErratumPrior ∧
    IsProbabilityMeasure twoSetsErratumAltPrior ∧
    twoSetsErratumPrior (symmDiff twoSetsErratumGamma1 twoSetsErratumGamma2) = 0 ∧
    twoSetsErratumGamma1 ≠ twoSetsErratumGamma2 ∧
    IsGammaOptimistic twoSetsErratumPrior twoSetsErratumAltPrior twoSetsErratumGamma1 ∧
    IsGammaOptimistic twoSetsErratumPrior twoSetsErratumAltPrior twoSetsErratumGamma2 ∧
    twoSetsErratumAltPrior ≠ twoSetsErratumPrior
  have hsymm : twoSetsErratumPrior (symmDiff twoSetsErratumGamma1 twoSetsErratumGamma2) = 0 := by
    have heq : symmDiff twoSetsErratumGamma1 twoSetsErratumGamma2 = ({1} : Set (Fin 3)) := by
      ext x
      fin_cases x <;> simp [twoSetsErratumGamma1_def, twoSetsErratumGamma2_def, mem_symmDiff]
    rw [heq, twoSetsErratumPrior_def]
    simp [add_apply, smul_apply]
  have hne_sets : twoSetsErratumGamma1 ≠ twoSetsErratumGamma2 := by
    intro h
    have hmem : (1 : Fin 3) ∈ twoSetsErratumGamma2 := by simp [twoSetsErratumGamma2_def]
    rw [← h] at hmem
    simp [twoSetsErratumGamma1_def] at hmem
  have hne_priors : twoSetsErratumAltPrior ≠ twoSetsErratumPrior := by
    intro h
    have hev := congrArg (fun m : Measure (Fin 3) ↦ m.real {0}) h
    have hp0 : twoSetsErratumPrior.real {0} = 1 / 2 := by
      have hm : twoSetsErratumPrior {0} = 1 / 2 := by
        rw [twoSetsErratumPrior_def]; simp [add_apply, smul_apply]
      rw [measureReal_def, hm, ENNReal.toReal_div]; norm_num
    have hp'0 : twoSetsErratumAltPrior.real {0} = 0 := by
      rw [twoSetsErratumAltPrior_def]; simp [measureReal_def]
    rw [hp0, hp'0] at hev
    norm_num at hev
  exact ⟨isProbabilityMeasure_twoSetsErratumPrior,
    isProbabilityMeasure_twoSetsErratumAltPrior,
    hsymm,
    hne_sets,
    isGammaOptimistic_twoSetsErratum_gamma1,
    isGammaOptimistic_twoSetsErratum_gamma2,
    hne_priors⟩

end TwoSetsCounterexample

/-! ### Counterexample 3: Three-agent comparison without signal-support compatibility -/

section BobCarrollCounterexample

/-- Bob's uniform full-support prior $\pi_B = \frac{1}{3}(\delta_0 + \delta_1 + \delta_2)$ on
`Fin 3`. -/
noncomputable def bobCarrollErratumBobPrior : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional unfolding of `bobCarrollErratumBobPrior`. -/
lemma bobCarrollErratumBobPrior_def :
    bobCarrollErratumBobPrior =
      (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 2 := by rfl

/-- `bobCarrollErratumBobPrior` is a probability measure on `Fin 3`. -/
instance isProbabilityMeasure_bobCarrollErratumBobPrior :
    IsProbabilityMeasure bobCarrollErratumBobPrior := by
  refine ⟨?_⟩
  rw [bobCarrollErratumBobPrior_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma bobCarrollErratumBobPrior_real_singleton (θ : Fin 3) :
    bobCarrollErratumBobPrior.real {θ} = 1 / 3 := by
  have hm : bobCarrollErratumBobPrior {θ} = 1 / 3 := by
    rw [bobCarrollErratumBobPrior_def]
    fin_cases θ <;> simp [add_apply, smul_apply]
  rw [measureReal_def, hm, ENNReal.toReal_div]; norm_num

private lemma isMonotonicStrengthening_bobCarrollErratum :
    IsMonotonicStrengthening bobCarrollErratumBobPrior prop4ErratumAltPrior := by
  have h2_up : IsUpperSet ({2} : Set (Fin 3)) := by
    intro a b hab ha
    fin_cases a <;> fin_cases b <;> dsimp at hab ha ⊢
    all_goals simp_all
  have h2_nz : bobCarrollErratumBobPrior {2} ≠ 0 := by
    rw [bobCarrollErratumBobPrior_def]; simp [add_apply, smul_apply]
  have hcond : bobCarrollErratumBobPrior[|({2} : Set (Fin 3))] = prop4ErratumAltPrior := by
    rw [prop4ErratumAltPrior_def]
    ext A hA
    rw [cond_apply (measurableSet_singleton 2), Measure.dirac_apply' 2 hA]
    by_cases h2 : (2 : Fin 3) ∈ A
    · rw [inter_eq_left.2 (singleton_subset_iff.2 h2)]
      simp [h2, ENNReal.inv_mul_cancel h2_nz (measure_ne_top _ _)]
    · have hinter : ({2} : Set (Fin 3)) ∩ A = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact h2
      rw [hinter]; simp [h2]
  rw [← hcond]
  exact (isGammaStrengthening_cond bobCarrollErratumBobPrior {2}).to_isMonotonicStrengthening
    h2_up h2_nz

/-- Counterexample showing that in the three-agent comparison on `Fin 3` with Alice's prior
$\pi_A = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, Bob's uniform prior $\pi_B$, Carroll's
monotonic-strengthening prior $\pi_C = \delta_2$, identity MLRP kernel $\sigma = \mathrm{id}$, and
upper set $\Gamma = \{1, 2\}$ ($0 < \pi_A(\Gamma) = 1/2 < 1$), signal $2$ has zero marginal
probability under $\pi_A$ and positive marginal probability under $\pi_B$ and $\pi_C$, and
likelihood-ratio dominance fails under prior-fallback off-path beliefs. -/
theorem counterexample_bob_carroll_without_abs_cont :
    let π_A : Measure (Fin 3) := prop4ErratumPrior
    let π_B : Measure (Fin 3) := bobCarrollErratumBobPrior
    let π_C : Measure (Fin 3) := prop4ErratumAltPrior
    let σ : Kernel (Fin 3) (Fin 3) := Kernel.id
    let Γ : Set (Fin 3) := {1, 2}
    let Q : Fin 3 → ℝ :=
      fun s ↦ if (σ ∘ₘ π_A) {s} = 0 then π_A.real Γ else posteriorProb π_A σ Γ s
    IsProbabilityMeasure π_A ∧ IsProbabilityMeasure π_B ∧ IsProbabilityMeasure π_C ∧
      0 < π_A.real Γ ∧ π_A.real Γ < 1 ∧ IsUpperSet Γ ∧
      IsMonotonicStrengthening π_B π_C ∧ IsMarkovKernel σ ∧ HasMLRP σ ∧
      (σ ∘ₘ π_A) {2} = 0 ∧ (σ ∘ₘ π_B) {2} ≠ 0 ∧ (σ ∘ₘ π_C) {2} ≠ 0 ∧
      ¬ LawLRDominated ((σ ∘ₘ π_B).map Q) ((σ ∘ₘ π_C).map Q) := by
  intro π_A π_B π_C σ Γ Q
  have hmlrp : HasMLRP σ := by
    rw [hasMLRP_iff]
    intro θ₁ θ₂ hθ
    rw [lawLRDominated_iff_mul_le_mul]
    intro s₁ s₂ hs
    simp only [σ, Kernel.id_apply, measureReal_def]
    fin_cases θ₁ <;> fin_cases θ₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> dsimp at hθ hs ⊢
    all_goals simp_all
  have hΓ_up : IsUpperSet Γ := by
    intro a b hab ha
    fin_cases a <;> fin_cases b <;> dsimp at hab ha ⊢
    all_goals simp_all [Γ]
  obtain ⟨_, hp1, _⟩ := prop4ErratumPrior_real_vals
  obtain ⟨_, ha1, ha2⟩ := prop4ErratumAltPrior_real_vals
  have hcomp_id : ∀ μ : Measure (Fin 3), σ ∘ₘ μ = μ := fun μ ↦ by
    ext A hA
    rw [Measure.bind_apply hA σ.aemeasurable]
    simp [σ, Kernel.id_apply, Measure.dirac_apply' _ hA, lintegral_indicator hA]
  have hπA_Γ_m : π_A Γ = 1 / 2 := by
    rw [show π_A = prop4ErratumPrior from rfl, prop4ErratumPrior_def, add_apply,
      smul_apply, smul_apply,
      Measure.dirac_apply' _ (Set.toFinite Γ).measurableSet,
      Measure.dirac_apply' _ (Set.toFinite Γ).measurableSet]
    simp [Γ]
  have hπA_Γ : π_A.real Γ = 1 / 2 := by
    rw [measureReal_def, hπA_Γ_m, ENNReal.toReal_div]; norm_num
  have hsig_A0 : (σ ∘ₘ π_A) {0} ≠ 0 := by
    rw [hcomp_id]; change prop4ErratumPrior {0} ≠ 0
    rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
  have hsig_A1 : (σ ∘ₘ π_A) {1} ≠ 0 := by
    rw [hcomp_id]; change prop4ErratumPrior {1} ≠ 0
    rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
  have hsig_A2 : (σ ∘ₘ π_A) {2} = 0 := by
    rw [hcomp_id]; change prop4ErratumPrior {2} = 0
    rw [prop4ErratumPrior_def]; simp [add_apply, smul_apply]
  have hsig_B2 : (σ ∘ₘ π_B) {2} ≠ 0 := by
    rw [hcomp_id]; change bobCarrollErratumBobPrior {2} ≠ 0
    rw [bobCarrollErratumBobPrior_def]; simp [add_apply, smul_apply]
  have hsig_C2 : (σ ∘ₘ π_C) {2} ≠ 0 := by
    rw [hcomp_id]; change prop4ErratumAltPrior {2} ≠ 0
    rw [prop4ErratumAltPrior_def]; simp
  have h0_notMem : (0 : Fin 3) ∉ Γ := by simp [Γ]
  have h1_mem : (1 : Fin 3) ∈ Γ := by simp [Γ]
  have h2_mem : (2 : Fin 3) ∈ Γ := by simp [Γ]
  have hQ0 : posteriorProb π_A σ Γ 0 = 0 := by
    rw [posteriorProb_eq_sum, hcomp_id, Fin.sum_univ_three,
      indicator_of_notMem h0_notMem, indicator_of_mem h1_mem, indicator_of_mem h2_mem]
    simp [σ, Kernel.id_apply, measureReal_def]
  have hQ1 : posteriorProb π_A σ Γ 1 = 1 := by
    rw [posteriorProb_eq_sum, hcomp_id, hp1, Fin.sum_univ_three,
      indicator_of_notMem h0_notMem, indicator_of_mem h1_mem, indicator_of_mem h2_mem, hp1]
    have hs11 : (σ 1).real {1} = 1 := by simp [σ, Kernel.id_apply, measureReal_def]
    have hs21 : (σ 2).real {1} = 0 := by simp [σ, Kernel.id_apply, measureReal_def]
    rw [hs11, hs21]; norm_num
  have hnot_fb : ¬ LawLRDominated ((σ ∘ₘ π_B).map Q) ((σ ∘ₘ π_C).map Q) := by
    intro hlr
    have hQfb0 : Q 0 = 0 := by simp [Q, hsig_A0, hQ0]
    have hQfb1 : Q 1 = 1 := by simp [Q, hsig_A1, hQ1]
    have hQfb2 : Q 2 = 1 / 2 := by simp [Q, hsig_A2, hπA_Γ]
    have hpre1 : Q ⁻¹' ({1} : Set ℝ) = {1} := by
      ext s; fin_cases s <;> simp [hQfb0, hQfb1, hQfb2]
    have hpre_half : Q ⁻¹' ({1 / 2} : Set ℝ) = {2} := by
      ext s; fin_cases s <;> simp [hQfb0, hQfb1, hQfb2]
    have hB1 : ((σ ∘ₘ π_B).map Q).real {1} = 1 / 3 := by
      rw [measureReal_def, Measure.map_apply (measurable_of_finite Q) (measurableSet_singleton 1),
        hpre1, ← measureReal_def, hcomp_id, bobCarrollErratumBobPrior_real_singleton 1]
    have hChalf : ((σ ∘ₘ π_C).map Q).real {1 / 2} = 1 := by
      rw [measureReal_def,
        Measure.map_apply (measurable_of_finite Q) (measurableSet_singleton (1 / 2)),
        hpre_half, ← measureReal_def, hcomp_id, ha2]
    have hC1 : ((σ ∘ₘ π_C).map Q).real {1} = 0 := by
      rw [measureReal_def, Measure.map_apply (measurable_of_finite Q) (measurableSet_singleton 1),
        hpre1, ← measureReal_def, hcomp_id, ha1]
    have hineq := hlr.mul_le_mul (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hB1, hChalf, hC1, mul_zero] at hineq
    linarith
  exact ⟨isProbabilityMeasure_prop4ErratumPrior,
    isProbabilityMeasure_bobCarrollErratumBobPrior,
    isProbabilityMeasure_prop4ErratumAltPrior,
    by rw [hπA_Γ]; norm_num,
    by rw [hπA_Γ]; norm_num,
    hΓ_up,
    isMonotonicStrengthening_bobCarrollErratum,
    inferInstance,
    hmlrp,
    hsig_A2,
    hsig_B2,
    hsig_C2,
    hnot_fb⟩

end BobCarrollCounterexample

end Papers.arxiv_2209_11601
