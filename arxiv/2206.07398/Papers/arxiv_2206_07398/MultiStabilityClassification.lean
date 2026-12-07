module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v2),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2206_07398.LocalEnergyStepAnsatz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Multi-Stability Classification for Nonzero Self-Interaction

Formalization of Section 4.3 (Lemma 6) and Appendix A of Giunta, Hillen, Lewis, and Potts
(`arXiv:2206.07398v2`) under standard Lean axioms, for unit parameters
$p_1 = p_2 = D_1 = D_2 = L = 1$ and symmetric interactions $\gamma_{11} = \gamma_{22}$,
$\gamma_{12} = \gamma_{21}$, importing `LocalEnergyStepAnsatz`.

## Main declarations

- **Five pattern classes on the unit torus**: `symInteractionMatrix`, `patternHomogeneous`,
  `speciesMass_patternHomogeneous`, `localEnergyFunctional_patternHomogeneous`,
  `IsSegregatedTwoTwoPattern`, `canonicalSegregatedTwoTwo`, `isSegregatedTwoTwoPattern_canonical`,
  `speciesMass_and_localEnergy_of_isSegregatedTwoTwo`, `segregatedBiSpikeProfile`,
  `segregatedOneSpikeProfile`, `coAggregationSpikeProfile`,
  `speciesMass_and_localEnergy_segregatedBiSpike`,
  `speciesMass_and_localEnergy_segregatedOneSpike`,
  `speciesMass_and_localEnergy_coAggregationSpike`.
- **Stability thresholds, counterexamples, and repaired multi-stability classification**:
  `isLocalMin_localEnergy_patternHomogeneous`, `unitCosMode`,
  `exists_smooth_strictly_lower_energy_near_patternHomogeneous`,
  `caseA2_homogeneous_instability_counterexample`,
  `isLocalMinOn_stepAvoidanceEnergy_unit_homogeneousPoint_iff`,
  `stepAvoidanceEnergy_boundary_curve_sub`,
  `stepAvoidanceEnergy_boundary_curve_lt_of_le_neg_half`,
  `exists_L1_close_strictly_lower_energy_near_segregatedTwoTwo`,
  `caseC_segregatedTwoTwo_counterexamples`,
  `isLocalMinOn_stepAvoidanceEnergy_unit_segregationPoint_iff`, `tendsto_segregatedSpikes_atBot`,
  `isLocalMinOn_stepAttractionEnergy_unit_homogeneousPoint_iff`,
  `tendsto_coAggregationSpike_atBot`, `stepAttractionEnergy_ge_two_log_min_of_sum_nonneg`,
  `globalMin_localEnergy_patternHomogeneous_of_sum_nonneg`, `caseB1_coAggregation_counterexample`,
  `multiStability_classification_repaired`, `fourFold_coexistence_witness`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v2`):
  Section 4.3 (Lemma 6) and Appendix A (Cases A.1–A.2, B.1–B.2, C.1–C.3).

## Formalization Notes

Documents and repairs three boundary/sign discrepancies in Lemma 6 and Appendix A
of `arXiv:2206.07398v2` (see `README.md#formalization-notes`):
1. Case A.2: $\mathcal{S}_H$ is unstable to smooth zero-mean cosine perturbations on
   $0 < \gamma_{11} < \gamma_{12} - 1$ (`caseA2_homogeneous_instability_counterexample`), while
   step-ansatz minimality holds iff $-2 < \gamma_{11}$.
2. Case B.1: $\mathcal{S}_A^\infty$ spike blow-up ($E_{\mathrm{local}} \to -\infty$) requires
   $\gamma_{11} + \gamma_{12} < 0$; when $\gamma_{12} < 0 \le \gamma_{11} + \gamma_{12}$,
   $\mathcal{S}_H$ is the global minimizer (`caseB1_coAggregation_counterexample`).
3. Cases C.2–C.3: $\mathcal{S}_S^{2,2}$ is a step-ansatz local minimum iff
   $-1/2 < \gamma_{11} < 2\gamma_{12} - 1$ (`caseC_segregatedTwoTwo_counterexamples`).
-/

public section
noncomputable section
namespace Papers.arxiv_2206_07398
open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Real Matrix

local instance instFactPosOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Symmetric two-species interaction matrix with equal self-interaction `γ₁₁` and mutual
interaction `γ₁₂`. -/
def symInteractionMatrix (γ₁₁ γ₁₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then γ₁₁ else γ₁₂

/-- Definitional formula for `symInteractionMatrix`. -/
theorem symInteractionMatrix_def (γ₁₁ γ₁₂ : ℝ) :
    symInteractionMatrix γ₁₁ γ₁₂ = Matrix.of fun i j ↦ if i = j then γ₁₁ else γ₁₂ := by rfl

@[simp, grind =] theorem symInteractionMatrix_apply (γ₁₁ γ₁₂ : ℝ) (i j : Fin 2) :
    symInteractionMatrix γ₁₁ γ₁₂ i j = if i = j then γ₁₁ else γ₁₂ := by rfl

private lemma not_isLocalMinOn_path {f : (Fin 2 → ℝ) → ℝ} {S : Set (Fin 2 → ℝ)} {u : Fin 2 → ℝ}
    {path : ℝ → Fin 2 → ℝ} (h0 : path 0 = u) (hcont : ContinuousAt path 0)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ S)
    (hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (path t) < f u) : ¬ IsLocalMinOn f S u := fun hmin ↦ by
  have htend : Tendsto path (𝓝[>] 0) (𝓝[S] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨(h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds, hmem⟩
  obtain ⟨_, h1, h2⟩ := ((htend.eventually hmin).and hlt).exists
  exact not_lt_of_ge h1 h2

private lemma log_one_add_lt {t : ℝ} (ht : 0 < t) : Real.log (1 + t) < t :=
  lt_of_le_of_ne (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]) fun heq ↦ by
    have hexp : Real.exp t = 1 + t := by nth_rw 1 [← heq]; exact Real.exp_log (by linarith)
    linarith [Real.add_one_lt_exp ht.ne']

private lemma log_one_sub_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Real.log (1 - t) < -t :=
  lt_of_le_of_ne (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - t)]) fun heq ↦ by
    have hexp : Real.exp (-t) = 1 - t := by nth_rw 1 [← heq]; exact Real.exp_log (by linarith)
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht0.ne')]

private lemma log_one_add_ge_sub_sq {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [(show 1 + x ≠ 0 by linarith)]; ring
  have h3 : x - x ^ 2 ≤ x / (1 + x) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  linarith

private lemma memLp_top_integrable {f : PeriodicTorus ![(1 : ℝ)] → ℝ} (hf : MemLp f ∞ volume) :
    Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent le_top)

private lemma setMeasure_unit_univ :
    setMeasure (Set.univ : Set (PeriodicTorus ![(1 : ℝ)])) = 1 := by
  rw [setMeasure_univ_periodicTorus, torusVolume_def, Fin.prod_univ_one]; simp

private lemma torusIntervalSet_empty : torusIntervalSet 1 ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ by
    rw [torusIntervalSet_def, Set.mem_ofPred_eq, Set.image_empty] at hx
    exact Set.notMem_empty _ hx

/-! ### 1. Five Pattern Classes on `PeriodicTorus ![(1 : ℝ)]` -/
section PatternClasses

/-- Spatially homogeneous unit-mass state $\mathcal{S}_H$ on `PeriodicTorus ![(1 : ℝ)]`. -/
def patternHomogeneous : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ :=
  homogeneousState ![(1 : ℝ)] ![1, 1]

/-- Definitional formula for `patternHomogeneous`. -/
theorem patternHomogeneous_def : patternHomogeneous = homogeneousState ![(1 : ℝ)] ![1, 1] := by rfl

@[simp, grind =]
theorem patternHomogeneous_apply (i : Fin 2) (x : PeriodicTorus ![(1 : ℝ)]) :
    patternHomogeneous i x = 1 := by
  rw [patternHomogeneous_def, homogeneousState_apply, torusVolume_def, Fin.prod_univ_one]
  fin_cases i <;> simp

/-- Total mass of `patternHomogeneous` equals `1` for both species. -/
theorem speciesMass_patternHomogeneous (i : Fin 2) : speciesMass patternHomogeneous i = 1 := by
  rw [patternHomogeneous_def, speciesMass_homogeneousState]; fin_cases i <;> rfl

/-- Exact local energy of `patternHomogeneous`: $E_{\mathrm{local}}[\mathcal{S}_H] =
\gamma_{11} + \gamma_{12}$. -/
theorem localEnergyFunctional_patternHomogeneous (γ₁₁ γ₁₂ : ℝ) :
    localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous =
      γ₁₁ + γ₁₂ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [localEnergyFunctional_def]
  simp only [Fin.sum_univ_two, patternHomogeneous_apply, symInteractionMatrix_apply,
    Real.log_one, mul_zero, zero_add, one_mul, mul_one, ↓reduceIte, Fin.zero_ne_one, h10,
    integral_const, smul_eq_mul, ← setMeasure_def, setMeasure_unit_univ]
  ring

/-- Territory-like segregated pattern class $\mathcal{S}_S^{2,2}$ on `PeriodicTorus ![(1 : ℝ)]`. -/
def IsSegregatedTwoTwoPattern (u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ) : Prop :=
  ∃ S : Fin 2 → Set (PeriodicTorus ![(1 : ℝ)]),
    (∀ i, MeasurableSet (S i)) ∧ Disjoint (S 0) (S 1) ∧
    (∀ i, setMeasure (S i) = 1 / 2) ∧ u = stepProfile ![2, 2] S
theorem isSegregatedTwoTwoPattern_def (u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ) :
    IsSegregatedTwoTwoPattern u = ∃ S : Fin 2 → Set (PeriodicTorus ![(1 : ℝ)]),
      (∀ i, MeasurableSet (S i)) ∧ Disjoint (S 0) (S 1) ∧
      (∀ i, setMeasure (S i) = 1 / 2) ∧ u = stepProfile ![2, 2] S := by rfl
/-- Canonical representative of $\mathcal{S}_S^{2,2}$ supported on $[0, 1/2)$ and $[1/2, 1)$. -/
def canonicalSegregatedTwoTwo : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ :=
  stepProfile ![2, 2]
    ![torusIntervalSet 1 (Set.Ico 0 (1 / 2)), torusIntervalSet 1 (Set.Ico (1 / 2) 1)]
theorem canonicalSegregatedTwoTwo_def : canonicalSegregatedTwoTwo = stepProfile ![2, 2]
    ![torusIntervalSet 1 (Set.Ico 0 (1 / 2)), torusIntervalSet 1 (Set.Ico (1 / 2) 1)] := by rfl
/-- `canonicalSegregatedTwoTwo` satisfies `IsSegregatedTwoTwoPattern`. -/
theorem isSegregatedTwoTwoPattern_canonical :
    IsSegregatedTwoTwoPattern canonicalSegregatedTwoTwo := by
  have h0 : Set.Ico (0 : ℝ) (1 / 2) ⊆ Set.Ico 0 1 := fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have h1 : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ico 0 1 := fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
  refine ⟨![torusIntervalSet 1 (Set.Ico 0 (1 / 2)), torusIntervalSet 1 (Set.Ico (1 / 2) 1)],
    fun i ↦ by fin_cases i <;> exact measurableSet_torusIntervalSet measurableSet_Ico ‹_›, ?_, ?_,
    rfl⟩
  · rw [Set.disjoint_iff_inter_eq_empty]
    change torusIntervalSet 1 (Set.Ico 0 (1 / 2)) ∩ torusIntervalSet 1 (Set.Ico (1 / 2) 1) = ∅
    rw [torusIntervalSet_inter h0 h1,
      show Set.Ico (0 : ℝ) (1 / 2) ∩ Set.Ico (1 / 2) 1 = ∅ by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩; linarith,
      torusIntervalSet_empty]
  · intro i; fin_cases i
    · change setMeasure (torusIntervalSet 1 (Set.Ico 0 (1 / 2))) = 1 / 2
      rw [setMeasure_torusIntervalSet measurableSet_Ico h0,
        Real.volume_real_Ico_of_le (by norm_num)]; norm_num
    · change setMeasure (torusIntervalSet 1 (Set.Ico (1 / 2) 1)) = 1 / 2
      rw [setMeasure_torusIntervalSet measurableSet_Ico h1,
        Real.volume_real_Ico_of_le (by norm_num)]; norm_num
/-- Every $\mathcal{S}_S^{2,2}$ pattern has unit mass and local energy $2 \ln 2 + 2 \gamma_{11}$. -/
theorem speciesMass_and_localEnergy_of_isSegregatedTwoTwo {u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ}
    (hu : IsSegregatedTwoTwoPattern u) (γ₁₁ γ₁₂ : ℝ) :
    (∀ i, speciesMass u i = 1) ∧
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u =
        2 * Real.log 2 + 2 * γ₁₁ := by
  obtain ⟨S, hS, hdisj, hmeas, rfl⟩ := hu
  have hmass : ∀ i, (![2, 2] : Fin 2 → ℝ) i * setMeasure (S i) = (![1, 1] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> simp [hmeas]
  refine ⟨fun i ↦ (speciesMass_stepProfile ![2, 2] (hS i)).trans
      ((hmass i).trans (by fin_cases i <;> rfl)), ?_⟩
  rw [localEnergyFunctional_stepProfile ![1, 1] ![1, 1] ![2, 2] (symInteractionMatrix γ₁₁ γ₁₂)
    (by simp) (hS 0) (hS 1) hmass, Set.disjoint_iff_inter_eq_empty.mp hdisj, setMeasure_def,
    measureReal_empty, mul_zero, add_zero]
  simp [Fin.sum_univ_two]; ring
/-- Segregated bi-spike family $\mathcal{S}_S^{\infty,\infty}$ on $[0, 1/M)$ and $[1 - 1/M, 1)$. -/
def segregatedBiSpikeProfile (M : ℝ) : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ :=
  stepProfile ![M, M]
    ![torusIntervalSet 1 (Set.Ico 0 (1 / M)), torusIntervalSet 1 (Set.Ico (1 - 1 / M) 1)]
theorem segregatedBiSpikeProfile_def (M : ℝ) : segregatedBiSpikeProfile M = stepProfile ![M, M]
    ![torusIntervalSet 1 (Set.Ico 0 (1 / M)), torusIntervalSet 1 (Set.Ico (1 - 1 / M) 1)] := by rfl
/-- Segregated single-spike family $\mathcal{S}_S^{1,\infty}$: species 0 uniform, species 1
height `M` on `[0, 1/M)`. -/
def segregatedOneSpikeProfile (M : ℝ) : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ :=
  stepProfile ![1, M] ![Set.univ, torusIntervalSet 1 (Set.Ico 0 (1 / M))]
theorem segregatedOneSpikeProfile_def (M : ℝ) : segregatedOneSpikeProfile M =
    stepProfile ![1, M] ![Set.univ, torusIntervalSet 1 (Set.Ico 0 (1 / M))] := by rfl
/-- Co-aggregation spike family $\mathcal{S}_A^\infty$: both species height `M` on `[0, 1/M)`. -/
def coAggregationSpikeProfile (M : ℝ) : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ :=
  stepProfile ![M, M]
    ![torusIntervalSet 1 (Set.Ico 0 (1 / M)), torusIntervalSet 1 (Set.Ico 0 (1 / M))]
theorem coAggregationSpikeProfile_def (M : ℝ) : coAggregationSpikeProfile M = stepProfile ![M, M]
    ![torusIntervalSet 1 (Set.Ico 0 (1 / M)), torusIntervalSet 1 (Set.Ico 0 (1 / M))] := by rfl

private lemma Ico_inv_subset_unit {M : ℝ} (hM : 1 ≤ M) :
    Set.Ico (0 : ℝ) (1 / M) ⊆ Set.Ico 0 1 := fun _ hy ↦
  ⟨hy.1, lt_of_lt_of_le hy.2 (div_le_one_of_le₀ hM (by linarith))⟩

private lemma setMeasure_Ico_inv {M : ℝ} (hM : 1 ≤ M) :
    setMeasure (torusIntervalSet 1 (Set.Ico 0 (1 / M))) = 1 / M := by
  rw [setMeasure_torusIntervalSet measurableSet_Ico (Ico_inv_subset_unit hM),
    Real.volume_real_Ico_of_le (by positivity), sub_zero]

/-- Mass and local energy of `segregatedBiSpikeProfile M` for $M \ge 2$. -/
theorem speciesMass_and_localEnergy_segregatedBiSpike {M : ℝ} (hM : 2 ≤ M) (γ₁₁ γ₁₂ : ℝ) :
    (∀ i, speciesMass (segregatedBiSpikeProfile M) i = 1) ∧
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
        (segregatedBiSpikeProfile M) = 2 * Real.log M + γ₁₁ * M := by
  have hM1 : 1 ≤ M := by linarith
  have h0 := Ico_inv_subset_unit hM1
  have h1 : Set.Ico (1 - 1 / M) 1 ⊆ Set.Ico 0 1 := fun _ hy ↦
    ⟨by linarith [hy.1, div_le_one_of_le₀ hM1 (by linarith : (0 : ℝ) ≤ M)], hy.2⟩
  let S : Fin 2 → Set (PeriodicTorus ![(1 : ℝ)]) :=
    ![torusIntervalSet 1 (Set.Ico 0 (1 / M)), torusIntervalSet 1 (Set.Ico (1 - 1 / M) 1)]
  have hm0 : MeasurableSet (S 0) := measurableSet_torusIntervalSet measurableSet_Ico h0
  have hm1 : MeasurableSet (S 1) := measurableSet_torusIntervalSet measurableSet_Ico h1
  have hv0 : setMeasure (S 0) = 1 / M := setMeasure_Ico_inv hM1
  have hv1 : setMeasure (S 1) = 1 / M := by
    change setMeasure (torusIntervalSet 1 (Set.Ico (1 - 1 / M) 1)) = 1 / M
    rw [setMeasure_torusIntervalSet measurableSet_Ico h1,
      Real.volume_real_Ico_of_le (by linarith [div_pos zero_lt_one (by linarith : 0 < M)])]; ring
  have hmass : ∀ i, (![M, M] : Fin 2 → ℝ) i * setMeasure (S i) = (![1, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · change M * setMeasure (S 0) = 1; rw [hv0]; field_simp [(by linarith : M ≠ 0)]
    · change M * setMeasure (S 1) = 1; rw [hv1]; field_simp [(by linarith : M ≠ 0)]
  refine ⟨fun i ↦ (speciesMass_stepProfile ![M, M] (by fin_cases i <;> assumption)).trans
      ((hmass i).trans (by fin_cases i <;> rfl)), ?_⟩
  rw [segregatedBiSpikeProfile, localEnergyFunctional_stepProfile ![1, 1] ![1, 1] ![M, M]
    (symInteractionMatrix γ₁₁ γ₁₂) (by simp) hm0 hm1 hmass]
  have hinter : S 0 ∩ S 1 = ∅ := by
    change torusIntervalSet 1 (Set.Ico 0 (1 / M)) ∩
      torusIntervalSet 1 (Set.Ico (1 - 1 / M) 1) = ∅
    rw [torusIntervalSet_inter h0 h1,
      show Set.Ico (0 : ℝ) (1 / M) ∩ Set.Ico (1 - 1 / M) 1 = ∅ by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩
        have : 1 / M ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hM
        linarith,
      torusIntervalSet_empty]
  change _ + _ * setMeasure (S 0 ∩ S 1) = _
  rw [hinter, setMeasure_def, measureReal_empty, mul_zero, add_zero]
  simp [Fin.sum_univ_two]; ring

/-- Mass and local energy of `segregatedOneSpikeProfile M` for $M \ge 1$. -/
theorem speciesMass_and_localEnergy_segregatedOneSpike {M : ℝ} (hM : 1 ≤ M) (γ₁₁ γ₁₂ : ℝ) :
    (∀ i, speciesMass (segregatedOneSpikeProfile M) i = 1) ∧
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
        (segregatedOneSpikeProfile M) = Real.log M + (1 / 2 : ℝ) * γ₁₁ * (1 + M) + γ₁₂ := by
  let S : Fin 2 → Set (PeriodicTorus ![(1 : ℝ)]) :=
    ![Set.univ, torusIntervalSet 1 (Set.Ico 0 (1 / M))]
  have hm1 : MeasurableSet (S 1) :=
    measurableSet_torusIntervalSet measurableSet_Ico (Ico_inv_subset_unit hM)
  have hmass : ∀ i, (![1, M] : Fin 2 → ℝ) i * setMeasure (S i) = (![1, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · change 1 * setMeasure Set.univ = 1; rw [setMeasure_unit_univ, mul_one]
    · change M * setMeasure (torusIntervalSet 1 (Set.Ico 0 (1 / M))) = 1
      rw [setMeasure_Ico_inv hM]; field_simp [(by linarith : M ≠ 0)]
  refine ⟨fun i ↦ (speciesMass_stepProfile ![1, M]
      (by fin_cases i <;> [exact MeasurableSet.univ; exact hm1])).trans
      ((hmass i).trans (by fin_cases i <;> rfl)), ?_⟩
  rw [segregatedOneSpikeProfile, localEnergyFunctional_stepProfile ![1, 1] ![1, 1] ![1, M]
    (symInteractionMatrix γ₁₁ γ₁₂) (by simp) MeasurableSet.univ hm1 hmass]
  change _ + _ * setMeasure (Set.univ ∩ torusIntervalSet 1 (Set.Ico 0 (1 / M))) = _
  rw [Set.univ_inter, setMeasure_Ico_inv hM]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    symInteractionMatrix_apply, ↓reduceIte, Fin.zero_ne_one, Real.log_one]
  field_simp [(by linarith : M ≠ 0)]; ring

/-- Mass and local energy of `coAggregationSpikeProfile M` for $M \ge 1$. -/
theorem speciesMass_and_localEnergy_coAggregationSpike {M : ℝ} (hM : 1 ≤ M) (γ₁₁ γ₁₂ : ℝ) :
    (∀ i, speciesMass (coAggregationSpikeProfile M) i = 1) ∧
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
        (coAggregationSpikeProfile M) = 2 * Real.log M + (γ₁₁ + γ₁₂) * M := by
  let S : Fin 2 → Set (PeriodicTorus ![(1 : ℝ)]) :=
    ![torusIntervalSet 1 (Set.Ico 0 (1 / M)), torusIntervalSet 1 (Set.Ico 0 (1 / M))]
  have hm : MeasurableSet (torusIntervalSet 1 (Set.Ico 0 (1 / M))) :=
    measurableSet_torusIntervalSet measurableSet_Ico (Ico_inv_subset_unit hM)
  have hmass : ∀ i, (![M, M] : Fin 2 → ℝ) i * setMeasure (S i) = (![1, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;>
      (change M * setMeasure (torusIntervalSet 1 (Set.Ico 0 (1 / M))) = 1;
       rw [setMeasure_Ico_inv hM]; field_simp [(by linarith : M ≠ 0)])
  refine ⟨fun i ↦ (speciesMass_stepProfile ![M, M] (by fin_cases i <;> exact hm)).trans
      ((hmass i).trans (by fin_cases i <;> rfl)), ?_⟩
  rw [coAggregationSpikeProfile, localEnergyFunctional_stepProfile ![1, 1] ![1, 1] ![M, M]
    (symInteractionMatrix γ₁₁ γ₁₂) (by simp) hm hm hmass]
  change _ + _ * setMeasure (torusIntervalSet 1 _ ∩ torusIntervalSet 1 _) = _
  rw [Set.inter_self, setMeasure_Ico_inv hM]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    symInteractionMatrix_apply, ↓reduceIte, Fin.zero_ne_one]
  field_simp [(by linarith : M ≠ 0)]; ring

end PatternClasses

/-! ### 2. Full-Functional Local Minimality vs Sinusoidal Instability of $\mathcal{S}_H$ -/

section HomogeneousStability

private lemma entropy_quadratic_lower_bound {d δ : ℝ} (hδ1 : δ < 1) (hd : |d| ≤ δ) :
    (1 / (2 * (1 + δ))) * d ^ 2 ≤ (1 + d) * Real.log (1 + d) - d := by
  have hd_lo : -δ ≤ d := (abs_le.mp hd).1
  have hd_hi : d ≤ δ := (abs_le.mp hd).2
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg d) hd
  have h1δ : 0 < 1 + δ := by linarith
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - (1 / (2 * (1 + δ))) * t ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt g (Real.log (1 + t) - t / (1 + δ)) t := by
    intro t ht; have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using h1.log h1t.ne'
    have hprod : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
      convert h1.mul hlog using 1; field_simp [h1t.ne']
    have hquad : HasDerivAt (fun s : ℝ ↦ (1 / (2 * (1 + δ))) * s ^ 2) (t / (1 + δ)) t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / (2 * (1 + δ))) using 1
      field_simp [h1δ.ne']; ring
    convert (hprod.sub (hasDerivAt_id' t)).sub hquad using 1; ring
  suffices 0 ≤ g d by dsimp [g] at this; linarith
  rcases le_total 0 d with hd0 | hd0
  · rw [← hg0]
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun t ht ↦ (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩)
        |>.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hderiv t ⟨by linarith [ht'.1], ht'.2⟩).deriv]
        have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t by linarith [ht'.1])
        have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
          field_simp [(show 1 + t ≠ 0 by linarith [ht'.1])]; ring
        have h3 : t / (1 + δ) ≤ t / (1 + t) :=
          div_le_div_of_nonneg_left ht'.1 (by linarith [ht'.1]) (by linarith [ht'.2])
        linarith) ⟨le_rfl, hδ_nn⟩ ⟨hd0, hd_hi⟩ hd0
  · rw [← hg0]
    exact antitoneOn_of_deriv_nonpos (convex_Icc (-δ) 0)
      (fun t ht ↦ (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩)
        |>.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hderiv t ⟨ht'.1, ht'.2.trans hδ_nn⟩).deriv]
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith [ht'.1])
        have h2 : t ≤ t / (1 + δ) := (le_div_iff₀ h1δ).mpr (by nlinarith [ht'.2])
        linarith) ⟨hd_lo, hd0⟩ ⟨by linarith, le_rfl⟩ hd0

private lemma integrable_localEnergy_of_memLp_top {γ₁₁ γ₁₂ : ℝ}
    {u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ} (hu_lp : ∀ i, MemLp (u i) ∞ volume)
    (hu_pos : ∀ i x, 0 < u i x) :
    Integrable (fun x : PeriodicTorus ![(1 : ℝ)] ↦ ∑ i : Fin 2, u i x *
      ((![1, 1] : Fin 2 → ℝ) i * Real.log (u i x) +
        (1 / 2 : ℝ) * ∑ j : Fin 2, symInteractionMatrix γ₁₁ γ₁₂ i j * u j x)) volume := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlog_lp : ∀ i, MemLp (fun x ↦ u i x * Real.log (u i x)) ∞ volume := fun i ↦ by
    have hM := (hu_lp i).eLpNorm_ne_top
    set B : ℝ := (eLpNorm (u i) ∞ volume).toReal
    have haesm : AEStronglyMeasurable (fun x ↦ u i x * Real.log (u i x)) volume :=
      (hu_lp i).aestronglyMeasurable.mul
        (Real.measurable_log.comp_aemeasurable
          (hu_lp i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine memLp_top_of_bound haesm (1 + B ^ 2) ?_
    filter_upwards [ae_le_eLpNormEssSup (f := u i) (μ := volume)] with x hx
    have hux : u i x ≤ B := by
      have h1 : ENNReal.ofReal (u i x) ≤ eLpNorm (u i) ∞ volume := by
        rw [eLpNorm_exponent_top (hu_lp i).aestronglyMeasurable]
        simpa [Real.eNorm_eq_ofReal (hu_pos i x).le] using hx
      exact (ENNReal.ofReal_le_iff_le_toReal hM).mp h1
    have hlo : u i x - 1 ≤ u i x * Real.log (u i x) := by
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (hu_pos i x))
        (hu_pos i x).le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ (hu_pos i x).ne'] at h
    have hhi : u i x * Real.log (u i x) ≤ (u i x) ^ 2 := by
      nlinarith [Real.log_le_sub_one_of_pos (hu_pos i x), hu_pos i x]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [hu_pos i x], by nlinarith [hu_pos i x]⟩
  have heq : (fun x : PeriodicTorus ![(1 : ℝ)] ↦ ∑ i : Fin 2, u i x *
      ((![1, 1] : Fin 2 → ℝ) i * Real.log (u i x) +
        (1 / 2 : ℝ) * ∑ j : Fin 2, symInteractionMatrix γ₁₁ γ₁₂ i j * u j x)) =
      fun x ↦ (u 0 x * Real.log (u 0 x) + u 1 x * Real.log (u 1 x)) +
        ((1 / 2 : ℝ) * γ₁₁ * (u 0 x * u 0 x + u 1 x * u 1 x) + γ₁₂ * (u 0 x * u 1 x)) := by
    ext x; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      symInteractionMatrix_apply, ↓reduceIte, Fin.zero_ne_one, h10]; ring
  rw [heq]; exact (memLp_top_integrable ((hlog_lp 0).add (hlog_lp 1))).add
    (((memLp_top_integrable
      (((hu_lp 0).mul (hu_lp 0)).add ((hu_lp 1).mul (hu_lp 1)))).const_mul _).add
      ((memLp_top_integrable ((hu_lp 0).mul (hu_lp 1))).const_mul _))

/-- Nonlinear $L^\infty$ local minimality of $\mathcal{S}_H$ for the full `localEnergyFunctional`
whenever $|\gamma_{12}| - 1 < \gamma_{11}$. -/
theorem isLocalMin_localEnergy_patternHomogeneous {γ₁₁ γ₁₂ : ℝ} (hγ : |γ₁₂| - 1 < γ₁₁) :
    ∃ δ > 0, ∀ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
      (∀ i, MemLp (u i) ∞ volume) → (∀ i x, 0 < u i x) →
      (∀ i, speciesMass u i = 1) → vecLInfNorm (u - patternHomogeneous) < δ →
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous ≤
        localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hgap : 0 < 1 + γ₁₁ - |γ₁₂| := by linarith
  set δ : ℝ := min (1 / 2) ((1 + γ₁₁ - |γ₁₂|) / (2 * (1 + |γ₁₁| + |γ₁₂|)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcoeff : |γ₁₂| ≤ 1 / (1 + δ) + γ₁₁ := by
    have h1 : δ * (2 * (1 + |γ₁₁| + |γ₁₂|)) ≤ 1 + γ₁₁ - |γ₁₂| :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h2 : |γ₁₂| - γ₁₁ ≤ 1 / (1 + δ) := (le_div_iff₀ (by linarith)).mpr
      (by nlinarith [le_abs_self γ₁₁, neg_le_abs γ₁₁, abs_nonneg γ₁₂])
    linarith
  refine ⟨δ, hδ_pos, fun u hu_lp hu_pos hu_mass hnorm ↦ ?_⟩
  let d : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ := u - patternHomogeneous
  have hd_apply : ∀ i x, d i x = u i x - 1 := fun i x ↦ by simp [d]
  have hd_lp : ∀ i, MemLp (d i) ∞ volume := fun i ↦ by
    rw [show d i = fun x ↦ u i x - 1 from funext (hd_apply i)]; exact (hu_lp i).sub (memLp_const 1)
  have hd_ae : ∀ i, ∀ᵐ x ∂volume, |d i x| ≤ δ := fun i ↦ by
    have hle : eLpNormEssSup (d i) volume ≤ ENNReal.ofReal δ := by
      have h := ((vecLInfNorm_le_iff hd_lp hδ_pos.le).mp hnorm.le) i
      rwa [eLpNorm_exponent_top (hd_lp i).aestronglyMeasurable] at h
    filter_upwards [ae_le_eLpNormEssSup (f := d i) (μ := volume)] with x hx
    have hx' : ENNReal.ofReal |d i x| ≤ ENNReal.ofReal δ := by
      simpa [Real.eNorm_eq_ofReal_abs] using hx.trans hle
    exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hx'
  have hd_int : ∀ i, ∫ x : PeriodicTorus ![(1 : ℝ)], d i x = 0 := fun i ↦ by
    rw [show d i = fun x ↦ u i x - 1 from funext (hd_apply i),
      integral_sub (memLp_top_integrable (hu_lp i)) (integrable_const 1), ← speciesMass_def,
      hu_mass i, integral_const, smul_eq_mul, mul_one, ← setMeasure_def, setMeasure_unit_univ,
      sub_self]
  let G : PeriodicTorus ![(1 : ℝ)] → ℝ := fun x ↦
    (γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * (d 0 x + d 1 x)
  have hd01 : Integrable (fun x ↦ d 0 x + d 1 x) volume :=
    (memLp_top_integrable (hd_lp 0)).add (memLp_top_integrable (hd_lp 1))
  have hG_int : Integrable G volume := (integrable_const _).add (hd01.const_mul _)
  have hae_le : G ≤ᵐ[volume] fun x ↦ ∑ i : Fin 2, u i x *
      ((![1, 1] : Fin 2 → ℝ) i * Real.log (u i x) +
        (1 / 2 : ℝ) * ∑ j : Fin 2, symInteractionMatrix γ₁₁ γ₁₂ i j * u j x) := by
    filter_upwards [hd_ae 0, hd_ae 1] with x hx0 hx1
    have he0 := entropy_quadratic_lower_bound hδ_lt1 hx0
    have he1 := entropy_quadratic_lower_bound hδ_lt1 hx1
    have hu0 : u 0 x = 1 + d 0 x := by linarith [hd_apply 0 x]
    have hu1 : u 1 x = 1 + d 1 x := by linarith [hd_apply 1 x]
    have hcross : -((1 / 2 : ℝ) * |γ₁₂| * ((d 0 x) ^ 2 + (d 1 x) ^ 2)) ≤ γ₁₂ * d 0 x * d 1 x := by
      have h1 : |γ₁₂ * d 0 x * d 1 x| ≤ (1 / 2 : ℝ) * |γ₁₂| * ((d 0 x) ^ 2 + (d 1 x) ^ 2) := by
        rw [abs_mul, abs_mul]
        nlinarith [sq_nonneg (|d 0 x| - |d 1 x|), sq_abs (d 0 x), sq_abs (d 1 x), abs_nonneg γ₁₂]
      linarith [(abs_le.mp h1).1]
    have hq : 0 ≤ (1 / 2 : ℝ) * (1 / (1 + δ) + γ₁₁ - |γ₁₂|) * ((d 0 x) ^ 2 + (d 1 x) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    have h2δ : (1 / (2 * (1 + δ))) * (d 0 x) ^ 2 + (1 / (2 * (1 + δ))) * (d 1 x) ^ 2 =
        (1 / 2 : ℝ) * (1 / (1 + δ)) * ((d 0 x) ^ 2 + (d 1 x) ^ 2) := by
      field_simp [(by linarith : 1 + δ ≠ 0)]
    simp only [G, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      symInteractionMatrix_apply, ↓reduceIte, Fin.zero_ne_one, h10, hu0, hu1]
    nlinarith [h2δ]
  have hG_eval : ∫ x : PeriodicTorus ![(1 : ℝ)], G x = γ₁₁ + γ₁₂ := by
    change ∫ x : PeriodicTorus ![(1 : ℝ)], ((γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * (d 0 x + d 1 x)) = _
    rw [integral_add (integrable_const _) (hd01.const_mul _), integral_const_mul,
      integral_add (memLp_top_integrable (hd_lp 0)) (memLp_top_integrable (hd_lp 1)),
      hd_int 0, hd_int 1, add_zero, mul_zero, add_zero, integral_const, smul_eq_mul,
      ← setMeasure_def, setMeasure_unit_univ, one_mul]
  rw [localEnergyFunctional_patternHomogeneous, localEnergyFunctional_def, ← hG_eval]
  exact integral_mono_ae hG_int (integrable_localEnergy_of_memLp_top hu_lp hu_pos) hae_le

/-- Fundamental unit-torus cosine mode $\cos(2\pi x)$ on `PeriodicTorus ![(1 : ℝ)]`. -/
def unitCosMode (x : PeriodicTorus ![(1 : ℝ)]) : ℝ := (fourier (T := (1 : ℝ)) 1 (x 0) : ℂ).re
theorem unitCosMode_def (x : PeriodicTorus ![(1 : ℝ)]) :
    unitCosMode x = (fourier (T := (1 : ℝ)) 1 (x 0) : ℂ).re := by rfl
private lemma unitCosMode_abs_le_one (x : PeriodicTorus ![(1 : ℝ)]) : |unitCosMode x| ≤ 1 := by
  let t : AddCircle (1 : ℝ) := x 0
  calc |(fourier (T := (1 : ℝ)) 1 t : ℂ).re| ≤ ‖fourier (T := (1 : ℝ)) 1 t‖ :=
        Complex.abs_re_le_norm _
    _ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
private lemma fourier_one_re_coe (s : ℝ) :
    (fourier (T := (1 : ℝ)) 1 (s : AddCircle (1 : ℝ)) : ℂ).re = Real.cos (2 * Real.pi * s) := by
  rw [fourier_coe_apply, show (2 * ↑Real.pi * Complex.I * (1 : ℤ) * ↑s / ↑(1 : ℝ) : ℂ) =
    ↑(2 * Real.pi * s) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
private lemma isTorusC2_unitCosMode : IsTorusC2 unitCosMode := by
  rw [show unitCosMode = fun x ↦ (∏ j : Fin 1, (fourier (![1] j)) (x j)).re from
    funext fun x ↦ by simp only [unitCosMode, Fin.prod_univ_one]; rfl]
  exact isTorusC2_fourier_re (L := ![(1 : ℝ)]) ![1]
private lemma integral_unitCosMode : ∫ x : PeriodicTorus ![(1 : ℝ)], unitCosMode x = 0 := by
  let e : PeriodicTorus ![(1 : ℝ)] ≃ᵐ AddCircle (1 : ℝ) :=
    MeasurableEquiv.piUnique (fun j : Fin 1 ↦ AddCircle (![(1 : ℝ)] j))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun j : Fin 1 ↦ AddCircle (![(1 : ℝ)] j))
  change ∫ x : PeriodicTorus ![(1 : ℝ)], (fourier (T := (1 : ℝ)) 1 (e x) : ℂ).re = 0
  rw [hmp.integral_comp' (fun t : AddCircle (1 : ℝ) ↦ (fourier (T := (1 : ℝ)) 1 t : ℂ).re),
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0,
    intervalIntegral.integral_congr (fun s _ ↦ fourier_one_re_coe s), zero_add]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
    (f' := fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) (a := 0) (b := 1)
    (fun s _ ↦ (((hasDerivAt_id' s).const_mul (2 * Real.pi)).sin.div_const
      (2 * Real.pi)).congr_deriv (by field_simp [Real.pi_ne_zero]))
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  rw [hftc]; simp [Real.sin_two_pi]
private lemma integral_unitCosMode_sq :
    ∫ x : PeriodicTorus ![(1 : ℝ)], (unitCosMode x) ^ 2 = 1 / 2 := by
  let e : PeriodicTorus ![(1 : ℝ)] ≃ᵐ AddCircle (1 : ℝ) :=
    MeasurableEquiv.piUnique (fun j : Fin 1 ↦ AddCircle (![(1 : ℝ)] j))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun j : Fin 1 ↦ AddCircle (![(1 : ℝ)] j))
  change ∫ x : PeriodicTorus ![(1 : ℝ)], ((fourier (T := (1 : ℝ)) 1 (e x) : ℂ).re) ^ 2 = 1 / 2
  rw [hmp.integral_comp' (fun t : AddCircle (1 : ℝ) ↦ ((fourier (T := (1 : ℝ)) 1 t : ℂ).re) ^ 2),
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0,
    intervalIntegral.integral_congr (g := fun s ↦ (1 + Real.cos (4 * Real.pi * s)) / 2)
      (fun s _ ↦ by dsimp only; rw [fourier_one_re_coe s,
        show 4 * Real.pi * s = 2 * (2 * Real.pi * s) by ring, Real.cos_two_mul]; ring), zero_add]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s / 2 + Real.sin (4 * Real.pi * s) / (8 * Real.pi))
    (f' := fun s : ℝ ↦ (1 + Real.cos (4 * Real.pi * s)) / 2) (a := 0) (b := 1)
    (fun s _ ↦ (((hasDerivAt_id' s).div_const 2).fun_add
      (((hasDerivAt_id' s).const_mul (4 * Real.pi)).sin.div_const (8 * Real.pi))).congr_deriv
      (by field_simp [Real.pi_ne_zero]; ring))
    (((continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).div_const 2).intervalIntegrable 0 1)
  rw [hftc, show (4 * Real.pi * (1 : ℝ)) = 2 * (2 * Real.pi) by ring, Real.sin_two_mul,
    Real.sin_two_pi]; norm_num

private lemma entropy_quadratic_upper_bound {d : ℝ} (hd : |d| ≤ 1 / 2) :
    (1 + d) * Real.log (1 + d) - d ≤ (1 / 2 : ℝ) * d ^ 2 + |d| ^ 3 := by
  have hd_lo : -(1 / 2 : ℝ) ≤ d := (abs_le.mp hd).1
  have hd_hi : d ≤ 1 / 2 := (abs_le.mp hd).2
  have hprod_deriv : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t →
      HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s) - s) (Real.log (1 + t)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
    convert (h1.mul (h1.log h1t.ne')).sub (hasDerivAt_id' t) using 1
    field_simp [h1t.ne']; ring
  rcases le_total 0 d with hd0 | hd0
  · rw [abs_of_nonneg hd0]
    let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + t ^ 3 - ((1 + t) * Real.log (1 + t) - t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (t + 3 * t ^ 2 - Real.log (1 + t)) t := fun t ht ↦ by
      convert (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).fun_add (hasDerivAt_pow 3 t)).sub
        (hprod_deriv t (by linarith [ht.1])) using 1; ring
    have hmon : g 0 ≤ g d := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        nlinarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith [ht'.1]), sq_nonneg t])
      ⟨le_rfl, by norm_num⟩ ⟨hd0, hd_hi⟩ hd0
    dsimp [g] at hmon; norm_num at hmon; linarith
  · rw [abs_of_nonpos hd0]
    let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 - t ^ 3 - ((1 + t) * Real.log (1 + t) - t)
    have hderiv : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
        HasDerivAt g (t - 3 * t ^ 2 - Real.log (1 + t)) t := fun t ht ↦ by
      convert (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_pow 3 t)).sub
        (hprod_deriv t ht.1) using 1; ring
    have hant : g 0 ≤ g d := antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        have h1t : 0 < 1 + t := by linarith [ht'.1]
        rw [(hderiv t ht').deriv]
        have h1 := Real.one_sub_inv_le_log_of_pos h1t
        have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
        have h3 : t - 3 * t ^ 2 - t / (1 + t) = t ^ 2 * (-2 - 3 * t) / (1 + t) := by
          field_simp [h1t.ne']; ring
        have h4 : t ^ 2 * (-2 - 3 * t) / (1 + t) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith [ht'.1])) h1t.le
        linarith) ⟨hd_lo, hd0⟩ ⟨by norm_num, le_rfl⟩ hd0
    dsimp [g] at hant; norm_num at hant
    have hneg_cube : (-d) ^ 3 = -d ^ 3 := by ring
    linarith

/-- Sinusoidal $C^2$ instability of $\mathcal{S}_H$ whenever $\gamma_{11} < |\gamma_{12}| - 1$. -/
theorem exists_smooth_strictly_lower_energy_near_patternHomogeneous {γ₁₁ γ₁₂ : ℝ}
    (hγ : γ₁₁ < |γ₁₂| - 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
      (∀ i, IsTorusC2 (u i)) ∧ (∀ i x, 0 < u i x) ∧ (∀ i, speciesMass u i = 1) ∧
      vecLInfNorm (u - patternHomogeneous) < δ ∧
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u <
        localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let s : ℝ := if 0 ≤ γ₁₂ then -1 else 1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsγ : γ₁₂ * s = -|γ₁₂| := by
    dsimp [s]; split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;> ring
  have hgap : 0 < |γ₁₂| - 1 - γ₁₁ := by linarith
  set ε : ℝ := min (min (δ / 2) (1 / 2)) ((|γ₁₂| - 1 - γ₁₁) / 8)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ) (by norm_num)) (by positivity)
  have hε_δ : ε < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ)
  have hε_half : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_gap : 8 * ε ≤ |γ₁₂| - 1 - γ₁₁ := by
    linarith [min_le_right (min (δ / 2) (1 / 2)) ((|γ₁₂| - 1 - γ₁₁) / 8)]
  let u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ :=
    ![fun x ↦ 1 + ε * unitCosMode x, fun x ↦ 1 + (s * ε) * unitCosMode x]
  have hC2 : ∀ i, IsTorusC2 (u i) := fun i ↦ by
    fin_cases i
    · exact isTorusC2_add (isTorusC2_const 1) (isTorusC2_smul ε isTorusC2_unitCosMode)
    · exact isTorusC2_add (isTorusC2_const 1) (isTorusC2_smul (s * ε) isTorusC2_unitCosMode)
  have hpos : ∀ i x, 0 < u i x := fun i x ↦ by
    have hc := abs_le.mp (unitCosMode_abs_le_one x)
    fin_cases i
    · change 0 < 1 + ε * unitCosMode x; nlinarith [hc.1, hc.2]
    · change 0 < 1 + s * ε * unitCosMode x; dsimp [s]; split_ifs <;> nlinarith [hc.1, hc.2]
  have hint_cos : Integrable unitCosMode volume :=
    isTorusC2_unitCosMode.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass : ∀ i, speciesMass u i = 1 := fun i ↦ by
    have h1 : ∀ c : ℝ, ∫ x : PeriodicTorus ![(1 : ℝ)], (1 + c * unitCosMode x) = 1 := fun c ↦ by
      rw [integral_add (integrable_const 1) (hint_cos.const_mul c), integral_const_mul,
        integral_unitCosMode, mul_zero, add_zero, integral_const, smul_eq_mul, mul_one,
        ← setMeasure_def, setMeasure_unit_univ]
    rw [speciesMass_def]; fin_cases i <;> [exact h1 ε; exact h1 (s * ε)]
  have hu_lp : ∀ i, MemLp (u i) ∞ volume := fun i ↦
    memLp_top_of_bound (hC2 i).continuous.aestronglyMeasurable 2 (Filter.Eventually.of_forall
      fun x ↦ by
        have hc := abs_le.mp (unitCosMode_abs_le_one x)
        rw [Real.norm_eq_abs, abs_of_pos (hpos i x)]
        fin_cases i
        · change 1 + ε * unitCosMode x ≤ 2; nlinarith [hc.1, hc.2]
        · change 1 + s * ε * unitCosMode x ≤ 2; dsimp [s]; split_ifs <;> nlinarith [hc.1, hc.2])
  have hnorm : vecLInfNorm (u - patternHomogeneous) < δ := by
    have hbd : ∀ i x, ‖(u - patternHomogeneous) i x‖ ≤ ε := fun i x ↦ by
      have hc := unitCosMode_abs_le_one x
      simp only [Pi.sub_apply, patternHomogeneous_apply]
      fin_cases i
      · change ‖(1 + ε * unitCosMode x) - 1‖ ≤ ε
        rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]; nlinarith
      · change ‖(1 + s * ε * unitCosMode x) - 1‖ ≤ ε
        rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_mul, hs_abs, one_mul,
          abs_of_pos hε_pos]; nlinarith
    have hlp : ∀ i, MemLp ((u - patternHomogeneous) i) ∞ volume := fun i ↦ by
      rw [show (u - patternHomogeneous) i = fun x ↦ u i x - 1 from funext fun x ↦ by simp]
      exact (hu_lp i).sub (memLp_const 1)
    refine lt_of_le_of_lt ((vecLInfNorm_le_iff hlp hε_pos.le).mpr fun i ↦ ?_) hε_δ
    rw [eLpNorm_exponent_top (hlp i).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (hbd i))
  refine ⟨u, hC2, hpos, hmass, hnorm, ?_⟩
  rw [localEnergyFunctional_patternHomogeneous, localEnergyFunctional_def]
  let F : PeriodicTorus ![(1 : ℝ)] → ℝ := fun x ↦ ∑ i : Fin 2, u i x *
    ((![1, 1] : Fin 2 → ℝ) i * Real.log (u i x) +
      (1 / 2 : ℝ) * ∑ j : Fin 2, symInteractionMatrix γ₁₁ γ₁₂ i j * u j x)
  let H : PeriodicTorus ![(1 : ℝ)] → ℝ := fun x ↦
    (γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * ((1 + s) * ε * unitCosMode x) +
      (1 + γ₁₁ - |γ₁₂|) * ε ^ 2 * (unitCosMode x) ^ 2 + 2 * ε ^ 3
  have hF_int : Integrable F volume := integrable_localEnergy_of_memLp_top hu_lp hpos
  have hsq_int : Integrable (fun x ↦ (unitCosMode x) ^ 2) volume :=
    (isTorusC2_unitCosMode.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hH_int : Integrable H volume :=
    (((integrable_const _).add ((hint_cos.const_mul _).const_mul _)).add
      (hsq_int.const_mul _)).add (integrable_const _)
  have hpt : ∀ x, F x ≤ H x := fun x ↦ by
    have hc := unitCosMode_abs_le_one x
    have h0 : |ε * unitCosMode x| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos hε_pos]; nlinarith
    have h1 : |s * ε * unitCosMode x| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos]; nlinarith
    have he0 := entropy_quadratic_upper_bound h0
    have he1 := entropy_quadratic_upper_bound h1
    have hcube0 : |ε * unitCosMode x| ^ 3 ≤ ε ^ 3 := by
      rw [abs_mul, abs_of_pos hε_pos, mul_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hc)
    have hcube1 : |s * ε * unitCosMode x| ^ 3 ≤ ε ^ 3 := by
      rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos, mul_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hc)
    have hF_eq : F x = (γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * ((1 + s) * ε * unitCosMode x) +
        ((1 + ε * unitCosMode x) * Real.log (1 + ε * unitCosMode x) - ε * unitCosMode x) +
        ((1 + s * ε * unitCosMode x) * Real.log (1 + s * ε * unitCosMode x) -
          s * ε * unitCosMode x) +
        (1 / 2 : ℝ) * γ₁₁ * ((ε * unitCosMode x) ^ 2 + (s * ε * unitCosMode x) ^ 2) +
        γ₁₂ * (ε * unitCosMode x) * (s * ε * unitCosMode x) := by
      simp only [F, u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        symInteractionMatrix_apply, ↓reduceIte, Fin.zero_ne_one, h10]; ring
    have hquad_eq : (1 / 2 : ℝ) * (ε * unitCosMode x) ^ 2 +
        (1 / 2 : ℝ) * (s * ε * unitCosMode x) ^ 2 +
        (1 / 2 : ℝ) * γ₁₁ * ((ε * unitCosMode x) ^ 2 + (s * ε * unitCosMode x) ^ 2) +
        γ₁₂ * (ε * unitCosMode x) * (s * ε * unitCosMode x) =
        (1 + γ₁₁ - |γ₁₂|) * ε ^ 2 * (unitCosMode x) ^ 2 := by
      calc _ = (1 / 2 : ℝ) * (1 + γ₁₁) * (1 + s ^ 2) * ε ^ 2 * (unitCosMode x) ^ 2 +
            (γ₁₂ * s) * ε ^ 2 * (unitCosMode x) ^ 2 := by ring
        _ = (1 + γ₁₁ - |γ₁₂|) * ε ^ 2 * (unitCosMode x) ^ 2 := by rw [hs_sq, hsγ]; ring
    dsimp [H]; linarith
  have hH_eval : ∫ x : PeriodicTorus ![(1 : ℝ)], H x =
      (γ₁₁ + γ₁₂) + (1 / 2 : ℝ) * (1 + γ₁₁ - |γ₁₂|) * ε ^ 2 + 2 * ε ^ 3 := by
    have hc1 := (hint_cos.const_mul ((1 + s) * ε)).const_mul (1 + γ₁₁ + γ₁₂)
    have hc2 := hsq_int.const_mul ((1 + γ₁₁ - |γ₁₂|) * ε ^ 2)
    have h01 := (integrable_const (γ₁₁ + γ₁₂)).fun_add hc1
    change ∫ x : PeriodicTorus ![(1 : ℝ)],
      (((γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * (((1 + s) * ε) * unitCosMode x)) +
        ((1 + γ₁₁ - |γ₁₂|) * ε ^ 2) * (unitCosMode x) ^ 2 + 2 * ε ^ 3) = _
    rw [integral_add (h01.fun_add hc2) (integrable_const (2 * ε ^ 3)), integral_add h01 hc2,
      integral_add (integrable_const (γ₁₁ + γ₁₂)) hc1, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_unitCosMode, integral_unitCosMode_sq, integral_const,
      integral_const, smul_eq_mul, smul_eq_mul, ← setMeasure_def, setMeasure_unit_univ]; ring
  have hle : ∫ x, F x ≤ ∫ x, H x := integral_mono hF_int hH_int hpt
  nlinarith [sq_pos_of_pos hε_pos]

/-- Explicit Case A.2 counterexample at $(\gamma_{11}, \gamma_{12}) = (1/5, 3/2)$. -/
theorem caseA2_homogeneous_instability_counterexample {δ : ℝ} (hδ : 0 < δ) :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 2 * (3 / 2 : ℝ) - 1 ∧
      ∃ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
        (∀ i, IsTorusC2 (u i)) ∧ (∀ i x, 0 < u i x) ∧ (∀ i, speciesMass u i = 1) ∧
        vecLInfNorm (u - patternHomogeneous) < δ ∧
        localEnergyFunctional ![1, 1] (symInteractionMatrix (1 / 5) (3 / 2)) u <
          localEnergyFunctional ![1, 1] (symInteractionMatrix (1 / 5) (3 / 2)) patternHomogeneous :=
  ⟨by norm_num, by norm_num,
    exists_smooth_strictly_lower_energy_near_patternHomogeneous (by norm_num) hδ⟩

end HomogeneousStability

/-! ### 3. Appendix A.1 & A.3 (`γ₁₂ > 0`): Thresholds and Counterexamples -/

section MutualAvoidanceNonzeroSelf

/-- Step-ansatz threshold at $\mathcal{M}_H = (1, 1)$ for $\gamma_{12} > 0$:
`IsLocalMinOn` holds iff $-2 < \gamma_{11}$. -/
theorem isLocalMinOn_stepAvoidanceEnergy_unit_homogeneousPoint_iff (γ₁₁ : ℝ) {γ₁₂ : ℝ} :
    IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂) (admissibleHeights 1 ![1, 1])
      ![1, 1] ↔ -2 < γ₁₁ := by
  constructor
  · intro hmin; by_contra hle; push Not at hle
    let path : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 1]
    have hpath0 : path 0 = ![1, 1] := by ext i; fin_cases i <;> simp [path]
    have hcont : ContinuousAt path 0 := continuousAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact continuousAt_const.add continuousAt_id; exact continuousAt_const]
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ admissibleHeights 1 ![1, 1] :=
      eventually_nhdsWithin_of_forall fun t ht ↦ (mem_admissibleHeights_iff _ _ _).mpr
        ⟨by simp [path]; linarith [Set.mem_Ioi.mp ht], by simp [path]⟩
    refine not_isLocalMinOn_path hpath0 hcont hmem ?_ hmin
    filter_upwards [eventually_nhdsWithin_of_forall fun _ ht ↦ ht] with t ht
    have ht' : 0 < t := ht
    have hgt1 : (1 : ℝ) < 1 / (1 + t) + 1 / 1 := by rw [div_one, lt_add_iff_pos_left]; positivity
    rw [stepAvoidanceEnergy_def, stepAvoidanceEnergy_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd hgt1 (by simpa [path] using not_lt.mpr h)),
      ite_eq_right_iff.mpr (fun h ↦ by simp at h; linarith)]
    simp only [Fin.sum_univ_two, path, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Real.log_one, zero_add, div_one, mul_one]
    have hcancel : γ₁₂ * (1 + t) * (1 / (1 + t) + 1 - 1) = γ₁₂ := by
      field_simp [(by linarith : 1 + t ≠ 0)]; ring
    rw [hcancel]; nlinarith [log_one_add_lt ht']
  · intro hγ11
    set c : ℝ := 1 + γ₁₁ / 2; have hc : 0 < c := by dsimp [c]; linarith
    set ε : ℝ := min (1 / 2) (min (c / 4) (c / (4 * (|γ₁₂| + 1))))
    have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have h0lt : (![1, 1] : Fin 2 → ℝ) 0 < 1 + ε := by simp; linarith
    have h1lt : (![1, 1] : Fin 2 → ℝ) 1 < 1 + ε := by simp; linarith
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [(continuous_apply 0).continuousAt.eventually (Iio_mem_nhds h0lt),
      (continuous_apply 1).continuousAt.eventually (Iio_mem_nhds h1lt)] with u hu0 hu1 hu
    rw [mem_admissibleHeights_iff] at hu
    set a : ℝ := u 0 - 1; set b : ℝ := u 1 - 1
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith [show (1 : ℝ) ≤ u 0 by simpa using hu.1]
    have hb_nn : 0 ≤ b := by dsimp [b]; linarith [show (1 : ℝ) ≤ u 1 by simpa using hu.2]
    have ha_ε : a < ε := by linarith [Set.mem_Iio.mp hu0]
    have hb_ε : b < ε := by linarith [Set.mem_Iio.mp hu1]
    have hu0_eq : u 0 = 1 + a := by ring
    have hu1_eq : u 1 = 1 + b := by ring
    have hgt_u : (1 : ℝ) < 1 / u 0 + 1 / u 1 := by
      have ha12 : a ≤ 1 / 2 := ha_ε.le.trans (min_le_left _ _)
      have hb12 : b ≤ 1 / 2 := hb_ε.le.trans (min_le_left _ _)
      have h0 : (2 / 3 : ℝ) ≤ 1 / u 0 := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have h1 : (2 / 3 : ℝ) ≤ 1 / u 1 := (le_div_iff₀ (by linarith)).mpr (by linarith)
      linarith
    rw [stepAvoidanceEnergy_def, stepAvoidanceEnergy_def,
      ite_eq_right_iff.mpr (fun h ↦ by simp at h; linarith),
      ite_eq_right_iff.mpr (fun h ↦ absurd hgt_u (not_lt.mpr (by simpa using h)))]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Real.log_one, zero_add, div_one, mul_one]
    have hquad : γ₁₂ * u 0 * u 1 * (1 / u 0 + 1 / u 1 - 1) - γ₁₂ = -γ₁₂ * a * b := by
      rw [hu0_eq, hu1_eq]; field_simp [(by linarith : 1 + a ≠ 0), (by linarith : 1 + b ≠ 0)]; ring
    have ha_c : a ≤ c / 4 := ha_ε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb_c : b ≤ c / 4 := hb_ε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hγab : -((c / 4) * (a + b)) ≤ -γ₁₂ * a * b := by
      have hγb : |γ₁₂| * b ≤ c / 4 := by
        nlinarith [(le_div_iff₀ (show 0 < 4 * (|γ₁₂| + 1) by positivity)).mp
          (hb_ε.le.trans ((min_le_right _ _).trans (min_le_right _ _)))]
      have habs : |γ₁₂ * a * b| ≤ (c / 4) * a := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
        nlinarith [mul_le_mul_of_nonneg_left hγb ha_nn]
      linarith [(abs_le.mp habs).2, mul_nonneg (show 0 ≤ c / 4 by positivity) hb_nn]
    have hl0 := log_one_add_ge_sub_sq ha_nn; have hl1 := log_one_add_ge_sub_sq hb_nn
    rw [hu0_eq, hu1_eq] at hquad ⊢; dsimp [c] at hγab ha_c hb_c ⊢
    nlinarith [mul_le_mul_of_nonneg_left ha_c ha_nn, mul_le_mul_of_nonneg_left hb_c hb_nn]

/-- Closed-form boundary curve identity at $\mathcal{M}_S = (2, 2)$ along
$u_h = ((1/2 + h)^{-1}, (1/2 - h)^{-1})$ for $|h| < 1/2$. -/
theorem stepAvoidanceEnergy_boundary_curve_sub (γ₁₁ γ₁₂ : ℝ) {h : ℝ} (hh : |h| < 1 / 2) :
    stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ ![(1 / 2 + h)⁻¹, (1 / 2 - h)⁻¹] -
        stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ ![2, 2] =
      -Real.log (1 - 4 * h ^ 2) + 2 * γ₁₁ * (4 * h ^ 2 / (1 - 4 * h ^ 2)) := by
  have hp : 0 < 1 / 2 + h := by linarith [(abs_lt.mp hh).1]
  have hm : 0 < 1 / 2 - h := by linarith [(abs_lt.mp hh).2]
  have h14 : 0 < 1 - 4 * h ^ 2 := by nlinarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
  have hsum_h : 1 / (1 / 2 + h)⁻¹ + 1 / (1 / 2 - h)⁻¹ ≤ 1 := by simp; linarith
  have hsum_2 : (1 : ℝ) / 2 + 1 / 2 ≤ 1 := by norm_num
  rw [stepAvoidanceEnergy_def, stepAvoidanceEnergy_def,
    ite_eq_left_iff.mpr (fun hn ↦ absurd (by simpa using hsum_h) hn),
    ite_eq_left_iff.mpr (fun hn ↦ absurd (by simpa using hsum_2) hn)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero,
    Real.log_inv]
  have hlog_eq : -Real.log (1 / 2 + h) + -Real.log (1 / 2 - h) - (Real.log 2 + Real.log 2) =
      -Real.log (1 - 4 * h ^ 2) := by
    rw [show 1 - 4 * h ^ 2 = 4 * ((1 / 2 + h) * (1 / 2 - h)) by ring,
      Real.log_mul (by norm_num) (mul_pos hp hm).ne', Real.log_mul hp.ne' hm.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlin_eq : (1 / 2 : ℝ) * γ₁₁ * (1 / 2 + h)⁻¹ + (1 / 2 : ℝ) * γ₁₁ * (1 / 2 - h)⁻¹ -
      ((1 / 2 : ℝ) * γ₁₁ * 2 + (1 / 2 : ℝ) * γ₁₁ * 2) =
      2 * γ₁₁ * (4 * h ^ 2 / (1 - 4 * h ^ 2)) := by
    rw [← mul_div_assoc, eq_div_iff h14.ne',
      show 1 - 4 * h ^ 2 = 4 * (1 / 2 + h) * (1 / 2 - h) by ring]
    calc ((1 / 2 : ℝ) * γ₁₁ * (1 / 2 + h)⁻¹ + (1 / 2 : ℝ) * γ₁₁ * (1 / 2 - h)⁻¹ -
          ((1 / 2 : ℝ) * γ₁₁ * 2 + (1 / 2 : ℝ) * γ₁₁ * 2)) * (4 * (1 / 2 + h) * (1 / 2 - h))
        = 2 * γ₁₁ * ((1 / 2 + h)⁻¹ * (1 / 2 + h) * (1 / 2 - h) +
            (1 / 2 - h)⁻¹ * (1 / 2 - h) * (1 / 2 + h)) -
          2 * γ₁₁ * (4 * (1 / 2 + h) * (1 / 2 - h)) := by ring
      _ = 2 * γ₁₁ * (4 * h ^ 2) := by rw [inv_mul_cancel₀ hp.ne', inv_mul_cancel₀ hm.ne']; ring
  linarith

/-- Disproof of local minimality at $\mathcal{M}_S = (2, 2)$ for every $\gamma_{11} \le -1/2$. -/
theorem stepAvoidanceEnergy_boundary_curve_lt_of_le_neg_half {γ₁₁ : ℝ} (γ₁₂ : ℝ)
    (hγ : γ₁₁ ≤ -1 / 2) {h : ℝ} (hh : |h| < 1 / 2) (hne : h ≠ 0) :
    stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ ![(1 / 2 + h)⁻¹, (1 / 2 - h)⁻¹] <
      stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ ![2, 2] := by
  have hdiff := stepAvoidanceEnergy_boundary_curve_sub γ₁₁ γ₁₂ hh
  set x : ℝ := 4 * h ^ 2
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by dsimp [x]; nlinarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hlt : -Real.log (1 - x) < x / (1 - x) := by
    have hpos_t : 0 < x / (1 - x) := div_pos hx0 h1x
    have h1 := log_one_add_lt hpos_t
    rw [show 1 + x / (1 - x) = (1 - x)⁻¹ by field_simp [h1x.ne']; ring, Real.log_inv] at h1
    exact h1
  nlinarith [div_pos hx0 h1x]

/-- Disjoint unit-mass step profiles converging in `(L^1)^2` to `canonicalSegregatedTwoTwo` with
strictly lower `localEnergyFunctional` whenever $\gamma_{11} \le -1/2$. -/
theorem exists_L1_close_strictly_lower_energy_near_segregatedTwoTwo {γ₁₁ : ℝ} (γ₁₂ : ℝ)
    (hγ : γ₁₁ ≤ -1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
      (∀ i, MemLp (u i) ∞ volume) ∧ (∀ i x, 0 ≤ u i x) ∧ (∀ i, speciesMass u i = 1) ∧
      vecLpSumNorm 1 (u - canonicalSegregatedTwoTwo) < δ ∧
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u <
        localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) canonicalSegregatedTwoTwo := by
  set h : ℝ := min (1 / 4) (δ / 32)
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hh_le : h ≤ 1 / 4 := min_le_left _ _
  have hh_abs : |h| < 1 / 2 := by rw [abs_of_pos hh_pos]; linarith
  have hsub0 : Set.Ico (0 : ℝ) (1 / 2 + h) ⊆ Set.Ico 0 1 := fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have hsub1 : Set.Ico (1 / 2 + h) 1 ⊆ Set.Ico 0 1 := fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
  let S : Fin 2 → Set (PeriodicTorus ![(1 : ℝ)]) :=
    ![torusIntervalSet 1 (Set.Ico 0 (1 / 2 + h)), torusIntervalSet 1 (Set.Ico (1 / 2 + h) 1)]
  let uC : Fin 2 → ℝ := ![(1 / 2 + h)⁻¹, (1 / 2 - h)⁻¹]
  let u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ := stepProfile uC S
  have hm0 : MeasurableSet (S 0) := measurableSet_torusIntervalSet measurableSet_Ico hsub0
  have hm1 : MeasurableSet (S 1) := measurableSet_torusIntervalSet measurableSet_Ico hsub1
  have hv0 : setMeasure (S 0) = 1 / 2 + h := by
    change setMeasure (torusIntervalSet 1 (Set.Ico 0 (1 / 2 + h))) = _
    rw [setMeasure_torusIntervalSet measurableSet_Ico hsub0,
      Real.volume_real_Ico_of_le (by linarith)]; ring
  have hv1 : setMeasure (S 1) = 1 / 2 - h := by
    change setMeasure (torusIntervalSet 1 (Set.Ico (1 / 2 + h) 1)) = _
    rw [setMeasure_torusIntervalSet measurableSet_Ico hsub1,
      Real.volume_real_Ico_of_le (by linarith)]; ring
  have hmass : ∀ i, uC i * setMeasure (S i) = (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    · change (1 / 2 + h)⁻¹ * setMeasure (S 0) = 1; rw [hv0]; exact inv_mul_cancel₀ (by linarith)
    · change (1 / 2 - h)⁻¹ * setMeasure (S 1) = 1; rw [hv1]; exact inv_mul_cancel₀ (by linarith)
  have hinter : S 0 ∩ S 1 = ∅ := by
    change torusIntervalSet 1 (Set.Ico 0 (1 / 2 + h)) ∩
      torusIntervalSet 1 (Set.Ico (1 / 2 + h) 1) = ∅
    rw [torusIntervalSet_inter hsub0 hsub1,
      show Set.Ico (0 : ℝ) (1 / 2 + h) ∩ Set.Ico (1 / 2 + h) 1 = ∅ by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩; linarith, torusIntervalSet_empty]
  have hE_u : localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u =
      stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ uC := by
    rw [localEnergyFunctional_stepProfile ![1, 1] ![1, 1] uC (symInteractionMatrix γ₁₁ γ₁₂)
      (by simp) hm0 hm1 hmass, hinter, setMeasure_def, measureReal_empty, mul_zero, add_zero,
      stepAvoidanceEnergy_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [uC]; linarith) hn),
      add_zero]
    simp [Fin.sum_univ_two]
  have hE_c : localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
      canonicalSegregatedTwoTwo = stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ ![2, 2] := by
    rw [(speciesMass_and_localEnergy_of_isSegregatedTwoTwo isSegregatedTwoTwoPattern_canonical
      γ₁₁ γ₁₂).2, stepAvoidanceEnergy_def,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (by norm_num) hn), add_zero]
    simp [Fin.sum_univ_two]; ring
  have hL1 : vecLpSumNorm 1 (u - canonicalSegregatedTwoTwo) < δ := by
    let T0 : Set (PeriodicTorus ![(1 : ℝ)]) := torusIntervalSet 1 (Set.Ico 0 (1 / 2))
    let T1 : Set (PeriodicTorus ![(1 : ℝ)]) := torusIntervalSet 1 (Set.Ico (1 / 2) 1)
    let M : Set (PeriodicTorus ![(1 : ℝ)]) := torusIntervalSet 1 (Set.Ico (1 / 2) (1 / 2 + h))
    have hsubT0 : Set.Ico (0 : ℝ) (1 / 2) ⊆ Set.Ico 0 1 := fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩
    have hsubT1 : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ico 0 1 := fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
    have hsubM : Set.Ico (1 / 2 : ℝ) (1 / 2 + h) ⊆ Set.Ico 0 1 :=
      fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hmT0 : MeasurableSet T0 := measurableSet_torusIntervalSet measurableSet_Ico hsubT0
    have hmT1 : MeasurableSet T1 := measurableSet_torusIntervalSet measurableSet_Ico hsubT1
    have hmM : MeasurableSet M := measurableSet_torusIntervalSet measurableSet_Ico hsubM
    have hvM : setMeasure M = h := by
      rw [setMeasure_torusIntervalSet measurableSet_Ico hsubM,
        Real.volume_real_Ico_of_le (by linarith)]; ring
    have hvT0 : setMeasure T0 = 1 / 2 := by
      rw [setMeasure_torusIntervalSet measurableSet_Ico hsubT0,
        Real.volume_real_Ico_of_le (by norm_num)]; norm_num
    have hbound0 : ∀ x, ‖(u - canonicalSegregatedTwoTwo) 0 x‖ ≤
        T0.indicator (fun _ ↦ 4 * h) x + M.indicator (fun _ ↦ 2) x := fun x ↦ by
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, canonicalSegregatedTwoTwo_def]
      simp only [u, uC, stepProfile_apply, Matrix.cons_val_zero]
      have hmem_S0 : x ∈ S 0 ↔ x ∈ T0 ∨ x ∈ M := by
        dsimp [S, T0, M]; rw [torusIntervalSet_def, torusIntervalSet_def, torusIntervalSet_def]
        let t : AddCircle (1 : ℝ) := x 0
        change t ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2 + h) ↔
          t ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2) ∨
          t ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (1 / 2) (1 / 2 + h)
        rw [← Set.mem_union, ← Set.image_union,
          Set.Ico_union_Ico_eq_Ico (by norm_num) (by linarith)]
      change |Set.indicator (S 0) (fun _ ↦ (1 / 2 + h)⁻¹) x -
        Set.indicator T0 (fun _ ↦ (2 : ℝ)) x| ≤ _
      by_cases hxT0 : x ∈ T0
      · have hxS0 : x ∈ S 0 := hmem_S0.mpr (Or.inl hxT0)
        simp only [hxT0, hxS0, Set.indicator_of_mem]
        have h1 : |(1 / 2 + h)⁻¹ - 2| = 4 * h / (1 + 2 * h) := by
          rw [show (1 / 2 + h)⁻¹ - 2 = -(4 * h / (1 + 2 * h)) by
            field_simp [(by linarith : 1 / 2 + h ≠ 0), (by linarith : 1 + 2 * h ≠ 0)]; ring,
            abs_neg, abs_of_pos (by positivity)]
        have h2 : 4 * h / (1 + 2 * h) ≤ 4 * h := div_le_self (by positivity) (by linarith)
        linarith [Set.indicator_nonneg (s := M) (fun _ _ ↦ (by norm_num : (0 : ℝ) ≤ 2)) x]
      · by_cases hxM : x ∈ M
        · have hxS0 : x ∈ S 0 := hmem_S0.mpr (Or.inr hxM)
          simp only [hxT0, hxS0, hxM, Set.indicator_of_mem, Set.indicator_of_notMem,
            not_false_eq_true, sub_zero, zero_add]
          rw [abs_of_pos (by positivity), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        · have hxS0 : x ∉ S 0 := fun hs ↦ (hmem_S0.mp hs).elim hxT0 hxM
          simp [hxT0, hxS0, hxM]
    have hbound1 : ∀ x, ‖(u - canonicalSegregatedTwoTwo) 1 x‖ ≤
        (S 1).indicator (fun _ ↦ 8 * h) x + M.indicator (fun _ ↦ 2) x := fun x ↦ by
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, canonicalSegregatedTwoTwo_def]
      simp only [u, uC, stepProfile_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hmem_T1 : x ∈ T1 ↔ x ∈ M ∨ x ∈ S 1 := by
        dsimp [T1, M, S]; rw [torusIntervalSet_def, torusIntervalSet_def, torusIntervalSet_def]
        let t : AddCircle (1 : ℝ) := x 0
        change t ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (1 / 2) 1 ↔
          t ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (1 / 2) (1 / 2 + h) ∨
          t ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (1 / 2 + h) 1
        rw [← Set.mem_union, ← Set.image_union,
          Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
      change |Set.indicator (S 1) (fun _ ↦ (1 / 2 - h)⁻¹) x -
        Set.indicator T1 (fun _ ↦ (2 : ℝ)) x| ≤ _
      by_cases hxS1 : x ∈ S 1
      · have hxT1 : x ∈ T1 := hmem_T1.mpr (Or.inr hxS1)
        simp only [hxS1, hxT1, Set.indicator_of_mem]
        have h1 : |(1 / 2 - h)⁻¹ - 2| = 4 * h / (1 - 2 * h) := by
          rw [show (1 / 2 - h)⁻¹ - 2 = 4 * h / (1 - 2 * h) by
            field_simp [(by linarith : 1 / 2 - h ≠ 0), (by linarith : 1 - 2 * h ≠ 0)]; ring,
            abs_of_pos (div_pos (by positivity) (by linarith))]
        have h2 : 4 * h / (1 - 2 * h) ≤ 8 * h := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
        linarith [Set.indicator_nonneg (s := M) (fun _ _ ↦ (by norm_num : (0 : ℝ) ≤ 2)) x]
      · by_cases hxM : x ∈ M
        · have hxT1 : x ∈ T1 := hmem_T1.mpr (Or.inl hxM)
          simp [hxS1, hxT1, hxM]
        · have hxT1 : x ∉ T1 := fun ht ↦ (hmem_T1.mp ht).elim hxM hxS1
          simp [hxS1, hxT1, hxM]
    have hint0 : Integrable ((u - canonicalSegregatedTwoTwo) 0) volume := by
      rw [show (u - canonicalSegregatedTwoTwo) 0 = (S 0).indicator (fun _ ↦ uC 0) -
          T0.indicator (fun _ ↦ (2 : ℝ)) from by
        ext x; simp [u, canonicalSegregatedTwoTwo_def, T0, stepProfile_apply]]
      exact ((integrable_const _).indicator hm0).sub ((integrable_const _).indicator hmT0)
    have hint1 : Integrable ((u - canonicalSegregatedTwoTwo) 1) volume := by
      rw [show (u - canonicalSegregatedTwoTwo) 1 = (S 1).indicator (fun _ ↦ uC 1) -
          T1.indicator (fun _ ↦ (2 : ℝ)) from by
        ext x; simp [u, canonicalSegregatedTwoTwo_def, T1, stepProfile_apply]]
      exact ((integrable_const _).indicator hm1).sub ((integrable_const _).indicator hmT1)
    have hl1_eq : ∀ i, (eLpNorm ((u - canonicalSegregatedTwoTwo) i) 1 volume).toReal =
        ∫ x, ‖(u - canonicalSegregatedTwoTwo) i x‖ := fun i ↦ by
      have hint : Integrable ((u - canonicalSegregatedTwoTwo) i) volume := by
        fin_cases i <;> [exact hint0; exact hint1]
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
    have hiM := (integrable_const (μ := volume) (2 : ℝ)).indicator hmM
    have h0_le : ∫ x, ‖(u - canonicalSegregatedTwoTwo) 0 x‖ ≤ 4 * h := by
      have hiT0 := (integrable_const (μ := volume) (4 * h)).indicator hmT0
      have hle := integral_mono hint0.norm (hiT0.fun_add hiM) hbound0
      rw [integral_add hiT0 hiM, integral_indicator hmT0, integral_indicator hmM,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← setMeasure_def,
        ← setMeasure_def, hvT0, hvM] at hle; linarith
    have h1_le : ∫ x, ‖(u - canonicalSegregatedTwoTwo) 1 x‖ ≤ 6 * h := by
      have hiS1 := (integrable_const (μ := volume) (8 * h)).indicator hm1
      have hle := integral_mono hint1.norm (hiS1.fun_add hiM) hbound1
      rw [integral_add hiS1 hiM, integral_indicator hm1, integral_indicator hmM,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← setMeasure_def,
        ← setMeasure_def, hv1, hvM] at hle; nlinarith
    rw [vecLpSumNorm_def, Fin.sum_univ_two, hl1_eq 0, hl1_eq 1]
    linarith [min_le_right (1 / 4 : ℝ) (δ / 32)]
  have hu_eq : ∀ i x, u i x = Set.indicator (S i) (fun _ ↦ uC i) x := stepProfile_apply uC S
  have hlp : ∀ i, MemLp (u i) ∞ volume := fun i ↦ by
    have hm : MeasurableSet (S i) := by fin_cases i <;> assumption
    have hbd : ∀ x, ‖u i x‖ ≤ 4 := fun x ↦ by
      rw [hu_eq i x]; by_cases hx : x ∈ S i
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos]
        · fin_cases i <;> exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
        · fin_cases i <;> exact inv_pos.mpr (by linarith)
      · simp [hx]
    rw [funext (hu_eq i)]
    exact memLp_top_of_bound (measurable_const.indicator hm).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun x ↦ by simpa [hu_eq i x] using hbd x)
  have hnonneg : ∀ i x, 0 ≤ u i x := fun i x ↦ by
    rw [hu_eq i x]; exact Set.indicator_nonneg
      (fun _ _ ↦ by fin_cases i <;> exact inv_nonneg.mpr (by linarith)) x
  refine ⟨u, hlp, hnonneg,
    fun i ↦ (speciesMass_stepProfile uC (by fin_cases i <;> assumption)).trans
      ((hmass i).trans (by fin_cases i <;> rfl)), hL1, ?_⟩
  rw [hE_u, hE_c]
  exact stepAvoidanceEnergy_boundary_curve_lt_of_le_neg_half γ₁₂ hγ hh_abs hh_pos.ne'
private lemma not_isLocalMinOn_segregationPoint_of_le_neg_half {γ₁₁ : ℝ} (γ₁₂ : ℝ)
    (hγ : γ₁₁ ≤ -1 / 2) : ¬ IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂)
      (admissibleHeights 1 ![1, 1]) ![2, 2] := by
  let path : ℝ → Fin 2 → ℝ := fun h ↦ ![(1 / 2 + h)⁻¹, (1 / 2 - h)⁻¹]
  have hpath0 : path 0 = ![2, 2] := by ext i; fin_cases i <;> simp [path]
  have hcont : ContinuousAt path 0 := continuousAt_pi.mpr fun i ↦ by
    fin_cases i <;> [exact (continuousAt_const.add continuousAt_id).inv₀ (by norm_num);
      exact (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)]
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 / 2 :=
    (eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine not_isLocalMinOn_path (S := admissibleHeights 1 ![1, 1]) hpath0 hcont
    (hsmall.mono fun h ⟨h0, h1⟩ ↦ (mem_admissibleHeights_iff _ _ _).mpr ⟨by
        simp only [path, Matrix.cons_val_zero, div_one]
        exact (one_le_inv₀ (by linarith)).mpr (by linarith),
      by
        simp only [path, Matrix.cons_val_one, Matrix.cons_val_zero, div_one]
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)⟩)
    (hsmall.mono fun h ⟨h0, h1⟩ ↦ stepAvoidanceEnergy_boundary_curve_lt_of_le_neg_half γ₁₂ hγ
      (by rw [abs_of_pos h0]; exact h1) h0.ne')
/-- Concrete counterexamples disproving local minimality of $\mathcal{S}_S^{2,2}$ in
$-1 < \gamma_{11} \le -1/2$ for Case C.2 at $(\gamma_{11}, \gamma_{12}) = (-3/5, 3/10)$ and
Case C.3 at $(\gamma_{11}, \gamma_{12}) = (-3/5, 1)$. -/
theorem caseC_segregatedTwoTwo_counterexamples :
    ((-3 / 5 : ℝ) < 0 ∧ (0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) - 1 < -3 / 5 ∧
        (-3 / 5 : ℝ) < 2 * (3 / 10 : ℝ) - 1 ∧
        ¬ IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] (-3 / 5) (3 / 10))
          (admissibleHeights 1 ![1, 1]) ![2, 2]) ∧
      ((-3 / 5 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) < -3 / 5 ∧ (-3 / 5 : ℝ) < (1 : ℝ) - 1 ∧
        ¬ IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] (-3 / 5) 1)
          (admissibleHeights 1 ![1, 1]) ![2, 2]) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
      not_isLocalMinOn_segregationPoint_of_le_neg_half (3 / 10) (by norm_num)⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      not_isLocalMinOn_segregationPoint_of_le_neg_half 1 (by norm_num)⟩⟩
private lemma sym_quad_nonneg {c x : ℝ} (hx0 : 0 ≤ x) (hx_small : x ≤ 1 + c) (hx1 : x < 1) :
    0 ≤ -Real.log (1 - x) + c * (x / (1 - x)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hlog : x ≤ -Real.log (1 - x) := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hfrac : 0 ≤ x + c * (x / (1 - x)) := by
    rw [show x + c * (x / (1 - x)) = x * (1 + c - x) / (1 - x) by field_simp [h1x.ne']; ring]
    exact div_nonneg (mul_nonneg hx0 (by linarith)) h1x.le
  linarith
private lemma stepAvoidanceEnergy_unit_segregationPoint_lt_of_min {γ₁₁ γ₁₂ : ℝ} (hγ12 : 0 < γ₁₂)
    (hmin : IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂)
      (admissibleHeights 1 ![1, 1]) ![2, 2]) : -1 / 2 < γ₁₁ ∧ γ₁₁ < 2 * γ₁₂ - 1 := by
  have hlo : -1 / 2 < γ₁₁ := by
    by_contra hle; exact not_isLocalMinOn_segregationPoint_of_le_neg_half γ₁₂ (not_lt.mp hle) hmin
  refine ⟨hlo, ?_⟩; by_contra hle; push Not at hle
  let path : ℝ → Fin 2 → ℝ := fun t ↦ ![2 - t, 2 - t]
  have hpath0 : path 0 = ![2, 2] := by ext i; fin_cases i <;> simp [path]
  have hcont : ContinuousAt path 0 := continuousAt_pi.mpr fun i ↦ by
    fin_cases i <;> exact continuousAt_const.sub continuousAt_id
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and
      (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
  refine not_isLocalMinOn_path (S := admissibleHeights 1 ![1, 1]) hpath0 hcont
    (hsmall.mono fun t ⟨_, h1⟩ ↦ (mem_admissibleHeights_iff _ _ _).mpr
      ⟨by simp [path]; linarith, by simp [path]; linarith⟩)
    (hsmall.mono fun t ⟨h0, h1⟩ ↦ by
      have hgt : (1 : ℝ) < 1 / (2 - t) + 1 / (2 - t) := by
        rw [← add_div, lt_div_iff₀ (by linarith)]; linarith
      rw [stepAvoidanceEnergy_def, stepAvoidanceEnergy_def,
        ite_eq_right_iff.mpr (fun hn ↦ absurd hgt (by simpa [path] using not_lt.mpr hn)),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (by norm_num) hn)]
      simp only [Fin.sum_univ_two, path, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        add_zero]
      have hover : γ₁₂ * (2 - t) * (2 - t) * (1 / (2 - t) + 1 / (2 - t) - 1) =
          γ₁₂ * (2 - t) * t := by field_simp [(by linarith : 2 - t ≠ 0)]; ring
      have hlog : Real.log (2 - t) - Real.log 2 < -(t / 2) := by
        rw [← Real.log_div (by linarith) (by norm_num), show (2 - t) / 2 = 1 - t / 2 by ring]
        exact log_one_sub_lt (by linarith) (by linarith)
      rw [hover]
      nlinarith [hlog, mul_pos hγ12 (sq_pos_of_pos h0),
        mul_nonneg (by linarith : 0 ≤ γ₁₁ + 1 - 2 * γ₁₂) h0.le]) hmin
private lemma stepAvoidanceEnergy_unit_segregationPoint_diag_gt {γ₁₁ γ₁₂ η σ : ℝ}
    (hγ12 : 0 < γ₁₂) (hlo : -1 / 2 < γ₁₁) (hη : 0 < η)
    (hη_le2 : η ≤ (2 * γ₁₂ - 1 - γ₁₁) / (16 * (1 + |γ₁₁| + γ₁₂)))
    (hσ_gt : 1 / 2 < σ) (hσ_hi : σ < 5 / 8) (hσ_near : |σ - 1 / 2| < η) :
    2 * Real.log 2 + 2 * γ₁₁ ≤ -2 * Real.log σ + γ₁₁ / σ + γ₁₂ * (2 * σ - 1) / σ ^ 2 := by
  have hσ_pos : 0 < σ := by linarith
  have hlogσ : Real.log (2 * σ) ≤ 2 * σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_mul (by norm_num) hσ_pos.ne'] at hlogσ
  have hη_gap : 16 * η * (1 + |γ₁₁| + γ₁₂) ≤ 2 * γ₁₂ - 1 - γ₁₁ := by
    linarith [(le_div_iff₀ (show 0 < 16 * (1 + |γ₁₁| + γ₁₂) by positivity)).mp hη_le2]
  have hpos_num : 0 ≤ γ₁₂ - (2 * σ ^ 2 + γ₁₁ * σ) := by
    have hmul : (σ - 1 / 2) * (2 * σ + 1 + γ₁₁) ≤ η * (8 * (1 + |γ₁₁| + γ₁₂)) :=
      mul_le_mul (abs_lt.mp hσ_near).2.le (by linarith [le_abs_self γ₁₁]) (by linarith) hη.le
    have hpoly : 2 * σ ^ 2 + γ₁₁ * σ - (1 / 2 + γ₁₁ / 2) =
        (σ - 1 / 2) * (2 * σ + 1 + γ₁₁) := by ring
    have hη_nn : 0 ≤ η * (1 + |γ₁₁| + γ₁₂) := by positivity
    linarith only [hη_gap, hmul, hpoly, hη_nn]
  have hfrac : 0 ≤ (γ₁₂ - (2 * σ ^ 2 + γ₁₁ * σ)) * (2 * σ - 1) / σ ^ 2 :=
    div_nonneg (mul_nonneg hpos_num (by linarith)) (sq_nonneg _)
  have halg : -2 * (2 * σ - 1) + (γ₁₁ / σ - 2 * γ₁₁) + γ₁₂ * (2 * σ - 1) / σ ^ 2 =
      (γ₁₂ - (2 * σ ^ 2 + γ₁₁ * σ)) * (2 * σ - 1) / σ ^ 2 := by field_simp [hσ_pos.ne']; ring
  linarith only [hlogσ, hfrac, halg]
/-- Sharp necessary and sufficient threshold for $\mathcal{M}_S = (2, 2)$ to be a local minimum of
`stepAvoidanceEnergy` when $\gamma_{12} > 0$:
`IsLocalMinOn` holds iff $-\frac{1}{2} < \gamma_{11} < 2\gamma_{12} - 1$. -/
theorem isLocalMinOn_stepAvoidanceEnergy_unit_segregationPoint_iff (γ₁₁ : ℝ) {γ₁₂ : ℝ}
    (hγ12 : 0 < γ₁₂) :
    IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂) (admissibleHeights 1 ![1, 1])
      ![2, 2] ↔ -1 / 2 < γ₁₁ ∧ γ₁₁ < 2 * γ₁₂ - 1 := by
  refine ⟨stepAvoidanceEnergy_unit_segregationPoint_lt_of_min hγ12, ?_⟩
  · rintro ⟨hlo, hhi⟩
    have hpos1 : 0 < 2 * γ₁₁ + 1 := by linarith
    have hpos2 : 0 < 2 * γ₁₂ - 1 - γ₁₁ := by linarith
    obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (1 / 8)
      (min ((2 * γ₁₁ + 1) / (16 * (1 + |γ₁₁|)))
        ((2 * γ₁₂ - 1 - γ₁₁) / (16 * (1 + |γ₁₁| + γ₁₂)))) := ⟨_, rfl⟩
    have hη : 0 < η := hη_def ▸ lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη8 : η ≤ 1 / 8 := hη_def ▸ min_le_left _ _
    have hη_c : ∀ σ : ℝ, |σ - 1 / 2| < η → (1 + 2 * γ₁₁) / 2 ≤ 1 + γ₁₁ / σ := fun σ hσ ↦ by
      have hσ_pos : 0 < σ := by linarith [(abs_lt.mp hσ).1]
      have hη_le1 : η ≤ (2 * γ₁₁ + 1) / (16 * (1 + |γ₁₁|)) :=
        hη_def ▸ (min_le_right _ _).trans (min_le_left _ _)
      have h1 : 16 * η * (1 + |γ₁₁|) ≤ 2 * γ₁₁ + 1 := by
        nlinarith [(le_div_iff₀ (show 0 < 16 * (1 + |γ₁₁|) by positivity)).mp hη_le1]
      have h2 : γ₁₁ / σ - 2 * γ₁₁ = 2 * γ₁₁ * (1 / 2 - σ) / σ := by
        rw [eq_div_iff hσ_pos.ne', sub_mul, div_mul_cancel₀ _ hσ_pos.ne']; ring
      have habs : |1 / 2 - σ| < η := by rwa [abs_sub_comm]
      have h3 : |2 * γ₁₁ * (1 / 2 - σ) / σ| ≤ (2 * γ₁₁ + 1) / 2 := by
        rw [abs_div, abs_of_pos hσ_pos, abs_mul, abs_mul, abs_of_pos (by norm_num),
          div_le_iff₀ hσ_pos]
        nlinarith [abs_nonneg γ₁₁, mul_le_mul_of_nonneg_left habs.le (abs_nonneg γ₁₁),
          (abs_lt.mp hσ).1]
      linarith [(abs_le.mp h3).1]
    obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = min (η / 2) (min (1 / 16) ((1 + 2 * γ₁₁) / 2)) := ⟨_, rfl⟩
    have hr_pos : 0 < r := hr_def ▸ lt_min (half_pos hη) (lt_min (by norm_num) (by linarith))
    have h0_nhd : ∀ᶠ u : Fin 2 → ℝ in 𝓝 ![2, 2], |1 / u 0 - 1 / 2| < r :=
      (((continuousAt_const.div (continuous_apply 0).continuousAt (by simp)).sub
        continuousAt_const).abs).eventually (Iio_mem_nhds (by simpa using hr_pos))
    have h1_nhd : ∀ᶠ u : Fin 2 → ℝ in 𝓝 ![2, 2], |1 / u 1 - 1 / 2| < r :=
      (((continuousAt_const.div (continuous_apply 1).continuousAt (by simp)).sub
        continuousAt_const).abs).eventually (Iio_mem_nhds (by simpa using hr_pos))
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [h0_nhd, h1_nhd] with u hs0_lt hs1_lt hu
    rw [mem_admissibleHeights_iff] at hu
    obtain ⟨s₀, hs₀_def⟩ : ∃ s₀ : ℝ, s₀ = 1 / u 0 := ⟨_, rfl⟩
    obtain ⟨s₁, hs₁_def⟩ : ∃ s₁ : ℝ, s₁ = 1 / u 1 := ⟨_, rfl⟩
    rw [← hs₀_def] at hs0_lt; rw [← hs₁_def] at hs1_lt
    obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = (s₀ + s₁) / 2 := ⟨_, rfl⟩
    obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = (s₀ - s₁) / 2 := ⟨_, rfl⟩
    have hσ_near : |σ - 1 / 2| < η := by
      have hrη : r ≤ η / 2 := hr_def ▸ min_le_left _ _
      rw [show σ - 1 / 2 = ((s₀ - 1 / 2) + (s₁ - 1 / 2)) / 2 by rw [hσ_def]; ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (s₀ - 1 / 2) (s₁ - 1 / 2)]
    have hh_near : |h| < r := by
      rw [show h = ((s₀ - 1 / 2) - (s₁ - 1 / 2)) / 2 by rw [hh_def]; ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (s₀ - 1 / 2) (s₁ - 1 / 2)]
    have hσ_lo : 3 / 8 < σ := by linarith [(abs_lt.mp hσ_near).1]
    have hσ_hi : σ < 5 / 8 := by linarith [(abs_lt.mp hσ_near).2]
    have hσ_pos : 0 < σ := by linarith
    have hs0_eq : s₀ = σ + h := by rw [hσ_def, hh_def]; ring
    have hs1_eq : s₁ = σ - h := by rw [hσ_def, hh_def]; ring
    have hu0_pos : 0 < u 0 := lt_of_lt_of_le zero_lt_one (by simpa using hu.1)
    have hu1_pos : 0 < u 1 := lt_of_lt_of_le zero_lt_one (by simpa using hu.2)
    have hu0_eq : u 0 = (σ + h)⁻¹ := by rw [← hs0_eq, hs₀_def, one_div, inv_inv]
    have hu1_eq : u 1 = (σ - h)⁻¹ := by rw [← hs1_eq, hs₁_def, one_div, inv_inv]
    have hσh_p : 0 < σ + h := by rw [← hs0_eq, hs₀_def]; positivity
    have hσh_m : 0 < σ - h := by rw [← hs1_eq, hs₁_def]; positivity
    obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = (h / σ) ^ 2 := ⟨_, rfl⟩
    have hx_nn : 0 ≤ x := hx_def ▸ sq_nonneg _
    have hh16 : |h| ≤ 1 / 16 :=
      hh_near.le.trans (hr_def ▸ (min_le_right _ _).trans (min_le_left _ _))
    have h_ratio : |h| / σ ≤ 1 / 4 := (div_le_iff₀ hσ_pos).mpr (by linarith)
    have hx_abs : x = (|h| / σ) ^ 2 := by rw [hx_def, div_pow, div_pow, sq_abs]
    have hx_lt1 : x < 1 := by rw [hx_abs]; nlinarith [div_nonneg (abs_nonneg h) hσ_pos.le]
    have hx_le_h : x ≤ |h| := by
      have h1 : |h| / σ ≤ 4 * |h| := (div_le_iff₀ hσ_pos).mpr (by nlinarith [abs_nonneg h])
      rw [hx_abs]; nlinarith [div_nonneg (abs_nonneg h) hσ_pos.le]
    have hx_le_c : x ≤ 1 + γ₁₁ / σ := hx_le_h.trans
      (hh_near.le.trans ((hr_def ▸ (min_le_right _ _).trans (min_le_right _ _)).trans
        (hη_c σ hσ_near)))
    have hquad_c : 0 ≤ -Real.log (1 - x) + (γ₁₁ / σ) * (x / (1 - x)) :=
      sym_quad_nonneg hx_nn hx_le_c hx_lt1
    have hE22 : stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂ ![2, 2] =
        2 * Real.log 2 + 2 * γ₁₁ := by
      rw [stepAvoidanceEnergy_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by norm_num) hn)]
      simp [Fin.sum_univ_two]; ring
    have hprod : (σ + h) * (σ - h) = σ ^ 2 * (1 - x) := by
      rw [hx_def, div_pow, eq_comm, mul_sub, mul_one,
        mul_div_cancel₀ _ (sq_pos_of_pos hσ_pos).ne']; ring
    have h1x : 1 - x = (σ + h) * (σ - h) / σ ^ 2 := by
      rw [hprod, mul_div_cancel_left₀ _ (sq_pos_of_pos hσ_pos).ne']
    have hlog_h : Real.log (u 0) + Real.log (u 1) = -2 * Real.log σ - Real.log (1 - x) := by
      rw [hu0_eq, hu1_eq, Real.log_inv, Real.log_inv, ← neg_add,
        ← Real.log_mul hσh_p.ne' hσh_m.ne', hprod,
        Real.log_mul (sq_pos_of_pos hσ_pos).ne' (sub_pos.mpr hx_lt1).ne', Real.log_pow]; ring
    have hsum_h : (1 / 2 : ℝ) * γ₁₁ * (u 0 + u 1) = γ₁₁ / σ + (γ₁₁ / σ) * (x / (1 - x)) := by
      rw [hu0_eq, hu1_eq, h1x, hx_def]; field_simp [hσh_p.ne', hσh_m.ne', hσ_pos.ne']; ring
    rw [hE22]
    by_cases hdisj : 1 / u 0 + 1 / u 1 ≤ 1
    · have hσ_le : σ ≤ 1 / 2 := by rw [hσ_def, hs₀_def, hs₁_def]; linarith
      rw [stepAvoidanceEnergy_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simpa using hdisj) hn)]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero]
      have hdiag : 2 * Real.log 2 + 2 * γ₁₁ ≤ -2 * Real.log σ + γ₁₁ / σ := by
        have hlogσ : Real.log (2 * σ) ≤ 2 * σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_mul (by norm_num) hσ_pos.ne'] at hlogσ
        have h3 : 0 ≤ (2 * σ + γ₁₁) * (1 - 2 * σ) / σ :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) hσ_pos.le
        have h4 : 2 * (1 - 2 * σ) + (γ₁₁ / σ - 2 * γ₁₁) = (2 * σ + γ₁₁) * (1 - 2 * σ) / σ := by
          rw [eq_div_iff hσ_pos.ne', add_mul, sub_mul, div_mul_cancel₀ _ hσ_pos.ne']; ring
        linarith only [hlogσ, h3, h4]
      linarith only [hlog_h, hsum_h, hquad_c, hdiag]
    · push Not at hdisj
      have hσ_gt : 1 / 2 < σ := by rw [hσ_def, hs₀_def, hs₁_def]; linarith
      rw [stepAvoidanceEnergy_def,
        ite_eq_right_iff.mpr (fun hn ↦ absurd (by simpa using hdisj) (not_lt.mpr hn))]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      have hover : γ₁₂ * u 0 * u 1 * (1 / u 0 + 1 / u 1 - 1) =
          γ₁₂ * (2 * σ - 1) / σ ^ 2 + (γ₁₂ * (2 * σ - 1) / σ ^ 2) * (x / (1 - x)) := by
        rw [hu0_eq, hu1_eq, h1x, hx_def]; field_simp [hσh_p.ne', hσh_m.ne', hσ_pos.ne']; ring
      have hover_x : 0 ≤ (γ₁₂ * (2 * σ - 1) / σ ^ 2) * (x / (1 - x)) :=
        mul_nonneg (div_nonneg (mul_nonneg hγ12.le (by linarith)) (sq_nonneg _))
          (div_nonneg hx_nn (sub_pos.mpr hx_lt1).le)
      have hdiag : 2 * Real.log 2 + 2 * γ₁₁ ≤
          -2 * Real.log σ + γ₁₁ / σ + γ₁₂ * (2 * σ - 1) / σ ^ 2 :=
        stepAvoidanceEnergy_unit_segregationPoint_diag_gt hγ12 hlo hη
          (hη_def ▸ (min_le_right _ _).trans (min_le_right _ _)) hσ_gt hσ_hi hσ_near
      have hrhs : (Real.log (u 0) + (1 / 2 : ℝ) * γ₁₁ * u 0) +
            (Real.log (u 1) + (1 / 2 : ℝ) * γ₁₁ * u 1) +
            γ₁₂ * u 0 * u 1 * (1 / u 0 + 1 / u 1 - 1) =
          (-2 * Real.log σ + γ₁₁ / σ + γ₁₂ * (2 * σ - 1) / σ ^ 2) +
            (-Real.log (1 - x) + (γ₁₁ / σ) * (x / (1 - x))) +
            (γ₁₂ * (2 * σ - 1) / σ ^ 2) * (x / (1 - x)) := by
        linear_combination hlog_h + hsum_h + hover
      exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hdiag hquad_c) hover_x).trans_eq
        hrhs.symm
/-- Unboundedness below of `localEnergyFunctional` along both `segregatedBiSpikeProfile`
and `segregatedOneSpikeProfile` whenever $\gamma_{11} < 0$. -/
theorem tendsto_segregatedSpikes_atBot {γ₁₁ : ℝ} (γ₁₂ : ℝ) (hγ11 : γ₁₁ < 0) :
    Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
        (segregatedBiSpikeProfile M)) atTop atBot ∧
      Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
        (segregatedOneSpikeProfile M)) atTop atBot := by
  have hlog_lin : ∀ a b c : ℝ, 0 < a → b < 0 →
      Tendsto (fun M : ℝ ↦ a * Real.log M + b * M + c) atTop atBot := fun a b c ha hb ↦ by
    set α : ℝ := (-b) / (2 * a); have hα : 0 < α := div_pos (neg_pos.mpr hb) (by positivity)
    have hbd : ∀ᶠ M in atTop, a * Real.log M + b * M + c ≤
        (b / 2) * M + (c - a * (Real.log α + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hα hM); rw [Real.log_mul hα.ne' hM.ne'] at h1
      have haα : a * α = -b / 2 := by dsimp [α]; field_simp [ha.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
    exact tendsto_atBot_mono' atTop hbd
      ((Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id).atBot_add tendsto_const_nhds)
  refine ⟨(hlog_lin 2 γ₁₁ 0 (by norm_num) hγ11).congr' ?_,
    (hlog_lin 1 (γ₁₁ / 2) (γ₁₁ / 2 + γ₁₂) one_pos (by linarith)).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with M hM
    rw [(speciesMass_and_localEnergy_segregatedBiSpike hM γ₁₁ γ₁₂).2]; ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    rw [(speciesMass_and_localEnergy_segregatedOneSpike hM γ₁₁ γ₁₂).2]; ring
end MutualAvoidanceNonzeroSelf
/-! ### 4. Appendix A.2 (`γ₁₂ < 0`): Threshold, Co-Aggregation Spikes, and Counterexample -/
section MutualAttractionNonzeroSelf
/-- Step-ansatz threshold at $\mathcal{M}_H = (1, 1)$ for $\gamma_{12} < 0$:
`IsLocalMinOn` holds iff $-\gamma_{11} - 2 < \gamma_{12}$. -/
theorem isLocalMinOn_stepAttractionEnergy_unit_homogeneousPoint_iff (γ₁₁ : ℝ) {γ₁₂ : ℝ}
    (hγ12 : γ₁₂ < 0) :
    IsLocalMinOn (stepAttractionEnergy ![1, 1] ![1, 1] γ₁₁ γ₁₂) (admissibleHeights 1 ![1, 1])
      ![1, 1] ↔ -γ₁₁ - 2 < γ₁₂ := by
  constructor
  · intro hmin; by_contra hle; push Not at hle
    let path : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 1 + t]
    have hpath0 : path 0 = ![1, 1] := by ext i; fin_cases i <;> simp [path]
    have hcont : ContinuousAt path 0 := continuousAt_pi.mpr fun i ↦ by
      fin_cases i <;> exact continuousAt_const.add continuousAt_id
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ admissibleHeights 1 ![1, 1] :=
      eventually_nhdsWithin_of_forall fun t ht ↦ (mem_admissibleHeights_iff _ _ _).mpr
        ⟨by simp [path]; linarith [Set.mem_Ioi.mp ht],
         by simp [path]; linarith [Set.mem_Ioi.mp ht]⟩
    refine not_isLocalMinOn_path hpath0 hcont hmem ?_ hmin
    filter_upwards [eventually_nhdsWithin_of_forall fun _ ht ↦ ht] with t ht
    have ht' : 0 < t := ht
    rw [stepAttractionEnergy_def, stepAttractionEnergy_def]
    simp only [Fin.sum_univ_two, path, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Real.log_one, zero_add, mul_one, min_self]
    nlinarith [log_one_add_lt ht']
  · intro hgt
    have hgap : 0 < 2 + γ₁₁ + γ₁₂ := by linarith
    set c : ℝ := min (1 / 2) ((2 + γ₁₁ + γ₁₂) / 4)
    have hc : 0 < c := lt_min (by norm_num) (by positivity)
    have h0lt : (![1, 1] : Fin 2 → ℝ) 0 < 1 + c := by simp; linarith
    have h1lt : (![1, 1] : Fin 2 → ℝ) 1 < 1 + c := by simp; linarith
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [(continuous_apply 0).continuousAt.eventually (Iio_mem_nhds h0lt),
      (continuous_apply 1).continuousAt.eventually (Iio_mem_nhds h1lt)] with u hu0 hu1 hu
    rw [mem_admissibleHeights_iff] at hu
    set a : ℝ := u 0 - 1; set b : ℝ := u 1 - 1
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith [show (1 : ℝ) ≤ u 0 by simpa using hu.1]
    have hb_nn : 0 ≤ b := by dsimp [b]; linarith [show (1 : ℝ) ≤ u 1 by simpa using hu.2]
    have ha_c : a < c := by linarith [Set.mem_Iio.mp hu0]
    have hb_c : b < c := by linarith [Set.mem_Iio.mp hu1]
    have hlog_a := log_one_add_ge_sub_sq ha_nn; have hlog_b := log_one_add_ge_sub_sq hb_nn
    rw [stepAttractionEnergy_def, stepAttractionEnergy_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Real.log_one, zero_add, mul_one, min_self]
    rw [show u 0 = 1 + a by ring, show u 1 = 1 + b by ring, ← add_min, min_comm b a]
    have hca : c ≤ (2 + γ₁₁ + γ₁₂) / 4 := min_le_right _ _
    have hγm : γ₁₂ * ((a + b) / 2) ≤ γ₁₂ * min a b :=
      mul_le_mul_of_nonpos_left (by linarith [min_le_left a b, min_le_right a b]) hγ12.le
    nlinarith
/-- Co-aggregation spike blow-down ($\mathcal{S}_A^\infty$) when $\gamma_{11} + \gamma_{12} < 0$. -/
theorem tendsto_coAggregationSpike_atBot {γ₁₁ γ₁₂ : ℝ} (hsum : γ₁₁ + γ₁₂ < 0) :
    Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
      (coAggregationSpikeProfile M)) atTop atBot := by
  set α : ℝ := -(γ₁₁ + γ₁₂) / 4; have hα : 0 < α := by dsimp [α]; linarith
  have hbd : ∀ᶠ M in atTop, localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
      (coAggregationSpikeProfile M) ≤ ((γ₁₁ + γ₁₂) / 2) * M - 2 * (Real.log α + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    rw [(speciesMass_and_localEnergy_coAggregationSpike hM γ₁₁ γ₁₂).2]
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hα (by linarith : 0 < M))
    rw [Real.log_mul hα.ne' (by linarith : M ≠ 0)] at h1; dsimp [α] at h1 ⊢; linarith
  exact tendsto_atBot_mono' atTop hbd
    ((Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id).atBot_add tendsto_const_nhds)
/-- Coercivity of `stepAttractionEnergy` when $\gamma_{12} < 0 \le \gamma_{11} + \gamma_{12}$. -/
theorem stepAttractionEnergy_ge_two_log_min_of_sum_nonneg {γ₁₁ γ₁₂ : ℝ} (hγ12 : γ₁₂ < 0)
    (hsum : 0 ≤ γ₁₁ + γ₁₂) {u : Fin 2 → ℝ} (hu : u ∈ admissibleHeights 1 ![1, 1]) :
    2 * Real.log (min (u 0) (u 1)) ≤ stepAttractionEnergy ![1, 1] ![1, 1] γ₁₁ γ₁₂ u := by
  rw [mem_admissibleHeights_iff] at hu
  have hu0 : 1 ≤ u 0 := by simpa using hu.1
  have hu1 : 1 ≤ u 1 := by simpa using hu.2
  have hm_pos : 0 < min (u 0) (u 1) := lt_of_lt_of_le zero_lt_one (le_min hu0 hu1)
  rw [stepAttractionEnergy_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rw [min_comm (u 1) (u 0)]
  have hlog : 2 * Real.log (min (u 0) (u 1)) ≤ Real.log (u 0) + Real.log (u 1) := by
    linarith [Real.log_le_log hm_pos (min_le_left (u 0) (u 1)),
      Real.log_le_log hm_pos (min_le_right (u 0) (u 1))]
  nlinarith [min_le_left (u 0) (u 1), min_le_right (u 0) (u 1)]
/-- Global minimality of `patternHomogeneous` over all bounded measurable positive unit-mass
profiles whenever $\gamma_{12} < 0 \le \gamma_{11} + \gamma_{12}$. -/
theorem globalMin_localEnergy_patternHomogeneous_of_sum_nonneg {γ₁₁ γ₁₂ : ℝ} (hγ12 : γ₁₂ < 0)
    (hsum : 0 ≤ γ₁₁ + γ₁₂) {u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ}
    (hu_lp : ∀ i, MemLp (u i) ∞ volume) (hu_pos : ∀ i x, 0 < u i x)
    (hu_mass : ∀ i, speciesMass u i = 1) :
    localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous ≤
      localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlog_ge : ∀ y : ℝ, 0 < y → y - 1 ≤ y * Real.log y := fun y hy ↦ by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy) hy.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hy.ne'] at h
  let d : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ := fun i x ↦ u i x - 1
  have hd_lp : ∀ i, MemLp (d i) ∞ volume := fun i ↦ (hu_lp i).sub (memLp_const 1)
  have hd_int : ∀ i, ∫ x : PeriodicTorus ![(1 : ℝ)], d i x = 0 := fun i ↦ by
    rw [show d i = fun x ↦ u i x - 1 from rfl,
      integral_sub (memLp_top_integrable (hu_lp i)) (integrable_const 1), ← speciesMass_def,
      hu_mass i, integral_const, smul_eq_mul, mul_one, ← setMeasure_def, setMeasure_unit_univ,
      sub_self]
  let G : PeriodicTorus ![(1 : ℝ)] → ℝ := fun x ↦
    (γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * (d 0 x + d 1 x)
  have hd01 : Integrable (fun x ↦ d 0 x + d 1 x) volume :=
    (memLp_top_integrable (hd_lp 0)).add (memLp_top_integrable (hd_lp 1))
  have hG_int : Integrable G volume := (integrable_const _).add (hd01.const_mul _)
  have hpt : ∀ x, G x ≤ ∑ i : Fin 2, u i x * ((![1, 1] : Fin 2 → ℝ) i * Real.log (u i x) +
      (1 / 2 : ℝ) * ∑ j : Fin 2, symInteractionMatrix γ₁₁ γ₁₂ i j * u j x) := fun x ↦ by
    have h0 := hlog_ge (u 0 x) (hu_pos 0 x); have h1 := hlog_ge (u 1 x) (hu_pos 1 x)
    have hq1 : 0 ≤ (1 / 2 : ℝ) * (γ₁₁ + γ₁₂) * ((d 0 x) ^ 2 + (d 1 x) ^ 2) := by positivity
    have hq2 : 0 ≤ (1 / 2 : ℝ) * (-γ₁₂) * (d 0 x - d 1 x) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    simp only [G, d, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      symInteractionMatrix_apply, ↓reduceIte, Fin.zero_ne_one, h10] at hq1 hq2 ⊢
    linarith
  have hG_eval : ∫ x : PeriodicTorus ![(1 : ℝ)], G x = γ₁₁ + γ₁₂ := by
    change ∫ x : PeriodicTorus ![(1 : ℝ)], ((γ₁₁ + γ₁₂) + (1 + γ₁₁ + γ₁₂) * (d 0 x + d 1 x)) = _
    rw [integral_add (integrable_const _) (hd01.const_mul _), integral_const_mul,
      integral_add (memLp_top_integrable (hd_lp 0)) (memLp_top_integrable (hd_lp 1)),
      hd_int 0, hd_int 1, add_zero, mul_zero, add_zero, integral_const, smul_eq_mul,
      ← setMeasure_def, setMeasure_unit_univ, one_mul]
  rw [localEnergyFunctional_patternHomogeneous, localEnergyFunctional_def, ← hG_eval]
  exact integral_mono hG_int (integrable_localEnergy_of_memLp_top hu_lp hu_pos) hpt
/-- Concrete Case B.1 counterexample at $(\gamma_{11}, \gamma_{12}) = (2, -1)$. -/
theorem caseB1_coAggregation_counterexample :
    (2 : ℝ) > -(-1 : ℝ) - 1 ∧
      (∀ u ∈ admissibleHeights 1 ![1, 1],
        2 * Real.log (min (u 0) (u 1)) ≤ stepAttractionEnergy ![1, 1] ![1, 1] 2 (-1) u) ∧
      (∀ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
        (∀ i, MemLp (u i) ∞ volume) → (∀ i x, 0 < u i x) → (∀ i, speciesMass u i = 1) →
        localEnergyFunctional ![1, 1] (symInteractionMatrix 2 (-1)) patternHomogeneous ≤
          localEnergyFunctional ![1, 1] (symInteractionMatrix 2 (-1)) u) :=
  ⟨by norm_num, fun _ hu ↦ stepAttractionEnergy_ge_two_log_min_of_sum_nonneg (by norm_num)
    (by norm_num) hu,
    fun _ hlp hpos hmass ↦ globalMin_localEnergy_patternHomogeneous_of_sum_nonneg (by norm_num)
      (by norm_num) hlp hpos hmass⟩
end MutualAttractionNonzeroSelf
/-! ### 5. Complete Repaired Multi-Stability Classification & Four-Fold Coexistence Witness -/
section RepairedClassification
/-- Repaired multi-stability classification for symmetric unit parameters
($p_1 = p_2 = D_1 = D_2 = L = 1$, $\gamma_{22} = \gamma_{11}$, $\gamma_{21} = \gamma_{12}$). -/
theorem multiStability_classification_repaired (γ₁₁ γ₁₂ : ℝ) :
    ((|γ₁₂| - 1 < γ₁₁ → ∃ δ > 0, ∀ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
        (∀ i, MemLp (u i) ∞ volume) → (∀ i x, 0 < u i x) → (∀ i, speciesMass u i = 1) →
        vecLInfNorm (u - patternHomogeneous) < δ →
        localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous ≤
          localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u) ∧
      (γ₁₁ < |γ₁₂| - 1 → ∀ δ > 0, ∃ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
        (∀ i, IsTorusC2 (u i)) ∧ (∀ i x, 0 < u i x) ∧ (∀ i, speciesMass u i = 1) ∧
        vecLInfNorm (u - patternHomogeneous) < δ ∧
        localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u <
          localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous)) ∧
    (0 < γ₁₂ →
      (IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] γ₁₁ γ₁₂)
          (admissibleHeights 1 ![1, 1]) ![2, 2] ↔ -1 / 2 < γ₁₁ ∧ γ₁₁ < 2 * γ₁₂ - 1) ∧
      (γ₁₁ < 0 →
        Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
          (segregatedBiSpikeProfile M)) atTop atBot ∧
        Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
          (segregatedOneSpikeProfile M)) atTop atBot)) ∧
    (γ₁₂ < 0 →
      (γ₁₁ + γ₁₂ < 0 →
        Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂)
          (coAggregationSpikeProfile M)) atTop atBot) ∧
      (0 ≤ γ₁₁ + γ₁₂ → ∀ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
        (∀ i, MemLp (u i) ∞ volume) → (∀ i x, 0 < u i x) → (∀ i, speciesMass u i = 1) →
        localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) patternHomogeneous ≤
          localEnergyFunctional ![1, 1] (symInteractionMatrix γ₁₁ γ₁₂) u)) :=
  ⟨⟨fun h ↦ isLocalMin_localEnergy_patternHomogeneous h,
    fun h _ hδ ↦ exists_smooth_strictly_lower_energy_near_patternHomogeneous h hδ⟩,
   fun hγ12 ↦ ⟨isLocalMinOn_stepAvoidanceEnergy_unit_segregationPoint_iff γ₁₁ hγ12,
     fun hγ11 ↦ tendsto_segregatedSpikes_atBot γ₁₂ hγ11⟩,
   fun hγ12 ↦ ⟨fun hsum ↦ tendsto_coAggregationSpike_atBot hsum,
     fun hsum _ hlp hpos hmass ↦
       globalMin_localEnergy_patternHomogeneous_of_sum_nonneg hγ12 hsum hlp hpos hmass⟩⟩
/-- Concrete four-fold coexistence witness at $(\gamma_{11}, \gamma_{12}) = (-3/20, 3/5)$. -/
theorem fourFold_coexistence_witness :
    (∃ δ > 0, ∀ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
      (∀ i, MemLp (u i) ∞ volume) → (∀ i x, 0 < u i x) → (∀ i, speciesMass u i = 1) →
      vecLInfNorm (u - patternHomogeneous) < δ →
      localEnergyFunctional ![1, 1] (symInteractionMatrix (-3 / 20) (3 / 5)) patternHomogeneous ≤
        localEnergyFunctional ![1, 1] (symInteractionMatrix (-3 / 20) (3 / 5)) u) ∧
    IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] (-3 / 20) (3 / 5))
      (admissibleHeights 1 ![1, 1]) ![2, 2] ∧
    Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix (-3 / 20) (3 / 5))
      (segregatedBiSpikeProfile M)) atTop atBot ∧
    Tendsto (fun M : ℝ ↦ localEnergyFunctional ![1, 1] (symInteractionMatrix (-3 / 20) (3 / 5))
      (segregatedOneSpikeProfile M)) atTop atBot := by
  have h := multiStability_classification_repaired (-3 / 20) (3 / 5)
  exact ⟨h.1.1 (by norm_num), (h.2.1 (by norm_num)).1.mpr (by norm_num),
    ((h.2.1 (by norm_num)).2 (by norm_num)).1, ((h.2.1 (by norm_num)).2 (by norm_num)).2⟩
end RepairedClassification
end Papers.arxiv_2206_07398
