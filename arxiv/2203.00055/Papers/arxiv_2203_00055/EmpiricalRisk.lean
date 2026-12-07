module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Risk-averse controller design against data injection attacks on actuators for uncertain
   control systems", arXiv:2203.00055, https://arxiv.org/abs/2203.00055, DOI:
   https://doi.org/10.23919/ACC53348.2022.9867257. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.Stochastic.ScenarioShortfall
public import PaperLib.Optimization.Stochastic.ScenarioShortfallLaw
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Analysis.Convex.Strong
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Population and Empirical CVaR, Minimizer Uniqueness, and Beta Certificates

Formalization of the population CVaR/VaR formulation, empirical scenario reformulation (Lemma 5.1
and Eq. (25)), strong-convexity uniqueness, and the exact Beta shortfall-probability
law (Theorem 5.2 and Appendix Theorem A.2) in Sribalaji C. Anand and André M. H. Teixeira,
*Risk-averse controller design against data injection attacks on actuators for uncertain control
systems* (`arXiv:2203.00055`), proved under standard Lean axioms via
`PaperLib.Optimization.Stochastic.ScenarioShortfallLaw`.

## Main declarations

* `cvarRisk`, `varLevel`, `cvarRisk_convexOn`, `var_convention_eq_quantile_compl`,
  `var_convention_levelSet_eq_of_noAtoms`, `cvarRisk_uniformOn_eq_empCVaR`
* `empTopSum`, `empCVaR`, `empTopSum_eq_sSup_subset`, `empCVaR_eq_sSup_subset`,
  `empCVaR_convexOn`, `empCVaR_convexOn_sample`, `EpigraphFeasible`, `card_epigraph_constraints`,
  `epigraphFeasible_iff_empCVaR_le`, `empCVaR_epigraph_equiv`
* `empCVaR_strongConvexOn`, `empCVaR_strongConvexOn_sample`,
  `existsUnique_min_of_strongConvexOn_finiteDimensional`, `existsUnique_empCVaR_minimizer`,
  `existsUnique_epigraph_minimizer`, `exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn`
* `probOfShortfall`, `betaConfidence`, `betaConfidence_eq_integral`,
  `betaConfidence_eq_binomial_tail`, `betaConfidence_mono_N`, `betaConfidence_anti_m`,
  `appendix_thm_A1_hasLaw_beta`, `appendix_thm_A1_prob_shortfall_le_eq_betaConfidence`,
  `appendix_thm_A1_prob_shortfall_le_eq_integral`,
  `appendix_thm_A1_prob_shortfall_le_eq_binomial_tail`,
  `theorem_5_1_strongConvex_hasLaw_beta`,
  `theorem_5_1_strongConvex_prob_shortfall_le_eq_integral`

## Source correspondence

* `3_Problem_Formulation.tex` (Definition 3.1, Eq. (12)):
  `cvarRisk`, `varLevel`, `cvarRisk_convexOn`, `var_convention_eq_quantile_compl`,
  `var_convention_levelSet_eq_of_noAtoms`.
* `4_Empirical_risk.tex` (Assumption 5.1, Lemma 5.1 / Eq. (24), Eq. (25), Definition 5.1,
  Theorem 5.2) and `6_NE.tex` line 41: `empTopSum`, `empCVaR`, `cvarRisk_uniformOn_eq_empCVaR`,
  `empTopSum_eq_sSup_subset`, `empCVaR_eq_sSup_subset`, `empCVaR_convexOn`,
  `empCVaR_convexOn_sample`, `EpigraphFeasible`, `card_epigraph_constraints`,
  `epigraphFeasible_iff_empCVaR_le`, `empCVaR_epigraph_equiv`, `probOfShortfall`,
  `betaConfidence`, `betaConfidence_eq_integral`, `betaConfidence_eq_binomial_tail`,
  `betaConfidence_mono_N`, `betaConfidence_anti_m`, `theorem_5_1_strongConvex_hasLaw_beta`,
  `theorem_5_1_strongConvex_prob_shortfall_le_eq_integral`.
* `proof.tex` lines 60–73 (Theorem A.2, conditions `(a)` and `(b)`):
  `empCVaR_strongConvexOn`, `existsUnique_min_of_strongConvexOn_finiteDimensional`,
  `existsUnique_empCVaR_minimizer`, `existsUnique_epigraph_minimizer`,
  `exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn`, `appendix_thm_A1_hasLaw_beta`,
  `appendix_thm_A1_prob_shortfall_le_eq_betaConfidence`,
  `appendix_thm_A1_prob_shortfall_le_eq_integral`,
  `appendix_thm_A1_prob_shortfall_le_eq_binomial_tail`,
  `pi_measure_all_eq_zero_of_no_point_mass`.

## Formalization Notes

See `README.md#formalization-notes` (`proof.tex` line 72): the appendix proof of condition `(b)`
for Theorem 5.2 (via Theorem A.2) assumes $\theta \ge 0$ instead of $\theta > 0$ and swaps the
existential quantifier over $K$ outside $\mathbf{P}^N$; `appendix_thm_A1_hasLaw_beta` and
`theorem_5_1_strongConvex_hasLaw_beta` retain the sharp non-tie condition
`ChanceConstrained.HasNoSimultaneousSampleTie` on `(d + 2)`-tuples.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2203_00055

/-! ### 1. Population CVaR and VaR risk measures -/

section PopulationRisk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population Conditional Value-at-Risk (`\mathrm{CVaR}`) at confidence level `α ∈ (0, 1)`. -/
noncomputable def cvarRisk (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall P α X

/-- Definitional equality for `cvarRisk`. -/
lemma cvarRisk_def (P : Measure Ω) (α : ℝ) :
    cvarRisk P α = ProbabilityTheory.rvExpectedShortfall P α := by rfl

/-- Pointwise evaluation of `cvarRisk`. -/
@[simp, grind =] lemma cvarRisk_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarRisk P α X = ProbabilityTheory.rvExpectedShortfall P α X := by rfl

/-- Population Value-at-Risk (`\mathrm{VaR}`) at confidence level `α ∈ (0, 1)`. -/
noncomputable def varLevel (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvValueAtRisk P α X

/-- Definitional equality for `varLevel`. -/
lemma varLevel_def (P : Measure Ω) (α : ℝ) :
    varLevel P α = ProbabilityTheory.rvValueAtRisk P α := by rfl

/-- Pointwise evaluation of `varLevel`. -/
@[simp, grind =] lemma varLevel_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    varLevel P α X = ProbabilityTheory.rvValueAtRisk P α X := by rfl

/-- Convexity of `K ↦ cvarRisk P α (fun ω ↦ qBar K ω)` under pointwise convexity and
`P`-integrability. -/
theorem cvarRisk_convexOn {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {qBar : E → Ω → ℝ} (hint : ∀ K : E, Integrable (fun ω ↦ qBar K ω) P)
    (hconv : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω)) :
    ConvexOn ℝ Set.univ (fun K ↦ cvarRisk P α (fun ω ↦ qBar K ω)) := by
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : (fun ω ↦ qBar (a • K₁ + b • K₂) ω) ≤
      a • (fun ω ↦ qBar K₁ ω) + b • (fun ω ↦ qBar K₂ ω) := fun ω ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (hconv ω).2 (Set.mem_univ K₁) (Set.mem_univ K₂) ha hb hab
  have hmono := ProbabilityTheory.rvExpectedShortfall_mono_ae hα (hint (a • K₁ + b • K₂))
    ((hint K₁).smul a |>.add ((hint K₂).smul b)) (ae_of_all P hpt)
  have hadd := ProbabilityTheory.rvExpectedShortfall_add_le hα
    ((hint K₁).smul a) ((hint K₂).smul b)
  have hsmul₁ := ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg hα (hint K₁) ha
  have hsmul₂ := ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg hα (hint K₂) hb
  simp only [cvarRisk_apply, smul_eq_mul] at hmono hadd hsmul₁ hsmul₂ ⊢
  exact hmono.trans (hadd.trans_eq (by rw [hsmul₁, hsmul₂]))

/-- Upper-tail infimum VaR convention vs lower-quantile Value-at-Risk:
`sInf {x | P.real {ω | X ω ≥ x} ≤ α} = ProbabilityTheory.rvValueAtRisk P (1 - α) X`. -/
theorem var_convention_eq_quantile_compl {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    sInf { x : ℝ | P.real { ω | X ω ≥ x } ≤ α } =
      ProbabilityTheory.rvValueAtRisk P (1 - α) X := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let S : Set ℝ := { x : ℝ | P.real { ω | X ω ≥ x } ≤ α }
  let T : Set ℝ := { x : ℝ | 1 - α ≤ ProbabilityTheory.cdf (P.map X) x }
  have hmemS : ∀ x : ℝ, x ∈ S ↔ 1 - α ≤ (P.map X).real (Set.Iio x) := fun x ↦ by
    have hpre : { ω | X ω ≥ x } = X ⁻¹' Set.Ici x := rfl
    have htail : P.real { ω | X ω ≥ x } = 1 - (P.map X).real (Set.Iio x) := by
      rw [hpre, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Ici,
        ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
    simp only [S, Set.mem_ofPred_eq, htail]
    constructor <;> intro h <;> linarith
  have hST : S ⊆ T := fun x hx ↦ ((hmemS x).mp hx).trans <| by
    rw [ProbabilityTheory.cdf_eq_real]
    exact measureReal_mono Set.Iio_subset_Iic_self
  have hstep : ∀ {z y : ℝ}, z ∈ T → z < y → y ∈ S := fun {z y} hz hzy ↦
    (hmemS y).mpr <| hz.trans <| by
      rw [ProbabilityTheory.cdf_eq_real]
      exact measureReal_mono (Set.Iic_subset_Iio.mpr hzy)
  have hTne : T.Nonempty := Measure.nonempty_setOf_le_cdf (P.map X) (sub_lt_self 1 hα.1)
  have hTbdd : BddBelow T := Measure.bddBelow_setOf_le_cdf (P.map X) (sub_pos.mpr hα.2)
  have hSne : S.Nonempty := let ⟨z, hz⟩ := hTne; ⟨z + 1, hstep hz (lt_add_one z)⟩
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    Measure.quantile_def]
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (csInf_le_csInf hTbdd hSne hST)
  let y := (sInf T + sInf S) / 2
  obtain ⟨z, hzT, hzy⟩ := exists_lt_of_csInf_lt hTne (by dsimp [y]; linarith : sInf T < y)
  exact (by dsimp [y]; linarith : y < sInf S).not_ge (csInf_le (hTbdd.mono hST) (hstep hzT hzy))

/-- For an atomless law `P.map X`, the upper-tail VaR level set equals the CDF level set at
`1 - α`. -/
theorem var_convention_levelSet_eq_of_noAtoms {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) [NullSingletonClass (P.map X)] (α : ℝ) :
    { x : ℝ | P.real { ω | X ω ≥ x } ≤ α } =
      { x : ℝ | 1 - α ≤ ProbabilityTheory.cdf (P.map X) x } := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  ext x
  have hpre : { ω | X ω ≥ x } = X ⁻¹' Set.Ici x := rfl
  have heq : P.real { ω | X ω ≥ x } = 1 - ProbabilityTheory.cdf (P.map X) x := by
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Ici,
      ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
      measureReal_congr (MeasureTheory.Iio_ae_eq_Iic (μ := P.map X)),
      ← ProbabilityTheory.cdf_eq_real]
  simp only [Set.mem_ofPred_eq, heq]
  constructor <;> intro h <;> linarith

end PopulationRisk

/-! ### 2. Empirical CVaR and epigraph reformulation -/

section EmpiricalCVaR

/-- Sum of the `m` largest entries of `v : Fin N → ℝ`. -/
noncomputable def empTopSum {N : ℕ} (m : ℕ) (v : Fin N → ℝ) : ℝ :=
  TauCeti.prefixSum m (TauCeti.decSort v)

/-- Definitional equality for `empTopSum`. -/
lemma empTopSum_def {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empTopSum m v = TauCeti.prefixSum m (TauCeti.decSort v) := by rfl

/-- Pointwise evaluation of `empTopSum`. -/
@[simp, grind =] lemma empTopSum_apply {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empTopSum m v = TauCeti.prefixSum m (TauCeti.decSort v) := by rfl

/-- Empirical Conditional Value-at-Risk: average of the `m` largest entries of `v : Fin N → ℝ`. -/
noncomputable def empCVaR {N : ℕ} (m : ℕ) (v : Fin N → ℝ) : ℝ :=
  (1 / (m : ℝ)) * empTopSum m v

/-- Definitional equality for `empCVaR`. -/
lemma empCVaR_def {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empCVaR m v = (1 / (m : ℝ)) * empTopSum m v := by rfl

/-- Pointwise evaluation of `empCVaR`. -/
@[simp, grind =] lemma empCVaR_apply {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empCVaR m v = (1 / (m : ℝ)) * empTopSum m v := by rfl

private lemma exists_subset_card_eq_empTopSum {N m : ℕ} (hm : m ≤ N) (v : Fin N → ℝ) :
    ∃ S : Finset (Fin N), S.card = m ∧ ∑ i ∈ S, v i = empTopSum m v := by
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < m
  have hAcard : A.card = m := by
    have hbij : A = Finset.univ.map (Fin.castLEEmb hm) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  refine ⟨A.map (Tuple.sortDesc v).toEmbedding, by rw [Finset.card_map, hAcard], ?_⟩
  rw [Finset.sum_map, empTopSum_apply, TauCeti.prefixSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

/-- `empTopSum m v` equals the supremum sum over all `m`-element subsets of `Fin N`. -/
theorem empTopSum_eq_sSup_subset {N m : ℕ} (hm : m ≤ N) (v : Fin N → ℝ) :
    empTopSum m v =
      sSup { s : ℝ | ∃ S : Finset (Fin N), S.card = m ∧ s = ∑ i ∈ S, v i } := by
  obtain ⟨S₀, hS₀card, hS₀sum⟩ := exists_subset_card_eq_empTopSum hm v
  symm
  refine IsGreatest.csSup_eq ⟨⟨S₀, hS₀card, hS₀sum.symm⟩, ?_⟩
  rintro s ⟨S, rfl, rfl⟩
  exact TauCeti.sum_le_prefixSum_decSort v S

/-- `empCVaR m v` equals the maximum `m`-element average over `Fin N` when `1 ≤ m ≤ N`. -/
theorem empCVaR_eq_sSup_subset {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (v : Fin N → ℝ) :
    empCVaR m v =
      sSup { s : ℝ | ∃ S : Finset (Fin N), S.card = m ∧ s = (1 / (m : ℝ)) * ∑ i ∈ S, v i } := by
  obtain ⟨S₀, hS₀card, hS₀sum⟩ := exists_subset_card_eq_empTopSum hmN v
  have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hm1)).le
  symm
  refine IsGreatest.csSup_eq ⟨⟨S₀, hS₀card, by rw [empCVaR_apply, hS₀sum]⟩, ?_⟩
  rintro s ⟨S, hScard, rfl⟩
  have hle := TauCeti.sum_le_prefixSum_decSort v S
  rw [hScard] at hle
  exact mul_le_mul_of_nonneg_left hle hm_nonneg

private lemma empCVaR_eq_sup'_powersetCard {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (v : Fin N → ℝ) :
    empCVaR m v =
      (Finset.univ.powersetCard m).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hmN))
        (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, v i) := by
  have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hm1)).le
  have hne : (Finset.univ.powersetCard m : Finset (Finset (Fin N))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmN)
  obtain ⟨S₀, hS₀card, hS₀sum⟩ := exists_subset_card_eq_empTopSum hmN v
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun S hS ↦ ?_)
  · rw [empCVaR_apply, ← hS₀sum]
    exact Finset.le_sup' (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, v i)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₀, hS₀card⟩)
  · have hle := TauCeti.sum_le_prefixSum_decSort v S
    rw [(Finset.mem_powersetCard.mp hS).2] at hle
    exact mul_le_mul_of_nonneg_left hle hm_nonneg

/-- Feasibility predicate for the epigraph reformulation of empirical CVaR. -/
def EpigraphFeasible {E Ω : Type*} {N : ℕ} (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (m : ℕ) (K : E) (y : ℝ) : Prop :=
  ∀ S : Finset (Fin N), S.card = m → (1 / (m : ℝ)) * ∑ i ∈ S, qBar K (δ i) ≤ y

/-- Definitional equality for `EpigraphFeasible`. -/
lemma epigraphFeasible_def {E Ω : Type*} {N : ℕ} (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (m : ℕ) (K : E) (y : ℝ) :
    EpigraphFeasible qBar δ m K y =
      (∀ S : Finset (Fin N), S.card = m → (1 / (m : ℝ)) * ∑ i ∈ S, qBar K (δ i) ≤ y) := by rfl

/-- Equivalence characterization for `EpigraphFeasible`. -/
@[simp, grind =] lemma epigraphFeasible_iff {E Ω : Type*} {N : ℕ} (qBar : E → Ω → ℝ)
    (δ : Fin N → Ω) (m : ℕ) (K : E) (y : ℝ) :
    EpigraphFeasible qBar δ m K y ↔
      ∀ S : Finset (Fin N), S.card = m → (1 / (m : ℝ)) * ∑ i ∈ S, qBar K (δ i) ≤ y := by rfl

/-- Epigraph feasibility holds at `(K, y)` iff `empCVaR m (fun i ↦ qBar K (δ i)) ≤ y`. -/
theorem epigraphFeasible_iff_empCVaR_le {E Ω : Type*} {N : ℕ} (qBar : E → Ω → ℝ)
    (δ : Fin N → Ω) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (K : E) (y : ℝ) :
    EpigraphFeasible qBar δ m K y ↔ empCVaR m (fun i ↦ qBar K (δ i)) ≤ y := by
  let v : Fin N → ℝ := fun i ↦ qBar K (δ i)
  have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hm1)).le
  refine ⟨fun h ↦ ?_, fun h S hScard ↦ ?_⟩
  · obtain ⟨S₀, hS₀card, hS₀sum⟩ := exists_subset_card_eq_empTopSum hmN v
    rw [empCVaR_apply, ← hS₀sum]; exact h S₀ hS₀card
  · have hle := TauCeti.sum_le_prefixSum_decSort v S
    rw [hScard] at hle
    exact (mul_le_mul_of_nonneg_left hle hm_nonneg).trans h

/-- Equivalence between optimal epigraph solutions `(K_star, y_star)` and empirical CVaR
minimizers `K_star` with optimal epigraph height `y_star`. -/
theorem empCVaR_epigraph_equiv {E Ω : Type*} {N : ℕ} (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (K_star : E) (y_star : ℝ) :
    (EpigraphFeasible qBar δ m K_star y_star ∧
      IsMinOn (fun p : E × ℝ ↦ p.2)
        { p : E × ℝ | EpigraphFeasible qBar δ m p.1 p.2 } (K_star, y_star)) ↔
      IsMinOn (fun K ↦ empCVaR m (fun i ↦ qBar K (δ i))) Set.univ K_star ∧
        y_star = empCVaR m (fun i ↦ qBar K_star (δ i)) := by
  let f : E → ℝ := fun K ↦ empCVaR m (fun i ↦ qBar K (δ i))
  let F : Set (E × ℝ) := { p : E × ℝ | EpigraphFeasible qBar δ m p.1 p.2 }
  have hmem : ∀ K y, (K, y) ∈ F ↔ f K ≤ y := fun K y ↦ by
    simpa [F, f] using epigraphFeasible_iff_empCVaR_le qBar δ hm1 hmN K y
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hf_le : f K_star ≤ y_star := (hmem K_star y_star).mp hfeas
    have hy_le : y_star ≤ f K_star := hmin ((hmem K_star (f K_star)).mpr le_rfl)
    have hy_eq : y_star = f K_star := le_antisymm hy_le hf_le
    refine ⟨fun K _ ↦ ?_, hy_eq⟩
    have hK : y_star ≤ f K := hmin ((hmem K (f K)).mpr le_rfl)
    change f K_star ≤ f K
    linarith
  · rintro ⟨hminK, hy_eq⟩
    refine ⟨(hmem K_star y_star).mpr hy_eq.ge, fun p hp ↦ ?_⟩
    have h1 : f K_star ≤ f p.1 := hminK (Set.mem_univ p.1)
    have h2 : f p.1 ≤ p.2 := (hmem p.1 p.2).mp hp
    change y_star ≤ p.2
    linarith

/-- **Lemma 5.1 (`4_Empirical_risk.tex`, Eq. (24))**: under Assumption 5.1 (convexity
of each sampled objective `v i`), the empirical CVaR objective `K ↦ empCVaR m (fun i ↦ v i K)`
is convex on `Set.univ` for every `m ≤ N`. -/
theorem empCVaR_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N m : ℕ} (hmN : m ≤ N) {v : Fin N → E → ℝ}
    (hv : ∀ i : Fin N, ConvexOn ℝ Set.univ (v i)) :
    ConvexOn ℝ Set.univ (fun K ↦ empCVaR m (fun i ↦ v i K)) := by
  have heq : (fun K ↦ empCVaR m (fun i ↦ v i K)) =
      fun K ↦ ChanceConstrained.empiricalCVaR m (fun i ↦ v (id i) K) := by
    funext K; simp [empCVaR_apply]
  rw [heq]
  exact ChanceConstrained.empiricalCVaR_convexOn (Xset := Set.univ) (f := fun K i ↦ v i K)
    convex_univ hv hmN id

/-- Sample-parameterized form of Lemma 5.1: under Assumption 5.1 (`∀ ω, ConvexOn ℝ Set.univ
(fun K ↦ qBar K ω)`), the empirical CVaR objective on any `N`-sample `δ` is convex in `K`. -/
theorem empCVaR_convexOn_sample {E Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    {N m : ℕ} (hmN : m ≤ N) (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (hq : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω)) :
    ConvexOn ℝ Set.univ (fun K ↦ empCVaR m (fun i ↦ qBar K (δ i))) := by
  have heq : (fun K ↦ empCVaR m (fun i ↦ qBar K (δ i))) =
      fun K ↦ ChanceConstrained.empiricalCVaR m (fun i ↦ qBar K (δ i)) := by
    funext K; simp [empCVaR_apply]
  rw [heq]
  exact ChanceConstrained.empiricalCVaR_convexOn convex_univ hq hmN δ

/-- Constraint count for Eq. (25) (`4_Empirical_risk.tex` line 25): there are
exactly `N.choose m` index subsets `S ⊆ Fin N` of cardinality `m`. -/
theorem card_epigraph_constraints (N m : ℕ) :
    ((Finset.univ : Finset (Fin N)).powersetCard m).card = N.choose m := by
  rw [Finset.card_powersetCard, Finset.card_fin]

/-- Bridge between population `cvarRisk` on the empirical uniform measure `uniformOn Set.univ`
over `Fin N` at level `1 - m / N` and `empCVaR m v` for `1 ≤ m ≤ N` (`4_Empirical_risk.tex`,
Lemma 5.1 / Eq. (24)). -/
theorem cvarRisk_uniformOn_eq_empCVaR {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (v : Fin N → ℝ) :
    cvarRisk (uniformOn (Set.univ : Set (Fin N))) (1 - (m : ℝ) / (N : ℝ)) v =
      empCVaR m v := by
  have hNpos : 0 < N := lt_of_lt_of_le hm1 hmN
  have hNe : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let P : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  let μ : Measure ℝ := P.map v
  have hv_meas : Measurable v := measurable_of_finite v
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn Set.finite_univ
    Set.univ_nonempty
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr hP_prob
  have hint_P : Integrable v P := Integrable.of_finite
  have hint_id : Integrable id μ := (integrable_map_measure aestronglyMeasurable_id
    hv_meas.aemeasurable).mpr hint_P
  have hP_int : ∀ g : Fin N → ℝ, ∫ i, g i ∂P = (N : ℝ)⁻¹ * ∑ i : Fin N, g i := fun g ↦ by
    rw [integral_fintype]
    · have hmeas_sing : ∀ i : Fin N, P.real {i} = (N : ℝ)⁻¹ := fun i ↦ by
        simp [P, Measure.real, uniformOn_univ, Fintype.card_fin]
      simp [hmeas_sing, smul_eq_mul, ← Finset.mul_sum]
    · exact Integrable.of_finite
  by_cases hm_eq : m = N
  · subst hm_eq
    have hβ0 : 1 - (m : ℝ) / (m : ℝ) = 0 := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      simp [hm0]
    rw [hβ0, cvarRisk_apply, ProbabilityTheory.rvExpectedShortfall_apply,
      ProbabilityTheory.expectedShortfall_zero]
    change ∫ y, id y ∂P.map v = empCVaR m v
    rw [integral_map hv_meas.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [hP_int v, empCVaR_apply, empTopSum_apply, TauCeti.prefixSum_def]
    have hsum_dec : ∑ j : Fin m, TauCeti.decSort v j = ∑ i : Fin m, v i := by
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
      rw [hσ]
      exact Fintype.sum_equiv σ (fun i ↦ (v ∘ σ) i) v (fun _ ↦ rfl)
    have hfilter_univ : (Finset.univ.filter fun i : Fin m ↦ i.val < m) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    rw [hfilter_univ, hsum_dec, one_div]
  · have hm_lt : m < N := lt_of_le_of_ne hmN hm_eq
    let β : ℝ := 1 - (m : ℝ) / (N : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hmN_ltR : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm_lt
    have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp [β]; rw [sub_pos, div_lt_one hN_posR]; exact hmN_ltR
      · dsimp [β]; rw [sub_lt_self_iff]; exact div_pos hm_pos hN_posR
    have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hint_id hβ_mem
    have hru_eq : ∀ t : ℝ, ProbabilityTheory.rockafellarUryasevObj μ β t =
        t + (1 / (m : ℝ)) * ∑ i : Fin N, max (v i - t) 0 := fun t ↦ by
      rw [ProbabilityTheory.rockafellarUryasevObj_apply]
      have hint_max : ∫ x, max (x - t) 0 ∂μ =
          (N : ℝ)⁻¹ * ∑ i : Fin N, max (v i - t) 0 := by
        rw [integral_map hv_meas.aemeasurable
          (by fun_prop : Continuous (fun x : ℝ ↦ max (x - t) 0)).aestronglyMeasurable]
        exact hP_int (fun i ↦ max (v i - t) 0)
      rw [hint_max]
      have h1β : (1 - β)⁻¹ = (N : ℝ) / (m : ℝ) := by
        dsimp [β]; field_simp [hm_pos.ne', hN_posR.ne']; ring
      rw [h1β]
      have hNne : (N : ℝ) ≠ 0 := hN_posR.ne'
      field_simp [hNne]
    have hle : ∀ t : ℝ, empCVaR m v ≤ ProbabilityTheory.rockafellarUryasevObj μ β t := fun t ↦ by
      rw [hru_eq t]
      obtain ⟨S, hScard, hSsum⟩ := exists_subset_card_eq_empTopSum hmN v
      rw [empCVaR_apply, ← hSsum]
      have h1 : (1 / (m : ℝ)) * ∑ i ∈ S, v i = t + (1 / (m : ℝ)) * ∑ i ∈ S, (v i - t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul, mul_sub]
        have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hmne]
        ring
      have h2 : ∑ i ∈ S, (v i - t) ≤ ∑ i ∈ S, max (v i - t) 0 :=
        Finset.sum_le_sum fun i _ ↦ le_max_left _ _
      have h3 : ∑ i ∈ S, max (v i - t) 0 ≤ ∑ i : Fin N, max (v i - t) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ le_max_right _ _
      rw [h1]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)) t
    let t₀ : ℝ := TauCeti.decSort v ⟨m - 1, by omega⟩
    have hatt : ProbabilityTheory.rockafellarUryasevObj μ β t₀ = empCVaR m v := by
      rw [hru_eq t₀]
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
      have hsum_perm : ∑ i : Fin N, max (v i - t₀) 0 =
          ∑ j : Fin N, max (TauCeti.decSort v j - t₀) 0 := by
        rw [hσ]
        exact (Fintype.sum_equiv σ (fun i ↦ max ((v ∘ σ) i - t₀) 0)
          (fun i ↦ max (v i - t₀) 0) (fun _ ↦ rfl)).symm
      rw [hsum_perm]
      let S₀ : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < m
      have hS₀_card : S₀.card = m := by
        have h := Finset.card_bij (s := (Finset.univ : Finset (Fin m))) (t := S₀)
          (fun i _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun _ _ _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
          (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        simpa [Finset.card_univ, Fintype.card_fin] using h.symm
      have hsplit : ∑ j : Fin N, max (TauCeti.decSort v j - t₀) 0 =
          ∑ j ∈ S₀, (TauCeti.decSort v j - t₀) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
          (fun j : Fin N ↦ j.val < m)]
        have hhead : ∑ j ∈ S₀, max (TauCeti.decSort v j - t₀) 0 =
            ∑ j ∈ S₀, (TauCeti.decSort v j - t₀) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j.val < m := (Finset.mem_filter.mp hj).2
          have hj_le : j ≤ ⟨m - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
          exact max_eq_left (sub_nonneg.mpr (TauCeti.decSort_antitone v hj_le))
        have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < m),
            max (TauCeti.decSort v j - t₀) 0 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_ge : m ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
          have hle_idx : (⟨m - 1, by omega⟩ : Fin N) ≤ j := Fin.mk_le_mk.mpr (by omega)
          exact max_eq_right (sub_nonpos.mpr (TauCeti.decSort_antitone v hle_idx))
        change (∑ j ∈ S₀, max (TauCeti.decSort v j - t₀) 0) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < m),
              max (TauCeti.decSort v j - t₀) 0 =
          ∑ j ∈ S₀, (TauCeti.decSort v j - t₀)
        rw [hhead, htail, add_zero]
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, hS₀_card, nsmul_eq_mul,
        ← TauCeti.prefixSum_def, ← empTopSum_apply]
      have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
      rw [empCVaR_apply]
      field_simp [hmne]
      ring
    rw [cvarRisk_apply, ProbabilityTheory.rvExpectedShortfall_apply]
    obtain ⟨t, ht⟩ := hleast.1
    exact le_antisymm (hleast.2 ⟨t₀, hatt⟩) ((hle t).trans_eq ht)

/-- Exact specialization of `cvarRisk_uniformOn_eq_empCVaR` at `m = ⌈N * (1 - α)⌉` when
`N * (1 - α)` is a positive integer `≤ N` (`4_Empirical_risk.tex`, Lemma 5.1). -/
theorem cvarRisk_uniformOn_eq_empCVaR_of_ceil {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hm_int : (N : ℝ) * (1 - α) = (Nat.ceil ((N : ℝ) * (1 - α)) : ℝ))
    (hm1 : 1 ≤ Nat.ceil ((N : ℝ) * (1 - α)))
    (hmN : Nat.ceil ((N : ℝ) * (1 - α)) ≤ N) (v : Fin N → ℝ) :
    cvarRisk (uniformOn (Set.univ : Set (Fin N))) α v =
      empCVaR (Nat.ceil ((N : ℝ) * (1 - α))) v := by
  have hα : α = 1 - (Nat.ceil ((N : ℝ) * (1 - α)) : ℝ) / (N : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNne]
    linarith
  conv_lhs => rw [hα]
  exact cvarRisk_uniformOn_eq_empCVaR hm1 hmN v

end EmpiricalCVaR

/-! ### 3. Strong convexity and uniqueness of the empirical minimizer -/

section StrongConvexityUniqueness

private lemma strongConvexOn_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {σ c : ℝ} {f : E → ℝ} (hf : StrongConvexOn s σ f) (hc : 0 ≤ c) :
    StrongConvexOn s (c * σ) (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
  simp only [smul_eq_mul] at h ⊢; linarith

private lemma strongConvexOn_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (S : Finset ι) {σ : ι → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ S, StrongConvexOn s (σ i) (f i)) :
    StrongConvexOn s (∑ i ∈ S, σ i) (fun x ↦ ∑ i ∈ S, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    ∑ i ∈ S, f i (a • x + b • y)
        ≤ ∑ i ∈ S, (a * f i x + b * f i y - a * b * (σ i / 2 * ‖x - y‖ ^ 2)) :=
      Finset.sum_le_sum fun i hi ↦ by
        simpa only [smul_eq_mul] using (hf i hi).2 hx hy ha hb hab
    _ = a • (∑ i ∈ S, f i x) + b • (∑ i ∈ S, f i y) -
          a * b * ((∑ i ∈ S, σ i) / 2 * ‖x - y‖ ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_eq_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_div]

private lemma strongConvexOn_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {σ : ℝ} {f g : E → ℝ} (hf : StrongConvexOn s σ f) (hg : StrongConvexOn s σ g) :
    StrongConvexOn s σ (fun x ↦ max (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf2 := hf.2 hx hy ha hb hab
  have hg2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hf2 hg2 ⊢
  exact max_le (hf2.trans (by gcongr <;> exact le_max_left _ _))
    (hg2.trans (by gcongr <;> exact le_max_right _ _))

private lemma strongConvexOn_finset_sup' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {σ : ℝ} {𝒯 : Finset ι} (h𝒯 : 𝒯.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ S ∈ 𝒯, StrongConvexOn s σ (f S)) :
    StrongConvexOn s σ (fun x ↦ 𝒯.sup' h𝒯 (fun S ↦ f S x)) := by
  classical
  have haux : StrongConvexOn s σ (𝒯.sup' h𝒯 f) := by
    induction h𝒯 using Finset.Nonempty.cons_induction with
    | singleton S => simpa using hf S (Finset.mem_singleton_self S)
    | cons S 𝒯' _ hne ih =>
      rw [Finset.sup'_cons hne f]
      exact strongConvexOn_sup (hf S (Finset.mem_cons_self S 𝒯'))
        (ih fun T hT ↦ hf T (Finset.mem_cons_of_mem hT))
  have hfun : (fun x ↦ 𝒯.sup' h𝒯 fun S ↦ f S x) = 𝒯.sup' h𝒯 f :=
    funext fun x ↦ (Finset.sup'_apply h𝒯 f x).symm
  rwa [hfun]

/-- Empirical CVaR preserves `σ`-strong convexity on `Set.univ` for `1 ≤ m ≤ N`. -/
theorem empCVaR_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) {σ : ℝ} {v : Fin N → E → ℝ}
    (hv : ∀ i : Fin N, StrongConvexOn Set.univ σ (v i)) :
    StrongConvexOn Set.univ σ (fun K ↦ empCVaR m (fun i ↦ v i K)) := by
  let 𝒯 : Finset (Finset (Fin N)) := Finset.univ.powersetCard m
  have h𝒯 : 𝒯.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hmN)
  have heq : (fun K ↦ empCVaR m (fun i ↦ v i K)) =
      fun K ↦ 𝒯.sup' h𝒯 (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, v i K) :=
    funext fun K ↦ empCVaR_eq_sup'_powersetCard hm1 hmN (fun i ↦ v i K)
  rw [heq]
  refine strongConvexOn_finset_sup' h𝒯 fun S hS ↦ ?_
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsmul := strongConvexOn_const_mul (strongConvexOn_sum convex_univ S (fun i _ ↦ hv i))
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hmod : (1 / (m : ℝ)) * ∑ _i ∈ S, σ = σ := by
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul, one_div, ← mul_assoc,
      inv_mul_cancel₀ hm_ne, one_mul]
  rwa [hmod] at hsmul

/-- Sample-parameterized form of `empCVaR_strongConvexOn` for `qBar : E → Ω → ℝ`. -/
theorem empCVaR_strongConvexOn_sample {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) {σ : ℝ} (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (hq : ∀ i : Fin N, StrongConvexOn Set.univ σ (fun K ↦ qBar K (δ i))) :
    StrongConvexOn Set.univ σ (fun K ↦ empCVaR m (fun i ↦ qBar K (δ i))) :=
  empCVaR_strongConvexOn hm1 hmN hq

/-- Every `σ`-strongly convex function (`0 < σ`) on a finite-dimensional real normed space
attains a unique global minimizer on `Set.univ`. -/
theorem existsUnique_min_of_strongConvexOn_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ} (hf : StrongConvexOn Set.univ σ f) :
    ∃! x : E, IsMinOn f Set.univ x := by
  have hf_cont : Continuous f :=
    (hf.convexOn (fun r ↦ mul_nonneg (div_nonneg hσ.le (by norm_num))
      (sq_nonneg r))).locallyLipschitz.continuous
  obtain ⟨u₀, _, hu₀⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hf_cont.continuousOn
  have hm₁_le₀ : f u₀ ≤ f 0 := hu₀ (Metric.mem_closedBall_self zero_le_one)
  let R : ℝ := 2 + 2 * (f 0 - f u₀) / σ
  have hR_ge : 2 ≤ R := le_add_of_nonneg_right (div_nonneg (by linarith) hσ.le)
  have hR_nonneg : 0 ≤ R := by linarith
  have hcoercive : ∀ x : E, x ∉ Metric.closedBall (0 : E) R → f 0 < f x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    let r : ℝ := ‖x‖
    have hr1 : 1 < r := lt_of_le_of_lt (by linarith : (1 : ℝ) ≤ R) hx
    have hr0 : 0 < r := by linarith
    let t : ℝ := 1 / r
    have ht0 : 0 < t := by positivity
    have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hr0).mpr hr1.le)
    have hu_mem : t • x + (1 - t) • (0 : E) ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [smul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      dsimp only [t]; rw [one_div, inv_mul_cancel₀ hr0.ne']
    have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ 0) ht0.le hs0 (add_sub_cancel t 1)
    simp only [sub_zero, smul_eq_mul] at hconv
    have h1 : r * t = 1 := by dsimp only [t]; field_simp [hr0.ne']
    have h2 : r * (1 - t) = r - 1 := by dsimp only [t]; field_simp [hr0.ne']
    have h3 : r * (t * (1 - t) * (σ / 2 * r ^ 2)) = σ / 2 * r * (r - 1) := by
      dsimp only [t]; field_simp [hr0.ne']
    have hmul' : r * f u₀ ≤ f x + (r - 1) * f 0 - σ / 2 * r * (r - 1) :=
      (mul_le_mul_of_nonneg_left (hu₀ hu_mem) hr0.le).trans <|
        (mul_le_mul_of_nonneg_left hconv hr0.le).trans_eq <| by
          rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, h1, h2, one_mul, h3]
    have hlt : 2 * (f 0 - f u₀) / σ < r - 1 := by dsimp [R] at hx; linarith
    have hsig : f 0 - f u₀ < σ / 2 * (r - 1) := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < σ / 2)
      have hcancel : σ / 2 * (2 * (f 0 - f u₀) / σ) = f 0 - f u₀ := by field_simp [hσ.ne']
      linarith
    have hdiff : 0 < r * (σ / 2 * (r - 1) - (f 0 - f u₀)) := mul_pos hr0 (sub_pos.mpr hsig)
    linarith
  obtain ⟨x_star, _, hx_star⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ hf_cont.continuousOn
  have hglobal : ∀ z : E, f x_star ≤ f z := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : E) R
    · exact hx_star hz
    · exact (hx_star (Metric.mem_closedBall_self hR_nonneg)).trans (hcoercive z hz).le
  refine ⟨x_star, fun x _ ↦ hglobal x, fun y hy ↦ ?_⟩
  by_contra hne
  have hmid := (hf.strictConvexOn hσ).2 (Set.mem_univ y) (Set.mem_univ x_star) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : f y = f x_star := le_antisymm (hy (Set.mem_univ x_star)) (hglobal y)
  have hmin_mid := hglobal ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x_star)
  simp only [smul_eq_mul] at hmid; linarith

/-- Uniqueness of the empirical CVaR minimizer `K_N^*` under `σ`-strong convexity (`0 < σ`). -/
theorem existsUnique_empCVaR_minimizer {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (hq : ∀ i : Fin N, StrongConvexOn Set.univ σ (fun K ↦ qBar K (δ i))) :
    ∃! K_star : E, IsMinOn (fun K ↦ empCVaR m (fun i ↦ qBar K (δ i))) Set.univ K_star :=
  existsUnique_min_of_strongConvexOn_finiteDimensional hσ
    (empCVaR_strongConvexOn_sample hm1 hmN qBar δ hq)

/-- Uniqueness of the optimal solution `(K_N^*, y_N^*)` to the empirical CVaR epigraph program. -/
theorem existsUnique_epigraph_minimizer {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (hq : ∀ i : Fin N, StrongConvexOn Set.univ σ (fun K ↦ qBar K (δ i))) :
    ∃! p : E × ℝ, EpigraphFeasible qBar δ m p.1 p.2 ∧
      IsMinOn (fun q : E × ℝ ↦ q.2)
        { q : E × ℝ | EpigraphFeasible qBar δ m q.1 q.2 } p := by
  obtain ⟨K_star, hK_min, hK_uniq⟩ := existsUnique_empCVaR_minimizer hm1 hmN hσ qBar δ hq
  refine ⟨(K_star, empCVaR m (fun i ↦ qBar K_star (δ i))),
    (empCVaR_epigraph_equiv qBar δ hm1 hmN K_star _).mpr ⟨hK_min, rfl⟩, ?_⟩
  rintro ⟨K, y⟩ hKy
  obtain ⟨hminK, hy⟩ := (empCVaR_epigraph_equiv qBar δ hm1 hmN K y).mp hKy
  obtain rfl := hK_uniq K hminK
  exact Prod.ext rfl hy

/-- Under `σ`-strong convexity (`0 < σ`), the unique empirical CVaR minimizer satisfies
`ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m δ`, discharging condition `(a)`
of Appendix Theorem A.2 for every sample size `N ≥ m`. -/
theorem exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (qBar : E → Ω → ℝ) (δ : Fin N → Ω)
    (hq : ∀ i : Fin N, StrongConvexOn Set.univ σ (fun K ↦ qBar K (δ i))) :
    ∃ K_star : E, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m δ K_star := by
  obtain ⟨K_star, hK_min, hK_uniq⟩ := existsUnique_empCVaR_minimizer hm1 hmN hσ qBar δ hq
  refine ⟨K_star, ChanceConstrained.isEmpiricalCVaRUniqueMinimizer_iff.mpr
    ⟨Set.mem_univ K_star, fun y _ hy ↦ ?_⟩⟩
  have hle : empCVaR m (fun i ↦ qBar K_star (δ i)) ≤ empCVaR m (fun i ↦ qBar y (δ i)) :=
    hK_min (Set.mem_univ y)
  have hlt : empCVaR m (fun i ↦ qBar K_star (δ i)) < empCVaR m (fun i ↦ qBar y (δ i)) :=
    lt_of_le_of_ne hle fun heq ↦ hy (hK_uniq y fun z hz ↦ heq.ge.trans (hK_min hz))
  simpa [empCVaR_apply] using hlt

end StrongConvexityUniqueness

/-! ### 4. Probability of Shortfall and Beta confidence identities -/

section ProbabilityOfShortfallAndBeta

/-- Out-of-sample Probability of Shortfall (`\mathrm{PS}`) against the `(m + d)`-th largest
sampled value `TauCeti.decSort (fun i ↦ qBar K (δ i)) ⟨m + d - 1, _⟩`. -/
noncomputable def probOfShortfall {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (qBar : E → Ω → ℝ) {N : ℕ} (m d : ℕ) (hmd : 1 ≤ m + d) (hN : m + d ≤ N)
    (δ : Fin N → Ω) (K : E) : ℝ :=
  P.real { ω | TauCeti.decSort (fun i ↦ qBar K (δ i)) ⟨m + d - 1, by omega⟩ ≤ qBar K ω }

/-- Definitional equality for `probOfShortfall`. -/
lemma probOfShortfall_def {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (qBar : E → Ω → ℝ) {N : ℕ} (m d : ℕ) (hmd : 1 ≤ m + d) (hN : m + d ≤ N)
    (δ : Fin N → Ω) (K : E) :
    probOfShortfall P qBar m d hmd hN δ K = P.real { ω |
      TauCeti.decSort (fun i ↦ qBar K (δ i)) ⟨m + d - 1, by omega⟩ ≤ qBar K ω } := by rfl

/-- Pointwise evaluation of `probOfShortfall`. -/
@[simp, grind =] lemma probOfShortfall_apply {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (qBar : E → Ω → ℝ) {N : ℕ} (m d : ℕ) (hmd : 1 ≤ m + d) (hN : m + d ≤ N)
    (δ : Fin N → Ω) (K : E) :
    probOfShortfall P qBar m d hmd hN δ K = P.real { ω |
      TauCeti.decSort (fun i ↦ qBar K (δ i)) ⟨m + d - 1, by omega⟩ ≤ qBar K ω } := by rfl

/-- `probOfShortfall` is nonnegative. -/
theorem probOfShortfall_nonneg {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (qBar : E → Ω → ℝ) {N : ℕ} (m d : ℕ) (hmd : 1 ≤ m + d) (hN : m + d ≤ N)
    (δ : Fin N → Ω) (K : E) :
    0 ≤ probOfShortfall P qBar m d hmd hN δ K :=
  measureReal_nonneg

/-- `probOfShortfall` is at most `1` for a probability measure `P`. -/
theorem probOfShortfall_le_one {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (qBar : E → Ω → ℝ) {N : ℕ} (m d : ℕ) (hmd : 1 ≤ m + d)
    (hN : m + d ≤ N) (δ : Fin N → Ω) (K : E) :
    probOfShortfall P qBar m d hmd hN δ K ≤ 1 :=
  measureReal_le_one

/-- Beta distribution confidence function `I_ε(m + d, N + 1 - m - d)`. -/
noncomputable def betaConfidence (N m d : ℕ) (ε : ℝ) : ℝ :=
  ProbabilityTheory.cdf
    (ProbabilityTheory.betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ)) ε

/-- Definitional equality for `betaConfidence`. -/
lemma betaConfidence_def (N m d : ℕ) :
    betaConfidence N m d = fun ε ↦ ProbabilityTheory.cdf
      (ProbabilityTheory.betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ)) ε := by rfl

/-- Pointwise evaluation of `betaConfidence`. -/
@[simp, grind =] lemma betaConfidence_apply (N m d : ℕ) (ε : ℝ) :
    betaConfidence N m d ε = ProbabilityTheory.cdf
      (ProbabilityTheory.betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ)) ε := by rfl

/-- Closed-form Beta integral identity for the shortfall confidence level on `[0, 1]`. -/
theorem betaConfidence_eq_integral {N m d : ℕ} (hmd : 1 ≤ m + d) (hN : m + d ≤ N)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    betaConfidence N m d ε = ∫ p in (0 : ℝ)..ε,
      (Real.Gamma ((N + 1 : ℕ) : ℝ) /
        (Real.Gamma ((m + d : ℕ) : ℝ) * Real.Gamma ((N + 1 - m - d : ℕ) : ℝ))) *
        p ^ (m + d - 1) * (1 - p) ^ (N - m - d) := by
  let a : ℝ := ((m + d : ℕ) : ℝ)
  let b : ℝ := ((N + 1 - m - d : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hb : 0 < b := Nat.cast_pos.mpr (by omega)
  have hab : a + b = ((N + 1 : ℕ) : ℝ) := by dsimp [a, b]; norm_cast; omega
  have ha_sub : a - 1 = ((m + d - 1 : ℕ) : ℝ) := by
    have hnat : (m + d - 1 : ℕ) + 1 = m + d := by omega
    have hreal : ((m + d - 1 : ℕ) : ℝ) + 1 = a := by dsimp [a]; exact_mod_cast hnat
    linarith
  have hb_sub : b - 1 = ((N - m - d : ℕ) : ℝ) := by
    have hnat : (N - m - d : ℕ) + 1 = N + 1 - m - d := by omega
    have hreal : ((N - m - d : ℕ) : ℝ) + 1 = b := by dsimp [b]; exact_mod_cast hnat
    linarith
  rw [betaConfidence_apply, TauCeti.Probability.cdf_betaMeasure_eq ha hb ε,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hε0, hε1⟩,
    ProbabilityTheory.beta, hab, div_div_eq_mul_div, mul_comm _ (Real.Gamma _),
    mul_div_right_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  rw [ha_sub, hb_sub, Real.rpow_natCast, Real.rpow_natCast, mul_assoc]

/-- Binomial upper-tail sum identity for the Beta confidence function. -/
theorem betaConfidence_eq_binomial_tail {N m d : ℕ} (hN : m + d ≤ N) (ε : unitInterval) :
    betaConfidence N m d ε =
      ∑ k ∈ Finset.Icc (m + d) N,
        (N.choose k : ℝ) * (ε : ℝ) ^ k * (1 - (ε : ℝ)) ^ (N - k) := by
  have hb_nat : N + 1 - m - d = N - (m + d) + 1 := by omega
  have hb_cast : ((N + 1 - m - d : ℕ) : ℝ) = (N : ℝ) - ((m + d : ℕ) : ℝ) + 1 := by
    rw [hb_nat, Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  have hb : (0 : ℝ) < ((N + 1 - m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos (m + d) with h0 | hpos
  · rw [betaConfidence_apply, h0, Nat.cast_zero, TauCeti.Probability.betaMeasure_zero_left,
      ProbabilityTheory.cdf_zero, ite_eq_left (unitInterval.nonneg ε),
      TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (m := 0) (n := N) ε,
      Nat.cast_zero, TauCeti.regularizedIncompleteBeta_zero_left
        (by rw [sub_zero]; positivity) (unitInterval.nonneg ε)]
  · have ha : (0 : ℝ) < ((m + d : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    rw [betaConfidence_apply, TauCeti.Probability.cdf_betaMeasure_eq ha hb ε, hb_cast,
      TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
        (m := m + d) (n := N) ε]

/-- Increasing the sample count `N` increases (non-strictly) the Beta confidence level. -/
theorem betaConfidence_mono_N {N m d : ℕ} (hmd : 0 < m + d) (hN : m + d ≤ N)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    betaConfidence N m d ε ≤ betaConfidence (N + 1) m d ε := by
  let a : ℝ := ((m + d : ℕ) : ℝ)
  let b : ℝ := ((N + 1 - m - d : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hmd
  have hb : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1 : ((N + 1 + 1 - m - d : ℕ) : ℝ) = b + 1 := by
    have hnat : N + 1 + 1 - m - d = N + 1 - m - d + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
  rw [betaConfidence_apply, betaConfidence_apply,
    TauCeti.Probability.cdf_betaMeasure_eq ha hb ε, hb1,
    TauCeti.Probability.cdf_betaMeasure_eq ha (by positivity) ε,
    TauCeti.regularizedIncompleteBeta_add_one_right ha hb hε0 hε1]
  exact le_add_of_nonneg_right <|
    div_nonneg (mul_nonneg (Real.rpow_nonneg hε0 _) (Real.rpow_nonneg (sub_nonneg.mpr hε1) _))
      (mul_nonneg hb.le (ProbabilityTheory.beta_pos ha hb).le)

/-- Decreasing the empirical tail count `m` increases (non-strictly) the Beta confidence level. -/
theorem betaConfidence_anti_m {N m d : ℕ} (hN : m + 1 + d ≤ N)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    betaConfidence N (m + 1) d ε ≤ betaConfidence N m d ε := by
  let p : unitInterval := ⟨ε, hε0, hε1⟩
  rw [betaConfidence_eq_binomial_tail hN p,
    betaConfidence_eq_binomial_tail (by omega : m + d ≤ N) p]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
    fun k _ _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0 _))
    (pow_nonneg (sub_nonneg.mpr hε1) _)

/-- Under i.i.d. draws from a `σ`-finite measure `P` where `qBar K ·` has no atom at `l`, the
product measure that all `N ≥ 1` samples equal `l` is `0` (Appendix proof of Theorem 5.2, `(b)`). -/
theorem pi_measure_all_eq_zero_of_no_point_mass {E Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (qBar : E → Ω → ℝ) {N : ℕ} (hN : 0 < N)
    (K : E) (l : ℝ) (h0 : P { x | qBar K x = l } = 0) :
    Measure.pi (fun _ : Fin N ↦ P) { ω | ∀ i : Fin N, qBar K (ω i) = l } = 0 := by
  have hset : { ω : Fin N → Ω | ∀ i : Fin N, qBar K (ω i) = l } =
      Set.univ.pi (fun _ : Fin N ↦ { x | qBar K x = l }) := by
    ext ω
    simp
  rw [hset, Measure.pi_pi]
  simp [h0, hN.ne']

/-- **Appendix Theorem A.2 (`proof.tex` lines 63–65)**: under convexity,
continuity, measurability, atomlessness, `(a)` almost-sure unique existence of the empirical CVaR
minimizer for every sample size `k ≥ m`, and `(b)` the Ramponi–Campi non-tie condition
`HasNoSimultaneousSampleTie P Set.univ qBar d` on `(d + 2)`-tuples, the out-of-sample
Probability of Shortfall `probOfShortfall` at the unique optimal empirical controller `K_N^*`
has exact law `Beta(m + d, N + 1 - m - d)`. -/
theorem appendix_thm_A1_hasLaw_beta {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {qBar : E → Ω → ℝ}
    (hq_convex : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω))
    (hq_cont : ∀ ω : Ω, Continuous (fun K ↦ qBar K ω))
    (hq_meas : ∀ K : E, Measurable (qBar K))
    (hq_noAtoms : ∀ K : E, NullSingletonClass (P.map (qBar K)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m D' K_star)
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar d) :
    HasLaw
      (fun D : Fin N → Ω ↦
        probOfShortfall P qBar m d (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ))
      (Measure.pi fun _ : Fin N ↦ P) := by
  have heq : (fun D : Fin N → Ω ↦
      probOfShortfall P qBar m d (by omega) hN D
        (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D)) =
      fun D : Fin N → Ω ↦
        ChanceConstrained.shortfallProb P qBar ⟨m + d - 1, by omega⟩ D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) := by
    funext D; simp [probOfShortfall_apply]
  rw [heq]
  exact PaperLib.ChanceConstrained.ramponi_campi_shortfallProb_hasLaw_beta P convex_univ
    isClosed_univ hq_convex (fun ω ↦ (hq_cont ω).continuousOn) (fun K _ ↦ hq_meas K)
    (fun K _ ↦ hq_noAtoms K) hm1 hN huniq htie

/-- CDF form of Appendix Theorem A.2: for every `ε : ℝ`, `P^N { PS(K_N^*) ≤ ε } =
betaConfidence N m d ε`. -/
theorem appendix_thm_A1_prob_shortfall_le_eq_betaConfidence {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {qBar : E → Ω → ℝ}
    (hq_convex : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω))
    (hq_cont : ∀ ω : Ω, Continuous (fun K ↦ qBar K ω))
    (hq_meas : ∀ K : E, Measurable (qBar K))
    (hq_noAtoms : ∀ K : E, NullSingletonClass (P.map (qBar K)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m D' K_star)
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar d)
    (ε : ℝ) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m d (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } =
      betaConfidence N m d ε := by
  have hset : { D : Fin N → Ω |
      probOfShortfall P qBar m d (by omega) hN D
        (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } =
      { D : Fin N → Ω |
        ChanceConstrained.shortfallProb P qBar ⟨m + d - 1, by omega⟩ D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } := by
    ext D; simp [probOfShortfall_apply]
  rw [hset, betaConfidence_apply]
  exact PaperLib.ChanceConstrained.ramponi_campi_prob_shortfallProb_le_eq_cdf P convex_univ
    isClosed_univ hq_convex (fun ω ↦ (hq_cont ω).continuousOn) (fun K _ ↦ hq_meas K)
    (fun K _ ↦ hq_noAtoms K) hm1 hN huniq htie ε

/-- Euler Gamma integral form of Appendix Theorem A.2 for `ε ∈ [0, 1]`. -/
theorem appendix_thm_A1_prob_shortfall_le_eq_integral {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {qBar : E → Ω → ℝ}
    (hq_convex : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω))
    (hq_cont : ∀ ω : Ω, Continuous (fun K ↦ qBar K ω))
    (hq_meas : ∀ K : E, Measurable (qBar K))
    (hq_noAtoms : ∀ K : E, NullSingletonClass (P.map (qBar K)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m D' K_star)
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m d (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } =
      ∫ p in (0 : ℝ)..ε,
        (Real.Gamma ((N + 1 : ℕ) : ℝ) /
          (Real.Gamma ((m + d : ℕ) : ℝ) * Real.Gamma ((N + 1 - m - d : ℕ) : ℝ))) *
          p ^ (m + d - 1) * (1 - p) ^ (N - m - d) := by
  have hset : { D : Fin N → Ω |
      probOfShortfall P qBar m d (by omega) hN D
        (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } =
      { D : Fin N → Ω |
        ChanceConstrained.shortfallProb P qBar ⟨m + d - 1, by omega⟩ D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } := by
    ext D; simp [probOfShortfall_apply]
  rw [hset]
  exact PaperLib.ChanceConstrained.ramponi_campi_prob_shortfallProb_le_eq_integral P convex_univ
    isClosed_univ hq_convex (fun ω ↦ (hq_cont ω).continuousOn) (fun K _ ↦ hq_meas K)
    (fun K _ ↦ hq_noAtoms K) hm1 hN huniq htie hε0 hε1

/-- Binomial upper-tail sum form of Appendix Theorem A.2 for `ε : unitInterval`. -/
theorem appendix_thm_A1_prob_shortfall_le_eq_binomial_tail {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {qBar : E → Ω → ℝ}
    (hq_convex : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω))
    (hq_cont : ∀ ω : Ω, Continuous (fun K ↦ qBar K ω))
    (hq_meas : ∀ K : E, Measurable (qBar K))
    (hq_noAtoms : ∀ K : E, NullSingletonClass (P.map (qBar K)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m D' K_star)
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar d)
    (ε : unitInterval) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m d (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (ε : ℝ) } =
      ∑ k ∈ Finset.Icc (m + d) N,
        (N.choose k : ℝ) * (ε : ℝ) ^ k * (1 - (ε : ℝ)) ^ (N - k) := by
  have hset : { D : Fin N → Ω |
      probOfShortfall P qBar m d (by omega) hN D
        (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (ε : ℝ) } =
      { D : Fin N → Ω |
        ChanceConstrained.shortfallProb P qBar ⟨m + d - 1, by omega⟩ D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ (ε : ℝ) } := by
    ext D; simp [probOfShortfall_apply]
  rw [hset]
  exact PaperLib.ChanceConstrained.ramponi_campi_prob_shortfallProb_le_eq_binomial_tail P
    convex_univ isClosed_univ hq_convex (fun ω ↦ (hq_cont ω).continuousOn)
    (fun K _ ↦ hq_meas K) (fun K _ ↦ hq_noAtoms K) hm1 hN huniq htie ε

/-- **Theorem 5.2 (`4_Empirical_risk.tex` line 35, strong-convexity form)**: when `qBar · ω` is
`σ`-strongly convex (`0 < σ`) for every `ω`, convexity, continuity, and condition `(a)` (unique
empirical CVaR minimizer existence) hold automatically, so `probOfShortfall` at `K_N^*` has exact
`Beta(m + d, N + 1 - m - d)` law. -/
theorem theorem_5_1_strongConvex_hasLaw_beta {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) {qBar : E → Ω → ℝ}
    (hq_strong : ∀ ω : Ω, StrongConvexOn Set.univ σ (fun K ↦ qBar K ω))
    (hq_meas : ∀ K : E, Measurable (qBar K))
    (hq_noAtoms : ∀ K : E, NullSingletonClass (P.map (qBar K)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar d) :
    HasLaw
      (fun D : Fin N → Ω ↦
        probOfShortfall P qBar m d (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (betaMeasure ((m + d : ℕ) : ℝ) ((N + 1 - m - d : ℕ) : ℝ))
      (Measure.pi fun _ : Fin N ↦ P) := by
  have hq_conv : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω) := fun ω ↦
    (hq_strong ω).convexOn (fun r ↦ mul_nonneg (div_nonneg hσ.le zero_le_two) (sq_nonneg r))
  have hq_cont : ∀ ω : Ω, Continuous (fun K ↦ qBar K ω) := fun ω ↦
    (hq_conv ω).locallyLipschitz.continuous
  have huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m D' K_star :=
    fun k hk ↦ ae_of_all _ fun D' ↦
      exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn hm1 hk hσ qBar D'
        (fun i ↦ hq_strong (D' i))
  exact appendix_thm_A1_hasLaw_beta P hq_conv hq_cont hq_meas hq_noAtoms hm1 hN huniq htie

/-- **Theorem 5.2 (`4_Empirical_risk.tex` lines 35–41, integral form for strongly convex
objectives)**: for `ε ∈ [0, 1]`, `P^N { PS(K_N^*) ≤ ε }` equals the Euler Gamma integral of
`Beta(m + d, N + 1 - m - d)`. -/
theorem theorem_5_1_strongConvex_prob_shortfall_le_eq_integral {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) {qBar : E → Ω → ℝ}
    (hq_strong : ∀ ω : Ω, StrongConvexOn Set.univ σ (fun K ↦ qBar K ω))
    (hq_meas : ∀ K : E, Measurable (qBar K))
    (hq_noAtoms : ∀ K : E, NullSingletonClass (P.map (qBar K)))
    {N m d : ℕ} (hm1 : 1 ≤ m) (hN : m + d ≤ N)
    (htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      { D : Fin N → Ω |
        probOfShortfall P qBar m d (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D) ≤ ε } =
      ∫ p in (0 : ℝ)..ε,
        (Real.Gamma ((N + 1 : ℕ) : ℝ) /
          (Real.Gamma ((m + d : ℕ) : ℝ) * Real.Gamma ((N + 1 - m - d : ℕ) : ℝ))) *
          p ^ (m + d - 1) * (1 - p) ^ (N - m - d) := by
  have hq_conv : ∀ ω : Ω, ConvexOn ℝ Set.univ (fun K ↦ qBar K ω) := fun ω ↦
    (hq_strong ω).convexOn (fun r ↦ mul_nonneg (div_nonneg hσ.le zero_le_two) (sq_nonneg r))
  have hq_cont : ∀ ω : Ω, Continuous (fun K ↦ qBar K ω) := fun ω ↦
    (hq_conv ω).locallyLipschitz.continuous
  have huniq : ∀ k, m ≤ k → ∀ᵐ D' ∂(Measure.pi fun _ : Fin k ↦ P),
      ∃ K_star, ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer Set.univ qBar m D' K_star :=
    fun k hk ↦ ae_of_all _ fun D' ↦
      exists_isEmpiricalCVaRUniqueMinimizer_of_strongConvexOn hm1 hk hσ qBar D'
        (fun i ↦ hq_strong (D' i))
  exact appendix_thm_A1_prob_shortfall_le_eq_integral P hq_conv hq_cont hq_meas hq_noAtoms
    hm1 hN huniq htie hε0 hε1

end ProbabilityOfShortfallAndBeta

end Papers.arxiv_2203_00055
