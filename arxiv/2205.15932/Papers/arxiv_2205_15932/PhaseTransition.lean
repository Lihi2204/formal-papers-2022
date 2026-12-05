module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Papers.arxiv_2205_15932.Decomposition
public import Papers.arxiv_2205_15932.ExamplesModels

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Phase Transition Threshold, Critical Computations, and Arrival Examples

Explicit generating-function characterization of the parking phase transition on `𝔹`, perturbation
characterization of criticality, critical root-visit and cluster formulas, universal `p_∘ > 1 / 2`
bound and supercriticality of white Bienaymé–Galton–Watson void clusters, and end-to-end phase
classifications of all five arrival families under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2205_15932.expectedArrival_lt_one_of_isSubcritical`,
  `isSupercritical_of_one_lt_lintegral_arrival`, `isSupercritical_of_one_lt_expectedArrival`,
  `visitProbSeries`, `two_le_radius_visitProbSeries_of_isSubcritical`,
  `map_parkingVisits_toNat_eq_rde`, `visitProb_eq_rde`.
* `Papers.arxiv_2205_15932.subcritParam_ge_one_iff`, `subcritParam_eq_one_iff`,
  `isSubcritical_iff_threshold`, `isSupercritical_iff_threshold_lt`, `two_lt_of_threshold`,
  `two_lt_critTime_of_threshold`.
* `Papers.arxiv_2205_15932.criticality_iff_forall_perturbMeasure_isSupercritical`,
  `criticality_lemma_supercritical_counterexample`, `critical_computations`.
* `Papers.arxiv_2205_15932.half_lt_voidProb_of_hasSubcriticalKernel`, `voidProb_ge_of_critical`,
  `voidProb_printed_bound_counterexample`, `half_lt_voidProb_of_isSubcritical`,
  `whiteClusterOffspring`, `isSupercriticalOffspring_whiteClusterOffspring`,
  `gwSurvivalProb_whiteClusterOffspring`.
* `Papers.arxiv_2205_15932.isSubcritical_binary0kMeasure_two_iff`,
  `isSubcritical_binary0kMeasure_iff`, `isSubcritical_poissonMeasure_iff`,
  `isSubcritical_geometricMeasure_iff`, `isSubcritical_geometricMeanParam_iff`,
  `isSubcritical_nonGenericMeasure`, `isSubcritical_denseSubcritMeasure`,
  `exists_critical_parking_model`.

## Source correspondence
`ParkingBinary.tex` (`arXiv:2205.15932`): Section 1,
Section 5.1, Section 5.2, and
Section 5.3.

## Formalization Notes
1. In Section 5.2, the statement of the Criticality Lemma omits the standing assumption that `μ`
   is subcritical (supplied in the first sentence of its proof): a strictly supercritical `(⋆)`
   law also has supercritical perturbations `G_ε` for all `ε > 0` without threshold equality; see
   `criticality_lemma_supercritical_counterexample` and
   `criticality_iff_forall_perturbMeasure_isSupercritical`.
2. In Remark `\label{ref:p0}` (Section 5.2), substituting `G(t_c) ≤ t_c / 2` into
   `p_∘ = t_c^2 / (4 (t_c - 1) G(t_c))` gives `p_∘ ≥ t_c / (2 (t_c - 1)) > 1 / 2` rather than
   `p_∘ ≥ 2 t_c / (t_c - 1)`; see `voidProb_ge_of_critical` and
   `voidProb_printed_bound_counterexample`.
-/

public section
namespace Papers.arxiv_2205_15932
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal PowerSeries Topology unitInterval
private abbrev Cfg := List Bool → ℕ

/-! ### 1. Preliminary General Subcritical Consequences and Root RDE -/
private lemma expectedFlux_nonneg (μ : Measure ℕ) : 0 ≤ expectedFlux μ :=
  expectedFlux_def μ ▸
    tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (visitProb_def μ k ▸ measureReal_nonneg)
/-- In the subcritical regime, the expected number of arriving cars at a vertex is at most `1`. -/
theorem expectedArrival_le_one_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsub : IsSubcritical μ) : expectedArrival μ ≤ 1 := by
  have hp0 : 0 ≤ voidProb μ := by rw [voidProb_def, visitProb_def]; exact measureReal_nonneg
  linarith [expectedFlux_add_expectedArrival hsub, expectedFlux_nonneg μ]
/-- In the subcritical regime with `μ({0}) + μ({1}) < 1`, `expectedArrival μ < 1`. -/
theorem expectedArrival_lt_one_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) : expectedArrival μ < 1 := by
  linarith [expectedFlux_add_expectedArrival hsub, expectedFlux_nonneg μ,
    voidProb_pos_of_isSubcritical hμ hsub]
/-- Whenever `1 < ∫⁻ k, (k : ℝ≥0∞) ∂μ` (including infinite mean), `μ` is supercritical. -/
theorem isSupercritical_of_one_lt_lintegral_arrival {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hmean : (1 : ℝ≥0∞) < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) : IsSupercritical μ := by
  refine (dichotomy_subcritical_supercritical μ).resolve_left fun hsub ↦ ?_
  have heq : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ = ENNReal.ofReal (expectedArrival μ) := by
    rw [lintegral_countable', expectedArrival_def, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
      (summable_expectedArrival_of_isSubcritical hsub)]
    exact tsum_congr fun k ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ofReal_measureReal]
  have hle : ENNReal.ofReal (expectedArrival μ) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (expectedArrival_le_one_of_isSubcritical hsub)
  exact not_le_of_gt hmean (heq ▸ hle)
/-- Whenever `1 < expectedArrival μ`, the parking process is necessarily supercritical. -/
theorem isSupercritical_of_one_lt_expectedArrival {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hmean : 1 < expectedArrival μ) : IsSupercritical μ :=
  (dichotomy_subcritical_supercritical μ).resolve_left fun hsub ↦
    not_le_of_gt hmean (expectedArrival_le_one_of_isSubcritical hsub)
/-- Formal probability generating power series `∑_{k ≥ 0} P(X(∅) = k) X^k` of root visits. -/
noncomputable def visitProbSeries (μ : Measure ℕ) : ℝ⟦X⟧ := PowerSeries.mk (visitProb μ)
/-- Definitional unfolding of `visitProbSeries`. -/
theorem visitProbSeries_def (μ : Measure ℕ) :
    visitProbSeries μ = PowerSeries.mk (visitProb μ) := by rfl
/-- The `k`-th coefficient of `visitProbSeries μ` equals `visitProb μ k`. -/
@[simp] theorem coeff_visitProbSeries (μ : Measure ℕ) (k : ℕ) :
    PowerSeries.coeff k (visitProbSeries μ) = visitProb μ k := by simp [visitProbSeries_def]
/-- `visitProbSeries μ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsVisitProbSeries (μ : Measure ℕ) :
    PowerSeries.HasNonnegCoeffs (visitProbSeries μ) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun k ↦ by rw [visitProb_def]; exact measureReal_nonneg
/-- In the subcritical regime, `visitProbSeries μ` has radius of convergence at least `2`. -/
theorem two_le_radius_visitProbSeries_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsub : IsSubcritical μ) : (2 : ℝ≥0∞) ≤ (visitProbSeries μ).radius := by
  obtain ⟨C, hC⟩ := (isSubcritical_def μ).mp hsub
  refine PowerSeries.le_radius_of_bound (f := visitProbSeries μ) (max 1 (2 * max C 0)) (r := 2)
    fun k ↦ ?_
  rw [coeff_visitProbSeries, visitProb_def, Real.norm_of_nonneg measureReal_nonneg,
    NNReal.coe_ofNat]
  rcases k with _ | n
  · simp [measureReal_le_one]
  · have hmono : (parkingMeasure μ).real {ω | parkingVisits ω [] = ((n + 1 : ℕ) : ℕ∞)} ≤
        (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []} :=
      measureReal_mono fun _ hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; norm_cast; omega
    exact ((mul_le_mul_of_nonneg_right hmono (by positivity)).trans
      (le_of_eq (by rw [pow_succ]; ring))).trans
      ((mul_le_mul_of_nonneg_left ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) (by positivity)).trans
        (le_max_right _ _))
/-- Under subcriticality, the law of `(parkingVisits ω []).toNat` satisfies the recursive
distributional equation `X =^{(d)} (X_1 - 1)_+ + (X_2 - 1)_+ + A`. -/
theorem map_parkingVisits_toNat_eq_rde {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsub : IsSubcritical μ) :
    let ν := (parkingMeasure μ).map (fun ω ↦ (parkingVisits ω []).toNat)
    ν = (μ.prod (ν.prod ν)).map (fun x : ℕ × ℕ × ℕ ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1) := by
  intro ν; let P := parkingMeasure μ; let vNat : Cfg → ℕ := fun ω ↦ (parkingVisits ω []).toNat
  have hmv : Measurable vNat := Measurable.of_discrete.comp (measurable_parkingVisits [])
  let g : ℕ × ℕ × ℕ → ℕ := fun x ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1
  let Φ := fun ω : Cfg ↦ (ω [], binShift [false] ω, binShift [true] ω)
  have hmΦ : Measurable Φ := (measurable_pi_apply []).prodMk
    ((measurable_binShift [false]).prodMk (measurable_binShift [true]))
  have hae : vNat =ᵐ[P] (g ∘ Prod.map id (Prod.map vNat vNat) ∘ Φ) := by
    filter_upwards [ae_parkingVisits_lt_top_of_isSubcritical hsub] with ω hall
    have heq := parkingVisits_eq ω []; simp only [List.nil_append, parkingFlux_def] at heq
    rw [← ENat.natCast_toNat (hall []).ne, ← ENat.natCast_toNat (hall [false]).ne,
      ← ENat.natCast_toNat (hall [true]).ne] at heq
    have hnat : vNat ω = ω [] + (vNat (binShift [false] ω) - 1) +
        (vNat (binShift [true] ω) - 1) := Nat.cast_injective (R := ℕ∞)
      (by simpa [vNat, parkingVisits_binShift, ENat.natCast_sub] using heq)
    dsimp [g, Φ]; omega
  change P.map vNat = _; rw [Measure.map_congr hae,
    ← Measure.map_map .of_discrete ((measurable_id.prodMap (hmv.prodMap hmv)).comp hmΦ),
    ← Measure.map_map (measurable_id.prodMap (hmv.prodMap hmv)) hmΦ,
    parkingMeasure_map_root_left_right,
    ← Measure.map_prod_map _ _ measurable_id (hmv.prodMap hmv),
    Measure.map_id, ← Measure.map_prod_map _ _ hmv hmv]
/-- Explicit probability mass recursive equation for `visitProb μ m` obtained by root-splitting on
`ω []` and the outgoing fluxes from `[false]` and `[true]`. -/
theorem visitProb_eq_rde (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℕ) :
    visitProb μ m = ∑ a ∈ Finset.range (m + 1), μ.real {a} * ∑ q ∈ Finset.range (m - a + 1),
      (if q = 0 then voidProb μ + zeroFluxClusterProb μ else visitProb μ (q + 1)) *
      (if m - a - q = 0 then voidProb μ + zeroFluxClusterProb μ
        else visitProb μ (m - a - q + 1)) := by
  let P := parkingMeasure μ; let F (q : ℕ) : Set Cfg := {η | parkingVisits η [] - 1 = (q : ℕ∞)}
  have hmF (q : ℕ) : MeasurableSet (F q) :=
    (Measurable.of_discrete (f := fun x : ℕ∞ ↦ x - 1)).comp (measurable_parkingVisits [])
      (MeasurableSet.of_discrete (s := {(q : ℕ∞)}))
  have hF_real (q : ℕ) : P.real (F q) =
      if q = 0 then voidProb μ + zeroFluxClusterProb μ else visitProb μ (q + 1) := by
    rcases q with _ | r
    · simp only [↓reduceIte, F, Nat.cast_zero, tsub_eq_zero_iff_le]
      rw [show {η | parkingVisits η [] ≤ 1} = {η | parkingVisits η [] = ((0 : ℕ) : ℕ∞)} ∪
          {η | parkingVisits η [] = ((1 : ℕ) : ℕ∞)} by
        ext η; simp only [Set.mem_ofPred_eq, mem_union, Nat.cast_zero, Nat.cast_one]
        cases parkingVisits η [] with | top => simp | coe _ => norm_cast; omega,
        measureReal_union (s₁ := {η | parkingVisits η [] = ((0 : ℕ) : ℕ∞)})
          (s₂ := {η | parkingVisits η [] = ((1 : ℕ) : ℕ∞)})
          (Set.disjoint_left.mpr fun _ h0 h1 ↦ by
            rw [Set.mem_ofPred_eq] at h0 h1; rw [h0] at h1; norm_cast at h1)
          (measurable_parkingVisits [] (MeasurableSet.of_discrete (s := {(1 : ℕ∞)})))
          (measure_ne_top _ _) (measure_ne_top _ _),
        voidProb_def, zeroFluxClusterProb_def, visitProb_def, visitProb_def]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, visitProb_def]; congr 1; ext η
      simp only [F, Set.mem_ofPred_eq]; cases parkingVisits η [] with
      | top => exact ⟨fun h ↦ (ENat.natCast_ne_top (r + 1) (h.symm.trans (by simp))).elim,
          fun h ↦ (ENat.natCast_ne_top (r + 1 + 1) h.symm).elim⟩
      | coe n => rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_sub, Nat.cast_inj,
          Nat.cast_inj]; omega
  let Φ := fun ω : Cfg ↦ (ω [], binShift [false] ω, binShift [true] ω)
  have hmΦ : Measurable Φ := (measurable_pi_apply []).prodMk
    ((measurable_binShift [false]).prodMk (measurable_binShift [true]))
  let T (p : ℕ × ℕ) := if p.1 + p.2 ≤ m then Φ ⁻¹' ({p.1} ×ˢ (F p.2 ×ˢ F (m - p.1 - p.2))) else ∅
  have hmT (p : ℕ × ℕ) : MeasurableSet (T p) := by
    dsimp [T]; split_ifs
    exacts [hmΦ ((measurableSet_singleton _).prod ((hmF _).prod (hmF _))), MeasurableSet.empty]
  have hdisj : Pairwise fun p₁ p₂ : ℕ × ℕ ↦ Disjoint (T p₁) (T p₂) := by
    rintro ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ hne; refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    dsimp [T] at h₁ h₂; split_ifs at h₁ <;> [skip; exact h₁.elim]
    split_ifs at h₂ <;> [skip; exact h₂.elim]
    exact Prod.ext (h₁.1.symm.trans h₂.1)
      (Nat.cast_injective (R := ℕ∞) (h₁.2.1.symm.trans h₂.2.1))
  have hsh (b : Bool) (ω : Cfg) : parkingVisits ω [b] = parkingVisits (binShift [b] ω) [] := by
    simpa using (parkingVisits_binShift [b] [] ω).symm
  have hunion : {ω | parkingVisits ω [] = (m : ℕ∞)} =
      ⋃ a ∈ Finset.range (m + 1), ⋃ q ∈ Finset.range (m - a + 1), T (a, q) := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    rw [parkingVisits_eq ω [], List.nil_append, List.nil_append, parkingFlux_def, parkingFlux_def,
      hsh false ω, hsh true ω]
    refine ⟨fun h ↦ ?_, fun ⟨a, ha, q, hq, hω⟩ ↦ ?_⟩
    · cases hf₁ : parkingVisits (binShift [false] ω) [] - 1 with
      | top => simp [hf₁] at h
      | coe q => cases hf₂ : parkingVisits (binShift [true] ω) [] - 1 with
        | top => simp [hf₁, hf₂] at h
        | coe r =>
          rw [hf₁, hf₂] at h; norm_cast at h; refine ⟨ω [], by omega, q, by omega, ?_⟩
          simp only [T, show ω [] + q ≤ m by omega, ↓reduceIte, mem_preimage, mem_prod,
            mem_singleton_iff, F, Set.mem_ofPred_eq, hf₁, hf₂, Φ, show m - ω [] - q = r by omega]
          exact ⟨trivial, trivial, trivial⟩
    · simp only [T, show a + q ≤ m by omega, ↓reduceIte, mem_preimage, mem_prod,
        mem_singleton_iff, F, Set.mem_ofPred_eq, Φ] at hω
      rcases hω with ⟨rfl, hq₁, hq₂⟩; rw [hq₁, hq₂]; norm_cast; omega
  have hT_real (a q : ℕ) (hle : a + q ≤ m) :
      P.real (T (a, q)) = μ.real {a} * (P.real (F q) * P.real (F (m - a - q))) := by
    simp only [T, hle, ↓reduceIte]; rw [measureReal_def, ← Measure.map_apply hmΦ
      ((measurableSet_singleton a).prod ((hmF q).prod (hmF (m - a - q)))),
      parkingMeasure_map_root_left_right, Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← measureReal_def]
  rw [visitProb_def, hunion, measureReal_biUnion_finset
    (fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      rcases mem_iUnion₂.mp h₁ with ⟨_, _, h₁⟩; rcases mem_iUnion₂.mp h₂ with ⟨_, _, h₂⟩
      exact Set.disjoint_left.mp (hdisj fun h ↦ hne (congrArg Prod.fst h)) h₁ h₂)
    (fun a _ ↦ Finset.measurableSet_biUnion _ fun q _ ↦ hmT (a, q))
    (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [measureReal_biUnion_finset (fun q₁ _ q₂ _ hne ↦ hdisj fun h ↦ hne (congrArg Prod.snd h))
    (fun q _ ↦ hmT (a, q)) (fun _ _ ↦ measure_ne_top _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hle : a + q ≤ m := by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hq; omega
  rw [hT_real a q hle, hF_real q, hF_real (m - a - q)]

/-! ### 2. Phase Transition Threshold and Critical-Time Lower Bound -/
/-- Under `HasSubcriticalKernel μ T`, `1 ≤ subcritParam μ y` on `[0, T]` is equivalent to
`y * (y - 1) * G'(y) ≤ (y - 2) * G(y)`. -/
theorem subcritParam_ge_one_iff {μ : Measure ℕ} {T y : ℝ} (hkern : HasSubcriticalKernel μ T)
    (hy : y ∈ Icc 0 T) :
    1 ≤ subcritParam μ y ↔ y * (y - 1) * pgfDerivVal μ y ≤ (y - 2) * pgfVal μ y := by
  rw [subcritParam_def, one_le_div (hkern.two_pgfVal_sub_mul_deriv_pos hy)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Under `HasSubcriticalKernel μ T`, `subcritParam μ y = 1` on `[0, T]` is equivalent to
`(y - 2) * G(y) = y * (y - 1) * G'(y)`. -/
theorem subcritParam_eq_one_iff {μ : Measure ℕ} {T y : ℝ} (hkern : HasSubcriticalKernel μ T)
    (hy : y ∈ Icc 0 T) :
    subcritParam μ y = 1 ↔ (y - 2) * pgfVal μ y = y * (y - 1) * pgfDerivVal μ y := by
  rw [subcritParam_def, div_eq_one_iff_eq (hkern.two_pgfVal_sub_mul_deriv_pos hy).ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma continuousOn_subcritParam {μ : Measure ℕ} {T : ℝ}
    (hkern : HasSubcriticalKernel μ T) : ContinuousOn (subcritParam μ) (Icc 0 T) := by
  rw [funext (subcritParam_def μ)]
  have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le
  have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfDerivVal hkern.pos.le
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hy ↦
    (hkern.two_pgfVal_sub_mul_deriv_pos hy).ne'
private lemma mu0_mul_fptBoldZero_sq_eq_subcritParam_kernelY {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {T x : ℝ} (hkern : HasSubcriticalKernel μ T)
    (hx : x ∈ Icc 0 (critRadius μ T)) :
    μ.real {0} * x * (fptBoldZero μ x) ^ 2 = subcritParam μ (kernelY μ T x) := by
  have hf := fptBoldZero_eq_fptZeroFormula hkern hx
  have hx_psi := (lagrangePsi_kernelY hkern hx).symm
  calc μ.real {0} * x * (fptBoldZero μ x) ^ 2
      = μ.real {0} * lagrangePsi μ (kernelY μ T x) * (fptZeroFormula μ (kernelY μ T x)) ^ 2 := by
        rw [hf]; congr 2
    _ = subcritParam μ (kernelY μ T x) :=
        mu0_mul_lagrangePsi_mul_fptZeroFormula_sq hkern (kernelY_mem_Icc hkern hx)
private lemma exists_unit_subcritParam_of_ge_one {μ : Measure ℕ} [IsProbabilityMeasure μ] {T : ℝ}
    (hkern : HasSubcriticalKernel μ T) (hpar : 1 ≤ subcritParam μ T) :
    ∃ t ∈ Ioc 0 T, subcritParam μ t = 1 ∧ 0 < lagrangePsi μ t ∧
      1 = μ.real {0} * lagrangePsi μ t * (fptBoldZero μ (lagrangePsi μ t)) ^ 2 ∧
      IsSubcritical μ := by
  obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc hkern.pos.le (continuousOn_subcritParam hkern)
    ⟨by simp, hpar⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by
    rw [← h0, subcritParam_zero] at ht_eq; linarith
  have hx_pos : 0 < lagrangePsi μ t := lagrangePsi_zero μ ▸
    strictMonoOn_lagrangePsi hkern ⟨le_rfl, hkern.pos.le⟩ ht ht_pos
  have hx_le : lagrangePsi μ t ≤ critRadius μ T := critRadius_def μ T ▸
    (strictMonoOn_lagrangePsi hkern).monotoneOn ht ⟨hkern.pos.le, le_rfl⟩ ht.2
  have hf_eq : 1 = μ.real {0} * lagrangePsi μ t * (fptBoldZero μ (lagrangePsi μ t)) ^ 2 := by
    rw [mu0_mul_fptBoldZero_sq_eq_subcritParam_kernelY hkern ⟨hx_pos.le, hx_le⟩,
      kernelY_lagrangePsi hkern ht, ht_eq]
  exact ⟨t, ⟨ht_pos, ht.2⟩, ht_eq, hx_pos, hf_eq,
    isSubcritical_of_pos_fptBoldZero_eq hx_pos hf_eq⟩
/-- **Location of the phase transition**: for any probability measure `μ` on `ℕ` with
`μ({0}) + μ({1}) < 1` and critical time `tc` (`HasCriticalTime μ tc`), the parking process on `𝔹`
is subcritical if and only if `tc * (tc - 1) * G'(tc) ≤ (tc - 2) * G(tc)`. -/
theorem isSubcritical_iff_threshold {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ} (hstar : HasCriticalTime μ tc) :
    IsSubcritical μ ↔ tc * (tc - 1) * pgfDerivVal μ tc ≤ (tc - 2) * pgfVal μ tc := by
  have hkern := hstar.hasSubcriticalKernel
  rw [← subcritParam_ge_one_iff hkern ⟨hstar.pos.le, le_rfl⟩]
  refine ⟨fun hsub ↦ ?_, fun hpar ↦
    (exists_unit_subcritParam_of_ge_one hkern hpar).choose_spec.2.2.2.2⟩
  obtain ⟨x, hx_pos, hx_eq⟩ := (isSubcritical_iff_exists_pos_fptBoldZero_eq hμ).mp hsub
  have hxc_pos := critRadius_pos hkern
  have hx_le : x ≤ critRadius μ tc := by
    by_contra! hgt
    have hns : ¬Summable (fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) := fun hs ↦ by
      have hrad := ofReal_le_radius_of_summable hx_pos.le
        (hs.congr fun n ↦ by rw [coeff_fptBoldZeroSeries])
      rw [radius_fptBoldZeroSeries_eq_critRadius hstar,
        ENNReal.ofReal_le_ofReal_iff hxc_pos.le] at hrad; linarith
    rw [fptBoldZero_eq_tsum, tsum_eq_zero_of_not_summable hns] at hx_eq; norm_num at hx_eq
  have hx_Icc : x ∈ Icc 0 (critRadius μ tc) := ⟨hx_pos.le, hx_le⟩
  rw [mu0_mul_fptBoldZero_sq_eq_subcritParam_kernelY hkern hx_Icc] at hx_eq
  exact hx_eq.trans_le ((strictMonoOn_subcritParam hkern).monotoneOn
    (kernelY_mem_Icc hkern hx_Icc) ⟨hstar.pos.le, le_rfl⟩ (kernelY_mem_Icc hkern hx_Icc).2)
/-- Under `μ({0}) + μ({1}) < 1` and `HasCriticalTime μ tc`, the parking process on `𝔹` is
supercritical if and only if `(tc - 2) * G(tc) < tc * (tc - 1) * G'(tc)`. -/
theorem isSupercritical_iff_threshold_lt {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ} (hstar : HasCriticalTime μ tc) :
    IsSupercritical μ ↔ (tc - 2) * pgfVal μ tc < tc * (tc - 1) * pgfDerivVal μ tc := by
  rw [← not_iff_not, ← isSubcritical_iff_not_isSupercritical,
    isSubcritical_iff_threshold hμ hstar, not_lt]
private lemma summable_pgfDeriv_of_ser2 {μ : Measure ℕ} {T y : ℝ} (hy0 : 0 ≤ y) (hyT : y ≤ T)
    (hser : HasSecondDerivSeriesAt μ T) :
    Summable fun k : ℕ ↦ μ.real {k + 1} * ((k : ℝ) + 1) * y ^ k := by
  have h2 := (hasSecondDerivSeriesAt_def μ y).mp (hser.mono hy0 hyT)
  rw [pgfSecondDerivSeries_def] at h2
  exact (summable_of_summable_derivative hy0 h2).congr fun k ↦ by rw [coeff_pgfDerivSeries]
private lemma summable_pgf_of_ser2 {μ : Measure ℕ} {T y : ℝ} (hy0 : 0 ≤ y) (hyT : y ≤ T)
    (hser : HasSecondDerivSeriesAt μ T) : Summable fun k : ℕ ↦ μ.real {k} * y ^ k := by
  have h1 : Summable fun k : ℕ ↦ PowerSeries.coeff k (pgfDerivSeries μ) * y ^ k :=
    (summable_pgfDeriv_of_ser2 hy0 hyT hser).congr fun k ↦ by rw [coeff_pgfDerivSeries]
  rw [pgfDerivSeries_def] at h1
  exact (summable_of_summable_derivative hy0 h1).congr fun k ↦ by rw [coeff_pgfSeries]
private lemma pgfDerivVal_pos_of_exists_two_le {μ : Measure ℕ} {T y : ℝ}
    (hser : HasSecondDerivSeriesAt μ T) (hy : y ∈ Ioc 0 T) (hex : ∃ k : ℕ, 0 < μ.real {k + 2}) :
    0 < pgfDerivVal μ y := by
  obtain ⟨k, hk⟩ := hex; have hs := summable_pgfDeriv_of_ser2 hy.1.le hy.2 hser
  rw [pgfDerivVal_eq_tsum]
  have hpos : 0 < μ.real {k + 1 + 1} * ((↑(k + 1) : ℝ) + 1) * y ^ (k + 1) := by
    have := hy.1; positivity
  exact hpos.trans_le (hs.le_tsum (k + 1) fun m _ ↦
    mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (pow_nonneg hy.1.le m))
private lemma exists_two_le_of_standing {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) : ∃ k : ℕ, 0 < μ.real {k + 2} := by
  by_contra! hall; have h1 := pgfVal_one μ; rw [pgfVal_eq_tsum] at h1
  simp only [one_pow, mul_one] at h1
  rw [tsum_eq_sum (s := Finset.range 2) fun m hm ↦ le_antisymm
    (by obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by simp at hm; omega⟩; exact hall k)
    measureReal_nonneg, Finset.sum_range_succ, Finset.sum_range_one] at h1; linarith
/-- Whenever `HasSubcriticalKernel μ T`, `y ∈ (0, T]`, `G'(y) > 0`, and
`y * (y - 1) * G'(y) ≤ (y - 2) * G(y)`, we necessarily have `2 < y`. -/
theorem two_lt_of_threshold {μ : Measure ℕ} {T y : ℝ} (hkern : HasSubcriticalKernel μ T)
    (hy : y ∈ Ioc 0 T) (hderiv : 0 < pgfDerivVal μ y)
    (hthr : y * (y - 1) * pgfDerivVal μ y ≤ (y - 2) * pgfVal μ y) : 2 < y := by
  have hu := hkern.pgfVal_sub_mul_deriv_pos ⟨hy.1.le, hy.2⟩
  have hid : (y - 2) * pgfVal μ y - y * (y - 1) * pgfDerivVal μ y =
      (y - 2) * (pgfVal μ y - y * pgfDerivVal μ y) - y * pgfDerivVal μ y := by ring
  by_contra! hle
  linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : y - 2 ≤ 0) hu.le, mul_pos hy.1 hderiv]
/-- Any critical time `tc` (`HasCriticalTime μ tc`) satisfying the subcriticality threshold
inequality satisfies `2 < tc`, and hence `2 ≤ (pgfSeries μ).radius`. -/
theorem two_lt_critTime_of_threshold {μ : Measure ℕ} {tc : ℝ} (hstar : HasCriticalTime μ tc)
    (hthr : tc * (tc - 1) * pgfDerivVal μ tc ≤ (tc - 2) * pgfVal μ tc) :
    2 < tc ∧ (2 : ℝ≥0∞) ≤ (pgfSeries μ).radius := by
  have hex : ∃ k : ℕ, 0 < μ.real {k + 2} := by
    by_contra! hall
    have hz : ∀ k : ℕ, μ.real {k + 2} = 0 := fun k ↦ le_antisymm (hall k) measureReal_nonneg
    have hG''0 : pgfSecondDerivVal μ tc = 0 := by simp [pgfSecondDerivVal_eq_tsum, hz]
    have hd0 := hstar.starDisc_eq_zero; rw [starDisc_def, hG''0, mul_zero, sub_zero] at hd0
    nlinarith [hstar.pgfVal_sub_mul_deriv_pos ⟨hstar.pos.le, le_rfl⟩]
  have h2tc : 2 < tc := two_lt_of_threshold hstar.hasSubcriticalKernel ⟨hstar.pos, le_rfl⟩
    (pgfDerivVal_pos_of_exists_two_le hstar.hasSecondDerivSeriesAt ⟨hstar.pos, le_rfl⟩ hex) hthr
  refine ⟨h2tc, ?_⟩; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_le_ofReal h2tc.le).trans hstar.le_radius

/-! ### 3. Perturbation Characterization of Criticality -/
private lemma pgfSecondDerivSeries_perturbMeasure (μ : Measure ℕ) (ε : ℝ) :
    pgfSecondDerivSeries (perturbMeasure μ ε) = pgfSecondDerivSeries μ := by
  ext k; rw [coeff_pgfSecondDerivSeries, coeff_pgfSecondDerivSeries,
    perturbMeasure_real_of_two_le μ ε (by omega)]
private lemma perturbMeasure_pgf_evals {μ : Measure ℕ} {ε t : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ μ.real {0}) (ht0 : 0 ≤ t) (hser : HasSecondDerivSeriesAt μ t) :
    HasSecondDerivSeriesAt (perturbMeasure μ ε) t ∧
      pgfSecondDerivVal (perturbMeasure μ ε) t = pgfSecondDerivVal μ t ∧
      pgfDerivVal (perturbMeasure μ ε) t = pgfDerivVal μ t + ε ∧
      pgfVal (perturbMeasure μ ε) t = pgfVal μ t + ε * (t - 1) ∧
      pgfVal (perturbMeasure μ ε) t - t * pgfDerivVal (perturbMeasure μ ε) t =
        (pgfVal μ t - t * pgfDerivVal μ t) - ε ∧
      starDisc (perturbMeasure μ ε) t = starDisc μ t + 2 * ε ^ 2 -
        4 * ε * (pgfVal μ t - t * pgfDerivVal μ t) -
        ε * t ^ 2 * (t - 1) * pgfSecondDerivVal μ t := by
  have hser_p : HasSecondDerivSeriesAt (perturbMeasure μ ε) t := by
    rwa [hasSecondDerivSeriesAt_def, pgfSecondDerivSeries_perturbMeasure,
      ← hasSecondDerivSeriesAt_def]
  have hG'' : pgfSecondDerivVal (perturbMeasure μ ε) t = pgfSecondDerivVal μ t := by
    rw [pgfSecondDerivVal_def, pgfSecondDerivVal_def, pgfSecondDerivSeries_perturbMeasure]
  have hs1_p := summable_pgfDeriv_of_ser2 ht0 le_rfl hser_p
  have hs1 := summable_pgfDeriv_of_ser2 ht0 le_rfl hser
  have hG' : pgfDerivVal (perturbMeasure μ ε) t = pgfDerivVal μ t + ε := by
    rw [pgfDerivVal_eq_tsum, hs1_p.tsum_eq_zero_add, pgfDerivVal_eq_tsum, hs1.tsum_eq_zero_add,
      perturbMeasure_real_one hε0]
    have htail : (∑' k : ℕ, (perturbMeasure μ ε).real {k + 1 + 1} * (↑(k + 1) + 1) *
        t ^ (k + 1)) = ∑' k : ℕ, μ.real {k + 1 + 1} * (↑(k + 1) + 1) * t ^ (k + 1) :=
      tsum_congr fun k ↦ by rw [perturbMeasure_real_of_two_le μ ε (by omega)]
    simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one, htail]; ring
  have hs0_p := summable_pgf_of_ser2 ht0 le_rfl hser_p
  have hs0 := summable_pgf_of_ser2 ht0 le_rfl hser
  have hG : pgfVal (perturbMeasure μ ε) t = pgfVal μ t + ε * (t - 1) := by
    rw [pgfVal_eq_tsum, ← hs0_p.sum_add_tsum_nat_add 2, pgfVal_eq_tsum,
      ← hs0.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one, perturbMeasure_real_zero hε,
      perturbMeasure_real_one hε0]
    have htail : (∑' k : ℕ, (perturbMeasure μ ε).real {k + 2} * t ^ (k + 2)) =
        ∑' k : ℕ, μ.real {k + 2} * t ^ (k + 2) :=
      tsum_congr fun k ↦ by rw [perturbMeasure_real_of_two_le μ ε (by omega)]
    simp only [pow_zero, pow_one, mul_one, htail]; ring
  have hu : pgfVal (perturbMeasure μ ε) t - t * pgfDerivVal (perturbMeasure μ ε) t =
      (pgfVal μ t - t * pgfDerivVal μ t) - ε := by rw [hG, hG']; ring
  exact ⟨hser_p, hG'', hG', hG, hu, by rw [starDisc_def, starDisc_def, hu, hG, hG'']; ring⟩
private lemma exists_critTime_perturbMeasure_lt {μ : Measure ℕ} {tc δ : ℝ}
    (hstar : HasCriticalTime μ tc) (htc1 : 1 < tc) (hδ0 : 0 < δ) (hδ_mu : δ < μ.real {0})
    (hδ_u : δ < pgfVal μ tc - tc * pgfDerivVal μ tc) :
    ∃ tc_δ ∈ Ioo 0 tc, HasCriticalTime (perturbMeasure μ δ) tc_δ := by
  let ν := perturbMeasure μ δ
  obtain ⟨hser_ν, _, _, _, _, hdisc_tc⟩ :=
    perturbMeasure_pgf_evals hδ0.le hδ_mu.le hstar.pos.le hstar.hasSecondDerivSeriesAt
  have hG''_nn : 0 ≤ pgfSecondDerivVal μ tc := pgfSecondDerivVal_eq_tsum μ tc ▸ tsum_nonneg
    fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg (by positivity))
      (by positivity)) (pow_nonneg hstar.pos.le k)
  have htc_neg : starDisc ν tc < 0 := by
    rw [hdisc_tc, hstar.starDisc_eq_zero]
    have : 0 ≤ δ * tc ^ 2 * (tc - 1) * pgfSecondDerivVal μ tc := by
      have : 0 < tc - 1 := by linarith
      positivity
    nlinarith [hδ0, hδ_u]
  have h0_pos : 0 < starDisc ν 0 := by
    rw [starDisc_zero, perturbMeasure_real_zero hδ_mu.le]
    have : 0 < μ.real {0} - δ := by linarith
    positivity
  have hc : ContinuousOn (starDisc ν) (Icc 0 tc) := by
    rw [funext (starDisc_def ν)]; have := hser_ν.continuousOn_pgfVal hstar.pos.le
    have := hser_ν.continuousOn_pgfDerivVal hstar.pos.le
    have := hser_ν.continuousOn_pgfSecondDerivVal; fun_prop
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hstar.pos.le hc ⟨htc_neg.le, h0_pos.le⟩
  let S : Set ℝ := Icc 0 tc ∩ starDisc ν ⁻¹' {0}
  have hl := (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).isLeast_csInf
    ⟨w, hw, hw0⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hpos : 0 < sInf S := lt_of_le_of_ne hl.1.1.1 fun h0 ↦ by
    have hd : starDisc ν (sInf S) = 0 := hl.1.2; rw [← h0] at hd; linarith
  have hlt : sInf S < tc := lt_of_le_of_ne hl.1.1.2 fun htc ↦ by
    have hd : starDisc ν (sInf S) = 0 := hl.1.2; rw [htc] at hd; linarith
  refine ⟨sInf S, ⟨hpos, hlt⟩, (hasCriticalTime_def ν (sInf S)).mpr ⟨hpos,
    ⟨hl.1.1.1, hser_ν.mono hl.1.1.1 hl.1.1.2, hl.1.2⟩, fun t ht ↦ ?_⟩⟩
  exact (le_or_gt t tc).elim (fun hle ↦ hl.2 ⟨⟨ht.1, hle⟩, ht.2.2⟩) (hl.1.1.2.trans ·.le)
private lemma perturbMeasure_trans {μ : Measure ℕ} [IsProbabilityMeasure μ] {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ μ.real {0}) :
    perturbMeasure (perturbMeasure μ δ) (ε - δ) = perturbMeasure μ ε := by
  have := isProbabilityMeasure_perturbMeasure hδ0 (hδε.trans hε)
  have := isProbabilityMeasure_perturbMeasure (hδ0.trans hδε) hε
  have := isProbabilityMeasure_perturbMeasure (sub_nonneg.mpr hδε)
    (by rw [perturbMeasure_real_zero (hδε.trans hε)]; linarith)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [← ofReal_measureReal (μ := perturbMeasure (perturbMeasure μ δ) (ε - δ)),
    ← ofReal_measureReal (μ := perturbMeasure μ ε)]; congr 1
  rcases k with _ | _ | _
  · rw [perturbMeasure_real_zero (by rw [perturbMeasure_real_zero (hδε.trans hε)]; linarith),
      perturbMeasure_real_zero (hδε.trans hε), perturbMeasure_real_zero hε]; ring
  · rw [perturbMeasure_real_one (sub_nonneg.mpr hδε), perturbMeasure_real_one hδ0,
      perturbMeasure_real_one (hδ0.trans hδε)]; ring
  · simp [perturbMeasure_real_of_two_le]
/-- **Perturbation characterization of criticality**: for a subcritical probability measure `μ`
with `μ({0}) + μ({1}) < 1` and critical time `tc` (`HasCriticalTime μ tc`), equality holds in
`(tc - 2) * G(tc) = tc * (tc - 1) * G'(tc)` if and only if every mass-shift perturbation
`perturbMeasure μ ε` (`ε ∈ (0, μ({0})]`) is supercritical. -/
theorem criticality_iff_forall_perturbMeasure_isSupercritical {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ}
    (hstar : HasCriticalTime μ tc) (hsub : IsSubcritical μ) :
    (tc - 2) * pgfVal μ tc = tc * (tc - 1) * pgfDerivVal μ tc ↔
      ∀ ε ∈ Set.Ioc 0 (μ.real {0}), IsSupercritical (perturbMeasure μ ε) := by
  have hkern := hstar.hasSubcriticalKernel
  have hthr := (isSubcritical_iff_threshold hμ hstar).mp hsub
  have htc2 : 2 < tc := (two_lt_critTime_of_threshold hstar hthr).1
  let uc := pgfVal μ tc - tc * pgfDerivVal μ tc
  have huc_pos : 0 < uc := hstar.pgfVal_sub_mul_deriv_pos ⟨hstar.pos.le, le_rfl⟩
  refine ⟨fun hcrit ε hε ↦ ?_, fun hall ↦ ?_⟩
  · have hpar_tc := (subcritParam_eq_one_iff hkern ⟨hstar.pos.le, le_rfl⟩).mpr hcrit
    have hsmall : ∀ δ : ℝ, 0 < δ → δ < μ.real {0} → δ < uc →
        IsSupercritical (perturbMeasure μ δ) := fun δ hδ0 hδ_mu hδ_u ↦ by
      let ν := perturbMeasure μ δ
      have : IsProbabilityMeasure ν := isProbabilityMeasure_perturbMeasure hδ0.le hδ_mu.le
      have hν_stand := perturbMeasure_standing hδ0.le hδ_mu.le hμ
      obtain ⟨tδ, htδ, hstar_δ⟩ :=
        exists_critTime_perturbMeasure_lt hstar (by linarith) hδ0 hδ_mu hδ_u
      have hkδ := hstar_δ.hasSubcriticalKernel
      have htδ_Icc : tδ ∈ Icc 0 tc := ⟨htδ.1.le, htδ.2.le⟩
      have htδ_self : tδ ∈ Icc 0 tδ := ⟨htδ.1.le, le_rfl⟩
      obtain ⟨_, _, _, hG_δ, hu_δ, _⟩ := perturbMeasure_pgf_evals hδ0.le hδ_mu.le htδ.1.le
        (hstar.hasSecondDerivSeriesAt.mono htδ.1.le htδ.2.le)
      have hpar_lt : subcritParam ν tδ < 1 := by
        let g := pgfVal μ tδ; let u := pgfVal μ tδ - tδ * pgfDerivVal μ tδ
        let gδ := pgfVal ν tδ; let uδ := pgfVal ν tδ - tδ * pgfDerivVal ν tδ
        have hg := hkern.pgfVal_pos htδ_Icc; have hu := hkern.pgfVal_sub_mul_deriv_pos htδ_Icc
        have hgδ := hkδ.pgfVal_pos htδ_self; have huδ := hkδ.pgfVal_sub_mul_deriv_pos htδ_self
        have hv_eq : 2 * pgfVal μ tδ - tδ * pgfDerivVal μ tδ = g + u := by dsimp [g, u]; ring
        have hvδ_eq : 2 * pgfVal ν tδ - tδ * pgfDerivVal ν tδ = gδ + uδ := by dsimp [gδ, uδ]; ring
        rcases le_or_gt tδ 1 with hle1 | hgt1
        · rw [subcritParam_def, show pgfVal ν tδ - tδ * pgfDerivVal ν tδ = uδ from rfl, hvδ_eq,
            div_lt_one (by positivity)]; nlinarith [htδ.1]
        · have hlt_sub : subcritParam ν tδ < subcritParam μ tδ := by
            rw [subcritParam_def, subcritParam_def,
              show pgfVal ν tδ - tδ * pgfDerivVal ν tδ = uδ from rfl,
              show pgfVal μ tδ - tδ * pgfDerivVal μ tδ = u from rfl, hvδ_eq, hv_eq,
              div_lt_div_iff₀ (by positivity) (by positivity)]
            have hdiff : tδ * uδ * (g + u) - tδ * u * (gδ + uδ) =
                -δ * tδ * (g + u * (tδ - 1)) := by
              dsimp only [gδ, uδ, ν]; rw [hu_δ, hG_δ]; dsimp only [g, u]; ring
            have : 0 < δ * tδ * (g + u * (tδ - 1)) := by
              have : 0 < tδ - 1 := by linarith
              positivity
            linarith
          exact hlt_sub.trans <| hpar_tc ▸
            strictMonoOn_subcritParam hkern htδ_Icc ⟨hstar.pos.le, le_rfl⟩ htδ.2
      rw [isSupercritical_iff_threshold_lt hν_stand hstar_δ]
      by_contra! hge; linarith [(subcritParam_ge_one_iff hkδ htδ_self).mpr hge]
    let b := min ε (uc / 2); have hb : 0 < b := lt_min hε.1 (half_pos huc_pos)
    let δ := b / 2; have hδ0 : 0 < δ := half_pos hb
    have hδε : δ ≤ ε := (half_lt_self hb).le.trans (min_le_left _ _)
    have hsup_δ := hsmall δ hδ0 ((half_lt_self hb).trans_le ((min_le_left _ _).trans hε.2))
      (((half_lt_self hb).trans_le (min_le_right _ _)).trans (half_lt_self huc_pos))
    have := isProbabilityMeasure_perturbMeasure hε.1.le hε.2
    have := isProbabilityMeasure_perturbMeasure hδ0.le (hδε.trans hε.2)
    refine (dichotomy_subcritical_supercritical (perturbMeasure μ ε)).resolve_left fun hsub_ε ↦ ?_
    rw [← perturbMeasure_trans hδ0.le hδε hε.2] at hsub_ε
    have hsub_δ := isSubcritical_of_isSubcritical_perturbMeasure (sub_nonneg.mpr hδε)
      (by rw [perturbMeasure_real_zero (hδε.trans hε.2)]; linarith [hε.2]) hsub_ε
    exact (isSubcritical_iff_not_isSupercritical (perturbMeasure μ δ)).mp hsub_δ hsup_δ
  · by_contra hne
    have hpar_gt : 1 < subcritParam μ tc := lt_of_le_of_ne
      ((subcritParam_ge_one_iff hkern ⟨hstar.pos.le, le_rfl⟩).mpr hthr) fun h1 ↦
      hne ((subcritParam_eq_one_iff hkern ⟨hstar.pos.le, le_rfl⟩).mp h1.symm)
    have htend_sub : Tendsto (subcritParam μ) (𝓝[<] tc) (𝓝 (subcritParam μ tc)) :=
      (continuousOn_subcritParam hkern tc ⟨hstar.pos.le, le_rfl⟩).tendsto.mono_left <|
        nhdsWithin_le_iff.mpr <| by
          filter_upwards [Ioo_mem_nhdsLT hstar.pos] with z hz using ⟨hz.1.le, hz.2.le⟩
    obtain ⟨t₁, ht₁_gt1, ht₁_Ioo⟩ := ((htend_sub.eventually (Ioi_mem_nhds hpar_gt)).and
      (Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < tc))).exists
    have ht₁_pos : 0 < t₁ := by linarith [ht₁_Ioo.1]
    have hser1 := hstar.hasSecondDerivSeriesAt.mono ht₁_pos.le ht₁_Ioo.2.le
    have := hser1.continuousOn_pgfVal ht₁_pos.le
    have := hser1.continuousOn_pgfDerivVal ht₁_pos.le
    have := hser1.continuousOn_pgfSecondDerivVal
    have hc_disc : ContinuousOn (starDisc μ) (Icc 0 t₁) := by
      rw [funext (starDisc_def μ)]; fun_prop
    obtain ⟨tmin, htmin_Icc, htmin_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁_pos.le) hc_disc
    let m := starDisc μ tmin
    have hm_pos : 0 < m := hstar.starDisc_pos ⟨htmin_Icc.1, htmin_Icc.2.trans_lt ht₁_Ioo.2⟩
    let R (t : ℝ) := 4 * (pgfVal μ t - t * pgfDerivVal μ t) +
      t ^ 2 * (t - 1) * pgfSecondDerivVal μ t
    obtain ⟨tmax, _, htmax_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁_pos.le)
      (by dsimp [R]; fun_prop : ContinuousOn R (Icc 0 t₁))
    let K := max (R tmax) 1; have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
    let u₁ := pgfVal μ t₁ - t₁ * pgfDerivVal μ t₁
    let v₁ := 2 * pgfVal μ t₁ - t₁ * pgfDerivVal μ t₁
    have hv₁_pos := hkern.two_pgfVal_sub_mul_deriv_pos ⟨ht₁_pos.le, ht₁_Ioo.2.le⟩
    let φ (s : ℝ) := t₁ * (u₁ - s) / (v₁ + s * (t₁ - 2))
    have hcφ : ContinuousAt φ 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by dsimp [v₁]; linarith)
    have hφ0 : 1 < φ 0 := by simpa [φ, u₁, v₁, subcritParam_def] using ht₁_gt1
    obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
      Metric.eventually_nhds_iff.mp (hcφ.eventually (Ioi_mem_nhds hφ0))
    let bd := min (min (μ.real {0}) uc) (min (m / K) δ₁)
    have hbd_pos : 0 < bd :=
      lt_min (lt_min hstar.mu_zero_pos huc_pos) (lt_min (div_pos hm_pos hK_pos) hδ₁_pos)
    let ε := bd / 2; have hε_pos : 0 < ε := half_pos hbd_pos
    have hε_lt_bd : ε < bd := half_lt_self hbd_pos
    have hε_mu : ε < μ.real {0} :=
      (hε_lt_bd.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have hε_uc : ε < uc := (hε_lt_bd.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hε_mK : ε < m / K := (hε_lt_bd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hε_δ₁ : ε < δ₁ := (hε_lt_bd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    obtain ⟨tc_ε, htc_ε, hstar_ε⟩ :=
      exists_critTime_perturbMeasure_lt hstar (by linarith) hε_pos hε_mu hε_uc
    have hdisc_pos_t₁ : ∀ t ∈ Icc 0 t₁, 0 < starDisc (perturbMeasure μ ε) t := fun t ht ↦ by
      obtain ⟨_, _, _, _, _, hdisc_t⟩ := perturbMeasure_pgf_evals hε_pos.le hε_mu.le ht.1
        (hstar.hasSecondDerivSeriesAt.mono ht.1 (ht.2.trans ht₁_Ioo.2.le))
      have hm_le : m ≤ starDisc μ t := htmin_min ht
      have hεK : ε * K < m := (lt_div_iff₀ hK_pos).mp hε_mK
      have hmul : ε * R t ≤ ε * K :=
        mul_le_mul_of_nonneg_left ((htmax_max ht).trans (le_max_left _ _)) hε_pos.le
      rw [hdisc_t]; dsimp [R] at hmul; nlinarith [sq_nonneg ε]
    have ht₁_lt_tcε : t₁ < tc_ε := by
      by_contra! hle; exact (hdisc_pos_t₁ tc_ε ⟨htc_ε.1.le, hle⟩).ne' hstar_ε.starDisc_eq_zero
    have hpar_t₁_gt : 1 < subcritParam (perturbMeasure μ ε) t₁ := by
      obtain ⟨_, _, hG'_t₁, hG_t₁, hu_t₁, _⟩ := perturbMeasure_pgf_evals hε_pos.le hε_mu.le
        ht₁_pos.le hser1
      have hφ_eq : subcritParam (perturbMeasure μ ε) t₁ = φ ε := by
        rw [subcritParam_def, hu_t₁, hG_t₁, hG'_t₁]; dsimp [φ, u₁, v₁]; congr 1; ring
      rw [hφ_eq]; exact hδ₁_spec (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_δ₁)
    have hkε := hstar_ε.hasSubcriticalKernel
    have hpar_tcε_gt := hpar_t₁_gt.trans <| strictMonoOn_subcritParam hkε
      ⟨ht₁_pos.le, ht₁_lt_tcε.le⟩ ⟨htc_ε.1.le, le_rfl⟩ ht₁_lt_tcε
    have := isProbabilityMeasure_perturbMeasure hε_pos.le hε_mu.le
    have hsub_ε := (isSubcritical_iff_threshold
      (perturbMeasure_standing hε_pos.le hε_mu.le hμ) hstar_ε).mpr
      ((subcritParam_ge_one_iff hkε ⟨htc_ε.1.le, le_rfl⟩).mp hpar_tcε_gt.le)
    exact (isSubcritical_iff_not_isSupercritical (perturbMeasure μ ε)).mp hsub_ε
      (hall ε ⟨hε_pos, hε_mu.le⟩)
/-- Counterexample showing that subcriticality of `μ` cannot be omitted from the perturbation
characterization of criticality: `binary0kMeasure 2 1` satisfies `HasCriticalTime` and all its
positive perturbations are supercritical, yet `(tc - 2) * G(tc) ≠ tc * (tc - 1) * G'(tc)`. -/
theorem criticality_lemma_supercritical_counterexample :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (tc : ℝ),
      μ.real {0} + μ.real {1} < 1 ∧ HasCriticalTime μ tc ∧
        (∀ ε ∈ Set.Ioc 0 (μ.real {0}), IsSupercritical (perturbMeasure μ ε)) ∧
        (tc - 2) * pgfVal μ tc ≠ tc * (tc - 1) * pgfDerivVal μ tc := by
  let μ := binary0kMeasure 2 1; let tc := Real.sqrt ((2 - 1) / (3 * 1))
  have hαI : (1 : ℝ) ∈ Icc 0 (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hαO : (1 : ℝ) ∈ Ioo 0 (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_binary0kMeasure (by omega) hαI
  have hstand : μ.real {0} + μ.real {1} < 1 :=
    binary0kMeasure_standing le_rfl ⟨by norm_num, by norm_num⟩
  have hstar : HasCriticalTime μ tc := hasCriticalTime_binary0kMeasure_two hαO
  have hnsub : ¬IsSubcritical μ := by
    rw [isSubcritical_iff_threshold hstand hstar, threshold_binary0kMeasure_two_iff hαO]; norm_num
  refine ⟨μ, hprob, tc, hstand, hstar, fun ε hε ↦ ?_, fun heq ↦ ?_⟩
  · have := isProbabilityMeasure_perturbMeasure hε.1.le hε.2
    exact (dichotomy_subcritical_supercritical (perturbMeasure μ ε)).resolve_left fun hsub_ε ↦
      hnsub (isSubcritical_of_isSubcritical_perturbMeasure hε.1.le hε.2 hsub_ε)
  · have h1 := (threshold_eq_binary0kMeasure_two_iff hαO).mp heq.symm; norm_num at h1

/-! ### 4. Critical Computations, `p_∘ > 1 / 2`, and White Void Clusters -/
private lemma lagrangePsi_eq_of_threshold_eq {μ : Measure ℕ} {t : ℝ} (ht1 : 1 < t)
    (hG : pgfVal μ t ≠ 0) (hcrit : (t - 2) * pgfVal μ t = t * (t - 1) * pgfDerivVal μ t) :
    lagrangePsi μ t = t ^ 2 / (4 * (t - 1) * pgfVal μ t) := by
  rw [lagrangePsi_def, div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hG))
    (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith : t - 1 ≠ 0)) hG)]
  linear_combination 4 * t * pgfVal μ t * hcrit
/-- **Critical computations**: if `μ` satisfies `μ({0}) + μ({1}) < 1`, has critical time `tc`
(`HasCriticalTime μ tc`), and attains `(tc - 2) * G(tc) = tc * (tc - 1) * G'(tc)`, then a.s. the
root is empty or in a finite occupied cluster, `p_∘ = x_c = tc^2 / (4 (tc - 1) G(tc))`, and
`p_• = √(p_∘ / μ({0})) - p_∘`. -/
theorem critical_computations {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ} (hstar : HasCriticalTime μ tc)
    (hcrit : (tc - 2) * pgfVal μ tc = tc * (tc - 1) * pgfDerivVal μ tc) :
    (∀ᵐ ω ∂parkingMeasure μ, IsVoid ω [] ∨ (IsOccupied ω [] ∧ (blackCluster ω []).Finite)) ∧
      voidProb μ = critRadius μ tc ∧ voidProb μ = tc ^ 2 / (4 * (tc - 1) * pgfVal μ tc) ∧
      zeroFluxClusterProb μ = Real.sqrt (voidProb μ / μ.real {0}) - voidProb μ := by
  have hsub : IsSubcritical μ := (isSubcritical_iff_threshold hμ hstar).mpr hcrit.symm.le
  have hkern := hstar.hasSubcriticalKernel
  have h2tc : 2 < tc := (two_lt_critTime_of_threshold hstar hcrit.symm.le).1
  have hae : ∀ᵐ ω ∂parkingMeasure μ,
      IsVoid ω [] ∨ (IsOccupied ω [] ∧ (blackCluster ω []).Finite) := by
    filter_upwards [no_infinite_black_cluster hμ hsub] with ω hfin
    rw [isVoid_def, isOccupied_def]; cases parkingVisits ω [] with
    | top => exact Or.inr ⟨by simp, hfin []⟩
    | coe k =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      exacts [Or.inl rfl, Or.inr ⟨Nat.cast_le.mpr hk, hfin []⟩]
  have hxc_pos := critRadius_pos hkern
  have hxc_eq1 : 1 = μ.real {0} * critRadius μ tc * (fptBoldZero μ (critRadius μ tc)) ^ 2 := by
    rw [mu0_mul_fptBoldZero_sq_eq_subcritParam_kernelY hkern ⟨hxc_pos.le, le_rfl⟩,
      kernelY_critRadius hkern, (subcritParam_eq_one_iff hkern ⟨hstar.pos.le, le_rfl⟩).mpr hcrit]
  have hp0_xc := (eq_voidProb_of_mu0_mul_fptBoldZero_sq_eq_one hμ hsub hxc_pos hxc_eq1).symm
  refine ⟨hae, hp0_xc, ?_, zeroFluxClusterProb_eq_sqrt_div_sub hμ hsub⟩
  rw [hp0_xc, critRadius_def]
  exact lagrangePsi_eq_of_threshold_eq (by linarith)
    (hstar.pgfVal_pos ⟨hstar.pos.le, le_rfl⟩).ne' hcrit
private lemma pgfVal_le_half_and_voidProb_ge {μ : Measure ℕ} [IsProbabilityMeasure μ] {T t : ℝ}
    (hkern : HasSubcriticalKernel μ T) (ht : t ∈ Icc 0 T) (ht2 : 2 < t)
    (hcrit : (t - 2) * pgfVal μ t = t * (t - 1) * pgfDerivVal μ t) :
    pgfVal μ t ≤ t / 2 ∧ t / (2 * (t - 1)) ≤ lagrangePsi μ t ∧ 1 / 2 < lagrangePsi μ t := by
  have h1t : 1 < t := by linarith
  have hcG : ContinuousOn (pgfVal μ) (Icc 1 t) :=
    (hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le).mono
      fun z hz ↦ ⟨by linarith [hz.1], hz.2.trans ht.2⟩
  have hdG : ∀ z ∈ Ioo 1 t, HasDerivAt (pgfVal μ) (pgfDerivVal μ z) z := fun z hz ↦
    hasDerivAt_pgfVal hkern.pos hkern.le_radius
      ⟨by linarith [hkern.pos, hz.1], hz.2.trans_le ht.2⟩
  obtain ⟨c, hcI, hc_eq⟩ := exists_hasDerivAt_eq_slope (pgfVal μ) (pgfDerivVal μ) h1t hcG hdG
  have hc0 : 0 ≤ c := by linarith [hcI.1]
  have hc_le : pgfDerivVal μ c ≤ pgfDerivVal μ t := by
    rw [pgfDerivVal_eq_tsum, pgfDerivVal_eq_tsum]
    exact (summable_pgfDeriv_of_ser2 hc0 (hcI.2.le.trans ht.2)
      hkern.hasSecondDerivSeriesAt).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hcI.2.le k)
        (mul_nonneg measureReal_nonneg (by positivity)))
      (summable_pgfDeriv_of_ser2 ht.1 ht.2 hkern.hasSecondDerivSeriesAt)
  have ht1_pos : 0 < t - 1 := by linarith
  have hdiff_le : pgfVal μ t - 1 ≤ (t - 1) * pgfDerivVal μ t := by
    rw [pgfVal_one] at hc_eq
    have hslope : pgfVal μ t - 1 = (t - 1) * pgfDerivVal μ c := by
      rw [hc_eq]; field_simp [ht1_pos.ne']
    nlinarith
  have hG_le : pgfVal μ t ≤ t / 2 := by
    linarith [mul_le_mul_of_nonneg_left hdiff_le (by linarith : 0 ≤ t), hcrit]
  have hG_pos := hkern.pgfVal_pos ht
  have hpsi_eq := lagrangePsi_eq_of_threshold_eq h1t hG_pos.ne' hcrit
  have hpsi_ge : t / (2 * (t - 1)) ≤ lagrangePsi μ t := by
    rw [hpsi_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 4 * (t - 1) * pgfVal μ t ≤ 2 * (t - 1) * t := by
      linarith [mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ 4 * (t - 1))]
    linarith [mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ t)]
  have hhalf_lt : 1 / 2 < t / (2 * (t - 1)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  exact ⟨hG_le, hpsi_ge, hhalf_lt.trans_le hpsi_ge⟩
/-- For any probability measure `μ` with `μ({0}) + μ({1}) < 1`, `HasSubcriticalKernel μ T`, and
`1 ≤ subcritParam μ T`, the root void probability strictly exceeds `1 / 2`. -/
theorem half_lt_voidProb_of_hasSubcriticalKernel {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) {T : ℝ} (hkern : HasSubcriticalKernel μ T)
    (hpar : 1 ≤ subcritParam μ T) : 1 / 2 < voidProb μ := by
  obtain ⟨t, ht, ht_eq, hx_pos, hf_eq, hsub⟩ := exists_unit_subcritParam_of_ge_one hkern hpar
  have hcrit := (subcritParam_eq_one_iff hkern ⟨ht.1.le, ht.2⟩).mp ht_eq
  have ht2 : 2 < t := two_lt_of_threshold hkern ht (pgfDerivVal_pos_of_exists_two_le
    hkern.hasSecondDerivSeriesAt ht (exists_two_le_of_standing hμ)) hcrit.symm.le
  rw [← eq_voidProb_of_mu0_mul_fptBoldZero_sq_eq_one hμ hsub hx_pos hf_eq]
  exact (pgfVal_le_half_and_voidProb_ge hkern ⟨ht.1.le, ht.2⟩ ht2 hcrit).2.2
/-- At criticality (`(tc - 2) * G(tc) = tc * (tc - 1) * G'(tc)`), `G(tc) ≤ tc / 2`,
`tc / (2 * (tc - 1)) ≤ voidProb μ`, and `1 / 2 < voidProb μ`. -/
theorem voidProb_ge_of_critical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ} (hstar : HasCriticalTime μ tc)
    (hcrit : (tc - 2) * pgfVal μ tc = tc * (tc - 1) * pgfDerivVal μ tc) :
    pgfVal μ tc ≤ tc / 2 ∧ tc / (2 * (tc - 1)) ≤ voidProb μ ∧ 1 / 2 < voidProb μ := by
  obtain ⟨_, hp0_xc, _, _⟩ := critical_computations hμ hstar hcrit
  rw [hp0_xc, critRadius_def]
  exact pgfVal_le_half_and_voidProb_ge hstar.hasSubcriticalKernel ⟨hstar.pos.le, le_rfl⟩
    (two_lt_critTime_of_threshold hstar hcrit.symm.le).1 hcrit
private lemma binary0k_two_crit_props :
    let μ := binary0kMeasure 2 (1 / 14); let tc := Real.sqrt ((2 - 1 / 14) / (3 * (1 / 14)))
    IsProbabilityMeasure μ ∧ μ.real {0} + μ.real {1} < 1 ∧ HasCriticalTime μ tc ∧
      (tc - 2) * pgfVal μ tc = tc * (tc - 1) * pgfDerivVal μ tc := by
  have hαI : (1 / 14 : ℝ) ∈ Icc 0 (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hαO : (1 / 14 : ℝ) ∈ Ioo 0 (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  exact ⟨isProbabilityMeasure_binary0kMeasure (by omega) hαI,
    binary0kMeasure_standing le_rfl ⟨by norm_num, by norm_num⟩,
    hasCriticalTime_binary0kMeasure_two hαO,
    ((threshold_eq_binary0kMeasure_two_iff hαO).mpr rfl).symm⟩
/-- Counterexample to the displayed critical bound `p_∘ ≥ 2 tc / (tc - 1)`: for the critical law
`binary0kMeasure 2 (1 / 14)`, `voidProb μ ≤ 1 < 2 * tc / (tc - 1)`. -/
theorem voidProb_printed_bound_counterexample :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (tc : ℝ),
      μ.real {0} + μ.real {1} < 1 ∧ HasCriticalTime μ tc ∧
        (tc - 2) * pgfVal μ tc = tc * (tc - 1) * pgfDerivVal μ tc ∧
        voidProb μ < 2 * tc / (tc - 1) := by
  obtain ⟨hprob, hstand, hstar, hcrit⟩ := binary0k_two_crit_props
  have h2tc := (two_lt_critTime_of_threshold hstar hcrit.symm.le).1
  have hp0_le1 : voidProb (binary0kMeasure 2 (1 / 14)) ≤ 1 := by
    rw [voidProb_def, visitProb_def]; exact measureReal_le_one
  have hgt2 : 2 < 2 * Real.sqrt ((2 - 1 / 14) / (3 * (1 / 14))) /
      (Real.sqrt ((2 - 1 / 14) / (3 * (1 / 14))) - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  exact ⟨_, hprob, _, hstand, hstar, hcrit, by linarith⟩
/-- In the subcritical regime under `HasCriticalTime μ tc` and `μ({0}) + μ({1}) < 1`,
`1 / 2 < voidProb μ`, `expectedVisits μ + expectedArrival μ < 1`, and
`expectedFlux μ + expectedArrival μ < 1 / 2`. -/
theorem half_lt_voidProb_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ} (hstar : HasCriticalTime μ tc)
    (hsub : IsSubcritical μ) :
    1 / 2 < voidProb μ ∧ expectedVisits μ + expectedArrival μ < 1 ∧
      expectedFlux μ + expectedArrival μ < 1 / 2 := by
  have hkern := hstar.hasSubcriticalKernel
  have hp0 := half_lt_voidProb_of_hasSubcriticalKernel hμ hkern
    ((subcritParam_ge_one_iff hkern ⟨hstar.pos.le, le_rfl⟩).mpr
      ((isSubcritical_iff_threshold hμ hstar).mp hsub))
  exact ⟨hp0, by linarith [expectedVisits_add_expectedArrival hsub],
    by linarith [expectedFlux_add_expectedArrival hsub]⟩
/-- Bienaymé–Galton–Watson offspring distribution of white clusters of void vertices, with
weights `p_•^2 / (p_∘ + p_•)^2`, `2 p_• p_∘ / (p_∘ + p_•)^2`, `p_∘^2 / (p_∘ + p_•)^2`. -/
noncomputable def whiteClusterOffspring (μ : Measure ℕ) : Measure ℕ :=
  ProbabilityTheory.binaryOffspringMeasure
    ((zeroFluxClusterProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
    (2 * zeroFluxClusterProb μ * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
    ((voidProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
/-- Definitional unfolding of `whiteClusterOffspring`. -/
theorem whiteClusterOffspring_def (μ : Measure ℕ) :
    whiteClusterOffspring μ = ProbabilityTheory.binaryOffspringMeasure
      ((zeroFluxClusterProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
      (2 * zeroFluxClusterProb μ * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
      ((voidProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2) := by rfl
private lemma whiteCluster_weights_props {μ : Measure ℕ} (hp0 : 0 < voidProb μ) :
    let s := voidProb μ + zeroFluxClusterProb μ
    0 < s ∧ 0 ≤ (zeroFluxClusterProb μ) ^ 2 / s ^ 2 ∧
      0 ≤ 2 * zeroFluxClusterProb μ * voidProb μ / s ^ 2 ∧ 0 < (voidProb μ) ^ 2 / s ^ 2 ∧
      (zeroFluxClusterProb μ) ^ 2 / s ^ 2 + 2 * zeroFluxClusterProb μ * voidProb μ / s ^ 2 +
        (voidProb μ) ^ 2 / s ^ 2 = 1 := by
  intro s; have hp1 : 0 ≤ zeroFluxClusterProb μ := by
    rw [zeroFluxClusterProb_def, visitProb_def]; exact measureReal_nonneg
  have hs : 0 < s := by dsimp [s]; linarith
  exact ⟨hs, by positivity, by positivity, by positivity, by dsimp [s]; field_simp [hs.ne']; ring⟩
private lemma isSubcritical_and_sum_le_one_of_voidProb_pos {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hp0 : 0 < voidProb μ) :
    IsSubcritical μ ∧ voidProb μ + zeroFluxClusterProb μ ≤ 1 := by
  have hsub := isSubcritical_of_prob_lt_top <| hp0.trans_le <| by
    rw [voidProb_def, visitProb_def]
    exact measureReal_mono fun _ hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; simp [hω]
  have hv := (hasSum_visitProb_of_isSubcritical hsub).summable
  have hle := hv.sum_le_tsum ({0, 1} : Finset ℕ) fun k _ ↦ by
    rw [visitProb_def]; exact measureReal_nonneg
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
    (hasSum_visitProb_of_isSubcritical hsub).tsum_eq, ← voidProb_def,
    ← zeroFluxClusterProb_def] at hle
  exact ⟨hsub, hle⟩
/-- Whenever `0 < voidProb μ`, `whiteClusterOffspring μ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_whiteClusterOffspring {μ : Measure ℕ} (hp0 : 0 < voidProb μ) :
    IsProbabilityMeasure (whiteClusterOffspring μ) := by
  obtain ⟨_, hq0, hq1, hq2, hsum⟩ := whiteCluster_weights_props hp0
  rw [whiteClusterOffspring_def]
  exact ProbabilityTheory.isProbabilityMeasure_binaryOffspringMeasure hq0 hq1 hq2.le hsum
/-- Whenever `0 < voidProb μ`, `offspringMean (whiteClusterOffspring μ)` equals
`2 * voidProb μ / (voidProb μ + zeroFluxClusterProb μ)`. -/
theorem offspringMean_whiteClusterOffspring {μ : Measure ℕ} (hp0 : 0 < voidProb μ) :
    ProbabilityTheory.offspringMean (whiteClusterOffspring μ) =
      2 * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) := by
  obtain ⟨hs, hq0, hq1, hq2, _⟩ := whiteCluster_weights_props hp0
  rw [whiteClusterOffspring_def, ProbabilityTheory.offspringMean_binaryOffspringMeasure hq0 hq1
    hq2.le]; field_simp [hs.ne']; ring
/-- Whenever `1 / 2 < voidProb μ`, `whiteClusterOffspring μ` is strictly supercritical. -/
theorem isSupercriticalOffspring_whiteClusterOffspring {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 1 / 2 < voidProb μ) :
    ProbabilityTheory.IsSupercriticalOffspring (whiteClusterOffspring μ) := by
  have hp0_pos : 0 < voidProb μ := by linarith
  obtain ⟨hs, hq0, hq1, hq2, hsum⟩ := whiteCluster_weights_props hp0_pos
  obtain ⟨_, hs_le1⟩ := isSubcritical_and_sum_le_one_of_voidProb_pos hp0_pos
  rw [whiteClusterOffspring_def]
  refine ProbabilityTheory.isSupercriticalOffspring_binaryOffspringMeasure hq0 hq1 hq2.le hsum ?_
  have hmean : 2 * zeroFluxClusterProb μ * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) ^ 2 +
      2 * ((voidProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2) =
      2 * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) := by field_simp [hs.ne']; ring
  rw [hmean, one_lt_div hs]; linarith
/-- Whenever `1 / 2 < voidProb μ`, the Bienaymé–Galton–Watson survival probability of a white
void cluster equals `1 - (p_• / p_∘)^2 > 0`. -/
theorem gwSurvivalProb_whiteClusterOffspring {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 1 / 2 < voidProb μ) :
    ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) =
      1 - (zeroFluxClusterProb μ / voidProb μ) ^ 2 ∧
      0 < ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) := by
  have hp0_pos : 0 < voidProb μ := by linarith
  have hp1_nn : 0 ≤ zeroFluxClusterProb μ := by
    rw [zeroFluxClusterProb_def, visitProb_def]; exact measureReal_nonneg
  obtain ⟨hs, hq0, hq1, hq2, hsum⟩ := whiteCluster_weights_props hp0_pos
  obtain ⟨_, hs_le1⟩ := isSubcritical_and_sum_le_one_of_voidProb_pos hp0_pos
  have hratio_lt1 : (zeroFluxClusterProb μ / voidProb μ) ^ 2 < 1 := pow_lt_one₀
    (div_nonneg hp1_nn hp0_pos.le) ((div_lt_one hp0_pos).mpr (by linarith)) two_ne_zero
  have hpos : 0 < 1 - (zeroFluxClusterProb μ / voidProb μ) ^ 2 := by linarith
  have heq : ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) =
      1 - (zeroFluxClusterProb μ / voidProb μ) ^ 2 := by
    rw [whiteClusterOffspring_def,
      ProbabilityTheory.gwSurvivalProb_binaryOffspringMeasure hq0 hq1 hq2 hsum]
    have hdiv : ((zeroFluxClusterProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2) /
        ((voidProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2) =
        (zeroFluxClusterProb μ / voidProb μ) ^ 2 := by field_simp [hs.ne', hp0_pos.ne']
    rw [hdiv, max_eq_right hpos.le]
  exact ⟨heq, heq ▸ hpos⟩
/-- In the subcritical regime (including criticality) under `μ({0}) + μ({1}) < 1` and
`HasCriticalTime μ tc`, `whiteClusterOffspring μ` is supercritical with positive survival
probability. -/
theorem isSupercriticalOffspring_whiteClusterOffspring_of_isSubcritical {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ}
    (hstar : HasCriticalTime μ tc) (hsub : IsSubcritical μ) :
    ProbabilityTheory.IsSupercriticalOffspring (whiteClusterOffspring μ) ∧
      0 < ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) := by
  have hp0 := (half_lt_voidProb_of_isSubcritical hμ hstar hsub).1
  exact ⟨isSupercriticalOffspring_whiteClusterOffspring hp0,
    (gwSurvivalProb_whiteClusterOffspring hp0).2⟩

/-! ### 5. End-to-End Phase Classifications of All Five Arrival Families -/
/-- The zero-arrival law `Measure.dirac 0` is subcritical for parking on `𝔹`. -/
theorem isSubcritical_dirac_zero : IsSubcritical (Measure.dirac 0) := by
  let ω₀ : Cfg := fun _ ↦ 0
  have hsh (b : Bool) : binShift [b] ω₀ = ω₀ := by ext u; simp [ω₀]
  have htrunc (k : ℕ) : parkingRootTrunc k ω₀ = 0 := by
    induction k with | zero => simp [ω₀] | succ _ ih => simp [parkingRootTrunc_succ, hsh, ih, ω₀]
  have hvis0 : parkingVisits ω₀ [] = 0 := le_antisymm (parkingVisits_def ω₀ [] ▸
    iSup_le fun n ↦ by simp [parkingVisitsTrunc_def, htrunc]) bot_le
  have h0_ae : ∀ᵐ k : ℕ ∂Measure.dirac 0, k = 0 := by
    rw [ae_iff, Measure.dirac_apply' _ .of_discrete]; simp
  have hae : ∀ᵐ ω ∂parkingMeasure (Measure.dirac 0), ∀ u : List Bool, ω u = 0 := ae_all_iff.mpr
    fun u ↦ (measurePreserving_eval_parkingMeasure (Measure.dirac 0) u).quasiMeasurePreserving.ae
      h0_ae
  let P := parkingMeasure (Measure.dirac 0); let S : Set Cfg := {ω | parkingVisits ω [] < ⊤}
  have hSm : MeasurableSet S :=
    measurable_parkingVisits [] (MeasurableSet.of_discrete (s := Iio ⊤))
  have hSc : P Sᶜ = 0 := ae_iff.mp (by
    filter_upwards [hae] with ω hω; change parkingVisits ω [] < ⊤
    rw [show ω = ω₀ from funext hω, hvis0]; exact ENat.natCast_lt_top 0)
  have hc := probReal_compl_eq_one_sub (μ := P) hSm
  rw [measureReal_def, hSc, ENNReal.toReal_zero] at hc
  exact isSubcritical_of_prob_lt_top (by linarith)
/-- Complete subcriticality classification for general binary `0/k` car arrivals (`2 ≤ k`,
`α ∈ [0, k]`): `binary0kMeasure k α` is subcritical if and only if `α ≤ binary0kCritAlpha k`. -/
theorem isSubcritical_binary0kMeasure_iff {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Icc 0 (k : ℝ)) :
    IsSubcritical (binary0kMeasure k α) ↔ α ≤ binary0kCritAlpha k := by
  have hαc := binary0kCritAlpha_mem_Ioo hk
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · rw [show binary0kMeasure k 0 = Measure.dirac 0 by simp [binary0kMeasure_def]]
    exact ⟨fun _ ↦ hαc.1.le, fun _ ↦ isSubcritical_dirac_zero⟩
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · have := isProbabilityMeasure_binary0kMeasure (by omega) hα
    have h0 : (binary0kMeasure k (k : ℝ)).real {0} = 0 := by
      rw [binary0kMeasure_real_zero hk hα, div_self (by exact_mod_cast (by omega : k ≠ 0)),
        sub_self]
    have h1 := binary0kMeasure_real_one (k : ℝ) hk
    have hnsub : ¬IsSubcritical (binary0kMeasure k (k : ℝ)) := fun hsub ↦
      (mu0_pos_of_isSubcritical (by linarith) hsub).ne' h0
    exact ⟨fun h ↦ (hnsub h).elim, fun hle ↦ absurd hle (not_le_of_gt hαc.2)⟩
  have := isProbabilityMeasure_binary0kMeasure (by omega) hα
  have hstand := binary0kMeasure_standing hk ⟨hα_pos, hα.2⟩
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [isSubcritical_iff_threshold hstand (hasCriticalTime_binary0kMeasure_two ⟨hα_pos, hα_lt⟩),
      threshold_binary0kMeasure_two_iff ⟨hα_pos, hα_lt⟩, binary0kCritAlpha_two]
  · rw [isSubcritical_iff_threshold hstand (hasCriticalTime_binary0kMeasure hk3 ⟨hα_pos, hα_lt⟩),
      threshold_binary0kMeasure_iff hk3 ⟨hα_pos, hα_lt⟩]
/-- Complete supercriticality classification for general binary `0/k` car arrivals (`2 ≤ k`,
`α ∈ [0, k]`): `binary0kMeasure k α` is supercritical if and only if `binary0kCritAlpha k < α`. -/
theorem isSupercritical_binary0kMeasure_iff {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hα : α ∈ Icc 0 (k : ℝ)) :
    IsSupercritical (binary0kMeasure k α) ↔ binary0kCritAlpha k < α := by
  have := isProbabilityMeasure_binary0kMeasure (by omega) hα
  rw [← not_iff_not, ← isSubcritical_iff_not_isSupercritical,
    isSubcritical_binary0kMeasure_iff hk hα, not_lt]
/-- Complete subcriticality classification for binary `0/2` car arrivals (`α ∈ [0, 2]`):
`binary0kMeasure 2 α` is subcritical if and only if `α ≤ 1 / 14`. -/
theorem isSubcritical_binary0kMeasure_two_iff {α : ℝ} (hα : α ∈ Icc 0 2) :
    IsSubcritical (binary0kMeasure 2 α) ↔ α ≤ 1 / 14 := by
  simpa [binary0kCritAlpha_two] using isSubcritical_binary0kMeasure_iff le_rfl hα
/-- Complete supercriticality classification for binary `0/2` car arrivals (`α ∈ [0, 2]`):
`binary0kMeasure 2 α` is supercritical if and only if `1 / 14 < α`. -/
theorem isSupercritical_binary0kMeasure_two_iff {α : ℝ} (hα : α ∈ Icc 0 2) :
    IsSupercritical (binary0kMeasure 2 α) ↔ 1 / 14 < α := by
  simpa [binary0kCritAlpha_two] using isSupercritical_binary0kMeasure_iff le_rfl hα
/-- Complete subcriticality classification for Poisson car arrivals: `poissonMeasure r` is
subcritical if and only if `(r : ℝ) ≤ 3 - 2 * √2`. -/
theorem isSubcritical_poissonMeasure_iff (r : ℝ≥0) :
    IsSubcritical (ProbabilityTheory.poissonMeasure r) ↔ (r : ℝ) ≤ 3 - 2 * Real.sqrt 2 := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with rfl | hr
  · rw [TauCeti.Probability.poissonMeasure_zero, NNReal.coe_zero]
    have hs2 : 2 * Real.sqrt 2 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ isSubcritical_dirac_zero⟩
  · rw [isSubcritical_iff_threshold (poissonMeasure_standing hr)
      (hasCriticalTime_poissonMeasure hr), threshold_poissonMeasure_iff hr]
/-- Complete supercriticality classification for Poisson car arrivals: `poissonMeasure r` is
supercritical if and only if `3 - 2 * √2 < (r : ℝ)`. -/
theorem isSupercritical_poissonMeasure_iff (r : ℝ≥0) :
    IsSupercritical (ProbabilityTheory.poissonMeasure r) ↔ 3 - 2 * Real.sqrt 2 < (r : ℝ) := by
  rw [← not_iff_not, ← isSubcritical_iff_not_isSupercritical, isSubcritical_poissonMeasure_iff,
    not_lt]
/-- Complete subcriticality classification for geometric car arrivals (`0 < q`):
`geometricMeasure q` is subcritical if and only if `1 - q ≤ 1 / 9`. -/
theorem isSubcritical_geometricMeasure_iff {q : unitInterval} (hq0 : 0 < (q : ℝ)) :
    IsSubcritical (ProbabilityTheory.geometricMeasure q) ↔ 1 - (q : ℝ) ≤ 1 / 9 := by
  rcases eq_or_lt_of_le q.2.2 with hq1 | hq1
  · have hq_eq : q = 1 := Subtype.ext hq1
    rw [hq_eq, TauCeti.Probability.geometricMeasure_one]; simp [isSubcritical_dirac_zero]
  · rw [isSubcritical_iff_threshold (geometricMeasure_standing hq0 hq1)
      (hasCriticalTime_geometricMeasure hq0 hq1), threshold_geometricMeasure_iff hq0 hq1]
/-- Complete supercriticality classification for geometric car arrivals (`0 < q`):
`geometricMeasure q` is supercritical if and only if `1 / 9 < 1 - q`. -/
theorem isSupercritical_geometricMeasure_iff {q : unitInterval} (hq0 : 0 < (q : ℝ)) :
    IsSupercritical (ProbabilityTheory.geometricMeasure q) ↔ 1 / 9 < 1 - (q : ℝ) := by
  rw [← not_iff_not, ← isSubcritical_iff_not_isSupercritical,
    isSubcritical_geometricMeasure_iff hq0, not_lt]
/-- Complete subcriticality classification for mean-`α` geometric car arrivals (`0 ≤ α`):
`geometricMeasure (geometricMeanParam α)` is subcritical if and only if `α ≤ 1 / 8`. -/
theorem isSubcritical_geometricMeanParam_iff {α : ℝ} (hα : 0 ≤ α) :
    IsSubcritical (ProbabilityTheory.geometricMeasure (geometricMeanParam α)) ↔ α ≤ 1 / 8 := by
  have hq0 : 0 < (geometricMeanParam α : ℝ) := by
    rw [coe_geometricMeanParam_of_nonneg hα]; positivity
  rw [isSubcritical_geometricMeasure_iff hq0, coe_geometricMeanParam_of_nonneg hα,
    show 1 - 1 / (1 + α) = α / (1 + α) by field_simp [(by positivity : 1 + α ≠ 0)]; ring,
    div_le_iff₀ (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Complete supercriticality classification for mean-`α` geometric car arrivals (`0 ≤ α`):
`geometricMeasure (geometricMeanParam α)` is supercritical if and only if `1 / 8 < α`. -/
theorem isSupercritical_geometricMeanParam_iff {α : ℝ} (hα : 0 ≤ α) :
    IsSupercritical (ProbabilityTheory.geometricMeasure (geometricMeanParam α)) ↔ 1 / 8 < α := by
  rw [← not_iff_not, ← isSubcritical_iff_not_isSupercritical,
    isSubcritical_geometricMeanParam_iff hα, not_lt]
/-- `nonGenericMeasure` is subcritical for parking on `𝔹`. -/
theorem isSubcritical_nonGenericMeasure : IsSubcritical nonGenericMeasure :=
  (isSubcritical_iff_threshold nonGenericMeasure_standing hasCriticalTime_nonGenericMeasure).mpr
    threshold_eq_nonGenericMeasure.symm.le
/-- Every mass-shift perturbation `perturbMeasure nonGenericMeasure ε` (`ε ∈ (0, μ({0})]`) is
supercritical, confirming criticality of `nonGenericMeasure` at `t_c = 3`. -/
theorem forall_perturbMeasure_isSupercritical_nonGenericMeasure :
    ∀ ε ∈ Set.Ioc 0 (nonGenericMeasure.real {0}),
      IsSupercritical (perturbMeasure nonGenericMeasure ε) :=
  (criticality_iff_forall_perturbMeasure_isSupercritical nonGenericMeasure_standing
    hasCriticalTime_nonGenericMeasure isSubcritical_nonGenericMeasure).mp
    threshold_eq_nonGenericMeasure
/-- `denseSubcritMeasure` is subcritical with `1 / 2 < voidProb denseSubcritMeasure`, despite
failing `HasCriticalTime`. -/
theorem isSubcritical_denseSubcritMeasure :
    IsSubcritical denseSubcritMeasure ∧ 1 / 2 < voidProb denseSubcritMeasure := by
  have hsub := (isSubcritical_iff_exists_pos_fptBoldZero_eq denseSubcritMeasure_standing).mpr
    exists_pos_fptBoldZero_eq_denseSubcritMeasure
  have hk := hasSubcriticalKernel_denseSubcritMeasure
  have hpar : 1 ≤ subcritParam denseSubcritMeasure 3 := by
    have heq := mu0_mul_critRadius_mul_fptBoldZero_sq_denseSubcritMeasure
    rw [mu0_mul_fptBoldZero_sq_eq_subcritParam_kernelY hk ⟨(critRadius_pos hk).le, le_rfl⟩,
      kernelY_critRadius hk] at heq; linarith
  exact ⟨hsub, half_lt_voidProb_of_hasSubcriticalKernel denseSubcritMeasure_standing hk hpar⟩
/-- Joint intended-domain non-vacuity check: `binary0kMeasure 2 (1 / 14)` jointly satisfies
`IsProbabilityMeasure`, `μ({0}) + μ({1}) < 1`, `HasCriticalTime μ tc`, criticality equality,
`IsSubcritical μ`, `1 / 2 < voidProb μ`, and `0 < gwSurvivalProb (whiteClusterOffspring μ)`. -/
theorem exists_critical_parking_model :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (tc : ℝ),
      μ.real {0} + μ.real {1} < 1 ∧ HasCriticalTime μ tc ∧
        (tc - 2) * pgfVal μ tc = tc * (tc - 1) * pgfDerivVal μ tc ∧ IsSubcritical μ ∧
        1 / 2 < voidProb μ ∧ 0 < ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) := by
  obtain ⟨hprob, hstand, hstar, hcrit⟩ := binary0k_two_crit_props
  have hsub := (isSubcritical_iff_threshold hstand hstar).mpr hcrit.symm.le
  have hp0 := (voidProb_ge_of_critical hstand hstar hcrit).2.2
  exact ⟨_, hprob, _, hstand, hstar, hcrit, hsub, hp0,
    (gwSurvivalProb_whiteClusterOffspring hp0).2⟩
end Papers.arxiv_2205_15932
