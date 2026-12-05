module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2211_07694.PartialOT
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Weak Stability of Worst-Case Spectral Risk Measures

This module formalizes the first part of Section 6 (Proposition 29) of Ennaji–Mérigot–Nenna–Pass,
establishing weak-convergence stability of the maximal spectral risk value and of maximizing
multi-marginal couplings on Polish Borel spaces under standard Lean axioms, together with an
explicit counterexample showing why the marginal lower-bound integrability condition in
`arXiv:2211.07694v1` must be paired with convergence of the marginal integrals of the lower-bound
functions (as in Villani, *Optimal Transport: Old and New*, Theorem 5.20).

## Main declarations

* `Papers.«arxiv-2211.07694».prop29CounterexampleMarginal` and
  `Papers.«arxiv-2211.07694».counterexample_prop29_unbounded_below_marginal`: explicit genuine
  counterexample on `ℝ` (`d = 1`) satisfying all literal hypotheses of Proposition 29 in
  `arXiv:2211.07694v1` while every approximating maximal spectral risk equals `-1` and the limit
  maximal spectral risk equals `0`.
* `Papers.«arxiv-2211.07694».tendsto_maxSpectralRisk_of_tendsto`: convergence of maximal spectral
  risk values `maxSpectralRisk (α_seq k) (b_seq k) μ_seq_k → maxSpectralRisk α b μ` under weak
  convergence of marginals and spectral measures, uniform convergence `b_seq → b` with `b ≤ C`,
  and continuous lower-bound functions `u_j` whose marginal integrals converge.
* `Papers.«arxiv-2211.07694».isOptimalRiskCoupling_of_tendsto_subseq` and
  `Papers.«arxiv-2211.07694».exists_subseq_tendsto_isOptimalRiskCoupling`: relative compactness of
  sequences of maximizing couplings and optimality of every subsequential weak limit.
* `Papers.«arxiv-2211.07694».tendsto_maxSpectralRisk_and_isOptimalRiskCoupling_of_tendsto`:
  complete repaired Proposition 29 combining value convergence, subsequential limit optimality,
  and relative compactness of maximizers.
* `Papers.«arxiv-2211.07694».tendsto_maxSpectralRisk_of_bddBelow`: unconditional specialization
  when `b` is bounded both above and below (for instance on compact spaces), requiring no auxiliary
  lower-bound potentials `u_j`.

## Source correspondence

* Section 6 (Proposition 29 and Remark 30):
  `counterexample_prop29_unbounded_below_marginal`,
  `tendsto_maxSpectralRisk_of_tendsto`,
  `isOptimalRiskCoupling_of_tendsto_subseq`,
  `exists_subseq_tendsto_isOptimalRiskCoupling`,
  `tendsto_maxSpectralRisk_and_isOptimalRiskCoupling_of_tendsto`,
  `tendsto_maxSpectralRisk_of_bddBelow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Counterexample to literal Proposition 29 without marginal lower-bound convergence -/

private def prop29RawMeasure (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (((k : ℝ) + 2)⁻¹) • Measure.dirac ((k : ℝ) + 2)

private lemma prop29_weight_pos (k : ℕ) : 0 < ((k : ℝ) + 2)⁻¹ := by
  positivity

private lemma prop29_weight_le_one (k : ℕ) : ((k : ℝ) + 2)⁻¹ ≤ 1 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact inv_le_one_of_one_le₀ hk

private instance instIsProbabilityMeasureProp29Raw (k : ℕ) :
    IsProbabilityMeasure (prop29RawMeasure k) where
  measure_univ := by
    have hw0 : 0 ≤ ((k : ℝ) + 2)⁻¹ := (prop29_weight_pos k).le
    have hw1 : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := sub_nonneg.mpr (prop29_weight_le_one k)
    simp only [prop29RawMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add hw1 hw0, sub_add_cancel, ENNReal.ofReal_one]

/-- Sequence of probability measures `(1 - (k + 2)⁻¹) δ_0 + (k + 2)⁻¹ δ_{k + 2}` on `ℝ` converging
weakly to `δ_0` while carrying escaping negative first-moment mass `-1` against `t ↦ -|t|`. -/
def prop29CounterexampleMarginal (k : ℕ) : ProbabilityMeasure ℝ :=
  (prop29RawMeasure k).toProbabilityMeasure

/-- Underlying measure of `prop29CounterexampleMarginal k`. -/
theorem toMeasure_prop29CounterexampleMarginal (k : ℕ) :
    (prop29CounterexampleMarginal k : Measure ℝ) =
      ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (((k : ℝ) + 2)⁻¹) • Measure.dirac ((k : ℝ) + 2) := by
  unfold prop29CounterexampleMarginal
  rw [Measure.coe_toProbabilityMeasure]
  rfl

/-- `prop29CounterexampleMarginal k` converges weakly to `δ_0` as `k → ∞`. -/
theorem tendsto_prop29CounterexampleMarginal :
    Tendsto prop29CounterexampleMarginal atTop
      (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_int (k : ℕ) :
      ∫ x, f x ∂(prop29CounterexampleMarginal k : Measure ℝ) =
        (1 - ((k : ℝ) + 2)⁻¹) * f 0 + ((k : ℝ) + 2)⁻¹ * f ((k : ℝ) + 2) := by
    have hw0 : 0 ≤ ((k : ℝ) + 2)⁻¹ := (prop29_weight_pos k).le
    have hw1 : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := sub_nonneg.mpr (prop29_weight_le_one k)
    have hf_int1 : Integrable f (ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hf_int2 : Integrable f (ENNReal.ofReal (((k : ℝ) + 2)⁻¹) • Measure.dirac ((k : ℝ) + 2)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [toMeasure_prop29CounterexampleMarginal, integral_add_measure hf_int1 hf_int2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw0]
  have h_dirac : ∫ x, f x ∂((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) = f 0 := by
    rw [Measure.coe_toProbabilityMeasure]
    exact integral_dirac f 0
  rw [funext h_int, h_dirac]
  have h_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_rem : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ * (f ((k : ℝ) + 2) - f 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using h_inv.mul_const (2 * ‖f‖))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (prop29_weight_pos k)]
    refine mul_le_mul_of_nonneg_left ?_ (prop29_weight_pos k).le
    calc |f ((k : ℝ) + 2) - f 0|
        ≤ |f ((k : ℝ) + 2)| + |f 0| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ = 2 * ‖f‖ := by ring
  have h_eq : (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * f 0 + ((k : ℝ) + 2)⁻¹ * f ((k : ℝ) + 2)) =
      fun k : ℕ ↦ f 0 + ((k : ℝ) + 2)⁻¹ * (f ((k : ℝ) + 2) - f 0) := by
    ext k; ring
  rw [h_eq]
  simpa using tendsto_const_nhds.add h_rem

private lemma maxSpectralRisk_const_one_fin_one {ν : Fin 1 → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] {g : ℝ → ℝ} (hg : Measurable g) (hint : Integrable g (ν 0)) :
    maxSpectralRisk (fun _ ↦ (1 : ℝ)) (fun x : Fin 1 → ℝ ↦ g (x 0)) ν = ∫ t, g t ∂(ν 0) := by
  let b : (Fin 1 → ℝ) → ℝ := fun x ↦ g (x 0)
  have hb : Measurable b := hg.comp (measurable_pi_apply 0)
  have hval : ∀ {γ : Measure (Fin 1 → ℝ)}, TauCeti.Measure.IsMultiCoupling γ ν →
      Integrable b γ ∧ ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map b) =
        ∫ t, g t ∂(ν 0) := by
    intro γ hγ
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have _ : IsProbabilityMeasure (γ.map b) := by
      refine ⟨?_⟩
      rw [Measure.map_apply hb MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    have hb_int : Integrable b γ :=
      memLp_one_iff_integrable.mp (hγ.memLp_comp_eval 0 (memLp_one_iff_integrable.mpr hint))
    have hsrm : ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map b) = ∫ t, g t ∂(ν 0) := by
      rw [ProbabilityTheory.spectralRiskMeasure_const_one (γ.map b),
        integral_map (f := fun x : ℝ ↦ x) hb.aemeasurable aestronglyMeasurable_id]
      exact hγ.integral_comp_eval 0 hint.aestronglyMeasurable
    exact ⟨hb_int, hsrm⟩
  have hpi : TauCeti.Measure.IsMultiCoupling (Measure.pi ν) ν :=
    TauCeti.Measure.isMultiCoupling_pi ν
  rw [maxSpectralRisk_apply]
  have himg : ((fun γ ↦ ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map b)) ''
      {γ | TauCeti.Measure.IsMultiCoupling γ ν ∧ Integrable b γ}) = {∫ t, g t ∂(ν 0)} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨γ, ⟨hγ, _⟩, rfl⟩
      exact (hval hγ).2
    · rintro rfl
      exact ⟨Measure.pi ν, ⟨hpi, (hval hpi).1⟩, (hval hpi).2⟩
  rw [himg, csSup_singleton]

/-- **Counterexample to literal Proposition 29 (`arXiv:2211.07694v1`)**: on `X_1 = ℝ` (`d = 1`),
there exist weakly convergent marginals `μ_seq k 0 → μ 0 = δ_0`, constant continuous outputs
`b_seq k x = b x = -|x 0| ≤ 0`, a continuous lower-bound function `u 0 t = -|t|` integrable under
both `μ 0` and every `μ_seq k 0` with `∑ j, u j (x j) ≤ b x`, and constant normalized bounded
spectral functions `α_seq k = α = 1 ≤ 1` such that `maxSpectralRisk` equals `-1` for every `k : ℕ`
and `0` in the limit, so convergence of maximal spectral risk fails. -/
theorem counterexample_prop29_unbounded_below_marginal :
    let μ_seq : ℕ → Fin 1 → ProbabilityMeasure ℝ := fun k _ ↦ prop29CounterexampleMarginal k
    let μ : Fin 1 → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    let b_seq : ℕ → (Fin 1 → ℝ) → ℝ := fun _ x ↦ -|x 0|
    let b : (Fin 1 → ℝ) → ℝ := fun x ↦ -|x 0|
    let u : Fin 1 → ℝ → ℝ := fun _ t ↦ -|t|
    let α_seq : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    let α : ℝ → ℝ := fun _ ↦ 1
    (∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j))) ∧
    (∀ k, Continuous (b_seq k)) ∧ Continuous b ∧ TendstoUniformly b_seq b atTop ∧
    (∀ x, b x ≤ (0 : ℝ)) ∧
    (∀ j, Continuous (u j)) ∧ (∀ x, ∑ j : Fin 1, u j (x j) ≤ b x) ∧
    (∀ j, Integrable (u j) (μ j).toMeasure) ∧
    (∀ k j, Integrable (u j) (μ_seq k j).toMeasure) ∧
    (∀ k, IsNormalizedBoundedSpectrum (α_seq k)) ∧ IsNormalizedBoundedSpectrum α ∧
    (∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ (1 : ℝ)) ∧
    Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure) ∧
    (∀ k, maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure) = -1) ∧
    maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) = 0 ∧
    ¬ Tendsto (fun k ↦ maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure))
        atTop (𝓝 (maxSpectralRisk α b (fun j ↦ (μ j).toMeasure))) := by
  have hu_cont : Continuous (fun t : ℝ ↦ -|t|) := continuous_abs.neg
  have hu_int_seq : ∀ k : ℕ, Integrable (fun t : ℝ ↦ -|t|) (prop29CounterexampleMarginal k) := by
    intro k
    rw [toMeasure_prop29CounterexampleMarginal]
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hu_int_lim : Integrable (fun t : ℝ ↦ -|t|) (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by simp)
  have hα_norm : IsNormalizedBoundedSpectrum (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isNormalizedBoundedSpectrum_iff, isBoundedSpectralFunction_iff]
    exact ⟨⟨fun _ _ ↦ zero_le_one, monotoneOn_const⟩, by simp⟩
  have hval_seq : ∀ k : ℕ,
      maxSpectralRisk (fun _ ↦ (1 : ℝ)) (fun x : Fin 1 → ℝ ↦ -|x 0|)
        (fun _ ↦ (prop29CounterexampleMarginal k : Measure ℝ)) = -1 := by
    intro k
    rw [maxSpectralRisk_const_one_fin_one hu_cont.measurable (hu_int_seq k)]
    have hw0 : 0 ≤ ((k : ℝ) + 2)⁻¹ := (prop29_weight_pos k).le
    have hw1 : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := sub_nonneg.mpr (prop29_weight_le_one k)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hint1 : Integrable (fun t : ℝ ↦ -|t|)
        (ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable (fun t : ℝ ↦ -|t|)
        (ENNReal.ofReal (((k : ℝ) + 2)⁻¹) • Measure.dirac ((k : ℝ) + 2)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [toMeasure_prop29CounterexampleMarginal, integral_add_measure hint1 hint2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw0,
      abs_zero, neg_zero, mul_zero, zero_add, abs_of_pos hk_pos, mul_neg,
      inv_mul_cancel₀ hk_pos.ne']
  have hval_lim :
      maxSpectralRisk (fun _ ↦ (1 : ℝ)) (fun x : Fin 1 → ℝ ↦ -|x 0|)
        (fun _ ↦ ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)) = 0 := by
    simp only [Measure.coe_toProbabilityMeasure]
    rw [maxSpectralRisk_const_one_fin_one hu_cont.measurable hu_int_lim, integral_dirac,
      abs_zero, neg_zero]
  refine ⟨fun _ ↦ tendsto_prop29CounterexampleMarginal,
    fun _ ↦ hu_cont.comp (continuous_apply 0),
    hu_cont.comp (continuous_apply 0),
    Metric.tendstoUniformly_iff.mpr fun _ hε ↦ Filter.Eventually.of_forall fun _ _ ↦ by
      simpa using hε,
    fun x ↦ neg_nonpos.mpr (abs_nonneg _),
    fun _ ↦ hu_cont,
    fun x ↦ by simp,
    fun _ ↦ by simpa [Measure.coe_toProbabilityMeasure] using hu_int_lim,
    fun k _ ↦ hu_int_seq k,
    fun _ ↦ hα_norm,
    hα_norm,
    fun _ _ _ ↦ le_rfl,
    tendsto_const_nhds,
    hval_seq,
    hval_lim,
    ?_⟩
  change ¬ Tendsto (fun k : ℕ ↦ maxSpectralRisk (fun _ ↦ (1 : ℝ)) (fun x : Fin 1 → ℝ ↦ -|x 0|)
    (fun _ ↦ (prop29CounterexampleMarginal k : Measure ℝ))) atTop
    (𝓝 (maxSpectralRisk (fun _ ↦ (1 : ℝ)) (fun x : Fin 1 → ℝ ↦ -|x 0|)
      (fun _ ↦ ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ))))
  rw [funext hval_seq, hval_lim]
  intro h_tend
  have h_eq : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h_tend
  norm_num at h_eq

/-! ### 2. Tightness and weak limits of multi-marginal couplings on Polish spaces -/

private lemma isMultiCoupling_of_tendsto_probabilityMeasure {m : ℕ} {Y : Fin m → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ_seq : ℕ → ∀ i, ProbabilityMeasure (Y i)} {μ : ∀ i, ProbabilityMeasure (Y i)}
    (hμ : ∀ i, Tendsto (fun k ↦ μ_seq k i) atTop (𝓝 (μ i)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π_seq : ℕ → ProbabilityMeasure (∀ i, Y i)} {π : ProbabilityMeasure (∀ i, Y i)}
    (hπ_seq : ∀ n, TauCeti.Measure.IsMultiCoupling (π_seq n).toMeasure
      (fun i ↦ (μ_seq (φ n) i).toMeasure))
    (hπ_lim : Tendsto π_seq atTop (𝓝 π)) :
    TauCeti.Measure.IsMultiCoupling π.toMeasure (fun i ↦ (μ i).toMeasure) where
  marginal_eq i := by
    have hmap_lim :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous π_seq π hπ_lim (continuous_apply i)
    have hmap_eq : (fun n ↦ (π_seq n).map (Function.eval i)) = fun n ↦ μ_seq (φ n) i := by
      ext n : 1
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact (hπ_seq n).marginal_eq i
    rw [hmap_eq] at hmap_lim
    have h_lim_eq : π.map (Function.eval i) = μ i :=
      tendsto_nhds_unique hmap_lim ((hμ i).comp hφ)
    rw [← ProbabilityMeasure.toMeasure_map, h_lim_eq]

private lemma isTightMeasureSet_multiCoupling_seq {m : ℕ} {Y : Fin m → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ_seq : ℕ → ∀ i, ProbabilityMeasure (Y i)} {μ : ∀ i, ProbabilityMeasure (Y i)}
    (hμ : ∀ i, Tendsto (fun k ↦ μ_seq k i) atTop (𝓝 (μ i))) :
    IsTightMeasureSet
      {ν : Measure (∀ i, Y i) |
        ∃ π ∈ {π : ProbabilityMeasure (∀ i, Y i) |
          ∃ k : ℕ, TauCeti.Measure.IsMultiCoupling π.toMeasure (fun i ↦ (μ_seq k i).toMeasure)},
          (π : Measure (∀ i, Y i)) = ν} := by
  have htight_i : ∀ i, IsTightMeasureSet (Set.range fun k ↦ (μ_seq k i).toMeasure) :=
    fun i ↦ TauCeti.isTightMeasureSet_range_of_tendsto (hμ i)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hden_ne : ((m : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have hε' : 0 < ε / ((m : ℝ≥0∞) + 1) := ENNReal.div_pos hε.ne' hden_ne
  choose K hK_comp hK_le using fun i ↦
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (htight_i i)) _ hε'
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, ?_⟩
  rintro _ ⟨π, ⟨k, hπ⟩, rfl⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i : Fin m, Function.eval i ⁻¹' (K i)ᶜ := by
    intro x hx
    simpa only [Set.mem_pi, Set.mem_univ, true_implies, not_forall, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_compl_iff, Function.eval] using hx
  calc (π : Measure (∀ i, Y i)) (Set.univ.pi K)ᶜ
      ≤ ∑ i : Fin m, (π : Measure (∀ i, Y i)) (Function.eval i ⁻¹' (K i)ᶜ) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin m, ε / ((m : ℝ≥0∞) + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (Measure.le_map_apply (measurable_pi_apply i).aemeasurable _).trans ?_
        rw [hπ.marginal_eq i]
        exact hK_le i _ ⟨k, rfl⟩
    _ = (m : ℝ≥0∞) * (ε / ((m : ℝ≥0∞) + 1)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ ((m : ℝ≥0∞) + 1) * (ε / ((m : ℝ≥0∞) + 1)) :=
        mul_le_mul_of_nonneg_right le_self_add zero_le
    _ ≤ ε := ENNReal.mul_div_le

private lemma exists_subseq_tendsto_of_isMultiCoupling_tendsto {m : ℕ} {Y : Fin m → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ_seq : ℕ → ∀ i, ProbabilityMeasure (Y i)} {μ : ∀ i, ProbabilityMeasure (Y i)}
    (hμ : ∀ i, Tendsto (fun k ↦ μ_seq k i) atTop (𝓝 (μ i)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {π_seq : ℕ → ProbabilityMeasure (∀ i, Y i)}
    (hπ_seq : ∀ n, TauCeti.Measure.IsMultiCoupling (π_seq n).toMeasure
      (fun i ↦ (μ_seq (ψ n) i).toMeasure)) :
    ∃ (π_lim : ProbabilityMeasure (∀ i, Y i)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (π_seq ∘ φ) atTop (𝓝 π_lim) ∧
      TauCeti.Measure.IsMultiCoupling π_lim.toMeasure (fun i ↦ (μ i).toMeasure) := by
  let S : Set (ProbabilityMeasure (∀ i, Y i)) :=
    {π | ∃ k : ℕ, TauCeti.Measure.IsMultiCoupling π.toMeasure (fun i ↦ (μ_seq k i).toMeasure)}
  have hcomp : IsCompact (closure S) :=
    isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_multiCoupling_seq hμ)
  have hmem : ∀ n, π_seq n ∈ closure S :=
    fun n ↦ subset_closure ⟨ψ n, hπ_seq n⟩
  obtain ⟨π_lim, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
  exact ⟨π_lim, φ, hφ_mono, hφ_lim,
    isMultiCoupling_of_tendsto_probabilityMeasure hμ (hψ.comp hφ_mono).tendsto_atTop
      (fun n ↦ hπ_seq (φ n)) hφ_lim⟩

/-! ### 3. Simultaneous coordinate gluing and weak-convergence recovery plans -/

private lemma exists_joint_coupling_of_marginal_couplings {m : ℕ} [NeZero m] {Y : Fin m → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    {π₀ : Measure (∀ i, Y i)}
    (hπ₀ : TauCeti.Measure.IsMultiCoupling π₀ μ)
    {σ : ∀ i, Measure (Y i × Y i)} (hσ : ∀ i, TauCeti.IsCoupling (σ i) (μ i) (ν i)) :
    ∃ Ξ : Measure ((∀ i, Y i) × (∀ i, Y i)),
      TauCeti.IsCoupling Ξ π₀ Ξ.snd ∧
      TauCeti.Measure.IsMultiCoupling Ξ.snd ν ∧
      ∀ i, Ξ.map (fun p ↦ (p.1 i, p.2 i)) = σ i := by
  let Z := ∀ i : Fin m, Y i
  have _ : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure ⟨0, NeZero.pos m⟩
  have hglue_coord : ∀ i : Fin m, ∃ β : Measure (Z × Y i),
      β.fst = π₀ ∧ β.snd = ν i ∧ β.map (Prod.map (Function.eval i) id) = σ i := fun i ↦ by
    have _ : IsProbabilityMeasure (σ i) := (hσ i).isProbabilityMeasure
    have hdiag_meas : Measurable (fun x : Z ↦ (x, x i)) :=
      measurable_id.prodMk (measurable_pi_apply i)
    let α_i : Measure (Z × Y i) := π₀.map (fun x ↦ (x, x i))
    have hα_fst : α_i.fst = π₀ := by
      rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id
    have hα_snd : α_i.snd = (σ i).fst := by
      rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
      exact (hπ₀.marginal_eq i).trans (hσ i).fst_eq.symm
    obtain ⟨ω, hω₁, hω₂⟩ :=
      MeasureTheory.Measure.exists_glue_of_standardBorel_right α_i (σ i) hα_snd
    let β : Measure (Z × Y i) := ω.map (Prod.map id Prod.snd)
    have hβ_fst : β.fst = π₀ := by
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_snd)]
      have hcomp : (Prod.fst : Z × Y i → Z) ∘ Prod.map id Prod.snd =
          (Prod.fst : Z × Y i → Z) ∘ Prod.map id Prod.fst := rfl
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hω₁]
      exact hα_fst
    have hβ_snd : β.snd = ν i := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
      have hcomp : (Prod.snd : Z × Y i → Y i) ∘ Prod.map (id : Z → Z) Prod.snd =
          (Prod.snd : Y i × Y i → Y i) ∘ (Prod.snd : Z × (Y i × Y i) → Y i × Y i) := rfl
      rw [hcomp, ← Measure.map_map (measurable_snd : Measurable (Prod.snd : Y i × Y i → Y i))
        (measurable_snd : Measurable (Prod.snd : Z × (Y i × Y i) → Y i × Y i))]
      change ω.snd.snd = ν i
      rw [hω₂]
      exact (hσ i).snd_eq
    have hβ_pair : β.map (Prod.map (Function.eval i) id) = σ i := by
      rw [Measure.map_map ((measurable_pi_apply i).prodMap measurable_id)
        (measurable_id.prodMap measurable_snd)]
      have hclosed : IsClosed {p : Z × Y i | p.1 i = p.2} :=
        isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_snd
      have hα_ae : ∀ᵐ p ∂α_i, p.1 i = p.2 := by
        rw [ae_iff]
        change (π₀.map (fun x : Z ↦ (x, x i))) {p : Z × Y i | p.1 i = p.2}ᶜ = 0
        rw [Measure.map_apply hdiag_meas hclosed.measurableSet.compl,
          show (fun x : Z ↦ (x, x i)) ⁻¹' {p : Z × Y i | p.1 i = p.2}ᶜ = ∅ by ext x; simp,
          measure_empty]
      have hmp : MeasurePreserving (Prod.map (id : Z → Z) (Prod.fst : Y i × Y i → Y i)) ω α_i :=
        ⟨measurable_id.prodMap measurable_fst, hω₁⟩
      have hω_ae : (Prod.map (Function.eval i : Z → Y i) id ∘
          Prod.map (id : Z → Z) (Prod.snd : Y i × Y i → Y i)) =ᵐ[ω] Prod.snd := by
        filter_upwards [hmp.quasiMeasurePreserving.ae hα_ae] with q hq; exact Prod.ext hq rfl
      rw [Measure.map_congr hω_ae, ← Measure.snd, hω₂]
    exact ⟨β, hβ_fst, hβ_snd, hβ_pair⟩
  choose β hβ_fst hβ_snd hβ_pair using hglue_coord
  obtain ⟨Ξ, hΞ_fst, hΞ_proj⟩ :=
    MeasureTheory.Measure.exists_glue_pi_of_fst_eq (Y := Y) (ν := π₀) (π := β) hβ_fst
  refine ⟨Ξ, ⟨hΞ_fst, rfl⟩, ⟨fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [Measure.snd, Measure.map_map (measurable_pi_apply i) measurable_snd,
      show (Function.eval i : Z → Y i) ∘ (Prod.snd : Z × Z → Z) =
        (Prod.snd : Z × Y i → Y i) ∘ Prod.map id (Function.eval i) from rfl,
      ← Measure.map_map measurable_snd (measurable_id.prodMap (measurable_pi_apply i)), hΞ_proj i]
    exact hβ_snd i
  · rw [show (fun p : Z × Z ↦ (p.1 i, p.2 i)) =
        Prod.map (Function.eval i) id ∘ Prod.map id (Function.eval i) from rfl,
      ← Measure.map_map ((measurable_pi_apply i).prodMap measurable_id)
        (measurable_id.prodMap (measurable_pi_apply i)), hΞ_proj i, hβ_pair i]

private lemma min_one_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    min (∑ i ∈ s, f i) 1 ≤ ∑ i ∈ s, min (f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rcases le_total (f a) 1 with hfa | hfa
      · rw [min_eq_left hfa]
        calc min (f a + ∑ i ∈ s, f i) 1
            ≤ f a + min (∑ i ∈ s, f i) 1 := by
              rcases le_total (∑ i ∈ s, f i) 1 with hs | hs
              · rw [min_eq_left hs]
                exact min_le_left _ _
              · rw [min_eq_right hs]
                exact (min_le_right _ _).trans le_add_self
          _ ≤ f a + ∑ i ∈ s, min (f i) 1 := add_le_add le_rfl ih
      · rw [min_eq_right hfa]
        exact (min_le_right _ _).trans le_self_add

private lemma levyProkhorovEDist_le_of_lintegral_min_edist_lt {Z : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ξ : Measure (Z × Z)} (hΞ : TauCeti.IsCoupling Ξ μ ν) {ε : ℝ≥0∞}
    (hint : ∫⁻ z : Z × Z, min (edist z.1 z.2) 1 ∂Ξ < ε * ε) :
    levyProkhorovEDist μ ν ≤ ε := by
  have _ : IsProbabilityMeasure Ξ := hΞ.isProbabilityMeasure
  have hd_meas : Measurable (fun z : Z × Z ↦ min (edist z.1 z.2) 1) :=
    measurable_edist.min measurable_const
  refine levyProkhorovEDist_le_of_forall_le μ ν ε fun δ B hεδ hδtop hB ↦ ?_
  rcases le_or_gt 1 δ with h1δ | hδ1
  · calc μ B ≤ μ Set.univ := measure_mono (Set.subset_univ B)
      _ = 1 := measure_univ
      _ ≤ δ := h1δ
      _ ≤ ν (Metric.thickening δ.toReal B) + δ := le_add_self
  · have hδ0 : δ ≠ 0 := (pos_of_gt (lt_of_le_of_lt (bot_le : 0 ≤ ε) hεδ)).ne'
    have hδtop' : δ ≠ ⊤ := hδtop.ne
    have hεδsq : ε * ε < δ * δ := ENNReal.mul_lt_mul hεδ hεδ
    have hset_eq : {z : Z × Z | δ ≤ edist z.1 z.2} = {z : Z × Z | δ ≤ min (edist z.1 z.2) 1} := by
      ext z
      simp [le_min_iff, hδ1.le]
    have hbad : Ξ {z : Z × Z | δ ≤ edist z.1 z.2} ≤ δ := by
      rw [hset_eq]
      refine (meas_ge_le_lintegral_div hd_meas.aemeasurable hδ0 hδtop').trans ?_
      exact ((ENNReal.div_lt_iff (Or.inl hδ0) (Or.inl hδtop')).mpr (hint.trans hεδsq)).le
    refine (hΞ.measure_le_of_measure_setOf_le hbad hB).trans (add_le_add_left (measure_mono ?_) _)
    rintro y ⟨x, hx, hxy⟩
    rw [Metric.mem_thickening_iff_exists_edist_lt]
    exact ⟨x, hx, by rwa [edist_comm, ENNReal.ofReal_toReal hδtop']⟩

private lemma exists_multiCoupling_seq_tendsto {m : ℕ} [NeZero m] {Y : Fin m → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ_seq : ℕ → ∀ i, ProbabilityMeasure (Y i)} {μ : ∀ i, ProbabilityMeasure (Y i)}
    (hμ : ∀ i, Tendsto (fun k ↦ μ_seq k i) atTop (𝓝 (μ i)))
    (π₀ : ProbabilityMeasure (∀ i, Y i))
    (hπ₀ : TauCeti.Measure.IsMultiCoupling π₀.toMeasure (fun i ↦ (μ i).toMeasure)) :
    ∃ π_tilde : ℕ → ProbabilityMeasure (∀ i, Y i),
      (∀ k, TauCeti.Measure.IsMultiCoupling (π_tilde k).toMeasure
        (fun i ↦ (μ_seq k i).toMeasure)) ∧
      Tendsto π_tilde atTop (𝓝 π₀) := by
  let _ : ∀ i, MetricSpace (Y i) := fun i ↦ TopologicalSpace.metrizableSpaceMetric (Y i)
  let Z := ∀ i : Fin m, Y i
  let c_i (i : Fin m) : Y i × Y i → ℝ≥0∞ := fun q ↦ min (edist q.1 q.2) 1
  have hc_tend : ∀ i : Fin m,
      Tendsto (fun k ↦ TauCeti.transportCost (c_i i) (μ i).toMeasure (μ_seq k i).toMeasure)
        atTop (𝓝 0) := by
    intro i
    have h_raw := TauCeti.tendsto_transportCost_min_edist_rpow_of_tendsto_probabilityMeasure
      (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top (1 : ℝ≥0) (hμ i)
    refine h_raw.congr fun k ↦ ?_
    rw [TauCeti.transportCost_comm (fun x y ↦ by dsimp [c_i]; rw [edist_comm])]
    congr 1
    ext q
    simp [c_i]
  have hex_σ : ∀ (k : ℕ) (i : Fin m), ∃ σ : Measure (Y i × Y i),
      TauCeti.IsCoupling σ (μ i).toMeasure (μ_seq k i).toMeasure ∧
      ∫⁻ q, c_i i q ∂σ <
        TauCeti.transportCost (c_i i) (μ i).toMeasure (μ_seq k i).toMeasure +
          ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k i
    have htc_le : TauCeti.transportCost (c_i i) (μ i).toMeasure (μ_seq k i).toMeasure ≤ 1 := by
      have hprod : TauCeti.IsCoupling ((μ i).toMeasure.prod (μ_seq k i).toMeasure)
          (μ i).toMeasure (μ_seq k i).toMeasure :=
        ⟨Measure.fst_prod, Measure.snd_prod⟩
      refine (TauCeti.transportCost_le_lintegral hprod (c_i i)).trans ?_
      calc ∫⁻ q, c_i i q ∂((μ i).toMeasure.prod (μ_seq k i).toMeasure)
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((μ i).toMeasure.prod (μ_seq k i).toMeasure) :=
            lintegral_mono fun _ ↦ min_le_right _ _
        _ = 1 := by simp
    have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (by finiteness)
    exact TauCeti.transportCost_lt_iff.mp
      (ENNReal.lt_add_right (htc_le.trans_lt ENNReal.one_lt_top).ne hpos.ne')
  choose σ hσ_coup hσ_lt using hex_σ
  have hex_Ξ : ∀ k : ℕ, ∃ Ξ : Measure (Z × Z),
      TauCeti.IsCoupling Ξ π₀.toMeasure Ξ.snd ∧
      TauCeti.Measure.IsMultiCoupling Ξ.snd (fun i ↦ (μ_seq k i).toMeasure) ∧
      ∀ i, Ξ.map (fun p ↦ (p.1 i, p.2 i)) = σ k i :=
    fun k ↦ exists_joint_coupling_of_marginal_couplings hπ₀ (hσ_coup k)
  choose Ξ hΞ_coup hΞ_multi hΞ_pair using hex_Ξ
  let π_tilde : ℕ → ProbabilityMeasure Z := fun k ↦
    have _ : IsProbabilityMeasure (Ξ k).snd :=
      (hΞ_multi k).isProbabilityMeasure ⟨0, NeZero.pos m⟩
    (Ξ k).snd.toProbabilityMeasure
  refine ⟨π_tilde, fun k ↦ ?_, ?_⟩
  · have _ : IsProbabilityMeasure (Ξ k).snd :=
      (hΞ_multi k).isProbabilityMeasure ⟨0, NeZero.pos m⟩
    simpa [π_tilde, Measure.coe_toProbabilityMeasure] using hΞ_multi k
  · have h_lint_tend : Tendsto (fun k ↦ ∫⁻ p : Z × Z, min (edist p.1 p.2) 1 ∂(Ξ k))
        atTop (𝓝 0) := by
      have h_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        rw [ENNReal.tendsto_nhds_zero]; intro ε hε
        have htop : ε⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hε.ne'
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹.toReal
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hN
        have hk_gt : ε⁻¹ < (k : ℝ≥0∞) + 1 :=
          lt_of_eq_of_lt (ENNReal.ofReal_toReal htop).symm <| lt_trans
            (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hN_pos).mpr hN)
              ((ENNReal.ofReal_natCast N).le.trans (Nat.cast_le.mpr hk)))
            (ENNReal.lt_add_right (ENNReal.natCast_ne_top k) one_ne_zero)
        exact (ENNReal.inv_lt_inv.mpr hk_gt).le.trans (by rw [inv_inv])
      have h_sum_tend : Tendsto (fun k ↦ ∑ i : Fin m,
          (TauCeti.transportCost (c_i i) (μ i).toMeasure (μ_seq k i).toMeasure +
            ((k : ℝ≥0∞) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
          (hc_tend i).add h_inv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum_tend
        (fun _ ↦ zero_le) fun k ↦ ?_
      have hpt : ∀ p : Z × Z, min (edist p.1 p.2) 1 ≤
          ∑ i : Fin m, min (edist (p.1 i) (p.2 i)) 1 := fun p ↦ by
        have hed : edist p.1 p.2 ≤ ∑ i : Fin m, edist (p.1 i) (p.2 i) := by
          rw [edist_pi_def]
          exact Finset.sup_le fun i hi ↦
            Finset.single_le_sum (fun j _ ↦ (zero_le : 0 ≤ edist (p.1 j) (p.2 j))) hi
        exact (min_le_min_right 1 hed).trans (min_one_sum_le Finset.univ _)
      calc ∫⁻ p : Z × Z, min (edist p.1 p.2) 1 ∂(Ξ k)
          ≤ ∫⁻ p : Z × Z, (∑ i : Fin m, min (edist (p.1 i) (p.2 i)) 1) ∂(Ξ k) :=
            lintegral_mono hpt
        _ = ∑ i : Fin m, ∫⁻ p : Z × Z, min (edist (p.1 i) (p.2 i)) 1 ∂(Ξ k) :=
            lintegral_finsetSum Finset.univ fun i _ ↦
              (measurable_edist.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
                ((measurable_pi_apply i).comp measurable_snd))).min measurable_const
        _ = ∑ i : Fin m, ∫⁻ q : Y i × Y i, c_i i q ∂(σ k i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hmap_m : Measurable (fun p : Z × Z ↦ (p.1 i, p.2 i)) :=
                ((measurable_pi_apply i).comp measurable_fst).prodMk
                  ((measurable_pi_apply i).comp measurable_snd)
              rw [← hΞ_pair k i, lintegral_map (f := c_i i)
                (measurable_edist.min measurable_const) hmap_m]
        _ ≤ ∑ i : Fin m, (TauCeti.transportCost (c_i i) (μ i).toMeasure (μ_seq k i).toMeasure +
              ((k : ℝ≥0∞) + 1)⁻¹) := Finset.sum_le_sum fun i _ ↦ (hσ_lt k i).le
    have h_lp : Tendsto (fun k ↦ LevyProkhorov.ofMeasure (π_tilde k))
        atTop (𝓝 (LevyProkhorov.ofMeasure π₀)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let η : ℝ := min (ε / 2) (1 / 2)
      have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
      have hsq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal η * ENNReal.ofReal η :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη_pos).ne' (ENNReal.ofReal_pos.mpr hη_pos).ne'
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_lint_tend.eventually (Iio_mem_nhds hsq_pos))
      refine ⟨N, fun k hk ↦ ?_⟩
      have _ : IsProbabilityMeasure (Ξ k).snd :=
        (hΞ_multi k).isProbabilityMeasure ⟨0, NeZero.pos m⟩
      have hLP_edist : levyProkhorovEDist (π_tilde k : Measure Z) (π₀ : Measure Z) ≤
          ENNReal.ofReal η := by
        rw [levyProkhorovEDist_comm]
        exact levyProkhorovEDist_le_of_lintegral_min_edist_lt
          (by simpa [π_tilde, Measure.coe_toProbabilityMeasure] using hΞ_coup k) (hN k hk)
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP_edist).trans_lt <| by
        rw [ENNReal.toReal_ofReal hη_pos.le]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
    exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp h_lp

/-! ### 4. Repaired Proposition 29: Weak Stability of Values and Maximizing Couplings -/

private def augProbMarginals {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (μ : ∀ j, ProbabilityMeasure (X j)) :
    ∀ i : Fin (d + 1), ProbabilityMeasure (Fin.cases (motive := fun _ ↦ Type) ℝ X i) :=
  Fin.cases (motive := fun i ↦ ProbabilityMeasure (Fin.cases (motive := fun _ ↦ Type) ℝ X i))
    (spectralMeasure α).toProbabilityMeasure μ

private lemma toMeasure_augProbMarginals {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (μ : ∀ j, ProbabilityMeasure (X j)) :
    (fun i ↦ (augProbMarginals α μ i).toMeasure) = augMarginals α (fun j ↦ (μ j).toMeasure) := by
  ext i : 1
  refine Fin.cases ?_ ?_ i
  · rw [augMarginals_zero]
    exact Measure.coe_toProbabilityMeasure (spectralMeasure α)
  · intro j
    rw [augMarginals_succ]
    exact rfl

private lemma tendsto_augProbMarginals {d : ℕ} {X : Fin d → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure)) :
    ∀ i : Fin (d + 1),
      Tendsto (fun k ↦ augProbMarginals (α_seq k) (μ_seq k) i)
        atTop (𝓝 (augProbMarginals α μ i)) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact hspec
  · intro j
    exact hμ j

private lemma nonneg_and_ae_mem_Icc_spectralMeasure {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k))
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure)) :
    0 ≤ M ∧ (∀ k, ∀ᵐ r ∂(spectralMeasure (α_seq k)), r ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ᵐ r ∂(spectralMeasure α), r ∈ Set.Icc (0 : ℝ) M) := by
  have hM_nonneg : 0 ≤ M :=
    ((isBoundedSpectralFunction_iff.mp (hα_seq 0)).1 0 ⟨le_rfl, zero_le_one⟩).trans
      (hα_le 0 0 ⟨le_rfl, zero_le_one⟩)
  have hae_seq : ∀ k, ∀ᵐ r ∂(spectralMeasure (α_seq k)), r ∈ Set.Icc (0 : ℝ) M := by
    intro k
    rw [spectralMeasure_def]
    refine (ae_map_iff (hα_seq k).aemeasurable_restrict_Ioo measurableSet_Icc).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    have hm_icc := Set.Ioo_subset_Icc_self hm
    exact ⟨(isBoundedSpectralFunction_iff.mp (hα_seq k)).1 m hm_icc, hα_le k m hm_icc⟩
  have hae_lim : ∀ᵐ r ∂(spectralMeasure α), r ∈ Set.Icc (0 : ℝ) M := by
    rw [ae_iff]
    change (spectralMeasure α) (Set.Icc (0 : ℝ) M)ᶜ = 0
    have h_open : IsOpen (Set.Icc (0 : ℝ) M)ᶜ := isClosed_Icc.isOpen_compl
    have h_le := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hspec h_open
    have h_zero : ∀ k, ((spectralMeasure (α_seq k)).toProbabilityMeasure : Measure ℝ)
        (Set.Icc (0 : ℝ) M)ᶜ = 0 := by
      intro k
      rw [Measure.coe_toProbabilityMeasure]
      exact ae_iff.mp (hae_seq k)
    rw [Measure.coe_toProbabilityMeasure, funext h_zero, liminf_const] at h_le
    exact nonpos_iff_eq_zero.mp h_le
  exact ⟨hM_nonneg, hae_seq, hae_lim⟩

private lemma integrable_of_sum_le_and_le {d : ℕ} [NeZero d] {X : Fin d → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    [∀ j, SecondCountableTopology (X j)]
    {g : (∀ j, X j) → ℝ} (hg : Continuous g) {u : ∀ j, X j → ℝ}
    {ν : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (ν j)]
    (hu : ∀ j, Integrable (u j) (ν j)) {K₁ K₂ : ℝ}
    (hlo : ∀ x, (∑ j, u j (x j)) - K₁ ≤ g x) (hhi : ∀ x, g x ≤ K₂)
    {γ : Measure (∀ j, X j)} (hγ : TauCeti.Measure.IsMultiCoupling γ ν) :
    Integrable g γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hint_bound : Integrable (fun x : ∀ j, X j ↦ (|K₁| + |K₂|) + ∑ j, ‖u j (x j)‖) γ := by
    refine (integrable_const (|K₁| + |K₂|)).add ?_
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact memLp_one_iff_integrable.mp
      (hγ.memLp_comp_eval j (memLp_one_iff_integrable.mpr (hu j).norm))
  refine hint_bound.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hsum_neg : -(∑ j : Fin d, ‖u j (x j)‖) ≤ ∑ j : Fin d, u j (x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le (le_rfl)
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, ‖u j (x j)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  constructor
  · linarith [hlo x, le_abs_self K₁, abs_nonneg K₂]
  · linarith [hhi x, le_abs_self K₂, abs_nonneg K₁]

private lemma isProb_of_augMultiCoupling {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {α' : ℝ → ℝ} {ν : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals α' ν)) :
    IsProbabilityMeasure π := by
  have _ : IsProbabilityMeasure (augMarginals α' ν 0) := by
    rw [augMarginals_zero]; exact instIsProbabilityMeasureSpectralMeasure α'
  exact hπ.isProbabilityMeasure 0

section Prop29

variable {d : ℕ} {X : Fin d → Type}
  [∀ j, TopologicalSpace (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]

private lemma upper_semicontinuous_along_subseq [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop) {C : ℝ} (hb_upper : ∀ x, b x ≤ C)
    {u : ∀ j, X j → ℝ} (hb_lower : ∀ x, ∑ j, u j (x j) ≤ b x)
    (hu_int_lim : ∀ j, Integrable (u j) (μ j).toMeasure)
    (hu_int_seq : ∀ k j, Integrable (u j) (μ_seq k j).toMeasure)
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {π_sub : ℕ → ProbabilityMeasure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    {π_lim : ProbabilityMeasure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ_sub : ∀ n, TauCeti.Measure.IsMultiCoupling (π_sub n).toMeasure
      (augMarginals (α_seq (φ n)) (fun j ↦ (μ_seq (φ n) j).toMeasure)))
    (hπ_lim_coup : TauCeti.Measure.IsMultiCoupling π_lim.toMeasure
      (augMarginals α (fun j ↦ (μ j).toMeasure)))
    (hπ_tend : Tendsto π_sub atTop (𝓝 π_lim)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∫ z, effectiveSurplus (b_seq (φ n)) z ∂(π_sub n).toMeasure <
      ∫ z, effectiveSurplus b z ∂π_lim.toMeasure + δ := by
  obtain ⟨hM_nn, hae_seq, hae_lim⟩ := nonneg_and_ae_mem_Icc_spectralMeasure hα_seq hα_le hspec
  let Z := ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  let B_top : ℝ := M * max C 0
  let s_clamp : Z → ℝ := fun z ↦ max 0 (min (headCoord z) M) * min (b (tailCoords z)) C
  let c_top : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (B_top - s_clamp z)
  have hs_clamp_cont : Continuous s_clamp :=
    (continuous_const.max (continuous_headCoord.min continuous_const)).mul
      ((hb_cont.comp continuous_tailCoords).min continuous_const)
  have hc_top_lsc : LowerSemicontinuous c_top :=
    (ENNReal.continuous_ofReal.comp (continuous_const.sub hs_clamp_cont)).lowerSemicontinuous
  have h_nonneg_top : ∀ z : Z, 0 ≤ B_top - s_clamp z := fun z ↦ sub_nonneg.mpr <|
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_max_left _ _)) (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_right (max_le hM_nn (min_le_right _ _)) (le_max_right _ _))
  have hlint_eval : ∀ {α' : ℝ → ℝ} (hα' : IsBoundedSpectralFunction α')
      (hae' : ∀ᵐ r ∂(spectralMeasure α'), r ∈ Set.Icc (0 : ℝ) M)
      {ν : ∀ j, ProbabilityMeasure (X j)} (hu' : ∀ j, Integrable (u j) (ν j).toMeasure)
      {ρ : ProbabilityMeasure Z}
      (hρ : TauCeti.Measure.IsMultiCoupling ρ.toMeasure
        (augMarginals α' (fun j ↦ (ν j).toMeasure))),
      0 ≤ B_top - ∫ z, effectiveSurplus b z ∂ρ.toMeasure ∧
      ∫⁻ z, c_top z ∂ρ.toMeasure =
        ENNReal.ofReal (B_top - ∫ z, effectiveSurplus b z ∂ρ.toMeasure) := by
    intro α' hα' hae' ν hu' ρ hρ
    have hb_ρ : Integrable b (tailMarginal ρ.toMeasure) :=
      integrable_of_sum_le_and_le hb_cont hu' (K₁ := 0)
        (fun x ↦ by simpa using hb_lower x) hb_upper (isMultiCoupling_tailMarginal_aug hρ)
    have hsurp_ρ : Integrable (effectiveSurplus b) ρ.toMeasure :=
      integrable_effectiveSurplus hα' hb_cont.measurable hρ hb_ρ
    have hmp : MeasurePreserving headCoord ρ.toMeasure (spectralMeasure α') :=
      ⟨measurable_headCoord, by
        rw [headCoord_eq_eval]; exact (hρ.marginal_eq 0).trans (augMarginals_zero α' _)⟩
    have hae_eq : s_clamp =ᵐ[ρ.toMeasure] effectiveSurplus b := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hae'] with z hz
      dsimp only [s_clamp]
      rw [min_eq_left hz.2, max_eq_right hz.1, min_eq_left (hb_upper (tailCoords z)),
        effectiveSurplus_eq_mul]
    have hs_int : Integrable s_clamp ρ.toMeasure := hsurp_ρ.congr hae_eq.symm
    have hint_eq : ∫ z, (B_top - s_clamp z) ∂ρ.toMeasure =
        B_top - ∫ z, effectiveSurplus b z ∂ρ.toMeasure := by
      rw [integral_sub (integrable_const B_top) hs_int, integral_const, probReal_univ, one_smul,
        integral_congr_ae hae_eq]
    exact ⟨hint_eq ▸ integral_nonneg h_nonneg_top,
      hint_eq ▸ (ofReal_integral_eq_lintegral_ofReal ((integrable_const B_top).sub hs_int)
        (Filter.Eventually.of_forall h_nonneg_top)).symm⟩
  obtain ⟨_, hlint_lim⟩ := hlint_eval hα hae_lim hu_int_lim hπ_lim_coup
  have hev_b : ∀ᶠ n in atTop, ∫ z, effectiveSurplus b z ∂(π_sub n).toMeasure <
      ∫ z, effectiveSurplus b z ∂π_lim.toMeasure + δ / 2 := by
    let I_lim : ℝ := B_top - ∫ z, effectiveSurplus b z ∂π_lim.toMeasure
    rcases lt_or_ge (I_lim - δ / 2) 0 with hneg | hnonneg
    · exact Filter.Eventually.of_forall fun n ↦ by
        linarith [(hlint_eval (hα_seq (φ n)) (hae_seq (φ n)) (hu_int_seq (φ n)) (hπ_sub n)).1]
    · have hlt_ofReal : ENNReal.ofReal (I_lim - δ / 2) < ∫⁻ z, c_top z ∂π_lim.toMeasure := by
        rw [hlint_lim]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hliminf :=
        TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hc_top_lsc hπ_tend
      filter_upwards [Filter.eventually_lt_of_lt_liminf (hlt_ofReal.trans_le hliminf)] with n hn
      rw [(hlint_eval (hα_seq (φ n)) (hae_seq (φ n)) (hu_int_seq (φ n)) (hπ_sub n)).2] at hn
      linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp hn]
  let ε_u : ℝ := min 1 (δ / (2 * (M + 1)))
  have hε_u_pos : 0 < ε_u := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hev_unif : ∀ᶠ n in atTop, ∀ x, |b_seq (φ n) x - b x| < ε_u := by
    filter_upwards [hφ.tendsto_atTop.eventually
      (Metric.tendstoUniformly_iff.mp hb_unif ε_u hε_u_pos)] with n hn x
    have hnx := hn x; rwa [Real.dist_eq, abs_sub_comm] at hnx
  filter_upwards [hev_b, hev_unif] with n hn_b hn_u
  have hε1 : ε_u ≤ 1 := min_le_left _ _
  have hb_n_int : Integrable (b_seq (φ n)) (tailMarginal (π_sub n).toMeasure) :=
    integrable_of_sum_le_and_le (hb_cont_seq (φ n)) (hu_int_seq (φ n)) (K₁ := 1) (K₂ := C + 1)
      (fun x ↦ by linarith [(abs_lt.mp (hn_u x)).1, hb_lower x])
      (fun x ↦ by linarith [(abs_lt.mp (hn_u x)).2, hb_upper x])
      (isMultiCoupling_tailMarginal_aug (hπ_sub n))
  have hsurp_n : Integrable (effectiveSurplus (b_seq (φ n))) (π_sub n).toMeasure :=
    integrable_effectiveSurplus (hα_seq (φ n)) (hb_cont_seq (φ n)).measurable (hπ_sub n) hb_n_int
  have hsurp_base_n : Integrable (effectiveSurplus b) (π_sub n).toMeasure :=
    integrable_effectiveSurplus (hα_seq (φ n)) hb_cont.measurable (hπ_sub n)
      (integrable_of_sum_le_and_le hb_cont (hu_int_seq (φ n)) (K₁ := 0)
        (fun x ↦ by simpa using hb_lower x) hb_upper
        (isMultiCoupling_tailMarginal_aug (hπ_sub n)))
  have hmp_n : MeasurePreserving headCoord (π_sub n).toMeasure (spectralMeasure (α_seq (φ n))) :=
    ⟨measurable_headCoord, by
      rw [headCoord_eq_eval]; exact ((hπ_sub n).marginal_eq 0).trans (augMarginals_zero _ _)⟩
  have hdiff_le : ∫ z, effectiveSurplus (b_seq (φ n)) z ∂(π_sub n).toMeasure -
      ∫ z, effectiveSurplus b z ∂(π_sub n).toMeasure ≤ M * ε_u := by
    rw [← integral_sub hsurp_n hsurp_base_n]
    refine (integral_mono_ae (hsurp_n.sub hsurp_base_n) (integrable_const (M * ε_u)) ?_).trans
      (by simp)
    filter_upwards [hmp_n.quasiMeasurePreserving.ae (hae_seq (φ n))] with z hz
    simp only [Pi.sub_apply, effectiveSurplus_eq_mul, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hn_u _).le) hz.1).trans
      (mul_le_mul_of_nonneg_right hz.2 hε_u_pos.le)
  have hMε : M * ε_u < δ / 2 := by
    have hM1_pos : 0 < M + 1 := by linarith
    calc M * ε_u ≤ M * (δ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
      _ < (M + 1) * (δ / (2 * (M + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
      _ = δ / 2 := by field_simp [hM1_pos.ne']
  linarith

private lemma lower_semicontinuous_recovery [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop) {C : ℝ} (hb_upper : ∀ x, b x ≤ C)
    {u : ∀ j, X j → ℝ} (hu_cont : ∀ j, Continuous (u j))
    (hb_lower : ∀ x, ∑ j, u j (x j) ≤ b x)
    (hu_int_lim : ∀ j, Integrable (u j) (μ j).toMeasure)
    (hu_int_seq : ∀ k j, Integrable (u j) (μ_seq k j).toMeasure)
    (hu_tendsto : ∀ j, Tendsto (fun k ↦ ∫ x, u j x ∂(μ_seq k j).toMeasure)
      atTop (𝓝 (∫ x, u j x ∂(μ j).toMeasure)))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure))
    (π₀ : ProbabilityMeasure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i))
    (hπ₀ : TauCeti.Measure.IsMultiCoupling π₀.toMeasure
      (augMarginals α (fun j ↦ (μ j).toMeasure))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π_tilde : ℕ →
        ProbabilityMeasure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i),
      (∀ k, TauCeti.Measure.IsMultiCoupling (π_tilde k).toMeasure
        (augMarginals (α_seq k) (fun j ↦ (μ_seq k j).toMeasure))) ∧
      ∀ᶠ k in atTop, ∫ z, effectiveSurplus b z ∂π₀.toMeasure - δ <
          ∫ z, effectiveSurplus (b_seq k) z ∂(π_tilde k).toMeasure ∧
        Integrable (effectiveSurplus (b_seq k)) (π_tilde k).toMeasure := by
  obtain ⟨hM_nn, hae_seq, hae_lim⟩ := nonneg_and_ae_mem_Icc_spectralMeasure hα_seq hα_le hspec
  let Z := ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have hπ₀_aug : TauCeti.Measure.IsMultiCoupling π₀.toMeasure
      (fun i ↦ (augProbMarginals α μ i).toMeasure) := by
    rw [toMeasure_augProbMarginals]; exact hπ₀
  obtain ⟨π_tilde, hπ_tilde_aug, hπ_tilde_tend⟩ :=
    exists_multiCoupling_seq_tendsto (tendsto_augProbMarginals hμ hspec) π₀ hπ₀_aug
  have hπ_tilde_coup : ∀ k, TauCeti.Measure.IsMultiCoupling (π_tilde k).toMeasure
      (augMarginals (α_seq k) (fun j ↦ (μ_seq k j).toMeasure)) := fun k ↦ by
    have h := hπ_tilde_aug k; rwa [toMeasure_augProbMarginals] at h
  refine ⟨π_tilde, hπ_tilde_coup, ?_⟩
  have hne_X : ∀ j : Fin d, Nonempty (X j) := fun j ↦ by
    by_contra hem
    have _ : IsEmpty (X j) := not_nonempty_iff.mp hem
    have h1 : (μ j).toMeasure Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr ‹IsEmpty (X j)›, measure_empty] at h1
    exact zero_ne_one h1
  let x₀ : ∀ j : Fin d, X j := fun j ↦ Classical.choice (hne_X j)
  let u_pos (j : Fin d) (y : X j) : ℝ := max (u j y) 0
  let u_neg (j : Fin d) (y : X j) : ℝ := min (u j y) 0
  have hu_bdd : ∀ j : Fin d, ∃ U_j : ℝ, 0 ≤ U_j ∧ ∀ y : X j, u_pos j y ≤ U_j := fun j ↦ by
    classical
    let U_j : ℝ := max (C - ∑ l ∈ Finset.univ.erase j, u l (x₀ l)) 0
    refine ⟨U_j, le_max_right _ _, fun y ↦ max_le ?_ (le_max_right _ _)⟩
    let x := Function.update x₀ j y
    have hsum_eq : ∑ l : Fin d, u l (x l) = u j y + ∑ l ∈ Finset.univ.erase j, u l (x₀ l) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      exact congrArg₂ (· + ·) (by simp [x])
        (Finset.sum_congr rfl fun l hl ↦ by simp [x, Finset.ne_of_mem_erase hl])
    have hle := (hb_lower x).trans (hb_upper x)
    rw [hsum_eq] at hle
    exact (le_sub_iff_add_le.mpr hle).trans (le_max_left _ _)
  have hu_neg_tend : ∀ j : Fin d,
      Tendsto (fun k ↦ ∫ y, u_neg j y ∂(μ_seq k j).toMeasure)
        atTop (𝓝 (∫ y, u_neg j y ∂(μ j).toMeasure)) := fun j ↦ by
    obtain ⟨U_j, _, hUj_le⟩ := hu_bdd j
    let f_bcf :=
      BoundedContinuousFunction.mkOfBound ⟨u_pos j, (hu_cont j).max continuous_const⟩ (2 * U_j)
        (fun y₁ y₂ ↦ by
          dsimp only [ContinuousMap.coe_mk]
          have h0₁ : 0 ≤ u_pos j y₁ := le_max_right _ _
          have h0₂ : 0 ≤ u_pos j y₂ := le_max_right _ _
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hUj_le y₂], by linarith [hUj_le y₁]⟩)
    have hpos_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ j)) f_bcf
    have h_sub_tend := (hu_tendsto j).sub hpos_tend
    have hu_pos_int : ∀ (ν : Measure (X j)) [IsProbabilityMeasure ν], Integrable (u_pos j) ν :=
      fun ν _ ↦ (integrable_const U_j).mono' ((hu_cont j).max continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hUj_le y)
    have h_ident : ∀ (ν : Measure (X j)) [IsProbabilityMeasure ν], Integrable (u j) ν →
        ∫ y, u j y ∂ν - ∫ y, f_bcf y ∂ν = ∫ y, u_neg j y ∂ν := fun ν _ h_int_u ↦ by
      change ∫ y, u j y ∂ν - ∫ y, u_pos j y ∂ν = ∫ y, u_neg j y ∂ν
      rw [← integral_sub h_int_u (hu_pos_int ν)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [u_pos, u_neg]; linarith [max_add_min (u j y) 0])
    have h_seq_eq : (fun k ↦ ∫ y, u j y ∂(μ_seq k j).toMeasure -
        ∫ y, f_bcf y ∂(μ_seq k j).toMeasure) =
        fun k ↦ ∫ y, u_neg j y ∂(μ_seq k j).toMeasure :=
      funext fun k ↦ h_ident _ (hu_int_seq k j)
    rwa [h_seq_eq, h_ident _ (hu_int_lim j)] at h_sub_tend
  let r_real : Z → ℝ :=
    fun z ↦ max 0 (min (headCoord z) M) * b (tailCoords z) -
      M * ∑ j : Fin d, u_neg j (tailCoords z j)
  let c_low : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (r_real z)
  have hr_cont : Continuous r_real :=
    ((continuous_const.max (continuous_headCoord.min continuous_const)).mul
      (hb_cont.comp continuous_tailCoords)).sub (continuous_const.mul <|
      continuous_finsetSum Finset.univ fun j _ ↦
        ((hu_cont j).min continuous_const).comp ((continuous_apply j).comp continuous_tailCoords))
  have hc_low_lsc : LowerSemicontinuous c_low :=
    (ENNReal.continuous_ofReal.comp hr_cont).lowerSemicontinuous
  have hr_nonneg : ∀ z : Z, 0 ≤ r_real z := fun z ↦ by
    let w := max 0 (min (headCoord z) M)
    let S := ∑ j : Fin d, u_neg j (tailCoords z j)
    have hw0 : 0 ≤ w := le_max_left _ _
    have hwM : w ≤ M := max_le hM_nn (min_le_right _ _)
    have hS_nonpos : S ≤ 0 := Finset.sum_nonpos fun j _ ↦ min_le_right _ _
    have hS_le_b : S ≤ b (tailCoords z) :=
      (Finset.sum_le_sum fun j _ ↦ min_le_left _ _).trans (hb_lower (tailCoords z))
    have h1 := mul_le_mul_of_nonneg_right hwM (neg_nonneg.mpr hS_nonpos)
    have h2 : w * S ≤ w * b (tailCoords z) := mul_le_mul_of_nonneg_left hS_le_b hw0
    dsimp only [r_real]; linarith
  have hlint_low : ∀ {α' : ℝ → ℝ} (hα' : IsBoundedSpectralFunction α')
      (hae' : ∀ᵐ r ∂(spectralMeasure α'), r ∈ Set.Icc (0 : ℝ) M)
      {ν : ∀ j, ProbabilityMeasure (X j)} (hu' : ∀ j, Integrable (u j) (ν j).toMeasure)
      {ρ : ProbabilityMeasure Z}
      (hρ : TauCeti.Measure.IsMultiCoupling ρ.toMeasure
        (augMarginals α' (fun j ↦ (ν j).toMeasure))),
      0 ≤ ∫ z, effectiveSurplus b z ∂ρ.toMeasure -
            M * ∑ j : Fin d, ∫ y, u_neg j y ∂(ν j).toMeasure ∧
      ∫⁻ z, c_low z ∂ρ.toMeasure =
        ENNReal.ofReal (∫ z, effectiveSurplus b z ∂ρ.toMeasure -
          M * ∑ j : Fin d, ∫ y, u_neg j y ∂(ν j).toMeasure) := by
    intro α' hα' hae' ν hu' ρ hρ
    let γ_ρ : Measure (∀ j, X j) := tailMarginal ρ.toMeasure
    have hγ_ρ : TauCeti.Measure.IsMultiCoupling γ_ρ (fun j ↦ (ν j).toMeasure) :=
      isMultiCoupling_tailMarginal_aug hρ
    have hb_ρ : Integrable b γ_ρ :=
      integrable_of_sum_le_and_le hb_cont hu' (K₁ := 0)
        (fun x ↦ by simpa using hb_lower x) hb_upper hγ_ρ
    have hsurp_ρ : Integrable (effectiveSurplus b) ρ.toMeasure :=
      integrable_effectiveSurplus hα' hb_cont.measurable hρ hb_ρ
    have hu_neg_int : ∀ j : Fin d, Integrable (u_neg j) (ν j).toMeasure := fun j ↦ by
      obtain ⟨U_j, _, hUj_le⟩ := hu_bdd j
      have hu_pos_j : Integrable (u_pos j) (ν j).toMeasure :=
        (integrable_const U_j).mono' ((hu_cont j).max continuous_const).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hUj_le y)
      have heq : u_neg j = fun y ↦ u j y - u_pos j y :=
        funext fun y ↦ by dsimp only [u_pos, u_neg]; linarith [max_add_min (u j y) 0]
      rw [heq]; exact (hu' j).sub hu_pos_j
    have hu_neg_γ : ∀ j : Fin d, Integrable (fun x : ∀ l, X l ↦ u_neg j (x j)) γ_ρ :=
      fun j ↦ memLp_one_iff_integrable.mp
        (hγ_ρ.memLp_comp_eval j (memLp_one_iff_integrable.mpr (hu_neg_int j)))
    have hsum_γ_int : Integrable (fun x : ∀ l, X l ↦ ∑ j : Fin d, u_neg j (x j)) γ_ρ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hu_neg_γ j
    have hsum_map : Integrable (fun x : ∀ l, X l ↦ ∑ j : Fin d, u_neg j (x j))
        (ρ.toMeasure.map tailCoords) := by
      rwa [← tailMarginal_eq_map]
    have hsum_neg_int : Integrable (fun z : Z ↦ ∑ j : Fin d, u_neg j (tailCoords z j))
        ρ.toMeasure :=
      (integrable_map_measure hsum_map.aestronglyMeasurable
        measurable_tailCoords.aemeasurable).mp hsum_map
    have hsum_neg_val : ∫ z : Z, (∑ j : Fin d, u_neg j (tailCoords z j)) ∂ρ.toMeasure =
        ∑ j : Fin d, ∫ y, u_neg j y ∂(ν j).toMeasure := by
      have hpull : ∫ x, (∑ j : Fin d, u_neg j (x j)) ∂γ_ρ =
          ∫ z : Z, (∑ j : Fin d, u_neg j (tailCoords z j)) ∂ρ.toMeasure := by
        dsimp only [γ_ρ]
        rw [tailMarginal_eq_map, integral_map measurable_tailCoords.aemeasurable
          hsum_map.aestronglyMeasurable]
      rw [← hpull, integral_finsetSum Finset.univ fun j _ ↦ hu_neg_γ j]
      exact Finset.sum_congr rfl fun j _ ↦ hγ_ρ.integral_comp_eval j
        (hu_neg_int j).aestronglyMeasurable
    have hmp : MeasurePreserving headCoord ρ.toMeasure (spectralMeasure α') :=
      ⟨measurable_headCoord, by
        rw [headCoord_eq_eval]; exact (hρ.marginal_eq 0).trans (augMarginals_zero α' _)⟩
    have hae_r : r_real =ᵐ[ρ.toMeasure]
        fun z ↦ effectiveSurplus b z - M * ∑ j : Fin d, u_neg j (tailCoords z j) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hae'] with z hz
      dsimp only [r_real]
      rw [min_eq_left hz.2, max_eq_right hz.1, effectiveSurplus_eq_mul]
    have hr_int : Integrable r_real ρ.toMeasure :=
      (hsurp_ρ.sub (hsum_neg_int.const_mul M)).congr hae_r.symm
    have hr_val : ∫ z, r_real z ∂ρ.toMeasure =
        ∫ z, effectiveSurplus b z ∂ρ.toMeasure -
          M * ∑ j : Fin d, ∫ y, u_neg j y ∂(ν j).toMeasure := by
      rw [integral_congr_ae hae_r, integral_sub hsurp_ρ (hsum_neg_int.const_mul M),
        integral_const_mul, hsum_neg_val]
    exact ⟨hr_val ▸ integral_nonneg hr_nonneg,
      hr_val ▸ (ofReal_integral_eq_lintegral_ofReal hr_int
        (Filter.Eventually.of_forall hr_nonneg)).symm⟩
  obtain ⟨_, hlint_0⟩ := hlint_low hα hae_lim hu_int_lim hπ₀
  let R₀ : ℝ := ∫ z, effectiveSurplus b z ∂π₀.toMeasure -
    M * ∑ j : Fin d, ∫ y, u_neg j y ∂(μ j).toMeasure
  have hev_r : ∀ᶠ k in atTop, R₀ - δ / 3 < ∫ z, effectiveSurplus b z ∂(π_tilde k).toMeasure -
      M * ∑ j : Fin d, ∫ y, u_neg j y ∂(μ_seq k j).toMeasure := by
    rcases lt_or_ge (R₀ - δ / 3) 0 with hneg | hnonneg
    · exact Filter.Eventually.of_forall fun k ↦ by
        linarith [(hlint_low (hα_seq k) (hae_seq k) (hu_int_seq k) (hπ_tilde_coup k)).1]
    · have hlt_ofReal : ENNReal.ofReal (R₀ - δ / 3) < ∫⁻ z, c_low z ∂π₀.toMeasure := by
        rw [hlint_0]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hliminf :=
        TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hc_low_lsc hπ_tilde_tend
      filter_upwards [Filter.eventually_lt_of_lt_liminf (hlt_ofReal.trans_le hliminf)] with k hk
      rw [(hlint_low (hα_seq k) (hae_seq k) (hu_int_seq k) (hπ_tilde_coup k)).2] at hk
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp hk
  have hM_sum_tend : Tendsto
      (fun k ↦ M * ∑ j : Fin d, ∫ y, u_neg j y ∂(μ_seq k j).toMeasure)
      atTop (𝓝 (M * ∑ j : Fin d, ∫ y, u_neg j y ∂(μ j).toMeasure)) :=
    (tendsto_finsetSum Finset.univ fun j _ ↦ hu_neg_tend j).const_mul M
  have hev_u_neg : ∀ᶠ k in atTop,
      |(M * ∑ j : Fin d, ∫ y, u_neg j y ∂(μ_seq k j).toMeasure) -
        (M * ∑ j : Fin d, ∫ y, u_neg j y ∂(μ j).toMeasure)| < δ / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp hM_sum_tend (δ / 3) (by positivity)] with k hk
    rwa [Real.dist_eq] at hk
  let ε_u : ℝ := min 1 (δ / (3 * (M + 1)))
  have hε_u_pos : 0 < ε_u := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hev_unif : ∀ᶠ k in atTop, ∀ x, |b_seq k x - b x| < ε_u := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hb_unif ε_u hε_u_pos] with k hk x
    have hkx := hk x; rwa [Real.dist_eq, abs_sub_comm] at hkx
  filter_upwards [hev_r, hev_u_neg, hev_unif] with k hk_r hk_u hk_unif
  have hε1 : ε_u ≤ 1 := min_le_left _ _
  have hb_k_int : Integrable (b_seq k) (tailMarginal (π_tilde k).toMeasure) :=
    integrable_of_sum_le_and_le (hb_cont_seq k) (hu_int_seq k) (K₁ := 1) (K₂ := C + 1)
      (fun x ↦ by linarith [(abs_lt.mp (hk_unif x)).1, hb_lower x])
      (fun x ↦ by linarith [(abs_lt.mp (hk_unif x)).2, hb_upper x])
      (isMultiCoupling_tailMarginal_aug (hπ_tilde_coup k))
  have hsurp_k : Integrable (effectiveSurplus (b_seq k)) (π_tilde k).toMeasure :=
    integrable_effectiveSurplus (hα_seq k) (hb_cont_seq k).measurable (hπ_tilde_coup k) hb_k_int
  have hsurp_base_k : Integrable (effectiveSurplus b) (π_tilde k).toMeasure :=
    integrable_effectiveSurplus (hα_seq k) hb_cont.measurable (hπ_tilde_coup k)
      (integrable_of_sum_le_and_le hb_cont (hu_int_seq k) (K₁ := 0)
        (fun x ↦ by simpa using hb_lower x) hb_upper
        (isMultiCoupling_tailMarginal_aug (hπ_tilde_coup k)))
  have hmp_k : MeasurePreserving headCoord (π_tilde k).toMeasure (spectralMeasure (α_seq k)) :=
    ⟨measurable_headCoord, by
      rw [headCoord_eq_eval]; exact ((hπ_tilde_coup k).marginal_eq 0).trans (augMarginals_zero _ _)⟩
  have hdiff_le : ∫ z, effectiveSurplus b z ∂(π_tilde k).toMeasure -
      ∫ z, effectiveSurplus (b_seq k) z ∂(π_tilde k).toMeasure ≤ M * ε_u := by
    rw [← integral_sub hsurp_base_k hsurp_k]
    refine (integral_mono_ae (hsurp_base_k.sub hsurp_k) (integrable_const (M * ε_u)) ?_).trans
      (by simp)
    filter_upwards [hmp_k.quasiMeasurePreserving.ae (hae_seq k)] with z hz
    simp only [Pi.sub_apply, effectiveSurplus_eq_mul, ← mul_sub]
    have habs : b (tailCoords z) - b_seq k (tailCoords z) ≤ ε_u := by
      have h := le_abs_self (b (tailCoords z) - b_seq k (tailCoords z))
      rw [abs_sub_comm] at h; exact h.trans (hk_unif _).le
    exact (mul_le_mul_of_nonneg_left habs hz.1).trans (mul_le_mul_of_nonneg_right hz.2 hε_u_pos.le)
  have hMε : M * ε_u < δ / 3 := by
    have hM1_pos : 0 < M + 1 := by linarith
    calc M * ε_u ≤ M * (δ / (3 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
      _ < (M + 1) * (δ / (3 * (M + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
      _ = δ / 3 := by field_simp [hM1_pos.ne']
  have hu_diff := (abs_lt.mp hk_u).1
  refine ⟨?_, hsurp_k⟩
  dsimp only [R₀] at hk_r; linarith

/-- **Proposition 29, Part (a) (weak-convergence stability of maximal spectral risk)**: on Polish
Borel spaces `X j` (`d ≥ 1`), under weak convergence of marginals `μ_seq k j → μ j` and spectral
measures `spectralMeasure (α_seq k) → spectralMeasure α` with `α_seq k ≤ M`, uniform convergence
`b_seq → b` of continuous outputs with `b ≤ C`, and continuous lower-bound potentials `u j`
satisfying `∑ j, u j (x j) ≤ b x` and `∫ u j d(μ_seq k j) → ∫ u j d(μ j)`, the maximal spectral
risk values converge:
`maxSpectralRisk (α_seq k) (b_seq k) μ_seq_k → maxSpectralRisk α b μ`. -/
theorem tendsto_maxSpectralRisk_of_tendsto [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop) {C : ℝ} (hb_upper : ∀ x, b x ≤ C)
    {u : ∀ j, X j → ℝ} (hu_cont : ∀ j, Continuous (u j))
    (hb_lower : ∀ x, ∑ j, u j (x j) ≤ b x)
    (hu_int_lim : ∀ j, Integrable (u j) (μ j).toMeasure)
    (hu_int_seq : ∀ k j, Integrable (u j) (μ_seq k j).toMeasure)
    (hu_tendsto : ∀ j, Tendsto (fun k ↦ ∫ x, u j x ∂(μ_seq k j).toMeasure)
      atTop (𝓝 (∫ x, u j x ∂(μ j).toMeasure)))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure)) :
    Tendsto (fun k ↦ maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure))
      atTop (𝓝 (maxSpectralRisk α b (fun j ↦ (μ j).toMeasure))) := by
  obtain ⟨_, hae_seq, _⟩ := nonneg_and_ae_mem_Icc_spectralMeasure hα_seq hα_le hspec
  let Z := ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i
  have hb_int_lim : ∀ γ',
      TauCeti.Measure.IsMultiCoupling γ' (fun j ↦ (μ j).toMeasure) → Integrable b γ' :=
    fun _ hγ' ↦ integrable_of_sum_le_and_le hb_cont hu_int_lim (K₁ := 0)
      (fun x ↦ by simpa using hb_lower x) hb_upper hγ'
  have hval_lim_eq : multiOTSupValue (augMarginals α (fun j ↦ (μ j).toMeasure))
      (effectiveSurplus b) = maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) :=
    multiOTSupValue_eq_maxSpectralRisk hα hb_cont.measurable hb_int_lim
  obtain ⟨π_opt_lim, hopt_lim, _⟩ :=
    exists_isOptimalRiskCoupling hα hb_cont.upperSemicontinuous hb_upper hb_int_lim
  have hπ_opt_coup : TauCeti.Measure.IsMultiCoupling π_opt_lim
      (augMarginals α (fun j ↦ (μ j).toMeasure)) := (isOptimalMultiPlan_iff.mp hopt_lim).1
  have _ : IsProbabilityMeasure π_opt_lim := isProb_of_augMultiCoupling hπ_opt_coup
  have hsup_eq_opt : maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) =
      ∫ z, effectiveSurplus b z ∂π_opt_lim := by
    rw [← hval_lim_eq, multiOTSupValue_apply]
    obtain ⟨h_c, h_i, h_m⟩ := isOptimalMultiPlan_iff.mp hopt_lim
    refine le_antisymm (csSup_le ⟨_, ⟨π_opt_lim, ⟨h_c, h_i⟩, rfl⟩⟩ ?_)
      (le_csSup ⟨∫ z, effectiveSurplus b z ∂π_opt_lim, ?_⟩ ⟨π_opt_lim, ⟨h_c, h_i⟩, rfl⟩)
    · rintro _ ⟨π', ⟨hπ', hs'⟩, rfl⟩; exact h_m π' hπ' hs'
    · rintro _ ⟨π', ⟨hπ', hs'⟩, rfl⟩; exact h_m π' hπ' hs'
  have hev_k_good : ∀ᶠ k in atTop, (∀ x, |b_seq k x - b x| < 1) ∧
      (∀ γ', TauCeti.Measure.IsMultiCoupling γ' (fun j ↦ (μ_seq k j).toMeasure) →
        Integrable (b_seq k) γ') ∧
      multiOTSupValue (augMarginals (α_seq k) (fun j ↦ (μ_seq k j).toMeasure))
        (effectiveSurplus (b_seq k)) =
        maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure) := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hb_unif 1 zero_lt_one] with k hk
    have hk_abs : ∀ x, |b_seq k x - b x| < 1 := fun x ↦ by
      have h := hk x; rwa [Real.dist_eq, abs_sub_comm] at h
    have hk_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' (fun j ↦ (μ_seq k j).toMeasure) →
        Integrable (b_seq k) γ' := fun _ hγ' ↦
      integrable_of_sum_le_and_le (hb_cont_seq k) (hu_int_seq k) (K₁ := 1) (K₂ := C + 1)
        (fun x ↦ by linarith [(abs_lt.mp (hk_abs x)).1, hb_lower x])
        (fun x ↦ by linarith [(abs_lt.mp (hk_abs x)).2, hb_upper x]) hγ'
    exact ⟨hk_abs, hk_int,
      multiOTSupValue_eq_maxSpectralRisk (hα_seq k) (hb_cont_seq k).measurable hk_int⟩
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hδ : 0 < maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) - r := sub_pos.mpr hr
    obtain ⟨π_tilde, hπ_tilde_coup, hev_rec⟩ :=
      lower_semicontinuous_recovery hμ hb_cont_seq hb_cont hb_unif hb_upper hu_cont hb_lower
        hu_int_lim hu_int_seq hu_tendsto hα_seq hα hα_le hspec π_opt_lim.toProbabilityMeasure
        (by simpa [Measure.coe_toProbabilityMeasure] using hπ_opt_coup) hδ
    filter_upwards [hev_rec, hev_k_good] with k ⟨hk_gt, hk_surp⟩ ⟨hk_abs, _, hk_val⟩
    rw [Measure.coe_toProbabilityMeasure, ← hsup_eq_opt] at hk_gt
    have hk_le_sup : ∫ z, effectiveSurplus (b_seq k) z ∂(π_tilde k).toMeasure ≤
        maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure) := by
      rw [← hk_val, multiOTSupValue_apply]
      refine le_csSup ⟨M * max (C + 1) 0, ?_⟩ ⟨(π_tilde k).toMeasure, ⟨hπ_tilde_coup k, hk_surp⟩,
        rfl⟩
      rintro _ ⟨π', ⟨hπ', hsurp'⟩, rfl⟩
      have _ : IsProbabilityMeasure π' := isProb_of_augMultiCoupling hπ'
      have hmp : MeasurePreserving headCoord π' (spectralMeasure (α_seq k)) :=
        ⟨measurable_headCoord, by
          rw [headCoord_eq_eval]; exact (hπ'.marginal_eq 0).trans (augMarginals_zero _ _)⟩
      refine (integral_mono_ae hsurp' (integrable_const (M * max (C + 1) 0)) ?_).trans (by simp)
      filter_upwards [hmp.quasiMeasurePreserving.ae (hae_seq k)] with z hz
      rw [effectiveSurplus_eq_mul]
      have hb_le : b_seq k (tailCoords z) ≤ max (C + 1) 0 :=
        (by linarith [(abs_lt.mp (hk_abs (tailCoords z))).2, hb_upper (tailCoords z)] :
          b_seq k (tailCoords z) ≤ C + 1).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_left hb_le hz.1).trans
        (mul_le_mul_of_nonneg_right hz.2 (le_max_right _ _))
    linarith
  · by_contra hnot_ev
    have hfreq1 : ∃ᶠ k in atTop,
        r ≤ maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure) := by
      simpa only [Filter.not_eventually, not_lt] using hnot_ev
    obtain ⟨ψ, hψ_mono, hψ_prop⟩ :=
      Filter.extraction_of_frequently_atTop (hfreq1.and_eventually hev_k_good)
    let δ : ℝ := (r - maxSpectralRisk α b (fun j ↦ (μ j).toMeasure)) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hr)
    have hex_πm : ∀ m : ℕ, ∃ π_m : ProbabilityMeasure Z,
        TauCeti.Measure.IsMultiCoupling π_m.toMeasure
          (augMarginals (α_seq (ψ m)) (fun j ↦ (μ_seq (ψ m) j).toMeasure)) ∧
        r - δ ≤ ∫ z, effectiveSurplus (b_seq (ψ m)) z ∂π_m.toMeasure := fun m ↦ by
      obtain ⟨hr_le, hm_abs, hm_int, hm_val⟩ := hψ_prop m
      have hm_upper : ∀ x, b_seq (ψ m) x ≤ C + 1 :=
        fun x ↦ by linarith [(abs_lt.mp (hm_abs x)).2, hb_upper x]
      obtain ⟨π_m, hopt_m, _⟩ := exists_isOptimalRiskCoupling (hα_seq (ψ m))
        (hb_cont_seq (ψ m)).upperSemicontinuous hm_upper hm_int
      obtain ⟨hc_m, hi_m, hmax_m⟩ := isOptimalMultiPlan_iff.mp hopt_m
      have _ : IsProbabilityMeasure π_m := isProb_of_augMultiCoupling hc_m
      have hsup_eq_m : maxSpectralRisk (α_seq (ψ m)) (b_seq (ψ m))
          (fun j ↦ (μ_seq (ψ m) j).toMeasure) ≤ ∫ z, effectiveSurplus (b_seq (ψ m)) z ∂π_m := by
        rw [← hm_val, multiOTSupValue_apply]
        refine csSup_le ⟨_, ⟨π_m, ⟨hc_m, hi_m⟩, rfl⟩⟩ ?_
        rintro _ ⟨π', ⟨hπ', hs'⟩, rfl⟩; exact hmax_m π' hπ' hs'
      exact ⟨π_m.toProbabilityMeasure,
        by simpa [Measure.coe_toProbabilityMeasure] using hc_m,
        by rw [Measure.coe_toProbabilityMeasure]; linarith⟩
    choose π_m hπm_coup hπm_ge using hex_πm
    have hπm_aug : ∀ m, TauCeti.Measure.IsMultiCoupling (π_m m).toMeasure
        (fun i ↦ (augProbMarginals (α_seq (ψ m)) (μ_seq (ψ m)) i).toMeasure) := fun m ↦ by
      rw [toMeasure_augProbMarginals]; exact hπm_coup m
    obtain ⟨π_lim, φ, hφ_mono, hφ_tend, hπ_lim_aug⟩ :=
      exists_subseq_tendsto_of_isMultiCoupling_tendsto (tendsto_augProbMarginals hμ hspec)
        hψ_mono hπm_aug
    have hπ_lim_coup : TauCeti.Measure.IsMultiCoupling π_lim.toMeasure
        (augMarginals α (fun j ↦ (μ j).toMeasure)) := by
      rwa [toMeasure_augProbMarginals] at hπ_lim_aug
    have hev_usc := upper_semicontinuous_along_subseq hb_cont_seq hb_cont hb_unif hb_upper
      hb_lower hu_int_lim hu_int_seq hα_seq hα hα_le hspec (hψ_mono.comp hφ_mono)
      (fun n ↦ hπm_coup (φ n)) hπ_lim_coup hφ_tend hδ_pos
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev_usc
    have h1 := hn₀ n₀ le_rfl
    have h2 := hπm_ge (φ n₀)
    have h3 : ∫ z, effectiveSurplus b z ∂π_lim.toMeasure ≤
        maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) := by
      rw [hsup_eq_opt]
      exact (isOptimalMultiPlan_iff.mp hopt_lim).2.2 π_lim.toMeasure hπ_lim_coup
        (integrable_effectiveSurplus hα hb_cont.measurable hπ_lim_coup
          (hb_int_lim _ (isMultiCoupling_tailMarginal_aug hπ_lim_coup)))
    dsimp only [Function.comp_apply] at h1
    dsimp only [δ] at h1 h2; linarith

/-- **Proposition 29, Part (b)(1) (optimality of subsequential weak limits of maximizers)**: under
the hypotheses of `tendsto_maxSpectralRisk_of_tendsto`, if `γ_seq k` maximizes
`spectralRiskMeasure (α_seq k) (γ'.map (b_seq k))` over couplings of `μ_seq k` for all sufficiently
large `k`, then the weak limit `γ` of any weakly convergent subsequence `γ_seq ∘ φ` (`StrictMono φ`)
maximizes `spectralRiskMeasure α (γ'.map b)` over couplings of `μ`. -/
theorem isOptimalRiskCoupling_of_tendsto_subseq [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop) {C : ℝ} (hb_upper : ∀ x, b x ≤ C)
    {u : ∀ j, X j → ℝ} (hu_cont : ∀ j, Continuous (u j))
    (hb_lower : ∀ x, ∑ j, u j (x j) ≤ b x)
    (hu_int_lim : ∀ j, Integrable (u j) (μ j).toMeasure)
    (hu_int_seq : ∀ k j, Integrable (u j) (μ_seq k j).toMeasure)
    (hu_tendsto : ∀ j, Tendsto (fun k ↦ ∫ x, u j x ∂(μ_seq k j).toMeasure)
      atTop (𝓝 (∫ x, u j x ∂(μ j).toMeasure)))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure))
    {γ_seq : ℕ → ProbabilityMeasure (∀ j, X j)}
    (hγ_opt : ∀ᶠ k in atTop, IsOptimalRiskCoupling (α_seq k) (b_seq k)
      (fun j ↦ (μ_seq k j).toMeasure) (γ_seq k).toMeasure)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {γ : ProbabilityMeasure (∀ j, X j)} (hγ_lim : Tendsto (γ_seq ∘ φ) atTop (𝓝 γ)) :
    IsOptimalRiskCoupling α b (fun j ↦ (μ j).toMeasure) γ.toMeasure := by
  let Z := ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i
  have hval_tend := tendsto_maxSpectralRisk_of_tendsto hμ hb_cont_seq hb_cont hb_unif hb_upper
    hu_cont hb_lower hu_int_lim hu_int_seq hu_tendsto hα_seq hα hα_le hspec
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hφ.tendsto_atTop.eventually hγ_opt)
  let φ' : ℕ → ℕ := fun n ↦ φ (n + N₀)
  have hφ'_mono : StrictMono φ' := fun a b hab ↦ hφ (Nat.add_lt_add_right hab N₀)
  have hγ_lim' : Tendsto (γ_seq ∘ φ') atTop (𝓝 γ) := hγ_lim.comp (tendsto_add_atTop_nat N₀)
  have hex_lift : ∀ n : ℕ, ∃ π_n : ProbabilityMeasure Z,
      TauCeti.Measure.IsMultiCoupling π_n.toMeasure
        (augMarginals (α_seq (φ' n)) (fun j ↦ (μ_seq (φ' n) j).toMeasure)) ∧
      (tailMarginal π_n.toMeasure : Measure (∀ j, X j)) = (γ_seq (φ' n)).toMeasure ∧
      ∫ z, effectiveSurplus (b_seq (φ' n)) z ∂π_n.toMeasure =
        maxSpectralRisk (α_seq (φ' n)) (b_seq (φ' n)) (fun j ↦ (μ_seq (φ' n) j).toMeasure) := by
    intro n
    have hopt_n : IsOptimalRiskCoupling (α_seq (φ' n)) (b_seq (φ' n))
        (fun j ↦ (μ_seq (φ' n) j).toMeasure) (γ_seq (φ' n)).toMeasure :=
      hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    obtain ⟨hγ_coup_n, hb_γ_n, hγ_max_n⟩ := isOptimalRiskCoupling_iff.mp hopt_n
    obtain ⟨π_raw, hπ_coup_n, htail_n, _, hmono_n⟩ :=
      exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D (α_seq (φ' n))
        (hb_cont_seq (φ' n)).measurable hγ_coup_n
    have _ : IsProbabilityMeasure π_raw := isProb_of_augMultiCoupling hπ_coup_n
    have hint_eq := (integral_effectiveSurplus_eq_spectralRiskMeasure_iff (hα_seq (φ' n))
      (hb_cont_seq (φ' n)).measurable hπ_coup_n (htail_n.symm ▸ hb_γ_n)).mpr hmono_n
    change ∫ z, effectiveSurplus (b_seq (φ' n)) z ∂π_raw =
      ProbabilityTheory.spectralRiskMeasure (α_seq (φ' n))
        ((tailMarginal π_raw : Measure (∀ j, X j)).map (b_seq (φ' n))) at hint_eq
    rw [htail_n] at hint_eq
    have hsrm_eq_max : ProbabilityTheory.spectralRiskMeasure (α_seq (φ' n))
        ((γ_seq (φ' n)).toMeasure.map (b_seq (φ' n))) =
        maxSpectralRisk (α_seq (φ' n)) (b_seq (φ' n)) (fun j ↦ (μ_seq (φ' n) j).toMeasure) := by
      rw [maxSpectralRisk_apply]
      refine le_antisymm
        (le_csSup ⟨ProbabilityTheory.spectralRiskMeasure (α_seq (φ' n))
          ((γ_seq (φ' n)).toMeasure.map (b_seq (φ' n))), ?_⟩
          ⟨(γ_seq (φ' n)).toMeasure, ⟨hγ_coup_n, hb_γ_n⟩, rfl⟩)
        (csSup_le ⟨_, ⟨(γ_seq (φ' n)).toMeasure, ⟨hγ_coup_n, hb_γ_n⟩, rfl⟩⟩ ?_)
      · rintro _ ⟨γ', ⟨hγ', hb'⟩, rfl⟩; exact hγ_max_n γ' hγ' hb'
      · rintro _ ⟨γ', ⟨hγ', hb'⟩, rfl⟩; exact hγ_max_n γ' hγ' hb'
    exact ⟨π_raw.toProbabilityMeasure,
      by simpa [Measure.coe_toProbabilityMeasure] using hπ_coup_n,
      by simpa [Measure.coe_toProbabilityMeasure] using htail_n,
      by rw [Measure.coe_toProbabilityMeasure]; exact hint_eq.trans hsrm_eq_max⟩
  choose π_n hπn_coup hπn_tail hπn_val using hex_lift
  have hπn_aug : ∀ n, TauCeti.Measure.IsMultiCoupling (π_n n).toMeasure
      (fun i ↦ (augProbMarginals (α_seq (φ' n)) (μ_seq (φ' n)) i).toMeasure) := fun n ↦ by
    rw [toMeasure_augProbMarginals]; exact hπn_coup n
  obtain ⟨π_lim, ψ, hψ_mono, hψ_tend, hπ_lim_aug⟩ :=
    exists_subseq_tendsto_of_isMultiCoupling_tendsto (tendsto_augProbMarginals hμ hspec)
      hφ'_mono hπn_aug
  have hπ_lim_coup : TauCeti.Measure.IsMultiCoupling π_lim.toMeasure
      (augMarginals α (fun j ↦ (μ j).toMeasure)) := by
    rwa [toMeasure_augProbMarginals] at hπ_lim_aug
  have htail_eq_γ : (tailMarginal π_lim.toMeasure : Measure (∀ j, X j)) = γ.toMeasure := by
    have hmap_tend := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (π_n ∘ ψ) π_lim hψ_tend (continuous_tailCoords (X := X))
    dsimp only [Function.comp_apply] at hmap_tend
    have hseq_eq : (fun m ↦ (π_n (ψ m)).map (tailCoords (X := X))) =
        fun m ↦ γ_seq (φ' (ψ m)) := by
      ext m : 1
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ← tailMarginal_eq_map]; exact hπn_tail (ψ m)
    rw [hseq_eq] at hmap_tend
    have hlim_γ : π_lim.map (tailCoords (X := X)) = γ :=
      tendsto_nhds_unique hmap_tend (hγ_lim'.comp hψ_mono.tendsto_atTop)
    rw [tailMarginal_eq_map, ← ProbabilityMeasure.toMeasure_map, hlim_γ]
  have hγ_coup : TauCeti.Measure.IsMultiCoupling γ.toMeasure (fun j ↦ (μ j).toMeasure) := by
    rw [← htail_eq_γ]; exact isMultiCoupling_tailMarginal_aug hπ_lim_coup
  have hb_int_lim : ∀ γ',
      TauCeti.Measure.IsMultiCoupling γ' (fun j ↦ (μ j).toMeasure) → Integrable b γ' :=
    fun _ hγ' ↦ integrable_of_sum_le_and_le hb_cont hu_int_lim (K₁ := 0)
      (fun x ↦ by simpa using hb_lower x) hb_upper hγ'
  have hb_γ : Integrable b γ.toMeasure := hb_int_lim _ hγ_coup
  have hval_le_int : maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) ≤
      ∫ z, effectiveSurplus b z ∂π_lim.toMeasure := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hev_usc := upper_semicontinuous_along_subseq hb_cont_seq hb_cont hb_unif hb_upper
      hb_lower hu_int_lim hu_int_seq hα_seq hα hα_le hspec (hφ'_mono.comp hψ_mono)
      (fun m ↦ hπn_coup (ψ m)) hπ_lim_coup hψ_tend (half_pos hδ)
    have hev_val := (hval_tend.comp (hφ'_mono.comp hψ_mono).tendsto_atTop).eventually
      (Ioi_mem_nhds (sub_lt_self (maxSpectralRisk α b (fun j ↦ (μ j).toMeasure)) (half_pos hδ)))
    obtain ⟨m₀, hm_usc, hm_val⟩ := (hev_usc.and hev_val).exists
    dsimp only [Function.comp_apply] at hm_usc hm_val
    rw [hπn_val (ψ m₀)] at hm_usc; linarith
  have hint_le_srm : ∫ z, effectiveSurplus b z ∂π_lim.toMeasure ≤
      ProbabilityTheory.spectralRiskMeasure α (γ.toMeasure.map b) := by
    have h := integral_effectiveSurplus_le_spectralRiskMeasure hα hb_cont.measurable hπ_lim_coup
      (htail_eq_γ.symm ▸ hb_γ)
    change ∫ z, effectiveSurplus b z ∂π_lim.toMeasure ≤
      ProbabilityTheory.spectralRiskMeasure α
        ((tailMarginal π_lim.toMeasure : Measure (∀ j, X j)).map b) at h
    rwa [htail_eq_γ] at h
  obtain ⟨π_opt, _, hmax_lim⟩ :=
    exists_isOptimalRiskCoupling hα hb_cont.upperSemicontinuous hb_upper hb_int_lim
  obtain ⟨_, _, hγ_dom⟩ := isOptimalRiskCoupling_iff.mp hmax_lim
  have hmax_le_val : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' (fun j ↦ (μ j).toMeasure) →
      Integrable b γ' → ProbabilityTheory.spectralRiskMeasure α (γ'.map b) ≤
        maxSpectralRisk α b (fun j ↦ (μ j).toMeasure) := fun γ' hγ' hb_γ' ↦ by
    rw [maxSpectralRisk_apply]
    refine le_csSup ⟨ProbabilityTheory.spectralRiskMeasure α
      ((tailMarginal π_opt : Measure (∀ j, X j)).map b), ?_⟩ ⟨γ', ⟨hγ', hb_γ'⟩, rfl⟩
    rintro _ ⟨η, ⟨hη, hb_η⟩, rfl⟩; exact hγ_dom η hη hb_η
  exact isOptimalRiskCoupling_iff.mpr ⟨hγ_coup, hb_γ,
    fun γ' hγ' hb_γ' ↦ (hmax_le_val γ' hγ' hb_γ').trans (hval_le_int.trans hint_le_srm)⟩

/-- **Proposition 29, Part (b)(2) (relative compactness of maximizing couplings)**: under the
hypotheses of `tendsto_maxSpectralRisk_of_tendsto`, every sequence `γ_seq` of maximizing couplings
admits a strictly increasing subsequence `φ : ℕ → ℕ` converging weakly to a limit `γ` that maximizes
`spectralRiskMeasure α (γ'.map b)` over couplings of `μ`. -/
theorem exists_subseq_tendsto_isOptimalRiskCoupling [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop) {C : ℝ} (hb_upper : ∀ x, b x ≤ C)
    {u : ∀ j, X j → ℝ} (hu_cont : ∀ j, Continuous (u j))
    (hb_lower : ∀ x, ∑ j, u j (x j) ≤ b x)
    (hu_int_lim : ∀ j, Integrable (u j) (μ j).toMeasure)
    (hu_int_seq : ∀ k j, Integrable (u j) (μ_seq k j).toMeasure)
    (hu_tendsto : ∀ j, Tendsto (fun k ↦ ∫ x, u j x ∂(μ_seq k j).toMeasure)
      atTop (𝓝 (∫ x, u j x ∂(μ j).toMeasure)))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure))
    {γ_seq : ℕ → ProbabilityMeasure (∀ j, X j)}
    (hγ_opt : ∀ k, IsOptimalRiskCoupling (α_seq k) (b_seq k)
      (fun j ↦ (μ_seq k j).toMeasure) (γ_seq k).toMeasure) :
    ∃ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (∀ j, X j)),
      StrictMono φ ∧ Tendsto (γ_seq ∘ φ) atTop (𝓝 γ) ∧
      IsOptimalRiskCoupling α b (fun j ↦ (μ j).toMeasure) γ.toMeasure := by
  obtain ⟨γ, φ, hφ_mono, hφ_tend, _⟩ :=
    exists_subseq_tendsto_of_isMultiCoupling_tendsto hμ strictMono_id
      (fun k ↦ (isOptimalRiskCoupling_iff.mp (hγ_opt k)).1)
  exact ⟨φ, γ, hφ_mono, hφ_tend,
    isOptimalRiskCoupling_of_tendsto_subseq hμ hb_cont_seq hb_cont hb_unif hb_upper hu_cont
      hb_lower hu_int_lim hu_int_seq hu_tendsto hα_seq hα hα_le hspec
      (Filter.Eventually.of_forall hγ_opt) hφ_mono hφ_tend⟩

/-- **Proposition 29 (repaired weak stability of worst-case spectral risk values and optimizers)**:
combines convergence of maximal spectral risk values, optimality of every weakly convergent
subsequence of maximizers, and existence of weakly convergent subsequences of maximizers on Polish
Borel spaces. -/
theorem tendsto_maxSpectralRisk_and_isOptimalRiskCoupling_of_tendsto
    [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop) {C : ℝ} (hb_upper : ∀ x, b x ≤ C)
    {u : ∀ j, X j → ℝ} (hu_cont : ∀ j, Continuous (u j))
    (hb_lower : ∀ x, ∑ j, u j (x j) ≤ b x)
    (hu_int_lim : ∀ j, Integrable (u j) (μ j).toMeasure)
    (hu_int_seq : ∀ k j, Integrable (u j) (μ_seq k j).toMeasure)
    (hu_tendsto : ∀ j, Tendsto (fun k ↦ ∫ x, u j x ∂(μ_seq k j).toMeasure)
      atTop (𝓝 (∫ x, u j x ∂(μ j).toMeasure)))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure)) :
    Tendsto (fun k ↦ maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure))
      atTop (𝓝 (maxSpectralRisk α b (fun j ↦ (μ j).toMeasure))) ∧
    (∀ γ_seq : ℕ → ProbabilityMeasure (∀ j, X j),
      (∀ k, IsOptimalRiskCoupling (α_seq k) (b_seq k)
        (fun j ↦ (μ_seq k j).toMeasure) (γ_seq k).toMeasure) →
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ γ : ProbabilityMeasure (∀ j, X j),
        Tendsto (γ_seq ∘ φ) atTop (𝓝 γ) →
        IsOptimalRiskCoupling α b (fun j ↦ (μ j).toMeasure) γ.toMeasure) ∧
      (∃ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (∀ j, X j)),
        StrictMono φ ∧ Tendsto (γ_seq ∘ φ) atTop (𝓝 γ) ∧
        IsOptimalRiskCoupling α b (fun j ↦ (μ j).toMeasure) γ.toMeasure)) :=
  ⟨tendsto_maxSpectralRisk_of_tendsto hμ hb_cont_seq hb_cont hb_unif hb_upper hu_cont hb_lower
      hu_int_lim hu_int_seq hu_tendsto hα_seq hα hα_le hspec,
    fun _ hγ_opt ↦ ⟨fun _ hφ _ hγ_lim ↦
      isOptimalRiskCoupling_of_tendsto_subseq hμ hb_cont_seq hb_cont hb_unif hb_upper hu_cont
        hb_lower hu_int_lim hu_int_seq hu_tendsto hα_seq hα hα_le hspec
        (Filter.Eventually.of_forall hγ_opt) hφ hγ_lim,
      exists_subseq_tendsto_isOptimalRiskCoupling hμ hb_cont_seq hb_cont hb_unif hb_upper hu_cont
        hb_lower hu_int_lim hu_int_seq hu_tendsto hα_seq hα hα_le hspec hγ_opt⟩⟩

/-- **Unconditional Proposition 29 for bounded continuous outputs**: when `b` is bounded both below
(`L ≤ b x`) and above (`b x ≤ C`) — in particular when every `X j` is compact — constant lower
bounds `u j _ = L / d` satisfy continuity and integral convergence automatically, yielding full
weak-convergence stability of values and maximizing couplings with no auxiliary potentials. -/
theorem tendsto_maxSpectralRisk_of_bddBelow [NeZero d] [∀ j, PolishSpace (X j)]
    {μ_seq : ℕ → ∀ j, ProbabilityMeasure (X j)} {μ : ∀ j, ProbabilityMeasure (X j)}
    (hμ : ∀ j, Tendsto (fun k ↦ μ_seq k j) atTop (𝓝 (μ j)))
    {b_seq : ℕ → (∀ j, X j) → ℝ} {b : (∀ j, X j) → ℝ}
    (hb_cont_seq : ∀ k, Continuous (b_seq k)) (hb_cont : Continuous b)
    (hb_unif : TendstoUniformly b_seq b atTop)
    {L C : ℝ} (hb_lower : ∀ x, L ≤ b x) (hb_upper : ∀ x, b x ≤ C)
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (hα_seq : ∀ k, IsBoundedSpectralFunction (α_seq k)) (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ k, ∀ m ∈ Set.Icc (0 : ℝ) 1, α_seq k m ≤ M)
    (hspec : Tendsto (fun k ↦ (spectralMeasure (α_seq k)).toProbabilityMeasure)
      atTop (𝓝 (spectralMeasure α).toProbabilityMeasure)) :
    Tendsto (fun k ↦ maxSpectralRisk (α_seq k) (b_seq k) (fun j ↦ (μ_seq k j).toMeasure))
      atTop (𝓝 (maxSpectralRisk α b (fun j ↦ (μ j).toMeasure))) ∧
    (∀ γ_seq : ℕ → ProbabilityMeasure (∀ j, X j),
      (∀ k, IsOptimalRiskCoupling (α_seq k) (b_seq k)
        (fun j ↦ (μ_seq k j).toMeasure) (γ_seq k).toMeasure) →
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ γ : ProbabilityMeasure (∀ j, X j),
        Tendsto (γ_seq ∘ φ) atTop (𝓝 γ) →
        IsOptimalRiskCoupling α b (fun j ↦ (μ j).toMeasure) γ.toMeasure) ∧
      (∃ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (∀ j, X j)),
        StrictMono φ ∧ Tendsto (γ_seq ∘ φ) atTop (𝓝 γ) ∧
        IsOptimalRiskCoupling α b (fun j ↦ (μ j).toMeasure) γ.toMeasure)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine tendsto_maxSpectralRisk_and_isOptimalRiskCoupling_of_tendsto hμ hb_cont_seq hb_cont
    hb_unif hb_upper (u := fun _ _ ↦ L / (d : ℝ)) (fun _ ↦ continuous_const)
    (fun x ↦ ?_) (fun _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _) (fun _ ↦ ?_)
    hα_seq hα hα_le hspec
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ L hd_ne]
    exact hb_lower x
  · simp only [integral_const, probReal_univ, one_smul]; exact tendsto_const_nhds

end Prop29

end Papers.arxiv_2211_07694
