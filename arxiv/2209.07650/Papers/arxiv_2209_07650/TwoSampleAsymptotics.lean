module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2209_07650.HypothesisTesting

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Two-Sample Entropy Asymptotics, Studentized CLTs, and Pólya Convergence
(`arXiv:2209.07650`, Section 5)

This module establishes the asymptotic distribution theory for the two-sample Bandt–Pompe
Shannon entropy hypothesis tests of Section 5 of Chagas, Frery, Gambini, Lucini, Ramos, and Rey
(*"Statistical Properties of the Entropy from Ordinal Patterns"*, `arXiv:2209.07650v1`):

1. **Empirical pattern counts and plug-in variance rate consistency**: defines `empiricalCounts`
   and `empiricalFreqSimplex`, and proves convergence in probability of the plug-in asymptotic
   entropy variance rate `asymptoticEntropyRateVar (empiricalFreqSimplex ...) → σ²_p` along any
   diverging sample-size sequence (`tendsto_measureReal_asymptoticEntropyRateVar_sub_ge`).
2. **Two-sample Central Limit Theorems**: proves weak convergence of the centered empirical
   entropy difference `√(n_x) ((H(p̂_x) - H(p_x)) - (H(p̂_y) - H(p_y)))` and its third-order
   bias-corrected counterpart to `N(0, σ²_{p_x} + r σ²_{p_y})` for arbitrary diverging sample sizes
   `n_x, n_y → ∞` with `n_x / n_y → r ≥ 0`, as well as the equal-horizon specialization `r = 1`.
3. **Studentized plug-in CLTs and uniform Pólya CDF convergence**: proves via Slutsky's division
   theorem that the Studentized test statistic `ϵ_m = (H(p̂_{x,m}) - H(p̂_{y,m})) / σ̂_{W,m}`
   converges in distribution to `N(0, 1)` under `H₀ : H(p_x) = H(p_y)` and non-degenerate
   pooled variance rate `0 < σ²_{p_x} + r σ²_{p_y}`
   (`tendstoInDistribution_twoSampleEntropyStatistic_unequal` and
   `tendstoInDistribution_twoSampleEntropyStatistic_equal`), and upgrades weak convergence to
   uniform Kolmogorov–Smirnov CDF convergence `sup_{z ∈ ℝ} |Pr(ϵ_m ≤ z) - Φ(z)| → 0`
   (`tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal` and
   `tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_equal`).
4. **Cross-dimension, unequal-horizon non-vacuity witness**: constructs explicit full-support
   distributions `px` on `Equiv.Perm (Fin 3)` (`D_x = 3, k_x = 6`) and `py` on
   `Equiv.Perm (Fin 4)` (`D_y = 4, k_y = 24`) with equal non-extremal entropies
   `H(px) = H(py) = (5/2) ln 2`, strictly positive asymptotic variances, and unequal horizons
   `n_x(m) = 2m + 1`, `n_y(m) = 3m + 1` (`exists_twoSampleHypothesisTest_witness`).

## Main declarations

- `Papers.arxiv_2209_07650.empiricalCounts`,
  `Papers.arxiv_2209_07650.empiricalFreqSimplex`,
  `Papers.arxiv_2209_07650.tendsto_measureReal_asymptoticEntropyRateVar_sub_ge`:
  empirical pattern histograms and plug-in variance rate consistency.
- `Papers.arxiv_2209_07650.tendstoInDistribution_twoSampleShannonEntropy_clt`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_twoSampleShannonEntropy_equal_clt`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_twoSampleShannonEntropy_corrected_unequal_clt`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_twoSampleShannonEntropy_corrected_clt`:
  uncorrected and bias-corrected two-sample entropy CLTs.
- `Papers.arxiv_2209_07650.tendstoInDistribution_twoSampleEntropyStatistic_unequal`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_twoSampleEntropyStatistic_equal`,
  `Papers.arxiv_2209_07650.tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal`,
  `Papers.arxiv_2209_07650.tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_equal`:
  Studentized plug-in CLTs `ϵ_m → N(0, 1)` and uniform Pólya CDF convergence.
- `Papers.arxiv_2209_07650.exists_twoSampleHypothesisTest_witness`: cross-dimension,
  unequal-horizon non-vacuity witness.

## Source correspondence

- `main.tex` (`\label{Sec:Hypothesis}`, lines
  591–650): `tendsto_measureReal_asymptoticEntropyRateVar_sub_ge`,
  `tendstoInDistribution_twoSampleShannonEntropy_clt`,
  `tendstoInDistribution_twoSampleShannonEntropy_equal_clt`,
  `tendstoInDistribution_twoSampleShannonEntropy_corrected_unequal_clt`,
  `tendstoInDistribution_twoSampleShannonEntropy_corrected_clt`,
  `tendstoInDistribution_twoSampleEntropyStatistic_unequal`,
  `tendstoInDistribution_twoSampleEntropyStatistic_equal`,
  `tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal`,
  `tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_equal`.

## Formalization Notes

- In Section 5 (`main.tex:640–641`), the asymptotic Normal laws write the random plug-in histogram
  `\widehat{\bm p}` inside the deterministic mean parameter `\mu_{n,\widehat{\bm p}}`; the
  two-sample CLTs formalized here center by the deterministic population mean parameters
  `simplexShannonEntropy` and `twoSampleCorrectedMean` (`\mu_{n_x, p_x} - \mu_{n_y, p_y}`).
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_07650

/-! ### 1. Empirical Histograms and Two-Sample Asymptotic Theorems -/

section TwoSampleAsymptotics

variable {ι ιx ιy : Type*}

/-- Empirical pattern occurrence counts `(N₁, ..., N_k)` over the first `n` observations of a
sequence `X : ℕ → Ω → ι`. -/
def empiricalCounts [DecidableEq ι] {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ι) (ω : Ω) (l : ι) : ℕ :=
  ((Finset.range n).filter fun m ↦ X m ω = l).card

/-- Definitional unfolding of `empiricalCounts`. -/
@[simp, grind =]
lemma empiricalCounts_def [DecidableEq ι] {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ι) (ω : Ω) (l : ι) :
    empiricalCounts n X ω l = ((Finset.range n).filter fun m ↦ X m ω = l).card := rfl

/-- Total empirical count over all categories equals the sample size `n`. -/
lemma sum_empiricalCounts [Fintype ι] [DecidableEq ι] {Ω : Type*}
    (n : ℕ) (X : ℕ → Ω → ι) (ω : Ω) :
    ∑ l : ι, empiricalCounts n X ω l = n := by
  simp_rw [empiricalCounts, Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ m ∈ Finset.range n, (∑ l : ι, if X m ω = l then 1 else 0) = 1 := by
    intro m _
    simp_rw [eq_comm (a := X m ω)]
    exact (Finset.sum_ite_eq' Finset.univ (X m ω) (fun _ ↦ 1)).trans
      (ite_eq_left (Finset.mem_univ _))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Empirical relative-frequency simplex `p̂_n(ω)` for the first `n > 0` observations of `X`. -/
def empiricalFreqSimplex [Fintype ι] [DecidableEq ι] {Ω : Type*}
    {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ι) (ω : Ω) :
    Convexity.StdSimplex ℝ≥0 ι :=
  countSimplex hn (empiricalCounts n X ω) (sum_empiricalCounts n X ω)

/-- Coordinate evaluation of `empiricalFreqSimplex`. -/
@[simp]
lemma empiricalFreqSimplex_apply [Fintype ι] [DecidableEq ι] {Ω : Type*}
    {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ι) (ω : Ω) (l : ι) :
    ((empiricalFreqSimplex hn X ω).weights l : ℝ) =
      multinomialFreq n (empiricalCounts n X ω) l := by
  simp [empiricalFreqSimplex]

/-- Shannon entropy of `empiricalFreqSimplex` equals `finiteShannonEntropy` of empirical counts. -/
@[simp]
lemma simplexShannonEntropy_empiricalFreqSimplex [Fintype ι] [DecidableEq ι] {Ω : Type*}
    {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ι) (ω : Ω) :
    simplexShannonEntropy (empiricalFreqSimplex hn X ω) =
      InformationTheory.finiteShannonEntropy (multinomialFreq n (empiricalCounts n X ω)) := by
  rw [simplexShannonEntropy_def, InformationTheory.finiteShannonEntropy_def]
  simp

private def seqEmpiricalEntropy [Fintype ι] [DecidableEq ι] (n : ℕ) (x : ℕ → ι) : ℝ :=
  InformationTheory.finiteShannonEntropy
    (multinomialFreq n fun l ↦ ((Finset.range n).filter fun m ↦ x m = l).card)

private lemma measurable_seqEmpiricalEntropy [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) :
    Measurable (seqEmpiricalEntropy (ι := ι) n) := by
  change Measurable fun x : ℕ → ι ↦ InformationTheory.finiteShannonEntropy
    (multinomialFreq n fun l ↦ ((Finset.range n).filter fun m ↦ x m = l).card)
  simp_rw [InformationTheory.finiteShannonEntropy_def, multinomialFreq_def]
  refine Measurable.neg (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  have hcard : Measurable (fun x : ℕ → ι ↦
      (((Finset.range n).filter fun m ↦ x m = l).card : ℝ)) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℝ),
      Nat.cast_one, Nat.cast_zero]
    refine Finset.measurable_sum (Finset.range n) fun m _ ↦ ?_
    have hpi : Measurable (fun x : ℕ → ι ↦ x m) := measurable_pi_apply m
    exact Measurable.ite (hpi (measurableSet_singleton l)) measurable_const measurable_const
  exact Real.continuous_mul_log.measurable.comp (hcard.div_const (n : ℝ))

private def mulLogSq (t : ℝ) : ℝ :=
  4 * (√(max t 0) * Real.log (√(max t 0))) ^ 2

private lemma continuous_mulLogSq : Continuous mulLogSq :=
  continuous_const.mul
    ((Real.continuous_mul_log.comp
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const))).pow 2)

private lemma mulLogSq_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    mulLogSq t = t * Real.log t ^ 2 := by
  rw [mulLogSq, max_eq_left ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hs_pos : 0 < √t := Real.sqrt_pos.mpr ht_pos
    have hmul : √t * √t = t := Real.mul_self_sqrt ht
    have hlog : Real.log t = 2 * Real.log (√t) := by
      calc
        Real.log t = Real.log (√t * √t) := by rw [hmul]
        _ = Real.log (√t) + Real.log (√t) := Real.log_mul hs_pos.ne' hs_pos.ne'
        _ = 2 * Real.log (√t) := by ring
    rw [hlog]
    calc
      4 * (√t * Real.log (√t)) ^ 2 = 4 * ((√t * √t) * Real.log (√t) ^ 2) := by ring
      _ = 4 * (t * Real.log (√t) ^ 2) := by rw [hmul]
      _ = t * (2 * Real.log (√t)) ^ 2 := by ring

private def euclideanEntropyRateVar [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  (∑ l : ι, mulLogSq (x l)) - (∑ l : ι, x l * Real.log (x l)) ^ 2

private lemma continuous_euclideanEntropyRateVar [Fintype ι] :
    Continuous (euclideanEntropyRateVar (ι := ι)) := by
  refine Continuous.sub
    (continuous_finsetSum Finset.univ fun l _ ↦
      continuous_mulLogSq.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l))
    ((continuous_finsetSum Finset.univ fun l _ ↦
      Real.continuous_mul_log.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l)).pow 2)

private lemma euclideanEntropyRateVar_simplexToEuclidean [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    euclideanEntropyRateVar (simplexToEuclidean p) = asymptoticEntropyRateVar p := by
  rw [euclideanEntropyRateVar, asymptoticEntropyRateVar_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact mulLogSq_eq_of_nonneg (p.weights l).coe_nonneg

private lemma euclideanEntropyRateVar_multinomialFreqEuclidean [Fintype ι]
    {n : ℕ} (hn : 0 < n) (k : ι → ℕ) (hk : ∑ l : ι, k l = n) :
    euclideanEntropyRateVar (multinomialFreqEuclidean n k) =
      asymptoticEntropyRateVar (countSimplex hn k hk) := by
  rw [euclideanEntropyRateVar, asymptoticEntropyRateVar_def]
  simp_rw [multinomialFreqEuclidean_apply, countSimplex_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact mulLogSq_eq_of_nonneg (by rw [multinomialFreq_def]; positivity)

private lemma aemeasurable_multinomialFreqEuclidean_seq [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ multinomialFreqEuclidean n (empiricalCounts n X ω)) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun ω ↦ multinomialFreqEuclidean 0 (empiricalCounts 0 X ω)) =
        fun _ ↦ (0 : EuclideanSpace ℝ ι) := by
      ext ω l
      simp [multinomialFreq_def]
    rw [hzero]
    exact aemeasurable_const
  · have hclt := (tendstoInDistribution_multinomialFreq_clt p hindep hX).forall_aemeasurable n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hfun : (fun ω ↦ multinomialFreqEuclidean n (empiricalCounts n X ω)) =
        fun ω ↦ simplexToEuclidean p + (√(n : ℝ))⁻¹ • multinomialCenteredScaled n p
          (empiricalCounts n X ω) := by
      ext ω l
      simp [multinomialCenteredScaled_def, smul_smul, hsqrt_ne]
    rw [hfun]
    exact (hclt.const_smul (√(n : ℝ))⁻¹).const_add (simplexToEuclidean p)

/-- **Consistency in probability of the plug-in asymptotic entropy variance rate** along any
diverging sample-size sequence `nx m → ∞`. -/
theorem tendsto_measureReal_asymptoticEntropyRateVar_sub_ge [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P)
    {nx : ℕ → ℕ} (hnx : ∀ m, 0 < nx m) (htend : Tendsto nx atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |asymptoticEntropyRateVar (empiricalFreqSimplex (hnx m) X ω) -
        asymptoticEntropyRateVar p|})
      atTop (𝓝 0) := by
  have hclt := tendstoInDistribution_multinomialFreq_clt p hindep hX
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfreq_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
        dist (multinomialFreqEuclidean n (empiricalCounts n X ω)) (simplexToEuclidean p)})
        atTop (𝓝 0) := by
    intro δ hδ
    simpa only [dist_eq_norm, smul_eq_mul, ← empiricalCounts_def] using
      MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt hδ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_euclideanEntropyRateVar (ι := ι)).continuousAt (x := simplexToEuclidean p))
    ε hε
  have hcomp_prob :
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        |euclideanEntropyRateVar (multinomialFreqEuclidean n (empiricalCounts n X ω)) -
          asymptoticEntropyRateVar p|})
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hfreq_prob δ hδ_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hdist := hδ hlt
    rw [Real.dist_eq, euclideanEntropyRateVar_simplexToEuclidean] at hdist
    exact not_le_of_gt hdist hω
  have hset : ∀ m,
      {ω | ε ≤
        |euclideanEntropyRateVar (multinomialFreqEuclidean (nx m) (empiricalCounts (nx m) X ω)) -
          asymptoticEntropyRateVar p|} =
      {ω | ε ≤
        |asymptoticEntropyRateVar (empiricalFreqSimplex (hnx m) X ω) -
          asymptoticEntropyRateVar p|} := by
    intro m
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalFreqSimplex,
      euclideanEntropyRateVar_multinomialFreqEuclidean (hnx m) (empiricalCounts (nx m) X ω)
        (sum_empiricalCounts (nx m) X ω)]
  refine (hcomp_prob.comp htend).congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  rw [hset m]

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → E}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma tendstoInDistribution_add_mul_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A B : ℕ → Ω → ℝ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hA : TendstoInDistribution A atTop id (fun _ ↦ P) P₁)
    (hB : TendstoInDistribution B atTop id (fun _ ↦ P) P₂)
    (hc : Tendsto c atTop (𝓝 c₀))
    (hindep : ∀ n, IndepFun (A n) (B n) P) :
    TendstoInDistribution (fun n ω ↦ A n ω + c n * B n ω) atTop
      (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2) (fun _ ↦ P) (P₁.prod P₂) := by
  have hA_aem := hA.forall_aemeasurable
  have hB_aem := hB.forall_aemeasurable
  have hAB_aem : ∀ n, AEMeasurable (fun ω ↦ A n ω + c n * B n ω) P :=
    fun n ↦ (hA_aem n).add ((hB_aem n).const_mul (c n))
  have hZ_aem : AEMeasurable (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2) (P₁.prod P₂) :=
    (by fun_prop : Continuous (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2)).aemeasurable
  have hc_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (c n) c₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' <|
      (hc.eventually (Metric.ball_mem_nhds c₀ hε)).mono fun n hn ↦ by
        dsimp only
        rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ dist (c n) c₀})
          fun _ hge ↦ not_lt_of_ge hge hn, measureReal_empty]
  have hB' : TendstoInDistribution (fun n ω ↦ c n * B n ω) atTop
      (fun z : ℝ ↦ c₀ * z) (fun _ ↦ P) P₂ :=
    hB.continuous_comp_prodMk_of_tendsto_measure_dist_ge (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
      (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const) hc_prob
  refine TendstoInDistribution.of_tendsto_charFun hAB_aem hZ_aem fun t ↦ ?_
  have hlhs : ∀ n, charFun (P.map (fun ω ↦ A n ω + c n * B n ω)) t =
      charFun (P.map (A n)) t * charFun (P.map (fun ω ↦ c n * B n ω)) t := by
    intro n
    have hind_n : IndepFun (A n) (fun ω ↦ c n * B n ω) P :=
      (hindep n).comp measurable_id (measurable_const_mul (c n))
    exact congr_fun
      (hind_n.charFun_map_fun_add_eq_mul (hA_aem n) ((hB_aem n).const_mul (c n))) t
  have hlim_map : (P₁.prod P₂).map (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2) =
      ((P₁.map id).prod (P₂.map (fun z : ℝ ↦ c₀ * z))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    rw [Measure.map_prod_map P₁ P₂ measurable_id (measurable_const_mul c₀),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hrhs : charFun ((P₁.prod P₂).map (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2)) t =
      charFun (P₁.map id) t * charFun (P₂.map (fun z : ℝ ↦ c₀ * z)) t := by
    rw [hlim_map, charFun_map_add_prod_eq_mul, Pi.mul_apply]
  simp_rw [hlhs]
  rw [hrhs]
  exact (hA.tendsto_charFun t).mul (hB'.tendsto_charFun t)

private lemma map_fst_add_mul_snd_gaussianReal (v₁ v₂ : ℝ≥0) (c₀ : ℝ) :
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map
      (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2) =
    gaussianReal 0 (v₁ + NNReal.mk (c₀ ^ 2) (sq_nonneg c₀) * v₂) := by
  have hmap : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map
      (fun ω' : ℝ × ℝ ↦ ω'.1 + c₀ * ω'.2) =
      ((gaussianReal 0 v₁).map id) ∗ ((gaussianReal 0 v₂).map (fun y ↦ c₀ * y)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, Measure.map_id, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
    zero_add, mul_zero]

/-- **Two-sample Central Limit Theorem for empirical Shannon entropies (unequal sample horizons)**
(`Sec:Hypothesis`, lines 600–626): for two independent i.i.d. categorical sequences `X` and `Y`
with laws `px` and `py` and diverging sample sizes `nx m, ny m → ∞` satisfying `nx m / ny m → r`
(`0 ≤ r`), `√(nx m) * ((H(p̂_{x,m}) - H(p_x)) - (H(p̂_{y,m}) - H(p_y)))` converges in distribution
to `N(0, σ²_{p_x} + r * σ²_{p_y})`. -/
theorem tendstoInDistribution_twoSampleShannonEntropy_clt
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P)
    {nx ny : ℕ → ℕ} (htendX : Tendsto nx atTop atTop) (htendY : Tendsto ny atTop atTop)
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hr_lim : Tendsto (fun m : ℕ ↦ (nx m : ℝ) / (ny m : ℝ)) atTop (𝓝 r)) :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(nx m : ℝ) *
        ((InformationTheory.finiteShannonEntropy
            (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
            simplexShannonEntropy px) -
          (InformationTheory.finiteShannonEntropy
            (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
            simplexShannonEntropy py)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)) := by
  have hcltX := (tendstoInDistribution_shannonEntropy_clt px hindepX hX).comp_tendsto htendX
  have hcltY := (tendstoInDistribution_shannonEntropy_clt py hindepY hY).comp_tendsto htendY
  let A : ℕ → Ω → ℝ := fun m ω ↦ √(nx m : ℝ) *
    (InformationTheory.finiteShannonEntropy
        (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
      InformationTheory.finiteShannonEntropy (fun l ↦ (px.weights l : ℝ)))
  let B : ℕ → Ω → ℝ := fun m ω ↦ √(ny m : ℝ) *
    (InformationTheory.finiteShannonEntropy
        (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
      InformationTheory.finiteShannonEntropy (fun l ↦ (py.weights l : ℝ)))
  let c : ℕ → ℝ := fun m ↦ -√((nx m : ℝ) / (ny m : ℝ))
  have hc : Tendsto c atTop (𝓝 (-√r)) :=
    (Real.continuous_sqrt.tendsto r |>.comp hr_lim).neg
  have hX_meas : AEMeasurable (fun ω m ↦ X m ω) P :=
    AEMeasurable.of_eval fun m ↦ (hX m).aemeasurable
  have hY_meas : AEMeasurable (fun ω m ↦ Y m ω) P :=
    AEMeasurable.of_eval fun m ↦ (hY m).aemeasurable
  have hindAB : ∀ m, IndepFun (A m) (B m) P := by
    intro m
    let φ : (ℕ → ιx) → ℝ := fun x ↦ √(nx m : ℝ) *
      (seqEmpiricalEntropy (nx m) x -
        InformationTheory.finiteShannonEntropy (fun l ↦ (px.weights l : ℝ)))
    let ψ : (ℕ → ιy) → ℝ := fun y ↦ √(ny m : ℝ) *
      (seqEmpiricalEntropy (ny m) y -
        InformationTheory.finiteShannonEntropy (fun l ↦ (py.weights l : ℝ)))
    have hφ : Measurable φ :=
      ((measurable_seqEmpiricalEntropy (nx m)).sub_const _).const_mul _
    have hψ : Measurable ψ :=
      ((measurable_seqEmpiricalEntropy (ny m)).sub_const _).const_mul _
    exact hindepXY.comp₀ hX_meas hY_meas hφ.aemeasurable hψ.aemeasurable
  have hsum := tendstoInDistribution_add_mul_of_indepFun hcltX hcltY hc hindAB
  have hvar_eq : asymptoticEntropyRateVarNNReal px +
      NNReal.mk ((-√r) ^ 2) (sq_nonneg (-√r)) * asymptoticEntropyRateVarNNReal py =
      asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py := by
    congr 2
    exact NNReal.coe_injective (by simp [Real.sq_sqrt hr_nonneg])
  have hlim_eq :
      (⟨((gaussianReal 0 (asymptoticEntropyRateVarNNReal px)).prod
          (gaussianReal 0 (asymptoticEntropyRateVarNNReal py))).map
          (fun ω' : ℝ × ℝ ↦ ω'.1 + (-√r) * ω'.2),
        isProbabilityMeasure_map_of_aemeasurable _
          hsum.aemeasurable_limit⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
          NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)).map id, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((gaussianReal 0 (asymptoticEntropyRateVarNNReal px)).prod
        (gaussianReal 0 (asymptoticEntropyRateVarNNReal py))).map
        (fun ω' : ℝ × ℝ ↦ ω'.1 + (-√r) * ω'.2) =
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)).map id
    rw [map_fst_add_mul_snd_gaussianReal, hvar_eq, Measure.map_id]
  have htrans : TendstoInDistribution (fun m ω ↦ A m ω + c m * B m ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)) :=
    ⟨hsum.forall_aemeasurable, aemeasurable_id, hlim_eq ▸ hsum.tendsto⟩
  have hY_aem : ∀ m : ℕ, AEMeasurable (fun ω ↦ √(nx m : ℝ) *
      ((InformationTheory.finiteShannonEntropy
          (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
          simplexShannonEntropy px) -
        (InformationTheory.finiteShannonEntropy
          (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
          simplexShannonEntropy py))) P := by
    intro m
    have hmx : AEMeasurable (fun ω ↦ InformationTheory.finiteShannonEntropy
        (multinomialFreq (nx m) (empiricalCounts (nx m) X ω))) P :=
      (measurable_seqEmpiricalEntropy (nx m)).comp_aemeasurable hX_meas
    have hmy : AEMeasurable (fun ω ↦ InformationTheory.finiteShannonEntropy
        (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω))) P :=
      (measurable_seqEmpiricalEntropy (ny m)).comp_aemeasurable hY_meas
    exact ((hmx.sub_const _).sub (hmy.sub_const _)).const_mul _
  refine htrans.congr' hY_aem ?_ .rfl
  filter_upwards [htendY.eventually (eventually_ge_atTop 1)] with m hm
  refine Eventually.of_forall fun ω ↦ ?_
  have hny_pos : (0 : ℝ) < ny m := Nat.cast_pos.mpr hm
  have hnx_nonneg : (0 : ℝ) ≤ nx m := Nat.cast_nonneg (nx m)
  have hsqrt_mul : √((nx m : ℝ) / (ny m : ℝ)) * √(ny m : ℝ) = √(nx m : ℝ) := by
    rw [Real.sqrt_div hnx_nonneg, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hny_pos).ne']
  dsimp only [A, B, c]
  simp_rw [simplexShannonEntropy_def, InformationTheory.finiteShannonEntropy_def]
  calc
    √(nx m : ℝ) * (-∑ l : ιx,
          multinomialFreq (nx m) (empiricalCounts (nx m) X ω) l *
            Real.log (multinomialFreq (nx m) (empiricalCounts (nx m) X ω) l) -
          -∑ l : ιx, (px.weights l : ℝ) * Real.log (px.weights l : ℝ)) +
        -√((nx m : ℝ) / (ny m : ℝ)) * (√(ny m : ℝ) * (-∑ l : ιy,
          multinomialFreq (ny m) (empiricalCounts (ny m) Y ω) l *
            Real.log (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω) l) -
          -∑ l : ιy, (py.weights l : ℝ) * Real.log (py.weights l : ℝ)))
        = √(nx m : ℝ) * (-∑ l : ιx,
            multinomialFreq (nx m) (empiricalCounts (nx m) X ω) l *
              Real.log (multinomialFreq (nx m) (empiricalCounts (nx m) X ω) l) -
            -∑ l : ιx, (px.weights l : ℝ) * Real.log (px.weights l : ℝ)) -
          (√((nx m : ℝ) / (ny m : ℝ)) * √(ny m : ℝ)) *
            (-∑ l : ιy,
              multinomialFreq (ny m) (empiricalCounts (ny m) Y ω) l *
                Real.log (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω) l) -
              -∑ l : ιy, (py.weights l : ℝ) * Real.log (py.weights l : ℝ)) := by ring
    _ = _ := by rw [hsqrt_mul]; ring

/-- **Two-sample Central Limit Theorem for equal sample horizons** (`nx = ny = n`). -/
theorem tendstoInDistribution_twoSampleShannonEntropy_equal_clt
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((InformationTheory.finiteShannonEntropy
            (multinomialFreq n (empiricalCounts n X ω)) -
            simplexShannonEntropy px) -
          (InformationTheory.finiteShannonEntropy
            (multinomialFreq n (empiricalCounts n Y ω)) -
            simplexShannonEntropy py)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticTwoSampleEntropyRateVarNNReal px py)) := by
  have hr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_self hn_pos.ne').symm
  have hclt := tendstoInDistribution_twoSampleShannonEntropy_clt px py hindepX hX hindepY hY
    hindepXY tendsto_id tendsto_id zero_le_one hr_lim
  have hv : asymptoticEntropyRateVarNNReal px +
      NNReal.mk 1 zero_le_one * asymptoticEntropyRateVarNNReal py =
      asymptoticTwoSampleEntropyRateVarNNReal px py := by
    apply NNReal.coe_injective
    simp [asymptoticTwoSampleEntropyRateVarNNReal_def]
  exact hv ▸ hclt

/-- **Bias-corrected two-sample Central Limit Theorem** (`Sec:Hypothesis`, lines 622–625):
`√(nx m) * ((H(p̂_{x,m}) - H(p̂_{y,m})) - μ_{W,m})` converges in distribution to
`N(0, σ²_{p_x} + r * σ²_{p_y})` as `nx m, ny m → ∞` with `nx m / ny m → r`. -/
theorem tendstoInDistribution_twoSampleShannonEntropy_corrected_unequal_clt
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P)
    {nx ny : ℕ → ℕ} (htendX : Tendsto nx atTop atTop) (htendY : Tendsto ny atTop atTop)
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hr_lim : Tendsto (fun m : ℕ ↦ (nx m : ℝ) / (ny m : ℝ)) atTop (𝓝 r)) :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(nx m : ℝ) *
        ((InformationTheory.finiteShannonEntropy
            (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
          InformationTheory.finiteShannonEntropy
            (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω))) -
          twoSampleCorrectedMean (nx m) px (ny m) py))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)) := by
  have hcltX := (tendstoInDistribution_shannonEntropy_sub_correctedMean px hindepX hX).comp_tendsto
    htendX
  have hcltY := (tendstoInDistribution_shannonEntropy_sub_correctedMean py hindepY hY).comp_tendsto
    htendY
  let A : ℕ → Ω → ℝ := fun m ω ↦ √(nx m : ℝ) *
    (InformationTheory.finiteShannonEntropy
        (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
      correctedEntropyMean (nx m) px)
  let B : ℕ → Ω → ℝ := fun m ω ↦ √(ny m : ℝ) *
    (InformationTheory.finiteShannonEntropy
        (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
      correctedEntropyMean (ny m) py)
  let c : ℕ → ℝ := fun m ↦ -√((nx m : ℝ) / (ny m : ℝ))
  have hc : Tendsto c atTop (𝓝 (-√r)) :=
    (Real.continuous_sqrt.tendsto r |>.comp hr_lim).neg
  have hX_meas : AEMeasurable (fun ω m ↦ X m ω) P :=
    AEMeasurable.of_eval fun m ↦ (hX m).aemeasurable
  have hY_meas : AEMeasurable (fun ω m ↦ Y m ω) P :=
    AEMeasurable.of_eval fun m ↦ (hY m).aemeasurable
  have hindAB : ∀ m, IndepFun (A m) (B m) P := by
    intro m
    let φ : (ℕ → ιx) → ℝ := fun x ↦ √(nx m : ℝ) *
      (seqEmpiricalEntropy (nx m) x - correctedEntropyMean (nx m) px)
    let ψ : (ℕ → ιy) → ℝ := fun y ↦ √(ny m : ℝ) *
      (seqEmpiricalEntropy (ny m) y - correctedEntropyMean (ny m) py)
    have hφ : Measurable φ :=
      ((measurable_seqEmpiricalEntropy (nx m)).sub_const _).const_mul _
    have hψ : Measurable ψ :=
      ((measurable_seqEmpiricalEntropy (ny m)).sub_const _).const_mul _
    exact hindepXY.comp₀ hX_meas hY_meas hφ.aemeasurable hψ.aemeasurable
  have hsum := tendstoInDistribution_add_mul_of_indepFun hcltX hcltY hc hindAB
  have hvar_eq : asymptoticEntropyRateVarNNReal px +
      NNReal.mk ((-√r) ^ 2) (sq_nonneg (-√r)) * asymptoticEntropyRateVarNNReal py =
      asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py := by
    congr 2
    exact NNReal.coe_injective (by simp [Real.sq_sqrt hr_nonneg])
  have hlim_eq :
      (⟨((gaussianReal 0 (asymptoticEntropyRateVarNNReal px)).prod
          (gaussianReal 0 (asymptoticEntropyRateVarNNReal py))).map
          (fun ω' : ℝ × ℝ ↦ ω'.1 + (-√r) * ω'.2),
        isProbabilityMeasure_map_of_aemeasurable _
          hsum.aemeasurable_limit⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
          NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)).map id, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((gaussianReal 0 (asymptoticEntropyRateVarNNReal px)).prod
        (gaussianReal 0 (asymptoticEntropyRateVarNNReal py))).map
        (fun ω' : ℝ × ℝ ↦ ω'.1 + (-√r) * ω'.2) =
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)).map id
    rw [map_fst_add_mul_snd_gaussianReal, hvar_eq, Measure.map_id]
  have htrans : TendstoInDistribution (fun m ω ↦ A m ω + c m * B m ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py)) :=
    ⟨hsum.forall_aemeasurable, aemeasurable_id, hlim_eq ▸ hsum.tendsto⟩
  have hY_aem : ∀ m : ℕ, AEMeasurable (fun ω ↦ √(nx m : ℝ) *
      ((InformationTheory.finiteShannonEntropy
          (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
        InformationTheory.finiteShannonEntropy
          (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω))) -
        twoSampleCorrectedMean (nx m) px (ny m) py)) P := by
    intro m
    have hmx : AEMeasurable (fun ω ↦ InformationTheory.finiteShannonEntropy
        (multinomialFreq (nx m) (empiricalCounts (nx m) X ω))) P :=
      (measurable_seqEmpiricalEntropy (nx m)).comp_aemeasurable hX_meas
    have hmy : AEMeasurable (fun ω ↦ InformationTheory.finiteShannonEntropy
        (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω))) P :=
      (measurable_seqEmpiricalEntropy (ny m)).comp_aemeasurable hY_meas
    exact ((hmx.sub hmy).sub_const _).const_mul _
  refine htrans.congr' hY_aem ?_ .rfl
  filter_upwards [htendY.eventually (eventually_ge_atTop 1)] with m hm
  refine Eventually.of_forall fun ω ↦ ?_
  have hny_pos : (0 : ℝ) < ny m := Nat.cast_pos.mpr hm
  have hnx_nonneg : (0 : ℝ) ≤ nx m := Nat.cast_nonneg (nx m)
  have hsqrt_mul : √((nx m : ℝ) / (ny m : ℝ)) * √(ny m : ℝ) = √(nx m : ℝ) := by
    rw [Real.sqrt_div hnx_nonneg, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hny_pos).ne']
  dsimp only [A, B, c]
  rw [twoSampleCorrectedMean_def]
  calc
    √(nx m : ℝ) * (InformationTheory.finiteShannonEntropy
          (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
          correctedEntropyMean (nx m) px) +
        -√((nx m : ℝ) / (ny m : ℝ)) * (√(ny m : ℝ) * (InformationTheory.finiteShannonEntropy
          (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
          correctedEntropyMean (ny m) py))
        = √(nx m : ℝ) * (InformationTheory.finiteShannonEntropy
            (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
            correctedEntropyMean (nx m) px) -
          (√((nx m : ℝ) / (ny m : ℝ)) * √(ny m : ℝ)) *
            (InformationTheory.finiteShannonEntropy
              (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
              correctedEntropyMean (ny m) py) := by ring
    _ = _ := by rw [hsqrt_mul]; ring

/-- **Bias-corrected two-sample Central Limit Theorem for equal sample horizons** (`nx = ny = n`).
-/
theorem tendstoInDistribution_twoSampleShannonEntropy_corrected_clt
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((InformationTheory.finiteShannonEntropy
            (multinomialFreq n (empiricalCounts n X ω)) -
          InformationTheory.finiteShannonEntropy
            (multinomialFreq n (empiricalCounts n Y ω))) -
          twoSampleCorrectedMean n px n py))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticTwoSampleEntropyRateVarNNReal px py)) := by
  have hr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_self hn_pos.ne').symm
  have hclt := tendstoInDistribution_twoSampleShannonEntropy_corrected_unequal_clt
    px py hindepX hX hindepY hY hindepXY tendsto_id tendsto_id zero_le_one hr_lim
  have hv : asymptoticEntropyRateVarNNReal px +
      NNReal.mk 1 zero_le_one * asymptoticEntropyRateVarNNReal py =
      asymptoticTwoSampleEntropyRateVarNNReal px py := by
    apply NNReal.coe_injective
    simp [asymptoticTwoSampleEntropyRateVarNNReal_def]
  exact hv ▸ hclt

private lemma aemeasurable_asymptoticEntropyRateVar_empiricalFreqSimplex
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : Convexity.StdSimplex ℝ≥0 ι) {X : ℕ → Ω → ι}
    (hindep : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P)
    {n : ℕ} (hn : 0 < n) :
    AEMeasurable (fun ω ↦ asymptoticEntropyRateVar (empiricalFreqSimplex hn X ω)) P := by
  have hrew : (fun ω ↦ asymptoticEntropyRateVar (empiricalFreqSimplex hn X ω)) =
      fun ω ↦ euclideanEntropyRateVar (multinomialFreqEuclidean n (empiricalCounts n X ω)) := by
    ext ω
    exact (euclideanEntropyRateVar_multinomialFreqEuclidean hn (empiricalCounts n X ω)
      (sum_empiricalCounts n X ω)).symm
  rw [hrew]
  exact continuous_euclideanEntropyRateVar.measurable.comp_aemeasurable
    (aemeasurable_multinomialFreqEuclidean_seq p hindep hX n)

private lemma tendsto_measureReal_add_mul_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {U V : ℕ → Ω → ℝ} {a : ℕ → ℝ} {u₀ v₀ a₀ : ℝ}
    (hU : ∀ ε > 0, Tendsto (fun m ↦ P.real {ω | ε ≤ |U m ω - u₀|}) atTop (𝓝 0))
    (hV : ∀ ε > 0, Tendsto (fun m ↦ P.real {ω | ε ≤ |V m ω - v₀|}) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 a₀)) :
    ∀ ε > 0, Tendsto (fun m ↦ P.real {ω | ε ≤ |(U m ω + a m * V m ω) - (u₀ + a₀ * v₀)|})
      atTop (𝓝 0) := by
  intro ε hε
  let M : ℝ := |a₀| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (3 * (M + |v₀| + 1))
  have hδ_pos : 0 < δ := by positivity
  have ha_ev : ∀ᶠ m in atTop, |a m - a₀| < min δ 1 :=
    Metric.tendsto_nhds.mp ha (min δ 1) (lt_min hδ_pos zero_lt_one)
  have hsum_zero :
      Tendsto (fun m ↦ P.real {ω | δ ≤ |U m ω - u₀|} + P.real {ω | δ ≤ |V m ω - v₀|})
        atTop (𝓝 (0 + 0)) :=
    (hU δ hδ_pos).add (hV δ hδ_pos)
  rw [add_zero] at hsum_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [ha_ev] with m hm
  have hsub : {ω | ε ≤ |(U m ω + a m * V m ω) - (u₀ + a₀ * v₀)|} ⊆
      {ω | δ ≤ |U m ω - u₀|} ∪ {ω | δ ≤ |V m ω - v₀|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot
    obtain ⟨hU_lt, hV_lt⟩ := hnot
    have ha_lt1 : |a m - a₀| < 1 := lt_of_lt_of_le hm (min_le_right _ _)
    have ha_ltδ : |a m - a₀| < δ := lt_of_lt_of_le hm (min_le_left _ _)
    have ham_le : |a m| ≤ M := by
      calc
        |a m| = |(a m - a₀) + a₀| := by ring_nf
        _ ≤ |a m - a₀| + |a₀| := abs_add_le _ _
        _ ≤ 1 + |a₀| := add_le_add ha_lt1.le le_rfl
        _ = M := by ring
    have hid : (U m ω + a m * V m ω) - (u₀ + a₀ * v₀) =
        (U m ω - u₀) + a m * (V m ω - v₀) + (a m - a₀) * v₀ := by ring
    have htri : |(U m ω + a m * V m ω) - (u₀ + a₀ * v₀)| ≤
        |U m ω - u₀| + |a m| * |V m ω - v₀| + |a m - a₀| * |v₀| := by
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]))
    have h1 : |U m ω - u₀| ≤ δ := hU_lt.le
    have h2 : |a m| * |V m ω - v₀| ≤ M * δ :=
      mul_le_mul ham_le hV_lt.le (abs_nonneg _) hM_pos.le
    have h3 : |a m - a₀| * |v₀| ≤ δ * |v₀| :=
      mul_le_mul ha_ltδ.le le_rfl (abs_nonneg _) hδ_pos.le
    have hden_pos : 0 < 3 * (M + |v₀| + 1) := by positivity
    have hbound : δ + M * δ + δ * |v₀| < ε := by
      have hfactor : δ + M * δ + δ * |v₀| = (M + |v₀| + 1) * δ := by ring
      rw [hfactor]
      dsimp only [δ]
      have hlt : (M + |v₀| + 1) * (ε / (3 * (M + |v₀| + 1))) = ε / 3 := by
        field_simp [hden_pos.ne']
      rw [hlt]
      linarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Studentized asymptotic normality of the two-sample Bandt–Pompe entropy test statistic**
(`Eq:Epsilon`, `main.tex:635`) for unequal sample sizes: under `H₀ : H(p_x) = H(p_y)` and
non-degenerate pooled variance rate `0 < σ²_{p_x} + r * σ²_{p_y}` with `nx m, ny m → ∞` and
`nx m / ny m → r` (`0 ≤ r`), the Studentized statistic
`ϵ_m = (H(p̂_{x,m}) - H(p̂_{y,m})) / √(σ²_{nx m, p̂_{x,m}} + σ²_{ny m, p̂_{y,m}})`
converges in distribution to the standard normal law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_twoSampleEntropyStatistic_unequal
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    (hH0 : simplexShannonEntropy px = simplexShannonEntropy py)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P)
    {nx ny : ℕ → ℕ} (hnx : ∀ m, 0 < nx m) (hny : ∀ m, 0 < ny m)
    (htendX : Tendsto nx atTop atTop) (htendY : Tendsto ny atTop atTop)
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hr_lim : Tendsto (fun m : ℕ ↦ (nx m : ℝ) / (ny m : ℝ)) atTop (𝓝 r))
    (hvar_pos : 0 < asymptoticEntropyRateVar px + r * asymptoticEntropyRateVar py) :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ twoSampleEntropyStatistic
        (nx m) (empiricalFreqSimplex (hnx m) X ω)
        (ny m) (empiricalFreqSimplex (hny m) Y ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let c : ℝ := √(asymptoticEntropyRateVar px + r * asymptoticEntropyRateVar py)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hvar_pos
  have hc_sq : NNReal.mk (c ^ 2) (sq_nonneg c) =
      asymptoticEntropyRateVarNNReal px +
        NNReal.mk r hr_nonneg * asymptoticEntropyRateVarNNReal py := by
    apply NNReal.coe_injective
    simp [c, Real.sq_sqrt hvar_pos.le]
  let Xnum : ℕ → Ω → ℝ := fun m ω ↦ √(nx m : ℝ) *
    ((InformationTheory.finiteShannonEntropy
        (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
        simplexShannonEntropy px) -
      (InformationTheory.finiteShannonEntropy
        (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
        simplexShannonEntropy py))
  let Sden : ℕ → Ω → ℝ := fun m ω ↦ √(nx m : ℝ) *
    twoSampleStdError (nx m) (empiricalFreqSimplex (hnx m) X ω)
      (ny m) (empiricalFreqSimplex (hny m) Y ω)
  have hnum_clt : TendstoInDistribution Xnum atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))) := by
    rw [hc_sq]
    exact tendstoInDistribution_twoSampleShannonEntropy_clt px py hindepX hX hindepY hY
      hindepXY htendX htendY hr_nonneg hr_lim
  have hden_eq : ∀ m ω, Sden m ω =
      √(asymptoticEntropyRateVar (empiricalFreqSimplex (hnx m) X ω) +
        ((nx m : ℝ) / (ny m : ℝ)) *
          asymptoticEntropyRateVar (empiricalFreqSimplex (hny m) Y ω)) := by
    intro m ω
    dsimp only [Sden]
    rw [twoSampleStdError_def, twoSampleEntropyVar_def, asymptoticEntropyVar_def,
      asymptoticEntropyVar_def]
    have hnx_pos : (0 : ℝ) < nx m := Nat.cast_pos.mpr (hnx m)
    have hny_pos : (0 : ℝ) < ny m := Nat.cast_pos.mpr (hny m)
    rw [← Real.sqrt_mul hnx_pos.le]
    congr 1
    field_simp [hnx_pos.ne', hny_pos.ne']
  have hden_aem : ∀ m, AEMeasurable (Sden m) P := by
    intro m
    have hfun : Sden m = fun ω ↦
        √(asymptoticEntropyRateVar (empiricalFreqSimplex (hnx m) X ω) +
          ((nx m : ℝ) / (ny m : ℝ)) *
            asymptoticEntropyRateVar (empiricalFreqSimplex (hny m) Y ω)) :=
      funext (hden_eq m)
    rw [hfun]
    exact ((aemeasurable_asymptoticEntropyRateVar_empiricalFreqSimplex px hindepX hX (hnx m)).add
      ((aemeasurable_asymptoticEntropyRateVar_empiricalFreqSimplex py hindepY hY (hny m)).const_mul
        _)).sqrt
  have hinside_prob : ∀ ε > 0,
      Tendsto (fun m ↦ P.real {ω | ε ≤
        |(asymptoticEntropyRateVar (empiricalFreqSimplex (hnx m) X ω) +
          ((nx m : ℝ) / (ny m : ℝ)) *
            asymptoticEntropyRateVar (empiricalFreqSimplex (hny m) Y ω)) -
          (asymptoticEntropyRateVar px + r * asymptoticEntropyRateVar py)|})
        atTop (𝓝 0) :=
    tendsto_measureReal_add_mul_ge
      (fun ε hε ↦ tendsto_measureReal_asymptoticEntropyRateVar_sub_ge px hindepX hX hnx htendX hε)
      (fun ε hε ↦ tendsto_measureReal_asymptoticEntropyRateVar_sub_ge py hindepY hY hny htendY hε)
      hr_lim
  have hden_prob : ∀ ε > 0,
      Tendsto (fun m ↦ P.real {ω | ε ≤ |Sden m ω - c|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := asymptoticEntropyRateVar px +
        r * asymptoticEntropyRateVar py)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
      (hinside_prob δ hδ_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hden_eq m ω] at hω
    by_contra! hlt
    have hdist : dist (√(asymptoticEntropyRateVar (empiricalFreqSimplex (hnx m) X ω) +
        ((nx m : ℝ) / (ny m : ℝ)) *
          asymptoticEntropyRateVar (empiricalFreqSimplex (hny m) Y ω))) c < ε :=
      hδ hlt
    rw [Real.dist_eq] at hdist
    exact not_le_of_gt hdist hω
  have hratio := ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std
    hc_pos hnum_clt HasLaw.id HasLaw.id hden_aem hden_prob
  have hstat_eq : ∀ m ω,
      twoSampleEntropyStatistic
        (nx m) (empiricalFreqSimplex (hnx m) X ω)
        (ny m) (empiricalFreqSimplex (hny m) Y ω) = Xnum m ω / Sden m ω := by
    intro m ω
    have hsqrt_pos : 0 < √(nx m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hnx m))
    dsimp only [Xnum, Sden]
    rw [twoSampleEntropyStatistic_def, simplexShannonEntropy_empiricalFreqSimplex,
      simplexShannonEntropy_empiricalFreqSimplex,
      show InformationTheory.finiteShannonEntropy
          (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
        InformationTheory.finiteShannonEntropy
          (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) =
        (InformationTheory.finiteShannonEntropy
            (multinomialFreq (nx m) (empiricalCounts (nx m) X ω)) -
          simplexShannonEntropy px) -
        (InformationTheory.finiteShannonEntropy
            (multinomialFreq (ny m) (empiricalCounts (ny m) Y ω)) -
          simplexShannonEntropy py) by rw [hH0]; ring,
      mul_div_mul_left _ _ hsqrt_pos.ne']
  have hstat_aem : ∀ m : ℕ, AEMeasurable (fun ω ↦ twoSampleEntropyStatistic
      (nx m) (empiricalFreqSimplex (hnx m) X ω)
      (ny m) (empiricalFreqSimplex (hny m) Y ω)) P := by
    intro m
    rw [show (fun ω ↦ twoSampleEntropyStatistic
        (nx m) (empiricalFreqSimplex (hnx m) X ω)
        (ny m) (empiricalFreqSimplex (hny m) Y ω)) = fun ω ↦ Xnum m ω / Sden m ω from
      funext (hstat_eq m)]
    exact (hnum_clt.forall_aemeasurable m).div (hden_aem m)
  exact hratio.congr' hstat_aem
    (Eventually.of_forall fun m ↦ Eventually.of_forall fun ω ↦ (hstat_eq m ω).symm) .rfl

/-- **Studentized asymptotic normality of the two-sample test statistic for equal sample
horizons** (`nx n = n + 1`, `ny n = n + 1`): under `H₀ : H(p_x) = H(p_y)` and non-degenerate
pooled variance `0 < σ²_{p_x} + σ²_{p_y}`, `ϵ_n → gaussianReal 0 1` in distribution. -/
theorem tendstoInDistribution_twoSampleEntropyStatistic_equal
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    (hH0 : simplexShannonEntropy px = simplexShannonEntropy py)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P)
    (hvar_pos : 0 < asymptoticTwoSampleEntropyRateVar px py) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ twoSampleEntropyStatistic
        (n + 1) (empiricalFreqSimplex (Nat.succ_pos n) X ω)
        (n + 1) (empiricalFreqSimplex (Nat.succ_pos n) Y ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have htend : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hr_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (Nat.cast_pos.mpr (Nat.succ_pos n)).ne').symm
  rw [asymptoticTwoSampleEntropyRateVar_def] at hvar_pos
  exact tendstoInDistribution_twoSampleEntropyStatistic_unequal px py hH0 hindepX hX hindepY hY
    hindepXY Nat.succ_pos Nat.succ_pos htend htend zero_le_one hr_lim (by simpa using hvar_pos)

/-- **Uniform Pólya CDF convergence for the Studentized two-sample entropy test statistic**
(unequal sample horizons): under `H₀ : H(p_x) = H(p_y)` and `0 < σ²_{p_x} + r * σ²_{p_y}`,
`sup_{z ∈ ℝ} |Pr(ϵ_m ≤ z) - Φ(z)| → 0` as `nx m, ny m → ∞` with `nx m / ny m → r`. -/
theorem tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    (hH0 : simplexShannonEntropy px = simplexShannonEntropy py)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P)
    {nx ny : ℕ → ℕ} (hnx : ∀ m, 0 < nx m) (hny : ∀ m, 0 < ny m)
    (htendX : Tendsto nx atTop atTop) (htendY : Tendsto ny atTop atTop)
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hr_lim : Tendsto (fun m : ℕ ↦ (nx m : ℝ) / (ny m : ℝ)) atTop (𝓝 r))
    (hvar_pos : 0 < asymptoticEntropyRateVar px + r * asymptoticEntropyRateVar py) :
    Tendsto (fun m : ℕ ↦ sSup (Set.range fun z : ℝ ↦
      |P.real {ω | twoSampleEntropyStatistic
        (nx m) (empiricalFreqSimplex (hnx m) X ω)
        (ny m) (empiricalFreqSimplex (hny m) Y ω) ≤ z} -
        ProbabilityTheory.cdf (gaussianReal 0 1) z|))
      atTop (𝓝 0) := by
  have hclt := tendstoInDistribution_twoSampleEntropyStatistic_unequal px py hH0 hindepX hX
    hindepY hY hindepXY hnx hny htendX htendY hr_nonneg hr_lim hvar_pos
  exact (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    one_ne_zero hclt.forall_aemeasurable HasLaw.id).mp hclt

/-- **Uniform Pólya CDF convergence for the Studentized two-sample test statistic** (equal sample
horizons `nx n = n + 1`, `ny n = n + 1`). -/
theorem tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_equal
    [Fintype ιx] [DecidableEq ιx] [MeasurableSpace ιx] [MeasurableSingletonClass ιx]
    [Fintype ιy] [DecidableEq ιy] [MeasurableSpace ιy] [MeasurableSingletonClass ιy]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy)
    (hH0 : simplexShannonEntropy px = simplexShannonEntropy py)
    {X : ℕ → Ω → ιx} {Y : ℕ → Ω → ιy}
    (hindepX : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure px) P)
    (hindepY : iIndepFun Y P) (hY : ∀ m, HasLaw (Y m) (categoricalMeasure py) P)
    (hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P)
    (hvar_pos : 0 < asymptoticTwoSampleEntropyRateVar px py) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun z : ℝ ↦
      |P.real {ω | twoSampleEntropyStatistic
        (n + 1) (empiricalFreqSimplex (Nat.succ_pos n) X ω)
        (n + 1) (empiricalFreqSimplex (Nat.succ_pos n) Y ω) ≤ z} -
        ProbabilityTheory.cdf (gaussianReal 0 1) z|))
      atTop (𝓝 0) := by
  have htend : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hr_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (Nat.cast_pos.mpr (Nat.succ_pos n)).ne').symm
  rw [asymptoticTwoSampleEntropyRateVar_def] at hvar_pos
  exact tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal px py hH0 hindepX hX hindepY hY
    hindepXY Nat.succ_pos Nat.succ_pos htend htend zero_le_one hr_lim (by simpa using hvar_pos)

end TwoSampleAsymptotics

/-! ### 2. Cross-Dimension, Unequal-Horizon Non-Vacuity Witness -/

section HypothesisTestWitness

private lemma sum_fin_6_piecewise (f : ℝ → ℝ) :
    (∑ i : Fin 6, f (if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8)) =
      2 * f (1 / 4) + 4 * f (1 / 8) := by
  let S2 : Finset (Fin 6) := {0, 1}
  rw [← Finset.sum_sdiff (by decide : S2 ⊆ Finset.univ)]
  have hge : ∀ i ∈ Finset.univ \ S2, ¬ (i.1 < 2) := by decide
  have htail : (∑ i ∈ Finset.univ \ S2, f (if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8)) =
      4 * f (1 / 8) := by
    have hterm : ∀ i ∈ Finset.univ \ S2,
        f (if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8) = f (1 / 8) :=
      fun i hi ↦ by simp only [hge i hi, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      (by decide : (Finset.univ \ S2).card = 4), nsmul_eq_mul]
    norm_num
  have hhead : (∑ i ∈ S2, f (if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8)) = 2 * f (1 / 4) := by
    dsimp only [S2]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_succ, Nat.one_lt_succ_succ, ↓reduceIte]
    ring
  rw [htail, hhead]
  ring

private lemma sum_fin_24_piecewise (f : ℝ → ℝ) :
    (∑ i : Fin 24,
      f (if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
        if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128)) =
    f (1 / 2) + f (1 / 4) + f (1 / 16) + f (1 / 32) + 20 * f (1 / 128) := by
  let S4 : Finset (Fin 24) := {0, 1, 2, 3}
  rw [← Finset.sum_sdiff (by decide : S4 ⊆ Finset.univ)]
  have hne : ∀ i ∈ Finset.univ \ S4,
      i.1 ≠ 0 ∧ i.1 ≠ 1 ∧ i.1 ≠ 2 ∧ i.1 ≠ 3 := by decide
  have htail : (∑ i ∈ Finset.univ \ S4,
      f (if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
        if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128)) =
      20 * f (1 / 128) := by
    have hterm : ∀ i ∈ Finset.univ \ S4,
        f (if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
          if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128) =
        f (1 / 128) := by
      intro i hi
      obtain ⟨h0, h1, h2, h3⟩ := hne i hi
      simp only [h0, h1, h2, h3, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      (by decide : (Finset.univ \ S4).card = 20), nsmul_eq_mul]
    norm_num
  have hhead : (∑ i ∈ S4,
      f (if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
        if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128)) =
      f (1 / 2) + f (1 / 4) + f (1 / 16) + f (1 / 32) := by
    dsimp only [S4]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h2 : ((2 : Fin 24) : ℕ) = 2 := rfl
    have h3 : ((3 : Fin 24) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, h2, h3, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero]
    ring
  rw [htail, hhead]
  ring

private def perm3EquivFin6 : Equiv.Perm (Fin 3) ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by decide)

private def perm4EquivFin24 : Equiv.Perm (Fin 4) ≃ Fin 24 :=
  Fintype.equivFinOfCardEq (by decide)

private def perm3WitnessFun : Equiv.Perm (Fin 3) → ℝ≥0 := fun π ↦
  if (perm3EquivFin6 π).1 < 2 then NNReal.mk (1 / 4) (by positivity)
  else NNReal.mk (1 / 8) (by positivity)

private def perm3WitnessSimplex : Convexity.StdSimplex ℝ≥0 (Equiv.Perm (Fin 3)) where
  weights := Finsupp.equivFunOnFinite.symm perm3WitnessFun
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    have hcoe : (fun π : Equiv.Perm (Fin 3) ↦ (perm3WitnessFun π : ℝ)) =
        fun π ↦ if (perm3EquivFin6 π).1 < 2 then (1 / 4 : ℝ) else 1 / 8 := by
      ext π
      dsimp only [perm3WitnessFun]
      split_ifs <;> rfl
    rw [hcoe, Equiv.sum_comp perm3EquivFin6
        (fun i : Fin 6 ↦ if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8),
      sum_fin_6_piecewise (fun t ↦ t)]
    norm_num

private lemma perm3WitnessSimplex_weights (π : Equiv.Perm (Fin 3)) :
    (perm3WitnessSimplex.weights π : ℝ) =
      if (perm3EquivFin6 π).1 < 2 then (1 / 4 : ℝ) else 1 / 8 := by
  change (Finsupp.equivFunOnFinite.symm perm3WitnessFun π : ℝ) = _
  rw [Finsupp.coe_equivFunOnFinite_symm]
  dsimp only [perm3WitnessFun]
  split_ifs <;> rfl

private def perm4WitnessFun : Equiv.Perm (Fin 4) → ℝ≥0 := fun π ↦
  if (perm4EquivFin24 π).1 = 0 then NNReal.mk (1 / 2) (by positivity)
  else if (perm4EquivFin24 π).1 = 1 then NNReal.mk (1 / 4) (by positivity)
  else if (perm4EquivFin24 π).1 = 2 then NNReal.mk (1 / 16) (by positivity)
  else if (perm4EquivFin24 π).1 = 3 then NNReal.mk (1 / 32) (by positivity)
  else NNReal.mk (1 / 128) (by positivity)

private def perm4WitnessSimplex : Convexity.StdSimplex ℝ≥0 (Equiv.Perm (Fin 4)) where
  weights := Finsupp.equivFunOnFinite.symm perm4WitnessFun
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    have hcoe : (fun π : Equiv.Perm (Fin 4) ↦ (perm4WitnessFun π : ℝ)) =
        fun π ↦
          if (perm4EquivFin24 π).1 = 0 then (1 / 2 : ℝ)
          else if (perm4EquivFin24 π).1 = 1 then 1 / 4
          else if (perm4EquivFin24 π).1 = 2 then 1 / 16
          else if (perm4EquivFin24 π).1 = 3 then 1 / 32 else 1 / 128 := by
      ext π
      dsimp only [perm4WitnessFun]
      split_ifs <;> rfl
    rw [hcoe, Equiv.sum_comp perm4EquivFin24
        (fun i : Fin 24 ↦ if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
          if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128),
      sum_fin_24_piecewise (fun t ↦ t)]
    norm_num

private lemma perm4WitnessSimplex_weights (π : Equiv.Perm (Fin 4)) :
    (perm4WitnessSimplex.weights π : ℝ) =
      if (perm4EquivFin24 π).1 = 0 then (1 / 2 : ℝ)
      else if (perm4EquivFin24 π).1 = 1 then 1 / 4
      else if (perm4EquivFin24 π).1 = 2 then 1 / 16
      else if (perm4EquivFin24 π).1 = 3 then 1 / 32 else 1 / 128 := by
  change (Finsupp.equivFunOnFinite.symm perm4WitnessFun π : ℝ) = _
  rw [Finsupp.coe_equivFunOnFinite_symm]
  dsimp only [perm4WitnessFun]
  split_ifs <;> rfl

private lemma log_inv_two_pow (k : ℕ) :
    Real.log (1 / (2 : ℝ) ^ k) = -(k : ℝ) * Real.log 2 := by
  rw [one_div, Real.log_inv, Real.log_pow]
  ring

/-- **Cross-dimension, unequal-horizon non-vacuity witness**: exhibits two full-support
probability distributions `px` on `Equiv.Perm (Fin 3)` (`D_x = 3, k_x = 6`) and `py` on
`Equiv.Perm (Fin 4)` (`D_y = 4, k_y = 24`) with distinct support dimensions (`6 ≠ 24`), strictly
positive asymptotic entropy variances (`0 < σ²_{p_x}`, `0 < σ²_{p_y}`), equal non-extremal Shannon
entropies `H(p_x) = H(p_y) ∈ (0, ln 6) ⊂ (0, ln 24)`, and an explicit product probability space
`(Ω, P)` carrying independent i.i.d. pattern sequences `X` and `Y` at unequal sample horizons
`nx m = 2 * m + 1`, `ny m = 3 * m + 1` (`nx m / ny m → 2 / 3`), jointly satisfying both
Studentized asymptotic normality `ϵ_m → N(0, 1)` and Pólya uniform CDF convergence. -/
theorem exists_twoSampleHypothesisTest_witness :
    ∃ (px : Convexity.StdSimplex ℝ≥0 (Equiv.Perm (Fin 3)))
      (py : Convexity.StdSimplex ℝ≥0 (Equiv.Perm (Fin 4)))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MeasurableSpace (Equiv.Perm (Fin 3)))
      (_ : MeasurableSingletonClass (Equiv.Perm (Fin 3)))
      (_ : MeasurableSpace (Equiv.Perm (Fin 4)))
      (_ : MeasurableSingletonClass (Equiv.Perm (Fin 4)))
      (X : ℕ → Ω → Equiv.Perm (Fin 3)) (Y : ℕ → Ω → Equiv.Perm (Fin 4)),
      (∀ π, 0 < (px.weights π : ℝ)) ∧
      (∀ π, 0 < (py.weights π : ℝ)) ∧
      simplexShannonEntropy px = simplexShannonEntropy py ∧
      0 < simplexShannonEntropy px ∧
      simplexShannonEntropy px < Real.log 6 ∧
      simplexShannonEntropy py < Real.log 24 ∧
      0 < asymptoticEntropyRateVar px ∧
      0 < asymptoticEntropyRateVar py ∧
      iIndepFun X P ∧
      (∀ m, HasLaw (X m) (categoricalMeasure px) P) ∧
      iIndepFun Y P ∧
      (∀ m, HasLaw (Y m) (categoricalMeasure py) P) ∧
      IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P ∧
      TendstoInDistribution
        (fun (m : ℕ) ω ↦ twoSampleEntropyStatistic
          (2 * m + 1) (empiricalFreqSimplex (by omega : 0 < 2 * m + 1) X ω)
          (3 * m + 1) (empiricalFreqSimplex (by omega : 0 < 3 * m + 1) Y ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) ∧
      Tendsto (fun m : ℕ ↦ sSup (Set.range fun z : ℝ ↦
        |P.real {ω | twoSampleEntropyStatistic
          (2 * m + 1) (empiricalFreqSimplex (by omega : 0 < 2 * m + 1) X ω)
          (3 * m + 1) (empiricalFreqSimplex (by omega : 0 < 3 * m + 1) Y ω) ≤ z} -
          ProbabilityTheory.cdf (gaussianReal 0 1) z|))
        atTop (𝓝 0) := by
  have hpx_pos : ∀ π : Equiv.Perm (Fin 3), 0 < (perm3WitnessSimplex.weights π : ℝ) := by
    intro π
    rw [perm3WitnessSimplex_weights]
    split_ifs <;> positivity
  have hpy_pos : ∀ π : Equiv.Perm (Fin 4), 0 < (perm4WitnessSimplex.weights π : ℝ) := by
    intro π
    rw [perm4WitnessSimplex_weights]
    split_ifs <;> positivity
  have hHx : simplexShannonEntropy perm3WitnessSimplex = (5 / 2 : ℝ) * Real.log 2 := by
    rw [simplexShannonEntropy_def]
    simp_rw [perm3WitnessSimplex_weights]
    rw [Equiv.sum_comp perm3EquivFin6
        (fun i : Fin 6 ↦ (if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8) *
          Real.log (if i.1 < 2 then (1 / 4 : ℝ) else 1 / 8)),
      sum_fin_6_piecewise (fun t ↦ t * Real.log t)]
    have h4 : (1 / 4 : ℝ) = 1 / (2 : ℝ) ^ 2 := by norm_num
    have h8 : (1 / 8 : ℝ) = 1 / (2 : ℝ) ^ 3 := by norm_num
    rw [h4, h8, log_inv_two_pow 2, log_inv_two_pow 3]
    norm_num
    ring
  have hHy : simplexShannonEntropy perm4WitnessSimplex = (5 / 2 : ℝ) * Real.log 2 := by
    rw [simplexShannonEntropy_def]
    simp_rw [perm4WitnessSimplex_weights]
    rw [Equiv.sum_comp perm4EquivFin24
        (fun i : Fin 24 ↦
          (if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
            if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128) *
          Real.log (if i.1 = 0 then (1 / 2 : ℝ) else if i.1 = 1 then 1 / 4 else
            if i.1 = 2 then 1 / 16 else if i.1 = 3 then 1 / 32 else 1 / 128)),
      sum_fin_24_piecewise (fun t ↦ t * Real.log t)]
    have h2 : (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ 1 := by norm_num
    have h4 : (1 / 4 : ℝ) = 1 / (2 : ℝ) ^ 2 := by norm_num
    have h16 : (1 / 16 : ℝ) = 1 / (2 : ℝ) ^ 4 := by norm_num
    have h32 : (1 / 32 : ℝ) = 1 / (2 : ℝ) ^ 5 := by norm_num
    have h128 : (1 / 128 : ℝ) = 1 / (2 : ℝ) ^ 7 := by norm_num
    rw [h2, h4, h16, h32, h128, log_inv_two_pow 1, log_inv_two_pow 2, log_inv_two_pow 4,
      log_inv_two_pow 5, log_inv_two_pow 7]
    norm_num
    ring
  have hHeq : simplexShannonEntropy perm3WitnessSimplex =
      simplexShannonEntropy perm4WitnessSimplex :=
    hHx.trans hHy.symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHpos : 0 < simplexShannonEntropy perm3WitnessSimplex := by
    rw [hHx]
    positivity
  have hHlt6 : simplexShannonEntropy perm3WitnessSimplex < Real.log 6 := by
    rw [hHx]
    have hlt : Real.log ((2 : ℝ) ^ 5) < Real.log ((6 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hHlt24 : simplexShannonEntropy perm4WitnessSimplex < Real.log 24 := by
    rw [hHy]
    have hlt : Real.log ((2 : ℝ) ^ 5) < Real.log ((24 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hvarx_pos : 0 < asymptoticEntropyRateVar perm3WitnessSimplex := by
    let π₀ := perm3EquivFin6.symm ⟨0, by decide⟩
    let π₂ := perm3EquivFin6.symm ⟨2, by decide⟩
    have hw0 : (perm3WitnessSimplex.weights π₀ : ℝ) = 1 / 4 := by
      rw [perm3WitnessSimplex_weights, perm3EquivFin6.apply_symm_apply]
      norm_num
    have hw2 : (perm3WitnessSimplex.weights π₂ : ℝ) = 1 / 8 := by
      rw [perm3WitnessSimplex_weights, perm3EquivFin6.apply_symm_apply]
      norm_num
    refine asymptoticEntropyRateVar_pos_of_pos_of_ne (l := π₀) (j := π₂) ?_ ?_ ?_
    · rw [hw0]; norm_num
    · rw [hw2]; norm_num
    · rw [hw0, hw2]; norm_num
  have hvary_pos : 0 < asymptoticEntropyRateVar perm4WitnessSimplex := by
    let π₀ := perm4EquivFin24.symm ⟨0, by decide⟩
    let π₁ := perm4EquivFin24.symm ⟨1, by decide⟩
    have hw0 : (perm4WitnessSimplex.weights π₀ : ℝ) = 1 / 2 := by
      rw [perm4WitnessSimplex_weights, perm4EquivFin24.apply_symm_apply]
      norm_num
    have hw1 : (perm4WitnessSimplex.weights π₁ : ℝ) = 1 / 4 := by
      rw [perm4WitnessSimplex_weights, perm4EquivFin24.apply_symm_apply]
      norm_num
    refine asymptoticEntropyRateVar_pos_of_pos_of_ne (l := π₀) (j := π₁) ?_ ?_ ?_
    · rw [hw0]; norm_num
    · rw [hw1]; norm_num
    · rw [hw0, hw1]; norm_num
  let instM3 : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let instS3 : MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  let instM4 : MeasurableSpace (Equiv.Perm (Fin 4)) := ⊤
  let instS4 : MeasurableSingletonClass (Equiv.Perm (Fin 4)) := ⟨fun _ ↦ trivial⟩
  let Ω₁ := ℕ → Equiv.Perm (Fin 3)
  let P₁ : Measure Ω₁ := Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure perm3WitnessSimplex)
  let Ω₂ := ℕ → Equiv.Perm (Fin 4)
  let P₂ : Measure Ω₂ := Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure perm4WitnessSimplex)
  let Ω := Ω₁ × Ω₂
  let P : Measure Ω := P₁.prod P₂
  let X : ℕ → Ω → Equiv.Perm (Fin 3) := fun m ω ↦ ω.1 m
  let Y : ℕ → Ω → Equiv.Perm (Fin 4) := fun m ω ↦ ω.2 m
  have h_fst : HasLaw (Prod.fst : Ω → Ω₁) P₁ P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have h_snd : HasLaw (Prod.snd : Ω → Ω₂) P₂ P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hX : ∀ m : ℕ, HasLaw (X m) (categoricalMeasure perm3WitnessSimplex) P := fun m ↦
    (HasLaw.mk (measurable_pi_apply m).aemeasurable
      (Measure.infinitePi_map_eval
        (fun _ : ℕ ↦ categoricalMeasure perm3WitnessSimplex) m)).fun_comp h_fst
  have hY : ∀ m : ℕ, HasLaw (Y m) (categoricalMeasure perm4WitnessSimplex) P := fun m ↦
    (HasLaw.mk (measurable_pi_apply m).aemeasurable
      (Measure.infinitePi_map_eval
        (fun _ : ℕ ↦ categoricalMeasure perm4WitnessSimplex) m)).fun_comp h_snd
  have hindepX : iIndepFun X P := by
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (X := X) (P := P)
      fun m ↦ (measurable_pi_apply m).comp measurable_fst).mpr ?_
    simp_rw [(hX _).map_eq]
    exact h_fst.map_eq
  have hindepY : iIndepFun Y P := by
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (X := Y) (P := P)
      fun m ↦ (measurable_pi_apply m).comp measurable_snd).mpr ?_
    simp_rw [(hY _).map_eq]
    exact h_snd.map_eq
  have hindepXY : IndepFun (fun ω m ↦ X m ω) (fun ω m ↦ Y m ω) P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  let nx : ℕ → ℕ := fun m ↦ 2 * m + 1
  let ny : ℕ → ℕ := fun m ↦ 3 * m + 1
  have hnx_pos : ∀ m, 0 < nx m := fun m ↦ by dsimp only [nx]; omega
  have hny_pos : ∀ m, 0 < ny m := fun m ↦ by dsimp only [ny]; omega
  have htendX : Tendsto nx atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by dsimp only [nx]; omega⟩
  have htendY : Tendsto ny atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by dsimp only [ny]; omega⟩
  have hr_lim : Tendsto (fun m : ℕ ↦ (nx m : ℝ) / (ny m : ℝ)) atTop (𝓝 (2 / 3 : ℝ)) := by
    have h2 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) + (m : ℝ)⁻¹) / ((3 : ℝ) + (m : ℝ)⁻¹))
        atTop (𝓝 (2 / 3 : ℝ)) := by
      have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have hnum : Tendsto (fun m : ℕ ↦ (2 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
      have hden : Tendsto (fun m : ℕ ↦ (3 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 3) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).add hinv
      exact hnum.div hden (by norm_num)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only [nx, ny]
    push_cast
    field_simp [hm_pos.ne']
  have hvar_pool : 0 < asymptoticEntropyRateVar perm3WitnessSimplex +
      (2 / 3 : ℝ) * asymptoticEntropyRateVar perm4WitnessSimplex := by
    positivity
  exact ⟨perm3WitnessSimplex, perm4WitnessSimplex, Ω, inferInstance, P, inferInstance,
    instM3, instS3, instM4, instS4, X, Y, hpx_pos, hpy_pos, hHeq, hHpos, hHlt6, hHlt24,
    hvarx_pos, hvary_pos, hindepX, hX, hindepY, hY, hindepXY,
    tendstoInDistribution_twoSampleEntropyStatistic_unequal perm3WitnessSimplex
      perm4WitnessSimplex hHeq hindepX hX hindepY hY hindepXY hnx_pos hny_pos htendX htendY
      (by norm_num) hr_lim hvar_pool,
    tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal perm3WitnessSimplex
      perm4WitnessSimplex hHeq hindepX hX hindepY hY hindepXY hnx_pos hny_pos htendX htendY
      (by norm_num) hr_lim hvar_pool⟩

end HypothesisTestWitness

end Papers.arxiv_2209_07650

end
