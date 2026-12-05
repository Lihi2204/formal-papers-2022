module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09080.Defs
public import TauCeti.Probability.Distributions.DirichletMultinomial.Moments
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Mixture

/-!
# Hierarchical Count-Categorical Moments, Covariances, and Overdispersion

This module formalizes the scalar and vector overdispersion framework, the general
total-expectation, total-variance, and total-covariance identities for hierarchical
count-categorical laws on `Measure (ι → ℕ)`, the closed-form marginal means, variances, and
off-diagonal covariances of all five working models (`ghNBDM`, `hPoMu`, `hNBDM`, `hPoDM`, `hNBMu`),
their marginal scalar overdispersions relative to the homogeneous Poisson baseline, and the
concentration limits as `zetaC → ∞` and `zetaD → ∞` from Chapter 3 of `arXiv:2210.09080v1`.

## Main declarations

* `Papers.«arxiv-2210.09080».scalarOverdispersion`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV`,
  `Papers.«arxiv-2210.09080».HasConstVectorOverdispersion`: scalar and constant-factor vector
  overdispersion functionals and predicates.
* `Papers.«arxiv-2210.09080».integral_natCast_krinsmanNBMeasure`,
  `Papers.«arxiv-2210.09080».variance_natCast_krinsmanNBMeasure`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV_krinsmanNB_poisson`,
  `Papers.«arxiv-2210.09080».hasConstVectorOverdispersion_dirichletMultinomial_multinomial`,
  `Papers.«arxiv-2210.09080».div_covariance_dirichletMultinomial_multinomial`: univariate
  negative-binomial and multivariate Dirichlet-multinomial overdispersions.
* `Papers.«arxiv-2210.09080».integral_eval_hierarchical_multinomial`,
  `Papers.«arxiv-2210.09080».integral_eval_hierarchical_dirichletMultinomial`,
  `Papers.«arxiv-2210.09080».variance_eval_hierarchical_multinomial`,
  `Papers.«arxiv-2210.09080».variance_eval_hierarchical_dirichletMultinomial`,
  `Papers.«arxiv-2210.09080».covariance_eval_hierarchical_multinomial_of_ne`,
  `Papers.«arxiv-2210.09080».covariance_eval_hierarchical_dirichletMultinomial_of_ne`: total
  expectations, variances, and off-diagonal covariances of hierarchical Multinomial and
  Dirichlet-Multinomial mixtures.
* `Papers.«arxiv-2210.09080».variance_eval_ghNBDMMeasure`,
  `Papers.«arxiv-2210.09080».covariance_eval_ghNBDMMeasure_of_ne`,
  `Papers.«arxiv-2210.09080».variance_eval_hPoMuMeasure`,
  `Papers.«arxiv-2210.09080».covariance_eval_hPoMuMeasure_of_ne`,
  `Papers.«arxiv-2210.09080».variance_eval_hNBDMMeasure`,
  `Papers.«arxiv-2210.09080».covariance_eval_hNBDMMeasure_of_ne`,
  `Papers.«arxiv-2210.09080».variance_eval_hPoDMMeasure`,
  `Papers.«arxiv-2210.09080».covariance_eval_hPoDMMeasure_of_ne`,
  `Papers.«arxiv-2210.09080».variance_eval_hNBMuMeasure`,
  `Papers.«arxiv-2210.09080».covariance_eval_hNBMuMeasure_of_ne`: closed-form working-model
  second-order moments.
* `Papers.«arxiv-2210.09080».scalarOverdispersionRV_eval_ghNBDM_poisson`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV_eval_hNBDM_poisson`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV_eval_hPoDM_poisson`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV_eval_hNBMu_poisson`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV_eval_hPoMu_poisson`,
  `Papers.«arxiv-2210.09080».scalarOverdispersionRV_eval_hPoMu_eq_poisson`: marginal scalar
  overdispersions and their concentration limits as `zetaC → ∞` and `zetaD → ∞`.

## Source correspondence

* `initial_droplet/failures.tex:82–108` (`\label{eq:scalar_overdispersion}`,
  `\label{eq:vector_overdispersion}`): `scalarOverdispersion`, `scalarOverdispersionRV`,
  `HasConstVectorOverdispersion`
* `initial_droplet/dens_het.tex:35–51` (`\label{eq:NB_overdispersion}`):
  `integral_natCast_krinsmanNBMeasure`, `variance_natCast_krinsmanNBMeasure`,
  `scalarOverdispersionRV_krinsmanNB_poisson`
* `initial_droplet/comp_het.tex:40–53` (`\label{eq:DM_overdispersion}`):
  `hasConstVectorOverdispersion_dirichletMultinomial_multinomial`,
  `div_covariance_dirichletMultinomial_multinomial`,
  `scalarOverdispersionRV_dirichletMultinomial_multinomial`
* `initial_droplet/cumulants.tex:6–51` (`\label{lem:HMult_variance}`,
  `\label{eq:HMult_variance}`, `\label{lem:HDirMult_variance}`, `\label{eq:HDirMult_variance}`,
  `\label{lem:HMult_covariance}`, `\label{eq:HMult_covariance}`, `\label{lem:HDirMult_covariance}`,
  `\label{eq:HDirMult_covariance}`): `integral_eval_hierarchical_multinomial`,
  `integral_eval_hierarchical_dirichletMultinomial`, `variance_eval_hierarchical_multinomial`,
  `variance_eval_hierarchical_dirichletMultinomial`,
  `covariance_eval_hierarchical_multinomial_of_ne`,
  `covariance_eval_hierarchical_dirichletMultinomial_of_ne`
* `initial_droplet/cumulants.tex:53–127` (`\label{eq:GHNBDM_variance}` through
  `\label{eq:HNBMu_covariance}`) & `initial_droplet/ghnbdm.tex:59–108`
  (`\label{eq:GHNBDM_overdispersion}` through `\label{eq:HNBMu_overdispersion}`): working-model
  means, variances, covariances, marginal overdispersions, and concentration limits.
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Scalar and Vector Overdispersion -/

section OverdispersionDefs

/-- Relative excess variance `(varY - varX) / varX` of a target variance `varY` with respect to a
baseline variance `varX` (`initial_droplet/failures.tex:87`, `eq:scalar_overdispersion`). -/
def scalarOverdispersion (varY varX : ℝ) : ℝ := (varY - varX) / varX

theorem scalarOverdispersion_def (varY varX : ℝ) :
    scalarOverdispersion varY varX = (varY - varX) / varX :=
  (rfl)

@[simp, grind =]
theorem scalarOverdispersion_self (v : ℝ) : scalarOverdispersion v v = 0 := by
  simp [scalarOverdispersion]

/-- Scalar overdispersion `(Var[Y; μY] - Var[X; μX]) / Var[X; μX]` of a real random variable `Y`
under `μY` with respect to `X` under `μX` (`initial_droplet/failures.tex:87`,
`eq:scalar_overdispersion`). -/
def scalarOverdispersionRV {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : Ω₂ → ℝ) (μY : Measure Ω₂) (X : Ω₁ → ℝ) (μX : Measure Ω₁) : ℝ :=
  scalarOverdispersion Var[Y; μY] Var[X; μX]

theorem scalarOverdispersionRV_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : Ω₂ → ℝ) (μY : Measure Ω₂) (X : Ω₁ → ℝ) (μX : Measure Ω₁) :
    scalarOverdispersionRV Y μY X μX = (Var[Y; μY] - Var[X; μX]) / Var[X; μX] :=
  (rfl)

theorem scalarOverdispersionRV_eq_scalarOverdispersion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : Ω₂ → ℝ) (μY : Measure Ω₂) (X : Ω₁ → ℝ) (μX : Measure Ω₁) :
    scalarOverdispersionRV Y μY X μX = scalarOverdispersion Var[Y; μY] Var[X; μX] :=
  (rfl)

@[simp]
theorem scalarOverdispersionRV_self {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μX : Measure Ω) :
    scalarOverdispersionRV X μX X μX = 0 := by
  simp [scalarOverdispersionRV_def]

/-- Scalar overdispersion depends only on the marginal probability laws of `Y` and `X`
(`initial_droplet/failures.tex:107`). -/
theorem scalarOverdispersionRV_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Y : Ω₂ → ℝ} {μY : Measure Ω₂} {X : Ω₁ → ℝ} {μX : Measure Ω₁} {P₂ P₁ : Measure ℝ}
    (hY : HasLaw Y P₂ μY) (hX : HasLaw X P₁ μX) :
    scalarOverdispersionRV Y μY X μX = scalarOverdispersionRV id P₂ id P₁ := by
  simp only [scalarOverdispersionRV_def, hY.variance_eq, hX.variance_eq]

/-- Constant vector overdispersion `c` of a random vector `Y` under `μY` with respect to `X` under
`μX`: every covariance entry (including diagonal variances `i = j`) satisfies
`cov[Y i, Y j; μY] = (1 + c) * cov[X i, X j; μX]` (`initial_droplet/failures.tex:98`,
`eq:vector_overdispersion`). -/
def HasConstVectorOverdispersion {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : ι → Ω₂ → ℝ) (μY : Measure Ω₂) (X : ι → Ω₁ → ℝ) (μX : Measure Ω₁) (c : ℝ) : Prop :=
  ∀ i j, cov[Y i, Y j; μY] = (1 + c) * cov[X i, X j; μX]

theorem hasConstVectorOverdispersion_def {ι Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : ι → Ω₂ → ℝ) (μY : Measure Ω₂) (X : ι → Ω₁ → ℝ) (μX : Measure Ω₁) (c : ℝ) :
    HasConstVectorOverdispersion Y μY X μX c ↔
      ∀ i j, cov[Y i, Y j; μY] = (1 + c) * cov[X i, X j; μX] :=
  (Iff.rfl)

/-- At any pair `(i, j)` with non-vanishing baseline covariance, constant vector overdispersion `c`
yields the exact ratio `(cov[Y i, Y j; μY] - cov[X i, X j; μX]) / cov[X i, X j; μX] = c`
(`initial_droplet/failures.tex:98`, `eq:vector_overdispersion`). -/
theorem HasConstVectorOverdispersion.div_eq {ι Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Y : ι → Ω₂ → ℝ} {μY : Measure Ω₂} {X : ι → Ω₁ → ℝ} {μX : Measure Ω₁} {c : ℝ}
    (h : HasConstVectorOverdispersion Y μY X μX c) {i j : ι} (hij : cov[X i, X j; μX] ≠ 0) :
    (cov[Y i, Y j; μY] - cov[X i, X j; μX]) / cov[X i, X j; μX] = c := by
  rw [h i j]; field_simp [hij]; ring

/-- When all baseline covariances are nonzero, `HasConstVectorOverdispersion` is equivalent to the
entrywise relative-covariance equation `(cov_Y - cov_X) / cov_X = c`
(`initial_droplet/failures.tex:98`, `eq:vector_overdispersion`). -/
theorem hasConstVectorOverdispersion_iff_div_eq {ι Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Y : ι → Ω₂ → ℝ} {μY : Measure Ω₂} {X : ι → Ω₁ → ℝ} {μX : Measure Ω₁} {c : ℝ}
    (hcov : ∀ i j, cov[X i, X j; μX] ≠ 0) :
    HasConstVectorOverdispersion Y μY X μX c ↔
      ∀ i j, (cov[Y i, Y j; μY] - cov[X i, X j; μX]) / cov[X i, X j; μX] = c := by
  refine ⟨fun h i j ↦ h.div_eq (hcov i j), fun h i j ↦ ?_⟩
  have hij := (div_eq_iff (hcov i j)).mp (h i j)
  linarith

/-- Diagonal specialization (`i = j`): constant vector overdispersion `c` implies marginal scalar
overdispersion `c` on any coordinate with nonzero baseline variance. -/
theorem HasConstVectorOverdispersion.scalarOverdispersionRV_eq {ι Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Y : ι → Ω₂ → ℝ} {μY : Measure Ω₂} {X : ι → Ω₁ → ℝ} {μX : Measure Ω₁} {c : ℝ}
    (h : HasConstVectorOverdispersion Y μY X μX c) {i : ι}
    (hYi : AEMeasurable (Y i) μY) (hXi : AEMeasurable (X i) μX) (hvar : Var[X i; μX] ≠ 0) :
    scalarOverdispersionRV (Y i) μY (X i) μX = c := by
  rw [scalarOverdispersionRV_def, ← covariance_self hYi, ← covariance_self hXi]
  exact h.div_eq (by rwa [covariance_self hXi])

end OverdispersionDefs

/-! ### Univariate Negative-Binomial Moments, Overdispersion, and Limit Helpers -/

section KrinsmanNB

private lemma krinsmanNB_prob_bounds {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    0 < r / (r + lam) ∧ r / (r + lam) ≤ 1 :=
  ⟨div_pos hr (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma variance_natCast_poisson (r : ℝ≥0) :
    Var[(Nat.cast : ℕ → ℝ); poissonMeasure r] = (r : ℝ) :=
  variance_natCast_poissonMeasure r

private lemma memLp_natCast_poisson (r : ℝ≥0) :
    MemLp (Nat.cast : ℕ → ℝ) 2 (poissonMeasure r) :=
  (MeasurableEmbedding.natCast (α := ℝ)).memLp_map_measure_iff.mp
    (memLp_id_map_cast_poissonMeasure r 2)

private lemma integral_sq_natCast_poisson (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + (r : ℝ) := by
  have h := integral_sq_map_cast_poissonMeasure r
  rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h

private lemma tendsto_inv_linear_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (a + x * b)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hb tendsto_id))

private lemma tendsto_eventually_add_div_linear {base num a b : ℝ} {F : ℝ → ℝ} (hb : 0 < b)
    (hF : ∀ x, 0 < x → F x = base + num / (a + x * b)) :
    Tendsto F atTop (𝓝 base) := by
  have hlim : Tendsto (fun x : ℝ ↦ base + num * (a + x * b)⁻¹) atTop (𝓝 base) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_linear_atTop hb))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [hF x hx, div_eq_mul_inv]

private lemma tendsto_eventually_div_linear {num a b : ℝ} {F : ℝ → ℝ} (hb : 0 < b)
    (hF : ∀ x, 0 < x → F x = num / (a + x * b)) :
    Tendsto F atTop (𝓝 0) :=
  tendsto_eventually_add_div_linear (base := 0) hb fun x hx ↦ by rw [zero_add, hF x hx]

/-- For positive shape `r > 0` and non-negative mean `lam ≥ 0`, `krinsmanNBMeasure r lam` is a
probability measure. -/
theorem isProbabilityMeasure_krinsmanNBMeasure {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (krinsmanNBMeasure r lam) := by
  rw [krinsmanNBMeasure_def]
  obtain ⟨hp, hp1⟩ := krinsmanNB_prob_bounds hr hlam
  exact isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1

/-- For positive shape `r > 0` and non-negative mean `lam ≥ 0`, the real count cast under
`krinsmanNBMeasure r lam` belongs to `L^q` for every `q : ℝ≥0`. -/
theorem memLp_natCast_krinsmanNBMeasure {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (q : ℝ≥0) :
    MemLp (Nat.cast : ℕ → ℝ) q (krinsmanNBMeasure r lam) := by
  have _ := hr
  have _ := hlam
  rw [krinsmanNBMeasure_def]
  exact (MeasurableEmbedding.natCast (α := ℝ)).memLp_map_measure_iff.mp
    (memLp_id_map_cast_negativeBinomialMeasure q)

/-- Mean `∫ n, (n : ℝ) ∂krinsmanNBMeasure r lam = lam` of the mean-shape negative-binomial law
(`initial_droplet/dens_het.tex:35`). -/
theorem integral_natCast_krinsmanNBMeasure {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    ∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure r lam = lam := by
  rw [krinsmanNBMeasure_def]
  obtain ⟨hp, hp1⟩ := krinsmanNB_prob_bounds hr hlam
  have hint := integral_id_map_cast_negativeBinomialMeasure hr.le hp hp1
  rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hint
  rw [hint]
  have hrl : r + lam ≠ 0 := by linarith
  field_simp [hr.ne', hrl]; ring

/-- Variance `Var[Nat.cast; krinsmanNBMeasure r lam] = lam * (1 + lam / r)` of the mean-shape
negative-binomial law (`initial_droplet/dens_het.tex:48`). -/
theorem variance_natCast_krinsmanNBMeasure {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    Var[(Nat.cast : ℕ → ℝ); krinsmanNBMeasure r lam] = lam * (1 + lam / r) := by
  rw [krinsmanNBMeasure_def]
  obtain ⟨hp, hp1⟩ := krinsmanNB_prob_bounds hr hlam
  have hvar := variance_id_map_cast_negativeBinomialMeasure hr.le hp hp1
  rw [variance_map (by fun_prop) Measurable.of_discrete.aemeasurable] at hvar
  simpa only [Function.id_comp] using hvar.trans <| by
    have hrl : r + lam ≠ 0 := by linarith
    field_simp [hr.ne', hrl]; ring

/-- Second raw moment `∫ n, (n : ℝ) ^ 2 ∂krinsmanNBMeasure r lam = lam * (1 + lam / r) + lam ^ 2`
of `krinsmanNBMeasure r lam`. -/
theorem integral_sq_natCast_krinsmanNBMeasure {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂krinsmanNBMeasure r lam = lam * (1 + lam / r) + lam ^ 2 := by
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  have hvar := variance_natCast_krinsmanNBMeasure hr hlam
  rw [variance_eq_sub (memLp_natCast_krinsmanNBMeasure hr hlam 2)] at hvar
  simp only [Pi.pow_apply, integral_natCast_krinsmanNBMeasure hr hlam] at hvar
  linarith

/-- Scalar overdispersion of `krinsmanNBMeasure (zetaD * S) lam` relative to `poissonMeasure` with
equal mean `lam > 0` equals `lam / (zetaD * S)` (`initial_droplet/dens_het.tex:48`,
`eq:NB_overdispersion`). -/
theorem scalarOverdispersionRV_krinsmanNB_poisson {zetaD lam S : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 < lam) (hS : 0 < S) :
    scalarOverdispersionRV (Nat.cast : ℕ → ℝ) (krinsmanNBMeasure (zetaD * S) lam)
      (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal lam)) = lam / (zetaD * S) := by
  rw [scalarOverdispersionRV_def, variance_natCast_krinsmanNBMeasure (mul_pos hzetaD hS) hlam.le,
    variance_natCast_poisson, Real.coe_toNNReal lam hlam.le]
  field_simp [hlam.ne', hzetaD.ne', hS.ne']; ring

/-- As `zetaD → ∞`, the scalar overdispersion of `krinsmanNBMeasure (zetaD * S) lam` relative to
`poissonMeasure` vanishes (`initial_droplet/dens_het.tex:41, 48`). -/
theorem tendsto_scalarOverdispersionRV_krinsmanNB_poisson_atTop {lam S : ℝ}
    (hlam : 0 < lam) (hS : 0 < S) :
    Tendsto (fun zetaD : ℝ ↦
      scalarOverdispersionRV (Nat.cast : ℕ → ℝ) (krinsmanNBMeasure (zetaD * S) lam)
        (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal lam)))
      atTop (𝓝 0) :=
  tendsto_eventually_div_linear (num := lam) (a := 0) hS fun zetaD hzetaD ↦ by
    rw [zero_add, scalarOverdispersionRV_krinsmanNB_poisson hzetaD hlam hS]

end KrinsmanNB

/-! ### Dirichlet-Multinomial Native Coordinate Moments and Vector Overdispersion -/

section MeasurableEval

private lemma measurable_eval_natCast {ι : Type*} (s : ι) :
    Measurable fun k : ι → ℕ ↦ (k s : ℝ) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_pi_apply s)

end MeasurableEval

section DirichletMultinomialRaw

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma integral_cast_apply_dirichletMultinomialMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (n : ℕ) (i : ι) :
    ∫ k : ι → ℕ, (k i : ℝ) ∂dirichletMultinomialMeasure n a = (n : ℝ) * (a i / ∑ l, a l) := by
  have hint : Integrable (fun z : EuclideanSpace ℝ ι ↦ z)
      ((dirichletMultinomialMeasure n a).map multinomialToEuclidean) :=
    integrable_map_multinomialToEuclidean_dirichletMultinomialMeasure _ n a
  have h := congrArg (fun z : EuclideanSpace ℝ ι ↦ z i)
    (integral_id_map_multinomialToEuclidean_dirichletMultinomialMeasure ha n)
  rw [eval_integral_piLp (fun j ↦ hint.eval_piLp j) i,
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)] at h
  simpa [multinomialToEuclidean_apply] using h

private lemma variance_cast_apply_dirichletMultinomialMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (n : ℕ) (i : ι) :
    Var[fun k : ι → ℕ ↦ (k i : ℝ); dirichletMultinomialMeasure n a] =
      (n : ℝ) * (a i / ∑ l, a l) * (1 - a i / ∑ l, a l) *
        ((∑ l, a l) + n) / ((∑ l, a l) + 1) := by
  have h := variance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure ha n i
  rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable] at h
  simpa only [Function.comp_def, multinomialToEuclidean_apply] using h

private lemma covariance_cast_apply_dirichletMultinomialMeasure_of_ne {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) {i j : ι} (hij : i ≠ j) :
    cov[fun k : ι → ℕ ↦ (k i : ℝ), fun k ↦ (k j : ℝ); dirichletMultinomialMeasure n a] =
      -(n : ℝ) * (a i / ∑ l, a l) * (a j / ∑ l, a l) *
        ((∑ l, a l) + n) / ((∑ l, a l) + 1) := by
  have h := covariance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure_of_ne ha n hij
  rw [covariance_map (by fun_prop) (by fun_prop)
    measurable_multinomialToEuclidean.aemeasurable] at h
  simpa only [Function.comp_def, multinomialToEuclidean_apply] using h

private lemma scaled_conc_pos {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC)
    (hf_pos : ∀ i, 0 < f i) (i : ι) :
    0 < zetaC * (Fintype.card ι : ℝ) * f i := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfi : 0 < f i := hf_pos i
  positivity

omit [Nonempty ι] in
private lemma scaled_conc_sum (zetaC : ℝ) {f : ι → ℝ} (hf_sum : ∑ i, f i = 1) :
    ∑ i, zetaC * (Fintype.card ι : ℝ) * f i = zetaC * (Fintype.card ι : ℝ) := by
  rw [← Finset.mul_sum, hf_sum, mul_one]

private lemma scaled_conc_div {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC)
    (hf_sum : ∑ i, f i = 1) (i : ι) :
    (zetaC * (Fintype.card ι : ℝ) * f i) / (∑ l, zetaC * (Fintype.card ι : ℝ) * f l) = f i := by
  have hS : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [scaled_conc_sum zetaC hf_sum]
  field_simp [hzetaC.ne', hS]

/-- Coordinate expectation `(n : ℝ) * f s` of `dirichletMultinomialMeasure` under the concentration
parameterization `s ↦ zetaC * S * f s` (`initial_droplet/comp_het.tex:19`). -/
theorem integral_eval_dirichletMultinomial_scaled {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (n : ℕ) (s : ι) :
    ∫ k : ι → ℕ, (k s : ℝ) ∂dirichletMultinomialMeasure n
        (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i) = (n : ℝ) * f s := by
  rw [integral_cast_apply_dirichletMultinomialMeasure (scaled_conc_pos hzetaC hf_pos) n s,
    scaled_conc_div hzetaC hf_sum]

/-- Coordinate variance of `dirichletMultinomialMeasure` under the concentration parameterization
`s ↦ zetaC * S * f s` (`initial_droplet/comp_het.tex:45`). -/
theorem variance_eval_dirichletMultinomial_scaled {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (n : ℕ) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); dirichletMultinomialMeasure n
        (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] =
      (n : ℝ) * f s * (1 - f s) *
        (zetaC * (Fintype.card ι : ℝ) + n) / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  rw [variance_cast_apply_dirichletMultinomialMeasure (scaled_conc_pos hzetaC hf_pos) n s,
    scaled_conc_div hzetaC hf_sum, scaled_conc_sum zetaC hf_sum, add_comm 1]

/-- Off-diagonal coordinate covariance of `dirichletMultinomialMeasure` under the concentration
parameterization `s ↦ zetaC * S * f s` (`initial_droplet/comp_het.tex:45`). -/
theorem covariance_eval_dirichletMultinomial_scaled_of_ne {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (n : ℕ)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); dirichletMultinomialMeasure n
        (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] =
      -(n : ℝ) * f s₁ * f s₂ *
        (zetaC * (Fintype.card ι : ℝ) + n) / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  rw [covariance_cast_apply_dirichletMultinomialMeasure_of_ne (scaled_conc_pos hzetaC hf_pos) n hs,
    scaled_conc_div hzetaC hf_sum, scaled_conc_div hzetaC hf_sum,
    scaled_conc_sum zetaC hf_sum, add_comm 1]

/-- Constant vector overdispersion `(n - 1) / (1 + zetaC * S)` of `dirichletMultinomialMeasure`
with concentration `zetaC * S * f` relative to `multinomialMeasure n f` across all strain pairs
(`initial_droplet/comp_het.tex:45`, `eq:DM_overdispersion`). -/
theorem hasConstVectorOverdispersion_dirichletMultinomial_multinomial {zetaC : ℝ}
    (hzetaC : 0 < zetaC) (n : ℕ) (f : StdSimplex ℝ≥0 ι) (hf : ∀ s, 0 < f.weights s) :
    HasConstVectorOverdispersion
      (fun s (k : ι → ℕ) ↦ (k s : ℝ))
      (dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ)))
      (fun s (k : ι → ℕ) ↦ (k s : ℝ)) (multinomialMeasure n f)
      (((n : ℝ) - 1) / (1 + zetaC * (Fintype.card ι : ℝ))) := by
  classical
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  have hden : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by
    have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  intro s₁ s₂
  by_cases h12 : s₁ = s₂
  · subst s₂
    rw [covariance_self (measurable_eval_natCast s₁).aemeasurable,
      variance_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s₁,
      covariance_cast_apply_multinomialMeasure n f s₁ s₁]
    simp only [ite_true]; field_simp [hden]; ring
  · rw [covariance_eval_dirichletMultinomial_scaled_of_ne hzetaC hf_pos hf_sum n h12,
      covariance_cast_apply_multinomialMeasure n f s₁ s₂]
    simp only [h12, ite_false]; field_simp [hden]; ring

/-- Marginal scalar overdispersion `(n - 1) / (1 + zetaC * S)` of coordinate `s` of
`dirichletMultinomialMeasure` relative to `multinomialMeasure n f` when `1 ≤ n` and
`0 < f.weights s < 1` (`initial_droplet/comp_het.tex:45`, `eq:DM_overdispersion`). -/
theorem scalarOverdispersionRV_dirichletMultinomial_multinomial {zetaC : ℝ} (hzetaC : 0 < zetaC)
    {n : ℕ} (hn : 1 ≤ n) (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i)
    {s : ι} (hfs1 : (f.weights s : ℝ) < 1) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
      (dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights i : ℝ)))
      (fun k : ι → ℕ ↦ (k s : ℝ)) (multinomialMeasure n f) =
      ((n : ℝ) - 1) / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  have hvar : Var[fun k : ι → ℕ ↦ (k s : ℝ); multinomialMeasure n f] ≠ 0 := by
    have h := variance_eval_map_multinomialToEuclidean_multinomialMeasure n f s
    rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable] at h
    simp only [Function.comp_def, multinomialToEuclidean_apply] at h
    rw [h]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hfs0 : (0 : ℝ) < f.weights s := NNReal.coe_pos.mpr (hf s)
    have h1 : 0 < 1 - (f.weights s : ℝ) := sub_pos.mpr hfs1
    positivity
  exact (hasConstVectorOverdispersion_dirichletMultinomial_multinomial hzetaC n f hf)
    |>.scalarOverdispersionRV_eq (measurable_eval_natCast s).aemeasurable
      (measurable_eval_natCast s).aemeasurable hvar

/-- Asymptotic equivalence of concentration `zetaC * S` and reciprocal overdispersion: their
product `(zetaC * S) * scalarOverdispersionRV ...` converges to `(n : ℝ) - 1` as `zetaC → ∞`
(`initial_droplet/comp_het.tex:52`). -/
theorem tendsto_mul_scalarOverdispersionRV_dirichletMultinomial_atTop {n : ℕ} (hn : 1 ≤ n)
    (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i) {s : ι} (hfs1 : (f.weights s : ℝ) < 1) :
    Tendsto (fun zetaC : ℝ ↦ (zetaC * (Fintype.card ι : ℝ)) *
      scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (multinomialMeasure n f))
      atTop (𝓝 ((n : ℝ) - 1)) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine tendsto_eventually_add_div_linear (num := -((n : ℝ) - 1)) (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [scalarOverdispersionRV_dirichletMultinomial_multinomial hzetaC hn f hf hfs1]
  have hden : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hden]; ring

end DirichletMultinomialRaw

section DirichletMultinomialNontrivial

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- With at least two strains (`[Nontrivial ι]`), `1 ≤ n`, and strictly positive weights `f`,
every Multinomial covariance entry is nonzero and the relative covariance difference of
`dirichletMultinomialMeasure` wrt `multinomialMeasure` equals `(n - 1) / (1 + zetaC * S)` for all
`(s₁, s₂)` (`initial_droplet/comp_het.tex:45`, `eq:DM_overdispersion`). -/
theorem div_covariance_dirichletMultinomial_multinomial {zetaC : ℝ} (hzetaC : 0 < zetaC)
    {n : ℕ} (hn : 1 ≤ n) (f : StdSimplex ℝ≥0 ι) (hf : ∀ s, 0 < f.weights s) (s₁ s₂ : ι) :
    (cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
        dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))] -
      cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); multinomialMeasure n f]) /
      cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); multinomialMeasure n f] =
      ((n : ℝ) - 1) / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  apply (hasConstVectorOverdispersion_dirichletMultinomial_multinomial hzetaC n f hf).div_eq
  classical
  rw [covariance_cast_apply_multinomialMeasure]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hs1 : (0 : ℝ) < f.weights s₁ := NNReal.coe_pos.mpr (hf s₁)
  have hs2 : (0 : ℝ) < f.weights s₂ := NNReal.coe_pos.mpr (hf s₂)
  by_cases h12 : s₁ = s₂
  · subst s₂
    obtain ⟨t, ht⟩ := exists_ne s₁
    have hsum : (f.weights s₁ : ℝ) + (f.weights t : ℝ) ≤ ∑ i, (f.weights i : ℝ) := by
      simpa [ht.symm] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({s₁, t} : Finset ι)) (fun i _ _ ↦ NNReal.coe_nonneg _)
    have htot : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
    have hlt1 : (f.weights s₁ : ℝ) < 1 := by linarith [NNReal.coe_pos.mpr (hf t)]
    have hfactor : (f.weights s₁ : ℝ) - (f.weights s₁ : ℝ) * (f.weights s₁ : ℝ) =
        (f.weights s₁ : ℝ) * (1 - (f.weights s₁ : ℝ)) := by ring
    simp only [ite_true, hfactor]
    have hsub : 0 < 1 - (f.weights s₁ : ℝ) := sub_pos.mpr hlt1
    positivity
  · simp only [h12, ite_false, zero_sub, mul_neg]
    exact neg_ne_zero.mpr (by positivity)

end DirichletMultinomialNontrivial

/-! ### Total Moments and Covariances of Hierarchical Count-Categorical Laws -/

section HierarchicalMultinomial

variable {ι : Type*} [Fintype ι]

/-- Hierarchical Multinomial mixture `hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)`
is a probability measure whenever `μ` is a probability measure. -/
theorem isProbabilityMeasure_hierarchical_multinomial {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (f : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (hierarchicalCountMeasure μ fun n ↦ multinomialMeasure n f) := by
  rw [hierarchicalCountMeasure_def]
  exact isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (.of_forall fun n ↦ isProbabilityMeasure_multinomialMeasure n f)

/-- Total expectation `𝔼[X_s] = f_s 𝔼[N]` of a hierarchical Multinomial mixture
(`initial_droplet/cumulants.tex:6`). -/
theorem integral_eval_hierarchical_multinomial {μ : Measure ℕ}
    (hμ : Integrable (Nat.cast : ℕ → ℝ) μ) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    ∫ k, (k s : ℝ) ∂hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f) =
      (f.weights s : ℝ) * ∫ n, (n : ℝ) ∂μ := by
  rw [hierarchicalCountMeasure_def]
  have hK : Measurable fun n : ℕ ↦ multinomialMeasure n f := measurable_of_countable _
  have hint : Integrable (fun k : ι → ℕ ↦ (k s : ℝ)) (μ.bind fun n ↦ multinomialMeasure n f) := by
    refine (Measure.integrable_bind_iff hK (measurable_eval_natCast s).aestronglyMeasurable).mpr
      ⟨.of_forall fun n ↦ integrable_multinomialMeasure _ n f, ?_⟩
    simp_rw [Real.norm_natCast, integral_cast_apply_multinomialMeasure]
    exact hμ.mul_const _
  rw [Measure.integral_bind hK.aemeasurable hint]
  simp_rw [integral_cast_apply_multinomialMeasure, mul_comm _ (f.weights s : ℝ)]
  exact integral_const_mul _ _

/-- Square-integrability of coordinate counts under a hierarchical Multinomial mixture with
square-integrable total count `μ`. -/
theorem memLp_eval_hierarchical_multinomial {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    MemLp (fun k : ι → ℕ ↦ (k s : ℝ)) 2
      (hierarchicalCountMeasure μ fun n ↦ multinomialMeasure n f) := by
  rw [hierarchicalCountMeasure_def]
  have hK : Measurable fun n : ℕ ↦ multinomialMeasure n f := measurable_of_countable _
  have hmem_n (n : ℕ) : MemLp (fun k : ι → ℕ ↦ (k s : ℝ)) 2 (multinomialMeasure n f) :=
    (memLp_two_iff_integrable_sq (measurable_eval_natCast s).aestronglyMeasurable).mpr
      (integrable_multinomialMeasure _ n f)
  refine (Measure.memLp_two_bind_iff hK (measurable_eval_natCast s).aestronglyMeasurable).mpr
    ⟨.of_forall hmem_n, ?_⟩
  have hsq (n : ℕ) : ∫ k, ‖(k s : ℝ)‖ ^ 2 ∂multinomialMeasure n f =
      (n : ℝ) * (f.weights s : ℝ) * (1 - (f.weights s : ℝ)) +
        ((n : ℝ) * (f.weights s : ℝ)) ^ 2 := by
    let _ := isProbabilityMeasure_multinomialMeasure n f
    have hv := variance_eval_map_multinomialToEuclidean_multinomialMeasure n f s
    rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable] at hv
    simp only [Function.comp_def, multinomialToEuclidean_apply] at hv
    rw [variance_eq_sub (hmem_n n), integral_cast_apply_multinomialMeasure] at hv
    simp only [Pi.pow_apply] at hv
    simp_rw [Real.norm_natCast]
    linarith
  simp_rw [hsq, mul_pow]
  exact ((hμ.integrable one_le_two).mul_const _ |>.mul_const _).add (hμ.integrable_sq.mul_const _)

/-- Law of total variance for a hierarchical Multinomial mixture:
`Var[X_s] = f_s ^ 2 * Var[N] + f_s * (1 - f_s) * 𝔼[N]` (`initial_droplet/cumulants.tex:16`,
`lem:HMult_variance`, `eq:HMult_variance`). -/
theorem variance_eval_hierarchical_multinomial {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ);
        hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)] =
      (f.weights s : ℝ) ^ 2 * Var[(Nat.cast : ℕ → ℝ); μ] +
        (f.weights s : ℝ) * (1 - (f.weights s : ℝ)) * ∫ n, (n : ℝ) ∂μ := by
  have hmem := memLp_eval_hierarchical_multinomial hμ f s
  rw [hierarchicalCountMeasure_def] at hmem ⊢
  have hK : Measurable fun n : ℕ ↦ multinomialMeasure n f := measurable_of_countable _
  rw [variance_bind hK (.of_forall fun n ↦ isProbabilityMeasure_multinomialMeasure n f) hmem]
  have hvar_n (n : ℕ) : Var[fun k : ι → ℕ ↦ (k s : ℝ); multinomialMeasure n f] =
      ((f.weights s : ℝ) * (1 - (f.weights s : ℝ))) * (n : ℝ) := by
    have hv := variance_eval_map_multinomialToEuclidean_multinomialMeasure n f s
    rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable] at hv
    simpa only [Function.comp_def, multinomialToEuclidean_apply] using hv.trans (by ring)
  simp_rw [hvar_n, integral_cast_apply_multinomialMeasure, integral_const_mul]
  change _ + Var[fun n : ℕ ↦ (Nat.cast n : ℝ) * (f.weights s : ℝ); μ] = _
  rw [variance_mul_const]
  ring

/-- Law of total covariance for distinct strains `s₁ ≠ s₂` of a hierarchical Multinomial mixture:
`cov[X_{s₁}, X_{s₂}] = f_{s₁} * f_{s₂} * (Var[N] - 𝔼[N])` (`initial_droplet/cumulants.tex:37`,
`lem:HMult_covariance`, `eq:HMult_covariance`). -/
theorem covariance_eval_hierarchical_multinomial_of_ne {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) (f : StdSimplex ℝ≥0 ι) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
        hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)] =
      (f.weights s₁ : ℝ) * (f.weights s₂ : ℝ) *
        (Var[(Nat.cast : ℕ → ℝ); μ] - ∫ n, (n : ℝ) ∂μ) := by
  have hm1 := memLp_eval_hierarchical_multinomial hμ f s₁
  have hm2 := memLp_eval_hierarchical_multinomial hμ f s₂
  rw [hierarchicalCountMeasure_def] at hm1 hm2 ⊢
  have hK : Measurable fun n : ℕ ↦ multinomialMeasure n f := measurable_of_countable _
  rw [covariance_bind hK (.of_forall fun n ↦ isProbabilityMeasure_multinomialMeasure n f) hm1 hm2]
  have hcov_n (n : ℕ) :
      cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); multinomialMeasure n f] =
        (-(f.weights s₁ : ℝ) * (f.weights s₂ : ℝ)) * (n : ℝ) := by
    classical
    rw [covariance_cast_apply_multinomialMeasure]
    simp only [hs, ite_false, zero_sub]; ring
  simp_rw [hcov_n, integral_cast_apply_multinomialMeasure, integral_const_mul]
  change _ + cov[fun n : ℕ ↦ (Nat.cast n : ℝ) * (f.weights s₁ : ℝ),
    fun n : ℕ ↦ (Nat.cast n : ℝ) * (f.weights s₂ : ℝ); μ] = _
  rw [covariance_mul_const_left, covariance_mul_const_right,
    covariance_self Measurable.of_discrete.aemeasurable]
  ring

end HierarchicalMultinomial

section HierarchicalDirichletMultinomial

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Hierarchical Dirichlet-Multinomial mixture is a probability measure when `μ` is a probability
measure, `0 < zetaC`, and all relative frequencies are strictly positive. -/
theorem isProbabilityMeasure_hierarchical_dirichletMultinomial {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) :
    IsProbabilityMeasure (hierarchicalCountMeasure μ fun n ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)) := by
  rw [hierarchicalCountMeasure_def]
  exact isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (.of_forall fun n ↦
      isProbabilityMeasure_dirichletMultinomialMeasure (scaled_conc_pos hzetaC hf_pos) n)

/-- Total expectation `𝔼[X_s] = f_s 𝔼[N]` of a hierarchical Dirichlet-Multinomial mixture
(`initial_droplet/cumulants.tex:6`). -/
theorem integral_eval_hierarchical_dirichletMultinomial {μ : Measure ℕ}
    (hμ : Integrable (Nat.cast : ℕ → ℝ) μ) {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    ∫ k, (k s : ℝ) ∂hierarchicalCountMeasure μ (fun n ↦
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)) =
      f s * ∫ n, (n : ℝ) ∂μ := by
  rw [hierarchicalCountMeasure_def]
  have hK : Measurable fun n : ℕ ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i) :=
    measurable_of_countable _
  have hint : Integrable (fun k : ι → ℕ ↦ (k s : ℝ)) (μ.bind fun n ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)) := by
    refine (Measure.integrable_bind_iff hK (measurable_eval_natCast s).aestronglyMeasurable).mpr
      ⟨.of_forall fun n ↦ integrable_dirichletMultinomialMeasure _ n _, ?_⟩
    simp_rw [Real.norm_natCast, integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum _ s]
    exact hμ.mul_const _
  rw [Measure.integral_bind hK.aemeasurable hint]
  simp_rw [integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum _ s, mul_comm _ (f s)]
  exact integral_const_mul _ _

/-- Square-integrability of coordinate counts under a hierarchical Dirichlet-Multinomial mixture
with square-integrable total count `μ`. -/
theorem memLp_eval_hierarchical_dirichletMultinomial {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    MemLp (fun k : ι → ℕ ↦ (k s : ℝ)) 2 (hierarchicalCountMeasure μ fun n ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)) := by
  rw [hierarchicalCountMeasure_def]
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i := scaled_conc_pos hzetaC hf_pos
  have hK : Measurable fun n : ℕ ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i) :=
    measurable_of_countable _
  have hmem_n (n : ℕ) : MemLp (fun k : ι → ℕ ↦ (k s : ℝ)) 2
      (dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)) :=
    (memLp_two_iff_integrable_sq (measurable_eval_natCast s).aestronglyMeasurable).mpr
      (integrable_dirichletMultinomialMeasure _ n _)
  refine (Measure.memLp_two_bind_iff hK (measurable_eval_natCast s).aestronglyMeasurable).mpr
    ⟨.of_forall hmem_n, ?_⟩
  let c : ℝ := f s * (1 - f s) / (1 + zetaC * (Fintype.card ι : ℝ))
  have hsq (n : ℕ) : ∫ k, ‖(k s : ℝ)‖ ^ 2 ∂dirichletMultinomialMeasure n
        (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i) =
      (c + f s ^ 2) * (n : ℝ) ^ 2 + (c * (zetaC * (Fintype.card ι : ℝ))) * (n : ℝ) := by
    let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
    have hv := variance_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s
    rw [variance_eq_sub (hmem_n n),
      integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s] at hv
    simp only [Pi.pow_apply] at hv
    simp_rw [Real.norm_natCast]
    have hval : (∫ x, (x s : ℝ) ^ 2 ∂dirichletMultinomialMeasure n
          (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)) =
        (n : ℝ) * f s * (1 - f s) * (zetaC * (Fintype.card ι : ℝ) + (n : ℝ)) /
          (1 + zetaC * (Fintype.card ι : ℝ)) + ((n : ℝ) * f s) ^ 2 := by linarith
    rw [hval]; dsimp only [c]; ring
  simp_rw [hsq]
  exact (hμ.integrable_sq.const_mul _).add ((hμ.integrable one_le_two).const_mul _)

/-- Law of total variance for a hierarchical Dirichlet-Multinomial mixture
(`initial_droplet/cumulants.tex:25`, `lem:HDirMult_variance`, `eq:HDirMult_variance`). -/
theorem variance_eval_hierarchical_dirichletMultinomial {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); hierarchicalCountMeasure μ (fun n ↦
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))] =
      (f s * (1 - f s) / (1 + zetaC * (Fintype.card ι : ℝ)) + f s ^ 2) *
          Var[(Nat.cast : ℕ → ℝ); μ] +
        (f s * (1 - f s) / (1 + zetaC * (Fintype.card ι : ℝ))) *
          (∫ n, (n : ℝ) ∂μ) * ((∫ n, (n : ℝ) ∂μ) + zetaC * (Fintype.card ι : ℝ)) := by
  have hmem := memLp_eval_hierarchical_dirichletMultinomial hμ hzetaC hf_pos hf_sum s
  rw [hierarchicalCountMeasure_def] at hmem ⊢
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i := scaled_conc_pos hzetaC hf_pos
  have hK : Measurable fun n : ℕ ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i) :=
    measurable_of_countable _
  rw [variance_bind hK (.of_forall fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
    hmem]
  let c : ℝ := f s * (1 - f s) / (1 + zetaC * (Fintype.card ι : ℝ))
  have hvar_n (n : ℕ) : Var[fun k : ι → ℕ ↦ (k s : ℝ);
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] =
      c * ((n : ℝ) ^ 2 + (zetaC * (Fintype.card ι : ℝ)) * (n : ℝ)) := by
    rw [variance_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s]; dsimp only [c]; ring
  simp_rw [hvar_n, integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum _ s]
  rw [integral_const_mul, integral_add hμ.integrable_sq ((hμ.integrable one_le_two).const_mul _),
    integral_const_mul]
  change _ + Var[fun n : ℕ ↦ (Nat.cast n : ℝ) * f s; μ] = _
  rw [variance_mul_const]
  have hvμ := variance_eq_sub hμ
  simp only [Pi.pow_apply] at hvμ
  have hsq : ∫ n : ℕ, (n : ℝ) ^ 2 ∂μ =
      Var[(Nat.cast : ℕ → ℝ); μ] + (∫ n : ℕ, (n : ℝ) ∂μ) ^ 2 := by linarith
  rw [hsq]; dsimp only [c]; ring

/-- Law of total covariance for distinct strains `s₁ ≠ s₂` of a hierarchical Dirichlet-Multinomial
mixture (`initial_droplet/cumulants.tex:46`, `lem:HDirMult_covariance`,
`eq:HDirMult_covariance`). -/
theorem covariance_eval_hierarchical_dirichletMultinomial_of_ne {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hierarchicalCountMeasure μ (fun n ↦
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))] =
      f s₁ * f s₂ * (Var[(Nat.cast : ℕ → ℝ); μ] -
        (zetaC * (Fintype.card ι : ℝ) * (∫ n, (n : ℝ) ∂μ) + ∫ n, (n : ℝ) ^ 2 ∂μ) /
          (1 + zetaC * (Fintype.card ι : ℝ))) := by
  have hm1 := memLp_eval_hierarchical_dirichletMultinomial hμ hzetaC hf_pos hf_sum s₁
  have hm2 := memLp_eval_hierarchical_dirichletMultinomial hμ hzetaC hf_pos hf_sum s₂
  rw [hierarchicalCountMeasure_def] at hm1 hm2 ⊢
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i := scaled_conc_pos hzetaC hf_pos
  have hK : Measurable fun n : ℕ ↦
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i) :=
    measurable_of_countable _
  rw [covariance_bind hK (.of_forall fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
    hm1 hm2]
  have hcov_n (n : ℕ) : cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
      dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] =
      -(f s₁ * f s₂ / (1 + zetaC * (Fintype.card ι : ℝ))) *
        ((zetaC * (Fintype.card ι : ℝ)) * (n : ℝ) + (n : ℝ) ^ 2) := by
    rw [covariance_eval_dirichletMultinomial_scaled_of_ne hzetaC hf_pos hf_sum n hs]; ring
  simp_rw [hcov_n, integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum _ s₁,
    integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum _ s₂]
  rw [integral_const_mul, integral_add ((hμ.integrable one_le_two).const_mul _) hμ.integrable_sq,
    integral_const_mul]
  change _ + cov[fun n : ℕ ↦ (Nat.cast n : ℝ) * f s₁, fun n : ℕ ↦ (Nat.cast n : ℝ) * f s₂; μ] = _
  rw [covariance_mul_const_left, covariance_mul_const_right,
    covariance_self Measurable.of_discrete.aemeasurable]
  ring

/-- As `zetaC → ∞`, the hierarchical Dirichlet-Multinomial marginal variance converges to the
hierarchical Multinomial marginal variance (`initial_droplet/cumulants.tex:30`). -/
theorem tendsto_variance_hierarchical_dirichletMultinomial_atTop {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zetaC : ℝ ↦
      Var[fun k : ι → ℕ ↦ (k s : ℝ); hierarchicalCountMeasure μ (fun n ↦
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights i : ℝ)))])
      atTop (𝓝 Var[fun k : ι → ℕ ↦ (k s : ℝ);
        hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  rw [variance_eval_hierarchical_multinomial hμ f s]
  refine tendsto_eventually_add_div_linear (num := (f.weights s : ℝ) * (1 - (f.weights s : ℝ)) *
      (Var[(Nat.cast : ℕ → ℝ); μ] + (∫ n, (n : ℝ) ∂μ) * ((∫ n, (n : ℝ) ∂μ) - 1))) (a := 1) hS
    fun zetaC hzetaC ↦ ?_
  rw [variance_eval_hierarchical_dirichletMultinomial hμ hzetaC hf_pos hf_sum s]
  have hden : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- As `zetaC → ∞`, the hierarchical Dirichlet-Multinomial off-diagonal covariance converges to the
hierarchical Multinomial off-diagonal covariance (`initial_droplet/cumulants.tex:51`). -/
theorem tendsto_covariance_hierarchical_dirichletMultinomial_atTop {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : MemLp (Nat.cast : ℕ → ℝ) 2 μ) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    Tendsto (fun zetaC : ℝ ↦
      cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hierarchicalCountMeasure μ (fun n ↦
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights i : ℝ)))])
      atTop (𝓝 cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
        hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  rw [covariance_eval_hierarchical_multinomial_of_ne hμ f hs]
  refine tendsto_eventually_add_div_linear (num := -((f.weights s₁ : ℝ) * (f.weights s₂ : ℝ) *
      ((∫ n, (n : ℝ) ^ 2 ∂μ) - ∫ n, (n : ℝ) ∂μ))) (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [covariance_eval_hierarchical_dirichletMultinomial_of_ne hμ hzetaC hf_pos hf_sum hs]
  have hden : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hden]; ring

end HierarchicalDirichletMultinomial

/-! ### Closed-Form Means, Variances, and Covariances of the Five Working Models -/

section WorkingMomentsDirMult

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `ghNBDMMeasure` is a probability measure for `zetaD > 0`, `zetaC > 0`, `lam ≥ 0`, and positive
frequencies `f`. -/
theorem isProbabilityMeasure_ghNBDMMeasure {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam) (hf_pos : ∀ i, 0 < f i) :
    IsProbabilityMeasure (ghNBDMMeasure zetaD zetaC lam f) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let _ := isProbabilityMeasure_krinsmanNBMeasure (mul_pos hzetaD hS) hlam
  rw [ghNBDMMeasure_def]
  exact isProbabilityMeasure_hierarchical_dirichletMultinomial hzetaC hf_pos

/-- Marginal expectation `f s * lam` under `ghNBDMMeasure`. -/
theorem integral_eval_ghNBDMMeasure {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    ∫ k, (k s : ℝ) ∂ghNBDMMeasure zetaD zetaC lam f = f s * lam := by
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD (Nat.cast_pos.mpr Fintype.card_pos)
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  rw [ghNBDMMeasure_def, integral_eval_hierarchical_dirichletMultinomial
    ((memLp_natCast_krinsmanNBMeasure hr hlam 2).integrable one_le_two) hzetaC hf_pos hf_sum s,
    integral_natCast_krinsmanNBMeasure hr hlam]

/-- Closed-form marginal variance of `ghNBDMMeasure`
(`initial_droplet/cumulants.tex:58`, `eq:GHNBDM_variance`). -/
theorem variance_eval_ghNBDMMeasure {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); ghNBDMMeasure zetaD zetaC lam f] =
      f s * lam +
        (f s * (1 + zetaD * (Fintype.card ι : ℝ)) +
          f s ^ 2 * (zetaC * (Fintype.card ι : ℝ) - zetaD * (Fintype.card ι : ℝ))) /
          ((1 + zetaC * (Fintype.card ι : ℝ)) * (zetaD * (Fintype.card ι : ℝ))) * lam ^ 2 := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD hS
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  rw [ghNBDMMeasure_def, variance_eval_hierarchical_dirichletMultinomial
    (memLp_natCast_krinsmanNBMeasure hr hlam 2) hzetaC hf_pos hf_sum s,
    variance_natCast_krinsmanNBMeasure hr hlam, integral_natCast_krinsmanNBMeasure hr hlam]
  field_simp [hr.ne', hc]; ring

/-- Closed-form off-diagonal covariance (`s₁ ≠ s₂`) of `ghNBDMMeasure`
(`initial_droplet/cumulants.tex:65`, `eq:GHNBDM_covariance`). -/
theorem covariance_eval_ghNBDMMeasure_of_ne {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); ghNBDMMeasure zetaD zetaC lam f] =
      f s₁ * f s₂ *
        ((zetaC * (Fintype.card ι : ℝ) - zetaD * (Fintype.card ι : ℝ)) /
          ((zetaD * (Fintype.card ι : ℝ)) * (1 + zetaC * (Fintype.card ι : ℝ)))) * lam ^ 2 := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD hS
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  rw [ghNBDMMeasure_def, covariance_eval_hierarchical_dirichletMultinomial_of_ne
    (memLp_natCast_krinsmanNBMeasure hr hlam 2) hzetaC hf_pos hf_sum hs,
    variance_natCast_krinsmanNBMeasure hr hlam, integral_natCast_krinsmanNBMeasure hr hlam,
    integral_sq_natCast_krinsmanNBMeasure hr hlam]
  field_simp [hr.ne', hc]; ring

/-- `hNBDMMeasure` (`zetaD = zetaC = zeta`) is a probability measure for `zeta > 0`, `lam ≥ 0`,
and positive frequencies `f`. -/
theorem isProbabilityMeasure_hNBDMMeasure {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ i, 0 < f i) :
    IsProbabilityMeasure (hNBDMMeasure zeta lam f) := by
  rw [hNBDMMeasure_def]; exact isProbabilityMeasure_ghNBDMMeasure hzeta hzeta hlam hf_pos

/-- Marginal expectation `f s * lam` under `hNBDMMeasure`. -/
theorem integral_eval_hNBDMMeasure {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    ∫ k, (k s : ℝ) ∂hNBDMMeasure zeta lam f = f s * lam := by
  rw [hNBDMMeasure_def]; exact integral_eval_ghNBDMMeasure hzeta hzeta hlam hf_pos hf_sum s

/-- Closed-form marginal variance `f s * lam + (f s / (zeta * S)) * lam ^ 2` of `hNBDMMeasure`
(`initial_droplet/cumulants.tex:88`, `eq:HNBDM_variance`). -/
theorem variance_eval_hNBDMMeasure {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); hNBDMMeasure zeta lam f] =
      f s * lam + f s / (zeta * (Fintype.card ι : ℝ)) * lam ^ 2 := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < zeta * (Fintype.card ι : ℝ) := mul_pos hzeta hS
  have hc : 1 + zeta * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [hNBDMMeasure_def, variance_eval_ghNBDMMeasure hzeta hzeta hlam hf_pos hf_sum s]
  field_simp [hr.ne', hc]; ring

/-- Off-diagonal covariance (`s₁ ≠ s₂`) of `hNBDMMeasure` vanishes identically
(`initial_droplet/cumulants.tex:93`, `eq:HNBDM_covariance`). -/
theorem covariance_eval_hNBDMMeasure_of_ne {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hNBDMMeasure zeta lam f] = 0 := by
  rw [hNBDMMeasure_def, covariance_eval_ghNBDMMeasure_of_ne hzeta hzeta hlam hf_pos hf_sum hs]; simp

/-- `hPoDMMeasure` is a probability measure for `zetaC > 0` and positive frequencies `f`. -/
theorem isProbabilityMeasure_hPoDMMeasure {zetaC : ℝ} (lam : ℝ≥0) {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) :
    IsProbabilityMeasure (hPoDMMeasure zetaC lam f) := by
  rw [hPoDMMeasure_def]; exact isProbabilityMeasure_hierarchical_dirichletMultinomial hzetaC hf_pos

/-- Marginal expectation `f s * lam` under `hPoDMMeasure`. -/
theorem integral_eval_hPoDMMeasure {zetaC : ℝ} (lam : ℝ≥0) {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    ∫ k, (k s : ℝ) ∂hPoDMMeasure zetaC lam f = f s * (lam : ℝ) := by
  rw [hPoDMMeasure_def, integral_eval_hierarchical_dirichletMultinomial
    ((memLp_natCast_poisson lam).integrable one_le_two) hzetaC hf_pos hf_sum s,
    integral_natCast_poissonMeasure]

/-- Closed-form marginal variance of `hPoDMMeasure`
(`initial_droplet/cumulants.tex:102`, `eq:HPoDM_variance`). -/
theorem variance_eval_hPoDMMeasure {zetaC : ℝ} (lam : ℝ≥0) {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoDMMeasure zetaC lam f] =
      f s * (lam : ℝ) +
        f s * (1 - f s) / (1 + zetaC * (Fintype.card ι : ℝ)) * (lam : ℝ) ^ 2 := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [hPoDMMeasure_def, variance_eval_hierarchical_dirichletMultinomial
    (memLp_natCast_poisson lam) hzetaC hf_pos hf_sum s,
    variance_natCast_poisson, integral_natCast_poissonMeasure]
  field_simp [hc]; ring

/-- Closed-form off-diagonal covariance (`s₁ ≠ s₂`) of `hPoDMMeasure`
(`initial_droplet/cumulants.tex:107`, `eq:HPoDM_covariance`). -/
theorem covariance_eval_hPoDMMeasure_of_ne {zetaC : ℝ} (lam : ℝ≥0) {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hPoDMMeasure zetaC lam f] =
      -(f s₁ * f s₂ / (1 + zetaC * (Fintype.card ι : ℝ))) * (lam : ℝ) ^ 2 := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [hPoDMMeasure_def, covariance_eval_hierarchical_dirichletMultinomial_of_ne
    (memLp_natCast_poisson lam) hzetaC hf_pos hf_sum hs,
    variance_natCast_poisson, integral_natCast_poissonMeasure, integral_sq_natCast_poisson]
  field_simp [hc]; ring

end WorkingMomentsDirMult

section WorkingMomentsMultinomial

variable {ι : Type*} [Fintype ι]

/-- `hPoMuMeasure` is a probability measure for every rate `lam : ℝ≥0` and simplex vector `f`. -/
theorem isProbabilityMeasure_hPoMuMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (hPoMuMeasure lam f) := by
  rw [hPoMuMeasure_def]; exact isProbabilityMeasure_hierarchical_multinomial f

/-- Marginal expectation `f_s * lam` under `hPoMuMeasure`. -/
theorem integral_eval_hPoMuMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    ∫ k, (k s : ℝ) ∂hPoMuMeasure lam f = (f.weights s : ℝ) * (lam : ℝ) := by
  rw [hPoMuMeasure_def, integral_eval_hierarchical_multinomial
    ((memLp_natCast_poisson lam).integrable one_le_two) f s, integral_natCast_poissonMeasure]

/-- Closed-form marginal variance `f_s * lam` of `hPoMuMeasure`
(`initial_droplet/cumulants.tex:74`, `eq:HPoMu_variance`). -/
theorem variance_eval_hPoMuMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoMuMeasure lam f] = (f.weights s : ℝ) * (lam : ℝ) := by
  rw [hPoMuMeasure_def, variance_eval_hierarchical_multinomial (memLp_natCast_poisson lam) f s,
    variance_natCast_poisson, integral_natCast_poissonMeasure]
  ring

/-- Off-diagonal covariance (`s₁ ≠ s₂`) of `hPoMuMeasure` vanishes identically
(`initial_droplet/cumulants.tex:79`, `eq:HPoMu_covariance`). -/
theorem covariance_eval_hPoMuMeasure_of_ne (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hPoMuMeasure lam f] = 0 := by
  rw [hPoMuMeasure_def,
    covariance_eval_hierarchical_multinomial_of_ne (memLp_natCast_poisson lam) f hs,
    variance_natCast_poisson, integral_natCast_poissonMeasure]
  ring

/-- `hNBMuMeasure` is a probability measure for `zetaD > 0` and `lam ≥ 0`. -/
theorem isProbabilityMeasure_hNBMuMeasure {zetaD lam : ℝ} (hzetaD : 0 < zetaD) (hlam : 0 ≤ lam)
    (f : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (hNBMuMeasure zetaD lam f) := by
  have : Nonempty ι := f.nonempty
  let _ := isProbabilityMeasure_krinsmanNBMeasure
    (mul_pos hzetaD (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))) hlam
  rw [hNBMuMeasure_def]; exact isProbabilityMeasure_hierarchical_multinomial f

/-- Marginal expectation `f_s * lam` under `hNBMuMeasure`. -/
theorem integral_eval_hNBMuMeasure {zetaD lam : ℝ} (hzetaD : 0 < zetaD) (hlam : 0 ≤ lam)
    (f : StdSimplex ℝ≥0 ι) (s : ι) :
    ∫ k, (k s : ℝ) ∂hNBMuMeasure zetaD lam f = (f.weights s : ℝ) * lam := by
  have : Nonempty ι := f.nonempty
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD (Nat.cast_pos.mpr Fintype.card_pos)
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  rw [hNBMuMeasure_def, integral_eval_hierarchical_multinomial
    ((memLp_natCast_krinsmanNBMeasure hr hlam 2).integrable one_le_two) f s,
    integral_natCast_krinsmanNBMeasure hr hlam]

/-- Closed-form marginal variance `f_s * lam + (f_s ^ 2 / (zetaD * S)) * lam ^ 2` of `hNBMuMeasure`
(`initial_droplet/cumulants.tex:117`, `eq:HNBMu_variance`). -/
theorem variance_eval_hNBMuMeasure {zetaD lam : ℝ} (hzetaD : 0 < zetaD) (hlam : 0 ≤ lam)
    (f : StdSimplex ℝ≥0 ι) (s : ι) :
    Var[fun k : ι → ℕ ↦ (k s : ℝ); hNBMuMeasure zetaD lam f] =
      (f.weights s : ℝ) * lam +
        (f.weights s : ℝ) ^ 2 / (zetaD * (Fintype.card ι : ℝ)) * lam ^ 2 := by
  have : Nonempty ι := f.nonempty
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD (Nat.cast_pos.mpr Fintype.card_pos)
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  rw [hNBMuMeasure_def, variance_eval_hierarchical_multinomial
    (memLp_natCast_krinsmanNBMeasure hr hlam 2) f s,
    variance_natCast_krinsmanNBMeasure hr hlam, integral_natCast_krinsmanNBMeasure hr hlam]
  field_simp [hr.ne']; ring

/-- Closed-form off-diagonal covariance (`s₁ ≠ s₂`) of `hNBMuMeasure`
(`initial_droplet/cumulants.tex:124`, `eq:HNBMu_covariance`). -/
theorem covariance_eval_hNBMuMeasure_of_ne {zetaD lam : ℝ} (hzetaD : 0 < zetaD) (hlam : 0 ≤ lam)
    (f : StdSimplex ℝ≥0 ι) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hNBMuMeasure zetaD lam f] =
      (f.weights s₁ : ℝ) * (f.weights s₂ : ℝ) / (zetaD * (Fintype.card ι : ℝ)) * lam ^ 2 := by
  have : Nonempty ι := f.nonempty
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD (Nat.cast_pos.mpr Fintype.card_pos)
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam
  rw [hNBMuMeasure_def, covariance_eval_hierarchical_multinomial_of_ne
    (memLp_natCast_krinsmanNBMeasure hr hlam 2) f hs,
    variance_natCast_krinsmanNBMeasure hr hlam, integral_natCast_krinsmanNBMeasure hr hlam]
  field_simp [hr.ne']; ring

end WorkingMomentsMultinomial

/-! ### Marginal Scalar Overdispersions and Concentration Limits -/

section MarginalOverdispersionsDirMult

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Marginal scalar overdispersion of `ghNBDMMeasure` relative to `Pois(f_s * lam)`
(`initial_droplet/ghnbdm.tex:66`, `eq:GHNBDM_overdispersion`). -/
theorem scalarOverdispersionRV_eval_ghNBDM_poisson {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 < lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) (ghNBDMMeasure zetaD zetaC lam f)
      (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal (f s * lam))) =
      ((1 + zetaD * (Fintype.card ι : ℝ)) +
          f s * (zetaC * (Fintype.card ι : ℝ) - zetaD * (Fintype.card ι : ℝ))) /
        ((1 + zetaC * (Fintype.card ι : ℝ)) * (zetaD * (Fintype.card ι : ℝ))) * lam := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : (zetaD * (Fintype.card ι : ℝ)) ≠ 0 := (mul_pos hzetaD hS).ne'
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hfs : 0 < f s := hf_pos s
  rw [scalarOverdispersionRV_def, variance_eval_ghNBDMMeasure hzetaD hzetaC hlam.le hf_pos hf_sum s,
    variance_natCast_poisson, Real.coe_toNNReal _ (mul_nonneg hfs.le hlam.le)]
  field_simp [hr, hc, hfs.ne', hlam.ne']; ring

/-- Strain-independent marginal scalar overdispersion `lam / (zeta * S)` of `hNBDMMeasure` relative
to `Pois(f_s * lam)` (`initial_droplet/ghnbdm.tex:82`, `eq:HNBDM_overdispersion`). -/
theorem scalarOverdispersionRV_eval_hNBDM_poisson {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 < lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) (hNBDMMeasure zeta lam f)
      (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal (f s * lam))) =
      lam / (zeta * (Fintype.card ι : ℝ)) := by
  have hr : zeta * (Fintype.card ι : ℝ) ≠ 0 :=
    (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hfs : 0 < f s := hf_pos s
  rw [scalarOverdispersionRV_def, variance_eval_hNBDMMeasure hzeta hlam.le hf_pos hf_sum s,
    variance_natCast_poisson, Real.coe_toNNReal _ (mul_nonneg hfs.le hlam.le)]
  field_simp [hr, hfs.ne', hlam.ne']; ring

/-- Marginal scalar overdispersion `(1 - f_s) / (1 + zetaC * S) * lam` of `hPoDMMeasure` relative
to `Pois(f_s * lam)` (`initial_droplet/ghnbdm.tex:94`, `eq:HPoDM_overdispersion`). -/
theorem scalarOverdispersionRV_eval_hPoDM_poisson {zetaC : ℝ} {lam : ℝ≥0} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hlam : 0 < lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoDMMeasure zetaC lam f)
      (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal (f s * (lam : ℝ)))) =
      (1 - f s) / (1 + zetaC * (Fintype.card ι : ℝ)) * (lam : ℝ) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hfs : 0 < f s := hf_pos s
  have hlamR : (lam : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hlam).ne'
  rw [scalarOverdispersionRV_def, variance_eval_hPoDMMeasure lam hzetaC hf_pos hf_sum s,
    variance_natCast_poisson, Real.coe_toNNReal _ (mul_nonneg hfs.le lam.coe_nonneg)]
  field_simp [hc, hfs.ne', hlamR]; ring

end MarginalOverdispersionsDirMult

section MarginalOverdispersionsMultinomial

variable {ι : Type*} [Fintype ι]

/-- Marginal scalar overdispersion `(f_s * lam) / (zetaD * S)` of `hNBMuMeasure` relative to
`Pois(f_s * lam)` (`initial_droplet/ghnbdm.tex:104`, `eq:HNBMu_overdispersion`). -/
theorem scalarOverdispersionRV_eval_hNBMu_poisson {zetaD lam : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 < lam) (f : StdSimplex ℝ≥0 ι) {s : ι} (hfs : 0 < f.weights s) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) (hNBMuMeasure zetaD lam f)
      (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal ((f.weights s : ℝ) * lam))) =
      ((f.weights s : ℝ) * lam) / (zetaD * (Fintype.card ι : ℝ)) := by
  have : Nonempty ι := f.nonempty
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 :=
    (mul_pos hzetaD (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hfsR : (0 : ℝ) < f.weights s := NNReal.coe_pos.mpr hfs
  rw [scalarOverdispersionRV_def, variance_eval_hNBMuMeasure hzetaD hlam.le f s,
    variance_natCast_poisson, Real.coe_toNNReal _ (mul_nonneg hfsR.le hlam.le)]
  field_simp [hr, hfsR.ne', hlam.ne']; ring

/-- Marginal scalar overdispersion of `hPoMuMeasure` relative to `Pois(f_s * lam)` vanishes
identically (`initial_droplet/ghnbdm.tex:75`). -/
theorem scalarOverdispersionRV_eval_hPoMu_poisson (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f)
      (Nat.cast : ℕ → ℝ) (poissonMeasure (f.weights s * lam)) = 0 := by
  rw [scalarOverdispersionRV_def, variance_eval_hPoMuMeasure, variance_natCast_poisson]
  simp

/-- Marginal scalar overdispersion of any count-vector measure `P` relative to the `s`-th marginal
of `hPoMuMeasure lam f` coincides with its scalar overdispersion relative to
`poissonMeasure (f.weights s * lam)` (`initial_droplet/ghnbdm.tex:64–87`). -/
theorem scalarOverdispersionRV_eval_hPoMu_eq_poisson (P : Measure (ι → ℕ)) (lam : ℝ≥0)
    (f : StdSimplex ℝ≥0 ι) (s : ι) :
    scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) P
      (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f) =
      scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ)) P
        (Nat.cast : ℕ → ℝ) (poissonMeasure (f.weights s * lam)) := by
  rw [scalarOverdispersionRV_def, scalarOverdispersionRV_def, variance_eval_hPoMuMeasure,
    variance_natCast_poisson, NNReal.coe_mul]

end MarginalOverdispersionsMultinomial

section ConcentrationLimits

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma toNNReal_mul_coe (a b : ℝ≥0) : Real.toNNReal ((a : ℝ) * (b : ℝ)) = a * b := by
  ext; exact Real.coe_toNNReal _ (mul_nonneg a.coe_nonneg b.coe_nonneg)

/-- As `zetaD → ∞`, the marginal variance of `ghNBDMMeasure` converges to the marginal variance of
`hPoDMMeasure` (`initial_droplet/cumulants.tex:60`). -/
theorem tendsto_variance_eval_ghNBDM_zetaD_atTop {zetaC : ℝ} (lam : ℝ≥0) {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) :
    Tendsto (fun zetaD : ℝ ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); ghNBDMMeasure zetaD zetaC lam f])
      atTop (𝓝 Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoDMMeasure zetaC lam f]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [variance_eval_hPoDMMeasure lam hzetaC hf_pos hf_sum s]
  refine tendsto_eventually_add_div_linear (num := (f s * (1 + f s * zetaC * (Fintype.card ι : ℝ)) /
      (1 + zetaC * (Fintype.card ι : ℝ))) * (lam : ℝ) ^ 2) (a := 0) hS fun zetaD hzetaD ↦ ?_
  rw [variance_eval_ghNBDMMeasure hzetaD hzetaC lam.coe_nonneg hf_pos hf_sum s, zero_add]
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hzetaD hS).ne'
  field_simp [hc, hr]; ring

/-- As `zetaC → ∞`, the marginal variance of `ghNBDMMeasure` converges to the marginal variance of
`hNBMuMeasure` (`initial_droplet/cumulants.tex:60`). -/
theorem tendsto_variance_eval_ghNBDM_zetaC_atTop {zetaD lam : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 ≤ lam) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zetaC : ℝ ↦
      Var[fun k : ι → ℕ ↦ (k s : ℝ); ghNBDMMeasure zetaD zetaC lam (fun i ↦ (f.weights i : ℝ))])
      atTop (𝓝 Var[fun k : ι → ℕ ↦ (k s : ℝ); hNBMuMeasure zetaD lam f]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hzetaD hS).ne'
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  rw [variance_eval_hNBMuMeasure hzetaD hlam f s]
  refine tendsto_eventually_add_div_linear
    (num := ((f.weights s : ℝ) * (1 - (f.weights s : ℝ)) *
      (1 + zetaD * (Fintype.card ι : ℝ)) / (zetaD * (Fintype.card ι : ℝ))) * lam ^ 2)
    (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [variance_eval_ghNBDMMeasure hzetaD hzetaC hlam hf_pos hf_sum s]
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hc, hr]; ring

/-- As `zetaD → ∞`, the off-diagonal covariance of `ghNBDMMeasure` converges to the off-diagonal
covariance of `hPoDMMeasure` (`initial_droplet/cumulants.tex:67`). -/
theorem tendsto_covariance_eval_ghNBDM_zetaD_atTop {zetaC : ℝ} (lam : ℝ≥0) {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    Tendsto (fun zetaD : ℝ ↦
      cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); ghNBDMMeasure zetaD zetaC lam f])
      atTop (𝓝 cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hPoDMMeasure zetaC lam f]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [covariance_eval_hPoDMMeasure_of_ne lam hzetaC hf_pos hf_sum hs]
  refine tendsto_eventually_add_div_linear
    (num := (f s₁ * f s₂ * zetaC * (Fintype.card ι : ℝ) /
      (1 + zetaC * (Fintype.card ι : ℝ))) * (lam : ℝ) ^ 2)
    (a := 0) hS fun zetaD hzetaD ↦ ?_
  rw [covariance_eval_ghNBDMMeasure_of_ne hzetaD hzetaC lam.coe_nonneg hf_pos hf_sum hs, zero_add]
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hzetaD hS).ne'
  field_simp [hc, hr]; ring

/-- As `zetaC → ∞`, the off-diagonal covariance of `ghNBDMMeasure` converges to the off-diagonal
covariance of `hNBMuMeasure` (`initial_droplet/cumulants.tex:67`). -/
theorem tendsto_covariance_eval_ghNBDM_zetaC_atTop {zetaD lam : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 ≤ lam) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    Tendsto (fun zetaC : ℝ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
      ghNBDMMeasure zetaD zetaC lam (fun i ↦ (f.weights i : ℝ))])
      atTop (𝓝 cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hNBMuMeasure zetaD lam f]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hzetaD hS).ne'
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  rw [covariance_eval_hNBMuMeasure_of_ne hzetaD hlam f hs]
  refine tendsto_eventually_add_div_linear
    (num := -((f.weights s₁ : ℝ) * (f.weights s₂ : ℝ) *
      (1 + zetaD * (Fintype.card ι : ℝ)) / (zetaD * (Fintype.card ι : ℝ)) * lam ^ 2))
    (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [covariance_eval_ghNBDMMeasure_of_ne hzetaD hzetaC hlam hf_pos hf_sum hs]
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hc, hr]; ring

/-- As `zeta → ∞`, the marginal variance of `hNBDMMeasure` converges to the marginal variance of
`hPoMuMeasure` (`initial_droplet/cumulants.tex:95`). -/
theorem tendsto_variance_eval_hNBDM_atTop (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zeta : ℝ ↦
      Var[fun k : ι → ℕ ↦ (k s : ℝ); hNBDMMeasure zeta lam (fun i ↦ (f.weights i : ℝ))])
      atTop (𝓝 Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoMuMeasure lam f]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  rw [variance_eval_hPoMuMeasure]
  refine tendsto_eventually_add_div_linear
    (num := (f.weights s : ℝ) * (lam : ℝ) ^ 2) (a := 0) hS fun zeta hzeta ↦ ?_
  rw [variance_eval_hNBDMMeasure hzeta lam.coe_nonneg hf_pos hf_sum s, zero_add]; ring

/-- As `zetaC → ∞`, the marginal variance of `hPoDMMeasure` converges to the marginal variance of
`hPoMuMeasure` (`initial_droplet/cumulants.tex:109`). -/
theorem tendsto_variance_eval_hPoDM_atTop (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zetaC : ℝ ↦
      Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoDMMeasure zetaC lam (fun i ↦ (f.weights i : ℝ))])
      atTop (𝓝 Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoMuMeasure lam f]) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  rw [variance_eval_hPoMuMeasure]
  refine tendsto_eventually_add_div_linear
    (num := (f.weights s : ℝ) * (1 - (f.weights s : ℝ)) * (lam : ℝ) ^ 2)
    (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [variance_eval_hPoDMMeasure lam hzetaC hf_pos hf_sum s]; ring

/-- As `zetaC → ∞`, the off-diagonal covariance of `hPoDMMeasure` converges to `0`
(`initial_droplet/cumulants.tex:109`). -/
theorem tendsto_covariance_eval_hPoDM_atTop (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    (hf : ∀ i, 0 < f.weights i) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    Tendsto (fun zetaC : ℝ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
      hPoDMMeasure zetaC lam (fun i ↦ (f.weights i : ℝ))]) atTop (𝓝 0) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  refine tendsto_eventually_div_linear
    (num := -((f.weights s₁ : ℝ) * (f.weights s₂ : ℝ) * (lam : ℝ) ^ 2))
    (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [covariance_eval_hPoDMMeasure_of_ne lam hzetaC hf_pos hf_sum hs]; ring

/-- As `zetaD → ∞`, the marginal overdispersion of `ghNBDMMeasure` converges to the marginal
overdispersion of `hPoDMMeasure` (`initial_droplet/ghnbdm.tex:72`). -/
theorem tendsto_overdispersion_ghNBDM_zetaD_atTop {zetaC : ℝ} {lam : ℝ≥0}
    (hzetaC : 0 < zetaC) (hlam : 0 < lam)
    (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zetaD : ℝ ↦ scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (ghNBDMMeasure zetaD zetaC lam (fun i ↦ (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f))
      atTop (𝓝 (scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (hPoDMMeasure zetaC lam (fun i ↦ (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f))) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  have hlamR : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_hPoDM_poisson hzetaC hlam hf_pos hf_sum s]
  refine tendsto_eventually_add_div_linear
    (num := ((1 + (f.weights s : ℝ) * zetaC * (Fintype.card ι : ℝ)) /
      (1 + zetaC * (Fintype.card ι : ℝ))) * (lam : ℝ)) (a := 0) hS fun zetaD hzetaD ↦ ?_
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_ghNBDM_poisson hzetaD hzetaC hlamR hf_pos hf_sum s, zero_add]
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hzetaD hS).ne'
  field_simp [hc, hr]; ring

/-- As `zetaC → ∞`, the marginal overdispersion of `ghNBDMMeasure` converges to the marginal
overdispersion of `hNBMuMeasure` (`initial_droplet/ghnbdm.tex:73`). -/
theorem tendsto_overdispersion_ghNBDM_zetaC_atTop {zetaD : ℝ} {lam : ℝ≥0}
    (hzetaD : 0 < zetaD) (hlam : 0 < lam)
    (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zetaC : ℝ ↦ scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (ghNBDMMeasure zetaD zetaC lam (fun i ↦ (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f))
      atTop (𝓝 (scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (hNBMuMeasure zetaD lam f) (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f))) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : zetaD * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hzetaD hS).ne'
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  have hlamR : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_hNBMu_poisson hzetaD hlamR f (hf s)]
  refine tendsto_eventually_add_div_linear
    (num := ((1 - (f.weights s : ℝ)) * (1 + zetaD * (Fintype.card ι : ℝ)) /
      (zetaD * (Fintype.card ι : ℝ))) * (lam : ℝ)) (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_ghNBDM_poisson hzetaD hzetaC hlamR hf_pos hf_sum s]
  have hc : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hc, hr]; ring

/-- Jointly as `(zetaD, zetaC) → ∞ × ∞`, the marginal overdispersion of `ghNBDMMeasure` relative to
`hPoMuMeasure` converges to `0` (`initial_droplet/ghnbdm.tex:74`). -/
theorem tendsto_overdispersion_ghNBDM_prod_atTop {lam : ℝ≥0} (hlam : 0 < lam)
    (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun q : ℝ × ℝ ↦ scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (ghNBDMMeasure q.1 q.2 lam (fun i ↦ (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  have hlamR : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  let p := (f.weights s : ℝ)
  have hD : Tendsto (fun q : ℝ × ℝ ↦ (0 + q.1 * (Fintype.card ι : ℝ))⁻¹)
      (atTop ×ˢ atTop) (𝓝 0) := (tendsto_inv_linear_atTop hS).comp tendsto_fst
  have hC : Tendsto (fun q : ℝ × ℝ ↦ (1 + q.2 * (Fintype.card ι : ℝ))⁻¹)
      (atTop ×ˢ atTop) (𝓝 0) := (tendsto_inv_linear_atTop hS).comp tendsto_snd
  have hlim : Tendsto (fun q : ℝ × ℝ ↦ ((1 - p) * (1 + q.2 * (Fintype.card ι : ℝ))⁻¹ +
      (1 - p) * ((1 + q.2 * (Fintype.card ι : ℝ))⁻¹ * (0 + q.1 * (Fintype.card ι : ℝ))⁻¹) +
      p * (0 + q.1 * (Fintype.card ι : ℝ))⁻¹) * (lam : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul] using
      (((tendsto_const_nhds.mul hC).add (tendsto_const_nhds.mul (hC.mul hD))).add
        (tendsto_const_nhds.mul hD)).mul tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [(eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)] with q ⟨hq1, hq2⟩
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_ghNBDM_poisson hq1 hq2 hlamR hf_pos hf_sum s]
  have hr : q.1 * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hq1 hS).ne'
  have hc : 1 + q.2 * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [zero_add]; dsimp only [p]; field_simp [hc, hr]; ring

/-- As `zeta → ∞`, the marginal overdispersion of `hNBDMMeasure` relative to `hPoMuMeasure`
converges to `0` (`initial_droplet/ghnbdm.tex:87`). -/
theorem tendsto_overdispersion_hNBDM_atTop {lam : ℝ≥0} (hlam : 0 < lam)
    (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zeta : ℝ ↦ scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (hNBDMMeasure zeta lam (fun i ↦ (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f)) atTop (𝓝 0) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  have hlamR : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  refine tendsto_eventually_div_linear (num := (lam : ℝ)) (a := 0) hS fun zeta hzeta ↦ ?_
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_hNBDM_poisson hzeta hlamR hf_pos hf_sum s, zero_add]

/-- As `zetaC → ∞`, the marginal overdispersion of `hPoDMMeasure` relative to `hPoMuMeasure`
converges to `0` (`initial_droplet/ghnbdm.tex:97`). -/
theorem tendsto_overdispersion_hPoDM_atTop {lam : ℝ≥0} (hlam : 0 < lam)
    (f : StdSimplex ℝ≥0 ι) (hf : ∀ i, 0 < f.weights i) (s : ι) :
    Tendsto (fun zetaC : ℝ ↦ scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (hPoDMMeasure zetaC lam (fun i ↦ (f.weights i : ℝ)))
        (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f)) atTop (𝓝 0) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ i, 0 < (f.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hf i)
  have hf_sum : ∑ i, (f.weights i : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  refine tendsto_eventually_div_linear
    (num := (1 - (f.weights s : ℝ)) * (lam : ℝ)) (a := 1) hS fun zetaC hzetaC ↦ ?_
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← toNNReal_mul_coe,
    scalarOverdispersionRV_eval_hPoDM_poisson hzetaC hlam hf_pos hf_sum s]; ring

end ConcentrationLimits

section ConcentrationLimitsMultinomial

variable {ι : Type*} [Fintype ι]

/-- As `zetaD → ∞`, the marginal variance of `hNBMuMeasure` converges to the marginal variance of
`hPoMuMeasure` (`initial_droplet/cumulants.tex:119`). -/
theorem tendsto_variance_eval_hNBMu_atTop (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s : ι) :
    Tendsto (fun zetaD : ℝ ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); hNBMuMeasure zetaD lam f])
      atTop (𝓝 Var[fun k : ι → ℕ ↦ (k s : ℝ); hPoMuMeasure lam f]) := by
  have : Nonempty ι := f.nonempty
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [variance_eval_hPoMuMeasure]
  refine tendsto_eventually_add_div_linear
    (num := (f.weights s : ℝ) ^ 2 * (lam : ℝ) ^ 2) (a := 0) hS fun zetaD hzetaD ↦ ?_
  rw [variance_eval_hNBMuMeasure hzetaD lam.coe_nonneg f s, zero_add]; ring

/-- As `zetaD → ∞`, the off-diagonal covariance of `hNBMuMeasure` converges to `0`
(`initial_droplet/cumulants.tex:126`). -/
theorem tendsto_covariance_eval_hNBMu_atTop (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    Tendsto (fun zetaD : ℝ ↦
      cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); hNBMuMeasure zetaD lam f])
      atTop (𝓝 0) := by
  have : Nonempty ι := f.nonempty
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine tendsto_eventually_div_linear
    (num := (f.weights s₁ : ℝ) * (f.weights s₂ : ℝ) * (lam : ℝ) ^ 2)
    (a := 0) hS fun zetaD hzetaD ↦ ?_
  rw [covariance_eval_hNBMuMeasure_of_ne hzetaD lam.coe_nonneg f hs, zero_add]; ring

/-- As `zetaD → ∞`, the marginal overdispersion of `hNBMuMeasure` relative to `hPoMuMeasure`
converges to `0` (`initial_droplet/ghnbdm.tex:107`). -/
theorem tendsto_overdispersion_hNBMu_atTop {lam : ℝ≥0} (hlam : 0 < lam)
    (f : StdSimplex ℝ≥0 ι) {s : ι} (hfs : 0 < f.weights s) :
    Tendsto (fun zetaD : ℝ ↦ scalarOverdispersionRV (fun k : ι → ℕ ↦ (k s : ℝ))
        (hNBMuMeasure zetaD lam f) (fun k : ι → ℕ ↦ (k s : ℝ)) (hPoMuMeasure lam f))
      atTop (𝓝 0) := by
  have : Nonempty ι := f.nonempty
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlamR : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  refine tendsto_eventually_div_linear
    (num := (f.weights s : ℝ) * (lam : ℝ)) (a := 0) hS fun zetaD hzetaD ↦ ?_
  have hto : Real.toNNReal ((f.weights s : ℝ) * (lam : ℝ)) = f.weights s * lam := by
    ext; exact Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) lam.coe_nonneg)
  rw [scalarOverdispersionRV_eval_hPoMu_eq_poisson, ← hto,
    scalarOverdispersionRV_eval_hNBMu_poisson hzetaD hlamR f hfs, zero_add]

end ConcentrationLimitsMultinomial

end

end Papers.arxiv_2210_09080
