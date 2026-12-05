module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, "A note on the
   probabilistic stability of randomized Taylor schemes", arXiv:2205.10908,
   https://arxiv.org/abs/2205.10908, DOI: https://doi.org/10.1553/etna_vol58s101. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Preliminaries for Probabilistic Stability of Randomized Taylor Schemes

Formalizes Section 2 of Tomasz Bochacik, *A note on the probabilistic stability of randomized
Taylor schemes* (`arXiv:2205.10908`), together with the stability functionals $F_r$, $G_r$, and
$\hat F_r$ from Section 3.

## Main declarations

- `randTaylorPoly`, `randTaylorPolyDeriv`, `randTaylorStep`, `hasDerivAt_randTaylorPoly`: the
  local Taylor polynomial $p^r_k$, its interior derivative, and the randomized Taylor update step
  $v^r_k$.
- `localTestSol`, `iteratedDeriv_localTestSol`, `tendsto_exactTestSol_zero_iff`: the linear
  scalar test problem $z'(t) = \lambda z(t)$ and its exponential solution.
- `ampFactor`, `randTaylorStep_linearTest`, `randTaylorTestIterate`, `randTaylorTestIterate_step`:
  the amplification factor $f_{r,z}(t)$, the product formula
  $v^r_k = \eta \prod_{l=0}^{k-1} f_{r,\lambda h}(\tau_l)$, and its uniform-mesh step recurrence.
- `unitUniformMeasure`, `canonicalOmega`, `canonicalMeasure`, `canonicalTau`: the canonical
  i.i.d. $U([0, 1])$ probability space.
- `msRegion`, `asRegion`, `spRegion`, `refRegion`: the mean-square, asymptotic, in-probability,
  and deterministic reference stability regions $\mathcal{R}^r_{MS}$, $\mathcal{R}^r_{AS}$,
  $\mathcal{R}^r_{SP}$, and $\mathcal{R}^r_{ref}$.
- `F`, `G`, `hatF`, `F_eq_closedForm`: the stability-characterizing functionals and closed-form
  polynomial expression for $F_r(z)$.
- `mem_asRegion_iff_ae_forall_eps`, `tendsto_prob_ge_zero_of_tendsto_L2_sq`: the asymptotic and
  Markov-inequality probability interpretations (Remark 1).

## Source correspondence

- `AAM.tex` (`\label{sec:prel}`):
  - `\eqref{eq:polynomial}`, `\eqref{eq:polynomial-diff}`, `\eqref{eq:taylor}`: `randTaylorPoly`,
    `randTaylorPolyDeriv`, `randTaylorStep`, `hasDerivAt_randTaylorPoly`.
  - `\eqref{TEST_PROBLEM}`, `\eqref{eq:local2}`, `\eqref{eq:v}`, `\eqref{eq:f}`: `localTestSol`,
    `tendsto_exactTestSol_zero_iff`, `ampFactor`, `randTaylorStep_linearTest`,
    `randTaylorTestIterate`, `randTaylorTestIterate_step`.
  - `\eqref{eq:regMS}`, `\eqref{eq:regAS}`, `\eqref{eq:regSP}`, `\eqref{eq:ref}`: `msRegion`,
    `asRegion`, `spRegion`, `refRegion`.
  - Remark 1: `mem_asRegion_iff_ae_forall_eps`, `tendsto_prob_ge_zero_of_tendsto_L2_sq`.
  - `\eqref{eq:F}`, `\eqref{eq:G}`: `F`, `G`, `hatF`.

## Formalization notes

None in this module (formal witnesses for the missing-square slip in `\eqref{eq:F}` and
`\eqref{eq:MS}` are in `Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10908

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology ENNReal

/-! ### 1. Randomized Taylor Scheme Polynomial and Update Step -/

section GeneralScheme

variable {E : Type*}

/-- Local Taylor polynomial `p^r_k(t)` of degree `r + 1` supported on `[t₀, t₁]`. -/
noncomputable def randTaylorPoly [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) (t₀ t₁ t : ℝ) : E :=
  (Set.Icc t₀ t₁).indicator
    (fun s ↦ ∑ j ∈ Finset.range (r + 2), ((s - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j) t

lemma randTaylorPoly_def [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) (t₀ t₁ : ℝ) :
    randTaylorPoly uDeriv r t₀ t₁ =
      (Set.Icc t₀ t₁).indicator
        (fun s ↦ ∑ j ∈ Finset.range (r + 2), ((s - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j) :=
  rfl

@[simp, grind =]
lemma randTaylorPoly_apply [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) (t₀ t₁ t : ℝ) :
    randTaylorPoly uDeriv r t₀ t₁ t =
      (Set.Icc t₀ t₁).indicator
        (fun s ↦ ∑ j ∈ Finset.range (r + 2), ((s - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j) t :=
  rfl

lemma randTaylorPoly_of_mem [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) {t₀ t₁ t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    randTaylorPoly uDeriv r t₀ t₁ t =
      ∑ j ∈ Finset.range (r + 2), ((t - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j :=
  Set.indicator_of_mem ht _

/-- Interior derivative `(p^r_k)'(t)` of the local Taylor polynomial `p^r_k` on `(t₀, t₁)`. -/
noncomputable def randTaylorPolyDeriv [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) (t₀ t : ℝ) : E :=
  ∑ j ∈ Finset.range (r + 1), ((t - t₀) ^ j / (j.factorial : ℝ)) • uDeriv (j + 1)

lemma randTaylorPolyDeriv_def [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) (t₀ : ℝ) :
    randTaylorPolyDeriv uDeriv r t₀ =
      fun t ↦ ∑ j ∈ Finset.range (r + 1), ((t - t₀) ^ j / (j.factorial : ℝ)) • uDeriv (j + 1) :=
  rfl

@[simp, grind =]
lemma randTaylorPolyDeriv_apply [AddCommMonoid E] [Module ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) (t₀ t : ℝ) :
    randTaylorPolyDeriv uDeriv r t₀ t =
      ∑ j ∈ Finset.range (r + 1), ((t - t₀) ^ j / (j.factorial : ℝ)) • uDeriv (j + 1) :=
  rfl

/-- One step `v^r_k` of the randomized Taylor scheme on `[t₀, t₁]` evaluated at sample point `θ`. -/
noncomputable def randTaylorStep [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (uDeriv : ℕ → E) (r : ℕ) (t₀ t₁ θ : ℝ) : E :=
  randTaylorPoly uDeriv r t₀ t₁ t₁ +
    (t₁ - t₀) • (f θ (randTaylorPoly uDeriv r t₀ t₁ θ) - randTaylorPolyDeriv uDeriv r t₀ θ)

lemma randTaylorStep_def [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (uDeriv : ℕ → E) (r : ℕ) (t₀ t₁ θ : ℝ) :
    randTaylorStep f uDeriv r t₀ t₁ θ =
      randTaylorPoly uDeriv r t₀ t₁ t₁ +
        (t₁ - t₀) •
          (f θ (randTaylorPoly uDeriv r t₀ t₁ θ) - randTaylorPolyDeriv uDeriv r t₀ θ) :=
  rfl

/-- At every interior point `t ∈ (t₀, t₁)`, `randTaylorPoly` has derivative
`randTaylorPolyDeriv`. -/
theorem hasDerivAt_randTaylorPoly [NormedAddCommGroup E] [NormedSpace ℝ E]
    (uDeriv : ℕ → E) (r : ℕ) {t₀ t₁ t : ℝ} (ht : t ∈ Set.Ioo t₀ t₁) :
    HasDerivAt (randTaylorPoly uDeriv r t₀ t₁) (randTaylorPolyDeriv uDeriv r t₀ t) t := by
  let q : ℝ → E :=
    fun s ↦ ∑ j ∈ Finset.range (r + 2), ((s - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j
  have hterm (j : ℕ) :
      HasDerivAt (fun s : ℝ ↦ ((s - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j)
        ((if j = 0 then (0 : ℝ) else (t - t₀) ^ (j - 1) / ((j - 1).factorial : ℝ)) • uDeriv j)
        t := by
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, ↓reduceIte,
        zero_smul]
      exact hasDerivAt_const t (uDeriv 0)
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (t - t₀) ^ j * 1) t :=
        ((hasDerivAt_id t).sub_const t₀).pow (j + 1)
      have hdiv : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ (j + 1) / ((j + 1).factorial : ℝ))
          ((((j + 1 : ℕ) : ℝ) * (t - t₀) ^ j * 1) / ((j + 1).factorial : ℝ)) t :=
        hpow.div_const _
      have hcoeff :
          ((((j + 1 : ℕ) : ℝ) * (t - t₀) ^ j * 1) / ((j + 1).factorial : ℝ)) =
            (t - t₀) ^ j / (j.factorial : ℝ) := by
        rw [mul_one, Nat.factorial_succ, Nat.cast_mul]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hj1]
      rw [hcoeff] at hdiv
      exact hdiv.smul_const (uDeriv (j + 1))
  have hsum : HasDerivAt q
      (∑ j ∈ Finset.range (r + 2),
        (if j = 0 then (0 : ℝ) else (t - t₀) ^ (j - 1) / ((j - 1).factorial : ℝ)) • uDeriv j)
      t := by
    simpa [q] using HasDerivAt.fun_sum (u := Finset.range (r + 2))
      (A := fun j s ↦ ((s - t₀) ^ j / (j.factorial : ℝ)) • uDeriv j) fun j _ ↦ hterm j
  have hsum_eq :
      (∑ j ∈ Finset.range (r + 2),
        (if j = 0 then (0 : ℝ) else (t - t₀) ^ (j - 1) / ((j - 1).factorial : ℝ)) • uDeriv j) =
      randTaylorPolyDeriv uDeriv r t₀ t := by
    rw [Finset.sum_range_succ']
    simp [randTaylorPolyDeriv]
  rw [hsum_eq] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact randTaylorPoly_of_mem uDeriv r (Set.Ioo_subset_Icc_self hs)

end GeneralScheme

/-! ### 2. Linear Scalar Test Problem and Amplification Factor -/

section TestProblem

/-- Exact local solution `t ↦ v₀ * exp (lambda * (t - t₀))` of the scalar test problem
`(u^r_k)'(t) = lambda * u^r_k(t)` with `u^r_k(t₀) = v₀`. -/
noncomputable def localTestSol (lambda : ℂ) (t₀ : ℝ) (v₀ : ℂ) (t : ℝ) : ℂ :=
  v₀ * Complex.exp (lambda * ((t - t₀ : ℝ) : ℂ))

lemma localTestSol_def (lambda : ℂ) (t₀ : ℝ) (v₀ : ℂ) :
    localTestSol lambda t₀ v₀ = fun t : ℝ ↦ v₀ * Complex.exp (lambda * ((t - t₀ : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
lemma localTestSol_apply (lambda : ℂ) (t₀ : ℝ) (v₀ : ℂ) (t : ℝ) :
    localTestSol lambda t₀ v₀ t = v₀ * Complex.exp (lambda * ((t - t₀ : ℝ) : ℂ)) :=
  rfl

lemma localTestSol_self (lambda : ℂ) (t₀ : ℝ) (v₀ : ℂ) :
    localTestSol lambda t₀ v₀ t₀ = v₀ := by
  simp [localTestSol]

/-- The local test solution satisfies `(u^r_k)'(t) = lambda * u^r_k(t)`. -/
theorem hasDerivAt_localTestSol (lambda : ℂ) (t₀ : ℝ) (v₀ : ℂ) (t : ℝ) :
    HasDerivAt (localTestSol lambda t₀ v₀) (lambda * localTestSol lambda t₀ v₀ t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - (t₀ : ℂ)) (1 : ℂ) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).sub_const (t₀ : ℂ)
  have h2 : HasDerivAt (fun s : ℝ ↦ lambda * ((s : ℂ) - (t₀ : ℂ))) (lambda * 1) t :=
    h1.const_mul lambda
  have h3 := (h2.cexp).const_mul v₀
  have hfun : (fun s : ℝ ↦ v₀ * Complex.exp (lambda * ((s : ℂ) - (t₀ : ℂ)))) =
      localTestSol lambda t₀ v₀ := by
    ext s; simp only [localTestSol_apply, Complex.ofReal_sub]
  rw [hfun] at h3
  convert h3 using 1
  simp only [localTestSol_apply, Complex.ofReal_sub]
  ring

/-- Higher derivatives of the local test solution: `(u^r_k)^(j)(t₀) = lambda ^ j * v₀`. -/
theorem iteratedDeriv_localTestSol (lambda : ℂ) (t₀ : ℝ) (v₀ : ℂ) (j : ℕ) :
    iteratedDeriv j (localTestSol lambda t₀ v₀) t₀ = lambda ^ j * v₀ := by
  have hiter : ∀ n (t : ℝ),
      iteratedDeriv n (localTestSol lambda t₀ v₀) t =
        lambda ^ n * localTestSol lambda t₀ v₀ t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (localTestSol lambda t₀ v₀) =
          fun s ↦ lambda ^ n * localTestSol lambda t₀ v₀ s := funext ih
      rw [hfun]
      have hderiv : HasDerivAt (fun s ↦ lambda ^ n * localTestSol lambda t₀ v₀ s)
          (lambda ^ n * (lambda * localTestSol lambda t₀ v₀ t)) t :=
        (hasDerivAt_localTestSol lambda t₀ v₀ t).const_mul (lambda ^ n)
      rw [hderiv.deriv, pow_succ']
      ring
  rw [hiter j t₀, localTestSol_self]

/-- Exact asymptotic behavior of the linear test problem: for `η ≠ 0`, `η * exp (lambda * t) → 0`
as `t → ∞` if and only if `lambda.re < 0`. -/
theorem tendsto_exactTestSol_zero_iff {lambda η : ℂ} (hη : η ≠ 0) :
    Tendsto (fun t : ℝ ↦ localTestSol lambda 0 η t) atTop (𝓝 0) ↔ lambda.re < 0 := by
  have hnorm (t : ℝ) : ‖localTestSol lambda 0 η t‖ = ‖η‖ * Real.exp (lambda.re * t) := by
    simp [localTestSol, Complex.norm_exp, mul_comm]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [hnorm]
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  constructor
  · intro ht
    have hdiv : Tendsto (fun t : ℝ ↦ Real.exp (lambda.re * t)) atTop (𝓝 0) := by
      simpa [hη_pos.ne'] using ht.const_mul ‖η‖⁻¹
    by_contra hge
    push Not at hge
    have hle : ∀ t : ℝ, 0 ≤ t → 1 ≤ Real.exp (lambda.re * t) := fun t ht0 ↦
      Real.one_le_exp (mul_nonneg hge ht0)
    have hlim : 1 ≤ (0 : ℝ) :=
      ge_of_tendsto hdiv (eventually_atTop.mpr ⟨0, hle⟩)
    linarith
  · intro hre
    have hlim : Tendsto (fun t : ℝ ↦ lambda.re * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hre tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul ‖η‖

/-- The amplification factor `f_{r,z}(t) = ∑_{j=0}^{r+1} z^j / j! + (t^{r+1}/(r+1)!) * z^{r+2}`
of the randomized Taylor scheme of order `r` on the linear test equation. -/
noncomputable def ampFactor (r : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  Dahlquist.expTaylorPoly (r + 1) z +
    ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2)

lemma ampFactor_def (r : ℕ) (z : ℂ) (t : ℝ) :
    ampFactor r z t =
      Dahlquist.expTaylorPoly (r + 1) z +
        ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2) :=
  rfl

lemma ampFactor_eq_sum (r : ℕ) (z : ℂ) (t : ℝ) :
    ampFactor r z t =
      (∑ j ∈ Finset.range (r + 2), z ^ j / (j.factorial : ℂ)) +
        ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2) :=
  rfl

private lemma expTaylorPoly_star (k : ℕ) (z : ℂ) :
    Dahlquist.expTaylorPoly k (star z) = star (Dahlquist.expTaylorPoly k z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_succ, ih]
    simp only [Complex.star_def, map_add, map_div₀, map_pow, map_natCast]

@[simp]
lemma ampFactor_zero (r : ℕ) (t : ℝ) : ampFactor r 0 t = 1 := by
  simp [ampFactor_eq_sum, Finset.sum_range_succ']

lemma ampFactor_star (r : ℕ) (z : ℂ) (t : ℝ) :
    ampFactor r (star z) t = star (ampFactor r z t) := by
  rw [ampFactor, ampFactor, expTaylorPoly_star]
  simp only [Complex.star_def, map_add, map_mul, map_div₀, map_pow, map_natCast,
    Complex.conj_ofReal]

lemma norm_ampFactor_star (r : ℕ) (z : ℂ) (t : ℝ) :
    ‖ampFactor r (star z) t‖ = ‖ampFactor r z t‖ := by
  rw [ampFactor_star, norm_star]

lemma continuous_ampFactor (r : ℕ) (z : ℂ) : Continuous (ampFactor r z) := by
  unfold ampFactor
  fun_prop

lemma measurable_ampFactor (r : ℕ) (z : ℂ) : Measurable (ampFactor r z) :=
  (continuous_ampFactor r z).measurable

private lemma continuous_expTaylorPoly (k : ℕ) : Continuous (Dahlquist.expTaylorPoly k) := by
  induction k with
  | zero =>
    change Continuous fun z ↦ Dahlquist.expTaylorPoly 0 z
    simp only [Dahlquist.expTaylorPoly_zero]
    exact continuous_const
  | succ k ih =>
    have hterm : Continuous (fun z : ℂ ↦ z ^ (k + 1) / (((k + 1).factorial : ℂ))) := by fun_prop
    have hadd : Continuous (fun z : ℂ ↦
        Dahlquist.expTaylorPoly k z + z ^ (k + 1) / (((k + 1).factorial : ℂ))) := ih.add hterm
    simpa only [← Dahlquist.expTaylorPoly_succ] using hadd

lemma continuous_ampFactor_uncurry (r : ℕ) :
    Continuous (fun p : ℂ × ℝ ↦ ampFactor r p.1 p.2) := by
  unfold ampFactor
  exact ((continuous_expTaylorPoly (r + 1)).comp continuous_fst).add (by fun_prop)

lemma norm_ampFactor_le (r : ℕ) (z : ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖ampFactor r z t‖ ≤
      (∑ j ∈ Finset.range (r + 2), ‖z‖ ^ j / (j.factorial : ℝ)) +
        ‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ) := by
  rw [ampFactor_eq_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_div, norm_pow, Complex.norm_natCast]
  · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0,
      Complex.norm_natCast, norm_pow]
    have htpow : t ^ (r + 1) ≤ 1 := pow_le_one₀ ht0 ht1
    calc t ^ (r + 1) / ((r + 1).factorial : ℝ) * ‖z‖ ^ (r + 2)
        ≤ 1 / ((r + 1).factorial : ℝ) * ‖z‖ ^ (r + 2) := by
          gcongr
      _ = ‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ) := by ring

lemma ampFactor_real_eq (r : ℕ) (x t : ℝ) :
    ampFactor r (x : ℂ) t =
      ((∑ j ∈ Finset.range (r + 2), x ^ j / (j.factorial : ℝ) +
        t ^ (r + 1) / ((r + 1).factorial : ℝ) * x ^ (r + 2) : ℝ) : ℂ) := by
  rw [ampFactor_eq_sum]
  push_cast
  rfl

lemma ampFactor_real_nonneg_ge_one (r : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    1 ≤ (ampFactor r (x : ℂ) t).re := by
  rw [ampFactor_real_eq, Complex.ofReal_re]
  have hsum : 1 ≤ ∑ j ∈ Finset.range (r + 2), x ^ j / (j.factorial : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ by positivity)
  have htail : 0 ≤ t ^ (r + 1) / ((r + 1).factorial : ℝ) * x ^ (r + 2) := by positivity
  linarith

/-- Applying the randomized Taylor step `randTaylorStep` to the local linear test solution
`localTestSol lambda t₀ v₀` on `[t₀, t₀ + h]` at `θ = t₀ + τ * h` (`h ≥ 0`, `τ ∈ [0, 1]`)
yields `ampFactor r (lambda * h) τ * v₀`. -/
theorem randTaylorStep_linearTest (lambda : ℂ) (r : ℕ) (t₀ : ℝ) {h τ : ℝ} (hh : 0 ≤ h)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (v₀ : ℂ) :
    randTaylorStep (fun _ z ↦ lambda * z)
        (fun j ↦ iteratedDeriv j (localTestSol lambda t₀ v₀) t₀) r t₀ (t₀ + h) (t₀ + τ * h) =
      ampFactor r (lambda * (h : ℂ)) τ * v₀ := by
  have ht1_mem : t₀ + h ∈ Set.Icc t₀ (t₀ + h) := ⟨by linarith, le_rfl⟩
  have hθ_mem : t₀ + τ * h ∈ Set.Icc t₀ (t₀ + h) :=
    ⟨by nlinarith, by nlinarith⟩
  simp_rw [randTaylorStep_def, iteratedDeriv_localTestSol]
  rw [randTaylorPoly_of_mem _ r ht1_mem, randTaylorPoly_of_mem _ r hθ_mem,
    randTaylorPolyDeriv_apply]
  have hsimp1 :
      (∑ j ∈ Finset.range (r + 2),
        ((t₀ + h - t₀) ^ j / (j.factorial : ℝ)) • (lambda ^ j * v₀)) =
      (∑ j ∈ Finset.range (r + 2), (lambda * (h : ℂ)) ^ j / (j.factorial : ℂ)) * v₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_cancel_left, Complex.real_smul]
    push_cast
    rw [mul_pow]
    ring
  have hsimp2 :
      (∑ j ∈ Finset.range (r + 2),
        ((t₀ + τ * h - t₀) ^ j / (j.factorial : ℝ)) • (lambda ^ j * v₀)) =
      (∑ j ∈ Finset.range (r + 2),
        (lambda * (h : ℂ) * (τ : ℂ)) ^ j / (j.factorial : ℂ)) * v₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_cancel_left, Complex.real_smul]
    push_cast
    rw [mul_pow, mul_pow]
    ring
  have hsimp3 :
      (∑ j ∈ Finset.range (r + 1),
        ((t₀ + τ * h - t₀) ^ j / (j.factorial : ℝ)) • (lambda ^ (j + 1) * v₀)) =
      lambda * (∑ j ∈ Finset.range (r + 1),
        (lambda * (h : ℂ) * (τ : ℂ)) ^ j / (j.factorial : ℂ)) * v₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_cancel_left, Complex.real_smul]
    push_cast
    rw [mul_pow, mul_pow, pow_succ']
    ring
  rw [hsimp1, hsimp2, hsimp3, add_sub_cancel_left, Complex.real_smul]
  have hdiff :
      lambda * ((∑ j ∈ Finset.range (r + 2),
        (lambda * (h : ℂ) * (τ : ℂ)) ^ j / (j.factorial : ℂ)) * v₀) -
      lambda * (∑ j ∈ Finset.range (r + 1),
        (lambda * (h : ℂ) * (τ : ℂ)) ^ j / (j.factorial : ℂ)) * v₀ =
      lambda * ((lambda * (h : ℂ) * (τ : ℂ)) ^ (r + 1) / ((r + 1).factorial : ℂ)) * v₀ := by
    rw [Finset.sum_range_succ (n := r + 1)]
    ring
  rw [hdiff, ampFactor_eq_sum]
  rw [add_mul]
  congr 1
  rw [mul_pow, mul_pow]
  ring

/-- The randomized Taylor iterate `v^r_k = η * ∏_{l=0}^{k-1} f_{r, z}(τ_l)` for the scalar
test problem with `z = lambda * h`. -/
noncomputable def randTaylorTestIterate {Ω : Type*} (r : ℕ) (z η : ℂ)
    (τ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  η * ∏ l ∈ Finset.range k, ampFactor r z (τ l ω)

lemma randTaylorTestIterate_def {Ω : Type*} (r : ℕ) (z η : ℂ) (τ : ℕ → Ω → ℝ) (k : ℕ) :
    randTaylorTestIterate r z η τ k = fun ω ↦ η * ∏ l ∈ Finset.range k, ampFactor r z (τ l ω) :=
  rfl

@[simp, grind =]
lemma randTaylorTestIterate_zero {Ω : Type*} (r : ℕ) (z η : ℂ) (τ : ℕ → Ω → ℝ) (ω : Ω) :
    randTaylorTestIterate r z η τ 0 ω = η := by
  simp [randTaylorTestIterate]

@[simp, grind =]
lemma randTaylorTestIterate_succ {Ω : Type*} (r : ℕ) (z η : ℂ) (τ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    randTaylorTestIterate r z η τ (k + 1) ω =
      ampFactor r z (τ k ω) * randTaylorTestIterate r z η τ k ω := by
  simp only [randTaylorTestIterate, Finset.prod_range_succ]
  ring

/-- Mesh recurrence (`AAM.tex` lines 227–257): applying one randomized Taylor step on the uniform
mesh interval `[k * h, (k + 1) * h]` with sample point `k * h + τ k ω * h` (`h ≥ 0`,
`τ k ω ∈ [0, 1]`) to the local test solution starting from `v^r_k(ω)` produces `v^r_{k+1}(ω)`. -/
theorem randTaylorTestIterate_step {Ω : Type*} (lambda : ℂ) (r : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (η : ℂ) (τ : ℕ → Ω → ℝ) {k : ℕ} {ω : Ω} (hτ0 : 0 ≤ τ k ω) (hτ1 : τ k ω ≤ 1) :
    randTaylorTestIterate r (lambda * (h : ℂ)) η τ (k + 1) ω =
      randTaylorStep (fun _ z ↦ lambda * z)
        (fun j ↦ iteratedDeriv j (localTestSol lambda ((k : ℝ) * h)
          (randTaylorTestIterate r (lambda * (h : ℂ)) η τ k ω)) ((k : ℝ) * h))
        r ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ((k : ℝ) * h + τ k ω * h) := by
  have hmesh : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
  rw [hmesh, randTaylorStep_linearTest lambda r ((k : ℝ) * h) hh hτ0 hτ1,
    randTaylorTestIterate_succ]

lemma measurable_randTaylorTestIterate {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ) (z η : ℂ) {τ : ℕ → Ω → ℝ} (hτ : ∀ l, Measurable (τ l)) (k : ℕ) :
    Measurable (randTaylorTestIterate r z η τ k) := by
  unfold randTaylorTestIterate
  refine Measurable.const_mul ?_ η
  exact Finset.measurable_prod (Finset.range k) fun l _ ↦
    (measurable_ampFactor r z).comp (hτ l)

end TestProblem

/-! ### 3. Canonical Uniform Space and Stability Regions -/

section StabilityRegions

/-- The uniform probability measure `U([0, 1])` on `ℝ`. -/
noncomputable def unitUniformMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)

lemma unitUniformMeasure_def :
    unitUniformMeasure = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) :=
  rfl

lemma unitUniformMeasure_eq_restrict :
    unitUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitUniformMeasure_def, ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    inv_one, one_smul]

instance isProbabilityMeasure_unitUniformMeasure : IsProbabilityMeasure unitUniformMeasure := by
  rw [unitUniformMeasure_eq_restrict]
  refine ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

lemma integral_unitUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t, f t ∂unitUniformMeasure = ∫ t in (0 : ℝ)..1, f t := by
  rw [unitUniformMeasure_eq_restrict,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo]

/-- Canonical probability sample space `ℕ → ℝ` carrying an infinite sequence of independent
`U([0, 1])` random variables. -/
abbrev canonicalOmega : Type := ℕ → ℝ

/-- Product probability measure on `canonicalOmega` with `U([0, 1])` marginals. -/
noncomputable def canonicalMeasure : Measure canonicalOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)

instance isProbabilityMeasure_canonicalMeasure : IsProbabilityMeasure canonicalMeasure := by
  unfold canonicalMeasure
  infer_instance

/-- The `l`-th canonical `U([0, 1])` coordinate random variable on `canonicalOmega`. -/
def canonicalTau (l : ℕ) (ω : canonicalOmega) : ℝ := ω l

@[simp, grind =]
lemma canonicalTau_apply (l : ℕ) (ω : canonicalOmega) : canonicalTau l ω = ω l := rfl

lemma measurable_canonicalTau (l : ℕ) : Measurable (canonicalTau l) :=
  measurable_pi_apply l

lemma isUniform_canonicalTau (l : ℕ) :
    pdf.IsUniform (canonicalTau l) (Set.Icc (0 : ℝ) 1) canonicalMeasure :=
  (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitUniformMeasure) l).hasLaw

lemma iIndepFun_canonicalTau : iIndepFun canonicalTau canonicalMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_canonicalTau]
  have hid : (fun ω l ↦ canonicalTau l ω) = id := funext fun _ ↦ rfl
  rw [hid, Measure.map_id]
  unfold canonicalMeasure
  congr 1
  funext l
  exact (isUniform_canonicalTau l).map_eq.symm

lemma identDistrib_canonicalTau (l : ℕ) :
    IdentDistrib (canonicalTau l) (canonicalTau 0) canonicalMeasure canonicalMeasure :=
  ⟨(measurable_canonicalTau l).aemeasurable, (measurable_canonicalTau 0).aemeasurable,
    (isUniform_canonicalTau l).map_eq.trans (isUniform_canonicalTau 0).map_eq.symm⟩

/-- For any random variable `τ` with `pdf.IsUniform τ (Set.Icc 0 1) P`, the expectation of
`g ∘ τ` equals the interval integral `∫ t in (0 : ℝ)..1, g t`. -/
theorem integral_comp_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : AEStronglyMeasurable g unitUniformMeasure) :
    ∫ ω, g (τ ω) ∂P = ∫ t in (0 : ℝ)..1, g t := by
  have hmap : P.map τ = unitUniformMeasure := hτ.map_eq
  rw [← integral_unitUniformMeasure, ← hmap, integral_map hτ.aemeasurable (hmap ▸ hg)]

/-- Region of mean-square stability `\mathcal{R}^r_{MS}` (eq. (5) / `eq:regMS`). -/
def msRegion (r : ℕ) : Set ℂ :=
  {z : ℂ | Tendsto (fun k ↦ ∫ ω, ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2
    ∂canonicalMeasure) atTop (𝓝 0)}

/-- Region of asymptotic (almost-sure) stability `\mathcal{R}^r_{AS}` (`eq:regAS`). -/
def asRegion (r : ℕ) : Set ℂ :=
  {z : ℂ | ∀ᵐ ω ∂canonicalMeasure,
    Tendsto (fun k ↦ randTaylorTestIterate r z 1 canonicalTau k ω) atTop (𝓝 0)}

/-- Region of stability in probability `\mathcal{R}^r_{SP}` (`eq:regSP`). -/
def spRegion (r : ℕ) : Set ℂ :=
  {z : ℂ | TendstoInMeasure canonicalMeasure
    (fun k ↦ randTaylorTestIterate r z 1 canonicalTau k) atTop 0}

/-- Deterministic reference stability region `\mathcal{R}^r_{ref}` (`eq:ref`). -/
def refRegion (r : ℕ) : Set ℂ :=
  {z : ℂ | Tendsto (fun k ↦ ∏ l ∈ Finset.range k,
    ∫ ω, ampFactor r z (canonicalTau l ω) ∂canonicalMeasure) atTop (𝓝 0)}

lemma mem_msRegion_def (r : ℕ) (z : ℂ) :
    z ∈ msRegion r ↔ Tendsto (fun k ↦ ∫ ω, ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2
      ∂canonicalMeasure) atTop (𝓝 0) :=
  Iff.rfl

lemma mem_asRegion_def (r : ℕ) (z : ℂ) :
    z ∈ asRegion r ↔ ∀ᵐ ω ∂canonicalMeasure,
      Tendsto (fun k ↦ randTaylorTestIterate r z 1 canonicalTau k ω) atTop (𝓝 0) :=
  Iff.rfl

lemma mem_spRegion_def (r : ℕ) (z : ℂ) :
    z ∈ spRegion r ↔ TendstoInMeasure canonicalMeasure
      (fun k ↦ randTaylorTestIterate r z 1 canonicalTau k) atTop 0 :=
  Iff.rfl

lemma mem_refRegion_def (r : ℕ) (z : ℂ) :
    z ∈ refRegion r ↔ Tendsto (fun k ↦ ∏ l ∈ Finset.range k,
      ∫ ω, ampFactor r z (canonicalTau l ω) ∂canonicalMeasure) atTop (𝓝 0) :=
  Iff.rfl

/-- Remark 1 (first part): `z ∈ \mathcal{R}^r_{AS}` iff for almost every `ω` and every `ε > 0`,
there exists `k₀` such that `‖v^r_k(ω)‖ < ε` for all `k ≥ k₀`. -/
theorem mem_asRegion_iff_ae_forall_eps (r : ℕ) (z : ℂ) :
    z ∈ asRegion r ↔ ∀ᵐ ω ∂canonicalMeasure,
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ < ε := by
  simp only [mem_asRegion_def, Metric.tendsto_atTop, dist_zero_right]

/-- Remark 1 (second part): $L^2$-convergence of `v^r_k` to `0` implies that for every `ε > 0`
and `δ ∈ (0, 1)`, eventually `P(|v^r_k| ≥ ε) < δ` by Markov's inequality. -/
theorem tendsto_prob_ge_zero_of_tendsto_L2_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℕ → Ω → ℂ} (hv_int : ∀ k, Integrable (fun ω ↦ ‖v k ω‖ ^ 2) P)
    (hv_L2 : Tendsto (fun k ↦ ∫ ω, ‖v k ω‖ ^ 2 ∂P) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, P.real {ω | ε ≤ ‖v k ω‖} < δ := by
  have hlim : Tendsto (fun k ↦ (∫ ω, ‖v k ω‖ ^ 2 ∂P) / ε ^ 2) atTop (𝓝 0) := by
    simpa using hv_L2.div_const (ε ^ 2)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 δ hδ)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hmarkov : ε ^ 2 * P.real {ω | ε ^ 2 ≤ ‖v k ω‖ ^ 2} ≤ ∫ ω, ‖v k ω‖ ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hv_int k) (ε ^ 2)
  have hset : {ω | ε ≤ ‖v k ω‖} = {ω | ε ^ 2 ≤ ‖v k ω‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
      fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h⟩
  rw [hset]
  have hdiv : P.real {ω | ε ^ 2 ≤ ‖v k ω‖ ^ 2} ≤ (∫ ω, ‖v k ω‖ ^ 2 ∂P) / ε ^ 2 :=
    (le_div_iff₀ (pow_pos hε 2)).mpr (by linarith)
  exact hdiv.trans_lt (hk₀ k hk)

end StabilityRegions

/-! ### 4. Stability Functionals `F_r`, `G_r`, and `hatF_r` -/

section Functionals

/-- The mean-square amplification functional `F_r(z) = ∫_0^1 |f_{r,z}(t)|^2 dt` (`eq:F`). -/
noncomputable def F (r : ℕ) (z : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖ampFactor r z t‖ ^ 2

lemma F_def (r : ℕ) (z : ℂ) : F r z = ∫ t in (0 : ℝ)..1, ‖ampFactor r z t‖ ^ 2 := rfl

/-- The logarithmic amplification functional `G_r(z) = ∫_0^1 ln |f_{r,z}(t)| dt` (`eq:G`). -/
noncomputable def G (r : ℕ) (z : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log ‖ampFactor r z t‖

lemma G_def (r : ℕ) (z : ℂ) : G r z = ∫ t in (0 : ℝ)..1, Real.log ‖ampFactor r z t‖ := rfl

/-- The deterministic reference modulus `\hat F_r(z) = |∑_{j=0}^{r+2} z^j / j!|`. -/
noncomputable def hatF (r : ℕ) (z : ℂ) : ℝ :=
  ‖Dahlquist.expTaylorPoly (r + 2) z‖

lemma hatF_def (r : ℕ) (z : ℂ) : hatF r z = ‖Dahlquist.expTaylorPoly (r + 2) z‖ := rfl

lemma F_nonneg (r : ℕ) (z : ℂ) : 0 ≤ F r z :=
  intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun _ _ ↦ sq_nonneg _

lemma hatF_nonneg (r : ℕ) (z : ℂ) : 0 ≤ hatF r z := norm_nonneg _

@[simp]
lemma F_zero (r : ℕ) : F r 0 = 1 := by
  simp [F]

@[simp]
lemma hatF_zero (r : ℕ) : hatF r 0 = 1 := by
  rw [hatF_def, Dahlquist.expTaylorPoly_def]
  simp [Finset.sum_range_succ']

@[simp]
lemma G_zero (r : ℕ) : G r 0 = 0 := by
  simp [G]

lemma F_star (r : ℕ) (z : ℂ) : F r (star z) = F r z := by
  simp_rw [F, norm_ampFactor_star]

lemma G_star (r : ℕ) (z : ℂ) : G r (star z) = G r z := by
  simp_rw [G, norm_ampFactor_star]

lemma hatF_star (r : ℕ) (z : ℂ) : hatF r (star z) = hatF r z := by
  rw [hatF, expTaylorPoly_star, norm_star, ← hatF]

lemma continuous_hatF (r : ℕ) : Continuous (hatF r) :=
  (continuous_expTaylorPoly (r + 2)).norm

/-- Exact closed-form algebraic expression for `F_r(z)` obtained by integrating the polynomial
`|c₀ + c₁ t^{r+1}|^2` over `[0, 1]`. -/
theorem F_eq_closedForm (r : ℕ) (z : ℂ) :
    F r z =
      ‖Dahlquist.expTaylorPoly (r + 1) z‖ ^ 2 +
        2 * ((Dahlquist.expTaylorPoly (r + 1) z *
          star (z ^ (r + 2) / ((r + 1).factorial : ℂ))).re) / ((r : ℝ) + 2) +
        ‖z ^ (r + 2) / ((r + 1).factorial : ℂ)‖ ^ 2 / (2 * (r : ℝ) + 3) := by
  let c₀ : ℂ := Dahlquist.expTaylorPoly (r + 1) z
  let c₁ : ℂ := z ^ (r + 2) / ((r + 1).factorial : ℂ)
  have hexp (t : ℝ) :
      ‖ampFactor r z t‖ ^ 2 =
        ‖c₀‖ ^ 2 + 2 * (c₀ * star c₁).re * t ^ (r + 1) + ‖c₁‖ ^ 2 * t ^ (2 * r + 2) := by
    have hf : ampFactor r z t = c₀ + (t ^ (r + 1) : ℝ) • c₁ := by
      simp only [ampFactor, c₀, c₁, Complex.real_smul]
      push_cast
      ring
    rw [hf, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hsmul : ‖(t ^ (r + 1) : ℝ) • c₁‖ ^ 2 = ‖c₁‖ ^ 2 * t ^ (2 * r + 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul]
      have h2 : (r + 1) * 2 = 2 * r + 2 := by ring
      rw [h2, mul_comm]
    have hcross : (c₀ * (starRingEnd ℂ) ((t ^ (r + 1) : ℝ) • c₁)).re =
        (c₀ * star c₁).re * t ^ (r + 1) := by
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
      have heq : c₀ * (↑(t ^ (r + 1)) * (starRingEnd ℂ) c₁) =
          (c₀ * star c₁) * (t ^ (r + 1) : ℝ) := by
        change c₀ * (↑(t ^ (r + 1)) * star c₁) = (c₀ * star c₁) * ↑(t ^ (r + 1))
        ring
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hsmul, hcross]
    ring
  simp_rw [F_def, hexp]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ ‖c₀‖ ^ 2) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ 2 * (c₀ * star c₁).re * t ^ (r + 1)) volume 0 1 :=
    ((continuous_pow (r + 1)).const_mul _).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ ‖c₁‖ ^ 2 * t ^ (2 * r + 2)) volume 0 1 :=
    ((continuous_pow (2 * r + 2)).const_mul _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  push_cast
  have h1 : (r : ℝ) + 1 + 1 = (r : ℝ) + 2 := by ring
  have h2 : 2 * (r : ℝ) + 2 + 1 = 2 * (r : ℝ) + 3 := by ring
  rw [h1, h2]
  change ‖c₀‖ ^ 2 + 2 * (c₀ * star c₁).re * (1 / ((r : ℝ) + 2)) +
      ‖c₁‖ ^ 2 * (1 / (2 * (r : ℝ) + 3)) =
    ‖c₀‖ ^ 2 + 2 * (c₀ * star c₁).re / ((r : ℝ) + 2) + ‖c₁‖ ^ 2 / (2 * (r : ℝ) + 3)
  ring

/-- Expectation of `ampFactor r z (τ ω)` under `τ ~ U([0, 1])` equals
`Dahlquist.expTaylorPoly (r + 2) z`. -/
theorem integral_ampFactor_eq_expTaylorPoly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) :
    ∫ ω, ampFactor r z (τ ω) ∂P = Dahlquist.expTaylorPoly (r + 2) z := by
  rw [integral_comp_isUniform hτ (continuous_ampFactor r z).aestronglyMeasurable]
  simp_rw [ampFactor]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ Dahlquist.expTaylorPoly (r + 1) z) volume 0 1 :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul, Complex.ofReal_one, one_mul]
  have hpow :
      ∫ t in (0 : ℝ)..1, ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2) =
        z ^ (r + 2) / (((r + 2).factorial : ℂ)) := by
    have heq : (fun t : ℝ ↦ ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2)) =
        fun t : ℝ ↦ (z ^ (r + 2) / ((r + 1).factorial : ℂ)) * ((t ^ (r + 1) : ℝ) : ℂ) := by
      ext t; push_cast; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    push_cast
    rw [Nat.factorial_succ (r + 1)]
    push_cast
    have hr1 : ((r + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr2 : ((r : ℂ) + 2) ≠ 0 := by
      have : (r : ℂ) + 2 = ((r + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (Nat.add_pos_right r two_pos).ne'
    have hadd : (r : ℂ) + 1 + 1 = (r : ℂ) + 2 := by ring
    rw [hadd]
    field_simp [hr1, hr2]
  rw [hpow, ← Dahlquist.expTaylorPoly_succ]

/-- Expectation of `‖ampFactor r z (τ ω)‖ ^ 2` under `τ ~ U([0, 1])` equals `F r z`. -/
theorem integral_norm_sq_ampFactor_eq_F {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) :
    ∫ ω, ‖ampFactor r z (τ ω)‖ ^ 2 ∂P = F r z := by
  exact integral_comp_isUniform hτ (g := fun t : ℝ ↦ ‖ampFactor r z t‖ ^ 2)
    ((continuous_ampFactor r z).norm.pow 2).aestronglyMeasurable

/-- Expectation of `Real.log ‖ampFactor r z (τ ω)‖` under `τ ~ U([0, 1])` equals `G r z`. -/
theorem integral_log_norm_ampFactor_eq_G {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) :
    ∫ ω, Real.log ‖ampFactor r z (τ ω)‖ ∂P = G r z := by
  exact integral_comp_isUniform hτ (g := fun t : ℝ ↦ Real.log ‖ampFactor r z t‖)
    ((continuous_ampFactor r z).norm.measurable.log.aestronglyMeasurable)

end Functionals

end Papers.arxiv_2205_10908
