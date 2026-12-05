module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2202_05125.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Degree Moments, Exponential Baseline, and Hurwitz-Zeta MLE

Formalization of Section III.A and Appendix C of Jonas Berx, *"Hierarchical deposition and
scale-free networks: a visibility algorithm approach"* (`arXiv:2202.05125v1`), proved under
standard Lean axioms:

1. **Exponential HVG degree distribution**: `expHvgDecayRate`,
   `expHvgDegreeProb`, normalization, mean degree $4$, and `integral_poisson_mixture_expHvg`.
2. **Hurst exponent, fractal dimension, and $\gamma = 3$ selection**: `fbmDegreeExponent`,
   `fgnDegreeExponent`, `selfAffineFractalDim`, and `select_fgn_exponent_of_bounded_moments`.
3. **Power-law degree moments**: `powerLawDegreeProb`,
   normalization ($\gamma > 1$), mean degree ($\gamma > 2$), exact variance ($\gamma > 3$), and
   second-moment divergence as $\gamma \to 3^+$.
4. **Hurwitz zeta MLE, Fisher error,
   and continuous Pareto approximation**: `hurwitzZetaTail`,
   `powerLawLogLik`, strict concavity, `paperFisherStdError_lt_trueFisherStdError`, and
   `contParetoApproxExponent`.

## Formalization Notes

- In Appendix C, $\sigma = [m(\zeta''/\zeta) - (\zeta'/\zeta)^2]^{-1/2}$
  omits the factor $m$ on $(\zeta'/\zeta)^2$; differentiating the discrete log-likelihood twice
  gives $-\ell''(\hat{\gamma}) = m[\zeta''/\zeta - (\zeta'/\zeta)^2]$, so
  $\sigma_{\mathrm{true}} = [m(\zeta''/\zeta - (\zeta'/\zeta)^2)]^{-1/2}$, strictly exceeding
  `paperFisherStdError` for all $m \ge 2$ (`paperFisherStdError_lt_trueFisherStdError`).
-/

public section

namespace Papers.arxiv_2202_05125

open Filter Topology MeasureTheory

/-! ### 1. Exponential HVG Degree Distribution for Uncorrelated Continuous Series -/

/-- Exponential decay rate $\mu_c = \ln(3/2)$ for uncorrelated continuous series. -/
noncomputable def expHvgDecayRate : ℝ := Real.log (3 / 2)
/-- Definitional unfolding of `expHvgDecayRate`. -/
theorem expHvgDecayRate_def : expHvgDecayRate = Real.log (3 / 2) := by rfl
/-- Positivity $\mu_c = \ln(3/2) > 0$. -/
theorem expHvgDecayRate_pos : 0 < expHvgDecayRate := Real.log_pos (by norm_num)

/-- Exponential HVG degree distribution $P(k) = \frac{1}{3}(2/3)^{k-2}$ ($k \ge 2$). -/
noncomputable def expHvgDegreeProb (k : ℕ) : ℝ := (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k - 2)
/-- Definitional unfolding of `expHvgDegreeProb`. -/
theorem expHvgDegreeProb_def (k : ℕ) :
    expHvgDegreeProb k = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k - 2) := by rfl

@[simp] theorem expHvgDegreeProb_add_two (r : ℕ) :
    expHvgDegreeProb (r + 2) = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by simp [expHvgDegreeProb]

/-- Positivity of `expHvgDegreeProb k`. -/
theorem expHvgDegreeProb_pos (k : ℕ) : 0 < expHvgDegreeProb k := by
  rw [expHvgDegreeProb_def]; positivity

/-- Exponential form $P(k) = \frac{1}{3} e^{-\mu_c (k - 2)}$ for $k \ge 2$. -/
theorem expHvgDegreeProb_eq_exp {k : ℕ} (hk : 2 ≤ k) :
    expHvgDegreeProb k = (1 / 3 : ℝ) * Real.exp (-expHvgDecayRate * ((k : ℝ) - 2)) := by
  rw [expHvgDegreeProb_def, expHvgDecayRate_def]
  have hlog : -Real.log (3 / 2 : ℝ) = Real.log (2 / 3 : ℝ) := by
    rw [← Real.log_inv (3 / 2 : ℝ)]; norm_num
  have hcast : ((k : ℝ) - 2) = ((k - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hk]; norm_num
  rw [hlog, hcast, mul_comm (Real.log (2 / 3 : ℝ)), Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- Normalization $\sum_{k=2}^\infty P(k) = 1$ of `expHvgDegreeProb`. -/
theorem tsum_expHvgDegreeProb : ∑' k : ℕ, expHvgDegreeProb (k + 2) = 1 := by
  simp only [expHvgDegreeProb_add_two]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Exact mean degree $\sum_{k=2}^\infty k P(k) = 4$ of `expHvgDegreeProb`. -/
theorem tsum_mean_expHvgDegreeProb :
    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * expHvgDegreeProb (k + 2) = 4 := by
  have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hkgeom := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have hrew : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * expHvgDegreeProb (k + 2)) =
      fun k : ℕ ↦ (1 / 3 : ℝ) * ((k : ℝ) * (2 / 3 : ℝ) ^ k) + (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
    ext k; simp only [expHvgDegreeProb_add_two, Nat.cast_add, Nat.cast_ofNat]; ring
  rw [hrew, (hkgeom.summable.mul_left _).tsum_add (hgeom.mul_left _), tsum_mul_left,
    tsum_mul_left, hkgeom.tsum_eq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private noncomputable def poissonMixtureAntideriv (r : ℕ) (u : ℝ) : ℝ :=
  -(1 - u) ^ 3 * ∑ j ∈ Finset.range (r + 1),
    ((2 : ℝ) ^ r / ((3 : ℝ) ^ (r + 1 - j) * (j.factorial : ℝ))) * (-Real.log (1 - u)) ^ j

private lemma sum_range_sub_prev (b : ℕ → ℝ) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (b j - (if j = 0 then 0 else b (j - 1))) = b r := by
  induction r with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp

private lemma hasDerivAt_poissonMixtureAntideriv {r : ℕ} {u : ℝ} (hu : u < 1) :
    HasDerivAt (poissonMixtureAntideriv r)
      (((-2 * Real.log (1 - u)) ^ r / (r.factorial : ℝ)) * (1 - u) ^ 2) u := by
  have h1u_ne : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu)
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
  have hcube : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 3) (3 * (1 - u) ^ 2) u := by
    convert (hsub.pow 3).neg using 1; ring
  have hneglog : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) ((1 - u)⁻¹) u := by
    convert ((Real.hasDerivAt_log h1u_ne).comp u hsub).neg using 1; · rfl
    · field_simp
  let c : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ r / ((3 : ℝ) ^ (r + 1 - j) * (j.factorial : ℝ))
  let term : ℕ → ℝ → ℝ := fun j x ↦ c j * (-Real.log (1 - x)) ^ j
  let term' : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else c j * (j : ℝ) * (-Real.log (1 - u)) ^ (j - 1) * (1 - u)⁻¹
  have hterm : ∀ j ∈ Finset.range (r + 1), HasDerivAt (term j) (term' j) u := by
    intro j _; cases j with
    | zero => simp only [term, term', pow_zero, mul_one, ↓reduceIte]; exact hasDerivAt_const u (c 0)
    | succ m =>
      simp only [term, term', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ((hneglog.pow (m + 1)).const_mul (c (m + 1))).congr_deriv (by
        simp only [Nat.add_sub_cancel]; ring)
  refine (hcube.mul (HasDerivAt.fun_sum hterm)).congr_deriv ?_
  have hmul_sum : -(1 - u) ^ 3 * (∑ j ∈ Finset.range (r + 1), term' j) =
      ∑ j ∈ Finset.range (r + 1), (if j = 0 then 0
        else -(1 - u) ^ 2 * (c j * (j : ℝ)) * (-Real.log (1 - u)) ^ (j - 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with | zero => simp [term'] | succ m =>
      simp only [term', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpow1u : (1 - u) ^ 3 * (1 - u)⁻¹ = (1 - u) ^ 2 := by field_simp
      rw [← hpow1u]; ring
  let b : ℕ → ℝ := fun j ↦
    ((2 : ℝ) ^ r / ((3 : ℝ) ^ (r - j) * (j.factorial : ℝ))) * (-Real.log (1 - u)) ^ j * (1 - u) ^ 2
  have htele : ∀ j ∈ Finset.range (r + 1), 3 * (1 - u) ^ 2 * term j u +
      (if j = 0 then 0 else -(1 - u) ^ 2 * (c j * (j : ℝ)) * (-Real.log (1 - u)) ^ (j - 1)) =
      b j - (if j = 0 then 0 else b (j - 1)) := by
    intro j hj; have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow3 : (3 : ℝ) ^ (r + 1 - j) = 3 * (3 : ℝ) ^ (r - j) := by
      have : r + 1 - j = (r - j) + 1 := by omega
      rw [this, pow_succ']
    have h3ne : (3 : ℝ) ^ (r - j) ≠ 0 := by positivity
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfirst : 3 * (1 - u) ^ 2 * term j u = b j := by simp only [term, c, b, hpow3]; field_simp
    rw [hfirst]; cases j with | zero => simp | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac_succ : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hpow_succ : r + 1 - (m + 1) = r - m := by omega
      have hsec :
          -(1 - u) ^ 2 * (c (m + 1) * ((m + 1 : ℕ) : ℝ)) * (-Real.log (1 - u)) ^ m = -b m := by
        simp only [c, b, hpow_succ, hfac_succ]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3m : (3 : ℝ) ^ (r - m) ≠ 0 := by positivity
        have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp
      rw [hsec]; ring
  calc 3 * (1 - u) ^ 2 * (∑ j ∈ Finset.range (r + 1), term j u) +
        -(1 - u) ^ 3 * (∑ j ∈ Finset.range (r + 1), term' j)
      = ∑ j ∈ Finset.range (r + 1), (3 * (1 - u) ^ 2 * term j u + (if j = 0 then 0
          else -(1 - u) ^ 2 * (c j * (j : ℝ)) * (-Real.log (1 - u)) ^ (j - 1))) := by
          rw [hmul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range (r + 1), (b j - (if j = 0 then 0 else b (j - 1))) :=
          Finset.sum_congr rfl htele
    _ = b r := sum_range_sub_prev b r
    _ = ((-2 * Real.log (1 - u)) ^ r / (r.factorial : ℝ)) * (1 - u) ^ 2 := by
          simp only [b, Nat.sub_self, pow_zero, one_mul]
          have hneg2 : (-2 * Real.log (1 - u)) ^ r = (2 : ℝ) ^ r * (-Real.log (1 - u)) ^ r := by
            have : -2 * Real.log (1 - u) = 2 * (-Real.log (1 - u)) := by ring
            rw [this, mul_pow]
          rw [hneg2]; field_simp

private lemma tendsto_pow_neg_log_mul_pow_zero {j k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun u : ℝ ↦ (1 - u) ^ k * (-Real.log (1 - u)) ^ j) (𝓝[<] 1) (𝓝 0) := by
  have hinv : Tendsto (fun u : ℝ ↦ (1 - u)⁻¹) (𝓝[<] 1) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h0 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1); exact sub_pos.mpr hu
  have hcomp := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp hinv
  have hprod : Tendsto (fun u : ℝ ↦ (1 - u) ^ (k - 1) *
      ((Real.log (1 - u)⁻¹) ^ j / (1 * (1 - u)⁻¹ + 0))) (𝓝[<] 1) (𝓝 0) := by
    cases k with | zero => omega | succ m =>
      simp only [Nat.add_sub_cancel]; cases m with
      | zero => simp only [pow_zero, one_mul] at *; exact hcomp
      | succ d =>
        have h0 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (d + 1)) (𝓝 1) (𝓝 ((1 - 1) ^ (d + 1))) :=
          (tendsto_const_nhds.sub tendsto_id).pow (d + 1)
        simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow] at h0
        simpa using (h0.mono_left nhdsWithin_le_nhds).mul hcomp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu)
  have hk_eq : (1 - u) ^ k = (1 - u) ^ (k - 1) * (1 - u) := by
    cases k with | zero => omega | succ m => simp [pow_succ]
  simp only [Real.log_inv, one_mul, add_zero]; rw [hk_eq]; field_simp

private lemma tendsto_finset_sum_nhds {α : Type*} {l : Filter α} {s : Finset ℕ}
    {g : ℕ → α → ℝ} {L : ℕ → ℝ} (h : ∀ j ∈ s, Tendsto (g j) l (𝓝 (L j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, g j x) l (𝓝 (∑ j ∈ s, L j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Exact Luque et al. (2009) Poisson-mixture integral derivation: for every $r \in \mathbb{N}$,
$\int_0^1 \frac{(-2\ln(1-u))^r}{r!}(1-u)^2\,du = \frac{1}{3}(2/3)^r$. -/
theorem integral_poisson_mixture_expHvg (r : ℕ) :
    ∫ u in (0 : ℝ)..1, (((-2 * Real.log (1 - u)) ^ r / (r.factorial : ℝ)) * (1 - u) ^ 2) =
      (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
  let f : ℝ → ℝ := fun u ↦ ((-2 * Real.log (1 - u)) ^ r / (r.factorial : ℝ)) * (1 - u) ^ 2
  have hlim0 : Tendsto (poissonMixtureAntideriv r) (𝓝[>] 0) (𝓝 (poissonMixtureAntideriv r 0)) := by
    have hcont : ContinuousAt (poissonMixtureAntideriv r) 0 := by
      unfold poissonMixtureAntideriv
      refine (((continuousAt_const.sub continuousAt_id).pow 3).neg).mul ?_
      change Tendsto (fun x ↦ ∑ j ∈ Finset.range (r + 1), _) (𝓝 0)
        (𝓝 (∑ j ∈ Finset.range (r + 1), _))
      exact tendsto_finset_sum_nhds fun j _ ↦ (((Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.sub continuousAt_id)).neg.pow j).const_mul _
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (poissonMixtureAntideriv r) (𝓝[<] 1) (𝓝 0) := by
    have hsum_lim : Tendsto (fun u : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
        -((2 : ℝ) ^ r / ((3 : ℝ) ^ (r + 1 - j) * (j.factorial : ℝ))) *
          ((1 - u) ^ 3 * (-Real.log (1 - u)) ^ j)) (𝓝[<] 1) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (r + 1), (0 : ℝ) := by simp
      rw [h0]; exact tendsto_finset_sum_nhds fun j _ ↦ by
        simpa using (tendsto_pow_neg_log_mul_pow_zero (j := j) (k := 3) (by decide)).const_mul
          (-((2 : ℝ) ^ r / ((3 : ℝ) ^ (r + 1 - j) * (j.factorial : ℝ))))
    refine hsum_lim.congr fun u ↦ ?_
    simp only [poissonMixtureAntideriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · have hf1 : f 1 = 0 := by simp [f]
      rw [ContinuousWithinAt, hf1]
      have hsub : nhdsWithin (1 : ℝ) (Set.Icc 0 1) ≤ (𝓝[<] (1 : ℝ)) ⊔ pure 1 := by
        have hset : Set.Icc (0 : ℝ) 1 ⊆ Set.Iio 1 ∪ {1} := fun x hx ↦
          (eq_or_lt_of_le hx.2).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)
        exact (nhdsWithin_mono (1 : ℝ) hset).trans
          (le_of_eq (by rw [nhdsWithin_union, nhdsWithin_singleton]))
      refine Tendsto.mono_left (Tendsto.sup ?_ (hf1 ▸ tendsto_pure_nhds f 1)) hsub
      have hlim := (tendsto_pow_neg_log_mul_pow_zero (j := r) (k := 2) (by decide)).const_mul
        ((2 : ℝ) ^ r / (r.factorial : ℝ))
      rw [mul_zero] at hlim; refine hlim.congr fun x ↦ ?_
      have hneg2 : (-2 * Real.log (1 - x)) ^ r = (2 : ℝ) ^ r * (-Real.log (1 - x)) ^ r := by
        have : -2 * Real.log (1 - x) = 2 * (-Real.log (1 - x)) := by ring
        rw [this, mul_pow]
      simp only [f, hneg2]; ring
    · exact ((((continuousAt_const.mul ((Real.continuousAt_log (sub_ne_zero.mpr
        (ne_of_gt hu1))).comp (continuousAt_const.sub continuousAt_id))).pow r).div_const _).mul
        ((continuousAt_const.sub continuousAt_id).pow 2)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hu ↦ hasDerivAt_poissonMixtureAntideriv hu.2) hint hlim0 hlim1]
  have hval0 : poissonMixtureAntideriv r 0 = -(1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
    simp only [poissonMixtureAntideriv, sub_zero, one_pow, Real.log_one, neg_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
    have hzero_sum : ∑ k ∈ Finset.range r,
        ((2 : ℝ) ^ r / ((3 : ℝ) ^ (r + 1 - (k + 1)) * ((k + 1).factorial : ℝ))) *
          (0 : ℝ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hzero_sum, zero_add, pow_succ, div_pow]; field_simp
  rw [hval0]; ring

/-! ### 2. Hurst Exponent, Fractal Dimension, and Selection of $\gamma = 3$ -/

/-- The HVG degree exponent $\gamma_{\mathrm{fBm}}(H) = 3 - 2H$ for fractional Brownian motion. -/
def fbmDegreeExponent (H : ℝ) : ℝ := 3 - 2 * H
/-- Definitional unfolding of `fbmDegreeExponent`. -/
theorem fbmDegreeExponent_def (H : ℝ) : fbmDegreeExponent H = 3 - 2 * H := by rfl

/-- The HVG degree exponent $\gamma_{\mathrm{fGn}}(H) = 5 - 2H$ for fractional Gaussian noise. -/
def fgnDegreeExponent (H : ℝ) : ℝ := 5 - 2 * H
/-- Definitional unfolding of `fgnDegreeExponent`. -/
theorem fgnDegreeExponent_def (H : ℝ) : fgnDegreeExponent H = 5 - 2 * H := by rfl

/-- The fractal (Hausdorff) dimension $D_f = 2 - H$ of a self-affine profile. -/
def selfAffineFractalDim (H : ℝ) : ℝ := 2 - H
/-- Definitional unfolding of `selfAffineFractalDim`. -/
theorem selfAffineFractalDim_def (H : ℝ) : selfAffineFractalDim H = 2 - H := by rfl

/-- Relation $\gamma_{\mathrm{fBm}} = 2 D_f - 1$ in terms of $D_f$. -/
theorem fbmDegreeExponent_eq_fractalDim (H : ℝ) :
    fbmDegreeExponent H = 2 * selfAffineFractalDim H - 1 := by
  rw [fbmDegreeExponent_def, selfAffineFractalDim_def]; ring

/-- Relation $\gamma_{\mathrm{fGn}} = 2 D_f + 1$ in terms of $D_f$. -/
theorem fgnDegreeExponent_eq_fractalDim (H : ℝ) :
    fgnDegreeExponent H = 2 * selfAffineFractalDim H + 1 := by
  rw [fgnDegreeExponent_def, selfAffineFractalDim_def]; ring

/-- Characterization $D_f = 1 \iff H = 1$. -/
theorem selfAffineFractalDim_eq_one_iff (H : ℝ) : selfAffineFractalDim H = 1 ↔ H = 1 := by
  rw [selfAffineFractalDim_def]; constructor <;> intro h <;> linarith

/-- When $D_f = 1$, the fBm candidate exponent is $\gamma_{\mathrm{fBm}} = 1$. -/
theorem fbmDegreeExponent_of_fractalDim_one {H : ℝ} (hD : selfAffineFractalDim H = 1) :
    fbmDegreeExponent H = 1 := by rw [fbmDegreeExponent_eq_fractalDim, hD]; norm_num

/-- When $D_f = 1$, the fGn candidate exponent is $\gamma_{\mathrm{fGn}} = 3$. -/
theorem fgnDegreeExponent_of_fractalDim_one {H : ℝ} (hD : selfAffineFractalDim H = 1) :
    fgnDegreeExponent H = 3 := by rw [fgnDegreeExponent_eq_fractalDim, hD]; norm_num

/-- For $\gamma = 1$, the truncated first moment $\sum_{k=2}^N k \cdot k^{-1}$ equals $N - 1$. -/
theorem sum_powerLaw_first_moment_gamma_one {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ)) = (N : ℝ) - 1 := by
  have hterm : ∀ k ∈ Finset.Icc 2 N, (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ)) = (1 : ℝ) := by
    intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega)]
  push_cast; ring

/-- Divergence of $\sum_{k=2}^N k \cdot k^{-1}$ to $+\infty$ as $N \to \infty$. -/
theorem tendsto_sum_powerLaw_first_moment_gamma_one :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ))) atTop atTop := by
  refine Tendsto.congr' ?_
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (sum_powerLaw_first_moment_gamma_one hN).symm

/-- Boundedness of the truncated first moment rules out $\gamma = 1$ and uniquely selects
$\gamma = 3$ among the $D_f = 1$ candidates $\gamma \in \{1, 3\}$. -/
theorem select_fgn_exponent_of_bounded_moments {gamma : ℝ} (hcand : gamma = 1 ∨ gamma = 3)
    (hbound : ∃ B : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (k : ℝ) ^ (-gamma) ≤ B) :
    gamma = 3 := by
  rcases hcand with rfl | rfl
  · exfalso; rcases hbound with ⟨B, hB⟩; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B + 1)
    have hle := hB (max 2 N₀) (le_max_left 2 N₀)
    rw [sum_powerLaw_first_moment_gamma_one (le_max_left 2 N₀)] at hle
    have hgt : B + 1 < ((max 2 N₀ : ℕ) : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 2 N₀))
    linarith
  · rfl

/-! ### 3. Power-Law Degree Moments via the Riemann Zeta Function -/

/-- Normalized discrete power-law degree distribution $P(k) = k^{-\gamma} / (\zeta(\gamma) - 1)$
supported on $k \ge 2$ for $\gamma > 1$. -/
noncomputable def powerLawDegreeProb (gamma : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-gamma) / ((riemannZeta (gamma : ℂ)).re - 1)
/-- Definitional unfolding of `powerLawDegreeProb`. -/
theorem powerLawDegreeProb_def (gamma : ℝ) (k : ℕ) :
    powerLawDegreeProb gamma k = (k : ℝ) ^ (-gamma) / ((riemannZeta (gamma : ℂ)).re - 1) := by rfl

private lemma summable_nat_add_rpow_neg {s : ℝ} (hs : 1 < s) (kMin : ℕ) :
    Summable (fun n : ℕ ↦ ((n + kMin : ℕ) : ℝ) ^ (-s)) :=
  ((Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective kMin)).congr
    fun _ ↦ by dsimp; rw [Real.rpow_neg (Nat.cast_nonneg _)]

private lemma riemannZeta_re_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have hcast : (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ Complex.ofReal s) =
      fun n : ℕ ↦ Complex.ofReal (((n + 1 : ℕ) : ℝ) ^ (-s)) := by
    ext n; rw [← Nat.cast_add_one]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (le_of_lt hpos), ← Complex.ofReal_one,
      ← Complex.ofReal_div, Real.rpow_neg (le_of_lt hpos), one_div]
  rw [hcast]
  have hsumC := Complex.summable_ofReal.mpr (summable_nat_add_rpow_neg hs 1)
  exact (Complex.reCLM.hasSum hsumC.hasSum).tsum_eq.symm

/-- For $\gamma > 1$, $\sum_{k=2}^\infty k^{-\gamma} = \zeta(\gamma) - 1$. -/
theorem tsum_nat_add_two_rpow_neg {gamma : ℝ} (hgamma : 1 < gamma) :
    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-gamma) = (riemannZeta (gamma : ℂ)).re - 1 := by
  rw [riemannZeta_re_eq_tsum hgamma, (summable_nat_add_rpow_neg hgamma 1).tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, Real.one_rpow]
  have hshift : (fun k : ℕ ↦ ((k + 1 + 1 : ℕ) : ℝ) ^ (-gamma)) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (-gamma) := by ext k; rfl
  rw [hshift]; ring

/-- Positivity $\zeta(\gamma) - 1 > 0$ for $\gamma > 1$. -/
theorem riemannZeta_re_sub_one_pos {gamma : ℝ} (hgamma : 1 < gamma) :
    0 < (riemannZeta (gamma : ℂ)).re - 1 := by
  rw [← tsum_nat_add_two_rpow_neg hgamma]
  exact (summable_nat_add_rpow_neg hgamma 2).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Normalization $\sum_{k=2}^\infty P(k) = 1$ of `powerLawDegreeProb` for $\gamma > 1$. -/
theorem tsum_powerLawDegreeProb {gamma : ℝ} (hgamma : 1 < gamma) :
    ∑' k : ℕ, powerLawDegreeProb gamma (k + 2) = 1 := by
  simp only [powerLawDegreeProb_def]
  rw [tsum_div_const, tsum_nat_add_two_rpow_neg hgamma,
    div_self (ne_of_gt (riemannZeta_re_sub_one_pos hgamma))]

/-- Exact mean degree $\langle k \rangle = (\zeta(\gamma - 1) - 1) / (\zeta(\gamma) - 1)$ for
$\gamma > 2$. -/
theorem tsum_mean_powerLawDegreeProb {gamma : ℝ} (hgamma : 2 < gamma) :
    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * powerLawDegreeProb gamma (k + 2) =
      ((riemannZeta ((gamma - 1 : ℝ) : ℂ)).re - 1) / ((riemannZeta (gamma : ℂ)).re - 1) := by
  have hterm : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * powerLawDegreeProb gamma (k + 2)) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (-(gamma - 1)) / ((riemannZeta (gamma : ℂ)).re - 1) := by
    ext k; simp only [powerLawDegreeProb_def]
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', ← Real.rpow_one_add' (le_of_lt hpos) (by linarith)]; congr 2; ring
  rw [hterm, tsum_div_const, tsum_nat_add_two_rpow_neg (by linarith : 1 < gamma - 1)]

/-- Exact second moment $\langle k^2 \rangle = (\zeta(\gamma - 2) - 1) / (\zeta(\gamma) - 1)$
for $\gamma > 3$. -/
theorem tsum_second_moment_powerLawDegreeProb {gamma : ℝ} (hgamma : 3 < gamma) :
    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * powerLawDegreeProb gamma (k + 2) =
      ((riemannZeta ((gamma - 2 : ℝ) : ℂ)).re - 1) / ((riemannZeta (gamma : ℂ)).re - 1) := by
  have hterm : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 2 * powerLawDegreeProb gamma (k + 2)) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (-(gamma - 2)) / ((riemannZeta (gamma : ℂ)).re - 1) := by
    ext k; simp only [powerLawDegreeProb_def]
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hsq : ((k + 2 : ℕ) : ℝ) ^ 2 = ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) := by norm_cast
    rw [mul_div_assoc', hsq, ← Real.rpow_add hpos]; congr 2; ring
  rw [hterm, tsum_div_const, tsum_nat_add_two_rpow_neg (by linarith : 1 < gamma - 2)]

/-- Degree variance $\sigma_k^2 = \langle k^2 \rangle - \langle k \rangle^2$. -/
noncomputable def powerLawDegreeVariance (gamma : ℝ) : ℝ :=
  (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * powerLawDegreeProb gamma (k + 2)) -
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * powerLawDegreeProb gamma (k + 2)) ^ 2
/-- Definitional unfolding of `powerLawDegreeVariance`. -/
theorem powerLawDegreeVariance_def (gamma : ℝ) :
    powerLawDegreeVariance gamma =
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * powerLawDegreeProb gamma (k + 2)) -
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * powerLawDegreeProb gamma (k + 2)) ^ 2 := by rfl

/-- Exact closed-form degree variance (Section III.A) in terms of $\zeta(\gamma)$,
$\zeta(\gamma - 1)$, and $\zeta(\gamma - 2)$ for $\gamma > 3$. -/
theorem powerLawDegreeVariance_eq {gamma : ℝ} (hgamma : 3 < gamma) :
    powerLawDegreeVariance gamma =
      ((riemannZeta ((gamma - 2 : ℝ) : ℂ)).re * ((riemannZeta (gamma : ℂ)).re - 1) -
          (riemannZeta ((gamma - 1 : ℝ) : ℂ)).re * ((riemannZeta ((gamma - 1 : ℝ) : ℂ)).re - 2) -
          (riemannZeta (gamma : ℂ)).re) / ((riemannZeta (gamma : ℂ)).re - 1) ^ 2 := by
  rw [powerLawDegreeVariance_def, tsum_second_moment_powerLawDegreeProb hgamma,
    tsum_mean_powerLawDegreeProb (by linarith : 2 < gamma)]
  have hden : (riemannZeta (gamma : ℂ)).re - 1 ≠ 0 :=
    ne_of_gt (riemannZeta_re_sub_one_pos (by linarith : 1 < gamma))
  field_simp; ring

private lemma tendsto_sub_const_nhdsGT (a c : ℝ) :
    Tendsto (fun x : ℝ ↦ x - c) (𝓝[>] a) (𝓝[>] (a - c)) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · exact (tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x); change a - c < x - c; linarith

/-- Divergence of the second degree moment $\langle k^2 \rangle$ to $+\infty$ as
$\gamma \to 3^+$. -/
theorem tendsto_second_moment_powerLawDegreeProb_nhdsGT_three :
    Tendsto
      (fun gamma : ℝ ↦ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * powerLawDegreeProb gamma (k + 2))
      (𝓝[>] 3) atTop := by
  have hshift : Tendsto (fun gamma : ℝ ↦ gamma - 2) (𝓝[>] 3) (𝓝[>] 1) := by
    have h1 : (3 : ℝ) - 2 = 1 := by norm_num
    rw [← h1]; exact tendsto_sub_const_nhdsGT 3 2
  have hsub_pos : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    have h0 : (1 : ℝ) - 1 = 0 := by norm_num
    rw [← h0]; exact tendsto_sub_const_nhdsGT 1 1
  have htsum_inf : Tendsto (fun s : ℝ ↦ ∑' n : ℕ, 1 / (n : ℝ) ^ s) (𝓝[>] 1) atTop := by
    refine (Tendsto.pos_mul_atTop zero_lt_one tendsto_sub_mul_tsum_nat_rpow
      (Tendsto.inv_tendsto_nhdsGT_zero hsub_pos)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
    change ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s) * (s - 1)⁻¹ = ∑' n : ℕ, 1 / (n : ℝ) ^ s
    field_simp
  have hnum :
      Tendsto (fun gamma : ℝ ↦ (riemannZeta ((gamma - 2 : ℝ) : ℂ)).re - 1) (𝓝[>] 3) atTop := by
    refine ((htsum_inf.comp hshift).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with gamma (hgamma : 3 < gamma)
    have hs : 1 < gamma - 2 := by linarith
    have hs0 : gamma - 2 ≠ 0 := by linarith
    have hsum_nat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (gamma - 2)) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr hs
    have hsum_shift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (gamma - 2)) :=
      hsum_nat.comp_injective (add_left_injective 1)
    rw [Function.comp_apply, riemannZeta_re_eq_tsum hs,
      (summable_nat_add_rpow_neg hs 1).tsum_eq_zero_add,
      hsum_nat.tsum_eq_zero_add, hsum_shift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Real.zero_rpow hs0, div_zero, zero_add, Nat.cast_one,
      Real.one_rpow, div_one]
    have hterm : (fun n : ℕ ↦ 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ (gamma - 2)) =
        fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) ^ (-(gamma - 2)) := by
      ext n; rw [one_div, ← Real.rpow_neg (by positivity)]
    rw [hterm]; ring
  have hden_pos : 0 < (riemannZeta (3 : ℂ)).re - 1 :=
    riemannZeta_re_sub_one_pos (by norm_num : (1 : ℝ) < 3)
  have hden_inv : Tendsto (fun gamma : ℝ ↦ ((riemannZeta (gamma : ℂ)).re - 1)⁻¹)
      (𝓝[>] 3) (𝓝 (((riemannZeta (3 : ℂ)).re - 1)⁻¹)) := by
    have hc : ContinuousAt (fun gamma : ℝ ↦ (riemannZeta (gamma : ℂ)).re - 1) 3 :=
      (Complex.continuous_re.continuousAt.comp ((differentiableAt_riemannZeta
        (by norm_num)).continuousAt.comp
        (Complex.continuous_ofReal.continuousAt (x := (3 : ℝ))))).sub continuousAt_const
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).inv₀ (ne_of_gt hden_pos)
  refine (Tendsto.pos_mul_atTop (inv_pos.mpr hden_pos) hden_inv hnum).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with gamma (hgamma : 3 < gamma)
  rw [tsum_second_moment_powerLawDegreeProb hgamma, div_eq_inv_mul]

/-! ### 4. Hurwitz Zeta Log-Likelihood, MLE, Fisher Error, and Continuous Approximation -/

/-- The Hurwitz zeta tail $\zeta(\gamma, k_{\min}) = \sum_{n=0}^\infty (n + k_{\min})^{-\gamma}$
for $\gamma > 1$ and $k_{\min} \ge 1$. -/
noncomputable def hurwitzZetaTail (gamma : ℝ) (kMin : ℕ) : ℝ :=
  ∑' n : ℕ, ((n + kMin : ℕ) : ℝ) ^ (-gamma)
/-- Definitional unfolding of `hurwitzZetaTail`. -/
theorem hurwitzZetaTail_def (gamma : ℝ) (kMin : ℕ) :
    hurwitzZetaTail gamma kMin = ∑' n : ℕ, ((n + kMin : ℕ) : ℝ) ^ (-gamma) := by rfl

/-- Positivity $\zeta(\gamma, k_{\min}) > 0$ for $\gamma > 1$ and $k_{\min} \ge 1$. -/
theorem hurwitzZetaTail_pos {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ} (hk : 1 ≤ kMin) :
    0 < hurwitzZetaTail gamma kMin :=
  (summable_nat_add_rpow_neg hgamma kMin).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Identity $\zeta(\gamma, 1) = \mathrm{Re}\,\zeta(\gamma)$ for $\gamma > 1$. -/
theorem hurwitzZetaTail_one_eq_riemannZeta {gamma : ℝ} (hgamma : 1 < gamma) :
    hurwitzZetaTail gamma 1 = (riemannZeta (gamma : ℂ)).re := (riemannZeta_re_eq_tsum hgamma).symm

/-- Connection to Mathlib's `HurwitzZeta.hurwitzZeta`: $\zeta(\gamma, 1) =
\mathrm{Re}(\mathrm{HurwitzZeta.hurwitzZeta}\;0\;\gamma)$ for $\gamma > 1$. -/
theorem hurwitzZetaTail_one_eq_hurwitzZeta_zero {gamma : ℝ} (hgamma : 1 < gamma) :
    hurwitzZetaTail gamma 1 = (HurwitzZeta.hurwitzZeta 0 (gamma : ℂ)).re := by
  rw [hurwitzZetaTail_one_eq_riemannZeta hgamma, HurwitzZeta.hurwitzZeta_zero]

/-- Identity $\zeta(\gamma, 2) = \mathrm{Re}\,\zeta(\gamma) - 1$ for $\gamma > 1$. -/
theorem hurwitzZetaTail_two_eq_riemannZeta_sub_one {gamma : ℝ} (hgamma : 1 < gamma) :
    hurwitzZetaTail gamma 2 = (riemannZeta (gamma : ℂ)).re - 1 := tsum_nat_add_two_rpow_neg hgamma

private lemma summable_log_pow_mul_nat_add_rpow_neg {s : ℝ} (hs : 1 < s) (p kMin : ℕ) :
    Summable (fun n : ℕ ↦
      (Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-s)) := by
  let eps : ℝ := (s - 1) / 2
  have heps : 0 < eps := by simp only [eps]; linarith
  have hs1 : 1 < s - eps := by simp only [eps]; linarith
  have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ p / x ^ eps) atTop (𝓝 0) := by
    cases p with
    | zero =>
      simp only [pow_zero, one_div]; exact tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop heps)
    | succ m =>
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 (m + 1) one_ne_zero
      have hcomp := (h1.comp (tendsto_rpow_atTop heps)).const_mul ((eps⁻¹) ^ (m + 1))
      rw [mul_zero] at hcomp; refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have heps_ne : eps ≠ 0 := ne_of_gt heps
      simp only [Function.comp_apply, one_mul, add_zero, Real.log_rpow hx0, mul_pow]
      rw [mul_div_assoc', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ heps_ne, one_pow, one_mul]
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖(Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-s)‖ ≤
        ((n + kMin : ℕ) : ℝ) ^ (-(s - eps)) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + kMin : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat kMin)
    filter_upwards [(hlim.comp hnat).eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      hnat.eventually (eventually_gt_atTop (1 : ℝ))] with n hn1 hn2
    have hpos : (0 : ℝ) < ((n + kMin : ℕ) : ℝ) := lt_trans zero_lt_one hn2
    have hlog_nonneg : 0 ≤ Real.log ((n + kMin : ℕ) : ℝ) := Real.log_nonneg (le_of_lt hn2)
    have hdiv_lt : (Real.log ((n + kMin : ℕ) : ℝ)) ^ p / ((n + kMin : ℕ) : ℝ) ^ eps < 1 := by
      have hnorm : |(Real.log ((n + kMin : ℕ) : ℝ)) ^ p| / |((n + kMin : ℕ) : ℝ) ^ eps| < 1 := by
        simpa [Real.dist_eq, abs_div] using hn1
      rwa [abs_of_nonneg (by positivity), abs_of_pos (Real.rpow_pos_of_pos hpos eps)] at hnorm
    have hpow_le : (Real.log ((n + kMin : ℕ) : ℝ)) ^ p ≤ ((n + kMin : ℕ) : ℝ) ^ eps :=
      ((div_lt_one (Real.rpow_pos_of_pos hpos eps)).mp hdiv_lt).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc (Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-s)
        ≤ ((n + kMin : ℕ) : ℝ) ^ eps * ((n + kMin : ℕ) : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = ((n + kMin : ℕ) : ℝ) ^ (-(s - eps)) := by rw [← Real.rpow_add hpos]; congr 1; ring
  refine Summable.of_norm_bounded_eventually (summable_nat_add_rpow_neg hs1 kMin) ?_
  rw [Nat.cofinite_eq_atTop]; exact hev

private lemma summable_neg_log_pow_mul_nat_add_rpow_neg {s : ℝ} (hs : 1 < s) (p kMin : ℕ) :
    Summable (fun n : ℕ ↦
      (-Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-s)) := by
  refine (summable_log_pow_mul_nat_add_rpow_neg hs p kMin).abs.of_norm_bounded fun n ↦ ?_
  have heq : ‖(-Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-s)‖ =
      ‖(Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-s)‖ := by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
  exact heq.le

private lemma hasDerivAt_rpow_neg_exp {c : ℝ} (hc : 0 < c) (gamma : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c ^ (-y)) (-Real.log c * c ^ (-gamma)) gamma := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log c * (-y)) (-Real.log c) gamma := by
    simpa using ((hasDerivAt_id gamma).neg.const_mul (Real.log c))
  refine (((Real.hasDerivAt_exp (Real.log c * (-gamma))).comp gamma h1).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, Real.rpow_def_of_pos hc]
  · rw [← Real.rpow_def_of_pos hc]; ring

private lemma hasDerivAt_tsum_neg_log_pow {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ}
    (hk : 1 ≤ kMin) (p : ℕ) :
    HasDerivAt (fun y : ℝ ↦
        ∑' n : ℕ, (-Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-y))
      (∑' n : ℕ,
        (-Real.log ((n + kMin : ℕ) : ℝ)) ^ (p + 1) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) gamma := by
  let s₀ : ℝ := (1 + gamma) / 2
  have hs₀ : 1 < s₀ := by simp only [s₀]; linarith
  have hmem : gamma ∈ Set.Ioi s₀ := by simp only [Set.mem_Ioi, s₀]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) ↦ (-Real.log ((n + kMin : ℕ) : ℝ)) ^ p * ((n + kMin : ℕ) : ℝ) ^ (-y))
    (g' := fun n (y : ℝ) ↦
      (-Real.log ((n + kMin : ℕ) : ℝ)) ^ (p + 1) * ((n + kMin : ℕ) : ℝ) ^ (-y))
    (u := fun n : ℕ ↦ (Real.log ((n + kMin : ℕ) : ℝ)) ^ (p + 1) * ((n + kMin : ℕ) : ℝ) ^ (-s₀))
    (summable_log_pow_mul_nat_add_rpow_neg hs₀ (p + 1) kMin)
    isOpen_Ioi isPreconnected_Ioi
    (fun n y _ ↦ ((hasDerivAt_rpow_neg_exp (by positivity) y).const_mul
      ((-Real.log ((n + kMin : ℕ) : ℝ)) ^ p)).congr_deriv (by rw [pow_succ']; ring))
    ?_ hmem (summable_neg_log_pow_mul_nat_add_rpow_neg hgamma p kMin) hmem
  intro n y hy
  have hge1 : (1 : ℝ) ≤ ((n + kMin : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + kMin)
  have hpos : (0 : ℝ) < ((n + kMin : ℕ) : ℝ) := by positivity
  have hlog : 0 ≤ Real.log ((n + kMin : ℕ) : ℝ) := Real.log_nonneg hge1
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hlog,
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hy.out])) (pow_nonneg hlog _)

/-- First derivative of $\zeta(\gamma, k_{\min})$ with respect to $\gamma > 1$. -/
theorem hasDerivAt_hurwitzZetaTail {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ} (hk : 1 ≤ kMin) :
    HasDerivAt (fun y ↦ hurwitzZetaTail y kMin)
      (∑' n : ℕ, -Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) gamma := by
  simpa [hurwitzZetaTail_def] using hasDerivAt_tsum_neg_log_pow hgamma hk 0

/-- Value of `deriv (fun y ↦ hurwitzZetaTail y kMin) gamma` for $\gamma > 1$. -/
theorem deriv_hurwitzZetaTail_eq {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ} (hk : 1 ≤ kMin) :
    deriv (fun y ↦ hurwitzZetaTail y kMin) gamma =
      ∑' n : ℕ, -Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma) :=
  (hasDerivAt_hurwitzZetaTail hgamma hk).deriv

/-- Strict negativity $\zeta'(\gamma, k_{\min}) < 0$ for $\gamma > 1$ and $k_{\min} \ge 1$. -/
theorem deriv_hurwitzZetaTail_neg {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ} (hk : 1 ≤ kMin) :
    deriv (fun y ↦ hurwitzZetaTail y kMin) gamma < 0 := by
  have hrew : (fun n : ℕ ↦ -Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) =
      fun n : ℕ ↦ -(Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) := by
    ext n; ring
  rw [deriv_hurwitzZetaTail_eq hgamma hk, hrew, tsum_neg, neg_lt_zero]
  have hsum : Summable (fun n : ℕ ↦
      Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) := by
    simpa using summable_log_pow_mul_nat_add_rpow_neg hgamma 1 kMin
  refine hsum.tsum_pos (fun n ↦ mul_nonneg (Real.log_nonneg (by
    exact_mod_cast (by omega : 1 ≤ n + kMin))) (by positivity)) 1 ?_
  have hgt1 : (1 : ℝ) < ((1 + kMin : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 1 + kMin)
  exact mul_pos (Real.log_pos hgt1) (by positivity)

/-- Second derivative of $\zeta(\gamma, k_{\min})$ with respect to $\gamma > 1$. -/
theorem hasDerivAt_deriv_hurwitzZetaTail {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ}
    (hk : 1 ≤ kMin) :
    HasDerivAt (deriv (fun y ↦ hurwitzZetaTail y kMin))
      (∑' n : ℕ, (Real.log ((n + kMin : ℕ) : ℝ)) ^ 2 * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) gamma := by
  have hcongr : deriv (fun y ↦ hurwitzZetaTail y kMin) =ᶠ[𝓝 gamma]
      fun y ↦ ∑' n : ℕ, (-Real.log ((n + kMin : ℕ) : ℝ)) ^ 1 * ((n + kMin : ℕ) : ℝ) ^ (-y) := by
    filter_upwards [eventually_gt_nhds hgamma] with y hy
    simp only [deriv_hurwitzZetaTail_eq hy hk, pow_one]
  simpa using (hasDerivAt_tsum_neg_log_pow hgamma hk 1).congr_of_eventuallyEq hcongr

/-- Value of `deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma` for $\gamma > 1$. -/
theorem deriv_deriv_hurwitzZetaTail_eq {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ}
    (hk : 1 ≤ kMin) :
    deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma =
      ∑' n : ℕ, (Real.log ((n + kMin : ℕ) : ℝ)) ^ 2 * ((n + kMin : ℕ) : ℝ) ^ (-gamma) :=
  (hasDerivAt_deriv_hurwitzZetaTail hgamma hk).deriv

/-- Strict positivity $\zeta''(\gamma, k_{\min}) > 0$ for $\gamma > 1$ and $k_{\min} \ge 1$. -/
theorem deriv_deriv_hurwitzZetaTail_pos {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ}
    (hk : 1 ≤ kMin) :
    0 < deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma := by
  rw [deriv_deriv_hurwitzZetaTail_eq hgamma hk]
  refine (summable_log_pow_mul_nat_add_rpow_neg hgamma 2 kMin).tsum_pos
    (fun _ ↦ by positivity) 1 ?_
  have hgt1 : (1 : ℝ) < ((1 + kMin : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 1 + kMin)
  have hlog : 0 < Real.log ((1 + kMin : ℕ) : ℝ) := Real.log_pos hgt1
  positivity

/-- Strict log-convexity $\zeta''/\zeta - (\zeta'/\zeta)^2 > 0$ for $\gamma > 1$ and
$k_{\min} \ge 1$. -/
theorem hurwitzZetaTail_strictLogConvex {gamma : ℝ} (hgamma : 1 < gamma) {kMin : ℕ}
    (hk : 1 ≤ kMin) :
    0 < deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma / hurwitzZetaTail gamma kMin -
      (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2 := by
  let z : ℝ := hurwitzZetaTail gamma kMin
  let dz : ℝ := deriv (fun y ↦ hurwitzZetaTail y kMin) gamma
  let ddz : ℝ := deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma
  let t : ℝ := dz / z
  have hz : 0 < z := hurwitzZetaTail_pos hgamma hk
  have hzne : z ≠ 0 := ne_of_gt hz
  let f : ℕ → ℝ := fun n ↦
    ((n + kMin : ℕ) : ℝ) ^ (-gamma) * (Real.log ((n + kMin : ℕ) : ℝ) + t) ^ 2
  have hs1_pos : Summable (fun n : ℕ ↦
      Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) := by
    simpa using summable_log_pow_mul_nat_add_rpow_neg hgamma 1 kMin
  have hs1 : Summable (fun n : ℕ ↦
      -Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) :=
    hs1_pos.neg.congr fun _ ↦ by ring
  have hs2 := summable_log_pow_mul_nat_add_rpow_neg hgamma 2 kMin
  have hs0 := summable_nat_add_rpow_neg hgamma kMin
  have hf_sum : Summable f :=
    (hs2.add ((hs1_pos.mul_left (2 * t)).add (hs0.mul_left (t ^ 2)))).congr fun n ↦ by
      simp only [f]; ring
  have htsum_eq : ∑' n : ℕ, f n = ddz - dz ^ 2 / z := by
    have hrew : f = fun n : ℕ ↦
        (Real.log ((n + kMin : ℕ) : ℝ)) ^ 2 * ((n + kMin : ℕ) : ℝ) ^ (-gamma) +
          ((-(2 * t)) * (-Real.log ((n + kMin : ℕ) : ℝ) * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) +
            t ^ 2 * ((n + kMin : ℕ) : ℝ) ^ (-gamma)) := by ext n; simp only [f]; ring
    rw [hrew, hs2.tsum_add ((hs1.mul_left (-(2 * t))).add (hs0.mul_left (t ^ 2))),
      (hs1.mul_left (-(2 * t))).tsum_add (hs0.mul_left (t ^ 2)), tsum_mul_left, tsum_mul_left,
      ← deriv_deriv_hurwitzZetaTail_eq hgamma hk, ← deriv_hurwitzZetaTail_eq hgamma hk,
      ← hurwitzZetaTail_def]
    change ddz + (-(2 * t) * dz + t ^ 2 * z) = ddz - dz ^ 2 / z; simp only [t]; field_simp; ring
  have hpos_sum : 0 < ∑' n : ℕ, f n := by
    by_cases h0 : Real.log ((0 + kMin : ℕ) : ℝ) + t = 0
    · refine hf_sum.tsum_pos (fun _ ↦ by positivity) 1 ?_
      have hlt : Real.log ((0 + kMin : ℕ) : ℝ) < Real.log ((1 + kMin : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : 0 + kMin < 1 + kMin))
      have hsq : 0 < (Real.log ((1 + kMin : ℕ) : ℝ) + t) ^ 2 := sq_pos_of_ne_zero (by linarith)
      simp only [f]; positivity
    · refine hf_sum.tsum_pos (fun _ ↦ by positivity) 0 ?_
      have hsq : 0 < (Real.log ((0 + kMin : ℕ) : ℝ) + t) ^ 2 := sq_pos_of_ne_zero h0
      simp only [f]; positivity
  rw [htsum_eq] at hpos_sum; change 0 < ddz / z - (dz / z) ^ 2
  have hrel : ddz / z - (dz / z) ^ 2 = (ddz - dz ^ 2 / z) / z := by field_simp
  rw [hrel]; exact div_pos hpos_sum hz

/-- Discrete power-law log-likelihood
$\mathcal{L}(\gamma) = -m \ln \zeta(\gamma, k_{\min}) - \gamma \sum_{i=1}^m \ln k_i$. -/
noncomputable def powerLawLogLik {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) (gamma : ℝ) : ℝ :=
  -(m : ℝ) * Real.log (hurwitzZetaTail gamma kMin) - gamma * ∑ i : Fin m, Real.log (k i : ℝ)
/-- Definitional unfolding of `powerLawLogLik`. -/
theorem powerLawLogLik_def {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) (gamma : ℝ) :
    powerLawLogLik k kMin gamma =
      -(m : ℝ) * Real.log (hurwitzZetaTail gamma kMin) -
        gamma * ∑ i : Fin m, Real.log (k i : ℝ) := by rfl

/-- Derivative of `powerLawLogLik` on $\gamma > 1$. -/
theorem hasDerivAt_powerLawLogLik {m : ℕ} (k : Fin m → ℕ) {kMin : ℕ} (hk : 1 ≤ kMin)
    {gamma : ℝ} (hgamma : 1 < gamma) :
    HasDerivAt (powerLawLogLik k kMin)
      (-(m : ℝ) * (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) -
        ∑ i : Fin m, Real.log (k i : ℝ)) gamma := by
  have hz : hurwitzZetaTail gamma kMin ≠ 0 := ne_of_gt (hurwitzZetaTail_pos hgamma hk)
  have hlog : HasDerivAt (fun y ↦ -(m : ℝ) * Real.log (hurwitzZetaTail y kMin))
      (-(m : ℝ) * (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin))
      gamma :=
    (((Real.hasDerivAt_log hz).comp gamma
      (hasDerivAt_hurwitzZetaTail hgamma hk)).const_mul (-(m : ℝ))).congr_deriv (by
        rw [deriv_hurwitzZetaTail_eq hgamma hk]; ring)
  exact hlog.sub (by simpa using (hasDerivAt_id gamma).mul_const (∑ i : Fin m, Real.log (k i : ℝ)))

/-- First derivative formula for `powerLawLogLik` on $\gamma > 1$. -/
theorem deriv_powerLawLogLik_eq {m : ℕ} (k : Fin m → ℕ) {kMin : ℕ} (hk : 1 ≤ kMin)
    {gamma : ℝ} (hgamma : 1 < gamma) :
    deriv (powerLawLogLik k kMin) gamma =
      -(m : ℝ) * (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) -
        ∑ i : Fin m, Real.log (k i : ℝ) :=
  (hasDerivAt_powerLawLogLik k hk hgamma).deriv

/-- First-order MLE condition: for $m \ge 1$,
$\mathcal{L}'(\hat{\gamma}) = 0 \iff \frac{\zeta'(\hat{\gamma}, k_{\min})}{\zeta(\hat{\gamma},
k_{\min})} = -\frac{1}{m}\sum_{i=1}^m \ln k_i$. -/
theorem deriv_powerLawLogLik_eq_zero_iff {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) {kMin : ℕ}
    (hk : 1 ≤ kMin) {gamma : ℝ} (hgamma : 1 < gamma) :
    deriv (powerLawLogLik k kMin) gamma = 0 ↔
      deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin =
        -(1 / (m : ℝ)) * ∑ i : Fin m, Real.log (k i : ℝ) := by
  rw [deriv_powerLawLogLik_eq k hk hgamma]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  set r : ℝ := deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin
  set s : ℝ := ∑ i : Fin m, Real.log (k i : ℝ)
  constructor <;> intro h
  · have h1 : -(m : ℝ) * r = s := sub_eq_zero.mp h; field_simp at h1 ⊢; linarith
  · rw [h]; field_simp; ring

/-- Second derivative of `powerLawLogLik` on $\gamma > 1$. -/
theorem hasDerivAt_deriv_powerLawLogLik {m : ℕ} (k : Fin m → ℕ) {kMin : ℕ} (hk : 1 ≤ kMin)
    {gamma : ℝ} (hgamma : 1 < gamma) :
    HasDerivAt (deriv (powerLawLogLik k kMin))
      (-(m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
          hurwitzZetaTail gamma kMin -
        (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2))
      gamma := by
  have hz : hurwitzZetaTail gamma kMin ≠ 0 := ne_of_gt (hurwitzZetaTail_pos hgamma hk)
  have hcongr : deriv (powerLawLogLik k kMin) =ᶠ[𝓝 gamma]
      fun y ↦ -(m : ℝ) * (deriv (fun z ↦ hurwitzZetaTail z kMin) y / hurwitzZetaTail y kMin) -
        ∑ i : Fin m, Real.log (k i : ℝ) := by
    filter_upwards [eventually_gt_nhds hgamma] with y hy; exact deriv_powerLawLogLik_eq k hk hy
  refine ((((hasDerivAt_deriv_hurwitzZetaTail hgamma hk).div
    (hasDerivAt_hurwitzZetaTail hgamma hk) hz).const_mul (-(m : ℝ))).sub_const
      (∑ i : Fin m, Real.log (k i : ℝ))).congr_of_eventuallyEq hcongr |>.congr_deriv ?_
  rw [← deriv_deriv_hurwitzZetaTail_eq hgamma hk, ← deriv_hurwitzZetaTail_eq hgamma hk]; field_simp

/-- Value of `deriv (deriv (powerLawLogLik k kMin)) gamma` on $\gamma > 1$. -/
theorem deriv_deriv_powerLawLogLik_eq {m : ℕ} (k : Fin m → ℕ) {kMin : ℕ} (hk : 1 ≤ kMin)
    {gamma : ℝ} (hgamma : 1 < gamma) :
    deriv (deriv (powerLawLogLik k kMin)) gamma =
      -(m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
          hurwitzZetaTail gamma kMin -
        (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2) :=
  (hasDerivAt_deriv_powerLawLogLik k hk hgamma).deriv

/-- Strict concavity $\mathcal{L}''(\gamma) < 0$ for every $m \ge 1$, $k_{\min} \ge 1$, and
$\gamma > 1$. -/
theorem deriv_deriv_powerLawLogLik_neg {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) {kMin : ℕ}
    (hk : 1 ≤ kMin) {gamma : ℝ} (hgamma : 1 < gamma) :
    deriv (deriv (powerLawLogLik k kMin)) gamma < 0 := by
  rw [deriv_deriv_powerLawLogLik_eq k hk hgamma]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hconv := hurwitzZetaTail_strictLogConvex hgamma hk; nlinarith

/-- True Fisher standard error
$\sigma_{\mathrm{true}} = [m(\zeta''/\zeta - (\zeta'/\zeta)^2)]^{-1/2}$ from
$-\mathcal{L}''(\hat{\gamma})$. -/
noncomputable def trueFisherStdError (gamma : ℝ) (kMin m : ℕ) : ℝ :=
  ((m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma / hurwitzZetaTail gamma kMin -
    (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2)) ^
      (-(1 / 2 : ℝ))
/-- Definitional unfolding of `trueFisherStdError`. -/
theorem trueFisherStdError_def (gamma : ℝ) (kMin m : ℕ) :
    trueFisherStdError gamma kMin m =
      ((m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
          hurwitzZetaTail gamma kMin -
        (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2)) ^
          (-(1 / 2 : ℝ)) := by rfl

/-- Published standard error (, App. C)
$\sigma_{\mathrm{paper}} = [m(\zeta''/\zeta) - (\zeta'/\zeta)^2]^{-1/2}$, omitting $m$ on
$(\zeta'/\zeta)^2$. -/
noncomputable def paperFisherStdError (gamma : ℝ) (kMin m : ℕ) : ℝ :=
  ((m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma / hurwitzZetaTail gamma kMin) -
    (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2) ^
      (-(1 / 2 : ℝ))
/-- Definitional unfolding of `paperFisherStdError`. -/
theorem paperFisherStdError_def (gamma : ℝ) (kMin m : ℕ) :
    paperFisherStdError gamma kMin m =
      ((m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
          hurwitzZetaTail gamma kMin) -
        (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2) ^
          (-(1 / 2 : ℝ)) := by rfl

/-- Erratum theorem: for every $m \ge 2$, $k_{\min} \ge 1$, and
$\gamma > 1$, $\sigma_{\mathrm{paper}} < \sigma_{\mathrm{true}}$. -/
theorem paperFisherStdError_lt_trueFisherStdError {gamma : ℝ} (hgamma : 1 < gamma)
    {kMin : ℕ} (hk : 1 ≤ kMin) {m : ℕ} (hm : 2 ≤ m) :
    paperFisherStdError gamma kMin m < trueFisherStdError gamma kMin m := by
  rw [paperFisherStdError_def, trueFisherStdError_def]
  have hz : 0 < hurwitzZetaTail gamma kMin := hurwitzZetaTail_pos hgamma hk
  have hdz : deriv (fun y ↦ hurwitzZetaTail y kMin) gamma < 0 :=
    deriv_hurwitzZetaTail_neg hgamma hk
  have hratio_sq : 0 <
      (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (ne_of_lt hdz) (ne_of_gt hz))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sub : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have htrue_pos : 0 < (m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
      hurwitzZetaTail gamma kMin -
      (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2) :=
    mul_pos hm_pos (hurwitzZetaTail_strictLogConvex hgamma hk)
  have hlt_inner : (m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
      hurwitzZetaTail gamma kMin -
      (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2) <
      (m : ℝ) * (deriv (deriv (fun y ↦ hurwitzZetaTail y kMin)) gamma /
        hurwitzZetaTail gamma kMin) -
        (deriv (fun y ↦ hurwitzZetaTail y kMin) gamma / hurwitzZetaTail gamma kMin) ^ 2 := by
    nlinarith
  exact Real.rpow_lt_rpow_of_neg htrue_pos hlt_inner (by norm_num)

/-- Explicit counterexample at $m = 2$, $k_{\min} = 2$, $\gamma = 3$ showing
disagrees with `trueFisherStdError`. -/
theorem paperFisherStdError_ne_trueFisherStdError_example :
    paperFisherStdError 3 2 2 ≠ trueFisherStdError 3 2 2 :=
  ne_of_lt (paperFisherStdError_lt_trueFisherStdError (by norm_num) (by decide) (by decide))

/-- Continuous Pareto log-likelihood on $[k_{\min} - 1/2, \infty)$ for $\gamma > 1$. -/
noncomputable def contParetoLogLik {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) (gamma : ℝ) : ℝ :=
  (m : ℝ) * Real.log (gamma - 1) - (m : ℝ) * Real.log ((kMin : ℝ) - 1 / 2) -
    gamma * ∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2))
/-- Definitional unfolding of `contParetoLogLik`. -/
theorem contParetoLogLik_def {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) (gamma : ℝ) :
    contParetoLogLik k kMin gamma =
      (m : ℝ) * Real.log (gamma - 1) - (m : ℝ) * Real.log ((kMin : ℝ) - 1 / 2) -
        gamma * ∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2)) := by rfl

/-- Closed-form continuous Pareto MLE approximation (, App. C)
$\hat{\gamma}' = 1 + m \left[\sum_{i=1}^m \ln\frac{k_i}{k_{\min} - 1/2}\right]^{-1}$. -/
noncomputable def contParetoApproxExponent {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) : ℝ :=
  1 + (m : ℝ) * (∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2)))⁻¹
/-- Definitional unfolding of `contParetoApproxExponent`. -/
theorem contParetoApproxExponent_def {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) :
    contParetoApproxExponent k kMin =
      1 + (m : ℝ) * (∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2)))⁻¹ := by rfl

private lemma sum_log_div_half_pos {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) {kMin : ℕ}
    (hkMin : 1 ≤ kMin) (hk : ∀ i : Fin m, kMin ≤ k i) :
    0 < ∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2)) := by
  have hx0 : (0 : ℝ) < (kMin : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (kMin : ℝ) := by exact_mod_cast hkMin
    linarith
  obtain ⟨i₀⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · apply Real.log_nonneg; rw [one_le_div hx0]
    have : (kMin : ℝ) ≤ (k i : ℝ) := Nat.cast_le.mpr (hk i); linarith
  · apply Real.log_pos; rw [one_lt_div hx0]
    have : (kMin : ℝ) ≤ (k i₀ : ℝ) := Nat.cast_le.mpr (hk i₀); linarith

/-- Derivative of `contParetoLogLik` on $\gamma > 1$. -/
theorem hasDerivAt_contParetoLogLik {m : ℕ} (k : Fin m → ℕ) (kMin : ℕ) {gamma : ℝ}
    (hgamma : 1 < gamma) :
    HasDerivAt (contParetoLogLik k kMin)
      ((m : ℝ) / (gamma - 1) -
        ∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2))) gamma := by
  have hg1 : gamma - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgamma)
  have h1 : HasDerivAt (fun y : ℝ ↦ (m : ℝ) * Real.log (y - 1)) ((m : ℝ) / (gamma - 1)) gamma :=
    ((((hasDerivAt_id gamma).sub_const (1 : ℝ)).log hg1).const_mul (m : ℝ)).congr_deriv (by
      simp only [id_eq]; field_simp)
  exact (h1.sub_const _).sub (((hasDerivAt_id gamma).mul_const
    (∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2)))).congr_deriv (one_mul _))

/-- Stationary-point characterization: for $m \ge 1$ and
$k_i \ge k_{\min} \ge 1$, `deriv (contParetoLogLik k kMin) gamma = 0 ↔ gamma =
contParetoApproxExponent k kMin`. -/
theorem deriv_contParetoLogLik_eq_zero_iff {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) {kMin : ℕ}
    (hkMin : 1 ≤ kMin) (hk : ∀ i : Fin m, kMin ≤ k i) {gamma : ℝ} (hgamma : 1 < gamma) :
    deriv (contParetoLogLik k kMin) gamma = 0 ↔ gamma = contParetoApproxExponent k kMin := by
  rw [(hasDerivAt_contParetoLogLik k kMin hgamma).deriv, contParetoApproxExponent_def]
  set S : ℝ := ∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hS_ne : S ≠ 0 := ne_of_gt (sum_log_div_half_pos hm k hkMin hk)
  have hg1 : gamma - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgamma)
  constructor <;> intro h
  · have h1 : (m : ℝ) / (gamma - 1) = S := sub_eq_zero.mp h; field_simp at h1 ⊢; linarith
  · rw [h, add_sub_cancel_left]; field_simp; ring

/-- The continuous Pareto approximate estimator satisfies $\hat{\gamma}' > 1$ whenever $m \ge 1$
and $k_i \ge k_{\min} \ge 1$. -/
theorem one_lt_contParetoApproxExponent {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) {kMin : ℕ}
    (hkMin : 1 ≤ kMin) (hk : ∀ i : Fin m, kMin ≤ k i) :
    1 < contParetoApproxExponent k kMin := by
  rw [contParetoApproxExponent_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_pos := sum_log_div_half_pos hm k hkMin hk
  have : 0 < (m : ℝ) * (∑ i : Fin m, Real.log ((k i : ℝ) / ((kMin : ℝ) - 1 / 2)))⁻¹ :=
    mul_pos hm_pos (inv_pos.mpr hS_pos)
  linarith

end Papers.arxiv_2202_05125
