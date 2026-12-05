module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2207_09410.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2207_09410.ElementaryInequalities

/-!
# Hardy–Ramanujan Identity and Integral Decomposition of the Primorial Series (`arXiv:2207.09410`)

Foundational series, Laplace-type Chebyshev integral, Hardy–Ramanujan series-to-integral
identity, and closed-form integral decomposition of the differentiated primorial
Dirichlet series $\Phi(\delta) = -\phi'(\delta)$ (Section 3 `\label{sec:tech}` of Asaf Cohen
Antonir and Asaf Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*,
`main.tex`).

## Main declarations

* `primorialSeries` ($\phi(\delta) = \sum_{k=1}^\infty \ell_k^{-\delta}$),
  `primorialLogSeries` ($\Phi(\delta) = \sum_{k=1}^\infty (\log \ell_k) \ell_k^{-\delta}$),
  `chebyshevLaplaceIntegral` ($f_C(\delta)$), with `_def`, positivity, summability,
  integrability, and `hasDerivAt_primorialSeries` ($\phi'(\delta) = -\Phi(\delta)$).
* `primorialSeries_eq_sub_tsum_intervalIntegral`, `primorialSeries_eq_sub_integral_Ioi`:
  Hardy–Ramanujan identity.
* `primorialLogSeries_eq_sub_integrals`: exact integral representation of $\Phi(\delta)$ on
  $(0, \infty)$ obtained via closed-form piecewise antiderivatives on $[p_k, p_{k+1}]$.
* `primorialLogSeries_ne_printed_decomp`, `primorialLogSeries_one_ne_printed_decomp`:
  general-parameter ($\delta > 0$) and $\delta = 1$ disproofs witnessing the missing overall
  minus sign on lines 320–323 of `main.tex`.

## Source correspondence

* Section 1.2 (lines 201–211): `primorialSeries`, `primorialLogSeries`.
* Section 3 `\label{sec:tech}` (lines 311–328): `\label{eq_Har_Ram}`
  (`primorialSeries_eq_sub_tsum_intervalIntegral`, `primorialSeries_eq_sub_integral_Ioi`),
  and the differentiated integral representation `primorialLogSeries_eq_sub_integrals`.

## Formalization Notes

Differentiating $\phi(\delta) = \sum_{k=1}^{\infty} \ell_k^{-\delta}$ gives
$\phi'(\delta) = -\Phi(\delta)$ rather than $+\Phi(\delta)$, so the right-hand side of lines
320–323 of `main.tex` acquires an overall minus sign
(`primorialLogSeries_eq_sub_integrals`, refuted for all $\delta > 0$ by
`primorialLogSeries_ne_printed_decomp` and at $\delta = 1$ by
`primorialLogSeries_one_ne_printed_decomp`).
-/

public section

namespace Papers.arxiv_2207_09410

open Real

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Core series, integral definitions, summability, and derivatives -/

/-- The Hardy–Ramanujan primorial Dirichlet series
$\phi(\delta) = \sum_{k=1}^{\infty} \ell_k^{-\delta}$. -/
noncomputable def primorialSeries (δ : ℝ) : ℝ :=
  ∑' k : ℕ, (firstPrimesProd (k + 1) : ℝ) ^ (-δ)

/-- Unfolding formula for `primorialSeries`. -/
theorem primorialSeries_def (δ : ℝ) :
    primorialSeries δ = ∑' k : ℕ, (firstPrimesProd (k + 1) : ℝ) ^ (-δ) := by
  rfl

/-- The logarithmic primorial series
$\Phi(\delta) = \sum_{k=1}^{\infty} (\log \ell_k) \ell_k^{-\delta}$. -/
noncomputable def primorialLogSeries (δ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (firstPrimesProd (k + 1) : ℝ) *
    (firstPrimesProd (k + 1) : ℝ) ^ (-δ)

/-- Unfolding formula for `primorialLogSeries`. -/
theorem primorialLogSeries_def (δ : ℝ) :
    primorialLogSeries δ =
      ∑' k : ℕ, Real.log (firstPrimesProd (k + 1) : ℝ) *
        (firstPrimesProd (k + 1) : ℝ) ^ (-δ) := by
  rfl

/-- The auxiliary Laplace-type integral
$f_C(\delta) = \int_2^{\infty}
  \frac{(\delta C x + 1) e^{-\delta C x}}{\delta^2 \log^2(x) x}\,dx$. -/
noncomputable def chebyshevLaplaceIntegral (C δ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (2 : ℝ),
    (δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x)

/-- Unfolding formula for `chebyshevLaplaceIntegral`. -/
theorem chebyshevLaplaceIntegral_def (C δ : ℝ) :
    chebyshevLaplaceIntegral C δ =
      ∫ x in Set.Ioi (2 : ℝ),
        (δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x) := by
  rfl

private lemma firstPrimesProd_succ_cast_pos (k : ℕ) :
    (0 : ℝ) < (firstPrimesProd (k + 1) : ℝ) :=
  Nat.cast_pos.mpr (firstPrimesProd_pos (k + 1))

private lemma two_le_firstPrimesProd_succ_cast (k : ℕ) :
    (2 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) := by
  exact_mod_cast two_le_firstPrimesProd (Nat.succ_pos k)

private lemma rpow_neg_firstPrimesProd_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (firstPrimesProd (k + 1) : ℝ) ^ (-δ) ≤ ((2 : ℝ) ^ (-δ)) ^ (k + 1) := by
  have hpow : (2 : ℝ) ^ (k + 1) ≤ (firstPrimesProd (k + 1) : ℝ) := by
    exact_mod_cast two_pow_le_firstPrimesProd (k + 1)
  have hr : (firstPrimesProd (k + 1) : ℝ) ^ (-δ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hpow (neg_nonpos.mpr hδ)
  have heq : ((2 : ℝ) ^ (k + 1)) ^ (-δ) = ((2 : ℝ) ^ (-δ)) ^ (k + 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact hr.trans_eq heq

/-- Summability of $\sum_{k=1}^{\infty} \ell_k^{-\delta}$ for every $\delta > 0$. -/
theorem summable_primorialSeries {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ (firstPrimesProd (k + 1) : ℝ) ^ (-δ)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-δ) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)
  have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-δ)) ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (firstPrimesProd_succ_cast_pos k).le _)
    (fun k ↦ rpow_neg_firstPrimesProd_le hδ.le k) hgeom

/-- Summability of $\sum_{k=1}^{\infty} (\log \ell_k) \ell_k^{-\delta}$ for every $\delta > 0$. -/
theorem summable_primorialLogSeries {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦
      Real.log (firstPrimesProd (k + 1) : ℝ) * (firstPrimesProd (k + 1) : ℝ) ^ (-δ)) := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hgeom : Summable (fun k : ℕ ↦ (2 / δ) * (firstPrimesProd (k + 1) : ℝ) ^ (-(δ / 2))) :=
    (summable_primorialSeries hhalf).mul_left (2 / δ)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · have h2 : (1 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) :=
      by linarith [two_le_firstPrimesProd_succ_cast k]
    exact mul_nonneg (Real.log_nonneg h2) (Real.rpow_nonneg (firstPrimesProd_succ_cast_pos k).le _)
  · have hxpos := firstPrimesProd_succ_cast_pos k
    have hlog := Real.log_le_rpow_div hxpos.le hhalf
    have hmul : Real.log (firstPrimesProd (k + 1) : ℝ) *
        (firstPrimesProd (k + 1) : ℝ) ^ (-δ) ≤
        ((firstPrimesProd (k + 1) : ℝ) ^ (δ / 2) / (δ / 2)) *
          (firstPrimesProd (k + 1) : ℝ) ^ (-δ) :=
      mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hxpos.le _)
    have hrpow : (firstPrimesProd (k + 1) : ℝ) ^ (δ / 2) *
        (firstPrimesProd (k + 1) : ℝ) ^ (-δ) =
        (firstPrimesProd (k + 1) : ℝ) ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    calc
      Real.log (firstPrimesProd (k + 1) : ℝ) * (firstPrimesProd (k + 1) : ℝ) ^ (-δ)
          ≤ ((firstPrimesProd (k + 1) : ℝ) ^ (δ / 2) / (δ / 2)) *
              (firstPrimesProd (k + 1) : ℝ) ^ (-δ) := hmul
      _ = (2 / δ) * ((firstPrimesProd (k + 1) : ℝ) ^ (δ / 2) *
            (firstPrimesProd (k + 1) : ℝ) ^ (-δ)) := by ring
      _ = (2 / δ) * (firstPrimesProd (k + 1) : ℝ) ^ (-(δ / 2)) := by rw [hrpow]

/-- Positivity $\phi(\delta) > 0$ for every $\delta > 0$. -/
theorem primorialSeries_pos {δ : ℝ} (hδ : 0 < δ) : 0 < primorialSeries δ := by
  rw [primorialSeries_def]
  refine (summable_primorialSeries hδ).tsum_pos (fun k ↦ ?_) 0 ?_
  · exact Real.rpow_nonneg (firstPrimesProd_succ_cast_pos k).le _
  · exact Real.rpow_pos_of_pos (firstPrimesProd_succ_cast_pos 0) _

/-- Positivity $\Phi(\delta) > 0$ for every $\delta > 0$. -/
theorem primorialLogSeries_pos {δ : ℝ} (hδ : 0 < δ) : 0 < primorialLogSeries δ := by
  rw [primorialLogSeries_def]
  refine (summable_primorialLogSeries hδ).tsum_pos (fun k ↦ ?_) 0 ?_
  · have h1 : (1 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) :=
      by linarith [two_le_firstPrimesProd_succ_cast k]
    exact mul_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (firstPrimesProd_succ_cast_pos k).le _)
  · simp only [zero_add, firstPrimesProd_one, Nat.cast_ofNat]
    exact mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos zero_lt_two _)

/-- Termwise derivative $\phi'(\delta) = -\Phi(\delta)$ for all $\delta > 0$. -/
theorem hasDerivAt_primorialSeries {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt primorialSeries (-primorialLogSeries δ) δ := by
  let a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  have ha_lt : a < δ := half_lt_self hδ
  let u : ℕ → ℝ := fun k ↦
    Real.log (firstPrimesProd (k + 1) : ℝ) * (firstPrimesProd (k + 1) : ℝ) ^ (-a)
  let g : ℕ → ℝ → ℝ := fun k t ↦ (firstPrimesProd (k + 1) : ℝ) ^ (-t)
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    -Real.log (firstPrimesProd (k + 1) : ℝ) * (firstPrimesProd (k + 1) : ℝ) ^ (-t)
  have hg : ∀ k y, y ∈ Set.Ioi a → HasDerivAt (g k) (g' k y) y := fun k y _ ↦ by
    refine ((hasDerivAt_neg y).const_rpow (firstPrimesProd_succ_cast_pos k)).congr_deriv ?_
    dsimp [g']; ring
  have hg' : ∀ k y, y ∈ Set.Ioi a → ‖g' k y‖ ≤ u k := fun k y hy ↦ by
    rw [Set.mem_Ioi] at hy
    have h1 : (1 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) :=
      by linarith [two_le_firstPrimesProd_succ_cast k]
    have hlog : 0 ≤ Real.log (firstPrimesProd (k + 1) : ℝ) := Real.log_nonneg h1
    have hrpos : 0 ≤ (firstPrimesProd (k + 1) : ℝ) ^ (-y) :=
      Real.rpow_nonneg (firstPrimesProd_succ_cast_pos k).le _
    rw [Real.norm_eq_abs, abs_of_nonpos (by dsimp [g']; nlinarith)]
    dsimp [g', u]
    have hrpow : (firstPrimesProd (k + 1) : ℝ) ^ (-y) ≤
        (firstPrimesProd (k + 1) : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hy.le)
    nlinarith
  have hsum := hasDerivAt_tsum_of_isPreconnected (summable_primorialLogSeries ha)
    isOpen_Ioi isPreconnected_Ioi hg hg' (Set.mem_Ioi.mpr ha_lt)
    (summable_primorialSeries hδ) (Set.mem_Ioi.mpr ha_lt)
  have hfun : (fun z : ℝ ↦ ∑' k : ℕ, g k z) = primorialSeries := by
    ext z; rw [primorialSeries_def]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [primorialLogSeries_def, ← tsum_neg]
  congr 1; ext k; dsimp [g']; ring

/-- Linear-times-exponential decay `(a * x + b) * exp (-c * x) → 0` as `x → ∞` for `c > 0`. -/
lemma tendsto_poly_exp_neg_atTop (a b c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ (a * x + b) * Real.exp (-c * x)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ a * (x ^ (1 : ℝ) * Real.exp (-c * x)))
      Filter.atTop (nhds (a * 0)) :=
    tendsto_const_nhds.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc)
  have h2 : Filter.Tendsto (fun x : ℝ ↦ b * Real.exp (-c * x)) Filter.atTop (nhds (b * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)))
  have hsum := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
  rw [Real.rpow_one]; ring

/-- Integrability of the integrand defining `chebyshevLaplaceIntegral C δ` on $(2, \infty)$
for $C > 0$ and $\delta > 0$. -/
theorem integrableOn_chebyshevLaplaceIntegral {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x))
      (Set.Ioi (2 : ℝ)) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x))
      (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ (fun x hx ↦ ?_)
    · exact (((continuous_const.mul continuous_id).add continuous_const).mul
        (continuous_const.mul continuous_id).rexp).continuousOn
    · refine ((continuousOn_const.mul ((continuousOn_id.log fun _ hx ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_two hx)).pow 2)).mul continuousOn_id)
    · have hlog : 0 < Real.log x := Real.log_pos (by linarith [show (2 : ℝ) ≤ x from hx])
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hδ.ne') (pow_ne_zero 2 hlog.ne'))
        (by linarith [show (2 : ℝ) ≤ x from hx])
  have hbigO :
      (fun x : ℝ ↦ (δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x))
        =O[Filter.atTop] (fun x : ℝ ↦ Real.exp (-(δ * C / 2) * x)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have htend := tendsto_poly_exp_neg_atTop (δ * C) 1 (δ * C / 2) (by positivity)
    have hbound : ∀ᶠ x in Filter.atTop,
        ‖(δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x)‖ ≤
          (1 / (δ ^ 2 * Real.log 2 ^ 2 * 2)) * ‖Real.exp (-(δ * C / 2) * x)‖ := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
        htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx hxt
      have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
      have hxt' : (δ * C * x + 1) * Real.exp (-(δ * C / 2) * x) ≤ 1 := by
        simp only [dist_zero_right, Real.norm_eq_abs] at hxt
        exact (le_abs_self _).trans hxt.le
      have hexp_split : Real.exp (-δ * C * x) =
          Real.exp (-(δ * C / 2) * x) * Real.exp (-(δ * C / 2) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hden : δ ^ 2 * Real.log 2 ^ 2 * 2 ≤ δ ^ 2 * Real.log x ^ 2 * x :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlogx 2) (sq_nonneg δ))
          hx zero_le_two (by positivity)
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
      have hnum_nn : 0 ≤ (δ * C * x + 1) * Real.exp (-δ * C * x) := by positivity
      have hden_pos : 0 < δ ^ 2 * Real.log x ^ 2 * x :=
        mul_pos (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hlogx_pos)) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp_split]
      calc
        (δ * C * x + 1) * (Real.exp (-(δ * C / 2) * x) * Real.exp (-(δ * C / 2) * x)) /
            (δ ^ 2 * Real.log x ^ 2 * x)
            = ((δ * C * x + 1) * Real.exp (-(δ * C / 2) * x)) * Real.exp (-(δ * C / 2) * x) /
                (δ ^ 2 * Real.log x ^ 2 * x) := by ring
        _ ≤ 1 * Real.exp (-(δ * C / 2) * x) / (δ ^ 2 * Real.log x ^ 2 * x) := by gcongr
        _ ≤ 1 * Real.exp (-(δ * C / 2) * x) / (δ ^ 2 * Real.log 2 ^ 2 * 2) := by gcongr
        _ = (1 / (δ ^ 2 * Real.log 2 ^ 2 * 2)) * Real.exp (-(δ * C / 2) * x) := by ring
    exact Asymptotics.IsBigO.of_bound _ hbound
  exact integrable_of_isBigO_exp_neg (by positivity) hcont hbigO

/-! ### 2. Hardy–Ramanujan identity and $\Phi(\delta)$ decomposition -/

private noncomputable def pSeq (k : ℕ) : ℝ :=
  (Nat.nth Nat.Prime k : ℝ)

private lemma pSeq_zero : pSeq 0 = 2 := by
  simp [pSeq, Nat.nth_prime_zero_eq_two]

private lemma two_le_pSeq (k : ℕ) : 2 ≤ pSeq k := by
  dsimp [pSeq]; exact_mod_cast (Nat.prime_nth_prime k).two_le

private lemma pSeq_strictMono : StrictMono pSeq := fun _ _ hab ↦ by
  dsimp [pSeq]; exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime hab

private lemma pSeq_lt_succ (k : ℕ) : pSeq k < pSeq (k + 1) :=
  pSeq_strictMono (Nat.lt_succ_self k)

private lemma tendsto_pSeq_atTop : Filter.Tendsto pSeq Filter.atTop Filter.atTop :=
  tendsto_atTop_mono (fun k : ℕ ↦ by
    change (k : ℝ) + 2 ≤ (Nat.nth Nat.Prime k : ℝ)
    exact_mod_cast Nat.add_two_le_nth_prime k)
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (2 : ℝ))))

private lemma iUnion_Ioc_pSeq :
    (⋃ k : ℕ, Set.Ioc (pSeq k) (pSeq (k + 1))) = Set.Ioi (2 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨k, h1, _⟩; exact (two_le_pSeq k).trans_lt h1
  · intro hx
    have hset : ∃ n : ℕ, x ≤ pSeq n := (tendsto_pSeq_atTop.eventually_ge_atTop x).exists
    classical
    let n : ℕ := Nat.find hset
    have hn : x ≤ pSeq n := Nat.find_spec hset
    obtain h0 | hn0 := Nat.eq_zero_or_pos n
    · rw [h0, pSeq_zero] at hn; exact False.elim (hx.not_ge hn)
    · have hprev : ¬ x ≤ pSeq (n - 1) := Nat.find_min hset (Nat.sub_lt hn0 Nat.one_pos)
      refine ⟨n - 1, lt_of_not_ge hprev, ?_⟩
      rwa [Nat.sub_add_cancel hn0]

private lemma pairwise_disjoint_Ioc_pSeq :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Set.Ioc (pSeq k) (pSeq (k + 1))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.Ioc_disjoint_Ioc]
  exact min_le_of_left_le (le_max_of_le_right (pSeq_strictMono.monotone hlt))

private lemma theta_eq_log_firstPrimesProd_on_Ico {k : ℕ} {x : ℝ}
    (hx1 : pSeq k ≤ x) (hx2 : x < pSeq (k + 1)) :
    Chebyshev.theta x = Real.log (firstPrimesProd (k + 1) : ℝ) := by
  have h1 : Nat.nth Nat.Prime k ≤ ⌊x⌋₊ := Nat.le_floor (by simpa [pSeq] using hx1)
  have h2 : ⌊x⌋₊ < Nat.nth Nat.Prime (k + 1) :=
    Nat.floor_lt (by linarith [two_le_pSeq k]) |>.mpr (by simpa [pSeq] using hx2)
  have hk_lt_all : ∀ i : ℕ, i < k + 1 → Nat.nth Nat.Prime i ≤ ⌊x⌋₊ := fun i hi ↦
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime |>.monotone (Nat.lt_succ_iff.mp hi)).trans h1
  have hle_lt_all : ∀ i : ℕ, k + 1 ≤ i → ⌊x⌋₊ < Nat.nth Nat.Prime i := fun i hi ↦
    lt_of_lt_of_le h2 (Nat.nth_strictMono Nat.infinite_setOfPred_prime |>.monotone hi)
  have htheta_eq : Chebyshev.theta x =
      ∑ i ∈ Finset.range (k + 1), Real.log (Nat.nth Nat.Prime i : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc]
    symm
    refine Finset.sum_bij (fun i _ ↦ Nat.nth Nat.Prime i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.zero_le _, hk_lt_all i hi⟩, Nat.prime_nth_prime i⟩
    · intro i _ j _ heq; exact Nat.nth_injective Nat.infinite_setOfPred_prime heq
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      refine ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr ?_, Nat.nth_count hp.2⟩
      by_contra hnot
      have hlt : ⌊x⌋₊ < Nat.nth Nat.Prime (Nat.count Nat.Prime p) := hle_lt_all _ (not_lt.mp hnot)
      rw [Nat.nth_count hp.2] at hlt; exact hlt.not_ge hp.1.2
  rw [htheta_eq, firstPrimesProd_def, Nat.cast_prod, Real.log_prod]
  intro i _; exact Nat.cast_ne_zero.mpr (Nat.prime_nth_prime i).ne_zero

private lemma exp_neg_mul_theta_pSeq (δ : ℝ) (k : ℕ) :
    Real.exp (-δ * Chebyshev.theta (pSeq k)) = (firstPrimesProd (k + 1) : ℝ) ^ (-δ) := by
  rw [theta_eq_log_firstPrimesProd_on_Ico le_rfl (pSeq_lt_succ k),
    Real.rpow_def_of_pos (firstPrimesProd_succ_cast_pos k), mul_comm]

private lemma a_k_sub_a_succ {δ : ℝ} (k : ℕ) :
    (firstPrimesProd (k + 1) : ℝ) ^ (-δ) - (firstPrimesProd (k + 2) : ℝ) ^ (-δ) =
      (firstPrimesProd (k + 2) : ℝ) ^ (-δ) * (pSeq (k + 1) ^ δ - 1) := by
  have h1 := firstPrimesProd_succ_cast_pos k
  have h2 : (0 : ℝ) < pSeq (k + 1) := by linarith [two_le_pSeq (k + 1)]
  have hsucc : (firstPrimesProd (k + 2) : ℝ) =
      (firstPrimesProd (k + 1) : ℝ) * pSeq (k + 1) := by
    rw [firstPrimesProd_succ, Nat.cast_mul, pSeq]
  rw [hsucc, Real.mul_rpow h1.le h2.le]
  have hmul : pSeq (k + 1) ^ (-δ) * pSeq (k + 1) ^ δ = 1 := by
    rw [← Real.rpow_add h2, neg_add_cancel, Real.rpow_zero]
  calc
    (firstPrimesProd (k + 1) : ℝ) ^ (-δ) -
        (firstPrimesProd (k + 1) : ℝ) ^ (-δ) * pSeq (k + 1) ^ (-δ)
        = (firstPrimesProd (k + 1) : ℝ) ^ (-δ) *
            (pSeq (k + 1) ^ (-δ) * pSeq (k + 1) ^ δ - pSeq (k + 1) ^ (-δ)) := by
          rw [hmul]; ring
    _ = ((firstPrimesProd (k + 1) : ℝ) ^ (-δ) * pSeq (k + 1) ^ (-δ)) *
          (pSeq (k + 1) ^ δ - 1) := by ring

private lemma rpow_sub_one_pos {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) : 0 < x ^ δ - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by linarith) hδ)

private lemma intervalIntegral_harRam_piece {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (∫ x in pSeq k..pSeq (k + 1),
      δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2) =
      (firstPrimesProd (k + 1) : ℝ) ^ (-δ) *
        (1 / (pSeq k ^ δ - 1) - 1 / (pSeq (k + 1) ^ δ - 1)) := by
  have hle : pSeq k ≤ pSeq (k + 1) := (pSeq_lt_succ k).le
  have hexp := exp_neg_mul_theta_pSeq δ k
  let C : ℝ := (firstPrimesProd (k + 1) : ℝ) ^ (-δ)
  have hderiv : ∀ x ∈ Set.uIcc (pSeq k) (pSeq (k + 1)),
      HasDerivAt (fun t : ℝ ↦ C * (-(1 / (t ^ δ - 1))))
        (δ * x ^ (δ - 1) * C / (x ^ δ - 1) ^ 2) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hle] at hx
    have hx2 : 2 ≤ x := (two_le_pSeq k).trans hx.1
    have hx0 : 0 < x := by linarith
    have hsub := rpow_sub_one_pos hx2 hδ
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ δ - 1) (δ * x ^ (δ - 1)) x := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).sub_const 1
    refine (((hd1.inv hsub.ne').neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [one_div])).const_mul C).congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ δ * x ^ (δ - 1) * C / (x ^ δ - 1) ^ 2) volume (pSeq k) (pSeq (k + 1)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.div ?_ ?_ (fun x hx ↦
      pow_ne_zero 2 (rpow_sub_one_pos ((two_le_pSeq k).trans hx.1) hδ).ne')
    · exact ((continuousOn_const.mul ((continuousOn_id : ContinuousOn id
        (Set.Icc (pSeq k) (pSeq (k + 1)))).rpow_const fun y hy ↦
        Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) ((two_le_pSeq k).trans hy.1))))).mul
        continuousOn_const)
    · exact (((continuousOn_id : ContinuousOn id
        (Set.Icc (pSeq k) (pSeq (k + 1)))).rpow_const fun y hy ↦
        Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) ((two_le_pSeq k).trans hy.1)))).sub
        continuousOn_const).pow 2
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp_rw [hexp]
  change (∫ x in pSeq k..pSeq (k + 1), δ * x ^ (δ - 1) * C / (x ^ δ - 1) ^ 2) =
    C * (1 / (pSeq k ^ δ - 1) - 1 / (pSeq (k + 1) ^ δ - 1))
  rw [heq]; ring

private lemma harRam_partial_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (firstPrimesProd (k + 1) : ℝ) ^ (-δ)) =
      1 / ((2 : ℝ) ^ δ - 1) -
        (firstPrimesProd (N + 1) : ℝ) ^ (-δ) / (pSeq (N + 1) ^ δ - 1) -
        ∑ k ∈ Finset.range (N + 1), ∫ x in pSeq k..pSeq (k + 1),
          δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2 := by
  induction N with
  | zero =>
    rw [zero_add, Finset.sum_range_one, Finset.sum_range_one, intervalIntegral_harRam_piece hδ 0]
    have hp1 : (firstPrimesProd 1 : ℝ) = 2 := by simp [firstPrimesProd_one]
    have h2 : (2 : ℝ) ^ (-δ) = 1 / (2 : ℝ) ^ δ := by rw [Real.rpow_neg (by norm_num), one_div]
    have hne : (2 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two δ).ne'
    have hsub : (2 : ℝ) ^ δ - 1 ≠ 0 := (rpow_sub_one_pos le_rfl hδ).ne'
    have hsub1 : pSeq 1 ^ δ - 1 ≠ 0 := (rpow_sub_one_pos (two_le_pSeq 1) hδ).ne'
    rw [hp1, pSeq_zero, h2]
    field_simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1), Finset.sum_range_succ (n := N + 1), ih,
      intervalIntegral_harRam_piece hδ (N + 1)]
    have hsub1 : pSeq (N + 1) ^ δ - 1 ≠ 0 := (rpow_sub_one_pos (two_le_pSeq (N + 1)) hδ).ne'
    have hkey : (firstPrimesProd (N + 2) : ℝ) ^ (-δ) =
        (firstPrimesProd (N + 1) : ℝ) ^ (-δ) / (pSeq (N + 1) ^ δ - 1) -
          (firstPrimesProd (N + 2) : ℝ) ^ (-δ) / (pSeq (N + 1) ^ δ - 1) := by
      rw [← sub_div, a_k_sub_a_succ (δ := δ) N, mul_div_cancel_right₀ _ hsub1]
    have h1 : (firstPrimesProd (N + 1 + 1) : ℝ) ^ (-δ) =
        (firstPrimesProd (N + 2) : ℝ) ^ (-δ) := by rfl
    have h2 : pSeq (N + 1 + 1) = pSeq (N + 2) := by rfl
    rw [h1, h2]
    have hlhs : (firstPrimesProd (N + 2) : ℝ) ^ (-δ) *
        (1 / (pSeq (N + 1) ^ δ - 1) - 1 / (pSeq (N + 2) ^ δ - 1)) =
        (firstPrimesProd (N + 2) : ℝ) ^ (-δ) / (pSeq (N + 1) ^ δ - 1) -
          (firstPrimesProd (N + 2) : ℝ) ^ (-δ) / (pSeq (N + 2) ^ δ - 1) := by ring
    rw [hlhs]; linarith [hkey]

private lemma tendsto_harRam_piece_sum {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∫ x in pSeq k..pSeq (k + 1),
        δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2)
      Filter.atTop (nhds (1 / ((2 : ℝ) ^ δ - 1) - primorialSeries δ)) := by
  have hbd_lim : Filter.Tendsto
      (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) / (pSeq (N + 1) ^ δ - 1))
      Filter.atTop (nhds 0) := by
    have hlim1 := (summable_primorialSeries hδ).tendsto_atTop_zero
    have hc_pos : 0 < (2 : ℝ) ^ δ - 1 := rpow_sub_one_pos le_rfl hδ
    have hlim2 : Filter.Tendsto
        (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) / ((2 : ℝ) ^ δ - 1))
        Filter.atTop (nhds 0) := by simpa [zero_div] using hlim1.div_const ((2 : ℝ) ^ δ - 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2
      (fun N ↦ by have := rpow_sub_one_pos (two_le_pSeq (N + 1)) hδ; positivity)
      (fun N ↦ div_le_div_of_nonneg_left
        (Real.rpow_nonneg (firstPrimesProd_succ_cast_pos N).le _) hc_pos
        (sub_le_sub_right (Real.rpow_le_rpow (by norm_num) (two_le_pSeq (N + 1)) hδ.le) 1))
  have hsum_lhs := ((summable_primorialSeries hδ).hasSum.tendsto_sum_nat).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hsub := ((tendsto_const_nhds (x := 1 / ((2 : ℝ) ^ δ - 1))).sub hbd_lim).sub hsum_lhs
  rw [sub_zero] at hsub
  let S : ℕ → ℝ := fun M ↦ ∑ k ∈ Finset.range M, ∫ x in pSeq k..pSeq (k + 1),
    δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2
  have hsucc : Filter.Tendsto (fun N : ℕ ↦ S (N + 1)) Filter.atTop
      (nhds (1 / ((2 : ℝ) ^ δ - 1) - primorialSeries δ)) := by
    refine hsub.congr fun N ↦ ?_
    have hp := harRam_partial_sum hδ N
    change 1 / ((2 : ℝ) ^ δ - 1) -
        (firstPrimesProd (N + 1) : ℝ) ^ (-δ) / (pSeq (N + 1) ^ δ - 1) -
        ∑ k ∈ Finset.range (N + 1), (firstPrimesProd (k + 1) : ℝ) ^ (-δ) = S (N + 1)
    dsimp [S]
    linarith
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Series-to-sum-of-integrals identity expressing `primorialSeries δ` over consecutive prime
intervals `[p_k, p_{k+1}]` for `δ > 0`. -/
theorem primorialSeries_eq_sub_tsum_intervalIntegral {δ : ℝ} (hδ : 0 < δ) :
    primorialSeries δ =
      1 / ((2 : ℝ) ^ δ - 1) -
        ∑' k : ℕ, ∫ x in (Nat.nth Nat.Prime k : ℝ)..(Nat.nth Nat.Prime (k + 1) : ℝ),
          δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (Nat.nth Nat.Prime k : ℝ)) /
            (x ^ δ - 1) ^ 2 := by
  let g : ℕ → ℝ := fun k ↦ ∫ x in pSeq k..pSeq (k + 1),
    δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp [g]; rw [intervalIntegral.integral_of_le (pSeq_lt_succ k).le]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by linarith [two_le_pSeq k, hx.1]
    have := Real.rpow_nonneg hx0 (δ - 1); positivity
  have htsum := ((hasSum_iff_tendsto_nat_of_nonneg hg_nonneg _).mpr
    (tendsto_harRam_piece_sum hδ)).tsum_eq
  dsimp [g, pSeq] at htsum; linarith

private lemma integrableOn_harRam_integrand {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2)
      (Set.Ioi (2 : ℝ)) := by
  let f : ℝ → ℝ := fun x ↦
    δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2
  let g : ℕ → ℝ := fun k ↦ ∫ x in pSeq k..pSeq (k + 1),
    δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp [g]; rw [intervalIntegral.integral_of_le (pSeq_lt_succ k).le]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by linarith [two_le_pSeq k, hx.1]
    have := Real.rpow_nonneg hx0 (δ - 1); positivity
  have hg_sum : Summable g :=
    ((hasSum_iff_tendsto_nat_of_nonneg hg_nonneg _).mpr (tendsto_harRam_piece_sum hδ)).summable
  have hpiece_int : ∀ k : ℕ, MeasureTheory.IntegrableOn f (Set.Ioc (pSeq k) (pSeq (k + 1))) := by
    intro k
    have hint_pcs : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦
          δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (pSeq k)) / (x ^ δ - 1) ^ 2)
        (Set.Ioc (pSeq k) (pSeq (k + 1))) := by
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.div ?_ ?_ fun x hx ↦
        pow_ne_zero 2 (rpow_sub_one_pos ((two_le_pSeq k).trans hx.1) hδ).ne')
      · exact ((continuousOn_const.mul ((continuousOn_id : ContinuousOn id
          (Set.Icc (pSeq k) (pSeq (k + 1)))).rpow_const fun y hy ↦
          Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) ((two_le_pSeq k).trans hy.1))))).mul
          continuousOn_const)
      · exact (((continuousOn_id : ContinuousOn id
          (Set.Icc (pSeq k) (pSeq (k + 1)))).rpow_const fun y hy ↦
          Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) ((two_le_pSeq k).trans hy.1)))).sub
          continuousOn_const).pow 2
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint_pcs ⊢
    refine hint_pcs.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp [f]
    rw [theta_eq_log_firstPrimesProd_on_Ico hx.1.le hx.2,
      ← theta_eq_log_firstPrimesProd_on_Ico (k := k) le_rfl (pSeq_lt_succ k)]
  have hnorm_eq : ∀ k : ℕ, (∫ x in Set.Ioc (pSeq k) (pSeq (k + 1)), ‖f x‖) = g k := by
    intro k
    dsimp [g]
    rw [intervalIntegral.integral_of_le (pSeq_lt_succ k).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    dsimp [f]
    have hx0 : 0 ≤ x := by linarith [two_le_pSeq k, hx.1]
    have := Real.rpow_nonneg hx0 (δ - 1)
    change |δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2| = _
    rw [abs_of_nonneg (by positivity), theta_eq_log_firstPrimesProd_on_Ico hx.1.le hx.2,
      ← theta_eq_log_firstPrimesProd_on_Ico (k := k) le_rfl (pSeq_lt_succ k)]
  rw [← iUnion_Ioc_pSeq]
  exact MeasureTheory.integrableOn_iUnion_of_summable_integral_norm hpiece_int
    (hg_sum.congr fun k ↦ (hnorm_eq k).symm)

/-- Improper-integral identity expressing `primorialSeries δ` on `(2, ∞)` in terms of
`Chebyshev.theta` for `δ > 0`. -/
theorem primorialSeries_eq_sub_integral_Ioi {δ : ℝ} (hδ : 0 < δ) :
    primorialSeries δ =
      1 / ((2 : ℝ) ^ δ - 1) -
        ∫ x in Set.Ioi (2 : ℝ),
          δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2 := by
  have hint := integrableOn_harRam_integrand hδ
  have hunion :
      (∫ x in Set.Ioi (2 : ℝ),
        δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2) =
      ∑' k : ℕ, ∫ x in Set.Ioc (pSeq k) (pSeq (k + 1)),
        δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2 := by
    rw [← iUnion_Ioc_pSeq]
    exact MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_pSeq
      (by rwa [iUnion_Ioc_pSeq])
  have hpiece : ∀ k : ℕ,
      (∫ x in Set.Ioc (pSeq k) (pSeq (k + 1)),
        δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta x) / (x ^ δ - 1) ^ 2) =
      ∫ x in (Nat.nth Nat.Prime k : ℝ)..(Nat.nth Nat.Prime (k + 1) : ℝ),
        δ * x ^ (δ - 1) * Real.exp (-δ * Chebyshev.theta (Nat.nth Nat.Prime k : ℝ)) /
          (x ^ δ - 1) ^ 2 := fun k ↦ by
    change (∫ x in Set.Ioc (pSeq k) (pSeq (k + 1)), _) = ∫ x in pSeq k..pSeq (k + 1), _
    rw [intervalIntegral.integral_of_le (pSeq_lt_succ k).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [theta_eq_log_firstPrimesProd_on_Ico hx.1.le hx.2,
      ← theta_eq_log_firstPrimesProd_on_Ico (k := k) le_rfl (pSeq_lt_succ k)]
    rfl
  simp_rw [hpiece] at hunion
  rw [hunion]
  exact primorialSeries_eq_sub_tsum_intervalIntegral hδ

private lemma hasDerivAt_neg_piece_antideriv {δ L x : ℝ} (hδ : 0 < δ) (hx : 2 ≤ x) :
    HasDerivAt
      (fun t : ℝ ↦ -(L / (t ^ δ - 1) + t ^ δ * Real.log t / (t ^ δ - 1) ^ 2))
      (x ^ δ * ((x ^ δ - 1) * (δ * L - 1) + δ * (x ^ δ + 1) * Real.log x) /
        ((x ^ δ - 1) ^ 3 * x)) x := by
  have hx0 : 0 < x := by linarith
  have hsub : 0 < x ^ δ - 1 := rpow_sub_one_pos hx hδ
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ δ) (δ * x ^ (δ - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd_sub := hd_rpow.sub_const 1
  have hd_inv : HasDerivAt (fun t : ℝ ↦ L / (t ^ δ - 1))
      ((-L * (δ * x ^ (δ - 1))) / (x ^ δ - 1) ^ 2) x := by
    refine ((hd_sub.inv hsub.ne').const_mul L |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (div_eq_mul_inv L (t ^ δ - 1)).symm)).congr_deriv ?_
    ring
  have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ δ * Real.log t)
      (δ * x ^ (δ - 1) * Real.log x + x ^ δ * x⁻¹) x :=
    hd_rpow.mul (Real.hasDerivAt_log hx0.ne')
  have hd_den : HasDerivAt (fun t : ℝ ↦ (t ^ δ - 1) ^ 2)
      (2 * (x ^ δ - 1) * (δ * x ^ (δ - 1))) x := by
    refine (hd_sub.pow 2).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
  have hd_quot : HasDerivAt (fun t : ℝ ↦ t ^ δ * Real.log t / (t ^ δ - 1) ^ 2)
      (((δ * x ^ (δ - 1) * Real.log x + x ^ δ * x⁻¹) * (x ^ δ - 1) ^ 2 -
        (x ^ δ * Real.log x) * (2 * (x ^ δ - 1) * (δ * x ^ (δ - 1)))) /
          ((x ^ δ - 1) ^ 2) ^ 2) x :=
    hd_num.div hd_den (pow_ne_zero 2 hsub.ne')
  refine (hd_inv.add hd_quot).neg.congr_deriv ?_
  have hrpow_mul : x ^ (δ - 1) * x = x ^ δ := by
    rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
  have hsub_ne : x ^ δ - 1 ≠ 0 := hsub.ne'
  have hx_ne : x ≠ 0 := hx0.ne'
  field_simp
  rw [← hrpow_mul]; ring

private lemma intervalIntegral_phi_deriv_piece {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (∫ x in pSeq k..pSeq (k + 1),
      x ^ δ * Real.exp (-δ * Chebyshev.theta (pSeq k)) *
        ((x ^ δ - 1) * (δ * Chebyshev.theta (pSeq k) - 1) + δ * (x ^ δ + 1) * Real.log x) /
        ((x ^ δ - 1) ^ 3 * x)) =
      (firstPrimesProd (k + 1) : ℝ) ^ (-δ) *
        ((Chebyshev.theta (pSeq k) / (pSeq k ^ δ - 1) +
            pSeq k ^ δ * Real.log (pSeq k) / (pSeq k ^ δ - 1) ^ 2) -
          (Chebyshev.theta (pSeq k) / (pSeq (k + 1) ^ δ - 1) +
            pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2)) := by
  have hle : pSeq k ≤ pSeq (k + 1) := (pSeq_lt_succ k).le
  have hexp := exp_neg_mul_theta_pSeq δ k
  let C : ℝ := (firstPrimesProd (k + 1) : ℝ) ^ (-δ)
  let L : ℝ := Chebyshev.theta (pSeq k)
  have hderiv : ∀ x ∈ Set.uIcc (pSeq k) (pSeq (k + 1)),
      HasDerivAt (fun t : ℝ ↦ C * (-(L / (t ^ δ - 1) + t ^ δ * Real.log t / (t ^ δ - 1) ^ 2)))
        (x ^ δ * C * ((x ^ δ - 1) * (δ * L - 1) + δ * (x ^ δ + 1) * Real.log x) /
          ((x ^ δ - 1) ^ 3 * x)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hle] at hx
    refine ((hasDerivAt_neg_piece_antideriv hδ ((two_le_pSeq k).trans hx.1)).const_mul
      C).congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦
        x ^ δ * C * ((x ^ δ - 1) * (δ * L - 1) + δ * (x ^ δ + 1) * Real.log x) /
          ((x ^ δ - 1) ^ 3 * x)) volume (pSeq k) (pSeq (k + 1)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ δ) (Set.Icc (pSeq k) (pSeq (k + 1))) :=
      (continuousOn_id : ContinuousOn id (Set.Icc (pSeq k) (pSeq (k + 1)))).rpow_const fun y hy ↦
        Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) ((two_le_pSeq k).trans hy.1)))
    have hcont_log : ContinuousOn Real.log (Set.Icc (pSeq k) (pSeq (k + 1))) :=
      continuousOn_id.log fun y hy ↦
        ne_of_gt (lt_of_lt_of_le (by positivity) ((two_le_pSeq k).trans hy.1))
    refine ContinuousOn.div ?_ (((hcont_rpow.sub continuousOn_const).pow 3).mul continuousOn_id)
      fun x hx ↦ mul_ne_zero (pow_ne_zero 3 (rpow_sub_one_pos ((two_le_pSeq k).trans hx.1) hδ).ne')
        (by linarith [(two_le_pSeq k).trans hx.1])
    exact (hcont_rpow.mul continuousOn_const).mul
      (((hcont_rpow.sub continuousOn_const).mul continuousOn_const).add
        ((continuousOn_const.mul (hcont_rpow.add continuousOn_const)).mul hcont_log))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp_rw [hexp]
  change (∫ x in pSeq k..pSeq (k + 1),
      x ^ δ * C * ((x ^ δ - 1) * (δ * L - 1) + δ * (x ^ δ + 1) * Real.log x) /
        ((x ^ δ - 1) ^ 3 * x)) =
    C * ((L / (pSeq k ^ δ - 1) + pSeq k ^ δ * Real.log (pSeq k) / (pSeq k ^ δ - 1) ^ 2) -
      (L / (pSeq (k + 1) ^ δ - 1) +
        pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2))
  rw [heq]; ring

private lemma theta_pSeq_succ_eq_add_log {k : ℕ} :
    Chebyshev.theta (pSeq (k + 1)) = Chebyshev.theta (pSeq k) + Real.log (pSeq (k + 1)) := by
  have h1 := theta_eq_log_firstPrimesProd_on_Ico (k := k) le_rfl (pSeq_lt_succ k)
  have h2 := theta_eq_log_firstPrimesProd_on_Ico (k := k + 1) le_rfl (pSeq_lt_succ (k + 1))
  have hsucc : (firstPrimesProd (k + 2) : ℝ) =
      (firstPrimesProd (k + 1) : ℝ) * pSeq (k + 1) := by
    rw [firstPrimesProd_succ, Nat.cast_mul, pSeq]
  have hpos2 : 0 < pSeq (k + 1) := by linarith [two_le_pSeq (k + 1)]
  rw [h1, h2, hsucc, Real.log_mul (firstPrimesProd_succ_cast_pos k).ne' hpos2.ne']

private lemma a_k_mul_B_step {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (firstPrimesProd (k + 2) : ℝ) ^ (-δ) * Real.log (firstPrimesProd (k + 2) : ℝ) =
      (firstPrimesProd (k + 1) : ℝ) ^ (-δ) *
          (Chebyshev.theta (pSeq k) / (pSeq (k + 1) ^ δ - 1) +
            pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2) -
        (firstPrimesProd (k + 2) : ℝ) ^ (-δ) *
          (Chebyshev.theta (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) +
            pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2) := by
  have hsub : pSeq (k + 1) ^ δ - 1 ≠ 0 := (rpow_sub_one_pos (two_le_pSeq (k + 1)) hδ).ne'
  have htheta_succ := theta_eq_log_firstPrimesProd_on_Ico (k := k + 1) le_rfl (pSeq_lt_succ (k + 1))
  have htheta_step := theta_pSeq_succ_eq_add_log (k := k)
  rw [htheta_succ] at htheta_step
  have hstep1 :
      (firstPrimesProd (k + 1) : ℝ) ^ (-δ) *
          (Chebyshev.theta (pSeq k) / (pSeq (k + 1) ^ δ - 1) +
            pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2) -
        (firstPrimesProd (k + 2) : ℝ) ^ (-δ) *
          (Chebyshev.theta (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) +
            pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2) =
      ((firstPrimesProd (k + 1) : ℝ) ^ (-δ) - (firstPrimesProd (k + 2) : ℝ) ^ (-δ)) *
          (Chebyshev.theta (pSeq k) / (pSeq (k + 1) ^ δ - 1) +
            pSeq (k + 1) ^ δ * Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1) ^ 2) -
        (firstPrimesProd (k + 2) : ℝ) ^ (-δ) *
          (Real.log (pSeq (k + 1)) / (pSeq (k + 1) ^ δ - 1)) := by
    rw [htheta_succ, htheta_step]; ring
  rw [hstep1, a_k_sub_a_succ (δ := δ) k, htheta_step]
  field_simp; ring

private lemma phi_deriv_partial_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
      Real.log (firstPrimesProd (k + 1) : ℝ) *
        (firstPrimesProd (k + 1) : ℝ) ^ (-δ)) =
      (2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 -
        (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
          (Chebyshev.theta (pSeq N) / (pSeq (N + 1) ^ δ - 1) +
            pSeq (N + 1) ^ δ * Real.log (pSeq (N + 1)) / (pSeq (N + 1) ^ δ - 1) ^ 2) -
        ∑ k ∈ Finset.range (N + 1), ∫ x in pSeq k..pSeq (k + 1),
          x ^ δ * Real.exp (-δ * Chebyshev.theta (pSeq k)) *
            ((x ^ δ - 1) * (δ * Chebyshev.theta (pSeq k) - 1) + δ * (x ^ δ + 1) * Real.log x) /
            ((x ^ δ - 1) ^ 3 * x) := by
  induction N with
  | zero =>
    rw [zero_add, Finset.sum_range_one, Finset.sum_range_one,
      intervalIntegral_phi_deriv_piece hδ 0]
    have hp1 : (firstPrimesProd 1 : ℝ) = 2 := by simp [firstPrimesProd_one]
    have htheta0 : Chebyshev.theta 2 = Real.log 2 := by
      have := theta_eq_log_firstPrimesProd_on_Ico (k := 0) le_rfl (pSeq_lt_succ 0)
      simpa [pSeq_zero, firstPrimesProd_one] using this
    have h2 : (2 : ℝ) ^ (-δ) = 1 / (2 : ℝ) ^ δ := by rw [Real.rpow_neg (by norm_num), one_div]
    have hne : (2 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two δ).ne'
    have hsub : (2 : ℝ) ^ δ - 1 ≠ 0 := (rpow_sub_one_pos le_rfl hδ).ne'
    have hsub1 : pSeq 1 ^ δ - 1 ≠ 0 := (rpow_sub_one_pos (two_le_pSeq 1) hδ).ne'
    rw [hp1, pSeq_zero, htheta0, h2]
    field_simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1), Finset.sum_range_succ (n := N + 1), ih,
      intervalIntegral_phi_deriv_piece hδ (N + 1)]
    have h1 : (firstPrimesProd (N + 1 + 1) : ℝ) ^ (-δ) =
        (firstPrimesProd (N + 2) : ℝ) ^ (-δ) := by rfl
    have h2 : Real.log (firstPrimesProd (N + 1 + 1) : ℝ) =
        Real.log (firstPrimesProd (N + 2) : ℝ) := by rfl
    have h3 : pSeq (N + 1 + 1) = pSeq (N + 2) := by rfl
    rw [h1, h2, h3]
    linarith [a_k_mul_B_step hδ N]

private lemma pSeq_succ_le_firstPrimesProd_of_pos {N : ℕ} (hN : 1 ≤ N) :
    pSeq (N + 1) ≤ (firstPrimesProd (N + 1) : ℝ) := by
  have h1 : Nat.nth Nat.Prime (N + 1) ≤ 2 * Nat.nth Nat.Prime N := by
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime N) (Nat.prime_nth_prime N).ne_zero
    by_contra hnot
    exact hq_gt.not_ge (Nat.le_nth_of_lt_nth_succ (lt_of_le_of_lt hq_le (not_le.mp hnot)) hq_prime)
  have h4 : Nat.nth Nat.Prime (N + 1) ≤ firstPrimesProd (N + 1) := by
    rw [firstPrimesProd_succ]
    exact h1.trans (Nat.mul_le_mul_right _ (two_le_firstPrimesProd hN))
  dsimp [pSeq]; exact_mod_cast h4

private lemma tendsto_phi_deriv_boundary {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
        (Chebyshev.theta (pSeq N) / (pSeq (N + 1) ^ δ - 1) +
          pSeq (N + 1) ^ δ * Real.log (pSeq (N + 1)) / (pSeq (N + 1) ^ δ - 1) ^ 2))
      Filter.atTop (nhds 0) := by
  have hden_ge : ∀ N : ℕ, (2 : ℝ) ^ δ - 1 ≤ pSeq (N + 1) ^ δ - 1 := fun N ↦
    sub_le_sub_right (Real.rpow_le_rpow (by norm_num) (two_le_pSeq (N + 1)) hδ.le) 1
  have hc_pos : 0 < (2 : ℝ) ^ δ - 1 := rpow_sub_one_pos le_rfl hδ
  have hlim_half := (summable_primorialSeries (half_pos hδ)).tendsto_atTop_zero
  have hlim_log_l : Filter.Tendsto
      (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
        Real.log (firstPrimesProd (N + 1) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [mul_comm] using (summable_primorialLogSeries hδ).tendsto_atTop_zero
  have hlim_log_p : Filter.Tendsto
      (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) * Real.log (pSeq (N + 1)))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlim_half.const_mul (2 / δ)) ?_ ?_
    · filter_upwards with N
      have hpos1 := firstPrimesProd_succ_cast_pos N
      have h1_p : 1 ≤ pSeq (N + 1) := by linarith [two_le_pSeq (N + 1)]
      exact mul_nonneg (Real.rpow_nonneg hpos1.le _) (Real.log_nonneg h1_p)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hpos1 := firstPrimesProd_succ_cast_pos N
      have hpos_p : 0 < pSeq (N + 1) := by linarith [two_le_pSeq (N + 1)]
      have hlog := Real.log_le_rpow_div hpos_p.le (half_pos hδ)
      have hrpow_le : pSeq (N + 1) ^ (δ / 2) ≤ (firstPrimesProd (N + 1) : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow hpos_p.le (pSeq_succ_le_firstPrimesProd_of_pos hN) (half_pos hδ).le
      have hrpow_mul : (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
          (firstPrimesProd (N + 1) : ℝ) ^ (δ / 2) =
          (firstPrimesProd (N + 1) : ℝ) ^ (-(δ / 2)) := by
        rw [← Real.rpow_add hpos1]; congr 1; ring
      calc
        (firstPrimesProd (N + 1) : ℝ) ^ (-δ) * Real.log (pSeq (N + 1))
            ≤ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) * (pSeq (N + 1) ^ (δ / 2) / (δ / 2)) :=
              mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hpos1.le _)
        _ ≤ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
              ((firstPrimesProd (N + 1) : ℝ) ^ (δ / 2) / (δ / 2)) := by gcongr
        _ = (2 / δ) * (firstPrimesProd (N + 1) : ℝ) ^ (-(δ / 2)) := by
              rw [← mul_div_assoc, hrpow_mul]; ring
  have hlim_theta_div : Filter.Tendsto
      (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
        (Chebyshev.theta (pSeq N) / (pSeq (N + 1) ^ δ - 1)))
      Filter.atTop (nhds 0) := by
    have hsum_lim := hlim_log_l.div_const ((2 : ℝ) ^ δ - 1)
    rw [zero_div] at hsum_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun N ↦ by
        have := rpow_sub_one_pos (two_le_pSeq (N + 1)) hδ
        have := Chebyshev.theta_nonneg (pSeq N)
        have := firstPrimesProd_succ_cast_pos N; positivity)
      (fun N ↦ by
        have htheta_eq := theta_eq_log_firstPrimesProd_on_Ico (k := N) le_rfl (pSeq_lt_succ N)
        rw [htheta_eq, ← mul_div_assoc]
        have h1 : 1 ≤ (firstPrimesProd (N + 1) : ℝ) :=
          by linarith [two_le_firstPrimesProd_succ_cast N]
        have hpos1 := firstPrimesProd_succ_cast_pos N
        exact div_le_div_of_nonneg_left (by positivity) hc_pos (hden_ge N))
  have hlim_term2 : Filter.Tendsto
      (fun N : ℕ ↦ (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
        (pSeq (N + 1) ^ δ * Real.log (pSeq (N + 1)) / (pSeq (N + 1) ^ δ - 1) ^ 2))
      Filter.atTop (nhds 0) := by
    let M : ℝ := 1 / ((1 - (2 : ℝ) ^ (-δ)) ^ 2 * ((2 : ℝ) ^ δ - 1))
    have hcoeff_bound : ∀ N : ℕ, pSeq (N + 1) ^ δ / (pSeq (N + 1) ^ δ - 1) ^ 2 ≤ M := fun N ↦ by
      have hp_ge : (2 : ℝ) ^ δ ≤ pSeq (N + 1) ^ δ :=
        Real.rpow_le_rpow (by norm_num) (two_le_pSeq (N + 1)) hδ.le
      have hp_gt : 1 < pSeq (N + 1) ^ δ := (Real.one_lt_rpow one_lt_two hδ).trans_le hp_ge
      have hp_pos : 0 < pSeq (N + 1) ^ δ := zero_lt_one.trans hp_gt
      have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-δ) := by
        have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ); linarith
      have h1m_le : 1 - (2 : ℝ) ^ (-δ) ≤ 1 - (pSeq (N + 1) ^ δ)⁻¹ := by
        have hinv1 := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two δ) hp_ge
        have hinv2 : ((2 : ℝ) ^ δ)⁻¹ = (2 : ℝ) ^ (-δ) := (Real.rpow_neg (by norm_num) δ).symm
        linarith
      have hid : pSeq (N + 1) ^ δ / (pSeq (N + 1) ^ δ - 1) ^ 2 =
          1 / ((1 - (pSeq (N + 1) ^ δ)⁻¹) ^ 2 * pSeq (N + 1) ^ δ) := by
        have hne : pSeq (N + 1) ^ δ ≠ 0 := hp_pos.ne'
        have hsub : pSeq (N + 1) ^ δ - 1 ≠ 0 := (sub_pos.mpr hp_gt).ne'
        field_simp
      have hpos_sq : 0 < (1 - (pSeq (N + 1) ^ δ)⁻¹) ^ 2 := by
        have : 0 < 1 - (pSeq (N + 1) ^ δ)⁻¹ := lt_of_lt_of_le h1m_pos h1m_le; positivity
      refine hid ▸ (one_div_le_one_div_of_le (mul_pos hpos_sq (sub_pos.mpr hp_gt))
        (mul_le_mul_of_nonneg_left (by linarith) hpos_sq.le)).trans
        (one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos h1m_pos) hc_pos)
          (mul_le_mul (pow_le_pow_left₀ h1m_pos.le h1m_le 2) (hden_ge N) hc_pos.le (by positivity)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim_log_p.const_mul M)
      (fun N ↦ by
        have hpos1 := firstPrimesProd_succ_cast_pos N
        have hpos2 : 0 < pSeq (N + 1) := by linarith [two_le_pSeq (N + 1)]
        have hlog : 0 ≤ Real.log (pSeq (N + 1)) :=
          Real.log_nonneg (by linarith [two_le_pSeq (N + 1)])
        have := rpow_sub_one_pos (two_le_pSeq (N + 1)) hδ; positivity)
      (fun N ↦ by
        have hpos1 := firstPrimesProd_succ_cast_pos N
        have hlog : 0 ≤ Real.log (pSeq (N + 1)) :=
          Real.log_nonneg (by linarith [two_le_pSeq (N + 1)])
        calc
          (firstPrimesProd (N + 1) : ℝ) ^ (-δ) *
              (pSeq (N + 1) ^ δ * Real.log (pSeq (N + 1)) / (pSeq (N + 1) ^ δ - 1) ^ 2)
              = (pSeq (N + 1) ^ δ / (pSeq (N + 1) ^ δ - 1) ^ 2) *
                  ((firstPrimesProd (N + 1) : ℝ) ^ (-δ) * Real.log (pSeq (N + 1))) := by ring
          _ ≤ M * ((firstPrimesProd (N + 1) : ℝ) ^ (-δ) * Real.log (pSeq (N + 1))) :=
                mul_le_mul_of_nonneg_right (hcoeff_bound N) (by positivity))
  simpa [mul_add] using hlim_theta_div.add hlim_term2

/-- Integrability on `(2, ∞)` of the Chebyshev-weighted kernel in the decomposition of
`primorialLogSeries`. -/
lemma integrableOn_theta_mul_rpow_exp {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) / ((x ^ δ - 1) ^ 2 * x))
      (Set.Ioi (2 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₁C₂, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁C₂
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦
        δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) / ((x ^ δ - 1) ^ 2 * x))
      (volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hθ_meas : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    exact ((((measurable_const.mul hθ_meas).mul (measurable_id.pow_const δ)).mul
      ((measurable_const.mul hθ_meas).exp)).div
      ((((measurable_id.pow_const δ).sub measurable_const).pow_const 2).mul
        measurable_id)).aestronglyMeasurable
  let K : ℝ := δ * C₂ * (1 / (δ * Real.log 2) ^ 2 + 1 / 12)
  refine ((exp_neg_integrableOn_Ioi 2 (by positivity : 0 < δ * C₁)).const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hz_pos : 0 < δ * Real.log x := mul_pos hδ (lt_of_lt_of_le hlog2 hlogx)
  have hquot_le : x ^ δ / (x ^ δ - 1) ^ 2 ≤ 1 / (δ * Real.log 2) ^ 2 + 1 / 12 := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    have h1 := exp_div_exp_sub_one_sq_le_inv_sq hz_pos
    have h2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlogx hδ.le) 2)
    linarith
  have hθ_bds := hθ x hx2
  have hexp_θ : Real.exp (-δ * Chebyshev.theta x) ≤ Real.exp (-(δ * C₁) * x) :=
    Real.exp_le_exp.mpr (by nlinarith [hθ_bds.1])
  have hθ_nn := Chebyshev.theta_nonneg x
  have hr_nn := Real.rpow_nonneg hx0.le δ
  have hsub_pos := rpow_sub_one_pos hx2 hδ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hid :
      δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) / ((x ^ δ - 1) ^ 2 * x) =
        δ * (Chebyshev.theta x / x) * (x ^ δ / (x ^ δ - 1) ^ 2) *
          Real.exp (-δ * Chebyshev.theta x) := by field_simp
  rw [hid]
  have hθ_div : Chebyshev.theta x / x ≤ C₂ := (div_le_iff₀ hx0).mpr hθ_bds.2
  have hθ_div_nn : 0 ≤ Chebyshev.theta x / x := div_nonneg hθ_nn hx0.le
  have hquot_nn : 0 ≤ x ^ δ / (x ^ δ - 1) ^ 2 := div_nonneg hr_nn (sq_nonneg _)
  calc
    δ * (Chebyshev.theta x / x) * (x ^ δ / (x ^ δ - 1) ^ 2) * Real.exp (-δ * Chebyshev.theta x)
        ≤ δ * C₂ * (1 / (δ * Real.log 2) ^ 2 + 1 / 12) * Real.exp (-(δ * C₁) * x) := by gcongr
    _ = K * Real.exp (-(δ * C₁) * x) := by dsimp [K]

/-- Integrability on `(2, ∞)` of the cubic-denominator remainder kernel in the decomposition of
`primorialLogSeries`. -/
lemma integrableOn_cubic_mul_exp {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
          (Real.exp (-δ * Chebyshev.theta x) / x))
      (Set.Ioi (2 : ℝ)) := by
  obtain ⟨C₁, _, hC₁_pos, _, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦
        x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
          (Real.exp (-δ * Chebyshev.theta x) / x))
      (volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hθ_meas : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    have hr : Measurable (fun x : ℝ ↦ x ^ δ) := measurable_id.pow_const δ
    exact ((hr.mul (((hr.add measurable_const).mul (Real.measurable_log.comp hr)).sub hr |>.add
      measurable_const) |>.div ((hr.sub measurable_const).pow_const 3)).mul
      ((measurable_const.mul hθ_meas).exp.div measurable_id)).aestronglyMeasurable
  let K : ℝ := (1 / (δ * Real.log 2) ^ 2 + 1) / 2
  refine ((exp_neg_integrableOn_Ioi 2 (by positivity : 0 < δ * C₁)).const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hz_pos : 0 < δ * Real.log x := mul_pos hδ (lt_of_lt_of_le hlog2 hlogx)
  have hexp_eq : x ^ δ = Real.exp (δ * Real.log x) := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hlog_eq : Real.log (x ^ δ) = δ * Real.log x := by rw [Real.log_rpow hx0, mul_comm]
  have hcub_le :
      x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 ≤
        1 / (δ * Real.log 2) ^ 2 + 1 := by
    rw [hlog_eq, hexp_eq]
    have h1 := exp_cubic_quot_le_inv_sq_add_one hz_pos
    have h2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlogx hδ.le) 2)
    linarith
  have hcub_nonneg :
      0 ≤ x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 := by
    rw [hlog_eq, hexp_eq]
    have h_low := one_le_exp_add_one_mul_sub_div hz_pos
    have hexp_gt : 1 < Real.exp (δ * Real.log x) := Real.one_lt_exp_iff.mpr hz_pos
    have hnum : 0 ≤ (Real.exp (δ * Real.log x) + 1) * (δ * Real.log x) -
        Real.exp (δ * Real.log x) + 1 := by rw [le_div_iff₀ (by linarith)] at h_low; linarith
    have := (Real.exp_pos (δ * Real.log x)).le
    have hsub_pos : 0 < Real.exp (δ * Real.log x) - 1 := by linarith
    positivity
  have hexp_θ : Real.exp (-δ * Chebyshev.theta x) ≤ Real.exp (-(δ * C₁) * x) :=
    Real.exp_le_exp.mpr (by nlinarith [(hθ x hx2).1])
  have hsub_pos := rpow_sub_one_pos hx2 hδ
  have hr_nn := Real.rpow_nonneg hx0.le δ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
        (Real.exp (-δ * Chebyshev.theta x) / x)
        ≤ (1 / (δ * Real.log 2) ^ 2 + 1) * (Real.exp (-(δ * C₁) * x) / 2) := by gcongr
    _ = K * Real.exp (-(δ * C₁) * x) := by dsimp [K]; ring

/-- Exact integral decomposition of $\Phi(\delta)$ (`primorialLogSeries δ`) on $(2, \infty)$ for
$\delta > 0$:
$$\Phi(\delta) = \frac{2^{\delta} \log 2}{(2^{\delta} - 1)^2}
  - \int_2^{\infty}
    \frac{\delta \vartheta(x) x^{\delta} e^{-\delta \vartheta(x)}}{(x^{\delta} - 1)^2 x}\,dx
  - \int_2^{\infty}
    \frac{x^{\delta}((x^{\delta} + 1)\log(x^{\delta}) - x^{\delta} + 1)}{(x^{\delta} - 1)^3}
    \frac{e^{-\delta \vartheta(x)}}{x}\,dx.$$ -/
theorem primorialLogSeries_eq_sub_integrals {δ : ℝ} (hδ : 0 < δ) :
    primorialLogSeries δ =
      (2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 -
        (∫ x in Set.Ioi (2 : ℝ),
          δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
            ((x ^ δ - 1) ^ 2 * x)) -
        (∫ x in Set.Ioi (2 : ℝ),
          x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
            (Real.exp (-δ * Chebyshev.theta x) / x)) := by
  have hint1 := integrableOn_theta_mul_rpow_exp hδ
  have hint2 := integrableOn_cubic_mul_exp hδ
  have hint_sum : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        x ^ δ * Real.exp (-δ * Chebyshev.theta x) *
          ((x ^ δ - 1) * (δ * Chebyshev.theta x - 1) + δ * (x ^ δ + 1) * Real.log x) /
          ((x ^ δ - 1) ^ 3 * x))
      (Set.Ioi (2 : ℝ)) := by
    refine (hint1.add hint2).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := lt_trans zero_lt_two hx
    have hsub : x ^ δ - 1 ≠ 0 := (rpow_sub_one_pos (le_of_lt hx) hδ).ne'
    have hlog : Real.log (x ^ δ) = δ * Real.log x := by rw [Real.log_rpow hx0, mul_comm]
    simp only [Pi.add_apply, hlog]
    have hx_ne : x ≠ 0 := hx0.ne'
    field_simp; ring
  have hsum_int :
      (∫ x in Set.Ioi (2 : ℝ),
        x ^ δ * Real.exp (-δ * Chebyshev.theta x) *
          ((x ^ δ - 1) * (δ * Chebyshev.theta x - 1) + δ * (x ^ δ + 1) * Real.log x) /
          ((x ^ δ - 1) ^ 3 * x)) =
      (∫ x in Set.Ioi (2 : ℝ),
        δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
          ((x ^ δ - 1) ^ 2 * x)) +
      (∫ x in Set.Ioi (2 : ℝ),
        x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
          (Real.exp (-δ * Chebyshev.theta x) / x)) := by
    rw [← MeasureTheory.integral_add hint1 hint2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans zero_lt_two hx
    have hsub : x ^ δ - 1 ≠ 0 := (rpow_sub_one_pos (le_of_lt hx) hδ).ne'
    have hlog : Real.log (x ^ δ) = δ * Real.log x := by rw [Real.log_rpow hx0, mul_comm]
    simp only [hlog]
    have hx_ne : x ≠ 0 := hx0.ne'
    field_simp; ring
  let g : ℕ → ℝ := fun k ↦ ∫ x in pSeq k..pSeq (k + 1),
    x ^ δ * Real.exp (-δ * Chebyshev.theta (pSeq k)) *
      ((x ^ δ - 1) * (δ * Chebyshev.theta (pSeq k) - 1) + δ * (x ^ δ + 1) * Real.log x) /
      ((x ^ δ - 1) ^ 3 * x)
  have hpiece : ∀ k : ℕ,
      (∫ x in Set.Ioc (pSeq k) (pSeq (k + 1)),
        x ^ δ * Real.exp (-δ * Chebyshev.theta x) *
          ((x ^ δ - 1) * (δ * Chebyshev.theta x - 1) + δ * (x ^ δ + 1) * Real.log x) /
          ((x ^ δ - 1) ^ 3 * x)) = g k := fun k ↦ by
    dsimp [g]
    rw [intervalIntegral.integral_of_le (pSeq_lt_succ k).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [theta_eq_log_firstPrimesProd_on_Ico hx.1.le hx.2,
      ← theta_eq_log_firstPrimesProd_on_Ico (k := k) le_rfl (pSeq_lt_succ k)]
  have hhasSum : HasSum g
      (∫ x in Set.Ioi (2 : ℝ),
        x ^ δ * Real.exp (-δ * Chebyshev.theta x) *
          ((x ^ δ - 1) * (δ * Chebyshev.theta x - 1) + δ * (x ^ δ + 1) * Real.log x) /
          ((x ^ δ - 1) ^ 3 * x)) := by
    have hs := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
      pairwise_disjoint_Ioc_pSeq (by rwa [iUnion_Ioc_pSeq])
    rw [iUnion_Ioc_pSeq] at hs
    exact hs.congr_fun (fun k ↦ (hpiece k).symm)
  have hg_lim_succ := hhasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hphi_lim_succ := (summable_primorialLogSeries hδ).hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have hrhs_lim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        Real.log (firstPrimesProd (k + 1) : ℝ) * (firstPrimesProd (k + 1) : ℝ) ^ (-δ))
      Filter.atTop
      (nhds ((2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 -
        ∫ x in Set.Ioi (2 : ℝ),
          x ^ δ * Real.exp (-δ * Chebyshev.theta x) *
            ((x ^ δ - 1) * (δ * Chebyshev.theta x - 1) + δ * (x ^ δ + 1) * Real.log x) /
            ((x ^ δ - 1) ^ 3 * x))) := by
    have hcomb := ((tendsto_const_nhds (x := (2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2)).sub
      (tendsto_phi_deriv_boundary hδ)).sub hg_lim_succ
    rw [sub_zero] at hcomb
    exact hcomb.congr fun N ↦ (phi_deriv_partial_sum hδ N).symm
  have heq := tendsto_nhds_unique hphi_lim_succ hrhs_lim
  rw [hsum_int, ← primorialLogSeries_def] at heq
  linarith

/-- For every $\delta > 0$, `primorialLogSeries δ` is strictly positive and therefore does not
equal the sign-inverted integral decomposition printed on lines 320–323 of `main.tex`. -/
theorem primorialLogSeries_ne_printed_decomp {δ : ℝ} (hδ : 0 < δ) :
    primorialLogSeries δ ≠
      -(2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 +
        (∫ x in Set.Ioi (2 : ℝ),
          δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
            ((x ^ δ - 1) ^ 2 * x)) +
        (∫ x in Set.Ioi (2 : ℝ),
          x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
            (Real.exp (-δ * Chebyshev.theta x) / x)) := by
  have hpos := primorialLogSeries_pos hδ
  have heq := primorialLogSeries_eq_sub_integrals hδ
  intro hcontra
  rw [neg_mul, neg_div] at hcontra
  linarith

/-- At $\delta = 1$, `primorialLogSeries 1` is strictly positive and therefore not equal to its
negated integral decomposition. -/
theorem primorialLogSeries_one_ne_printed_decomp :
    primorialLogSeries 1 ≠
      -(2 : ℝ) ^ (1 : ℝ) * Real.log 2 / ((2 : ℝ) ^ (1 : ℝ) - 1) ^ 2 +
        (∫ x in Set.Ioi (2 : ℝ),
          (1 : ℝ) * Chebyshev.theta x * x ^ (1 : ℝ) * Real.exp (-(1 : ℝ) * Chebyshev.theta x) /
            ((x ^ (1 : ℝ) - 1) ^ 2 * x)) +
        (∫ x in Set.Ioi (2 : ℝ),
          x ^ (1 : ℝ) * ((x ^ (1 : ℝ) + 1) * Real.log (x ^ (1 : ℝ)) - x ^ (1 : ℝ) + 1) /
            (x ^ (1 : ℝ) - 1) ^ 3 * (Real.exp (-(1 : ℝ) * Chebyshev.theta x) / x)) :=
  primorialLogSeries_ne_printed_decomp one_pos

end Papers.arxiv_2207_09410
