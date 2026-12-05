module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BallKhintchine
public import PaperLib.Probability.Concentration.SphericalKhintchine
public import Papers.arxiv_2211_04406.Preliminaries
public import Papers.arxiv_2211_04406.RandomCoding

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Khinchin Inequality Proofs for Spherical and Ball Codes

This module formalizes Sections 12.2 (`\label{sec:spherical-khinchin}`) and 12.3
(`\label{sec:ball-codes}`) of `arXiv:2211.04406` under standard Lean axioms, establishing:
- the repaired König–Kwapień sharp spherical Khintchine inequality (`\label{thm:khinchin-spherical}`
  for `2 ≤ n` and `2 ≤ p`), the second-moment identity (`\label{eqn:2mmt-indep}`), and the Gaussian
  moment representation of `C_{n, p}`,
- the Khintchine + power Chebyshev + Stirling exponential tail bound with `p = η * n`, yielding
  Proof 2 of `\label{thm:lb-spherical}` via random coding with expurgation,
- König–Kwapień Proposition 4 (`ball_to_sphere_moment_identity`), the repaired sharp ball
  Khintchine inequality (`\label{thm:khinchin-ball}` for `1 ≤ n` and `2 ≤ p`), and its exponential
  tail bound for sums of i.i.d. uniform ball vectors.

## Main declarations

- `Papers.«arxiv-2211.04406».scaledSphereMeasure`: scaled uniform sphere law on `S^{n-1}(√(n * P))`.
- `Papers.«arxiv-2211.04406».khinchin_spherical`: repaired `\label{thm:khinchin-spherical}`
  (`\label{eqn:khinchin-ineq}`) for `2 ≤ n` and `2 ≤ p`.
- `Papers.«arxiv-2211.04406».second_moment_sum_uniformSphere`: second-moment identity
  `\label{eqn:2mmt-indep}`.
- `Papers.«arxiv-2211.04406».sphericalKhintchineConst_eq_gaussian_moment`: Gaussian moment formula
  `C_{n, p} = (𝔼 ‖(√n)⁻¹ • G‖ ^ p) ^ (1 / p)`.
- `Papers.«arxiv-2211.04406».spherical_avgRadSq_tail_le_khinchin`,
  `Papers.«arxiv-2211.04406».tendsto_khinchin_spherical_tail_exponent`,
  `Papers.«arxiv-2211.04406».khinchin_spherical_tail_exponent`: finite-`n` Khintchine + Chebyshev
  bound and Stirling asymptotic exponent `(1 / 2) * (-η + log (1 + η))`.
- `Papers.«arxiv-2211.04406».lb_spherical_via_khinchin`: Proof 2 of `\label{thm:lb-spherical}`
  (`\label{eqn:bound-spherical}`).
- `Papers.«arxiv-2211.04406».ball_to_sphere_moment_identity`: König–Kwapień Proposition 4.
- `Papers.«arxiv-2211.04406».khinchin_ball`: repaired `\label{thm:khinchin-ball}`.
- `Papers.«arxiv-2211.04406».khinchin_ball_sum_tail_exponent`: exponential upper-tail bound for
  sums of i.i.d. uniform ball vectors in `Bⁿ(√(n * P))`.

## Source correspondence

Corresponds to Section 12.2 (`\label{sec:spherical-khinchin}`, `\label{thm:khinchin-spherical}`,
`\label{eqn:khinchin-ineq}`, `\label{eqn:2mmt-indep}`, `\label{eqn:to-apply-khinchin}`,
`\label{eqn:to-set-p}`, Proof 2 of `\label{thm:lb-spherical}`) and Section 12.3
(`\label{sec:ball-codes}`, König–Kwapień Proposition 4, `\label{thm:khinchin-ball}`) of
`arXiv:2211.04406`.

## Formalization Notes

In Theorem 21 (`\label{thm:khinchin-spherical}`, compiled line 1615) and Theorem 23
(`\label{thm:khinchin-ball}`, compiled line 1708), the moment range is printed as `1 ≤ p < ∞`,
whereas the König–Kwapień sharp Khintchine inequalities hold for `2 ≤ p < ∞` and fail at `p = 1`
(e.g. `n = 2, p = 1` on the sphere and `n = 1, p = 1` on the ball). This module formalizes the
repaired `2 ≤ p` statements; `p = 1` counterexamples are in `ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti.Probability
open scoped BigOperators ENNReal RealInnerProductSpace

private lemma tendsto_inv_mul_log_gamma_linear {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) *
        (Real.log (Real.Gamma (c * (n : ℝ))) -
          (c * (n : ℝ) - 1 / 2) * Real.log (c * (n : ℝ)) + c * (n : ℝ)))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (|Real.log (2 * Real.pi) / 2| + 2 / c) / (n : ℝ))
    ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hst := abs_log_gamma_add_one_div_stirling_le hcn_pos
  have hGpos : 0 < Real.Gamma (c * (n : ℝ)) := Real.Gamma_pos_of_pos hcn_pos
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * (c * (n : ℝ))) *
      (c * (n : ℝ) / Real.exp 1) ^ (c * (n : ℝ)) := by positivity
  rw [show Real.log (Real.Gamma (c * (n : ℝ) + 1) /
        (Real.sqrt (2 * Real.pi * (c * (n : ℝ))) * (c * (n : ℝ) / Real.exp 1) ^ (c * (n : ℝ)))) =
        (Real.log (Real.Gamma (c * (n : ℝ))) -
          (c * (n : ℝ) - 1 / 2) * Real.log (c * (n : ℝ)) + c * (n : ℝ)) -
          Real.log (2 * Real.pi) / 2 by
      rw [Real.Gamma_add_one hcn_pos.ne', Real.log_div (mul_pos hcn_pos hGpos).ne' hden_pos.ne',
        Real.log_mul hcn_pos.ne' hGpos.ne', Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne'
          (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_sqrt (by positivity), Real.log_mul (by positivity) hcn_pos.ne',
        Real.log_rpow (by positivity), Real.log_div hcn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring] at hst
  have htri : |Real.log (Real.Gamma (c * (n : ℝ))) -
        (c * (n : ℝ) - 1 / 2) * Real.log (c * (n : ℝ)) + c * (n : ℝ)| ≤
      |Real.log (2 * Real.pi) / 2| + 2 / (c * (n : ℝ)) := by
    have h1 := abs_add_le ((Real.log (Real.Gamma (c * (n : ℝ))) - (c * (n : ℝ) - 1 / 2) *
        Real.log (c * (n : ℝ)) + c * (n : ℝ)) - Real.log (2 * Real.pi) / 2)
      (Real.log (2 * Real.pi) / 2)
    simp only [sub_add_cancel] at h1; linarith
  have hinv_le : 2 / (c * (n : ℝ)) ≤ 2 / c :=
    div_le_div_of_nonneg_left zero_le_two hc (le_mul_of_one_le_right hc.le (by exact_mod_cast hn))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 hn_pos), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (htri.trans (by linarith)) hn_pos.le

private lemma tendsto_inv_mul_log_gamma_ratio {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) *
        (Real.log (Real.Gamma ((1 + α) * (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) -
          (α / 2) * (n : ℝ) * Real.log ((n : ℝ) / 2)))
      atTop (nhds (((1 + α) / 2) * Real.log (1 + α) - α / 2)) := by
  have h1 := tendsto_inv_mul_log_gamma_linear (c := (1 + α) / 2) (by positivity)
  have h2 := tendsto_inv_mul_log_gamma_linear (c := 1 / 2) (by positivity)
  have h3 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) * (Real.log (1 + α) / (n : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
  refine (show Tendsto _ atTop (nhds (((1 + α) / 2) * Real.log (1 + α) - α / 2)) by
    simpa only [sub_zero, add_zero] using (tendsto_const_nhds.add (h1.sub h2)).sub h3).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1α : 0 < 1 + α := by linarith
  have hG1 : 0 < Real.Gamma ((1 + α) * ((n : ℝ) / 2)) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [show (1 + α) / 2 * (n : ℝ) = (1 + α) * ((n : ℝ) / 2) by ring,
    show (1 : ℝ) / 2 * (n : ℝ) = (n : ℝ) / 2 by ring,
    show (1 + α) * (n : ℝ) / 2 = (1 + α) * ((n : ℝ) / 2) by ring,
    Real.log_div hG1.ne' hG2.ne', Real.log_mul h1α.ne' (half_pos hn_pos).ne']
  field_simp [hn_pos.ne']; ring

private lemma tendsto_khinchin_spherical_tail_exponent_param {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        ((sphericalKhintchineConst n (α * (n : ℝ))) ^ (α * (n : ℝ)) *
          (1 + η) ^ (-(α * (n : ℝ)) / 2)))
      atTop (nhds ((1 / 2) * ((1 + α) * Real.log (1 + α) - α - α * Real.log (1 + η)))) := by
  have hcomb := (tendsto_inv_mul_log_gamma_ratio hα).sub
    (tendsto_const_nhds (x := (α / 2) * Real.log (1 + η)))
  rw [show ((1 + α) / 2) * Real.log (1 + α) - α / 2 - (α / 2) * Real.log (1 + η) =
      (1 / 2) * ((1 + α) * Real.log (1 + α) - α - α * Real.log (1 + η)) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_pos : 0 < α * (n : ℝ) := mul_pos hα hn_pos
  have h1η : 0 < 1 + η := by linarith
  have hG1 : 0 < Real.Gamma ((α * (n : ℝ) + (n : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hC_pow : (sphericalKhintchineConst n (α * (n : ℝ))) ^ (α * (n : ℝ)) =
      (2 / (n : ℝ)) ^ (α * (n : ℝ) / 2) *
        (Real.Gamma ((α * (n : ℝ) + (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) / 2)) := by
    rw [sphericalKhintchineConst_def,
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_pos hG1 hG2).le _),
      ← Real.rpow_mul (div_pos hG1 hG2).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [hC_pow, Real.log_mul (by positivity) (Real.rpow_pos_of_pos h1η _).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (div_pos hG1 hG2).ne',
    Real.log_rpow (by positivity), Real.log_rpow h1η,
    show (2 : ℝ) / (n : ℝ) = ((n : ℝ) / 2)⁻¹ by field_simp [hn_pos.ne'],
    Real.log_inv, show (α * (n : ℝ) + (n : ℝ)) / 2 = (1 + α) * (n : ℝ) / 2 by ring]
  field_simp [hn_pos.ne']; ring

private lemma rpow_khinchin_div_sqrt_eq {c L η p : ℝ} (hL : 0 < L) (h1η : 0 < 1 + η) :
    (c ^ p * L ^ (p / 2)) / (Real.sqrt (L * (1 + η))) ^ p = c ^ p * (1 + η) ^ (-p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring,
    Real.mul_rpow hL.le h1η.le, neg_div, Real.rpow_neg h1η.le]
  field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos h1η _).ne']

private lemma khinchin_rhs_le_exp {n : ℕ} (hn : 1 ≤ n) {η ε : ℝ} (hη : 0 < η)
    (hlog : (1 / (n : ℝ)) * Real.log
        ((sphericalKhintchineConst n (η * (n : ℝ))) ^ (η * (n : ℝ)) *
          (1 + η) ^ (-(η * (n : ℝ)) / 2)) < (1 / 2) * (-η + Real.log (1 + η)) + ε) :
    (sphericalKhintchineConst n (η * (n : ℝ))) ^ (η * (n : ℝ)) *
        (1 + η) ^ (-(η * (n : ℝ)) / 2) ≤
      Real.exp (-(n : ℝ) * ((1 / 2) * (η - Real.log (1 + η)) - ε)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (sphericalKhintchineConst n (η * (n : ℝ))) ^ (η * (n : ℝ)) *
      (1 + η) ^ (-(η * (n : ℝ)) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (sphericalKhintchineConst_pos hn (by positivity)) _)
      (Real.rpow_pos_of_pos (by linarith) _)
  rw [← Real.exp_log hpos]; refine Real.exp_le_exp.2 ?_
  have hmul := mul_le_mul_of_nonneg_left hlog.le hn_pos.le
  rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul; linarith

private lemma eta_pos_of_lt_plotkin {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P)
    (hNP : N / P < ((L : ℝ) - 1) / (L : ℝ)) :
    0 < ((L : ℝ) - 1) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h1 : (L : ℝ) * N < ((L : ℝ) - 1) * P := by
    have := (div_lt_div_iff₀ hP hL_pos).1 hNP; linarith
  exact mul_pos hLm1_pos (sub_pos.2 ((div_lt_one (by positivity)).2 h1))

public section

/-- Scaled uniform sphere measure on `S^{n-1}(√(n * P))` in `ℝⁿ`, defaulting to `Measure.dirac 0`
at `n = 0`. -/
noncomputable def scaledSphereMeasure (P : ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  if n = 0 then Measure.dirac 0
  else (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))

/-- Unfolding lemma for `scaledSphereMeasure`. -/
theorem scaledSphereMeasure_def (P : ℝ) (n : ℕ) :
    scaledSphereMeasure P n =
      if n = 0 then Measure.dirac 0
      else (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- `scaledSphereMeasure P n` is a probability measure for every `P : ℝ` and `n : ℕ`. -/
theorem isProbabilityMeasure_scaledSphereMeasure (P : ℝ) (n : ℕ) :
    IsProbabilityMeasure (scaledSphereMeasure P n) := by
  rw [scaledSphereMeasure_def]
  split_ifs with hn0
  · infer_instance
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      infer_instance
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma scaledSphereMeasure_compl_closedBall_eq_zero {P : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    scaledSphereMeasure P n (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [scaledSphereMeasure_def, ite_eq_right_iff.2 fun h ↦ absurd h hn0,
    Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet.compl]
  have hpre : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) ⁻¹'
      (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = ∅ := by
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere, mul_one, le_refl, not_true,
      mem_empty_iff_false]
  rw [hpre, measure_empty]

/-! ### Section 12.2: Sharp Spherical Khintchine Inequality and Second-Moment Identity -/

/-- Repaired sharp spherical Khintchine inequality (`\label{thm:khinchin-spherical}`,
`\label{eqn:khinchin-ineq}`): for `2 ≤ n`, `2 ≤ p`, and independent random vectors
`U : Fin k → Ω → S^{n-1}` distributed uniformly on the unit sphere,
`(𝔼 ‖∑ i, α i • U i‖ ^ p) ^ (1 / p) ≤ C_{n, p} * √(∑ i, α i ^ 2)`. -/
theorem khinchin_spherical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {U : Fin k → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (α : Fin k → ℝ) :
    (∫ ω, ‖∑ i : Fin k, α i • (U i ω : EuclideanSpace ℝ (Fin n))‖ ^ p ∂P) ^ (1 / p) ≤
      sphericalKhintchineConst n p * Real.sqrt (∑ i : Fin k, α i ^ 2) :=
  uniformSphere_khintchine_le hn hp hindep hlaw α

/-- Second-moment identity for weighted sums of independent uniform unit-sphere vectors
(`\label{eqn:2mmt-indep}`): `√(𝔼 ‖∑ i, α i • U i‖ ^ 2) = √(∑ i, α i ^ 2)`. -/
theorem second_moment_sum_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ}
    {U : Fin k → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (α : Fin k → ℝ) :
    Real.sqrt (∫ ω, ‖∑ i : Fin k, α i • (U i ω : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂P) =
      Real.sqrt (∑ i : Fin k, α i ^ 2) := by
  have hcoe_int : Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u : EuclideanSpace ℝ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun u ↦ by simp)
  have hcoord_meas : ∀ ℓ : Fin n, Measurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u : EuclideanSpace ℝ (Fin n)) ℓ) :=
    fun ℓ ↦ ((continuous_apply ℓ).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).measurable
  have hmean_coord : ∀ (i : Fin k) (ℓ : Fin n),
      ∫ ω, (U i ω : EuclideanSpace ℝ (Fin n)) ℓ ∂P = 0 := fun i ℓ ↦ by
    have hmap := integral_map (μ := P) (φ := U i)
      (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u : EuclideanSpace ℝ (Fin n)) ℓ)
      (hlaw i).aemeasurable (hcoord_meas ℓ).aestronglyMeasurable
    rw [(hlaw i).map_eq] at hmap
    rw [← hmap, show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (u : EuclideanSpace ℝ (Fin n)) ℓ) =
        fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪EuclideanSpace.single ℓ (1 : ℝ), (u : EuclideanSpace ℝ (Fin n))⟫ from
        funext fun u ↦ by simp [EuclideanSpace.inner_single_left],
      integral_inner hcoe_int, integral_coe_uniformSphereMeasure, inner_zero_right]
  have hcoord_int : ∀ (i : Fin k) (ℓ : Fin n),
      Integrable (fun ω ↦ (U i ω : EuclideanSpace ℝ (Fin n)) ℓ) P := fun i ℓ ↦
    Integrable.of_bound
      ((hcoord_meas ℓ).aestronglyMeasurable.comp_aemeasurable (hlaw i).aemeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        have hle := PiLp.norm_apply_le (U i ω : EuclideanSpace ℝ (Fin n)) ℓ
        rwa [norm_eq_of_mem_sphere (U i ω)] at hle)
  have hprod_int : ∀ (i j : Fin k) (ℓ : Fin n), Integrable
      (fun ω ↦ (U i ω : EuclideanSpace ℝ (Fin n)) ℓ * (U j ω : EuclideanSpace ℝ (Fin n)) ℓ) P :=
    fun i j ℓ ↦ Integrable.of_bound
      ((hcoord_int i ℓ).aestronglyMeasurable.mul (hcoord_int j ℓ).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        have hi := PiLp.norm_apply_le (U i ω : EuclideanSpace ℝ (Fin n)) ℓ
        have hj := PiLp.norm_apply_le (U j ω : EuclideanSpace ℝ (Fin n)) ℓ
        rw [norm_eq_of_mem_sphere (U i ω)] at hi; rw [norm_eq_of_mem_sphere (U j ω)] at hj
        rw [norm_mul]
        nlinarith [norm_nonneg ((U i ω : EuclideanSpace ℝ (Fin n)) ℓ),
          norm_nonneg ((U j ω : EuclideanSpace ℝ (Fin n)) ℓ)])
  have hinner_eq : ∀ (i j : Fin k),
      (fun ω ↦ ⟪(U i ω : EuclideanSpace ℝ (Fin n)), (U j ω : EuclideanSpace ℝ (Fin n))⟫) =
        fun ω ↦ ∑ ℓ : Fin n, (U i ω : EuclideanSpace ℝ (Fin n)) ℓ *
          (U j ω : EuclideanSpace ℝ (Fin n)) ℓ := fun i j ↦ funext fun ω ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [mul_comm]
  have hinner_zero : ∀ i j : Fin k, i ≠ j →
      ∫ ω, ⟪(U i ω : EuclideanSpace ℝ (Fin n)), (U j ω : EuclideanSpace ℝ (Fin n))⟫ ∂P = 0 := by
    intro i j hij
    rw [hinner_eq i j, integral_finsetSum _ fun ℓ _ ↦ hprod_int i j ℓ]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hindep_coord : IndepFun (fun ω ↦ (U i ω : EuclideanSpace ℝ (Fin n)) ℓ)
        (fun ω ↦ (U j ω : EuclideanSpace ℝ (Fin n)) ℓ) P :=
      (hindep.indepFun hij).comp (hcoord_meas ℓ) (hcoord_meas ℓ)
    rw [hindep_coord.integral_fun_mul_eq_mul_integral
      (hcoord_int i ℓ).aestronglyMeasurable (hcoord_int j ℓ).aestronglyMeasurable,
      hmean_coord i ℓ, zero_mul]
  have hnorm_expand : (fun ω ↦ ‖∑ i : Fin k, α i • (U i ω : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
      fun ω ↦ (∑ i : Fin k, α i ^ 2) + ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
        α p.1 * α p.2 *
          ⟪(U p.1 ω : EuclideanSpace ℝ (Fin n)), (U p.2 ω : EuclideanSpace ℝ (Fin n))⟫ := by
    ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← Finset.sum_product',
      ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin k))),
      Finset.sum_diag]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (U i ω)]; ring
    · exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hinner_int : ∀ p : Fin k × Fin k, Integrable (fun ω ↦ α p.1 * α p.2 *
      ⟪(U p.1 ω : EuclideanSpace ℝ (Fin n)), (U p.2 ω : EuclideanSpace ℝ (Fin n))⟫) P :=
    fun p ↦ (hinner_eq p.1 p.2 ▸ integrable_finsetSum _ fun ℓ _ ↦ hprod_int p.1 p.2 ℓ).const_mul _
  have hoff_zero : ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
      ∫ ω, α p.1 * α p.2 *
        ⟪(U p.1 ω : EuclideanSpace ℝ (Fin n)), (U p.2 ω : EuclideanSpace ℝ (Fin n))⟫ ∂P = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [integral_const_mul, hinner_zero p.1 p.2 (Finset.mem_offDiag.1 hp).2.2, mul_zero]
  congr 1
  rw [hnorm_expand, integral_add (integrable_const _)
      (integrable_finsetSum _ fun p _ ↦ hinner_int p),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun p _ ↦ hinner_int p,
    hoff_zero, add_zero]

/-- Gaussian moment representation of the sharp spherical Khintchine constant (`L1644`):
for `1 ≤ n` and `0 < p`,
`C_{n, p} = (𝔼 ‖(√n)⁻¹ • G‖ ^ p) ^ (1 / p)` where `G ~ N(0, I_n)`. -/
theorem sphericalKhintchineConst_eq_gaussian_moment {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    sphericalKhintchineConst n p =
      (∫ x : EuclideanSpace ℝ (Fin n),
        ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) := by
  have h := sphericalKhintchineConst_rpow_eq_integral_stdGaussian hn hp
  simp only [one_div] at h ⊢
  rw [← h, ← Real.rpow_mul (sphericalKhintchineConst_nonneg hn hp.le),
    mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-! ### Khintchine + Power Chebyshev + Stirling Tail Bound (`\label{eqn:to-apply-khinchin}`) -/

/-- Finite-`n` Khintchine + power Chebyshev tail bound (`\label{eqn:to-apply-khinchin}`):
for `2 ≤ n`, `2 ≤ L`, `0 < P`, `N / P < (L - 1) / L`, and `2 ≤ p`, if `X_1, ..., X_L` are i.i.d.
uniform on `S^{n-1}(√(n * P))`, then with `η = (L - 1) * (1 - L * N / ((L - 1) * P))`,
`P(avgRadSq(X) ≤ n * N) ≤ C_{n, p}^p * (1 + η)^(-p / 2)`. -/
theorem spherical_avgRadSq_tail_le_khinchin {n L : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ L) {P N p : ℝ}
    (hP : 0 < P) (hNP : N / P < ((L : ℝ) - 1) / (L : ℝ)) (hp : 2 ≤ p) :
    let η : ℝ := ((L : ℝ) - 1) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P))
    let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))
    (Measure.pi (fun _ : Fin L ↦ μ)).real {x | avgRadSq x ≤ (n : ℝ) * N} ≤
      (sphericalKhintchineConst n p) ^ p * (1 + η) ^ (-p / 2) := by
  intro η μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hη_pos : 0 < η := eta_pos_of_lt_plotkin hL hP hNP
  have h1η_pos : 0 < 1 + η := by linarith
  have h1η_eq : 1 + η = (L : ℝ) * (P - N) / P := by
    dsimp only [η]; field_simp [hLm1_pos.ne', hP.ne']; ring
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let ν : Measure (Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Measure.pi (fun _ : Fin L ↦ σ)
  let scale : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))
  let scalePi : (Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (Fin L → EuclideanSpace ℝ (Fin n)) := fun u i ↦ scale (u i)
  have hscale_meas : Measurable scale := by fun_prop
  have hscalePi_meas : Measurable scalePi :=
    Measurable.of_eval fun i ↦ hscale_meas.comp (measurable_pi_apply i)
  have hpi_map : Measure.pi (fun _ : Fin L ↦ μ) = ν.map scalePi :=
    (Measure.pi_map_pi (f := fun _ ↦ scale) fun _ ↦ hscale_meas.aemeasurable).symm
  have hpre : scalePi ⁻¹' {x | avgRadSq x ≤ (n : ℝ) * N} =
      {u | Real.sqrt ((L : ℝ) * (1 + η)) ≤
        ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖} := by
    ext u; simp only [mem_preimage, mem_ofPred_eq, scalePi]
    have hnorms : ∀ i : Fin L, ‖scale (u i)‖ = Real.sqrt ((n : ℝ) * P) := fun i ↦ by
      simp [scale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere]
    rw [avgRadSq_eq_of_spherical (by omega) hP.le hnorms, centroid_def,
      show ∑ i : Fin L, scale (u i) =
          Real.sqrt ((n : ℝ) * P) • ∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n)) by
        simp only [scale, Finset.smul_sum],
      smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity)]
    have hrhs_eq : (L : ℝ) * (1 + η) = (L : ℝ) ^ 2 * (P - N) / P := by
      rw [h1η_eq]; field_simp [hP.ne']
    constructor
    · intro hle; refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩; rw [hrhs_eq, div_le_iff₀ hP]
      have hmul := mul_le_mul_of_nonneg_left (show (n : ℝ) * (P - N) ≤
          ((L : ℝ) ^ 2)⁻¹ * ((n : ℝ) * P) *
            ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ 2 by linarith) (pow_pos hL_pos 2).le
      rw [show (L : ℝ) ^ 2 * (((L : ℝ) ^ 2)⁻¹ * ((n : ℝ) * P) *
            ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
          (n : ℝ) * (‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ 2 * P) by
        field_simp [hL_pos.ne']] at hmul
      nlinarith
    · intro hge
      have hsq : (L : ℝ) * (1 + η) ≤ ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        simpa only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (L : ℝ) * (1 + η))] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
      rw [hrhs_eq, div_le_iff₀ hP] at hsq
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hn_pos.le) (pow_pos hL_pos 2).le
      rw [show (n : ℝ) * ((L : ℝ) ^ 2 * (P - N)) / (L : ℝ) ^ 2 = (n : ℝ) * (P - N) by
          field_simp [hL_pos.ne'],
        show (n : ℝ) * (‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ 2 * P) / (L : ℝ) ^ 2 =
          ((L : ℝ) ^ 2)⁻¹ * ((n : ℝ) * P) *
            ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ 2 by field_simp [hL_pos.ne']] at hdiv
      linarith
  rw [hpi_map, Measure.real,
    Measure.map_apply hscalePi_meas (measurableSet_le (measurable_avgRadSq n L) measurable_const),
    hpre, ← Measure.real]
  have hint : Integrable (fun u : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ p) ν := by
    refine Integrable.of_bound
      (((Finset.measurable_sum _ fun i _ ↦
        measurable_subtype_coe.comp (measurable_pi_apply i)).norm.pow_const p).aestronglyMeasurable)
      ((L : ℝ) ^ p) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
    calc ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖
        ≤ ∑ i : Fin L, ‖(u i : EuclideanSpace ℝ (Fin n))‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [norm_eq_of_mem_sphere]
  have hcheb := chebyshev_power_ineq (μ := ν)
    (X := fun u ↦ ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖)
    (fun _ ↦ norm_nonneg _) (by linarith : 0 < p) hint (Real.sqrt_pos.2 (mul_pos hL_pos h1η_pos))
  have hindep : iIndepFun (fun (i : Fin L) (u : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
      u i) ν := iIndepFun_pi (μ := fun _ : Fin L ↦ σ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin L,
      HasLaw (fun u : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u i) σ ν := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin L ↦ σ) i).map_eq⟩
  have hkh := integral_rpow_norm_sum_smul_uniformSphere_le hn hp hindep hlaw
    (fun _ : Fin L ↦ (1 : ℝ))
  simp only [one_smul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hkh
  calc ν.real {u | Real.sqrt ((L : ℝ) * (1 + η)) ≤
          ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖}
      ≤ (∫ u, ‖∑ i : Fin L, (u i : EuclideanSpace ℝ (Fin n))‖ ^ p ∂ν) /
          (Real.sqrt ((L : ℝ) * (1 + η))) ^ p := hcheb
    _ ≤ ((sphericalKhintchineConst n p) ^ p * (L : ℝ) ^ (p / 2)) /
          (Real.sqrt ((L : ℝ) * (1 + η))) ^ p :=
        div_le_div_of_nonneg_right hkh (Real.rpow_nonneg (Real.sqrt_nonneg _) p)
    _ = (sphericalKhintchineConst n p) ^ p * (1 + η) ^ (-p / 2) :=
        rpow_khinchin_div_sqrt_eq hL_pos h1η_pos

/-- Stirling asymptotic exponent of the Khintchine + power Chebyshev upper bound at `p = η * n`
(`\label{eqn:to-set-p}`, lines 1674–1686): for every `η > 0`,
`(1 / n) * log (C_{n, η n} ^ (η n) * (1 + η) ^ (-(η n) / 2)) → (1 / 2) * (-η + log (1 + η))`. -/
theorem tendsto_khinchin_spherical_tail_exponent {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        ((sphericalKhintchineConst n (η * (n : ℝ))) ^ (η * (n : ℝ)) *
          (1 + η) ^ (-(η * (n : ℝ)) / 2)))
      atTop (nhds ((1 / 2) * (-η + Real.log (1 + η)))) := by
  have h := tendsto_khinchin_spherical_tail_exponent_param hη hη
  simpa only [show (1 / 2 : ℝ) * ((1 + η) * Real.log (1 + η) - η - η * Real.log (1 + η)) =
      (1 / 2) * (-η + Real.log (1 + η)) by ring] using h

private lemma eventually_khinchin_log_and_p {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((1 / (n : ℝ)) * Real.log
          ((sphericalKhintchineConst n (η * (n : ℝ))) ^ (η * (n : ℝ)) *
            (1 + η) ^ (-(η * (n : ℝ)) / 2)) <
        (1 / 2) * (-η + Real.log (1 + η)) + ε) ∧ (2 : ℝ) ≤ η * (n : ℝ) :=
  ((tendsto_khinchin_spherical_tail_exponent hη).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hη).eventually
      (eventually_ge_atTop (2 : ℝ)))

/-- Exponential tail bound for `avgRadSq` of `L` i.i.d. uniform spherical vectors in `ℝⁿ`
(`L1650–1688`), obtained by setting `p = η * n` in `spherical_avgRadSq_tail_le_khinchin` and
applying Stirling's approximation: for `2 ≤ L`, `0 < P`, `N / P < (L - 1) / L`, and every `ε > 0`,
eventually `P(avgRadSq(X) ≤ n * N) ≤ exp (-n * ((1 / 2) * (η - log (1 + η)) - ε))`. -/
theorem khinchin_spherical_tail_exponent {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P)
    (hNP : N / P < ((L : ℝ) - 1) / (L : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let η : ℝ := ((L : ℝ) - 1) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P))
    let E : ℝ := (1 / 2) * (η - Real.log (1 + η))
    ∀ᶠ n : ℕ in atTop,
      (Measure.pi (fun _ : Fin L ↦ scaledSphereMeasure P n)).real
          {x | avgRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε)) := by
  intro η E
  have hη_pos : 0 < η := eta_pos_of_lt_plotkin hL hP hNP
  filter_upwards [eventually_khinchin_log_and_p hη_pos hε, eventually_ge_atTop 2] with
    n ⟨hn_log, hn_p⟩ hn2
  rw [show scaledSphereMeasure P n =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) by
      rw [scaledSphereMeasure_def, ite_eq_right_iff.2 fun h ↦ by omega]]
  exact (spherical_avgRadSq_tail_le_khinchin hn2 hL hP hNP hn_p).trans
    (khinchin_rhs_le_exp (by omega) hη_pos hn_log)

/-! ### Proof 2 of `\label{thm:lb-spherical}` via Khinchin's Inequality -/

/-- Proof 2 of `\label{thm:lb-spherical}` (`\label{eqn:bound-spherical}`) via the sharp spherical
Khintchine inequality (`\label{sec:spherical-khinchin}`) and random coding with expurgation:
for `2 ≤ L`, `0 < P`, `0 < N`, and `N / P ≤ (L - 1) / L`,
`(1 / 2) * (1 - L * N / ((L - 1) * P) - (L - 1)⁻¹ * log (L * (P - N) / P))`
is a lower bound on `boundedAvgRadCapacity P N L`. -/
theorem lb_spherical_via_khinchin {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    (((1 / 2) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P) -
        ((L : ℝ) - 1)⁻¹ * Real.log ((L : ℝ) * (P - N) / P)) : ℝ) : EReal) ≤
      boundedAvgRadCapacity P N L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  rcases hNP.eq_or_lt with hEq | hlt
  · have hN_eq : N = ((L : ℝ) - 1) / (L : ℝ) * P := by
      have := (div_eq_iff hP.ne').1 hEq; linarith
    rw [show (L : ℝ) * N / (((L : ℝ) - 1) * P) = 1 by
        rw [hN_eq]; field_simp [hP.ne', hL_pos.ne', hLm1_pos.ne'],
      show (L : ℝ) * (P - N) / P = 1 by rw [hN_eq]; field_simp [hP.ne', hL_pos.ne']; ring,
      Real.log_one, mul_zero, sub_self, sub_zero, mul_zero, EReal.coe_zero]
    exact zero_le_boundedAvgRadCapacity hL
  set η : ℝ := ((L : ℝ) - 1) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P))
  set E : ℝ := (1 / 2) * (η - Real.log (1 + η))
  have hsupp : ∀ᶠ n : ℕ in atTop,
      scaledSphereMeasure P n (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0 :=
    (eventually_ge_atTop 1).mono fun _ hn ↦ scaledSphereMeasure_compl_closedBall_eq_zero hn
  have hcap := @rand_cod_expurg_boundedAvgRadCapacity P N E hN.le L hL (scaledSphereMeasure P)
    (isProbabilityMeasure_scaledSphereMeasure P) hsupp
    (fun _ hε ↦ khinchin_spherical_tail_exponent hL hP hlt hε)
  have h1η : 1 + η = (L : ℝ) * (P - N) / P := by
    dsimp only [η]; field_simp [hLm1_pos.ne', hP.ne']; ring
  rwa [show E / ((L : ℝ) - 1) = (1 / 2) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P) -
      ((L : ℝ) - 1)⁻¹ * Real.log ((L : ℝ) * (P - N) / P)) by
    dsimp only [E]; rw [h1η]; dsimp only [η]; field_simp [hLm1_pos.ne']] at hcap

/-! ### Section 12.3: Ball Codes (`\label{sec:ball-codes}`) -/

/-- Ball-to-sphere moment identity (König–Kwapień Proposition 4, Section 12.3):
for `1 ≤ n`, `0 < p`, `0 < r`, independent uniform ball vectors `V_i ~ Unif(r Bⁿ)` in `ℝⁿ`, and
independent uniform spherical vectors `U_i ~ Unif(S^{n+1})` in `ℝ^{n+2}`,
`𝔼 ‖∑ i, α i • V i‖ ^ p = r ^ p * (n / (n + p)) * 𝔼 ‖∑ i, α i • U i‖ ^ p`. -/
theorem ball_to_sphere_moment_identity {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {n k : ℕ} (hn : 1 ≤ n) {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {V : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hindepV : iIndepFun V P)
    (hlawV : ∀ i, HasLaw (V i) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) r) P)
    {U : Fin k → Ω' → sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} (hindepU : iIndepFun U P')
    (hlawU : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) P')
    (α : Fin k → ℝ) :
    ∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P =
      r ^ p * ((n : ℝ) / ((n : ℝ) + p)) *
        ∫ ω', ‖∑ i : Fin k, α i • (U i ω' : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ p ∂P' :=
  uniformBall_moment_eq_uniformSphere hn hp hr.le hindepV hlawV hindepU hlawU α

/-- Repaired sharp ball Khintchine inequality (`\label{thm:khinchin-ball}`):
for `1 ≤ n`, `2 ≤ p`, and independent uniform unit-ball vectors `V : Fin k → Ω → Bⁿ`,
`(𝔼 ‖∑ i, α i • V i‖ ^ p) ^ (1 / p) ≤ ballKhintchineConst n p * √(∑ i, α i ^ 2)`. -/
theorem khinchin_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {V : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hindep : iIndepFun V P)
    (hlaw : ∀ i, HasLaw (V i) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1) P)
    (α : Fin k → ℝ) :
    (∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P) ^ (1 / p) ≤
      ballKhintchineConst n p * Real.sqrt (∑ i : Fin k, α i ^ 2) :=
  uniformBall_khintchine_le hn hp hindep hlaw α

/-- Exponential upper-tail bound for sums of `L` i.i.d. uniform ball vectors in `Bⁿ(√(n * P))`,
deduced from `khinchin_ball` (Section 12.3): since
`ballKhintchineConst n p ≤ sphericalKhintchineConst n p`, for `1 ≤ L`, `0 < P`, `η > 0`, and every
`ε > 0`, eventually
`P(‖∑_{i=1}^L V_i‖² ≥ n * L * P * (1 + η)) ≤ exp (-n * ((1 / 2) * (η - log (1 + η)) - ε))`. -/
theorem khinchin_ball_sum_tail_exponent {L : ℕ} (hL : 1 ≤ L) {P η : ℝ} (hP : 0 < P) (hη : 0 < η)
    {ε : ℝ} (hε : 0 < ε) :
    let E : ℝ := (1 / 2) * (η - Real.log (1 + η))
    ∀ᶠ n : ℕ in atTop,
      (Measure.pi (fun _ : Fin L ↦
          uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)))).real
          {x | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖∑ i : Fin L, x i‖ ^ 2} ≤
        Real.exp (-(n : ℝ) * (E - ε)) := by
  intro E
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1η_pos : 0 < 1 + η := by linarith
  filter_upwards [eventually_khinchin_log_and_p hη hε, eventually_ge_atTop 1] with
    n ⟨hn_log, hn_p⟩ hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hr_pos : 0 < Real.sqrt ((n : ℝ) * P) := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  set p : ℝ := η * (n : ℝ); have hp_pos : 0 < p := by linarith
  let μ_r := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))
  let μ_1 := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1
  have _ : IsProbabilityMeasure μ_r := isProbabilityMeasure_uniformBallMeasure hr_pos.le
  have _ : IsProbabilityMeasure μ_1 := isProbabilityMeasure_uniformBallMeasure zero_le_one
  let ν_1 : Measure (Fin L → EuclideanSpace ℝ (Fin n)) := Measure.pi (fun _ : Fin L ↦ μ_1)
  let scalePi : (Fin L → EuclideanSpace ℝ (Fin n)) → (Fin L → EuclideanSpace ℝ (Fin n)) :=
    fun v i ↦ Real.sqrt ((n : ℝ) * P) • v i
  have hscalePi_meas : Measurable scalePi := Measurable.of_eval fun i ↦ by fun_prop
  have hpi_map : Measure.pi (fun _ : Fin L ↦ μ_r) = ν_1.map scalePi := by
    rw [show (fun _ : Fin L ↦ μ_r) = fun _ : Fin L ↦ μ_1.map (fun v ↦ Real.sqrt ((n : ℝ) * P) • v)
      from funext fun _ ↦ by
        simpa only [zero_add] using
          uniformBallMeasure_eq_map_unitBall (0 : EuclideanSpace ℝ (Fin n)) hr_pos.le]
    exact (Measure.pi_map_pi (f := fun _ (v : EuclideanSpace ℝ (Fin n)) ↦
      Real.sqrt ((n : ℝ) * P) • v) fun _ ↦ by fun_prop).symm
  have hpre : scalePi ⁻¹' {x | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖∑ i : Fin L, x i‖ ^ 2} =
      {v | Real.sqrt ((L : ℝ) * (1 + η)) ≤ ‖∑ i : Fin L, v i‖} := by
    ext v; simp only [mem_preimage, mem_ofPred_eq, scalePi, ← Finset.smul_sum, norm_smul,
      Real.norm_of_nonneg hr_pos.le, mul_pow, Real.sq_sqrt (mul_pos hn_pos hP).le]
    constructor
    · intro hle
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg _,
        le_of_mul_le_mul_left (by linarith : ((n : ℝ) * P) * ((L : ℝ) * (1 + η)) ≤
          ((n : ℝ) * P) * ‖∑ i : Fin L, v i‖ ^ 2) (mul_pos hn_pos hP)⟩
    · intro hge
      have hsq : (L : ℝ) * (1 + η) ≤ ‖∑ i : Fin L, v i‖ ^ 2 := by
        simpa only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (L : ℝ) * (1 + η))] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos hn_pos hP).le; linarith
  rw [hpi_map, Measure.real, Measure.map_apply hscalePi_meas (measurableSet_le measurable_const
      (((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).norm).pow_const 2)),
    hpre, ← Measure.real]
  have hint : Integrable
      (fun v : Fin L → EuclideanSpace ℝ (Fin n) ↦ ‖∑ i : Fin L, v i‖ ^ p) ν_1 := by
    have hae : ∀ᵐ v ∂ν_1, ∀ i : Fin L, ‖v i‖ ≤ 1 := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin L ↦ μ_1) i).quasiMeasurePreserving.ae
        ((ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1).mono
          fun x hx ↦ by simpa [mem_closedBall, dist_zero_right] using hx)
    refine Integrable.of_bound
      ((((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).norm).pow_const
        p).aestronglyMeasurable) ((L : ℝ) ^ p) (hae.mono fun v hv ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
    calc ‖∑ i : Fin L, v i‖ ≤ ∑ i : Fin L, ‖v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin L, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hv i
      _ = (L : ℝ) := by simp
  have hcheb := chebyshev_power_ineq (μ := ν_1) (X := fun v ↦ ‖∑ i : Fin L, v i‖)
    (fun _ ↦ norm_nonneg _) hp_pos hint (Real.sqrt_pos.2 (mul_pos hL_pos h1η_pos))
  have hindep : iIndepFun (fun (i : Fin L) (v : Fin L → EuclideanSpace ℝ (Fin n)) ↦ v i) ν_1 :=
    iIndepFun_pi (μ := fun _ : Fin L ↦ μ_1) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin L, HasLaw (fun v : Fin L → EuclideanSpace ℝ (Fin n) ↦ v i) μ_1 ν_1 :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin L ↦ μ_1) i).map_eq⟩
  have hkh := integral_rpow_norm_sum_smul_uniformBall_le hn1 hn_p hindep hlaw
    (fun _ : Fin L ↦ (1 : ℝ))
  simp only [one_smul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hkh
  have hconst_pow_le : (ballKhintchineConst n p) ^ p ≤ (sphericalKhintchineConst n p) ^ p := by
    refine Real.rpow_le_rpow (ballKhintchineConst_nonneg hn1 hp_pos.le) ?_ hp_pos.le
    rw [ballKhintchineConst_def, sphericalKhintchineConst_def]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two hn_pos (by linarith)))
      (Real.rpow_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le) _)
  refine (?_ : ν_1.real {v | Real.sqrt ((L : ℝ) * (1 + η)) ≤ ‖∑ i : Fin L, v i‖} ≤
      (sphericalKhintchineConst n p) ^ p * (1 + η) ^ (-p / 2)).trans
    (khinchin_rhs_le_exp hn1 hη hn_log)
  calc ν_1.real {v | Real.sqrt ((L : ℝ) * (1 + η)) ≤ ‖∑ i : Fin L, v i‖}
      ≤ (∫ v, ‖∑ i : Fin L, v i‖ ^ p ∂ν_1) / (Real.sqrt ((L : ℝ) * (1 + η))) ^ p := hcheb
    _ ≤ ((ballKhintchineConst n p) ^ p * (L : ℝ) ^ (p / 2)) /
          (Real.sqrt ((L : ℝ) * (1 + η))) ^ p :=
        div_le_div_of_nonneg_right hkh (Real.rpow_nonneg (Real.sqrt_nonneg _) p)
    _ ≤ ((sphericalKhintchineConst n p) ^ p * (L : ℝ) ^ (p / 2)) /
          (Real.sqrt ((L : ℝ) * (1 + η))) ^ p :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst_pow_le (Real.rpow_nonneg hL_pos.le _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) p)
    _ = (sphericalKhintchineConst n p) ^ p * (1 + η) ^ (-p / 2) :=
        rpow_khinchin_div_sqrt_eq hL_pos h1η_pos

end

end Papers.arxiv_2211_04406
