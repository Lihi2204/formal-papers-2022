/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v4),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Papers.arxiv_2209_12467.InvarianceAndMartingale
public import Papers.arxiv_2209_12467.LogProgressBounds

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.CondExp

/-!
# Lower Convergence Rate Bound for the (1+1)-ES

Formalizes Section V.C (`Lower Convergence Rate Bound`, Theorem 2 `thm:lowerconvergencerate`) of
Morinaga, Fukuchi, Sakuma, and Akimoto (`arXiv:2209.12467v4`).

For dimension `d > 3` and any starting state `θ̃₀` with `m̃₀ ≠ x^opt`, the asymptotic lower
logarithmic distance rate of the `(1+1)`-ES is bounded below almost surely by `-1 / d`, so any
lower convergence rate `exp(-CR^lower)` satisfies `exp(-1 / d) ≤ exp(-CR^lower)`
(`CR^lower ≤ 1 / d`). We also formalize the log-norm vs. log-objective sandwich and one-step
second-moment inequality from the proof of Theorem 2 (`L2136–2160`).

## Main declarations
- `log_norm_div_sub_half_log_obj_bounds`, `integrable_sq_log_esNext_norm_div`,
  `integral_sq_log_esNext_norm_div_le`: log-norm/log-objective comparison and Lemma 3-based
  second-moment bound (`L2136–2160`).
- `ae_liminf_logDistRate_ge_of_measurable`: almost-sure `-1 / d` lower bound on `liminf` of
  `logDistRate` for any measurable objective `h` in dimension `d > 3`.
- `thm_lower_convergence_rate_ae`: almost-sure Theorem 2 (`thm:lowerconvergencerate`).
- `thm_lower_convergence_rate`, `thm_lower_convergence_rate_le`: Theorem 2
  (`exp(-1 / d) ≤ exp(-crLower)` and `crLower ≤ 1 / d`) for `IsLowerConvergenceRate`.

## Source correspondence (`template.tex`, `arXiv:2209.12467v4`)
- Section V.C, Theorem 2 (`thm:lowerconvergencerate`, L2118–2121; proof L2122–2163)

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Step Integrability and Conditional Variance Helpers -/

private lemma integrable_esChain_step_of_slice_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (θ₀ : ESState d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k)) (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ)
    {ψ : ESState d × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : StronglyMeasurable ψ) (C : ℝ)
    (hslice_int : ∀ θ, Integrable (fun y ↦ ψ (θ, y)) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hslice_le : ∀ θ, ∫ y, ‖ψ (θ, y)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ C) :
    Integrable (fun ω ↦ ψ (esChain p f θ₀ z t ω, z t ω)) P := by
  have hX : Measurable (esChain p f θ₀ z t) := measurable_esChain p hf θ₀ hz t
  have : IsProbabilityMeasure (P.map (esChain p f θ₀ z t)) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (esChain p f θ₀ z t ω, z t ω)) =
      (P.map (esChain p f θ₀ z t)).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      ((esFiltration p hf θ₀ hz).le t) (measurable_esChain_esFiltration p hf θ₀ hz t)
      (hz t) (indep_comap_noise_esFiltration p hf θ₀ hz hindep t) MeasurableSet.univ
    rwa [Measure.restrict_univ, (hlaw t).map_eq] at h
  have hmap_int : Integrable ψ (P.map (fun ω ↦ (esChain p f θ₀ z t ω, z t ω))) := by
    rw [hprod]
    refine (integrable_prod_iff hψ.aestronglyMeasurable).mpr ⟨ae_of_all _ hslice_int, ?_⟩
    refine Integrable.of_bound hψ.norm.integral_prod_right'.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hslice_le θ
  exact (integrable_map_measure hψ.aestronglyMeasurable (hX.prodMk (hz t)).aemeasurable).mp hmap_int

private lemma condExp_var_add_bounds {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X Δ : Ω → ℝ} {C : ℝ}
    (hX_sm : StronglyMeasurable[m] X) (hX_L2 : MemLp X 2 P) (hΔ_L2 : MemLp Δ 2 P)
    (hΔ_le : P[fun ω ↦ (Δ ω) ^ 2 | m] ≤ᵐ[P] fun _ ↦ C) :
    ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ ((X + Δ) ω' - P[X + Δ | m] ω') ^ 2 | m] ω ∧
      P[fun ω' ↦ ((X + Δ) ω' - P[X + Δ | m] ω') ^ 2 | m] ω ≤ C := by
  have hX_int := hX_L2.integrable one_le_two; have hΔ_int := hΔ_L2.integrable one_le_two
  have hM_L2 := hΔ_L2.condExp (m := m) one_le_two; have hd_L2 := hΔ_L2.sub hM_L2
  have hce_X : P[X | m] = X := condExp_of_stronglyMeasurable hm hX_sm hX_int
  have hdiff_ae : (fun ω ↦ ((X + Δ) ω - P[X + Δ | m] ω) ^ 2) =ᵐ[P]
      fun ω ↦ (Δ ω - P[Δ | m] ω) ^ 2 := by
    filter_upwards [condExp_add hX_int hΔ_int m] with ω hadd
    simp only [Pi.add_apply] at hadd ⊢; rw [hadd, hce_X]; ring
  have hd_sq_int : Integrable (fun ω ↦ (Δ ω - P[Δ | m] ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hd_L2.aestronglyMeasurable).mp hd_L2
  have hM_sq_int : Integrable (fun ω ↦ (P[Δ | m] ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hM_L2.aestronglyMeasurable).mp hM_L2
  have hMd_int : Integrable (P[Δ | m] * (Δ - P[Δ | m])) P := hM_L2.integrable_mul hd_L2
  have hce_d : P[Δ - P[Δ | m] | m] =ᵐ[P] 0 := by
    have hce_M := condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp
      (integrable_condExp (μ := P) (m := m) (f := Δ))
    filter_upwards [condExp_sub hΔ_int integrable_condExp m] with ω hsub
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢; rw [hsub, hce_M, sub_self]
  have hce_Md : P[(2 : ℝ) • (P[Δ | m] * (Δ - P[Δ | m])) | m] =ᵐ[P] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      stronglyMeasurable_condExp hMd_int (hd_L2.integrable one_le_two)
    filter_upwards [condExp_smul (2 : ℝ) (P[Δ | m] * (Δ - P[Δ | m])) m (μ := P),
      hpull, hce_d] with ω hs hp hd0
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul] at hs hp hd0 ⊢
    rw [hs, hp, hd0, mul_zero, mul_zero]
  have hce_M2 : P[fun ω ↦ (P[Δ | m] ω) ^ 2 | m] = fun ω ↦ (P[Δ | m] ω) ^ 2 :=
    condExp_of_stronglyMeasurable hm
      ((continuous_pow 2).comp_stronglyMeasurable stronglyMeasurable_condExp) hM_sq_int
  have hdecomp : (fun ω ↦ (Δ ω) ^ 2) = (fun ω ↦ (Δ ω - P[Δ | m] ω) ^ 2) +
      ((2 : ℝ) • (P[Δ | m] * (Δ - P[Δ | m])) + fun ω ↦ (P[Δ | m] ω) ^ 2) := by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω' ↦ ((X + Δ) ω' - P[X + Δ | m] ω') ^ 2 | m] :=
    condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
  filter_upwards [hnn, condExp_congr_ae hdiff_ae,
    condExp_add hd_sq_int ((hMd_int.smul (2 : ℝ)).add hM_sq_int) m,
    condExp_add (hMd_int.smul (2 : ℝ)) hM_sq_int m, hce_Md, hΔ_le] with ω
    hω_nn hcongr hs1 hs2 h0 hω_le
  refine ⟨hω_nn, ?_⟩
  rw [hcongr]; rw [hdecomp] at hω_le
  simp only [Pi.add_apply, Pi.zero_apply] at hs1 hs2 h0
  rw [hs1, hs2, h0, hce_M2] at hω_le; linarith [sq_nonneg (P[Δ | m] ω)]

private lemma summable_div_add_one_sq_of_bdd {g : ℕ → ℝ} {C : ℝ}
    (h : ∀ t, 0 ≤ g t ∧ g t ≤ C) :
    Summable (fun t : ℕ ↦ g t / ((t : ℝ) + 1) ^ 2) := by
  have hp1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun t ↦ div_nonneg (h t).1 (sq_nonneg _)) (fun t ↦ ?_)
    (hp1.mul_left C)
  rw [mul_one_div]; exact div_le_div_of_nonneg_right (h t).2 (sq_nonneg _)

/-! ### Log-Norm vs. Log-Objective Sandwich and Second-Moment Bound (`L2136–2160`) -/

/-- Under Assumption 1 (`SatisfiesAsm1 L U f`), the difference between the logarithmic norm ratio
and half the logarithmic objective ratio is sandwiched between `(1 / 2) log (L / U)` and
`(1 / 2) log (U / L)` (`template.tex`, L2136–2145). -/
lemma log_norm_div_sub_half_log_obj_bounds {d : ℕ} {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hy : y ≠ 0) :
    (1 / 2) * Real.log (L / U) ≤ Real.log (‖x‖ / ‖y‖) - (1 / 2) * Real.log (f x / f y) ∧
      Real.log (‖x‖ / ‖y‖) - (1 / 2) * Real.log (f x / f y) ≤ (1 / 2) * Real.log (U / L) := by
  have hL : 0 < L := hf.L_pos; have hU : 0 < U := hf.U_pos
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hfx : 0 < f x := hf.pos_of_ne_zero x hx; have hfy : 0 < f y := hf.pos_of_ne_zero y hy
  have hlo : (L / U) * (‖x‖ / ‖y‖) ^ 2 ≤ f x / f y := by
    have hdiv := div_le_div₀ hfx.le (hf.half_L_mul_norm_sq_le x) hfy (hf.le_half_U_mul_norm_sq y)
    have heq : (L / 2 * ‖x‖ ^ 2) / (U / 2 * ‖y‖ ^ 2) = (L / U) * (‖x‖ / ‖y‖) ^ 2 := by
      field_simp [hU.ne', hny.ne']
    linarith
  have hhi : f x / f y ≤ (U / L) * (‖x‖ / ‖y‖) ^ 2 := by
    have hdiv := div_le_div₀ (by positivity) (hf.le_half_U_mul_norm_sq x)
      (by positivity : 0 < L / 2 * ‖y‖ ^ 2) (hf.half_L_mul_norm_sq_le y)
    have heq : (U / 2 * ‖x‖ ^ 2) / (L / 2 * ‖y‖ ^ 2) = (U / L) * (‖x‖ / ‖y‖) ^ 2 := by
      field_simp [hL.ne', hny.ne']
    linarith
  have hlog_lo := Real.log_le_log (by positivity) hlo
  have hlog_hi := Real.log_le_log (by positivity) hhi
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog_lo hlog_hi
  have hlog_inv : Real.log (L / U) = -Real.log (U / L) := by
    rw [Real.log_div hL.ne' hU.ne', Real.log_div hU.ne' hL.ne']; ring
  constructor <;> linarith

private lemma ae_sq_log_esNext_norm_div_le {d : ℕ} (hd : 0 < d) (p : ESParams) {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
      (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖)) ^ 2 ≤
        (1 / 2) * (logProgress f θ z) ^ 2 + (1 / 2) * (Real.log (U / L)) ^ 2 := by
  have hm : θ.1 ≠ 0 := mem_esStateZero.mp hθ
  filter_upwards [ae_add_smul_ne_zero hd θ.1 (esSigma_pos θ)] with z hcand_ne
  have hnext_ne : (esNext p f θ z).1 ≠ 0 := by
    rw [esNext_fst]; split_ifs <;> [exact hcand_ne; exact hm]
  have hb := log_norm_div_sub_half_log_obj_bounds hf hnext_ne hm
  rw [log_esNext_div_eq_logProgress p (hf.pos_of_ne_zero θ.1 hm).ne' z,
    show Real.log (L / U) = -Real.log (U / L) by
      rw [Real.log_div hf.L_pos.ne' hf.U_pos.ne', Real.log_div hf.U_pos.ne' hf.L_pos.ne']; ring]
    at hb
  have hsq_diff : (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖) -
      (1 / 2) * logProgress f θ z) ^ 2 ≤ ((1 / 2) * Real.log (U / L)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1] :
      0 ≤ (1 / 2) * Real.log (U / L) +
        (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖) - (1 / 2) * logProgress f θ z))]
  nlinarith [sq_nonneg ((1 / 2) * logProgress f θ z -
    (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖) - (1 / 2) * logProgress f θ z))]

/-- Integrability of `(log (‖(esNext p f θ z).1‖ / ‖θ.1‖))^2` under the standard Gaussian law
for `3 < d`, `f` satisfying Assumption 1, and `θ ∈ Θ_0` (`template.tex`, L2151–2158). -/
lemma integrable_sq_log_esNext_norm_div {d : ℕ} (hd : 3 < d) (p : ESParams) {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    Integrable (fun z ↦ (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖)) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmeas_next : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ (esNext p f θ z).1) :=
    measurable_fst.comp ((measurable_esNext p hf.measurable).comp
      (measurable_const.prodMk measurable_id))
  have hmeas : Measurable (fun z ↦ (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖)) ^ 2) :=
    (Real.measurable_log.comp
      ((continuous_norm.measurable.comp hmeas_next).div_const _)).pow_const 2
  refine (((integrable_sq_logProgress hd hf hθ).const_mul (1 / 2)).add
      (integrable_const ((1 / 2) * (Real.log (U / L)) ^ 2))).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_sq_log_esNext_norm_div_le (by omega) p hf hθ] with z hz
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- One-step Gaussian second-moment bound on `log (‖(esNext p f θ z).1‖ / ‖θ.1‖)` from the proof
of Theorem 2 (`template.tex`, L2148–2160), proved via Lemma 3 (`integral_sq_logProgress_le`). -/
lemma integral_sq_log_esNext_norm_div_le {d : ℕ} (hd : 3 < d) (p : ESParams) {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    ∫ z, (Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ((U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1) + (1 / 2) * (Real.log (U / L)) ^ 2 := by
  have hle := integral_mono_ae (integrable_sq_log_esNext_norm_div hd p hf hθ)
    (((integrable_sq_logProgress hd hf hθ).const_mul (1 / 2)).add
      (integrable_const ((1 / 2) * (Real.log (U / L)) ^ 2)))
    (ae_sq_log_esNext_norm_div_le (by omega) p hf hθ)
  dsimp only [Pi.add_apply] at hle
  rw [integral_add ((integrable_sq_logProgress hd hf hθ).const_mul (1 / 2)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  linarith [integral_sq_logProgress_le hd hf hθ]

/-! ### General Measurable Almost-Sure Lower Rate Bound -/

private noncomputable def truncLogDistStep {d : ℕ} (xOpt m mNext : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (Real.log (‖mNext - xOpt‖ / ‖m - xOpt‖)) 0

private noncomputable def esTruncObs {d : ℕ} (p : ESParams) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) (q : ESState d × EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncLogDistStep xOpt q.1.1 (esNext p h q.1 q.2).1

private noncomputable def esTruncSum {Ω : Type*} {d : ℕ} (p : ESParams)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t,
    truncLogDistStep xOpt (esChain p h θ₀ z k ω).1 (esChain p h θ₀ z (k + 1) ω).1

private lemma esTruncSum_zero {Ω : Type*} {d : ℕ} (p : ESParams)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    esTruncSum p h xOpt θ₀ z 0 ω = 0 := Finset.sum_range_zero _

private lemma esTruncSum_succ {Ω : Type*} {d : ℕ} (p : ESParams)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esTruncSum p h xOpt θ₀ z (t + 1) ω =
      esTruncSum p h xOpt θ₀ z t ω + esTruncObs p h xOpt (esChain p h θ₀ z t ω, z t ω) := by
  simp only [esTruncSum, Finset.sum_range_succ, esTruncObs, esChain_succ]

private lemma measurable_truncLogDistStep {d : ℕ} (xOpt : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncLogDistStep xOpt q.1 q.2) :=
  (Real.measurable_log.comp
    ((continuous_norm.measurable.comp (measurable_snd.sub measurable_const)).div
      (continuous_norm.measurable.comp (measurable_fst.sub measurable_const)))).min
    measurable_const

private lemma measurable_esTruncObs {d : ℕ} (p : ESParams) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Measurable h) (xOpt : EuclideanSpace ℝ (Fin d)) :
    Measurable (esTruncObs p h xOpt) := by
  have h1 : Measurable (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦ (esNext p h q.1 q.2).1) :=
    measurable_fst.comp (measurable_esNext p hh)
  have heq : esTruncObs p h xOpt =
      (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        truncLogDistStep xOpt r.1 r.2) ∘
        fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦ (q.1.1, (esNext p h q.1 q.2).1) := rfl
  rw [heq]; exact (measurable_truncLogDistStep xOpt).comp (h1.prodMk h2)

private lemma stronglyAdapted_esTruncSum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (p : ESParams)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (xOpt : EuclideanSpace ℝ (Fin d))
    (θ₀ : ESState d) {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k)) :
    StronglyAdapted (esFiltration p hh θ₀ hz) (esTruncSum p h xOpt θ₀ z) := by
  intro t; induction t with
  | zero =>
    rw [show esTruncSum p h xOpt θ₀ z 0 = 0 from funext (esTruncSum_zero p h xOpt θ₀ z)]
    exact stronglyMeasurable_zero
  | succ t ih =>
    have hm_t : Measurable[esFiltration p hh θ₀ hz (t + 1)] (fun ω ↦ (esChain p h θ₀ z t ω).1) :=
      measurable_fst.comp ((measurable_esChain_esFiltration p hh θ₀ hz t).mono
        ((esFiltration p hh θ₀ hz).mono (Nat.le_succ t)) le_rfl)
    have hm_t1 : Measurable[esFiltration p hh θ₀ hz (t + 1)]
        (fun ω ↦ (esChain p h θ₀ z (t + 1) ω).1) :=
      measurable_fst.comp (measurable_esChain_esFiltration p hh θ₀ hz (t + 1))
    have hs : esTruncSum p h xOpt θ₀ z (t + 1) = esTruncSum p h xOpt θ₀ z t +
        fun ω ↦ truncLogDistStep xOpt (esChain p h θ₀ z t ω).1 (esChain p h θ₀ z (t + 1) ω).1 :=
      funext fun _ ↦ Finset.sum_range_succ _ t
    rw [hs]; exact (ih.mono ((esFiltration p hh θ₀ hz).mono (Nat.le_succ t))).add
      ((measurable_truncLogDistStep xOpt).comp (hm_t.prodMk hm_t1)).stronglyMeasurable

private lemma esTruncObs_slice_props {d : ℕ} (hd : 3 < d) (p : ESParams)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h)
    (xOpt : EuclideanSpace ℝ (Fin d)) (θ : ESState d) :
    Integrable (fun y ↦ (esTruncObs p h xOpt (θ, y)) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      (∫ y, (esTruncObs p h xOpt (θ, y)) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
        1 / (2 * ((d : ℝ) - 3))) ∧
      -(1 / (d : ℝ)) ≤ ∫ y, esTruncObs p h xOpt (θ, y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hd3 : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (3 : ℝ) < (d : ℝ) from Nat.cast_lt.mpr hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  by_cases hθ : θ.1 = xOpt
  · have hz1 : (fun y ↦ esTruncObs p h xOpt (θ, y)) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [esTruncObs, truncLogDistStep, hθ]
    have hz2 : (fun y ↦ (esTruncObs p h xOpt (θ, y)) ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [esTruncObs, truncLogDistStep, hθ]
    rw [hz1, hz2, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity, by linarith [div_nonneg zero_le_one hd_pos.le]⟩
  · have hm : θ.1 - xOpt ≠ 0 := sub_ne_zero.mpr hθ
    have hb : ∀ y, min (Real.log (‖(θ.1 - xOpt) + esSigma θ • y‖ / ‖θ.1 - xOpt‖)) 0 ≤
        esTruncObs p h xOpt (θ, y) ∧ esTruncObs p h xOpt (θ, y) ≤ 0 := fun y ↦ by
      refine ⟨?_, min_le_right _ _⟩
      rw [esTruncObs, truncLogDistStep, esNext_fst]; split_ifs
      · rw [show θ.1 + esSigma θ • y - xOpt = (θ.1 - xOpt) + esSigma θ • y by abel]
      · rw [div_self (norm_ne_zero_iff.mpr hm), Real.log_one, min_self]; exact min_le_right _ _
    have hmeas : Measurable (fun y ↦ esTruncObs p h xOpt (θ, y)) :=
      (measurable_esTruncObs p hh xOpt).comp (measurable_const.prodMk measurable_id)
    have hint_sq : Integrable (fun y ↦ (esTruncObs p h xOpt (θ, y)) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      refine (integrable_sq_min_log_norm_ratio hd hm (esSigma_pos θ)).mono'
        (hmeas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(hb y).1, (hb y).2]
    have hle_sq := (integral_mono hint_sq (integrable_sq_min_log_norm_ratio hd hm (esSigma_pos θ))
      fun y ↦ by nlinarith [(hb y).1, (hb y).2]).trans
      (integral_sq_min_log_norm_ratio_le hd hm (esSigma_pos θ))
    have hint := ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hint_sq).integrable
      one_le_two
    exact ⟨hint_sq, hle_sq, (integral_min_log_norm_ratio_ge hd hm (esSigma_pos θ)).trans
      (integral_mono (integrable_min_log_norm_ratio hd hm (esSigma_pos θ)) hint
        fun y ↦ (hb y).1)⟩

/-- Almost-sure lower bound `-1 / d` on the asymptotic lower logarithmic distance rate of the
`(1+1)`-ES for any measurable objective `h : ℝ^d → ℝ` in dimension `d > 3` and any initial state
`θTilde₀` with `θTilde₀.1 ≠ xOpt`. -/
theorem ae_liminf_logDistRate_ge_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h)
    (xOpt : EuclideanSpace ℝ (Fin d)) {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ((-(1 / (d : ℝ)) : ℝ) : EReal) ≤
      liminf (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p h θTilde₀ z k ω).1) xOpt t) atTop := by
  have hψ_meas : Measurable (esTruncObs p h xOpt) := measurable_esTruncObs p hh xOpt
  have hΔ_sq_int : ∀ t, Integrable
      (fun ω ↦ (esTruncObs p h xOpt (esChain p h θTilde₀ z t ω, z t ω)) ^ 2) P := fun t ↦ by
    refine integrable_esChain_step_of_slice_bound p hh θTilde₀ hz hindep hlaw t
      (hψ_meas.pow_const 2).stronglyMeasurable (1 / (2 * ((d : ℝ) - 3)))
      (fun θ ↦ (esTruncObs_slice_props hd p hh xOpt θ).1) fun θ ↦ ?_
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (esTruncObs_slice_props hd p hh xOpt θ).2.1
  have hΔ_L2 : ∀ t, MemLp
      (fun ω ↦ esTruncObs p h xOpt (esChain p h θTilde₀ z t ω, z t ω)) 2 P := fun t ↦
    (memLp_two_iff_integrable_sq
      (hψ_meas.comp ((measurable_esChain p hh θTilde₀ hz t).prodMk (hz t))).aestronglyMeasurable
      ).mpr (hΔ_sq_int t)
  have hX_adapt := stronglyAdapted_esTruncSum p hh xOpt θTilde₀ hz
  have hX_L2 : ∀ t, MemLp (esTruncSum p h xOpt θTilde₀ z t) 2 P := fun t ↦ by
    induction t with
    | zero =>
      rw [show esTruncSum p h xOpt θTilde₀ z 0 = fun _ ↦ (0 : ℝ) from
        funext (esTruncSum_zero p h xOpt θTilde₀ z)]
      exact memLp_const 0
    | succ t ih =>
      rw [show esTruncSum p h xOpt θTilde₀ z (t + 1) = esTruncSum p h xOpt θTilde₀ z t +
        fun ω ↦ esTruncObs p h xOpt (esChain p h θTilde₀ z t ω, z t ω) from
        funext (esTruncSum_succ p h xOpt θTilde₀ z t)]
      exact ih.add (hΔ_L2 t)
  have hX_int := fun t ↦ (hX_L2 t).integrable one_le_two
  have hZ_L2 := fun t ↦ (hX_L2 (t + 1)).sub
    ((hX_L2 (t + 1)).condExp (m := esFiltration p hh θTilde₀ hz t) one_le_two)
  have hC2 : ∀ t, (fun _ : Ω ↦ -(1 / (d : ℝ))) ≤ᵐ[P] P[fun ω ↦
      esTruncSum p h xOpt θTilde₀ z (t + 1) ω - esTruncSum p h xOpt θTilde₀ z t ω |
      esFiltration p hh θTilde₀ hz t] := fun t ↦ by
    rw [show (fun ω ↦ esTruncSum p h xOpt θTilde₀ z (t + 1) ω - esTruncSum p h xOpt θTilde₀ z t ω) =
        fun ω ↦ esTruncObs p h xOpt (esChain p h θTilde₀ z t ω, z t ω) from
      funext fun ω ↦ by rw [esTruncSum_succ, add_sub_cancel_left]]
    filter_upwards [condExp_esChain_step_ae_eq p hh θTilde₀ hz hindep hlaw t
      hψ_meas.stronglyMeasurable ((hΔ_L2 t).integrable one_le_two)] with ω hω
    rw [hω]; exact (esTruncObs_slice_props hd p hh xOpt (esChain p h θTilde₀ z t ω)).2.2
  have hC3 : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦
      P[fun ω' ↦ (esTruncSum p h xOpt θTilde₀ z (t + 1) ω' -
        P[esTruncSum p h xOpt θTilde₀ z (t + 1) | esFiltration p hh θTilde₀ hz t] ω') ^ 2 |
        esFiltration p hh θTilde₀ hz t] ω / ((t : ℝ) + 1) ^ 2) := by
    have hvar : ∀ t, ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ (esTruncSum p h xOpt θTilde₀ z (t + 1) ω' -
          P[esTruncSum p h xOpt θTilde₀ z (t + 1) | esFiltration p hh θTilde₀ hz t] ω') ^ 2 |
          esFiltration p hh θTilde₀ hz t] ω ∧
        P[fun ω' ↦ (esTruncSum p h xOpt θTilde₀ z (t + 1) ω' -
          P[esTruncSum p h xOpt θTilde₀ z (t + 1) | esFiltration p hh θTilde₀ hz t] ω') ^ 2 |
          esFiltration p hh θTilde₀ hz t] ω ≤ 1 / (2 * ((d : ℝ) - 3)) := fun t ↦ by
      have hce_sq : P[fun ω' ↦ (esTruncObs p h xOpt (esChain p h θTilde₀ z t ω', z t ω')) ^ 2 |
          esFiltration p hh θTilde₀ hz t] ≤ᵐ[P] fun _ ↦ 1 / (2 * ((d : ℝ) - 3)) := by
        filter_upwards [condExp_esChain_step_ae_eq p hh θTilde₀ hz hindep hlaw t
          (hψ_meas.pow_const 2).stronglyMeasurable (hΔ_sq_int t)] with ω hω
        exact hω.trans_le (esTruncObs_slice_props hd p hh xOpt (esChain p h θTilde₀ z t ω)).2.1
      rw [show esTruncSum p h xOpt θTilde₀ z (t + 1) = esTruncSum p h xOpt θTilde₀ z t +
        fun ω ↦ esTruncObs p h xOpt (esChain p h θTilde₀ z t ω, z t ω) from
        funext (esTruncSum_succ p h xOpt θTilde₀ z t)]
      exact condExp_var_add_bounds ((esFiltration p hh θTilde₀ hz).le t)
        (hX_adapt t) (hX_L2 t) (hΔ_L2 t) hce_sq
    filter_upwards [ae_all_iff.mpr hvar] with ω hω using summable_div_add_one_sq_of_bdd hω
  filter_upwards [ae_le_liminf_rate_of_condExp_ge hX_adapt hX_int hZ_L2 hC2 hC3,
    ae_esChain_ne_point (by omega : 0 < d) p hh hθ₀ hz hindep hlaw] with ω hrate hne
  refine hrate.trans (liminf_le_liminf (Eventually.of_forall fun t ↦ ?_))
  rw [logDistRate_def, esTruncSum_zero, sub_zero]
  refine EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg t)))
  have hm_ne : ∀ k, ‖(esChain p h θTilde₀ z k ω).1 - xOpt‖ ≠ 0 :=
    fun k ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k))
  have hsum_le : esTruncSum p h xOpt θTilde₀ z t ω ≤ ∑ k ∈ Finset.range t,
      (Real.log ‖(esChain p h θTilde₀ z (k + 1) ω).1 - xOpt‖ -
        Real.log ‖(esChain p h θTilde₀ z k ω).1 - xOpt‖) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Real.log_div (hm_ne (k + 1)) (hm_ne k)]; exact min_le_left _ _
  rwa [Finset.sum_range_sub (fun k ↦ Real.log ‖(esChain p h θTilde₀ z k ω).1 - xOpt‖) t,
    ← Real.log_div (hm_ne t) (hm_ne 0)] at hsum_le

/-! ### Theorem 2: Lower Convergence Rate Bound (`thm:lowerconvergencerate`) -/

/-- Almost-sure lower rate formulation of **Theorem 2** (`thm:lowerconvergencerate`, L2118–2121):
for `h ∈ classP d L U γ` with unique global minimum `xOpt`, dimension `3 < d`, and initial state
`θTilde₀` satisfying `θTilde₀.1 ≠ xOpt`, almost surely
`-1 / d ≤ liminf_{t → ∞} (1 / t) log (‖m̃_t - xOpt‖ / ‖m̃_0 - xOpt‖)`. -/
theorem thm_lower_convergence_rate_ae {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classP d L U γ) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ((-(1 / (d : ℝ)) : ℝ) : EReal) ≤
      liminf (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p h θTilde₀ z k ω).1) xOpt t) atTop := by
  obtain ⟨_, _, hhT⟩ := mem_classP.mp hh
  obtain ⟨hh_meas, _, xOpt', _, hmin', _, _⟩ := mem_classT.mp hhT
  have hxEq : xOpt = xOpt' := by
    by_contra hne; exact lt_asymm (hxOpt xOpt' (Ne.symm hne)) (hmin' xOpt hne)
  rw [hxEq] at hθ₀ ⊢
  exact ae_liminf_logDistRate_ge_of_measurable hd p hh_meas xOpt' hθ₀ hz hindep hlaw

/-- **Theorem 2 (`thm:lowerconvergencerate`, L2118–2121)**: Let `{θ̃_t}` be the `(1+1)`-ES state
sequence solving `h ∈ 𝒫_{d, L, U}^γ` (`classP d L U γ`) with unique global minimum `xOpt` in
dimension `d > 3`, started from `θTilde₀` with `θTilde₀.1 ≠ xOpt`. If the lower convergence rate
is `exp(-crLower)` (`IsLowerConvergenceRate P p h xOpt θTilde₀ z crLower`), then
`exp(-1 / d) ≤ exp(-crLower)`. -/
theorem thm_lower_convergence_rate {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classP d L U γ) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {crLower : ℝ} (hcr : IsLowerConvergenceRate P p h xOpt θTilde₀ z crLower) :
    Real.exp (-(1 / (d : ℝ))) ≤ Real.exp (-crLower) := by
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  have hae := (thm_lower_convergence_rate_ae hd p hh hxOpt hθ₀ hz hindep hlaw).and
    (isLowerConvergenceRate_iff.mp hcr)
  obtain ⟨_, hge, heq⟩ := hae.exists
  rw [heq] at hge
  exact Real.exp_le_exp.mpr (EReal.coe_le_coe_iff.mp hge)

/-- Logarithmic exponent form of Theorem 2 (`thm:lowerconvergencerate`): under the hypotheses of
`thm_lower_convergence_rate`, `crLower ≤ 1 / d`. -/
theorem thm_lower_convergence_rate_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classP d L U γ) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {crLower : ℝ} (hcr : IsLowerConvergenceRate P p h xOpt θTilde₀ z crLower) :
    crLower ≤ 1 / (d : ℝ) :=
  neg_le_neg_iff.mp (Real.exp_le_exp.mp
    (thm_lower_convergence_rate hd p hh hxOpt hθ₀ hz hindep hlaw hcr))

end Papers.arxiv_2209_12467
