module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Meerson, G. Oshanin, "Geometrical optics
   of large deviations of fractional Brownian motion", arXiv:2204.01112 (v1),
   https://arxiv.org/abs/2204.01112, DOI: https://doi.org/10.1103/PhysRevE.105.064137. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2204_01112.ActionAndSchilder

import PaperLib.Probability.LargeDeviations.Schilder.Dyadic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Order.Field

/-!
# Area Under Unconstrained fBM, Fractional Brownian Bridge, and Excursion

Formalization of Sections 4.1 and 4.2 of B. Meerson and G. Oshanin,
*Geometrical optics of large deviations of fractional Brownian motion* (`arXiv:2204.01112v1`,
`MO_resubmission1.tex`, lines 292--425):

1. **Unconstrained Area `A_T = ∫_0^T x(t) dt` (Section 4.1)**: exact variance
   `unconstrainedAreaVariance`, Gaussian PDF `unconstrainedAreaPDF` matching `gaussianPDFReal`,
   exact Gaussian law `IsScaledTwoSidedFBM.hasLaw_integral_Icc`, Lagrange multiplier
   `unconstrainedAreaMu`, optimal path `unconstrainedAreaOptimalPath` (area, origin, `H = 1/2`,
   `H = 1`), minimum action `unconstrainedAreaAction`, global variational lower bound
   `unconstrainedAreaAction_le_fbmAction`, and Schilder tail asymptotic
   `tendsto_unconstrainedArea_tail`.
2. **Area under Fractional Brownian Bridge and Excursion (Section 4.2)**: Lagrange multipliers
   `bridgeAreaMu` and `bridgeAreaLambda`, optimal path `bridgeAreaOptimalPath` (endpoints `0` and
   `T`, area `A`, reflection symmetry `x_*(T - t) = x_*(t)`, `H = 1/2` parabola, strict positivity
   `bridgeAreaOptimalPath_pos_on_Ioo` on `(0, T)` confirming fBb and fBe share the optimal path),
   minimum action `bridgeAreaAction` (`H = 1/2`, limits `H → 0⁺` and `H → 1⁻`), global variational
   lower bound `bridgeAreaAction_le_fbmAction`, and Schilder tail asymptotics
   `tendsto_fbmBridge_area_tail` and `tendsto_fbmExcursion_area_tail`.

## Main declarations

- Section 4.1: `Papers.«arxiv-2204.01112».unconstrainedAreaVariance`, `unconstrainedAreaPDF`,
  `unconstrainedAreaPDF_eq_gaussianPDFReal`, `IsScaledTwoSidedFBM.hasLaw_integral_Icc`,
  `unconstrainedAreaMu`, `unconstrainedAreaOptimalPath`, `unconstrainedAreaOptimalPath_area`,
  `unconstrainedAreaOptimalPath_zero`, `unconstrainedAreaOptimalPath_half`,
  `unconstrainedAreaOptimalPath_one`, `unconstrainedAreaAction`,
  `fbmAction_unconstrainedAreaOptimalPath`, `unconstrainedAreaAction_le_fbmAction`,
  `tendsto_unconstrainedArea_tail`.
- Section 4.2: `Papers.«arxiv-2204.01112».bridgeAreaMu`, `bridgeAreaLambda`,
  `bridgeAreaOptimalPath`, `bridgeAreaOptimalPath_zero`, `bridgeAreaOptimalPath_T`,
  `bridgeAreaOptimalPath_area`, `bridgeAreaOptimalPath_symm`, `bridgeAreaOptimalPath_half`,
  `bridgeAreaOptimalPath_pos_on_Ioo`, `bridgeAreaAction`, `fbmAction_bridgeAreaOptimalPath`,
  `bridgeAreaAction_half`, `tendsto_bridgeAreaAction_zero`, `tendsto_bridgeAreaAction_one`,
  `bridgeAreaAction_le_fbmAction`, `tendsto_fbmBridge_area_tail`, `tendsto_fbmExcursion_area_tail`.

## Source correspondence (`arXiv:2204.01112v1`, `MO_resubmission1.tex`)

- Sec. 4.1 (`\label{noconstraints}`), Eqs. (`\ref{varTexact}`)--(`\ref{lnP1b}`), Fig.
  `\ref{noconstraintfig}`.
- Sec. 4.2 (`\label{fBBfBE}`), Eqs. (`\ref{x200}`)--(`\ref{probfBE}`), Fig. `\ref{excursionfig}`.
-/

public section

namespace Papers.arxiv_2204_01112

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory.Schilder

/-! ### Private integration, measurability, and bridge helper lemmas -/

section Helpers

private lemma intervalIntegrable_abs_sub_rpow_area (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ |c - s| ^ r) volume a b :=
  (by fun_prop (disch := exact hr) :
    Continuous fun s : ℝ ↦ |c - s| ^ r).continuousOn.intervalIntegrable

private lemma integral_rpow_zero_to_area {r : ℝ} (hr : -1 < r) (b : ℝ) :
    ∫ s in (0 : ℝ)..b, s ^ r = b ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private lemma integral_twoSidedFbmCov_Icc {D H T t : ℝ} (hH : 0 < H) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s =
      D * ((T ^ (2 * H + 1) - t ^ (2 * H + 1) - (T - t) ^ (2 * H + 1)) / (2 * H + 1) +
        T * t ^ (2 * H)) := by
  have h2H1_gt : -1 < 2 * H := by linarith
  have h2H_nn : 0 ≤ 2 * H := by positivity
  simp_rw [scaledTwoSidedFbmCov_apply]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hi_s : IntervalIntegrable (fun s : ℝ ↦ |s| ^ (2 * H)) volume 0 T := by
    simpa only [zero_sub, abs_neg] using intervalIntegrable_abs_sub_rpow_area 0 h2H_nn 0 T
  have hi_0t : IntervalIntegrable (fun s : ℝ ↦ |s - t| ^ (2 * H)) volume 0 t := by
    simpa only [abs_sub_comm] using intervalIntegrable_abs_sub_rpow_area t h2H_nn 0 t
  have hi_tT : IntervalIntegrable (fun s : ℝ ↦ |s - t| ^ (2 * H)) volume t T := by
    simpa only [abs_sub_comm] using intervalIntegrable_abs_sub_rpow_area t h2H_nn t T
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hi_s) (hi_0t.trans hi_tT),
    intervalIntegral.integral_add intervalIntegrable_const hi_s,
    ← intervalIntegral.integral_add_adjacent_intervals hi_0t hi_tT,
    show ∫ s in (0 : ℝ)..T, |s| ^ (2 * H) = T ^ (2 * H + 1) / (2 * H + 1) by
      rw [intervalIntegral.integral_congr (f := fun s : ℝ ↦ |s| ^ (2 * H))
        (g := fun s : ℝ ↦ s ^ (2 * H)) fun s hs ↦ by
          dsimp only; rw [abs_of_nonneg ((Set.uIcc_of_le (ht0.trans htT) ▸ hs).1)],
        integral_rpow_zero_to_area h2H1_gt T],
    show ∫ s in (0 : ℝ)..t, |s - t| ^ (2 * H) = t ^ (2 * H + 1) / (2 * H + 1) by
      rw [intervalIntegral.integral_congr (f := fun s : ℝ ↦ |s - t| ^ (2 * H))
        (g := fun s : ℝ ↦ (t - s) ^ (2 * H)) fun s hs ↦ by
          dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Set.uIcc_of_le ht0 ▸ hs).2)],
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * H)) t, sub_self, sub_zero,
        integral_rpow_zero_to_area h2H1_gt t],
    show ∫ s in t..T, |s - t| ^ (2 * H) = (T - t) ^ (2 * H + 1) / (2 * H + 1) by
      rw [intervalIntegral.integral_congr (f := fun s : ℝ ↦ |s - t| ^ (2 * H))
        (g := fun s : ℝ ↦ (s - t) ^ (2 * H)) fun s hs ↦ by
          dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr (Set.uIcc_of_le htT ▸ hs).1)],
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (2 * H)) t, sub_self,
        integral_rpow_zero_to_area h2H1_gt (T - t)],
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg ht0]
  ring

private lemma integral_twoSidedFbmCov_half (D : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D (1 / 2) t s =
      if t ≤ 0 then 0 else if t ≤ T then D * t * (2 * T - t) else D * T ^ 2 := by
  rw [intervalIntegral.integral_congr (g := fun s : ℝ ↦ 2 * D * min (max t 0) s) fun s hs ↦ by
      have hs0 : 0 ≤ s := (Set.uIcc_of_le hT.le ▸ hs).1
      dsimp only
      rw [scaledTwoSidedFbmCov_half, max_eq_left hs0, max_eq_right (neg_nonpos.mpr hs0),
        min_eq_right (le_max_right (-t) 0), mul_zero, add_zero],
    intervalIntegral.integral_const_mul]
  split_ifs with ht0 htT
  · rw [max_eq_right ht0, intervalIntegral.integral_congr (g := fun _ : ℝ ↦ (0 : ℝ)) fun s hs ↦
      min_eq_left (Set.uIcc_of_le hT.le ▸ hs).1, intervalIntegral.integral_zero, mul_zero]
  · push Not at ht0
    have hi (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ min t s) volume a b :=
      (continuous_const.min continuous_id).continuousOn.intervalIntegrable
    rw [max_eq_left ht0.le, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t T),
      intervalIntegral.integral_congr (g := fun s : ℝ ↦ s) fun s hs ↦
        min_eq_right (Set.uIcc_of_le ht0.le ▸ hs).2,
      intervalIntegral.integral_congr (g := fun _ : ℝ ↦ t) fun s hs ↦
        min_eq_left (Set.uIcc_of_le htT ▸ hs).1,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · push Not at ht0 htT
    rw [max_eq_left ht0.le, intervalIntegral.integral_congr (g := fun s : ℝ ↦ s) fun s hs ↦
      min_eq_right ((Set.uIcc_of_le hT.le ▸ hs).2.trans htT.le), integral_id]
    ring

private noncomputable def areaFunctionalCLM (a b : ℝ) (hab : a ≤ b) : C(Icc a b, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in a..b, f (Set.projIcc a b hab t)
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.add_apply]
        exact intervalIntegral.integral_add
          (f.continuous.comp continuous_projIcc).continuousOn.intervalIntegrable
          (g.continuous.comp continuous_projIcc).continuousOn.intervalIntegrable
      map_smul' := fun r f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul r _ }
    (b - a)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
        (a := a) (b := b) fun t _ ↦ f.norm_coe_le_norm (Set.projIcc a b hab t)
      rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hle
      exact hle)

private lemma areaFunctionalCLM_apply {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    areaFunctionalCLM a b hab f = ∫ t in a..b, f (Set.projIcc a b hab t) := rfl

private lemma areaFunctionalCLM_restrictToIcc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) :
    areaFunctionalCLM a b hab (restrictToIcc a b g hg) = ∫ t in a..b, g t := by
  rw [areaFunctionalCLM_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [restrictToIcc_apply, Set.projIcc_of_mem hab (Set.uIcc_of_le hab ▸ ht)]

private lemma integral_eq_areaFunctionalCLM_of_agree {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    {y : C(Icc a b, ℝ)} (hf : ∀ t : Icc a b, f t = y t) :
    ∫ t in a..b, f t = areaFunctionalCLM a b hab y := by
  rw [areaFunctionalCLM_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht_mem : t ∈ Icc a b := Set.uIcc_of_le hab ▸ ht
  rw [Set.projIcc_of_mem hab ht_mem]; exact hf ⟨t, ht_mem⟩

private lemma exists_measurable_continuous_mod_area {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : ℝ → Ω → ℝ}
    (hX₀_meas : ∀ t, AEMeasurable (X₀ t) P) (hX₀_cont : ∀ ω, Continuous (X₀ · ω)) :
    ∃ (N : Set Ω) (X : ℝ → Ω → ℝ),
      MeasurableSet N ∧ P N = 0 ∧ (∀ t, Measurable (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω ∉ N, ∀ t, X t ω = X₀ t ω) := by
  classical
  let Y : ℚ → Ω → ℝ := fun q ↦ (hX₀_meas (q : ℝ)).mk (X₀ (q : ℝ))
  choose Nq hNq_sub hNq_meas hNq_zero using fun q : ℚ ↦
    exists_measurable_superset_of_null (ae_iff.mp (hX₀_meas (q : ℝ)).ae_eq_mk)
  let N : Set Ω := ⋃ q : ℚ, Nq q
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion hNq_meas
  let X : ℝ → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X₀ t ω
  refine ⟨N, X, hN_meas, measure_iUnion_null hNq_zero, fun t ↦ ?_, fun ω ↦ ?_,
    fun ω hω t ↦ ite_eq_right hω⟩
  · choose q hq using fun n : ℕ ↦
      Rat.denseRange_cast.exists_dist_lt t (one_div_pos.mpr (Nat.cast_add_one_pos n))
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [dist_comm]; exact (hq n).le) ?_
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦ if ω ∈ N then 0 else Y (q n) ω)
      (fun n ↦ Measurable.ite hN_meas measurable_const (hX₀_meas (q n : ℝ)).measurable_mk)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ N
    · simp [X, hω]
    · have h_eq : ∀ n : ℕ, (if ω ∈ N then 0 else Y (q n) ω) = X₀ (q n : ℝ) ω := fun n ↦ by
        rw [ite_eq_right hω]; by_contra hne
        exact hω (Set.mem_iUnion.mpr ⟨q n, hNq_sub (q n) (Ne.symm hne)⟩)
      simp_rw [h_eq, X, ite_eq_right hω]
      exact (hX₀_cont ω).continuousAt.tendsto.comp hq_lim
  · by_cases hω : ω ∈ N
    · simpa [X, hω] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    · simpa [X, hω] using hX₀_cont ω

private lemma covariance_eq_of_ae_eq_area {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  exact integral_congr_ae (hf.mp (hg.mono fun ω hωg hωf ↦ by dsimp only; rw [hωf, hωg]))

private lemma rpow_one_add_area {T r : ℝ} (hT : 0 < T) :
    T * T ^ r = T ^ (r + 1) := by
  calc T * T ^ r = T ^ (1 : ℝ) * T ^ r := by rw [Real.rpow_one]
    _ = T ^ (1 + r) := (Real.rpow_add hT 1 r).symm
    _ = T ^ (r + 1) := by ring_nf

private lemma schilderScale_props {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) :
    1 < √(1 + δ / S) ∧ (√(1 + δ / S)) ^ 2 * S = S + δ := by
  have hdiv : 0 < δ / S := div_pos hδ hS
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(1 + δ / S) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  · rw [Real.sq_sqrt (by positivity)]; field_simp [hS.ne']

end Helpers

/-! ### Section 4.1: Unconstrained Area under Two-Sided fBM -/

section UnconstrainedArea

/-- Exact variance `⟨A_T ^ 2⟩ = D * T ^ (2 + 2 * H) / (1 + H)` of the unconstrained area
`A_T = ∫_0^T x(t) dt` under two-sided fractional Brownian motion. -/
@[expose] noncomputable def unconstrainedAreaVariance (D H T : ℝ) : ℝ :=
  D * T ^ (2 + 2 * H) / (1 + H)

/-- Definitional expansion of `unconstrainedAreaVariance`. -/
@[simp, grind =]
theorem unconstrainedAreaVariance_def (D H T : ℝ) :
    unconstrainedAreaVariance D H T = D * T ^ (2 + 2 * H) / (1 + H) := rfl

/-- Nonnegativity of `unconstrainedAreaVariance` for `0 ≤ D`, `-1 < H`, and `0 ≤ T`. -/
theorem unconstrainedAreaVariance_nonneg {D H T : ℝ} (hD : 0 ≤ D) (hH : -1 < H) (hT : 0 ≤ T) :
    0 ≤ unconstrainedAreaVariance D H T :=
  div_nonneg (mul_nonneg hD (Real.rpow_nonneg hT _)) (by linarith)

/-- Strict positivity of `unconstrainedAreaVariance` for `0 < D`, `-1 < H`, and `0 < T`. -/
theorem unconstrainedAreaVariance_pos {D H T : ℝ} (hD : 0 < D) (hH : -1 < H) (hT : 0 < T) :
    0 < unconstrainedAreaVariance D H T :=
  div_pos (mul_pos hD (Real.rpow_pos_of_pos hT _)) (by linarith)

/-- Exact centered Gaussian probability density function of the unconstrained area
`A_T = ∫_0^T x(t) dt` under two-sided fBM. -/
@[expose] noncomputable def unconstrainedAreaPDF (D H A T : ℝ) : ℝ :=
  Real.sqrt ((1 + H) / (2 * Real.pi * D * T ^ (2 + 2 * H))) *
    Real.exp (-(1 + H) * A ^ 2 / (2 * D * T ^ (2 + 2 * H)))

/-- Definitional expansion of `unconstrainedAreaPDF`. -/
@[simp, grind =]
theorem unconstrainedAreaPDF_def (D H A T : ℝ) :
    unconstrainedAreaPDF D H A T =
      Real.sqrt ((1 + H) / (2 * Real.pi * D * T ^ (2 + 2 * H))) *
        Real.exp (-(1 + H) * A ^ 2 / (2 * D * T ^ (2 + 2 * H))) := rfl

/-- For `0 < D`, `0 < H`, and `0 < T`, `unconstrainedAreaPDF D H A T` coincides identically with
`ProbabilityTheory.gaussianPDFReal 0 (unconstrainedAreaVariance D H T).toNNReal A`. -/
theorem unconstrainedAreaPDF_eq_gaussianPDFReal {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (A : ℝ)
    {T : ℝ} (hT : 0 < T) :
    unconstrainedAreaPDF D H A T =
      ProbabilityTheory.gaussianPDFReal 0 (unconstrainedAreaVariance D H T).toNNReal A := by
  have h1H : 0 < 1 + H := by linarith
  have hTpow : 0 < T ^ (2 + 2 * H) := Real.rpow_pos_of_pos hT _
  rw [unconstrainedAreaPDF_def, ProbabilityTheory.gaussianPDFReal,
    Real.coe_toNNReal _ (unconstrainedAreaVariance_nonneg hD.le (by linarith) hT.le),
    unconstrainedAreaVariance_def, sub_zero]
  congr 1
  · rw [← Real.sqrt_inv]; congr 1; field_simp [hD.ne', h1H.ne', hTpow.ne', Real.pi_pos.ne']
  · congr 1; field_simp [hD.ne', h1H.ne', hTpow.ne']

/-- Exact double-integral formula for the variance of the unconstrained area `A_T = ∫_0^T x(t) dt`:
`∫ s in 0..T, ∫ t in 0..T, scaledTwoSidedFbmCov D H s t = unconstrainedAreaVariance D H T`. -/
theorem integral_integral_twoSidedFbmCov {D H T : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, scaledTwoSidedFbmCov D H s t) =
      unconstrainedAreaVariance D H T := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD hH0 hH1⟩
  have hinner : ⟪scaledFbmAreaKer D H 0 T, scaledFbmAreaKer D H 0 T⟫ =
      ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, scaledTwoSidedFbmCov D H s t := by
    rw [inner_scaledFbmAreaKer_left hH0]
    exact intervalIntegral.integral_congr fun s _ ↦ scaledFbmAreaKer_apply hH0 0 T s
  rw [← hinner, inner_scaledFbmAreaKer_self hH0 hT, unconstrainedAreaVariance_def,
    show 2 * H + 2 = 2 + 2 * H by ring]

private lemma integral_dyadicHatSum_Icc {T : ℝ} (hT : 0 < T) (m : ℕ) (f : C(Icc (0 : ℝ) T, ℝ)) :
    areaFunctionalCLM 0 T hT.le (dyadicPiecewiseLinear 0 T m f) =
      ∑ k : Fin (2 ^ m + 1),
        areaFunctionalCLM 0 T hT.le (dyadicHatFun 0 T m k) * f (dyadicGridNodeIcc hT.le m k) := by
  rw [dyadicPiecewiseLinear_eq_hatSum hT m f, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma tendsto_dyadic_area_variance {D H T : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hT : 0 < T) :
    Tendsto (fun m : ℕ ↦
      ∑ j : Fin (2 ^ m + 1), ∑ k : Fin (2 ^ m + 1),
        areaFunctionalCLM 0 T hT.le (dyadicHatFun 0 T m j) *
          areaFunctionalCLM 0 T hT.le (dyadicHatFun 0 T m k) *
          scaledTwoSidedFbmCov D H (dyadicGridNode 0 T m j) (dyadicGridNode 0 T m k))
      atTop (𝓝 (unconstrainedAreaVariance D H T)) := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD hH0 hH1⟩
  let L := areaFunctionalCLM 0 T hT.le
  let c (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := L (dyadicHatFun 0 T m k)
  let t (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := dyadicGridNode 0 T m k
  let g (m : ℕ) : ScaledFbmRKHS D H := ∑ k : Fin (2 ^ m + 1), c m k • scaledFbmKer D H (t m k)
  have hquad_eq (m : ℕ) :
      (∑ j : Fin (2 ^ m + 1), ∑ k : Fin (2 ^ m + 1),
        c m j * c m k * scaledTwoSidedFbmCov D H (t m j) (t m k)) = ⟪g m, g m⟫ := by
    simp only [g, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
      inner_scaledFbmKer_scaledFbmKer]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [scaledTwoSidedFbmCov_symm D H (t m k) (t m j)]; ring
  have hg_lim : Tendsto g atTop (𝓝 (scaledFbmAreaKer D H 0 T)) := by
    let Φ (m : ℕ) : ℝ → ScaledFbmRKHS D H := fun s ↦
      ∑ k : Fin (2 ^ m +
        1), dyadicHatFun 0 T m k (Set.projIcc 0 T hT.le s) • scaledFbmKer D H (t m k)
    have hgm_eq (m : ℕ) : g m = ∫ s in (0 : ℝ)..T, Φ m s := by
      dsimp only [Φ, g, c]
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun k s ↦ dyadicHatFun 0 T m k (Set.projIcc 0 T hT.le s) • scaledFbmKer D H (t m k))
        fun k _ ↦ (((dyadicHatFun 0 T m k).continuous.comp continuous_projIcc).smul
          continuous_const).continuousOn.intervalIntegrable]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_smul_const]; rfl
    have hlim_int : Tendsto (fun m : ℕ ↦ ∫ s in (0 : ℝ)..T, Φ m s) atTop
        (𝓝 (∫ s in (0 : ℝ)..T, scaledFbmKer D H s)) := by
      let M : ℝ := 2 * D * T ^ (2 * H)
      have hker_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖scaledFbmKer D H s‖ ≤ √M := fun s hs ↦ by
        refine le_sqrt_of_sq_le ?_
        rw [norm_scaledFbmKer_sq D hH0.ne', abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs.1 hs.2 (by positivity)) (by positivity)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ √M)
        (Eventually.of_forall fun m ↦ (continuous_finsetSum _ fun k _ ↦
          ((dyadicHatFun 0 T m k).continuous.comp continuous_projIcc).smul
            continuous_const).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun m ↦ Eventually.of_forall fun s hs ↦ ?_)
        intervalIntegrable_const
        (Eventually.of_forall fun s hs ↦ ?_)
      · have hs_mem : s ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ hs)
        let sIcc : Icc (0 : ℝ) T := ⟨s, hs_mem⟩
        calc ‖Φ m s‖
            ≤ ∑ k : Fin (2 ^ m + 1),
                ‖dyadicHatFun 0 T m k (Set.projIcc 0 T hT.le s) • scaledFbmKer D H (t m k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k : Fin (2 ^ m + 1), dyadicHatFun 0 T m k sIcc * √M :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [Set.projIcc_of_mem hT.le hs_mem, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (dyadicHatFun_nonneg 0 T m k sIcc)]
                exact mul_le_mul_of_nonneg_left
                  (hker_bd (t m k) (dyadicGridNode_mem_Icc hT.le m k))
                  (dyadicHatFun_nonneg 0 T m k sIcc)
          _ = √M := by rw [← Finset.sum_mul, sum_dyadicHatFun_eq_one hT m sIcc, one_mul]
      · have hs_mem : s ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ hs)
        let sIcc : Icc (0 : ℝ) T := ⟨s, hs_mem⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.1
          ((continuous_scaledFbmKer (D := D) hH0).continuousAt (x := s)) ε hε
        have hstep_lim : Tendsto (fun m : ℕ ↦ (T - 0) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hstep_lim δ hδ
        refine ⟨N, fun m hm ↦ ?_⟩
        have hstep_lt : (T - 0) / (2 : ℝ) ^ m < δ := by
          have h1 : dist ((T - 0) / (2 : ℝ) ^ m) 0 < δ := hN m hm
          rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by linarith) (by positivity))] at h1
        rw [dist_eq_norm, show Φ m s - scaledFbmKer D H s = ∑ k : Fin (2 ^ m + 1),
            dyadicHatFun 0 T m k sIcc • (scaledFbmKer D H (t m k) - scaledFbmKer D H s) by
          dsimp only [Φ]
          simp_rw [Set.projIcc_of_mem hT.le hs_mem, smul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_smul, sum_dyadicHatFun_eq_one hT m sIcc, one_smul]; rfl]
        have hex_pos : ∃ k₀ : Fin (2 ^ m + 1), 0 < dyadicHatFun 0 T m k₀ sIcc := by
          by_contra hall; push Not at hall
          have h0 : ∑ k : Fin (2 ^ m + 1), dyadicHatFun 0 T m k sIcc = 0 :=
            Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (dyadicHatFun_nonneg 0 T m k sIcc)
          linarith [sum_dyadicHatFun_eq_one hT m sIcc]
        obtain ⟨k₀, hk₀⟩ := hex_pos
        have hle_sum : ‖∑ k : Fin (2 ^ m + 1),
              dyadicHatFun 0 T m k sIcc • (scaledFbmKer D H (t m k) - scaledFbmKer D H s)‖ <
            ∑ k : Fin (2 ^ m + 1), dyadicHatFun 0 T m k sIcc * ε := by
          refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum (fun k _ ↦ ?_)
            ⟨k₀, Finset.mem_univ k₀, ?_⟩)
          · by_cases hhat : dyadicHatFun 0 T m k sIcc = 0
            · simp [hhat]
            · have hdist : dist (t m k) s < δ := by
                rw [Real.dist_eq, abs_sub_comm]
                exact (eq_zero_of_dyadicHatFun_ne_zero hT m k sIcc hhat).trans hstep_lt
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (dyadicHatFun_nonneg 0 T m k sIcc)]
              exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hδ_bd hdist).le)
                (dyadicHatFun_nonneg 0 T m k sIcc)
          · have hdist : dist (t m k₀) s < δ := by
              rw [Real.dist_eq, abs_sub_comm]
              exact (eq_zero_of_dyadicHatFun_ne_zero hT m k₀ sIcc hk₀.ne').trans hstep_lt
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (dyadicHatFun_nonneg 0 T m k₀ sIcc)]
            exact mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hδ_bd hdist) hk₀
        exact hle_sum.trans_eq
          (by rw [← Finset.sum_mul, sum_dyadicHatFun_eq_one hT m sIcc, one_mul])
    rw [scaledFbmAreaKer_def]; exact hlim_int.congr fun m ↦ (hgm_eq m).symm
  have hinner_lim := Filter.Tendsto.inner (𝕜 := ℝ) hg_lim hg_lim
  rw [inner_scaledFbmAreaKer_self hH0 hT.le, show 2 * H + 2 = 2 + 2 * H by ring] at hinner_lim
  exact hinner_lim.congr fun m ↦ (hquad_eq m).symm

namespace IsScaledTwoSidedFBM

/-- **Exact Centered Gaussian Law of the Unconstrained Area**: for `0 ≤ D`, `0 < H ≤ 1`, `0 < T`,
and a two-sided fractional Brownian motion `X` with everywhere continuous sample paths, the area
random variable `ω ↦ ∫ t in 0..T, X t ω` has exact Gaussian law
`gaussianReal 0 (unconstrainedAreaVariance D H T).toNNReal`. -/
theorem hasLaw_integral_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H T : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T)
    {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    HasLaw (fun ω ↦ ∫ t in (0 : ℝ)..T, X t ω)
      (gaussianReal 0 (unconstrainedAreaVariance D H T).toNNReal) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨N, X', _, hN_zero, hX'_meas, hX'_cont, hX'_eq⟩ :=
    exists_measurable_continuous_mod_area (fun t ↦ hX.aemeasurable t) hX_cont
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := compl_mem_ae_iff.mpr hN_zero
  have hmod : IsModification P X X' :=
    isModification_iff.mpr fun t ↦ hN_ae.mono fun ω hω ↦ (hX'_eq ω hω t).symm
  have hX' : IsGaussianProcess X' P := hX.isGaussianProcess.congr hmod
  have hm' : ∀ t, ∫ ω, X' t ω ∂P = 0 := fun t ↦ by
    rw [← integral_congr_ae (hmod t), hX.integral_eval t]
  have hcov' : ∀ s t, cov[X' s, X' t; P] = scaledTwoSidedFbmCov D H s t := fun s t ↦ by
    rw [← covariance_eq_of_ae_eq_area (hmod s) (hmod t), hX.covariance_eval s t]
  let Φ' : Ω → C(Icc (0 : ℝ) T, ℝ) := fun ω ↦ restrictToIcc 0 T (X' · ω) (hX'_cont ω)
  have hΦ'_meas : Measurable Φ' := measurable_restrictToIcc_process hX'_meas hX'_cont 0 T
  let L := areaFunctionalCLM 0 T hT.le
  let A' : Ω → ℝ := fun ω ↦ ∫ t in (0 : ℝ)..T, X' t ω
  have hA'_eq : A' = L ∘ Φ' := funext fun ω ↦ (areaFunctionalCLM_restrictToIcc hT.le _).symm
  have hA'_meas : Measurable A' := hA'_eq ▸ L.continuous.measurable.comp hΦ'_meas
  suffices hlaw' : HasLaw A' (gaussianReal 0 (unconstrainedAreaVariance D H T).toNNReal) P from
    hlaw'.congr
      (hN_ae.mono fun ω hω ↦ intervalIntegral.integral_congr fun t _ ↦ (hX'_eq ω hω t).symm)
  refine ⟨hA'_meas.aemeasurable, ?_⟩
  have : IsFiniteMeasure (P.map A') := Measure.isFiniteMeasure_map P A'
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  let c (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := L (dyadicHatFun 0 T m k)
  let t (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := dyadicGridNode 0 T m k
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ k : Fin (2 ^ m + 1), c m k * X' (t m k) ω
  let v (m : ℕ) : ℝ := ∑ j : Fin (2 ^ m + 1), ∑ k : Fin (2 ^ m + 1),
    c m j * c m k * scaledTwoSidedFbmCov D H (t m j) (t m k)
  have hS_eq (m : ℕ) (ω : Ω) : L (dyadicPiecewiseLinear 0 T m (Φ' ω)) = S m ω := by
    rw [integral_dyadicHatSum_Icc hT m (Φ' ω)]; rfl
  have hS_char (m : ℕ) :
      (∫ ω, Complex.exp ((u : ℂ) * (S m ω : ℂ) * Complex.I) ∂P) =
        Complex.exp (-((v m : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) := by
    let d : ℕ := 2 ^ m + 1
    let I : Finset ℝ := Finset.univ.image (t m)
    let lin : (I → ℝ) →L[ℝ] ℝ := ∑ k : Fin d, c m k • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : I ↦ ℝ) ⟨t m k, Finset.mem_image_of_mem (t m) (Finset.mem_univ k)⟩
    have hS_meas : Measurable (S m) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hX'_meas (t m k))
    have hcomp : S m = lin ∘ (fun ω ↦ I.restrict (X' · ω)) := funext fun ω ↦ by
      simp only [S, lin, Function.comp_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; rfl
    have hS_gauss : HasGaussianLaw (S m) P :=
      hcomp ▸ ProbabilityTheory.HasGaussianLaw.map (hX'.hasGaussianLaw I) lin
    have hmean : ∫ ω, S m ω ∂P = 0 := by
      dsimp only [S]
      rw [integral_finsetSum Finset.univ fun k _ ↦
        (hX'.hasGaussianLaw_eval (t m k)).integrable.const_mul (c m k)]
      simp [integral_const_mul, hm']
    have hvar : Var[S m; P] = v m := by
      have hint : ∀ k : Fin d, MemLp (fun ω ↦ c m k * X' (t m k) ω) 2 P := fun k ↦
        ((hX'.hasGaussianLaw_eval (t m k)).memLp_two).const_mul (c m k)
      rw [← covariance_self hS_meas.aemeasurable]
      dsimp only [S]
      rw [covariance_fun_sum_left hint (memLp_finsetSum Finset.univ fun k _ ↦ hint k)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_fun_sum_right hint (hint j)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change cov[c m j • X' (t m j), c m k • X' (t m k); P] = _
      rw [covariance_smul_left, covariance_smul_right, hcov' (t m j) (t m k)]; ring
    have hcf_lhs : charFun (P.map (S m)) u =
        ∫ ω, Complex.exp ((u : ℂ) * (S m ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real]; exact integral_map hS_meas.aemeasurable (by fun_prop)
    rw [← hcf_lhs, hS_gauss.map_eq_gaussianReal, charFun_gaussianReal, hmean,
      Real.coe_toNNReal _ (variance_nonneg (S m) P), hvar]
    congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; ring
  have hchar_lhs : charFun (P.map A') u =
      ∫ ω, Complex.exp ((u : ℂ) * (A' ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real]; exact integral_map hA'_meas.aemeasurable (by fun_prop)
  have hcont_exp : Continuous fun r : ℝ ↦ Complex.exp ((u : ℂ) * (r : ℂ) * Complex.I) := by
    fun_prop
  have hlim_lhs :
      Tendsto (fun m : ℕ ↦ ∫ ω, Complex.exp ((u : ℂ) * (S m ω : ℂ) * Complex.I) ∂P)
        atTop (𝓝 (charFun (P.map A') u)) := by
    rw [hchar_lhs]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ by
        rw [show S m = fun ω ↦ L (dyadicPiecewiseLinear 0 T m (Φ' ω)) from
          funext fun ω ↦ (hS_eq m ω).symm]
        exact hcont_exp.aestronglyMeasurable.comp_measurable
          (L.continuous.measurable.comp
            ((dyadicPiecewiseLinear 0 T m).continuous.measurable.comp hΦ'_meas)))
      (integrable_const (1 : ℝ))
      (fun m ↦ Eventually.of_forall fun ω ↦ by
        rw [show (u : ℂ) * (S m ω : ℂ) * Complex.I = ((u * S m ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun ω ↦ (hcont_exp.tendsto (A' ω)).comp (by
        simp_rw [← hS_eq]; rw [hA'_eq]
        exact (L.continuous.tendsto (Φ' ω)).comp (tendsto_dyadicPiecewiseLinear 0 T (Φ' ω))))
  have hlim_rhs :
      Tendsto (fun m : ℕ ↦ Complex.exp (-((v m : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))
        atTop (𝓝 (charFun (gaussianReal 0 (unconstrainedAreaVariance D H T).toNNReal) u)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _
      (unconstrainedAreaVariance_nonneg hD (by linarith) hT.le)]
    have hcont_c : Continuous fun r : ℝ ↦ Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2) := by fun_prop
    have hlim_v := (hcont_c.tendsto (unconstrainedAreaVariance D H T)).comp
      (tendsto_dyadic_area_variance hD hH0 hH1 hT)
    refine hlim_v.trans_eq (congrArg 𝓝 ?_)
    congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; ring
  simp_rw [hS_char] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end IsScaledTwoSidedFBM

/-- Lagrange multiplier `μ = 2 * A * (1 + H) / (D * T ^ (2 + 2 * H))` enforcing the unconstrained
area constraint `∫_0^T x(t) dt = A`. -/
@[expose] noncomputable def unconstrainedAreaMu (D H A T : ℝ) : ℝ :=
  2 * A * (1 + H) / (D * T ^ (2 + 2 * H))

/-- Definitional expansion of `unconstrainedAreaMu`. -/
@[simp, grind =]
theorem unconstrainedAreaMu_def (D H A T : ℝ) :
    unconstrainedAreaMu D H A T = 2 * A * (1 + H) / (D * T ^ (2 + 2 * H)) := rfl

/-- Optimal Cameron--Martin trajectory `x_*(t) = (μ / 2) • scaledFbmAreaKer D H 0 T` in
`ScaledFbmRKHS D H`
minimizing `fbmAction D H` subject to `∫_0^T x(t) dt = A`. -/
@[expose] noncomputable def unconstrainedAreaOptimalPath (D H A T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] : ScaledFbmRKHS D H :=
  (unconstrainedAreaMu D H A T / 2) • scaledFbmAreaKer D H 0 T

/-- Definitional expansion of `unconstrainedAreaOptimalPath`. -/
theorem unconstrainedAreaOptimalPath_def (D H A T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    unconstrainedAreaOptimalPath D H A T =
      (unconstrainedAreaMu D H A T / 2) • scaledFbmAreaKer D H 0 T := rfl

/-- Pointwise evaluation formula `x_*(t) = (μ / 2) * ∫_0^T κ(t, s) ds` for `0 < H`. -/
theorem unconstrainedAreaOptimalPath_apply {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (A T t : ℝ) :
    unconstrainedAreaOptimalPath D H A T t =
      (unconstrainedAreaMu D H A T / 2) * ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s := by
  rw [unconstrainedAreaOptimalPath_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    scaledFbmAreaKer_apply hH]

/-- The unconstrained area optimal path vanishes at `t = 0` whenever `H ≠ 0`. -/
theorem unconstrainedAreaOptimalPath_zero (D : ℝ) {H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0) (A T : ℝ) :
    unconstrainedAreaOptimalPath D H A T 0 = 0 :=
  scaledFbmRKHS_apply_zero hH _

/-- Exact area constraint `∫ t in 0..T, x_*(t) = A` for `0 < D`, `0 < H`, and `0 < T`. -/
theorem unconstrainedAreaOptimalPath_area {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH : 0 < H) (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, unconstrainedAreaOptimalPath D H A T t = A := by
  have h1H : 1 + H ≠ 0 := by linarith
  have hTpow : T ^ (2 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  rw [← inner_scaledFbmAreaKer_right hH, unconstrainedAreaOptimalPath_def, inner_smul_left,
    conj_trivial,
    inner_scaledFbmAreaKer_self hH hT.le, unconstrainedAreaMu_def, show 2 * H + 2 =
      2 + 2 * H by ring]
  field_simp [hD.ne', h1H, hTpow]

/-- Standard Brownian (`H = 1 / 2`) piecewise profile of `unconstrainedAreaOptimalPath`:
`0` for `t ≤ 0`, `3 * A * t * (2 * T - t) / (2 * T ^ 3)` for `0 ≤ t ≤ T`, and
`3 * A / (2 * T)` for `T ≤ t`. -/
theorem unconstrainedAreaOptimalPath_half {D : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef] (hD : 0 < D) (A : ℝ) {T : ℝ}
      (hT : 0 < T)
    (t : ℝ) :
    unconstrainedAreaOptimalPath D (1 / 2) A T t =
      if t ≤ 0 then 0
      else if t ≤ T then 3 * A * t * (2 * T - t) / (2 * T ^ 3)
      else 3 * A / (2 * T) := by
  rw [unconstrainedAreaOptimalPath_apply (by norm_num : (0 : ℝ) < 1 / 2),
    unconstrainedAreaMu_def, integral_twoSidedFbmCov_half D hT t,
    show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  split_ifs with ht0 htT <;> [ring; (field_simp [hD.ne', hT.ne']; ring);
    (field_simp [hD.ne', hT.ne']; ring)]

/-- Ballistic (`H = 1`) linear profile `unconstrainedAreaOptimalPath D 1 A T t = 2 * A * t / T ^ 2`
for all `t : ℝ`. -/
theorem unconstrainedAreaOptimalPath_one {D : ℝ} [Fact (scaledTwoSidedFbmOpKernel D 1).PosSemidef]
    (hD : 0 < D) (A : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    unconstrainedAreaOptimalPath D 1 A T t = 2 * A * t / T ^ 2 := by
  rw [unconstrainedAreaOptimalPath_apply zero_lt_one, unconstrainedAreaMu_def,
    show ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D 1 t s = D * t * T ^ 2 by
      simp_rw [scaledTwoSidedFbmCov_one]; rw [intervalIntegral.integral_const_mul,
        integral_id]; ring,
    show (2 : ℝ) + 2 * 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hD.ne', hT.ne']; ring

/-- Minimum geometrical-optics action `(1 + H) * A ^ 2 / (2 * D * T ^ (2 + 2 * H))` for the
unconstrained area `A_T = ∫_0^T x(t) dt = A`. -/
@[expose] noncomputable def unconstrainedAreaAction (D H A T : ℝ) : ℝ :=
  (1 + H) * A ^ 2 / (2 * D * T ^ (2 + 2 * H))

/-- Definitional expansion of `unconstrainedAreaAction`. -/
@[simp, grind =]
theorem unconstrainedAreaAction_def (D H A T : ℝ) :
    unconstrainedAreaAction D H A T = (1 + H) * A ^ 2 / (2 * D * T ^ (2 + 2 * H)) := rfl

/-- Nonnegativity of `unconstrainedAreaAction` for `0 ≤ D`, `-1 ≤ H`, and `0 ≤ T`. -/
theorem unconstrainedAreaAction_nonneg {D H : ℝ} (hD : 0 ≤ D) (hH : -1 ≤ H) (A : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    0 ≤ unconstrainedAreaAction D H A T :=
  div_nonneg (mul_nonneg (by linarith) (sq_nonneg A))
    (mul_nonneg (mul_nonneg zero_le_two hD) (Real.rpow_nonneg hT _))

/-- Strict positivity of `unconstrainedAreaAction` for `0 < D`, `-1 < H`, `A ≠ 0`, and `0 < T`. -/
theorem unconstrainedAreaAction_pos {D H A T : ℝ} (hD : 0 < D) (hH : -1 < H) (hA : A ≠ 0)
    (hT : 0 < T) :
    0 < unconstrainedAreaAction D H A T :=
  div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero hA))
    (mul_pos (mul_pos two_pos hD) (Real.rpow_pos_of_pos hT _))

/-- Exact action evaluation: `fbmAction D H (unconstrainedAreaOptimalPath D H A T)` equals
`unconstrainedAreaAction D H A T` for `0 < D`, `0 < H`, and `0 < T`. -/
theorem fbmAction_unconstrainedAreaOptimalPath {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hD : 0 < D) (hH : 0 < H) (A : ℝ) {T : ℝ}
    (hT : 0 < T) :
    fbmAction D H (unconstrainedAreaOptimalPath D H A T) = unconstrainedAreaAction D H A T := by
  have h1H : 1 + H ≠ 0 := by linarith
  have hTpow : T ^ (2 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  rw [unconstrainedAreaOptimalPath_def, fbmAction_smul, fbmAction_apply,
    ← real_inner_self_eq_norm_sq, inner_scaledFbmAreaKer_self hH hT.le, unconstrainedAreaMu_def,
    unconstrainedAreaAction_def, show 2 * H + 2 = 2 + 2 * H by ring]
  field_simp [hD.ne', h1H, hTpow]

/-- **Global Cameron--Martin Variational Lower Bound for Unconstrained Area**: for `0 < D`,
`0 < H`, `0 ≤ A`, `0 < T`, and every `f : ScaledFbmRKHS D H` satisfying `A ≤ ∫ t in 0..T, f t`, its
action satisfies `unconstrainedAreaAction D H A T ≤ fbmAction D H f`. -/
theorem unconstrainedAreaAction_le_fbmAction {D H A T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hD : 0 < D) (hH : 0 < H) (hA : 0 ≤ A)
    (hT : 0 < T) {f : ScaledFbmRKHS D H} (hf : A ≤ ∫ t in (0 : ℝ)..T, f t) :
    unconstrainedAreaAction D H A T ≤ fbmAction D H f := by
  have hnorm := RealInnerProductSpace.sq_norm_ge_of_le_inner
    (by rwa [inner_scaledFbmAreaKer_left hH] : A ≤ ⟪scaledFbmAreaKer D H 0 T, f⟫) hA
  rw [← real_inner_self_eq_norm_sq, inner_scaledFbmAreaKer_self hH hT.le,
    show 2 * H + 2 = 2 + 2 * H by ring] at hnorm
  have h1H : 1 + H ≠ 0 := by linarith
  have hTpow : T ^ (2 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  calc unconstrainedAreaAction D H A T
      = (1 / 2 : ℝ) * (A ^ 2 / (D * T ^ (2 + 2 * H) / (1 + H))) := by
        rw [unconstrainedAreaAction_def]; field_simp [hD.ne', h1H, hTpow]
    _ ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = fbmAction D H f := (fbmAction_apply D H f).symm

/-- **Small-Noise Schilder Tail Asymptotic for the Unconstrained Area**: for `0 < D`,
`0 < H ≤ 1`, `0 < A`, and `0 < T`,
`ε * log P(∫_0^T √ε * X_t dt ≥ A) → -unconstrainedAreaAction D H A T` as `ε → 0⁺`. -/
theorem tendsto_unconstrainedArea_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H A T : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hA : 0 < A) (hT : 0 < T)
    {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real {ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * X t ω}))
      (𝓝[>] 0) (𝓝 (-unconstrainedAreaAction D H A T)) := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1⟩
  let S_star : ℝ := unconstrainedAreaAction D H A T
  have hS_pos : 0 < S_star := unconstrainedAreaAction_pos hD (by linarith) hA.ne' hT
  let L := areaFunctionalCLM 0 T hT.le
  have hL_scaled (ε : ℝ) (ω : Ω) :
      L (√ε • restrictToIcc 0 T (X · ω) (hX_cont ω)) = ∫ t in (0 : ℝ)..T, √ε * X t ω := by
    rw [map_smul, smul_eq_mul, areaFunctionalCLM_restrictToIcc hT.le (hX_cont ω),
      ← intervalIntegral.integral_const_mul]
  refine tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1 hX hX_cont hT
    (fun ε ↦ {ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * X t ω}) S_star hS_pos.le
    {y | A ≤ L y} (isClosed_Ici.preimage L.continuous)
    (Eventually.of_forall fun ε ω hω ↦ by simpa [hL_scaled] using hω)
    (fun y hy ↦ schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1 0 T y S_star fun f hf ↦
      unconstrainedAreaAction_le_fbmAction hD hH0 hA.le hT
        ((integral_eq_areaFunctionalCLM_of_agree hT.le hf).symm ▸ hy))
    fun δ hδ ↦ ?_
  let c : ℝ := √(1 + δ / S_star)
  obtain ⟨hc_gt1, hc_sq⟩ := schilderScale_props hS_pos hδ
  let f₀ : ScaledFbmRKHS D H := c • unconstrainedAreaOptimalPath D H A T
  let y₀ : C(Icc (0 : ℝ) T, ℝ) := restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
  refine ⟨{y | A < L y}, isOpen_Ioi.preimage L.continuous,
    Eventually.of_forall fun ε ω (hω : A < L _) ↦ by rw [hL_scaled] at hω; exact hω.le, y₀, ?_, ?_⟩
  · change A < L y₀
    rw [areaFunctionalCLM_restrictToIcc hT.le (continuous_of_mem_scaledFbmRKHS hH0 f₀)]
    have hf₀_int : ∫ t in (0 : ℝ)..T, f₀ t = c * A := by
      simp_rw [f₀, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul, unconstrainedAreaOptimalPath_area hD hH0 A hT]
    rw [hf₀_int]; nlinarith
  · have hf₀_mem : f₀ ∈
        LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 T).toLinearMap :=
      Submodule.smul_mem _ c (Submodule.smul_mem _ _
        (scaledFbmAreaKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 T
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩))
    rw [schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1 0 T hf₀_mem,
      fbmAction_smul, fbmAction_unconstrainedAreaOptimalPath hD hH0 A hT]
    exact le_of_eq (congrArg ENNReal.ofReal hc_sq)

end UnconstrainedArea

/-! ### Section 4.2: Area under Fractional Brownian Bridge and Excursion -/

section BridgeAndExcursionArea

/-- Area Lagrange multiplier `μ = 4 * A * (1 + H) / (D * (1 - H) * T ^ (2 + 2 * H))` for a
fractional Brownian bridge or excursion with area `A` on `[0, T]`. -/
@[expose] noncomputable def bridgeAreaMu (D H A T : ℝ) : ℝ :=
  4 * A * (1 + H) / (D * (1 - H) * T ^ (2 + 2 * H))

/-- Definitional expansion of `bridgeAreaMu`. -/
@[simp, grind =]
theorem bridgeAreaMu_def (D H A T : ℝ) :
    bridgeAreaMu D H A T = 4 * A * (1 + H) / (D * (1 - H) * T ^ (2 + 2 * H)) := rfl

/-- Endpoint Lagrange multiplier `λ = -2 * A * (1 + H) / (D * (1 - H) * T ^ (1 + 2 * H))` for a
fractional Brownian bridge or excursion with area `A` on `[0, T]`. -/
@[expose] noncomputable def bridgeAreaLambda (D H A T : ℝ) : ℝ :=
  -2 * A * (1 + H) / (D * (1 - H) * T ^ (1 + 2 * H))

/-- Definitional expansion of `bridgeAreaLambda`. -/
@[simp, grind =]
theorem bridgeAreaLambda_def (D H A T : ℝ) :
    bridgeAreaLambda D H A T = -2 * A * (1 + H) / (D * (1 - H) * T ^ (1 + 2 * H)) := rfl

/-- Optimal Cameron--Martin trajectory
`x_*(t) = (μ / 2) • scaledFbmAreaKer D H 0 T + (λ / 2) • scaledFbmKer D H T` in `ScaledFbmRKHS D
H` dominating
large areas `A` under both fractional Brownian bridge and fractional Brownian excursion on
`[0, T]`. -/
@[expose] noncomputable def bridgeAreaOptimalPath (D H A T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] : ScaledFbmRKHS D H :=
  (bridgeAreaMu D H A T / 2) • scaledFbmAreaKer D H 0 T +
    (bridgeAreaLambda D H A T / 2) • scaledFbmKer D H T

/-- Definitional expansion of `bridgeAreaOptimalPath`. -/
theorem bridgeAreaOptimalPath_def (D H A T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    bridgeAreaOptimalPath D H A T =
      (bridgeAreaMu D H A T / 2) • scaledFbmAreaKer D H 0 T +
        (bridgeAreaLambda D H A T / 2) • scaledFbmKer D H T := rfl

/-- Pointwise evaluation formula for `bridgeAreaOptimalPath` (`0 < H`). -/
theorem bridgeAreaOptimalPath_apply {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (A T t : ℝ) :
    bridgeAreaOptimalPath D H A T t =
      (bridgeAreaMu D H A T / 2) * (∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s) +
        (bridgeAreaLambda D H A T / 2) * scaledTwoSidedFbmCov D H t T := by
  rw [bridgeAreaOptimalPath_def, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, RKHS.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, scaledFbmAreaKer_apply hH,
      scaledFbmKer_apply]

/-- `bridgeAreaOptimalPath` vanishes at `t = 0` (`H ≠ 0`). -/
theorem bridgeAreaOptimalPath_zero (D : ℝ) {H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (A T : ℝ) :
    bridgeAreaOptimalPath D H A T 0 = 0 :=
  scaledFbmRKHS_apply_zero hH _

/-- `bridgeAreaOptimalPath` satisfies the bridge endpoint condition `x_*(T) = 0` (`0 < D`,
`0 < H < 1`, `0 < T`). -/
theorem bridgeAreaOptimalPath_T {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A : ℝ) {T : ℝ} (hT : 0 < T) :
    bridgeAreaOptimalPath D H A T T = 0 := by
  have h1mH : 1 - H ≠ 0 := (sub_pos.mpr hH1).ne'
  have hT2H : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have hT1 : T ^ (1 + 2 * H) = T * T ^ (2 * H) := by
    rw [rpow_one_add_area hT, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [rpow_one_add_area hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  rw [← inner_scaledFbmKer D H T, bridgeAreaOptimalPath_def, inner_add_left, inner_smul_left,
    inner_smul_left, conj_trivial, conj_trivial, inner_scaledFbmAreaKer_scaledFbmKer hH0 hT.le,
    inner_scaledFbmKer_scaledFbmKer, scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT,
      bridgeAreaMu_def,
    bridgeAreaLambda_def, show 2 * H + 1 = 1 + 2 * H by ring, hT2, hT1]
  field_simp [hD.ne', h1mH, hT.ne', hT2H]; ring

/-- `bridgeAreaOptimalPath` satisfies the area constraint `∫ t in 0..T, x_*(t) = A` (`0 < D`,
`0 < H < 1`, `0 < T`). -/
theorem bridgeAreaOptimalPath_area {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, bridgeAreaOptimalPath D H A T t = A := by
  have h1mH : 1 - H ≠ 0 := (sub_pos.mpr hH1).ne'
  have h1pH : 1 + H ≠ 0 := by linarith
  have hT1 : T ^ (1 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [rpow_one_add_area hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  rw [← inner_scaledFbmAreaKer_left hH0, bridgeAreaOptimalPath_def, inner_add_right,
    inner_smul_right,
    inner_smul_right, inner_scaledFbmAreaKer_self hH0 hT.le,
      inner_scaledFbmAreaKer_scaledFbmKer hH0 hT.le,
    bridgeAreaMu_def, bridgeAreaLambda_def, show 2 * H + 2 = 2 + 2 * H by ring,
    show 2 * H + 1 = 1 + 2 * H by ring, hT2]
  field_simp [hD.ne', h1mH, h1pH, hT.ne', hT1]; ring

/-- Time-reflection symmetry of `bridgeAreaOptimalPath` around the midpoint `T / 2`:
`x_*(T - t) = x_*(t)` for all `t : ℝ` (`0 < D`, `0 < H < 1`, `0 < T`). -/
theorem bridgeAreaOptimalPath_symm {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    bridgeAreaOptimalPath D H A T (T - t) = bridgeAreaOptimalPath D H A T t := by
  have h1mH : 1 - H ≠ 0 := (sub_pos.mpr hH1).ne'
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [rpow_one_add_area hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  have hcov_rev (s : ℝ) :
      scaledTwoSidedFbmCov D H (T - t) (T - s) =
        scaledTwoSidedFbmCov D H t s - scaledTwoSidedFbmCov D H t T - scaledTwoSidedFbmCov D H s T +
          scaledTwoSidedFbmCov D H T T := by
    simp only [scaledTwoSidedFbmCov_apply]
    rw [show (T - s) - (T - t) = t - s by ring, abs_sub_comm t s, abs_sub_comm T t,
      abs_sub_comm T s, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
    ring
  have hint_rev :
      (∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H (T - t) s) =
        (∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s) - T * scaledTwoSidedFbmCov D H t T +
          D * T ^ (1 + 2 * H) := by
    rw [show (∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H (T - t) s) =
        ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H (T - t) (T - s) by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ scaledTwoSidedFbmCov D H (T - t) u) T,
        sub_self, sub_zero]]
    simp_rw [hcov_rev]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ scaledTwoSidedFbmCov D H t s) volume 0 T :=
      ((continuous_scaledTwoSidedFbmCov D hH0).comp
        (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ scaledTwoSidedFbmCov D H s T) volume 0 T :=
      ((continuous_scaledTwoSidedFbmCov D hH0).comp
        (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
    have hint_sT : ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H s T = D * T ^ (1 + 2 * H) := by
      have h := inner_scaledFbmAreaKer_scaledFbmKer (D := D) (H := H) hH0 hT.le
      rw [inner_scaledFbmAreaKer_left hH0] at h
      simpa only [scaledFbmKer_apply, show 2 * H + 1 = 1 + 2 * H by ring] using h
    rw [intervalIntegral.integral_add ((hi1.sub intervalIntegrable_const).sub hi2)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hi1.sub intervalIntegrable_const) hi2,
      intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      sub_zero, hint_sT, scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT,
      show T * (2 * D * T ^ (2 * H)) = 2 * D * (T * T ^ (2 * H)) by ring,
      rpow_one_add_area hT, show 2 * H + 1 = 1 + 2 * H by ring]
    ring
  have hcov_Tt : scaledTwoSidedFbmCov D H (T - t) T =
      scaledTwoSidedFbmCov D H T T - scaledTwoSidedFbmCov D H t T := by
    simp only [scaledTwoSidedFbmCov_apply, sub_self, abs_zero,
      Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne'),
      show T - (T - t) = t by ring, abs_sub_comm T t]; ring
  rw [bridgeAreaOptimalPath_apply hH0, bridgeAreaOptimalPath_apply hH0, hint_rev, hcov_Tt,
    scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT, bridgeAreaMu_def, bridgeAreaLambda_def, hT2,
    show T ^ (1 + 2 * H) = T * T ^ (2 * H) by
      rw [rpow_one_add_area hT, show 2 * H + 1 = 1 + 2 * H by ring]]
  have hT2H : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  field_simp [hD.ne', h1mH, hT.ne', hT2H]; ring

/-- Standard Brownian excursion (`H = 1 / 2`) parabolic profile of `bridgeAreaOptimalPath`:
`0` for `t ≤ 0`, `6 * A * t * (T - t) / T ^ 3` for `0 ≤ t ≤ T`, and `0` for `T ≤ t`. -/
theorem bridgeAreaOptimalPath_half {D : ℝ} [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef]
    (hD : 0 < D) (A : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    bridgeAreaOptimalPath D (1 / 2) A T t =
      if t ≤ 0 then 0 else if t ≤ T then 6 * A * t * (T - t) / T ^ 3 else 0 := by
  rw [bridgeAreaOptimalPath_apply (by norm_num : (0 : ℝ) < 1 / 2), bridgeAreaMu_def,
    bridgeAreaLambda_def, integral_twoSidedFbmCov_half D hT t, scaledTwoSidedFbmCov_half,
    max_eq_left hT.le, max_eq_right (neg_nonpos.mpr hT.le),
    min_eq_right (le_max_right (-t) 0), mul_zero, add_zero,
    show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (1 : ℝ) + 2 * (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  split_ifs with ht0 htT
  · rw [max_eq_right ht0, min_eq_left hT.le]; ring
  · push Not at ht0
    rw [max_eq_left ht0.le, min_eq_left htT]; field_simp [hD.ne', hT.ne']; ring
  · push Not at ht0 htT
    rw [max_eq_left ht0.le, min_eq_right htT.le]; field_simp [hD.ne', hT.ne']; ring

private lemma bridgeAreaProfile_pos {p u : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 2 * (1 - u ^ (p + 1) - (1 - u) ^ (p + 1)) + (p + 1) * (u ^ p + (1 - u) ^ p - 1) := by
  have h1u0 : 0 < 1 - u := sub_pos.mpr hu1
  have h1u1 : 1 - u < 1 := by linarith
  rcases le_or_gt p 1 with hp1 | hp1
  · have hu_p : u ≤ u ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le hp1
    have h1u_p : 1 - u ≤ (1 - u) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h1u0 h1u1.le hp1
    have hu_p1 : u ^ (p + 1) < u := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 (show (1 : ℝ) < p + 1 by linarith)
    have h1u_p1 : (1 - u) ^ (p + 1) < 1 - u := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt h1u0 h1u1 (show (1 : ℝ) < p + 1 by linarith)
    nlinarith
  · have hu_rpow : u ^ 2 < u ^ p := by
      simpa only [Real.rpow_two] using Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 hp2
    have h1u_rpow : (1 - u) ^ 2 < (1 - u) ^ p := by
      simpa only [Real.rpow_two] using Real.rpow_lt_rpow_of_exponent_gt h1u0 h1u1 hp2
    rw [show 2 * (1 - u ^ (p + 1) - (1 - u) ^ (p + 1)) + (p + 1) * (u ^ p + (1 - u) ^ p - 1) =
        u ^ p * (p + 1 - 2 * u) + (1 - u) ^ p * (p - 1 + 2 * u) - (p - 1) by
      rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_add h1u0, Real.rpow_one]; ring]
    have hterm1 : u ^ 2 * (p + 1 - 2 * u) < u ^ p * (p + 1 - 2 * u) :=
      mul_lt_mul_of_pos_right hu_rpow (by linarith)
    have hterm2 : (1 - u) ^ 2 * (p - 1 + 2 * u) < (1 - u) ^ p * (p - 1 + 2 * u) :=
      mul_lt_mul_of_pos_right h1u_rpow (by linarith)
    have hquad_pos : 0 < 2 * (2 - p) * u * (1 - u) := by
      have : 0 < 2 - p := sub_pos.mpr hp2; positivity
    linarith [show u ^ 2 * (p + 1 - 2 * u) + (1 - u) ^ 2 * (p - 1 + 2 * u) - (p - 1) =
      2 * (2 - p) * u * (1 - u) by ring]

/-- **Strict Positivity of `bridgeAreaOptimalPath` on `(0, T)`**: for `0 < D`, `0 < H < 1`,
`0 < A`, and `0 < T`, the optimal path `x_*(t)` remains strictly positive throughout `(0, T)` and
is therefore shared by both fractional Brownian bridge and fractional Brownian excursion. -/
theorem bridgeAreaOptimalPath_pos_on_Ioo {D H A T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < bridgeAreaOptimalPath D H A T t := by
  let u : ℝ := t / T
  have hu0 : 0 < u := div_pos ht.1 hT
  have hu1 : u < 1 := (div_lt_one hT).mpr ht.2
  have h1u0 : 0 < 1 - u := sub_pos.mpr hu1
  have ht_eq : t = u * T := (div_mul_cancel₀ t hT.ne').symm
  have hTt_eq : T - t = (1 - u) * T := by rw [ht_eq]; ring
  have h2H1_pos : 0 < 2 * H + 1 := by linarith
  have h1mH_pos : 0 < 1 - H := sub_pos.mpr hH1
  have hT2H_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hT1_eq : T ^ (1 + 2 * H) = T * T ^ (2 * H) := by
    rw [rpow_one_add_area hT, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2_eq : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [rpow_one_add_area hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  have hint_t : ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s =
      D * T * T ^ (2 * H) *
        ((1 - u ^ (2 * H + 1) - (1 - u) ^ (2 * H + 1)) / (2 * H + 1) + u ^ (2 * H)) := by
    rw [integral_twoSidedFbmCov_Icc hH0 ht.1.le ht.2.le, hTt_eq, ht_eq,
      Real.mul_rpow hu0.le hT.le, Real.mul_rpow h1u0.le hT.le, Real.mul_rpow hu0.le hT.le,
      ← rpow_one_add_area hT]; ring
  have hcov_tT : scaledTwoSidedFbmCov D H t T =
      D * T ^ (2 * H) * (u ^ (2 * H) + 1 - (1 - u) ^ (2 * H)) := by
    rw [scaledTwoSidedFbmCov_apply, abs_of_pos ht.1, abs_of_pos hT,
      abs_of_pos (sub_pos.mpr ht.2), hTt_eq, ht_eq,
      Real.mul_rpow hu0.le hT.le, Real.mul_rpow h1u0.le hT.le]; ring
  rw [show bridgeAreaOptimalPath D H A T t =
      (A * (1 + H) / ((1 - H) * (2 * H + 1) * T)) *
        (2 * (1 - u ^ (2 * H + 1) - (1 - u) ^ (2 * H + 1)) +
          (2 * H + 1) * (u ^ (2 * H) + (1 - u) ^ (2 * H) - 1)) by
    rw [bridgeAreaOptimalPath_apply hH0, hint_t, hcov_tT, bridgeAreaMu_def,
      bridgeAreaLambda_def, hT2_eq, hT1_eq]
    field_simp [hD.ne', h1mH_pos.ne', h2H1_pos.ne', hT.ne', hT2H_pos.ne']; ring]
  exact mul_pos
    (div_pos (mul_pos hA (by linarith)) (mul_pos (mul_pos h1mH_pos h2H1_pos) hT))
    (bridgeAreaProfile_pos (by linarith) (by linarith) hu0 hu1)

/-- Minimum geometrical-optics action `(1 + H) * A ^ 2 / ((1 - H) * D * T ^ (2 + 2 * H))` for a
fractional Brownian bridge or excursion with area `A` on `[0, T]`. -/
@[expose] noncomputable def bridgeAreaAction (D H A T : ℝ) : ℝ :=
  (1 + H) * A ^ 2 / ((1 - H) * D * T ^ (2 + 2 * H))

/-- Definitional expansion of `bridgeAreaAction`. -/
@[simp, grind =]
theorem bridgeAreaAction_def (D H A T : ℝ) :
    bridgeAreaAction D H A T = (1 + H) * A ^ 2 / ((1 - H) * D * T ^ (2 + 2 * H)) := rfl

/-- Nonnegativity of `bridgeAreaAction` for `0 ≤ D`, `-1 ≤ H < 1`, and `0 ≤ T`. -/
theorem bridgeAreaAction_nonneg {D H : ℝ} (hD : 0 ≤ D) (hH0 : -1 ≤ H) (hH1 : H < 1) (A : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ bridgeAreaAction D H A T :=
  div_nonneg (mul_nonneg (by linarith) (sq_nonneg A))
    (mul_nonneg (mul_nonneg (sub_pos.mpr hH1).le hD) (Real.rpow_nonneg hT _))

/-- Strict positivity of `bridgeAreaAction` for `0 < D`, `-1 < H < 1`, `A ≠ 0`, and `0 < T`. -/
theorem bridgeAreaAction_pos {D H A T : ℝ} (hD : 0 < D) (hH0 : -1 < H) (hH1 : H < 1) (hA : A ≠ 0)
    (hT : 0 < T) :
    0 < bridgeAreaAction D H A T :=
  div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero hA))
    (mul_pos (mul_pos (sub_pos.mpr hH1) hD) (Real.rpow_pos_of_pos hT _))

/-- Exact action evaluation: `fbmAction D H (bridgeAreaOptimalPath D H A T)` equals
`bridgeAreaAction D H A T` for `0 < D`, `0 < H < 1`, and `0 < T`. -/
theorem fbmAction_bridgeAreaOptimalPath {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A : ℝ) {T : ℝ} (hT : 0 < T) :
    fbmAction D H (bridgeAreaOptimalPath D H A T) = bridgeAreaAction D H A T := by
  set f := bridgeAreaOptimalPath D H A T
  have hnorm : ‖f‖ ^ 2 =
      (bridgeAreaMu D H A T / 2) * (∫ t in (0 : ℝ)..T, f t) +
        (bridgeAreaLambda D H A T / 2) * f T := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(bridgeAreaMu D H A T / 2) • scaledFbmAreaKer D H 0 T +
      (bridgeAreaLambda D H A T / 2) • scaledFbmKer D H T, f⟫ = _
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      inner_scaledFbmAreaKer_left hH0, scaledFbmKer_inner]
  rw [fbmAction_apply, hnorm, bridgeAreaOptimalPath_area hD hH0 hH1 A hT,
    bridgeAreaOptimalPath_T hD hH0 hH1 A hT, bridgeAreaMu_def, bridgeAreaAction_def]; ring

/-- Standard Brownian (`H = 1 / 2`) specialization:
`bridgeAreaAction D (1 / 2) A T = 3 * A ^ 2 / (D * T ^ 3)`. -/
theorem bridgeAreaAction_half (D A T : ℝ) :
    bridgeAreaAction D (1 / 2) A T = 3 * A ^ 2 / (D * T ^ 3) := by
  rw [bridgeAreaAction_def, show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]; ring

/-- **Boundary Limit `H → 0⁺` of `bridgeAreaAction`**: as `H → 0⁺`,
`bridgeAreaAction D H A T → A ^ 2 / (D * T ^ 2)`. -/
theorem tendsto_bridgeAreaAction_zero {D A T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ bridgeAreaAction D H A T) (𝓝[>] 0) (𝓝 (A ^ 2 / (D * T ^ 2))) := by
  have hval_den : (1 - (0 : ℝ)) * D * T ^ (2 + 2 * (0 : ℝ)) = D * T ^ 2 := by norm_num
  have hcont : ContinuousAt (fun H : ℝ ↦ bridgeAreaAction D H A T) 0 := by
    simp only [bridgeAreaAction_def]
    exact ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
      (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul
        ((Real.continuousAt_const_rpow hT.ne').comp
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))))
      (by rw [hval_den]; positivity)
  simpa [bridgeAreaAction_def, show (1 + (0 : ℝ)) * A ^ 2 = A ^ 2 by ring, hval_den] using
    hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Boundary Divergence `H → 1⁻` of `bridgeAreaAction`**: for `0 < D`, `A ≠ 0`, and `0 < T`,
`bridgeAreaAction D H A T → +∞` as `H → 1⁻`. -/
theorem tendsto_bridgeAreaAction_one {D A T : ℝ} (hD : 0 < D) (hA : A ≠ 0) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ bridgeAreaAction D H A T) (𝓝[<] 1) atTop := by
  have hnum_lim : Tendsto (fun H : ℝ ↦ (1 + H) * A ^ 2 / (D * T ^ (2 + 2 * H))) (𝓝[<] 1)
      (𝓝 (2 * A ^ 2 / (D * T ^ 4))) := by
    have hval_den : D * T ^ (2 + 2 * (1 : ℝ)) = D * T ^ 4 := by
      rw [show (2 : ℝ) + 2 * 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hcont : ContinuousAt (fun H : ℝ ↦ (1 + H) * A ^ 2 / (D * T ^ (2 + 2 * H))) 1 :=
      ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
        (continuousAt_const.mul ((Real.continuousAt_const_rpow hT.ne').comp
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))))
        (by rw [hval_den]; positivity)
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [show (1 + (1 : ℝ)) * A ^ 2 = 2 * A ^ 2 by ring, hval_den] at hlim
  have hinv_lim : Tendsto (fun H : ℝ ↦ (1 - H)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      have h1 : Tendsto (fun H : ℝ ↦ (1 : ℝ) - H) (𝓝[<] 1) (𝓝 ((1 : ℝ) - 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
      rwa [sub_self] at h1,
      by filter_upwards [self_mem_nhdsWithin] with H (hH : H < 1); exact sub_pos.mpr hH⟩)
  refine (hnum_lim.pos_mul_atTop
    (div_pos (mul_pos two_pos (sq_pos_of_ne_zero hA)) (mul_pos hD (pow_pos hT 4)))
    hinv_lim).congr fun H ↦ ?_
  rw [bridgeAreaAction_def,
    show (1 - H) * D * T ^ (2 + 2 * H) = (D * T ^ (2 + 2 * H)) * (1 - H) by ring,
    ← div_eq_mul_inv, div_div]

/-- **Global Cameron--Martin Variational Lower Bound for Bridge/Excursion Area**: for `0 < D`,
`0 < H < 1`, `0 ≤ A`, `0 < T`, and every `f : ScaledFbmRKHS D H` satisfying `f T = 0` and
`A ≤ ∫ t in 0..T, f t`, its action satisfies `bridgeAreaAction D H A T ≤ fbmAction D H f`. -/
theorem bridgeAreaAction_le_fbmAction {D H A T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 ≤ A) (hT : 0 < T)
    {f : ScaledFbmRKHS D H} (hfT : f T = 0) (hfA : A ≤ ∫ t in (0 : ℝ)..T, f t) :
    bridgeAreaAction D H A T ≤ fbmAction D H f := by
  let u : ScaledFbmRKHS D H := scaledFbmAreaKer D H 0 T
  let v : ScaledFbmRKHS D H := scaledFbmKer D H T
  have hu2 : ‖u‖ ^ 2 = D * T ^ (2 + 2 * H) / (1 + H) := by
    rw [← real_inner_self_eq_norm_sq, inner_scaledFbmAreaKer_self hH0 hT.le,
      show 2 * H + 2 = 2 + 2 * H by ring]
  have hv2 : ‖v‖ ^ 2 = 2 * D * T ^ (2 * H) := by
    rw [norm_scaledFbmKer_sq D hH0.ne', abs_of_pos hT]
  have huv : ⟪u, v⟫ = D * T ^ (1 + 2 * H) := by
    rw [inner_scaledFbmAreaKer_scaledFbmKer hH0 hT.le, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2H_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have h1pH_pos : 0 < 1 + H := by linarith
  have h1mH_pos : 0 < 1 - H := sub_pos.mpr hH1
  have hT1_eq : T ^ (1 + 2 * H) = T * T ^ (2 * H) := by
    rw [rpow_one_add_area hT, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2_eq : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [rpow_one_add_area hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  have hdet_eq : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 =
      D ^ 2 * (1 - H) * T ^ (2 + 4 * H) / (1 + H) := by
    have hT4 : T ^ (2 + 4 * H) = T ^ 2 * (T ^ (2 * H)) ^ 2 := by
      rw [show 2 + 4 * H = (2 : ℝ) + (2 * H + 2 * H) by ring, Real.rpow_add hT, Real.rpow_two,
        Real.rpow_add hT]; ring
    rw [hu2, hv2, huv, hT2_eq, hT1_eq, hT4]; field_simp [h1pH_pos.ne']; ring
  have hdet_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [hdet_eq]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hD) h1mH_pos) (Real.rpow_pos_of_pos hT _))
      h1pH_pos
  have hbound := RealInnerProductSpace.sq_norm_ge_of_two_inner_le
    (by rw [inner_neg_left, inner_scaledFbmAreaKer_left hH0]; linarith : ⟪-u, f⟫ ≤ -A)
    (by rw [scaledFbmKer_inner, hfT] : ⟪v, f⟫ ≤ 0)
    (by rw [zero_mul, hv2]; nlinarith [mul_pos (mul_pos two_pos hD) hT2H_pos])
    (by rw [zero_mul, inner_neg_left, huv]
        nlinarith [mul_pos hD (Real.rpow_pos_of_pos hT (1 + 2 * H))])
    (by simpa [norm_neg, inner_neg_left] using hdet_pos)
  simp only [norm_neg, inner_neg_left, neg_sq, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero,
    add_zero] at hbound
  have hT4_eq : T ^ (2 + 4 * H) = T ^ (2 + 2 * H) * T ^ (2 * H) := by
    rw [← Real.rpow_add hT, show 2 + 2 * H + 2 * H = 2 + 4 * H by ring]
  have hT2_pos : 0 < T ^ (2 + 2 * H) := Real.rpow_pos_of_pos hT _
  rw [show bridgeAreaAction D H A T =
        (1 / 2 : ℝ) * (A ^ 2 * ‖v‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) by
      rw [bridgeAreaAction_def, hdet_eq, hv2, hT4_eq]
      field_simp [hD.ne', h1pH_pos.ne', h1mH_pos.ne', hT2_pos.ne', hT2H_pos.ne'],
    fbmAction_apply]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-! ### Private bridge projection and Section 4.2 Schilder tail asymptotics -/

private noncomputable def bridgeProjCLM (D H T : ℝ) (hH : 0 < H) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Icc (0 : ℝ) T, ℝ) :=
  let c : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ scaledTwoSidedFbmCov D H t.1 T / scaledTwoSidedFbmCov D H T T,
      (((continuous_scaledTwoSidedFbmCov D hH).comp
        (continuous_subtype_val.prodMk continuous_const)).div_const _)⟩
  let tT : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  LinearMap.mkContinuous
    { toFun := fun y ↦ y - y tT • c
      map_add' := fun x y ↦ by
        ext t; simp [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply]
        ring
      map_smul' := fun r x ↦ by
        ext t; simp [ContinuousMap.sub_apply, ContinuousMap.smul_apply]; ring }
    (1 + ‖c‖)
    (fun y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖y - y tT • c‖
          ≤ ‖y‖ + ‖y tT‖ * ‖c‖ := (norm_sub_le _ _).trans_eq (by rw [norm_smul])
        _ ≤ ‖y‖ + ‖y‖ * ‖c‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right (y.norm_coe_le_norm tT) (norm_nonneg c)) _
        _ = (1 + ‖c‖) * ‖y‖ := by ring)

private lemma bridgeProjCLM_apply {D H T : ℝ} (hH : 0 < H) (hT : 0 ≤ T)
    (y : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    bridgeProjCLM D H T hH hT y t =
      y t - (scaledTwoSidedFbmCov D H t.1 T / scaledTwoSidedFbmCov D H T T) * y ⟨T, hT,
        le_rfl⟩ := by
  simp only [bridgeProjCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]; ring

private lemma bridgeProjCLM_eq_self_of_apply_T {D H T : ℝ} (hH : 0 < H) (hT : 0 ≤ T)
    {y : C(Icc (0 : ℝ) T, ℝ)} (hy : y ⟨T, hT, le_rfl⟩ = 0) :
    bridgeProjCLM D H T hH hT y = y := by
  ext t; rw [bridgeProjCLM_apply, hy, mul_zero, sub_zero]

private lemma areaFunctionalCLM_bridgeProjCLM_scaled {Ω : Type*} {D H T : ℝ}
    (hH : 0 < H) (hT : 0 ≤ T) {X : ℝ → Ω → ℝ} (hX_cont : ∀ ω, Continuous (X · ω))
    (ε : ℝ) (ω : Ω) :
    areaFunctionalCLM 0 T hT
        (bridgeProjCLM D H T hH hT (√ε • restrictToIcc 0 T (X · ω) (hX_cont ω))) =
      ∫ t in (0 : ℝ)..T, √ε * (X t ω -
        (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω) := by
  rw [areaFunctionalCLM_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.projIcc_of_mem hT (Set.uIcc_of_le hT ▸ ht), bridgeProjCLM_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, restrictToIcc_apply, restrictToIcc_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma schilderRate_bridgeAreaOptimalPath_smul {D H A T c : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    schilderRate (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1.le)
      (continuous_scaledTwoSidedFbmCov D hH0) 0 T
      (restrictToIcc 0 T ((c • bridgeAreaOptimalPath D H A T : ScaledFbmRKHS D H) : ℝ → ℝ)
        (continuous_of_mem_scaledFbmRKHS hH0 (c • bridgeAreaOptimalPath D H A T))) =
      ENNReal.ofReal (c ^ 2 * bridgeAreaAction D H A T) := by
  let S := LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 T).toLinearMap
  have hmem : c • bridgeAreaOptimalPath D H A T ∈ S :=
    S.smul_mem c (S.add_mem
      (S.smul_mem _ (scaledFbmAreaKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 T
        ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩))
      (S.smul_mem _ (scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 T
        ⟨hT.le, le_rfl⟩)))
  rw [schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1.le 0 T hmem,
    fbmAction_smul, fbmAction_bridgeAreaOptimalPath hD hH0 hH1 A hT]

private lemma schilderRate_ge_bridgeAreaAction_of_proj {D H A T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 ≤ A) (hT : 0 < T)
    {y : C(Icc (0 : ℝ) T, ℝ)}
    (hy : A ≤ areaFunctionalCLM 0 T hT.le (bridgeProjCLM D H T hH0 hT.le y)) :
    ENNReal.ofReal (bridgeAreaAction D H A T) ≤
      schilderRate (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1.le)
        (continuous_scaledTwoSidedFbmCov D hH0) 0 T y := by
  refine schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1.le 0 T y
    (bridgeAreaAction D H A T) fun f hf ↦ ?_
  have hc_ne : scaledTwoSidedFbmCov D H T T ≠ 0 := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT]; positivity
  let α : ℝ := f T / scaledTwoSidedFbmCov D H T T
  let g : ScaledFbmRKHS D H := f - α • scaledFbmKer D H T
  have hgT : g T = 0 := by
    simp only [g, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      scaledFbmKer_apply, α, div_mul_cancel₀ _ hc_ne, sub_self]
  have hgf : fbmAction D H g ≤ fbmAction D H f := by
    have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖α • scaledFbmKer D H T‖ ^ 2 := by
      have horth : ⟪g, α • scaledFbmKer D H T⟫ = 0 := by
        rw [inner_smul_right, inner_scaledFbmKer, hgT, mul_zero]
      rw [show f = g + α • scaledFbmKer D H T by simp [g], norm_add_sq_real, horth]; ring
    rw [fbmAction_apply, fbmAction_apply, hpyth]; nlinarith [sq_nonneg ‖α • scaledFbmKer D H T‖]
  have hg_int : ∫ t in (0 : ℝ)..T, g t =
      areaFunctionalCLM 0 T hT.le (bridgeProjCLM D H T hH0 hT.le y) :=
    integral_eq_areaFunctionalCLM_of_agree hT.le fun t ↦ by
      rw [bridgeProjCLM_apply]
      simp only [g, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
        scaledFbmKer_apply, α, hf t, hf ⟨T, hT.le, le_rfl⟩]; ring
  exact (bridgeAreaAction_le_fbmAction hD hH0 hH1 hA hT hgT (hg_int.symm ▸ hy)).trans hgf

/-- **Small-Noise Schilder Tail Asymptotic for the Area under Fractional Brownian Bridge**:
for `0 < D`, `0 < H < 1`, `0 < A`, and `0 < T`, letting
`B t ω = X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω` be the
fractional
Brownian bridge pinned at `T`,
`ε * log P(∫_0^T √ε * B_t dt ≥ A) → -bridgeAreaAction D H A T` as `ε → 0⁺`. -/
theorem tendsto_fbmBridge_area_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H A T : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hT : 0 < T)
    {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    let B : ℝ → Ω → ℝ := fun t ω ↦
      X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real {ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω}))
      (𝓝[>] 0) (𝓝 (-bridgeAreaAction D H A T)) := by
  intro B
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  let S_star : ℝ := bridgeAreaAction D H A T
  have hS_pos : 0 < S_star := bridgeAreaAction_pos hD (by linarith) hH1 hA.ne' hT
  let L := areaFunctionalCLM 0 T hT.le
  let Ψ := bridgeProjCLM D H T hH0 hT.le
  refine tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1.le hX hX_cont hT
    (fun ε ↦ {ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω}) S_star hS_pos.le
    {y | A ≤ L (Ψ y)} (isClosed_Ici.preimage (L.continuous.comp Ψ.continuous))
    (Eventually.of_forall fun ε ω hω ↦ by
      change A ≤ L (Ψ (√ε • restrictToIcc 0 T (X · ω) (hX_cont ω)))
      rw [areaFunctionalCLM_bridgeProjCLM_scaled hH0 hT.le hX_cont]; exact hω)
    (fun y hy ↦ schilderRate_ge_bridgeAreaAction_of_proj hD hH0 hH1 hA.le hT hy)
    fun δ hδ ↦ ?_
  let c : ℝ := √(1 + δ / S_star)
  obtain ⟨hc_gt1, hc_sq⟩ := schilderScale_props hS_pos hδ
  let f₀ : ScaledFbmRKHS D H := c • bridgeAreaOptimalPath D H A T
  let y₀ : C(Icc (0 : ℝ) T, ℝ) := restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
  refine ⟨{y | A < L (Ψ y)}, isOpen_Ioi.preimage (L.continuous.comp Ψ.continuous),
    Eventually.of_forall fun ε ω (hω : A < L (Ψ _)) ↦ by
      rw [areaFunctionalCLM_bridgeProjCLM_scaled hH0 hT.le hX_cont] at hω; exact hω.le, y₀, ?_, ?_⟩
  · change A < L (Ψ y₀)
    rw [bridgeProjCLM_eq_self_of_apply_T hH0 hT.le
        (by simp [y₀, f₀, bridgeAreaOptimalPath_T hD hH0 hH1 A hT]),
      areaFunctionalCLM_restrictToIcc hT.le (continuous_of_mem_scaledFbmRKHS hH0 f₀)]
    have hf₀_int : ∫ t in (0 : ℝ)..T, f₀ t = c * A := by
      simp_rw [f₀, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul, bridgeAreaOptimalPath_area hD hH0 hH1 A hT]
    rw [hf₀_int]; nlinarith
  · rw [schilderRate_bridgeAreaOptimalPath_smul hD hH0 hH1 hT]
    exact le_of_eq (congrArg ENNReal.ofReal hc_sq)

private lemma tendsto_fbmExcursion_area_joint_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H A T η : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hT : 0 < T)
    (hη : η ∈ Ioo 0 (T / 2)) {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    let B : ℝ → Ω → ℝ := fun t ω ↦
      X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω
    let E_pos : Set Ω := {ω | ∀ t ∈ Icc η (T - η), 0 < B t ω}
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real
      ({ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω} ∩ E_pos)))
      (𝓝[>] 0) (𝓝 (-bridgeAreaAction D H A T)) := by
  intro B E_pos
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  let S_star : ℝ := bridgeAreaAction D H A T
  have hS_pos : 0 < S_star := bridgeAreaAction_pos hD (by linarith) hH1 hA.ne' hT
  let L := areaFunctionalCLM 0 T hT.le
  let Ψ := bridgeProjCLM D H T hH0 hT.le
  refine tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1.le hX hX_cont hT
    (fun ε ↦ {ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω} ∩ E_pos) S_star hS_pos.le
    {y | A ≤ L (Ψ y)} (isClosed_Ici.preimage (L.continuous.comp Ψ.continuous))
    (Eventually.of_forall fun ε ω hω ↦ by
      change A ≤ L (Ψ (√ε • restrictToIcc 0 T (X · ω) (hX_cont ω)))
      rw [areaFunctionalCLM_bridgeProjCLM_scaled hH0 hT.le hX_cont]; exact hω.1)
    (fun y hy ↦ schilderRate_ge_bridgeAreaAction_of_proj hD hH0 hH1 hA.le hT hy)
    fun δ hδ ↦ ?_
  let c : ℝ := √(1 + δ / S_star)
  obtain ⟨hc_gt1, hc_sq⟩ := schilderScale_props hS_pos hδ
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  let f₀ : ScaledFbmRKHS D H := c • bridgeAreaOptimalPath D H A T
  let y₀ : C(Icc (0 : ℝ) T, ℝ) := restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
  let K_η : Set (Icc (0 : ℝ) T) := Subtype.val ⁻¹' Icc η (T - η)
  have hK_compact : IsCompact K_η := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hK_compact.exists_isMinOn
    ⟨⟨T / 2, by linarith [hη.1], by linarith [hη.2]⟩, by linarith [hη.2], by linarith [hη.2]⟩
    y₀.continuous.continuousOn
  have hm₀_pos : 0 < y₀ t_min := by
    simp only [y₀, f₀, restrictToIcc_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc_pos (bridgeAreaOptimalPath_pos_on_Ioo hD hH0 hH1 hA hT
      ⟨lt_of_lt_of_le hη.1 ht_min_mem.1, lt_of_le_of_lt ht_min_mem.2 (by linarith [hη.1])⟩)
  let r : ℝ := min (y₀ t_min / 2) ((c - 1) * A / (2 * T))
  have hr_pos : 0 < r := lt_min (half_pos hm₀_pos)
    (div_pos (mul_pos (sub_pos.mpr hc_gt1) hA) (by positivity))
  refine ⟨Ψ ⁻¹' Metric.ball y₀ r, Metric.isOpen_ball.preimage Ψ.continuous, ?_, y₀, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) ω hω
    let Zω : C(Icc (0 : ℝ) T, ℝ) := Ψ (√ε • restrictToIcc 0 T (X · ω) (hX_cont ω))
    have hZ_ball : ‖Zω - y₀‖ < r := by simpa [Zω, Metric.mem_ball, dist_eq_norm] using hω
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω
      rw [← areaFunctionalCLM_bridgeProjCLM_scaled hH0 hT.le hX_cont ε ω]
      have hLy₀ : L y₀ = c * A := by
        rw [areaFunctionalCLM_restrictToIcc hT.le (continuous_of_mem_scaledFbmRKHS hH0 f₀)]
        simp_rw [f₀, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul, bridgeAreaOptimalPath_area hD hH0 hH1 A hT]
      have hL_diff : |L Zω - L y₀| < (c - 1) * A / 2 := by
        have hL_norm : ‖L‖ ≤ T - 0 := LinearMap.mkContinuous_norm_le _ (by linarith) _
        rw [← map_sub, ← Real.norm_eq_abs]
        calc ‖L (Zω - y₀)‖ ≤ ‖L‖ * ‖Zω - y₀‖ := L.le_opNorm _
          _ ≤ (T - 0) * ‖Zω - y₀‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
          _ < T * ((c - 1) * A / (2 * T)) := by
              rw [sub_zero]; exact mul_lt_mul_of_pos_left (hZ_ball.trans_le (min_le_right _ _)) hT
          _ = (c - 1) * A / 2 := by field_simp [hT.ne']
      change A ≤ L Zω; nlinarith [(abs_lt.mp hL_diff).1, hLy₀]
    · let t' : Icc (0 : ℝ) T := ⟨t, by linarith [hη.1, ht.1], by linarith [hη.1, ht.2]⟩
      have hmin_le : y₀ t_min ≤ y₀ t' := ht_min_le ht
      have hdiff : |Zω t' - y₀ t'| < y₀ t_min / 2 :=
        (show |Zω t' - y₀ t'| ≤ ‖Zω - y₀‖ by
          simpa [Real.norm_eq_abs] using (Zω - y₀).norm_coe_le_norm t').trans_lt
          (hZ_ball.trans_le (min_le_left _ _))
      have hZ_eq : Zω t' = √ε * B t ω := by
        dsimp only [Zω, Ψ, B]
        rw [bridgeProjCLM_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
          restrictToIcc_apply, restrictToIcc_apply, smul_eq_mul, smul_eq_mul]; ring
      exact pos_of_mul_pos_right (by rw [← hZ_eq]; linarith [(abs_lt.mp hdiff).1])
        (Real.sqrt_nonneg ε)
  · change Ψ y₀ ∈ Metric.ball y₀ r
    rw [bridgeProjCLM_eq_self_of_apply_T hH0 hT.le
      (by simp [y₀, f₀, bridgeAreaOptimalPath_T hD hH0 hH1 A hT])]
    exact Metric.mem_ball_self hr_pos
  · rw [schilderRate_bridgeAreaOptimalPath_smul hD hH0 hH1 hT]
    exact le_of_eq (congrArg ENNReal.ofReal hc_sq)

/-- **Small-Noise Schilder Tail Asymptotic for the Area under Fractional Brownian Excursion**:
for `0 < D`, `0 < H < 1`, `0 < A`, `0 < T`, and any interior positivity margin `η ∈ (0, T / 2)`,
conditioning the fractional Brownian bridge `B` on staying strictly positive over `[η, T - η]`
yields the exact same exponential tail rate `-bridgeAreaAction D H A T` as the unconditioned
fractional Brownian bridge. -/
theorem tendsto_fbmExcursion_area_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H A T η : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hT : 0 < T)
    (hη : η ∈ Ioo 0 (T / 2)) {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    let B : ℝ → Ω → ℝ := fun t ω ↦
      X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω
    let E_pos : Set Ω := {ω | ∀ t ∈ Icc η (T - η), 0 < B t ω}
    0 < P.real E_pos ∧
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real
      ({ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω} ∩ E_pos) / P.real E_pos))
      (𝓝[>] 0) (𝓝 (-bridgeAreaAction D H A T)) := by
  intro B E_pos
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hjoint := tendsto_fbmExcursion_area_joint_tail hD hH0 hH1 hA hT hη hX hX_cont
  have hneg : -bridgeAreaAction D H A T < 0 :=
    neg_lt_zero.mpr (bridgeAreaAction_pos hD (by linarith) hH1 hA.ne' hT)
  have hE_pos : 0 < P.real E_pos := by
    obtain ⟨ε₀, hlt⟩ := (hjoint.eventually (Iio_mem_nhds hneg)).exists
    have hne0 : P.real ({ω | A ≤ ∫ t in (0 : ℝ)..T, √ε₀ * B t ω} ∩ E_pos) ≠ 0 := fun h0 ↦ by
      rw [h0, Real.log_zero, mul_zero] at hlt; exact lt_irrefl (0 : ℝ) hlt
    exact (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne0)).trans_le
      (measureReal_mono inter_subset_right (measure_ne_top P E_pos))
  refine ⟨hE_pos, ?_⟩
  have hden_lim : Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real E_pos)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real E_pos)) (𝓝[>] 0)
        (𝓝 (0 * Real.log (P.real E_pos))) :=
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const _
    rwa [zero_mul] at h1
  have hdiff := hjoint.sub hden_lim
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [hjoint.eventually (Iio_mem_nhds hneg)] with ε hlt
  have hnum_ne : P.real ({ω | A ≤ ∫ t in (0 : ℝ)..T, √ε * B t ω} ∩ E_pos) ≠ 0 := fun h0 ↦ by
    rw [h0, Real.log_zero, mul_zero] at hlt; exact lt_irrefl (0 : ℝ) hlt
  rw [Real.log_div hnum_ne hE_pos.ne', mul_sub]

end BridgeAndExcursionArea

end Papers.arxiv_2204_01112
