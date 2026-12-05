module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ParticularSolutionSmoothness

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Inhomogeneous Ultrahyperbolic PDE Solvability for the Particular Solution

Formalizes $(\Delta_t - \Delta_x + m^2) u^f = f$ (`\label{eqn}`,
`ultrahyperbolicOp_particularSolution`) for $f \in \mathcal{S}(\mathbb{R}^{d+n})$ from
Sections 2–3 of M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic
equation* (`arXiv:2210.17413`).

## Main declarations

- `ultrahyperbolicOp_particularNear`, `ultrahyperbolicOp_particularSolution`:
  $(\Delta_t - \Delta_x + m^2) u^f = f$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 172–192 and 439–457.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section ParticularSolutionInhomogeneousPDE

private instance instIsFiniteMeasureUnitSphereMeasurePDE2 (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by
  rw [unitSphereMeasure_def]; infer_instance

private lemma integrableOn_inv_snd_mul_schwartz {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : 𝓢(E' × ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F q) {q : E' × ℝ | ε < |q.2|} := by
  have hmeas : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  refine (schwartz_integrable_prod F).integrableOn.bdd_mul (c := ε⁻¹)
    (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hmeas] with q hq
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact inv_anti₀ hε hq.le

private lemma pvIntegral_add {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F₁ F₂ : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral (F₁ + F₂) = pvIntegral F₁ + pvIntegral F₂ := by
  have htrunc : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      pvTruncated (F₁ + F₂) ε = pvTruncated F₁ ε + pvTruncated F₂ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [pvTruncated_def]
    rw [← integral_add (integrableOn_inv_snd_mul_schwartz F₁ hε)
      (integrableOn_inv_snd_mul_schwartz F₂ hε)]
    refine setIntegral_congr_fun
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
      fun q _ ↦ by simp [mul_add]
  exact tendsto_nhds_unique (tendsto_pvTruncated (F₁ + F₂))
    (((tendsto_pvTruncated F₁).add (tendsto_pvTruncated F₂)).congr'
      (htrunc.mono fun _ ↦ Eq.symm))

private lemma pvIntegral_sub {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F₁ F₂ : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral (F₁ - F₂) = pvIntegral F₁ - pvIntegral F₂ := by
  have htrunc : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      pvTruncated (F₁ - F₂) ε = pvTruncated F₁ ε - pvTruncated F₂ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [pvTruncated_def]
    rw [← integral_sub (integrableOn_inv_snd_mul_schwartz F₁ hε)
      (integrableOn_inv_snd_mul_schwartz F₂ hε)]
    refine setIntegral_congr_fun
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
      fun q _ ↦ by simp [mul_sub]
  exact tendsto_nhds_unique (tendsto_pvTruncated (F₁ - F₂))
    (((tendsto_pvTruncated F₁).sub (tendsto_pvTruncated F₂)).congr'
      (htrunc.mono fun _ ↦ Eq.symm))

private lemma pvIntegral_smul {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (c : ℂ) (F : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral (c • F) = c • pvIntegral F := by
  have htrunc : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      pvTruncated (c • F) ε = c • pvTruncated F ε := by
    filter_upwards with ε
    simp only [pvTruncated_def]
    rw [← integral_smul]
    refine setIntegral_congr_fun
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
      fun q _ ↦ by simp [smul_eq_mul]; ring
  exact tendsto_nhds_unique (tendsto_pvTruncated (c • F))
    (((tendsto_pvTruncated F).const_smul c).congr' (htrunc.mono fun _ ↦ Eq.symm))

private lemma pvIntegral_sum_finset {E' ι : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (s : Finset ι) (F : ι → 𝓢(E' × ℝ, ℂ)) :
    pvIntegral ((∑ i ∈ s, F i : 𝓢(E' × ℝ, ℂ))) = ∑ i ∈ s, pvIntegral (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : pvIntegral ((0 : 𝓢(E' × ℝ, ℂ))) = 0 := by
        have h := pvIntegral_smul (0 : ℂ) (0 : 𝓢(E' × ℝ, ℂ))
        simpa using h
      exact h0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pvIntegral_add, ih]

private lemma one_sub_radialBridge_sq_mul_nearFactor (y : ℝ) :
    (1 - (radialBridge y) ^ 2) * nearFactor y = y * nearBump (1 - y) := by
  by_cases hy : |y| < 1 / 8
  · have hrb : radialBridge y = 1 - y := radialBridge_eq_one_sub_of_abs_le (by linarith)
    have hy1 : y < 1 := by linarith [(abs_lt.mp hy).2]
    have hnf : nearFactor y = nearBump (1 - y) / (2 - y) := nearFactor_eq_of_lt_one hy1
    have hne2 : 2 - y ≠ 0 := by linarith
    rw [hrb, hnf]
    field_simp [hne2]
    ring
  · push Not at hy
    have hnf0 : nearFactor y = 0 := nearFactor_eq_zero_of_abs_ge hy
    have hb0 : nearBump (1 - y) = 0 := nearBump.zero_of_le_dist (by
      rw [Real.dist_eq, show 1 - y - 1 = -y by ring, abs_neg]; exact hy)
    rw [hnf0, hb0]; ring

private lemma hasTemperateGrowth_nearBump_one_sub :
    (fun y : ℝ ↦ nearBump (1 - y)).HasTemperateGrowth := by
  have hc : HasCompactSupport (fun y : ℝ ↦ nearBump (1 - y)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -1 / 8) (b := 1 / 8)) fun y hy ↦ ?_
    by_contra hnot
    have habs : 1 / 8 ≤ |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlo | hhi <;> rw [le_abs] <;> [right; left] <;> linarith
    exact hy (nearBump.zero_of_le_dist (by
      rw [Real.dist_eq, show 1 - y - 1 = -y by ring, abs_neg]; exact habs))
  have hd : ContDiff ℝ ∞ (fun y : ℝ ↦ nearBump (1 - y)) :=
    nearBump.contDiff.comp (contDiff_const.sub contDiff_id)
  exact (hc.toSchwartzMap hd).hasTemperateGrowth

private noncomputable def nearOpMult {d n : ℕ} (m : ℝ) (w : SpaceVec d × ℝ) : ℂ :=
  (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
    ((nearBump (1 - w.2) : ℝ) : ℂ) * ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ)

private lemma hasTemperateGrowth_nearOpMult {d n : ℕ} {m : ℝ} (hm : 0 < m) :
    (nearOpMult (d := d) (n := n) m).HasTemperateGrowth := by
  have hpow : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hm1 : (fun w : SpaceVec d × ℝ ↦
      (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))).HasTemperateGrowth := by
    have heq : (fun w : SpaceVec d × ℝ ↦
        (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))) =
        fun w : SpaceVec d × ℝ ↦
          (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ)) := by ext w; rw [hpow]
    rw [heq]
    have hbase : (fun ξ : SpaceVec d ↦
        (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ))).HasTemperateGrowth := by
      have heq' : (fun ξ : SpaceVec d ↦
          (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ))) =
          fun ξ : SpaceVec d ↦
            (((m ^ 2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
              (((1 + ‖m⁻¹ • ξ‖ ^ 2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
        ext ξ
        have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
        have hmul : ‖ξ‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + ‖m⁻¹ • ξ‖ ^ 2) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), mul_pow, inv_pow]
          field_simp [hm.ne']; ring
        rw [← Complex.ofReal_cpow hpos.le, hmul, Real.mul_rpow (sq_nonneg m) (by positivity),
          Complex.ofReal_mul]
      rw [heq']
      exact (Function.HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (SpaceVec d) ((n : ℝ) / 2)).comp
            (m⁻¹ • ContinuousLinearMap.id ℝ (SpaceVec d)).hasTemperateGrowth))
    exact hbase.comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).hasTemperateGrowth
  have hm2 : (fun w : SpaceVec d × ℝ ↦ ((nearBump (1 - w.2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hasTemperateGrowth_nearBump_one_sub.comp
        (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth)
  have hrb : radialBridge.HasTemperateGrowth := by
    have hb : (bridgeBump : ℝ → ℝ).HasTemperateGrowth :=
      (bridgeBump.hasCompactSupport.toSchwartzMap bridgeBump.contDiff).hasTemperateGrowth
    have hb1 : (fun y : ℝ ↦ bridgeBump (1 - y)).HasTemperateGrowth :=
      hb.comp (Function.HasTemperateGrowth.const 1 |>.sub Function.HasTemperateGrowth.id')
    rw [funext radialBridge_def]; fun_prop
  have hm3 : (fun w : SpaceVec d × ℝ ↦
      ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((hrb.pow (n - 1)).comp (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth)
  exact (hm1.mul hm2).mul hm3

private noncomputable def nearOpSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) :
    𝓢(SpaceVec d × ℝ, ℂ) :=
  let g : SpaceVec d × ℝ → SpacetimeVec d n :=
    fun w ↦ (w.1, (radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n))
  have hg_eq : g =
      (fun w : SpaceVec d × ℝ ↦ ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n) w.1) +
      (fun w : SpaceVec d × ℝ ↦
        ((ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (σ : TimeVec n)))
          (radialBridge w.2 * energyFactor m w.1)) := by
    ext w <;> simp [g]
  have hrb : radialBridge.HasTemperateGrowth := by
    have hb : (bridgeBump : ℝ → ℝ).HasTemperateGrowth :=
      (bridgeBump.hasCompactSupport.toSchwartzMap bridgeBump.contDiff).hasTemperateGrowth
    have hb1 : (fun y : ℝ ↦ bridgeBump (1 - y)).HasTemperateGrowth :=
      hb.comp (Function.HasTemperateGrowth.const 1 |>.sub Function.HasTemperateGrowth.id')
    rw [funext radialBridge_def]; fun_prop
  have hen : (energyFactor (d := d) m).HasTemperateGrowth := by
    have heq : energyFactor (d := d) m =
        fun ξ : SpaceVec d ↦ m * (1 + ‖m⁻¹ • ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      ext ξ
      have hmul : ‖ξ‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + ‖m⁻¹ • ξ‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), mul_pow, inv_pow]
        field_simp [hm.ne']; ring
      rw [energyFactor_def, hmul, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le,
        Real.sqrt_eq_rpow]
    rw [heq]
    exact (Function.HasTemperateGrowth.const m).mul
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (SpaceVec d) (1 / 2)).comp
        (m⁻¹ • ContinuousLinearMap.id ℝ (SpaceVec d)).hasTemperateGrowth)
  have hg_tg : g.HasTemperateGrowth := by
    rw [hg_eq]
    have h1 := (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).hasTemperateGrowth
    have h2 := (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth
    exact ((ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth.comp h1).add
      ((((ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (σ : TimeVec n))).hasTemperateGrowth).comp
        ((hrb.comp h2).mul (hen.comp h1)))
  have hg_up : ∃ (k : ℕ) (C : ℝ), ∀ w : SpaceVec d × ℝ, ‖w‖ ≤ C * (1 + ‖g w‖) ^ k := by
    refine ⟨1, 1 + m⁻¹, fun w ↦ ?_⟩
    rw [pow_one, Prod.norm_def, max_le_iff]
    have h1 : ‖w.1‖ ≤ ‖g w‖ := le_max_left _ _
    have hm_le : m ≤ energyFactor m w.1 :=
      Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖w.1‖])
    have hrb_le : |radialBridge w.2| ≤ m⁻¹ * ‖g w‖ := by
      have hstep : m * |radialBridge w.2| ≤ ‖g w‖ := by
        calc m * |radialBridge w.2| ≤ energyFactor m w.1 * |radialBridge w.2| := by gcongr
          _ = ‖(radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_comm, norm_eq_of_mem_sphere, mul_one,
                abs_of_pos (energyFactor_pos hm w.1)]
          _ ≤ ‖g w‖ := le_max_right _ _
      rw [inv_mul_eq_div, le_div_iff₀' hm]; exact hstep
    have habs_y : |w.2| ≤ 1 / 2 + |radialBridge w.2| := by
      by_cases hy : |w.2| ≤ 1 / 2
      · linarith [abs_nonneg (radialBridge w.2)]
      · push Not at hy
        have hb0 : bridgeBump (1 - w.2) = 0 := bridgeBump.zero_of_le_dist (by
          rw [Real.dist_eq, show 1 - w.2 - 1 = -w.2 by ring, abs_neg]; exact hy.le)
        simp [radialBridge_def, hb0]
    have h2 : ‖w.2‖ ≤ 1 / 2 + m⁻¹ * ‖g w‖ := by
      rw [Real.norm_eq_abs]; linarith
    exact ⟨by nlinarith [norm_nonneg (g w), inv_pos.mpr hm],
      by nlinarith [norm_nonneg (g w), inv_pos.mpr hm]⟩
  have hphase_tg : (fun w : SpaceVec d × ℝ ↦
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ))).HasTemperateGrowth :=
    hasTemperateGrowth_cexp_I.comp (hasTemperateGrowth_nearPhaseForm_apply hm σ p)
  have hmult_tg : (fun w : SpaceVec d × ℝ ↦
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        nearOpMult (d := d) (n := n) m w).HasTemperateGrowth :=
    hphase_tg.mul (hasTemperateGrowth_nearOpMult (d := d) (n := n) hm)
  SchwartzMap.smulLeftCLM ℂ
    (fun w : SpaceVec d × ℝ ↦
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        nearOpMult (d := d) (n := n) m w)
    ((paperFourierTransformSchwartz f).compCLM ℂ hg_tg hg_up)

private lemma nearOpSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1)
    (w : SpaceVec d × ℝ) :
    nearOpSchwartz hm f p σ w =
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
        paperFourierTransform f (w.1, (radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n)) *
        ((nearBump (1 - w.2) : ℝ) : ℂ) * ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ) := by
  have hphase_tg : (fun w : SpaceVec d × ℝ ↦
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ))).HasTemperateGrowth :=
    hasTemperateGrowth_cexp_I.comp (hasTemperateGrowth_nearPhaseForm_apply hm σ p)
  have hmult_tg : (fun w : SpaceVec d × ℝ ↦
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        nearOpMult (d := d) (n := n) m w).HasTemperateGrowth :=
    hphase_tg.mul (hasTemperateGrowth_nearOpMult (d := d) (n := n) hm)
  unfold nearOpSchwartz
  rw [SchwartzMap.smulLeftCLM_apply hmult_tg, SchwartzMap.compCLM_apply]
  dsimp only [Pi.smul_apply, Function.comp_apply, nearOpMult]
  rw [paperFourierTransformSchwartz_apply, smul_eq_mul]; ring

private lemma nearOpSchwartz_eq_ultrahyperbolic_sum {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) :
    SchwartzMap.smulLeftCLM ℂ (fun q : SpaceVec d × ℝ ↦ (q.2 : ℂ)) (nearOpSchwartz hm f p σ) =
      let bt := stdOrthonormalBasis ℝ (TimeVec n)
      let bx := stdOrthonormalBasis ℝ (SpaceVec d)
      (∑ i, nearKernelDerivSchwartz hm f σ 2 p ![(0, bt i), (0, bt i)]) -
      (∑ j, nearKernelDerivSchwartz hm f σ 2 p ![(bx j, 0), (bx j, 0)]) +
      (((m ^ 2 : ℝ) : ℂ) • nearKernelDerivSchwartz hm f σ 0 p Fin.elim0) := by
  ext q
  have htg : (fun q : SpaceVec d × ℝ ↦ (q.2 : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth
  rw [SchwartzMap.smulLeftCLM_apply htg]
  simp only [smul_eq_mul, add_apply, sub_apply, sum_apply, smul_apply]
  let bt := stdOrthonormalBasis ℝ (TimeVec n)
  let bx := stdOrthonormalBasis ℝ (SpaceVec d)
  have hplane :
      (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ))) =
      fun y : SpacetimeVec d n ↦
        Complex.exp (Complex.I *
          ((⟪y.1, q.1⟫_ℝ -
            ⟪y.2, (radialBridge q.2 * energyFactor m q.1) • (σ : TimeVec n)⟫_ℝ : ℝ) : ℂ)) := by
    ext y; rw [nearPhaseForm_apply]; simp only [inner_smul_right, mul_comm, mul_assoc]
  have hcd_exp_inf : ContDiff ℝ ∞
      (fun y : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (nearPhaseForm m σ q).contDiff))
  have hcd_exp : ContDiff ℝ 2
      (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ))) :=
    hcd_exp_inf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hterm : ∀ (k : ℕ) (v : Fin k → SpacetimeVec d n),
      nearKernelDerivSchwartz hm f σ k p v q =
        iteratedFDeriv ℝ k
          (fun y : SpacetimeVec d n ↦
            Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ))) p v *
          nearCoeffSchwartz hm f σ q := by
    intro k v
    rw [← iteratedFDeriv_nearKernelSchwartz hm]
    have hfun : (fun z : SpacetimeVec d n ↦ nearKernelSchwartz hm f z σ q) =
        fun z ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q z : ℝ) : ℂ)) *
          nearCoeffSchwartz hm f σ q := by
      ext z; exact nearKernelSchwartz_apply hm f z σ q
    rw [hfun]
    have hsmul : (fun z : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((nearPhaseForm m σ q z : ℝ) : ℂ)) *
          nearCoeffSchwartz hm f σ q) =
        fun z ↦ nearCoeffSchwartz hm f σ q •
          Complex.exp (Complex.I * ((nearPhaseForm m σ q z : ℝ) : ℂ)) := by
      ext z; simp [smul_eq_mul, mul_comm]
    rw [hsmul, iteratedFDeriv_const_smul_apply' (hcd_exp_inf.of_le (by simp)).contDiffAt,
      smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hop := ultrahyperbolicOp_eq_sum_iteratedFDeriv m hcd_exp p
  have hop_val : ultrahyperbolicOp m
      (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ))) p *
      nearCoeffSchwartz hm f σ q =
      (∑ i, iteratedFDeriv ℝ 2
        (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ)))
        p ![(0, bt i), (0, bt i)]) * nearCoeffSchwartz hm f σ q -
      (∑ j, iteratedFDeriv ℝ 2
        (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ)))
        p ![(bx j, 0), (bx j, 0)]) * nearCoeffSchwartz hm f σ q +
      ((m ^ 2 : ℝ) : ℂ) *
        (iteratedFDeriv ℝ 0
          (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ)))
          p Fin.elim0 * nearCoeffSchwartz hm f σ q) := by
    rw [hop]; dsimp [bt, bx]; ring
  rw [← hop_val, hplane, ultrahyperbolicOp_cexp_planeWave, nearOpSchwartz_apply hm]
  rw [nearCoeffSchwartz_apply hm]
  have heig : ‖q.1‖ ^ 2 + m ^ 2 -
      ‖(radialBridge q.2 * energyFactor m q.1) • (σ : TimeVec n)‖ ^ 2 =
      (‖q.1‖ ^ 2 + m ^ 2) * (1 - (radialBridge q.2) ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_eq_of_mem_sphere, mul_one, mul_pow, sq_abs,
      sq_abs]
    rw [energyFactor_def, Real.sq_sqrt (by positivity)]; ring
  have hcpow : (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ)) *
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) =
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) := by
    have hne : (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    conv_rhs => rw [show (n : ℂ) / 2 = (((n : ℂ) / 2) - 1) + 1 by ring,
      Complex.cpow_add _ _ hne, Complex.cpow_one]
    ring
  have hbridge_c : ((1 - (radialBridge q.2) ^ 2 : ℝ) : ℂ) * ((nearFactor q.2 : ℝ) : ℂ) =
      ((q.2 : ℂ)) * ((nearBump (1 - q.2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_sub_radialBridge_sq_mul_nearFactor, Complex.ofReal_mul]
  have hinner : ⟪p.2, (radialBridge q.2 * energyFactor m q.1) • (σ : TimeVec n)⟫_ℝ =
      ⟪p.2, (σ : TimeVec n)⟫_ℝ * radialBridge q.2 * energyFactor m q.1 := by
    rw [inner_smul_right]; ring
  rw [nearPhaseForm_apply, heig, hinner, Complex.ofReal_mul, energyFactor_def]
  trans Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, (σ : TimeVec n)⟫_ℝ *
      radialBridge q.2 * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
    ((((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ)) *
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) *
    paperFourierTransform f (q.1, (radialBridge q.2 * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) •
      (σ : TimeVec n)) *
    (((1 - (radialBridge q.2) ^ 2 : ℝ) : ℂ) * ((nearFactor q.2 : ℝ) : ℂ)) *
    ((radialBridge q.2 ^ (n - 1) : ℝ) : ℂ)
  · rw [hcpow, hbridge_c]; ring
  · ring

private lemma ultrahyperbolicOp_particularNear_eq_sphere_integral {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m (particularNear hm f) p =
      ∫ σ : sphere (0 : TimeVec n) 1,
        (∫ q : SpaceVec d × ℝ, nearOpSchwartz hm f p σ q) ∂(unitSphereMeasure n) := by
  have hcd := (contDiff_particularNear hm f).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  rw [ultrahyperbolicOp_eq_sum_iteratedFDeriv m hcd p]
  simp_rw [iteratedFDeriv_particularNear hm f]
  let bt := stdOrthonormalBasis ℝ (TimeVec n)
  let bx := stdOrthonormalBasis ℝ (SpaceVec d)
  have hint_t : ∀ i, Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦
        pvIntegral (nearKernelDerivSchwartz hm f σ 2 p ![(0, bt i), (0, bt i)]))
      (unitSphereMeasure n) := fun i ↦
    (continuous_pvIntegral_nearKernelDeriv hm f 2 p
      ![(0, bt i), (0, bt i)]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_x : ∀ j, Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦
        pvIntegral (nearKernelDerivSchwartz hm f σ 2 p ![(bx j, 0), (bx j, 0)]))
      (unitSphereMeasure n) := fun j ↦
    (continuous_pvIntegral_nearKernelDeriv hm f 2 p
      ![(bx j, 0), (bx j, 0)]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_0 : Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦
        pvIntegral (nearKernelDerivSchwartz hm f σ 0 p Fin.elim0))
      (unitSphereMeasure n) :=
    (continuous_pvIntegral_nearKernelDeriv hm f 0 p Fin.elim0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_tx : Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦
        (∑ i, pvIntegral (nearKernelDerivSchwartz hm f σ 2 p ![(0, bt i), (0, bt i)])) -
        (∑ j, pvIntegral (nearKernelDerivSchwartz hm f σ 2 p ![(bx j, 0), (bx j, 0)])))
      (unitSphereMeasure n) :=
    (integrable_finsetSum _ fun i _ ↦ hint_t i).sub
      (integrable_finsetSum _ fun j _ ↦ hint_x j)
  have h0_eq : particularNear hm f p =
      ∫ σ : sphere (0 : TimeVec n) 1,
        pvIntegral (nearKernelDerivSchwartz hm f σ 0 p Fin.elim0) ∂(unitSphereMeasure n) := by
    simpa only [iteratedFDeriv_zero_apply] using iteratedFDeriv_particularNear hm f 0 p Fin.elim0
  rw [h0_eq, ← integral_finset_sum_sphere _ _ fun i _ ↦ hint_t i,
    ← integral_finset_sum_sphere _ _ fun j _ ↦ hint_x j,
    ← integral_const_mul,
    ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint_t i)
      (integrable_finsetSum _ fun j _ ↦ hint_x j),
    ← integral_add hint_tx (hint_0.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  have htg : (fun q : SpaceVec d × ℝ ↦ (q.2 : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth
  rw [← pvIntegral_sum_finset, ← pvIntegral_sum_finset, ← smul_eq_mul, ← pvIntegral_smul,
    ← pvIntegral_sub, ← pvIntegral_add, ← nearOpSchwartz_eq_ultrahyperbolic_sum hm,
    SchwartzMap.smulLeftCLM_apply htg]
  simp only [smul_eq_mul]
  exact pvIntegral_snd_mul_schwartz (nearOpSchwartz hm f p σ)

private noncomputable def nearOpBoxIntegrand {d n : ℕ} (m : ℝ)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (q : SpacetimeVec d n) : ℂ :=
  Complex.exp
      (Complex.I *
        ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
    (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
    paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) *
    ((nearBump ‖q.2‖ : ℝ) : ℂ)

private lemma norm_nearOpBoxIntegrand_le {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : SpacetimeVec d n,
      ‖nearOpBoxIntegrand m f p q‖ ≤ C * (1 + ‖q‖) ^ (-(k : ℝ)) := by
  have hsf := schwartzFunctional_nonneg 0 (n + 2 + k) (paperFourierTransformSchwartz f)
  let C : ℝ := ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2)) *
    ((1 + m⁻¹) ^ (n + 2 + k) * schwartzFunctional 0 (n + 2 + k) (paperFourierTransformSchwartz f))
  refine ⟨C, by positivity, fun q ↦ ?_⟩
  dsimp only [nearOpBoxIntegrand]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hexp : (Complex.I *
      ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)).re = 0 := by simp
  rw [hexp, Real.exp_zero, one_mul]
  have hb : |nearBump ‖q.2‖| ≤ 1 := by
    rw [abs_of_nonneg nearBump.nonneg]; exact nearBump.le_one
  have hpos : 0 < ‖q.1‖ ^ 2 + m ^ 2 := by positivity
  have hcpow : ‖(((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))‖ ≤
      (1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q.1‖) ^ (n + 2) := by
    have hpow : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hpow, ← Complex.ofReal_cpow hpos.le, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hbase : ‖q.1‖ ^ 2 + m ^ 2 ≤ ((1 + |m|) * (1 + ‖q.1‖)) ^ 2 := by
      nlinarith [norm_nonneg q.1, abs_nonneg m, sq_abs m]
    have hpow_le : (‖q.1‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2) ≤ ((1 + |m|) * (1 + ‖q.1‖)) ^ n := by
      calc (‖q.1‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2)
          ≤ (((1 + |m|) * (1 + ‖q.1‖)) ^ 2) ^ ((n : ℝ) / 2) :=
            Real.rpow_le_rpow hpos.le hbase (by positivity)
        _ = ((1 + |m|) * (1 + ‖q.1‖)) ^ ((2 : ℝ) * ((n : ℝ) / 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            simp only [Nat.cast_ofNat]
        _ = ((1 + |m|) * (1 + ‖q.1‖)) ^ n := by
            have : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
            rw [this, Real.rpow_natCast]
    have h1 : (1 + |m|) ^ n ≤ (1 + |m|) ^ (n + 2) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg m]) (by omega)
    have h2 : (1 + ‖q.1‖) ^ n ≤ (1 + ‖q.1‖) ^ (n + 2) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg q.1]) (by omega)
    have h3 : (1 : ℝ) ≤ (1 + m⁻¹) ^ 2 := one_le_pow₀ (by linarith [inv_pos.mpr hm])
    calc (‖q.1‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2)
        ≤ (1 + |m|) ^ n * (1 + ‖q.1‖) ^ n := by rwa [mul_pow] at hpow_le
      _ ≤ (1 + |m|) ^ (n + 2) * (1 + ‖q.1‖) ^ (n + 2) := by gcongr
      _ ≤ (1 + m⁻¹) ^ 2 * ((1 + |m|) ^ (n + 2) * (1 + ‖q.1‖) ^ (n + 2)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = (1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q.1‖) ^ (n + 2) := by ring
  have hf := norm_fourier_rescaled_le hm f (n + 2 + k) q.1 q.2
  have h1q : 1 + ‖q.1‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_left _ _
  have hcpow' : ‖(((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))‖ ≤
      (1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2) :=
    hcpow.trans (by gcongr)
  have hpow_q : (1 + ‖q‖) ^ (n + 2) * (1 + ‖q‖) ^ (-((n + 2 + k : ℕ) : ℝ)) =
      (1 + ‖q‖) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    congr 1; push_cast; ring
  calc ‖(((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))‖ *
        ‖paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)‖ *
        |nearBump ‖q.2‖|
      ≤ ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2)) *
          ((1 + m⁻¹) ^ (n + 2 + k) *
            schwartzFunctional 0 (n + 2 + k) (paperFourierTransformSchwartz f) *
            (1 + ‖q‖) ^ (-((n + 2 + k : ℕ) : ℝ))) * 1 := by
        gcongr
    _ = C * ((1 + ‖q‖) ^ (n + 2) * (1 + ‖q‖) ^ (-((n + 2 + k : ℕ) : ℝ))) := by
        dsimp only [C]; ring
    _ = C * (1 + ‖q‖) ^ (-(k : ℝ)) := by rw [hpow_q]

private lemma continuous_nearOpBoxIntegrand {d n : ℕ} {m : ℝ} (_hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Continuous (nearOpBoxIntegrand m f p) := by
  have hsqrt : Continuous (fun q : SpacetimeVec d n ↦ Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) :=
    ((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).sqrt
  have hcpow : Continuous (fun q : SpacetimeVec d n ↦
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))) := by
    have heq : (fun q : SpacetimeVec d n ↦
        (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))) =
        fun q : SpacetimeVec d n ↦
          (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      ext q
      have hpow : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hpow, ← Complex.ofReal_cpow (by positivity)]
    rw [heq]; fun_prop
  have hf : Continuous (fun q : SpacetimeVec d n ↦
      paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)) := by
    have heq : (fun q : SpacetimeVec d n ↦
        paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)) =
        fun q : SpacetimeVec d n ↦
          paperFourierTransformSchwartz f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) := by
      ext q; exact (paperFourierTransformSchwartz_apply f _).symm
    rw [heq]
    exact (paperFourierTransformSchwartz f).continuous.comp
      (continuous_fst.prodMk (hsqrt.smul continuous_snd))
  have hb : Continuous (fun q : SpacetimeVec d n ↦ ((nearBump ‖q.2‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (nearBump.continuous.comp (continuous_norm.comp continuous_snd))
  unfold nearOpBoxIntegrand
  fun_prop

private lemma integrable_nearOpBoxIntegrand {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Integrable (nearOpBoxIntegrand m f p) volume := by
  set p₀ := Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2
  obtain ⟨C, _, hC⟩ := norm_nearOpBoxIntegrand_le hm f p p₀
  exact ((integrable_spacetime_weight_ps d n).const_mul C).mono'
    (continuous_nearOpBoxIntegrand hm f p).aestronglyMeasurable (ae_of_all _ hC)

/-- Action of the ultrahyperbolic operator $(\Delta_t - \Delta_x + m^2)$ on the near-shell
principal-value part $u^f_{\mathrm{near}}$. -/
theorem ultrahyperbolicOp_particularNear {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m (particularNear hm f) p =
      ∫ q : SpacetimeVec d n,
        Complex.exp
            (Complex.I *
              ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
          (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
          paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) *
          ((nearBump ‖q.2‖ : ℝ) : ℂ) := by
  have h1 : Nontrivial (TimeVec n) :=
    Module.nontrivial_of_finrank_pos (by simp; omega : 0 < Module.finrank ℝ (TimeVec n))
  rw [ultrahyperbolicOp_particularNear_eq_sphere_integral hm f p]
  let Ψ_y : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ → ℂ := fun q ↦
    nearOpSchwartz hm f p q.1.2 (q.1.1, q.2)
  let Φ : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ → ℂ := fun q ↦
    if 0 < q.2 then
      ((q.2 ^ (n - 1) : ℝ) : ℂ) *
        nearOpBoxIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))
    else 0
  have hrel : ∀ (w : SpaceVec d × sphere (0 : TimeVec n) 1) (ρ : ℝ),
      Φ (w, ρ) = Ψ_y (w, 1 - ρ) := by
    intro w ρ
    dsimp only [Φ, Ψ_y]
    by_cases hρ_near : |1 - ρ| < 1 / 8
    · have hρ_pos : 0 < ρ := by linarith [(abs_lt.mp hρ_near).2]
      have hrb : radialBridge (1 - ρ) = ρ := by
        simpa [sub_sub_cancel] using radialBridge_eq_one_sub_of_abs_le (y := 1 - ρ) (by linarith)
      have hnorm : ‖ρ • (w.2 : TimeVec n)‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_eq_of_mem_sphere, mul_one]
      simp only [hρ_pos, ↓reduceIte]
      rw [nearOpSchwartz_apply hm, nearPhaseForm_apply, hrb]
      rw [energyFactor_def]
      dsimp only [nearOpBoxIntegrand]
      rw [sub_sub_cancel, hnorm, inner_smul_right, smul_smul, mul_comm ρ]
      push_cast; ring
    · push Not at hρ_near
      have hb0 : nearBump (1 - (1 - ρ)) = 0 := nearBump.zero_of_le_dist (by
        rw [Real.dist_eq, show 1 - (1 - ρ) - 1 = -(1 - ρ) by ring, abs_neg]; exact hρ_near)
      rw [nearOpSchwartz_apply hm, hb0]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul]
      by_cases hρ_pos : 0 < ρ
      · have hnorm : ‖ρ • (w.2 : TimeVec n)‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_eq_of_mem_sphere, mul_one]
        have hb0' : nearBump ρ = 0 := nearBump.zero_of_le_dist (by
          rw [Real.dist_eq, abs_sub_comm]; exact hρ_near)
        simp [hρ_pos, nearOpBoxIntegrand, hnorm, hb0']
      · simp [hρ_pos]
  have hΦ_meas : AEStronglyMeasurable Φ
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    have heq : Φ =
        ({q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ | 0 < q.2}).indicator
          (fun q ↦ ((q.2 ^ (n - 1) : ℝ) : ℂ) *
            nearOpBoxIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))) := by
      ext q; by_cases hq : 0 < q.2 <;> simp [Φ, hq]
    rw [heq]
    have hbox_cont : Continuous (nearOpBoxIntegrand m f p) := continuous_nearOpBoxIntegrand hm f p
    have hcont : Continuous (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦
        ((q.2 ^ (n - 1) : ℝ) : ℂ) *
          nearOpBoxIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))) :=
      (Complex.continuous_ofReal.comp (continuous_snd.pow _)).mul
        (hbox_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
    exact hcont.aestronglyMeasurable.indicator
      (isOpen_lt continuous_const continuous_snd).measurableSet
  have hnorm_slice : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      (∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖) =
        ∫ ρ in Ioi (0 : ℝ),
          ρ ^ (n - 1) * ‖nearOpBoxIntegrand m f p (ξ, ρ • (σ : TimeVec n))‖ := by
    intro ξ σ
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
    by_cases hρ : 0 < ρ
    · simp [Φ, hρ, Complex.norm_real, abs_of_pos hρ]
    · simp [Φ, hρ]
  have hint_slice : ∀ ξ : SpaceVec d,
      Integrable (fun τ : TimeVec n ↦ nearOpBoxIntegrand m f p (ξ, τ)) volume := by
    intro ξ
    obtain ⟨C, _, hC⟩ := norm_nearOpBoxIntegrand_le hm f p (Module.finrank ℝ (TimeVec n) + 1)
    have hcont : Continuous (fun τ : TimeVec n ↦ nearOpBoxIntegrand m f p (ξ, τ)) :=
      (continuous_nearOpBoxIntegrand hm f p).comp (continuous_const.prodMk continuous_id)
    refine ((integrable_one_add_norm_rpow_neg (TimeVec n)).const_mul C).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
    have h1τ : 1 + ‖τ‖ ≤ 1 + ‖(ξ, τ)‖ := by gcongr; exact le_max_right _ _
    refine (hC (ξ, τ)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_le_inv₀ (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h1τ _
  have hint_rad : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      Integrable (fun ρ : ℝ ↦ Φ ((ξ, σ), ρ)) volume := by
    intro ξ σ
    obtain ⟨C, _, hC⟩ := norm_nearOpBoxIntegrand_le hm f p (n + 1)
    have h1d : Integrable (fun ρ : ℝ ↦ (1 + ‖ρ‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    refine (h1d.const_mul C).mono' ?_ (ae_of_all _ fun ρ ↦ ?_)
    · have heq : (fun ρ : ℝ ↦ Φ ((ξ, σ), ρ)) =
          (Ioi (0 : ℝ)).indicator (fun ρ : ℝ ↦
            ((ρ ^ (n - 1) : ℝ) : ℂ) * nearOpBoxIntegrand m f p (ξ, ρ • (σ : TimeVec n))) := by
        ext ρ; by_cases hρ : 0 < ρ <;> simp [Φ, hρ]
      rw [heq]
      have htot : Continuous (nearOpBoxIntegrand m f p) := continuous_nearOpBoxIntegrand hm f p
      exact ((Complex.continuous_ofReal.comp (continuous_id.pow _)).mul
        (htot.comp (continuous_const.prodMk
          (continuous_id.smul continuous_const)))).aestronglyMeasurable.indicator
        measurableSet_Ioi
    · by_cases hρ : 0 < ρ
      · simp only [Φ, hρ, ↓reduceIte, norm_mul, Complex.norm_real]
        rw [Real.norm_of_nonneg (pow_nonneg hρ.le _)]
        have habs : ‖ρ‖ = ρ := by rw [Real.norm_eq_abs, abs_of_pos hρ]
        have hnorm : ρ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := by
          calc ρ = ‖ρ • (σ : TimeVec n)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere, mul_one]
            _ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := le_max_right _ _
        have hpow1 : ρ ^ (n - 1) ≤ (1 + ρ) ^ (n - 1) := pow_le_pow_left₀ hρ.le (by linarith) _
        have hrpow : (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤
            (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_le_inv₀ (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        rw [habs]
        calc ρ ^ (n - 1) * ‖nearOpBoxIntegrand m f p (ξ, ρ • (σ : TimeVec n))‖
            ≤ (1 + ρ) ^ (n - 1) *
                (C * (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
              gcongr; exact hC _
          _ ≤ (1 + ρ) ^ (n - 1) * (C * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by gcongr
          _ = C * ((1 + ρ) ^ ((n - 1 : ℕ) : ℝ) * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_natCast]; ring
          _ ≤ C * (1 + ρ) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]
              gcongr
              · linarith
              · have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
                push_cast; linarith
      · simp only [Φ, hρ, ↓reduceIte, norm_zero]; positivity
  have hsph_norm : ∀ ξ : SpaceVec d,
      Integrable (fun σ : sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖)
        (unitSphereMeasure n) ∧
      (∫ σ : sphere (0 : TimeVec n) 1, (∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖) ∂(unitSphereMeasure n)) =
        ∫ τ : TimeVec n, ‖nearOpBoxIntegrand m f p (ξ, τ)‖ := by
    intro ξ
    have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi
      (fun τ : TimeVec n ↦ ‖nearOpBoxIntegrand m f p (ξ, τ)‖) (hint_slice ξ).norm
    simp only [finrank_euclideanSpace_fin, unitSphereMeasure_def, smul_eq_mul] at hpol ⊢
    obtain ⟨C, _, hC⟩ := norm_nearOpBoxIntegrand_le hm f p (n + 1)
    have htot : Continuous (nearOpBoxIntegrand m f p) := continuous_nearOpBoxIntegrand hm f p
    have h1d : Integrable (fun ρ : ℝ ↦ (1 + ‖ρ‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    have hcont_σ : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
        ∫ ρ in Ioi (0 : ℝ),
          ρ ^ (n - 1) * ‖nearOpBoxIntegrand m f p (ξ, ρ • (σ : TimeVec n))‖) := by
      refine continuous_of_dominated
        (bound := fun ρ : ℝ ↦ C * (1 + ‖ρ‖) ^ (-2 : ℝ))
        (fun σ ↦ ((continuous_id.pow _).mul
          (htot.comp (continuous_const.prodMk
            (continuous_id.smul continuous_const))).norm).aestronglyMeasurable)
        (fun σ ↦ ?_)
        (h1d.const_mul C).integrableOn
        (ae_of_all _ fun ρ ↦ ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
        rw [Real.norm_of_nonneg (by positivity)]
        have habs : ‖ρ‖ = ρ := by rw [Real.norm_eq_abs, abs_of_pos hρ]
        have hnorm : ρ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := by
          calc ρ = ‖ρ • (σ : TimeVec n)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere, mul_one]
            _ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := le_max_right _ _
        have hpow1 : ρ ^ (n - 1) ≤ (1 + ρ) ^ (n - 1) := pow_le_pow_left₀ hρ.le (by linarith) _
        have hrpow : (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤
            (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_le_inv₀ (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        rw [habs]
        calc ρ ^ (n - 1) * ‖nearOpBoxIntegrand m f p (ξ, ρ • (σ : TimeVec n))‖
            ≤ (1 + ρ) ^ (n - 1) *
                (C * (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
              gcongr; exact hC _
          _ ≤ (1 + ρ) ^ (n - 1) * (C * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by gcongr
          _ = C * ((1 + ρ) ^ ((n - 1 : ℕ) : ℝ) * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_natCast]; ring
          _ ≤ C * (1 + ρ) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]
              gcongr
              · linarith
              · have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
                push_cast; linarith
      · fun_prop
    have hcont_σ' : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖) := by
      simp_rw [hnorm_slice]; exact hcont_σ
    refine ⟨hcont_σ'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    simp_rw [hnorm_slice]; exact hpol.symm
  have hint_pair :
      Integrable (fun w : SpaceVec d × sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, ‖Φ (w, ρ)‖)
        ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) := by
    rw [integrable_prod_iff]
    · refine ⟨ae_of_all _ fun ξ ↦ (hsph_norm ξ).1, ?_⟩
      have heq : (fun ξ : SpaceVec d ↦ ∫ σ : sphere (0 : TimeVec n) 1,
          ‖∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖‖ ∂(unitSphereMeasure n)) =
          fun ξ : SpaceVec d ↦ ∫ τ : TimeVec n, ‖nearOpBoxIntegrand m f p (ξ, τ)‖ := by
        ext ξ
        have hnn : ∀ σ : sphere (0 : TimeVec n) 1, ‖∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖‖ =
            ∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖ := fun σ ↦
          Real.norm_of_nonneg (integral_nonneg fun ρ ↦ norm_nonneg _)
        simp_rw [hnn]; exact (hsph_norm ξ).2
      rw [heq]
      exact (integrable_nearOpBoxIntegrand hm f p).norm.integral_prod_left
    · exact hΦ_meas.norm.integral_prod_right'
  have hint_Φ : Integrable Φ
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    exact ⟨ae_of_all _ fun w ↦ hint_rad w.1 w.2, hint_pair⟩
  have hΦ_eq_box :
      (∫ q, Φ q ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)) =
      ∫ q : SpacetimeVec d n, nearOpBoxIntegrand m f p q := by
    rw [integral_prod _ hint_Φ]
    have hinner_eq : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
        (∫ ρ : ℝ, Φ ((ξ, σ), ρ)) =
          ∫ ρ in Ioi (0 : ℝ), ((ρ ^ (n - 1) : ℝ) : ℂ) *
            nearOpBoxIntegrand m f p (ξ, ρ • (σ : TimeVec n)) := by
      intro ξ σ
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
      by_cases hρ : 0 < ρ <;> simp [Φ, hρ]
    rw [integral_prod _ hint_Φ.integral_prod_left]
    have hξ_eq : ∀ ξ : SpaceVec d,
        (∫ σ : sphere (0 : TimeVec n) 1, (∫ ρ : ℝ, Φ ((ξ, σ), ρ)) ∂(unitSphereMeasure n)) =
          ∫ τ : TimeVec n, nearOpBoxIntegrand m f p (ξ, τ) := by
      intro ξ
      simp_rw [hinner_eq]
      have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi
        (fun τ : TimeVec n ↦ nearOpBoxIntegrand m f p (ξ, τ)) (hint_slice ξ)
      simp only [finrank_euclideanSpace_fin, unitSphereMeasure_def,
        Complex.real_smul] at hpol ⊢
      exact hpol.symm
    simp_rw [hξ_eq]
    rw [← integral_prod _ (integrable_nearOpBoxIntegrand hm f p)]
    rfl
  have hmp : MeasurePreserving
      (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2))
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_sub_left volume (1 : ℝ))
  have hemb : MeasurableEmbedding
      (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2)) :=
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.subLeft 1)).measurableEmbedding
  have hΦ_comp : Φ =
      Ψ_y ∘ fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2) := by
    ext ⟨w, ρ⟩; exact hrel w ρ
  have hint_Ψ_y : Integrable Ψ_y
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    rw [hΦ_comp] at hint_Φ
    exact (hmp.integrable_comp_emb hemb).mp hint_Φ
  have hΨ_eq_Φ :
      (∫ q, Ψ_y q ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)) =
      ∫ q, Φ q ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    rw [hΦ_comp]
    exact (hmp.integral_comp hemb Ψ_y).symm
  rw [integral_prod _ hint_Ψ_y, integral_prod_symm _ hint_Ψ_y.integral_prod_left] at hΨ_eq_Φ
  have hsphere_eq : (∫ σ : sphere (0 : TimeVec n) 1,
      (∫ q : SpaceVec d × ℝ, nearOpSchwartz hm f p σ q) ∂(unitSphereMeasure n)) =
      ∫ σ : sphere (0 : TimeVec n) 1,
        (∫ x : SpaceVec d, ∫ y : ℝ, Ψ_y ((x, σ), y)) ∂(unitSphereMeasure n) := by
    refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
    have hslice_y : Integrable (fun p' : SpaceVec d × ℝ ↦ Ψ_y ((p'.1, σ), p'.2))
        ((volume : Measure (SpaceVec d)).prod volume) := by
      -- Since `Ψ_y ((x, σ), y) = nearOpSchwartz hm f p σ (x, y)`,
      -- this is `schwartz_integrable_prod`.
      exact schwartz_integrable_prod (nearOpSchwartz hm f p σ)
    exact integral_prod (fun p' : SpaceVec d × ℝ ↦ Ψ_y ((p'.1, σ), p'.2)) hslice_y
  rw [hsphere_eq, hΨ_eq_Φ, hΦ_eq_box]
  rfl

/-- Inhomogeneous ultrahyperbolic PDE solvability:
$(\Delta_t - \Delta_x + m^2) u^f = f$ for every $f \in \mathcal{S}(\mathbb{R}^{d+n}, \mathbb{C})$
when $n \ge 1$ and $m > 0$. -/
theorem ultrahyperbolicOp_particularSolution {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m (particularSolution m f) p = f p := by
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ)))
  have hu_eq : particularSolution m f =
      fun y : SpacetimeVec d n ↦ c * (particularFar m f y + particularNear hm f y) :=
    funext (particularSolution_eq_far_add_near hn hm f)
  have hcd_far := (contDiff_particularFar hm f).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hcd_near := (contDiff_particularNear hm f).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hcd_sum : ContDiff ℝ 2 (particularFar m f + particularNear hm f) :=
    hcd_far.add hcd_near
  have hcd_tot : ContDiff ℝ 2 (particularSolution m f) := by
    rw [hu_eq]; exact contDiff_const.mul hcd_sum
  have hop_lin : ultrahyperbolicOp m (particularSolution m f) p =
      c * (ultrahyperbolicOp m (particularFar m f) p +
        ultrahyperbolicOp m (particularNear hm f) p) := by
    rw [ultrahyperbolicOp_eq_sum_iteratedFDeriv m hcd_tot p,
      ultrahyperbolicOp_eq_sum_iteratedFDeriv m hcd_far p,
      ultrahyperbolicOp_eq_sum_iteratedFDeriv m hcd_near p]
    have h2 : ∀ w : SpacetimeVec d n,
        iteratedFDeriv ℝ 2 (particularSolution m f) p ![w, w] =
          c * (iteratedFDeriv ℝ 2 (particularFar m f) p ![w, w] +
            iteratedFDeriv ℝ 2 (particularNear hm f) p ![w, w]) := fun w ↦ by
      have hfn : particularSolution m f =
          c • (particularFar m f + particularNear hm f) := by
        ext y; rw [hu_eq]; simp [smul_eq_mul]
      rw [hfn, iteratedFDeriv_const_smul_apply hcd_sum.contDiffAt,
        iteratedFDeriv_add_apply hcd_far.contDiffAt hcd_near.contDiffAt]
      simp [smul_eq_mul]; ring
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib, hu_eq]
    ring
  rw [hop_lin, ultrahyperbolicOp_particularFar hm f p, ultrahyperbolicOp_particularNear hn hm f p]
  let G_far : SpacetimeVec d n → ℂ := fun q ↦
    Complex.exp
        (Complex.I *
          ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
      paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) *
      ((1 - nearBump ‖q.2‖ : ℝ) : ℂ)
  let G_tot : SpacetimeVec d n → ℂ := fun q ↦
    Complex.exp
        (Complex.I *
          ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
      paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)
  have hint_tot : Integrable G_tot volume := by
    set p₀ := Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2
    let C : ℝ := ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2)) *
      ((1 + m⁻¹) ^ (n + 2 + p₀) *
        schwartzFunctional 0 (n + 2 + p₀) (paperFourierTransformSchwartz f))
    have hcont : Continuous G_tot := by
      dsimp only [G_tot]
      have hcpow : Continuous (fun q : SpacetimeVec d n ↦
          (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))) := by
        have heq' : (fun q : SpacetimeVec d n ↦
            (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))) =
            fun q : SpacetimeVec d n ↦
              (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
          ext q
          have hpow : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hpow, ← Complex.ofReal_cpow (by positivity)]
        rw [heq']; fun_prop
      have hsqrt : Continuous (fun q : SpacetimeVec d n ↦ Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) :=
        ((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).sqrt
      have hf : Continuous (fun q : SpacetimeVec d n ↦
          paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)) := by
        have heq' : (fun q : SpacetimeVec d n ↦
            paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)) =
            fun q : SpacetimeVec d n ↦
              paperFourierTransformSchwartz f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) := by
          ext q; exact (paperFourierTransformSchwartz_apply f _).symm
        rw [heq']
        exact (paperFourierTransformSchwartz f).continuous.comp
          (continuous_fst.prodMk (hsqrt.smul continuous_snd))
      fun_prop
    refine ((integrable_spacetime_weight_ps d n).const_mul C).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    dsimp only [G_tot]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hexp : (Complex.I *
        ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)).re = 0 := by simp
    rw [hexp, Real.exp_zero, one_mul]
    have hpos : 0 < ‖q.1‖ ^ 2 + m ^ 2 := by positivity
    have hcpow : ‖(((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))‖ ≤
        (1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2) := by
      have hpow : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hpow, ← Complex.ofReal_cpow hpos.le, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hbase : ‖q.1‖ ^ 2 + m ^ 2 ≤ ((1 + |m|) * (1 + ‖q‖)) ^ 2 := by
        have h1q : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
        have h1q_sq : ‖q.1‖ ^ 2 ≤ ‖q‖ ^ 2 := by gcongr
        nlinarith [norm_nonneg q.1, norm_nonneg q, abs_nonneg m, sq_abs m]
      have hpow_le : (‖q.1‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2) ≤ ((1 + |m|) * (1 + ‖q‖)) ^ n := by
        calc (‖q.1‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2)
            ≤ (((1 + |m|) * (1 + ‖q‖)) ^ 2) ^ ((n : ℝ) / 2) :=
              Real.rpow_le_rpow hpos.le hbase (by positivity)
          _ = ((1 + |m|) * (1 + ‖q‖)) ^ ((2 : ℝ) * ((n : ℝ) / 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              simp only [Nat.cast_ofNat]
          _ = ((1 + |m|) * (1 + ‖q‖)) ^ n := by
              have : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
              rw [this, Real.rpow_natCast]
      have h1 : (1 + |m|) ^ n ≤ (1 + |m|) ^ (n + 2) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg m]) (by omega)
      have h2 : (1 + ‖q‖) ^ n ≤ (1 + ‖q‖) ^ (n + 2) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
      have h3 : (1 : ℝ) ≤ (1 + m⁻¹) ^ 2 := one_le_pow₀ (by linarith [inv_pos.mpr hm])
      calc (‖q.1‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2)
          ≤ (1 + |m|) ^ n * (1 + ‖q‖) ^ n := by rwa [mul_pow] at hpow_le
        _ ≤ (1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2) := by gcongr
        _ ≤ (1 + m⁻¹) ^ 2 * ((1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2)) :=
            le_mul_of_one_le_left (by positivity) h3
        _ = (1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2) := by ring
    have hf := norm_fourier_rescaled_le hm f (n + 2 + p₀) q.1 q.2
    have hpow_q : (1 + ‖q‖) ^ (n + 2) * (1 + ‖q‖) ^ (-((n + 2 + p₀ : ℕ) : ℝ)) =
        (1 + ‖q‖) ^ (-(p₀ : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have hsf_nn := schwartzFunctional_nonneg 0 (n + 2 + p₀) (paperFourierTransformSchwartz f)
    calc ‖(((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2))‖ *
          ‖paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)‖
        ≤ ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ (n + 2) * (1 + ‖q‖) ^ (n + 2)) *
            ((1 + m⁻¹) ^ (n + 2 + p₀) *
              schwartzFunctional 0 (n + 2 + p₀) (paperFourierTransformSchwartz f) *
              (1 + ‖q‖) ^ (-((n + 2 + p₀ : ℕ) : ℝ))) := by gcongr
      _ = C * ((1 + ‖q‖) ^ (n + 2) * (1 + ‖q‖) ^ (-((n + 2 + p₀ : ℕ) : ℝ))) := by
          dsimp only [C]; ring
      _ = C * (1 + ‖q‖) ^ (-(p₀ : ℝ)) := by rw [hpow_q]
  have hint_far : Integrable G_far volume := by
    have heq : G_far = fun q : SpacetimeVec d n ↦ G_tot q - nearOpBoxIntegrand m f p q := by
      ext q; dsimp only [G_far, G_tot, nearOpBoxIntegrand]; push_cast; ring
    rw [heq]; exact hint_tot.sub (integrable_nearOpBoxIntegrand hm f p)
  change c * ((∫ q : SpacetimeVec d n, G_far q) +
    ∫ q : SpacetimeVec d n, nearOpBoxIntegrand m f p q) = f p
  rw [← integral_add hint_far (integrable_nearOpBoxIntegrand hm f p)]
  have hsum_eq : (∫ q : SpacetimeVec d n, G_far q + nearOpBoxIntegrand m f p q) =
      ∫ q : SpacetimeVec d n, G_tot q := by
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [G_far, nearOpBoxIntegrand, G_tot]; push_cast; ring
  rw [hsum_eq, Measure.volume_eq_prod, integral_prod _ hint_tot]
  have hξ_scale : ∀ ξ : SpaceVec d,
      (∫ τ : TimeVec n, G_tot (ξ, τ)) =
        ∫ τ : TimeVec n,
          Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ - ⟪p.2, τ⟫_ℝ : ℝ) : ℂ)) *
            paperFourierTransform f (ξ, τ) := by
    intro ξ
    let R : ℝ := Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    let H : TimeVec n → ℂ := fun τ ↦
      Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ - ⟪p.2, τ⟫_ℝ : ℝ) : ℂ)) *
        paperFourierTransform f (ξ, τ)
    have hH_eq : (fun τ : TimeVec n ↦ G_tot (ξ, τ)) =
        fun τ : TimeVec n ↦ (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) * H (R • τ) := by
      ext τ
      dsimp only [G_tot, H, R]
      rw [inner_smul_right, mul_comm (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))]
      ring
    rw [hH_eq, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume H R (hR := hR.le)]
    simp only [finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv]
    have hcancel : (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
        (((R ^ n : ℝ) : ℂ))⁻¹ = 1 := by
      have hRn : R ^ n = (‖ξ‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2) := by
        dsimp only [R]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hcpow_eq : (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) =
          (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
        have hpow : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hpow, ← Complex.ofReal_cpow (by positivity)]
      have hne : (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [hRn, hcpow_eq, mul_inv_cancel₀ hne]
    rw [← mul_assoc, hcancel, one_mul]
  simp_rw [hξ_scale]
  have hint_inv : Integrable
      (fun q : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) *
          paperFourierTransform f q) volume := by
    have hcont : Continuous (fun q : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) *
          paperFourierTransform f q) := by
      have heq : (fun q : SpacetimeVec d n ↦
          Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) *
            paperFourierTransform f q) =
          fun q : SpacetimeVec d n ↦
            Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) *
              paperFourierTransformSchwartz f q := by
        ext q; rw [paperFourierTransformSchwartz_apply]
      rw [heq]; fun_prop
    set p₀ := Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2
    refine ((integrable_spacetime_weight_ps d n).const_mul
      (schwartzFunctional 0 p₀ (paperFourierTransformSchwartz f))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hexp : (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)).re = 0 := by simp
    rw [hexp, Real.exp_zero, one_mul, ← paperFourierTransformSchwartz_apply, mul_comm,
      Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    exact norm_apply_le_schwartzFunctional (paperFourierTransformSchwartz f) 0 p₀ q
  rw [← integral_prod _ hint_inv, ← Measure.volume_eq_prod]
  exact paperInvFourierTransform_paperFourierTransform f p

end ParticularSolutionInhomogeneousPDE

end Papers.arxiv_2210_17413
