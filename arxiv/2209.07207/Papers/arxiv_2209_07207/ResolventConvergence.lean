module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.BirmanSchwingerLimit

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Resolvent Convergence Theorem 3.1, Kato Monotonicity Upgrade, and Super-Colombeau Divergence

Formalization of Theorem 3.1, the Kato-monotonicity upgrade from
`V > 0` a.e. to `0 ≤ᵐ V`, and Remark 3.6 of `arXiv:2209.07207` (`v1`)
under standard Lean axioms:

* `scaledSchrodingerOpTotal`: totalized self-adjoint family coinciding with `scaledSchrodingerOp`
  for all `ε > 0`.
* Theorem 3.1(i): `tendsto_norm_resolvent_scaledSchrodingerOp_of_le_two` (`σ ∈ [0, 2]`),
  `tendsto_resolvent_scaledSchrodingerOp_of_le_three_pos` (`σ ≤ 3`, `V > 0` a.e.), and
  `tendsto_resolvent_scaledSchrodingerOp_of_le_three_nonneg` (`σ ≤ 3`, `0 ≤ᵐ V`).
* Theorem 3.1(ii): `resonanceScatteringParam` and
  `tendsto_norm_resolvent_scaledSchrodingerOp_resonance` (`σ = 2` zero-energy resonant regime).
* Remark 3.6: `exists_opFeps_norm_tendsto_atTop_of_gt_three` (`σ > 3` divergence).
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: Theorem 3.1 and Monotonicity Upgrade -/

/-- Totalized self-adjoint family extending `scaledSchrodingerOp η σ V hV ε hε` (`ε > 0`) by
`freeNegLaplacian` for `ε ≤ 0`, coinciding identically with `H_ε` on `(0, +∞)`. -/
@[expose] def scaledSchrodingerOpTotal (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ)
    (hV : MemRollnikPlusLInfty V) (ε : ℝ) : L2R3 →ₗ.[ℂ] L2R3 :=
  @dite (L2R3 →ₗ.[ℂ] L2R3) (0 < ε) (Classical.propDecidable _)
    (fun hε ↦ scaledSchrodingerOp η σ V hV ε hε)
    (fun _ ↦ freeNegLaplacian)

theorem scaledSchrodingerOpTotal_of_pos (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ)
    (hV : MemRollnikPlusLInfty V) {ε : ℝ} (hε : 0 < ε) :
    scaledSchrodingerOpTotal η σ V hV ε = scaledSchrodingerOp η σ V hV ε hε := by
  simp [scaledSchrodingerOpTotal, hε]

theorem isSelfAdjoint_scaledSchrodingerOpTotal (η : ℝ → ℝ) (σ : ℝ) {V : R3 → ℝ}
    (hV : MemRollnikPlusLInfty V) (ε : ℝ) :
    IsSelfAdjoint (scaledSchrodingerOpTotal η σ V hV ε) := by
  classical
  dsimp only [scaledSchrodingerOpTotal]
  split_ifs with hε
  · exact isSelfAdjoint_scaledSchrodingerOp η σ hV hε
  · exact isSelfAdjoint_freeNegLaplacian

private theorem resolvent_eq_of_neg_sub {G : Type*} [AddCommGroup G] {r₁ r₀ m : G}
    (h : (-r₁) - (-r₀) = -m) : r₁ - r₀ = m ∧ r₁ = r₀ + m := by
  have h1 : r₁ - r₀ = m := by
    have hn := congrArg Neg.neg h
    rwa [neg_sub, neg_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at hn
  exact ⟨h1, by rw [← h1, add_sub_cancel]⟩

private theorem ae_nonneg_comp_smul_r3 {V : R3 → ℝ} (hV : 0 ≤ᵐ[MeasureTheory.volume] V)
    {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ y : R3 ∂MeasureTheory.volume, 0 ≤ V (c • y) := by
  have hV_eq : (fun x : R3 ↦ max (V x) 0) =ᵐ[MeasureTheory.volume] V :=
    hV.mono fun _ hx ↦ max_eq_left hx
  exact (ae_comp_smul_r3 hV_eq hc).mono fun y hy ↦ by
    dsimp only at hy; rw [← hy]; exact le_max_right _ _

private theorem tendsto_comp₃_opNorm {A F C : ℝ → L2R3 →L[ℂ] L2R3}
    {A₀ F₀ C₀ : L2R3 →L[ℂ] L2R3} (hA : Tendsto A (𝓝[>] 0) (𝓝 A₀))
    (hF : Tendsto F (𝓝[>] 0) (𝓝 F₀)) (hC : Tendsto C (𝓝[>] 0) (𝓝 C₀)) :
    Tendsto (fun ε : ℝ ↦ (A ε).comp ((F ε).comp (C ε))) (𝓝[>] 0)
      (𝓝 (A₀.comp (F₀.comp C₀))) :=
  hA.mul (hF.mul hC)

private theorem tendsto_comp₃_strong_zero {A F C : ℝ → L2R3 →L[ℂ] L2R3}
    {A₀ C₀ : L2R3 →L[ℂ] L2R3} (hA : Tendsto A (𝓝[>] 0) (𝓝 A₀))
    (hC : Tendsto C (𝓝[>] 0) (𝓝 C₀))
    {M : ℝ} (hF_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖F ε‖ ≤ M)
    (hF_lim : ∀ ξ : L2R3, Tendsto (fun ε : ℝ ↦ F ε ξ) (𝓝[>] 0) (𝓝 0)) (x : L2R3) :
    Tendsto (fun ε : ℝ ↦ (A ε).comp ((F ε).comp (C ε)) x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hA_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖A ε‖ ≤ ‖A₀‖ + 1 := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hA).eventually
      (gt_mem_nhds one_pos)] with ε hε
    linarith [norm_sub_norm_le (A ε) A₀]
  have hC_sub : Tendsto (fun ε : ℝ ↦ ‖(C ε - C₀) x‖) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ε ↦ (C ε - C₀).le_opNorm x)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hC).mul_const ‖x‖)
  have hmaj : Tendsto (fun ε : ℝ ↦
      (‖A₀‖ + 1) * (max M 0 * ‖(C ε - C₀) x‖ + ‖F ε (C₀ x)‖)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ max M 0 * ‖(C ε - C₀) x‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hC_sub.const_mul (max M 0)
    have h2 : Tendsto (fun ε : ℝ ↦ ‖F ε (C₀ x)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_iff_norm_sub_tendsto_zero.mp (hF_lim (C₀ x))
    simpa using (h1.add h2).const_mul (‖A₀‖ + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [hA_bd, hF_bd] with ε hAε hFε
  rw [sub_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hsplit : F ε (C ε x) = F ε ((C ε - C₀) x) + F ε (C₀ x) := by
    rw [sub_apply, map_sub, sub_add_cancel]
  calc ‖A ε (F ε (C ε x))‖ ≤ ‖A ε‖ * ‖F ε (C ε x)‖ := (A ε).le_opNorm _
    _ ≤ (‖A₀‖ + 1) * ‖F ε (C ε x)‖ := mul_le_mul_of_nonneg_right hAε (norm_nonneg _)
    _ ≤ (‖A₀‖ + 1) * (‖F ε ((C ε - C₀) x)‖ + ‖F ε (C₀ x)‖) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (‖A₀‖ + 1) * (max M 0 * ‖(C ε - C₀) x‖ + ‖F ε (C₀ x)‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          exact ((F ε).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hFε.trans (le_max_left M 0)) (norm_nonneg _))

/-- **Theorem 3.1(i) — norm resolvent convergence (`σ ∈ [0, 2]`)**:
both at every negative spectral shift `-(lam : ℂ)` (`lam > 0`) and at every nonreal `z ∈ ℂ \ ℝ`,
`H_ε = -\Delta + V_ε` converges in norm resolvent sense to `-\Delta`. -/
theorem tendsto_norm_resolvent_scaledSchrodingerOp_of_le_two {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {η : ℝ → ℝ} (hη : IsScalingDistortion η)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2)
    (hnonres : σ = 2 → ∀ φ : L2R3, birmanSchwingerOp V hV 0 le_rfl φ = -φ → φ = 0) :
    (∀ {lam : ℝ}, 0 < lam →
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(lam : ℂ) ∈ (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolventSet) ∧
      Tendsto (fun ε : ℝ ↦
        ‖(scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) -
          freeNegLaplacian.resolvent (-(lam : ℂ))‖) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ {z : ℂ}, z.im ≠ 0 →
      Tendsto (fun ε : ℝ ↦
        ‖(scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent z -
          freeNegLaplacian.resolvent z‖) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨_, hη_nn_Icc, _, _⟩ := (isScalingDistortion_iff η).mp hη
  have hneg : ∀ {lam : ℝ}, 0 < lam →
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(lam : ℂ) ∈ (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolventSet) ∧
      Tendsto (fun ε : ℝ ↦
        ‖(scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) -
          freeNegLaplacian.resolvent (-(lam : ℂ))‖) (𝓝[>] 0) (𝓝 0) := by
    intro lam hlam
    obtain ⟨hunit_ev, hF_tend⟩ := tendsto_opFeps_zero_of_le_two hV hη hσ0 hσ2 hnonres hlam
    have hcomp := tendsto_comp₃_opNorm (tendsto_opAeps hV_int hlam) hF_tend
      (tendsto_opCeps hV_int hlam)
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at hcomp
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(lam : ℂ) ∈ (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolventSet ∧
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) -
          freeNegLaplacian.resolvent (-(lam : ℂ)) =
            (opAeps V hV_int lam hlam ε).comp
              ((opFeps η σ V hV lam hlam.le ε).comp (opCeps V hV_int lam hlam ε)) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hunit_ev] with ε hε hTu
      rw [scaledSchrodingerOpTotal_of_pos η σ V _ hε.1]
      have hm : max ε 0 = ε := max_eq_left hε.1.le
      simp only [hm] at hTu
      have hkk := konnoKuroda_iff_and_resolvent_eq hV hV_int η σ hε.1
        (hη_nn_Icc ε ⟨hε.1.le, hε.2⟩) hlam
      exact ⟨hkk.1.mpr hTu, (resolvent_eq_of_neg_sub (hkk.2 hTu)).1⟩
    refine ⟨hev.mono fun _ h ↦ h.1, ?_⟩
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp hcomp
    refine hn.congr' ?_
    filter_upwards [hev] with ε hε
    rw [sub_zero, ← hε.2]
  refine ⟨hneg, fun {z} hz ↦ ?_⟩
  obtain ⟨hz₀_ev, hconv₁⟩ := hneg one_pos
  exact LinearPMap.tendsto_norm_resolvent_of_tendsto_norm_resolvent_at
    (Eventually.of_forall (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty))
    isSelfAdjoint_freeNegLaplacian hz₀_ev (neg_ofReal_mem_resolventSet_freeNegLaplacian one_pos)
    hconv₁ hz

/-- **Theorem 3.1(i) — strong resolvent convergence for `σ ≤ 3`
(in particular `σ ∈ (2, 3]`) under `V > 0` a.e.** (`main.tex`, line 424). -/
theorem tendsto_resolvent_scaledSchrodingerOp_of_le_three_pos {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume)
    (hV_pos : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 < V x)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {σ : ℝ} (hσ3 : σ ≤ 3) :
    (∀ {lam : ℝ}, 0 < lam → ∀ x : L2R3,
      Tendsto (fun ε : ℝ ↦
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) x)
        (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent (-(lam : ℂ)) x))) ∧
    (∀ {z : ℂ}, z.im ≠ 0 → ∀ x : L2R3,
      Tendsto (fun ε : ℝ ↦
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent z x)
        (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent z x))) := by
  obtain ⟨_, hη_nn_Icc, _, _⟩ := (isScalingDistortion_iff η).mp hη
  have hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V := hV_pos.mono fun _ hx ↦ hx.le
  have hneg : ∀ {lam : ℝ}, 0 < lam → ∀ x : L2R3,
      Tendsto (fun ε : ℝ ↦
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) x)
        (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent (-(lam : ℂ)) x)) := by
    intro lam hlam x
    obtain ⟨hunit_ev, ⟨_, _, hF_bd⟩, hF_lim⟩ :=
      tendsto_opFeps_zero_of_le_three_pos hV hV_pos hη hσ3 hlam
    have hcomp := tendsto_comp₃_strong_zero (tendsto_opAeps hV_int hlam)
      (tendsto_opCeps hV_int hlam) hF_bd hF_lim x
    have hadd := (tendsto_const_nhds (x := freeNegLaplacian.resolvent (-(lam : ℂ)) x)).add hcomp
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hunit_ev] with ε hε hTu
    rw [scaledSchrodingerOpTotal_of_pos η σ V _ hε.1]
    have hm : max ε 0 = ε := max_eq_left hε.1.le
    simp only [hm] at hTu
    have hkk := konnoKuroda_iff_and_resolvent_eq hV hV_int η σ hε.1
      (hη_nn_Icc ε ⟨hε.1.le, hε.2⟩) hlam
    have hreq := (resolvent_eq_of_neg_sub (hkk.2 hTu)).2
    exact (congrArg (fun T : L2R3 →L[ℂ] L2R3 ↦ T x) hreq).symm
  refine ⟨hneg, fun {z} hz x ↦ ?_⟩
  have hz₀_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -((1 : ℝ) : ℂ) ∈ (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolventSet := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    rw [scaledSchrodingerOpTotal_of_pos η σ V _ hε.1]
    have hVε_nn : 0 ≤ᵐ[MeasureTheory.volume] scaledPotential η σ V ε :=
      (ae_nonneg_comp_smul_r3 hV_nn (inv_ne_zero hε.1.ne')).mono fun y hy ↦ by
        rw [scaledPotential_apply]
        exact mul_nonneg (div_nonneg (hη_nn_Icc ε ⟨hε.1.le, hε.2⟩)
          (Real.rpow_pos_of_pos hε.1 σ).le) hy
    exact neg_ofReal_mem_resolventSet_schrodingerFormOp_of_ae_nonneg _ hVε_nn one_pos
  exact LinearPMap.tendsto_resolvent_of_tendsto_resolvent_at
    (Eventually.of_forall (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty))
    isSelfAdjoint_freeNegLaplacian hz₀_ev (neg_ofReal_mem_resolventSet_freeNegLaplacian one_pos)
    (hneg one_pos) hz x

private def strictPosWeight (x : R3) : ℝ := ((1 + ‖x‖ ^ 2) ^ 2)⁻¹

private theorem strictPosWeight_props {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) :
    (∀ x : R3, 0 < strictPosWeight x) ∧
      Integrable (V + strictPosWeight) MeasureTheory.volume ∧
      MemRealRollnik (V + strictPosWeight) := by
  have hw_pos (x : R3) : 0 < strictPosWeight x := by dsimp [strictPosWeight]; positivity
  have hw_le1 (x : R3) : strictPosWeight x ≤ 1 := by
    dsimp [strictPosWeight]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])
  have hw_cont : Continuous strictPosWeight :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  have hw_int : Integrable strictPosWeight MeasureTheory.volume := by
    obtain ⟨hc_int, -⟩ := integrable_inv_norm_four_compl_ball one_pos
    have hb_int : Integrable ((Metric.ball (0 : R3) 2).indicator fun _ ↦ (1 : ℝ))
        MeasureTheory.volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    refine (hb_int.add hc_int).mono' hw_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hw_pos x).le, Pi.add_apply]
    by_cases hx : ‖x‖ < 2
    · have hm : x ∈ Metric.ball (0 : R3) 2 := by rwa [mem_ball_zero_iff]
      rw [Set.indicator_of_mem hm]
      have hc0 : 0 ≤ (if 1 < ‖x‖ then ‖x‖⁻¹ ^ 4 else (0 : ℝ)) := by split_ifs <;> positivity
      linarith [hw_le1 x]
    · have hgt1 : 1 < ‖x‖ := by linarith [not_lt.mp hx]
      have hx0 : 0 < ‖x‖ := zero_lt_one.trans hgt1
      have hle4 : strictPosWeight x ≤ ‖x‖⁻¹ ^ 4 := by
        rw [strictPosWeight, inv_pow]
        have hle_sq : ‖x‖ ^ 4 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
          have : 0 ≤ 1 + 2 * ‖x‖ ^ 2 := by positivity
          linarith [show (1 + ‖x‖ ^ 2) ^ 2 - ‖x‖ ^ 4 = 1 + 2 * ‖x‖ ^ 2 by ring]
        exact inv_anti₀ (pow_pos hx0 4) hle_sq
      have hind_nn : 0 ≤ (Metric.ball (0 : R3) 2).indicator (fun _ ↦ (1 : ℝ)) x :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      dsimp only; simp only [hgt1, ↓reduceIte]; linarith
  have hw_roll : MemRealRollnik strictPosWeight := by
    refine memRealRollnik_of_memLp_three_halves ?_
    rw [← integrable_norm_rpow_iff hw_cont.aestronglyMeasurable (by positivity)
      ENNReal.ofReal_ne_top]
    refine hw_int.mono' ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp
      hw_cont.norm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [ENNReal.toReal_ofReal (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (hw_pos x).le]
    calc strictPosWeight x ^ (3 / 2 : ℝ) ≤ strictPosWeight x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (hw_pos x) (hw_le1 x) (by norm_num)
      _ = strictPosWeight x := Real.rpow_one _
  have hm_inv_sq : Measurable (fun p : R3 × R3 ↦ (‖p.1 - p.2‖ ^ 2)⁻¹) :=
    (((continuous_fst.sub continuous_snd).norm.pow 2).measurable).inv
  have hcross : Integrable
      (fun p : R3 × R3 ↦ |V p.1| * strictPosWeight p.2 / ‖p.1 - p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    obtain ⟨hg1_int, hg1_val⟩ := integrable_inv_norm_sq_ball one_pos
    have hm_c : AEStronglyMeasurable
        (fun p : R3 × R3 ↦ |V p.1| * strictPosWeight p.2 / ‖p.1 - p.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (((hV_int.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
        (hw_cont.comp continuous_snd).aestronglyMeasurable).mul
        hm_inv_sq.aestronglyMeasurable).congr
        (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine ⟨hm_c, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hm_c.eNorm]
    set Cw : ℝ := 4 * Real.pi * 1 + ∫ y : R3, strictPosWeight y
    have hCw_nn : 0 ≤ Cw := add_nonneg (by positivity) (integral_nonneg fun y ↦ (hw_pos y).le)
    have hle_x (x : R3) : (∫⁻ y : R3, ‖|V x| * strictPosWeight y / ‖x - y‖ ^ 2‖ₑ) ≤
        ENNReal.ofReal (Cw * |V x|) := by
      let maj (y : R3) : ℝ :=
        (if ‖x - y‖ < 1 then ‖x - y‖⁻¹ ^ 2 else 0) + strictPosWeight y
      have hmaj_int : Integrable maj MeasureTheory.volume :=
        (hg1_int.comp_sub_left x).add hw_int
      have hpt (y : R3) : |V x| * strictPosWeight y / ‖x - y‖ ^ 2 ≤ |V x| * maj y := by
        rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [maj]
        by_cases hd : ‖x - y‖ < 1
        · simp only [hd, ↓reduceIte]
          calc strictPosWeight y / ‖x - y‖ ^ 2
              ≤ 1 / ‖x - y‖ ^ 2 := div_le_div_of_nonneg_right (hw_le1 y) (sq_nonneg _)
            _ = ‖x - y‖⁻¹ ^ 2 := by rw [one_div, inv_pow]
            _ ≤ ‖x - y‖⁻¹ ^ 2 + strictPosWeight y := le_add_of_nonneg_right (hw_pos y).le
        · simp only [hd, ↓reduceIte, zero_add]
          have h1 : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith [not_lt.mp hd]
          exact div_le_self (hw_pos y).le h1
      calc (∫⁻ y : R3, ‖|V x| * strictPosWeight y / ‖x - y‖ ^ 2‖ₑ)
          ≤ ∫⁻ y : R3, ENNReal.ofReal (|V x| * maj y) := lintegral_mono fun y ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg
              (div_nonneg (mul_nonneg (abs_nonneg _) (hw_pos y).le) (sq_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (hpt y)
        _ = ENNReal.ofReal (Cw * |V x|) := by
            have hnn_pt : ∀ y : R3, 0 ≤ |V x| * maj y := fun y ↦
              (div_nonneg (mul_nonneg (abs_nonneg _) (hw_pos y).le) (sq_nonneg _)).trans (hpt y)
            rw [← ofReal_integral_eq_lintegral_ofReal (hmaj_int.const_mul |V x|)
              (ae_of_all _ hnn_pt), integral_const_mul]
            dsimp only [maj, Cw]
            rw [integral_add (hg1_int.comp_sub_left x) hw_int,
              MeasureTheory.integral_sub_left_eq_self
                (fun z : R3 ↦ if ‖z‖ < 1 then ‖z‖⁻¹ ^ 2 else 0) MeasureTheory.volume x,
              hg1_val, mul_comm]
    calc (∫⁻ x : R3, ∫⁻ y : R3, ‖|V x| * strictPosWeight y / ‖x - y‖ ^ 2‖ₑ)
        ≤ ∫⁻ x : R3, ENNReal.ofReal (Cw * |V x|) := lintegral_mono hle_x
      _ = ENNReal.ofReal (∫ x : R3, Cw * |V x|) :=
          (ofReal_integral_eq_lintegral_ofReal (hV_int.norm.const_mul Cw)
            (ae_of_all _ fun x ↦ mul_nonneg hCw_nn (abs_nonneg _))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hw_pos, hV_int.add hw_int, (memRealRollnik_iff _).mpr
    ⟨hV.aestronglyMeasurable.add hw_cont.aestronglyMeasurable, ?_⟩⟩
  have hcross_sw : Integrable
      (fun p : R3 × R3 ↦ strictPosWeight p.1 * |V p.2| / ‖p.1 - p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hcross.swap.congr (ae_of_all _ fun p ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [norm_sub_rev, mul_comm])
  refine (((hV.integrable.add hcross).add hcross_sw).add hw_roll.integrable).mono'
    ((((hV.aestronglyMeasurable.add hw_cont.aestronglyMeasurable).norm.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
      ((hV.aestronglyMeasurable.add hw_cont.aestronglyMeasurable).norm.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd)).mul
        hm_inv_sq.aestronglyMeasurable |>.congr (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm))
    (ae_of_all _ fun p ↦ ?_)
  change ‖|V p.1 + strictPosWeight p.1| * |V p.2 + strictPosWeight p.2| / ‖p.1 - p.2‖ ^ 2‖ ≤
    ((|V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2 + |V p.1| * strictPosWeight p.2 / ‖p.1 - p.2‖ ^ 2) +
      strictPosWeight p.1 * |V p.2| / ‖p.1 - p.2‖ ^ 2) +
      |strictPosWeight p.1| * |strictPosWeight p.2| / ‖p.1 - p.2‖ ^ 2
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)),
    ← add_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have ha1 : |V p.1 + strictPosWeight p.1| ≤ |V p.1| + strictPosWeight p.1 :=
    (abs_add_le _ _).trans_eq (by rw [abs_of_pos (hw_pos p.1)])
  have ha2 : |V p.2 + strictPosWeight p.2| ≤ |V p.2| + strictPosWeight p.2 :=
    (abs_add_le _ _).trans_eq (by rw [abs_of_pos (hw_pos p.2)])
  calc |V p.1 + strictPosWeight p.1| * |V p.2 + strictPosWeight p.2|
      ≤ (|V p.1| + strictPosWeight p.1) * (|V p.2| + strictPosWeight p.2) :=
        mul_le_mul ha1 ha2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (hw_pos p.1).le)
    _ = |V p.1| * |V p.2| + |V p.1| * strictPosWeight p.2 +
          strictPosWeight p.1 * |V p.2| + |strictPosWeight p.1| * |strictPosWeight p.2| := by
        rw [abs_of_pos (hw_pos p.1), abs_of_pos (hw_pos p.2)]; ring

/-- **Kato-monotonicity upgrade of Theorem 3.1(i)** (`main.tex`, lines 317, 808–815): for `σ ≤ 3`
(in particular `σ ∈ (2, 3]`) and any `0 ≤ᵐ V` in `ℛ ∩ L¹(ℝ³)` (without assuming `V > 0` a.e.),
`H_ε → -\Delta` in strong resolvent sense at every negative shift `-(lam : ℂ)` (`lam > 0`) and
every nonreal `z`. -/
theorem tendsto_resolvent_scaledSchrodingerOp_of_le_three_nonneg {V : R3 → ℝ}
    (hV : MemRealRollnik V) (hV_int : Integrable V MeasureTheory.volume)
    (hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {σ : ℝ} (hσ3 : σ ≤ 3) :
    (∀ {lam : ℝ}, 0 < lam → ∀ x : L2R3,
      Tendsto (fun ε : ℝ ↦
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) x)
        (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent (-(lam : ℂ)) x))) ∧
    (∀ {z : ℂ}, z.im ≠ 0 → ∀ x : L2R3,
      Tendsto (fun ε : ℝ ↦
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent z x)
        (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent z x))) := by
  obtain ⟨_, hη_nn_Icc, _, _⟩ := (isScalingDistortion_iff η).mp hη
  obtain ⟨hw_pos, hW_int, hW_roll⟩ := strictPosWeight_props hV hV_int
  set W := V + strictPosWeight
  have hW_pos : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 < W x :=
    hV_nn.mono fun x hx ↦ add_pos_of_nonneg_of_pos hx (hw_pos x)
  obtain ⟨hW_neg, -⟩ :=
    tendsto_resolvent_scaledSchrodingerOp_of_le_three_pos hW_roll hW_int hW_pos hη hσ3
  have hneg : ∀ {lam : ℝ}, 0 < lam → ∀ F : L2R3,
      Tendsto (fun ε : ℝ ↦
        (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) F)
        (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent (-(lam : ℂ)) F)) := by
    intro lam hlam F
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hW_re : Tendsto (fun ε : ℝ ↦
        (⟪F, ((-freeNegLaplacian.resolvent (-(lam : ℂ))) -
          (-(scaledSchrodingerOpTotal η σ W hW_roll.memRollnikPlusLInfty ε).resolvent
            (-(lam : ℂ)))) F⟫_ℂ).re) (𝓝[>] 0) (𝓝 0) := by
      have hsub := ((hW_neg hlam F).sub
        (tendsto_const_nhds (x := freeNegLaplacian.resolvent (-(lam : ℂ)) F)))
      rw [sub_self] at hsub
      have hre_cont : Continuous (fun v : L2R3 ↦ (⟪F, v⟫_ℂ).re) :=
        Complex.continuous_re.comp ((continuous_const (y := F)).inner continuous_id)
      have hin := (hre_cont.tendsto (0 : L2R3)).comp hsub
      rw [Function.comp_def, inner_zero_right, Complex.zero_re] at hin
      exact hin.congr fun ε ↦ by
        congr 1; congr 1
        rw [sub_apply, neg_apply, neg_apply]; abel
    have hmaj : Tendsto (fun ε : ℝ ↦ Real.sqrt ((2 / lam) *
        max ((⟪F, ((-freeNegLaplacian.resolvent (-(lam : ℂ))) -
          (-(scaledSchrodingerOpTotal η σ W hW_roll.memRollnikPlusLInfty ε).resolvent
            (-(lam : ℂ)))) F⟫_ℂ).re) 0)) (𝓝[>] 0) (𝓝 0) := by
      have hm0 := hW_re.max (tendsto_const_nhds (x := (0 : ℝ)))
      rw [max_self] at hm0
      have hmul0 := hm0.const_mul (2 / lam)
      rw [mul_zero] at hmul0
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hmul0
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun _ ↦ rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    rw [scaledSchrodingerOpTotal_of_pos η σ V _ hε.1,
      scaledSchrodingerOpTotal_of_pos η σ W _ hε.1]
    have hη_nn : 0 ≤ η ε := hη_nn_Icc ε ⟨hε.1.le, hε.2⟩
    have hsc_nn : 0 ≤ η ε / ε ^ σ := div_nonneg hη_nn (Real.rpow_pos_of_pos hε.1 σ).le
    have hVε_nn : 0 ≤ᵐ[MeasureTheory.volume] scaledPotential η σ V ε :=
      (ae_nonneg_comp_smul_r3 hV_nn (inv_ne_zero hε.1.ne')).mono fun y hy ↦ by
        rw [scaledPotential_apply]; exact mul_nonneg hsc_nn hy
    have hVW_le : scaledPotential η σ V ε ≤ᵐ[MeasureTheory.volume] scaledPotential η σ W ε :=
      ae_of_all _ fun y ↦ by
        rw [scaledPotential_apply, scaledPotential_apply]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (hw_pos (ε⁻¹ • y)).le) hsc_nn
    have hre_le := re_inner_neg_resolvent_schrodingerFormOp_mono
      (memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty η σ hε.1)
      (memRollnikPlusLInfty_scaledPotential hW_roll.memRollnikPlusLInfty η σ hε.1)
      hVε_nn hVW_le hlam F
    have hnorm_sq := norm_neg_resolvent_schrodingerFormOp_sub_sq_le_of_ae_le
      memRollnikPlusLInfty_zero
      (memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty η σ hε.1)
      (ae_of_all _ fun _ ↦ le_rfl) hVε_nn hlam F
    rw [schrodingerFormOp_zero] at hnorm_sq
    set H_V := scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε.1
    set H_W := scaledSchrodingerOp η σ W hW_roll.memRollnikPlusLInfty ε hε.1
    have hrew_n : ‖H_V.resolvent (-(lam : ℂ)) F - freeNegLaplacian.resolvent (-(lam : ℂ)) F‖ =
        ‖((-freeNegLaplacian.resolvent (-(lam : ℂ))) - (-H_V.resolvent (-(lam : ℂ)))) F‖ := by
      rw [sub_apply, neg_apply, neg_apply]; congr 1; abel
    have hre_diff :
        (⟪F, ((-freeNegLaplacian.resolvent (-(lam : ℂ))) - (-H_V.resolvent (-(lam : ℂ)))) F⟫_ℂ).re ≤
        max ((⟪F, ((-freeNegLaplacian.resolvent (-(lam : ℂ))) -
          (-H_W.resolvent (-(lam : ℂ)))) F⟫_ℂ).re) 0 := by
      refine (le_of_le_of_eq ?_ rfl).trans (le_max_left _ _)
      simp only [sub_apply, inner_sub_right, Complex.sub_re, H_V, H_W, scaledSchrodingerOp_def]
      linarith
    rw [hrew_n]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (hnorm_sq.trans
        (mul_le_mul_of_nonneg_left hre_diff (by positivity))))
  refine ⟨hneg, fun {z} hz x ↦ ?_⟩
  have hz₀_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -((1 : ℝ) : ℂ) ∈ (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolventSet := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    rw [scaledSchrodingerOpTotal_of_pos η σ V _ hε.1]
    have hVε_nn : 0 ≤ᵐ[MeasureTheory.volume] scaledPotential η σ V ε :=
      (ae_nonneg_comp_smul_r3 hV_nn (inv_ne_zero hε.1.ne')).mono fun y hy ↦ by
        rw [scaledPotential_apply]
        exact mul_nonneg (div_nonneg (hη_nn_Icc ε ⟨hε.1.le, hε.2⟩)
          (Real.rpow_pos_of_pos hε.1 σ).le) hy
    exact neg_ofReal_mem_resolventSet_schrodingerFormOp_of_ae_nonneg _ hVε_nn one_pos
  exact LinearPMap.tendsto_resolvent_of_tendsto_resolvent_at
    (Eventually.of_forall (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty))
    isSelfAdjoint_freeNegLaplacian hz₀_ev (neg_ofReal_mem_resolventSet_freeNegLaplacian one_pos)
    (hneg one_pos) hz x

/-- Inverse scattering-length parameter `\alpha = -\eta'(0) / |\int_{\mathbb{R}^3} V \psi\,dx|^2`
in Theorem 3.1(ii) and Theorem 2.3(ii) (`\label{eq:thm2-def-alpha}`, `main.tex` lines 334, 432). -/
@[expose] def resonanceScatteringParam (η : ℝ → ℝ) (V : R3 → ℝ) (φ : L2R3) : ℝ :=
  -distortionSlope0 η / ‖∫ x : R3, (V x : ℂ) * resonancePsi V φ x‖ ^ 2

theorem resonanceScatteringParam_def (η : ℝ → ℝ) (V : R3 → ℝ) (φ : L2R3) :
    resonanceScatteringParam η V φ =
      -distortionSlope0 η / ‖∫ x : R3, (V x : ℂ) * resonancePsi V φ x‖ ^ 2 :=
  rfl

/-- **Theorem 3.1(ii) — norm resolvent convergence to
`pointInteractionOp α` in the `σ = 2` zero-energy resonant regime**: both at every negative shift
`-(lam : ℂ)` (`lam > 0`) with `α + √lam / (4π) ≠ 0` and at every nonreal `z ∈ ℂ \ ℝ`,
`H_ε = -\Delta + V_ε` converges in norm resolvent sense to `-\Delta_\alpha`. -/
theorem tendsto_norm_resolvent_scaledSchrodingerOp_resonance {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ)
    (hnorm : ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1) :
    let α := resonanceScatteringParam η V φ
    (∀ {lam : ℝ}, 0 < lam → α + Real.sqrt lam / (4 * Real.pi) ≠ 0 →
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(lam : ℂ) ∈ (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolventSet) ∧
      Tendsto (fun ε : ℝ ↦
        ‖(scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) -
          (pointInteractionOp α).resolvent (-(lam : ℂ))‖) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ {z : ℂ}, z.im ≠ 0 →
      Tendsto (fun ε : ℝ ↦
        ‖(scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolvent z -
          (pointInteractionOp α).resolvent z‖) (𝓝[>] 0) (𝓝 0)) := by
  intro α
  obtain ⟨_, hη_nn_Icc, _, _⟩ := (isScalingDistortion_iff η).mp hη
  have hV_int := integrable_of_integrable_one_add_norm_mul hV_w
  set v := potSqrtL2 V hV_int
  set u := potSignedSqrtL2 V hV_int
  set J := potSignCLM V hV.aestronglyMeasurable
  have hvφ_eq : ‖⟪v, φ⟫_ℂ‖ = ‖∫ x : R3, (V x : ℂ) * resonancePsi V φ x‖ := by
    rw [inner_potSqrtL2_eq_integral hV_int φ, integral_potMul_resonancePsi hV hV_int hres.2.1,
      norm_neg]
  have hvφ_ne : ‖⟪v, φ⟫_ℂ‖ ≠ 0 := by
    rw [norm_ne_zero_iff, inner_potSqrtL2_eq_integral hV_int φ]
    exact (not_memLp_resonancePsi_iff_integral_ne_zero hV_w φ).mp hres.2.2.2
  set S : ℝ := ‖⟪v, φ⟫_ℂ‖ ^ 2
  have hS_pos : 0 < S := sq_pos_of_ne_zero hvφ_ne
  have hα_eq : α = -distortionSlope0 η / S := by
    dsimp only [α, resonanceScatteringParam, S]; rw [← hvφ_eq]
  have hneg : ∀ {lam : ℝ}, 0 < lam → α + Real.sqrt lam / (4 * Real.pi) ≠ 0 →
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(lam : ℂ) ∈ (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolventSet) ∧
      Tendsto (fun ε : ℝ ↦
        ‖(scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) -
          (pointInteractionOp α).resolvent (-(lam : ℂ))‖) (𝓝[>] 0) (𝓝 0) := by
    intro lam hlam hden
    set κ : ℝ := distortionSlope0 η - (Real.sqrt lam / (4 * Real.pi)) * S
    have hκ_eq : κ = -S * (α + Real.sqrt lam / (4 * Real.pi)) := by
      dsimp only [κ]; rw [hα_eq]; field_simp [hS_pos.ne']; ring
    have hκ_ne : κ ≠ 0 := by rw [hκ_eq]; exact mul_ne_zero (neg_ne_zero.mpr hS_pos.ne') hden
    obtain ⟨hunit_ev, hF_tend⟩ := tendsto_opFeps_resonance hV hV_w hη hres hnorm hlam hκ_ne
    set G := greenKernelL2 lam hlam
    have hlim_prod : (opAlim V hV_int lam hlam).comp
        ((((κ⁻¹ : ℝ) : ℂ) • ketBra φ (J φ)).comp (opClim V hV_int lam hlam)) =
        -((((α + Real.sqrt lam / (4 * Real.pi))⁻¹ : ℝ) : ℂ) • ketBra G G) := by
      ext h : 1
      have hJu : ⟪J φ, potSignedSqrtL2 V hV_int⟫_ℂ = conj ⟪potSqrtL2 V hV_int, φ⟫_ℂ :=
        inner_potSignCLM_potSignedSqrtL2 hV_int φ
      have hmul_S : ⟪potSqrtL2 V hV_int, φ⟫_ℂ * conj ⟪potSqrtL2 V hV_int, φ⟫_ℂ = (S : ℂ) := by
        simpa [S, v, Complex.ofReal_pow] using Complex.mul_conj' ⟪potSqrtL2 V hV_int, φ⟫_ℂ
      have hsc_eq : ((κ⁻¹ : ℝ) : ℂ) * (S : ℂ) =
          -(((α + Real.sqrt lam / (4 * Real.pi))⁻¹ : ℝ) : ℂ) := by
        have hr : κ⁻¹ * S = -(α + Real.sqrt lam / (4 * Real.pi))⁻¹ := by
          rw [hκ_eq]; field_simp [hS_pos.ne', hden]
        exact_mod_cast hr
      simp only [opAlim_def, opClim_def, ContinuousLinearMap.comp_apply, _root_.smul_apply,
        ketBra_apply, map_smul, smul_smul, ← neg_smul]
      rw [hJu]
      congr 1; linear_combination ((κ⁻¹ : ℝ) : ℂ) * ⟪G, h⟫_ℂ * hmul_S + ⟪G, h⟫_ℂ * hsc_eq
    have hcomp := tendsto_comp₃_opNorm (tendsto_opAeps hV_int hlam) hF_tend
      (tendsto_opCeps hV_int hlam)
    rw [hlim_prod] at hcomp
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(lam : ℂ) ∈ (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolventSet ∧
        (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolvent (-(lam : ℂ)) -
          (pointInteractionOp α).resolvent (-(lam : ℂ)) =
            (opAeps V hV_int lam hlam ε).comp
              ((opFeps η 2 V hV lam hlam.le ε).comp (opCeps V hV_int lam hlam ε)) -
            (-((((α + Real.sqrt lam / (4 * Real.pi))⁻¹ : ℝ) : ℂ) • ketBra G G)) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hunit_ev] with ε hε hTu
      rw [scaledSchrodingerOpTotal_of_pos η 2 V _ hε.1]
      have hm : max ε 0 = ε := max_eq_left hε.1.le
      simp only [hm] at hTu
      have hkk := konnoKuroda_iff_and_resolvent_eq hV hV_int η 2 hε.1
        (hη_nn_Icc ε ⟨hε.1.le, hε.2⟩) hlam
      refine ⟨hkk.1.mpr hTu, ?_⟩
      have hd := (resolvent_eq_of_neg_sub (hkk.2 hTu)).2
      rw [resolvent_pointInteractionOp_neg α hlam hden]
      ext F : 1
      simp only [sub_apply, neg_apply, add_apply, _root_.smul_apply, ketBra_apply,
        pointInteractionNegResolvent_apply, hd, G]
      abel
    refine ⟨hev.mono fun _ h ↦ h.1, ?_⟩
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp hcomp
    refine hn.congr' ?_
    filter_upwards [hev] with ε hε
    rw [← hε.2]
  refine ⟨hneg, fun {z} hz ↦ ?_⟩
  set lam₀ : ℝ := (4 * Real.pi * |α| + 1) ^ 2
  have hlam₀ : 0 < lam₀ := by positivity
  have hden₀ : α + Real.sqrt lam₀ / (4 * Real.pi) ≠ 0 := by
    rw [Real.sqrt_sq (by positivity)]
    have hdiv : (4 * Real.pi * |α| + 1) / (4 * Real.pi) = |α| + 1 / (4 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
    rw [hdiv]
    exact (by linarith [neg_abs_le α, div_pos one_pos (by positivity : 0 < 4 * Real.pi)] :
      0 < α + (|α| + 1 / (4 * Real.pi))).ne'
  obtain ⟨hz₀_ev, hconv₀⟩ := hneg hlam₀ hden₀
  exact LinearPMap.tendsto_norm_resolvent_of_tendsto_norm_resolvent_at
    (Eventually.of_forall (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty))
    (isSelfAdjoint_pointInteractionOp α) hz₀_ev
    (neg_ofReal_mem_resolventSet_pointInteractionOp α hlam₀ hden₀) hconv₀ hz

/-! ### Section 2: Remark 3.6 — Super-Colombeau (`σ > 3`) Divergence -/

/-- **Remark 3.6**: for every super-Colombeau scaling exponent `σ > 3`,
shift `lam > 0`, and distortion `η`, there exist a nonzero non-negative potential
`V ∈ ℛ ∩ L¹(ℝ³)` and a nonzero vector `f ∈ L²(ℝ³)` such that `‖F_ε^(λ) f‖_{L²} → +∞` as `ε → 0+`. -/
theorem exists_opFeps_norm_tendsto_atTop_of_gt_three {η : ℝ → ℝ} (hη : IsScalingDistortion η)
    {σ : ℝ} (hσ : 3 < σ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (V : R3 → ℝ) (hV : MemRealRollnik V),
      Integrable V MeasureTheory.volume ∧
      (∀ x : R3, 0 ≤ V x) ∧
      ¬ (V =ᵐ[MeasureTheory.volume] 0) ∧
      ∃ f : L2R3, f ≠ 0 ∧
        Tendsto (fun ε : ℝ ↦ ‖opFeps η σ V hV lam hlam.le ε f‖) (𝓝[>] 0) atTop := by
  obtain ⟨_, hη_nn_Icc, _, _⟩ := (isScalingDistortion_iff η).mp hη
  let V : R3 → ℝ := (Metric.ball (0 : R3) 1).indicator fun _ ↦ 1
  have hV_int : Integrable V MeasureTheory.volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hV_lp : MemLp V (ENNReal.ofReal (3 / 2)) MeasureTheory.volume := by
    rw [← integrable_norm_rpow_iff hV_int.aestronglyMeasurable (by positivity)
      ENNReal.ofReal_ne_top]
    refine hV_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [V]
    rw [ENNReal.toReal_ofReal (by positivity)]
    by_cases hx : x ∈ Metric.ball (0 : R3) 1
    · simp [hx]
    · simp [hx, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hV : MemRealRollnik V := memRealRollnik_of_memLp_three_halves hV_lp
  have hV_nn (x : R3) : 0 ≤ V x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hV_ne0 : ¬ (V =ᵐ[MeasureTheory.volume] 0) := by
    intro h0
    have hint0 : (∫ x : R3, V x) = 0 := integral_eq_zero_of_ae h0
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)] at hint0
    linarith [Real.pi_pos]
  let x₀ : R3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ))
  have hx₀_ge3 : 3 ≤ ‖x₀‖ := by
    have hsq : (3 : ℝ) ^ 2 ≤ ‖x₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin 3, ‖x₀ i‖ ^ 2 = (4 : ℝ) := fun _ ↦ by
        change ‖(2 : ℝ)‖ ^ 2 = 4; norm_num
      simp_rw [h1]; norm_num
    nlinarith [norm_nonneg x₀]
  let f : L2R3 := indicatorConstLp 2 (s := Metric.ball x₀ 1) measurableSet_ball
    (measure_ball_lt_top (x := x₀) (r := 1)).ne (1 : ℂ)
  have hf_pos : 0 < ‖f‖ := by
    dsimp only [f]
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      norm_one, one_mul, Measure.real_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hBf0 {μ : ℝ} (hμ : 0 ≤ μ) : birmanSchwingerOp V hV μ hμ f = 0 := by
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_birmanSchwingerKernel hV hμ) f,
      Lp.coeFn_zero ℂ 2 MeasureTheory.volume] with x hBx h0x
    rw [birmanSchwingerOp_def, hBx, h0x, Pi.zero_apply]
    refine integral_eq_zero_of_ae ?_
    have hf_ae : (f : R3 → ℂ) =ᵐ[MeasureTheory.volume]
        (Metric.ball x₀ 1).indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hf_ae] with y hfy
    rw [Pi.zero_apply, hfy]
    by_cases hy : y ∈ Metric.ball x₀ 1
    · rw [Set.indicator_of_mem hy, mul_one, birmanSchwingerKernel_apply]
      have hy_out : y ∉ Metric.ball (0 : R3) 1 := by
        rw [mem_ball_iff_norm] at hy; rw [mem_ball_zero_iff]; push Not
        have htri : ‖x₀‖ ≤ ‖y - x₀‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using (norm_add_le (x₀ - y) y).trans_eq
            (by rw [norm_sub_rev, add_comm])
        linarith [hx₀_ge3]
      have hv0 : potSqrt V y = 0 := by
        dsimp only [V]; rw [potSqrt_apply, Set.indicator_of_notMem hy_out]; simp
      rw [hv0, mul_zero, Complex.ofReal_zero]
    · simp [Set.indicator_of_notMem hy]
  refine ⟨V, hV, hV_int, hV_nn, hV_ne0, f, norm_pos_iff.mp hf_pos, ?_⟩
  have hη_gt : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤ η ε :=
    (hη.tendsto_nhdsGT_zero.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono
      fun _ h ↦ h.le
  have hrp_top : Tendsto (fun ε : ℝ ↦ ε ^ (3 - σ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith : 3 - σ < 0)
  have hmaj_top : Tendsto (fun ε : ℝ ↦ ((1 / 2 : ℝ) * ‖f‖) * ε ^ (3 - σ)) (𝓝[>] 0) atTop :=
    hrp_top.const_mul_atTop (by positivity)
  refine Filter.tendsto_atTop_mono' _ ?_ hmaj_top
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hη_gt] with ε hε hη_ge
  have hm : max ε 0 = ε := max_eq_left hε.1.le
  have hη_nn : 0 ≤ η ε := hη_nn_Icc ε ⟨hε.1.le, hε.2⟩
  have hVε_nn : 0 ≤ᵐ[MeasureTheory.volume] scaledPotential η σ V ε :=
    ae_of_all _ fun y ↦ by
      rw [scaledPotential_apply]
      exact mul_nonneg (div_nonneg hη_nn (Real.rpow_pos_of_pos hε.1 σ).le) (hV_nn _)
  have hres_ε := neg_ofReal_mem_resolventSet_schrodingerFormOp_of_ae_nonneg
    (memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty η σ hε.1) hVε_nn hlam
  have hTu : IsUnit ((1 : L2R3 →L[ℂ] L2R3) + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
      birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity)) :=
    (konnoKuroda_iff_and_resolvent_eq hV hV_int η σ hε.1 hη_nn hlam).1.mp hres_ε
  set Tε := (1 : L2R3 →L[ℂ] L2R3) + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
    birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity)
  have hTf : Tε f = f := by
    dsimp only [Tε]; rw [add_apply, one_apply_eq_self, _root_.smul_apply, hBf0, smul_zero, add_zero]
  have hinv_f : Ring.inverse Tε f = f := by
    conv_lhs => rw [← hTf]
    change (Ring.inverse Tε * Tε) f = f
    rw [Ring.inverse_mul_cancel _ hTu, one_apply_eq_self]
  have hFf : opFeps η σ V hV lam hlam.le ε f = ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • f := by
    rw [opFeps_def]; simp only [hm]
    change (((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • Ring.inverse Tε) f = _
    rw [_root_.smul_apply, hinv_f]
  rw [hFf, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hε.1 _).le hη_nn)]
  have hle := mul_le_mul_of_nonneg_left hη_ge (Real.rpow_pos_of_pos hε.1 (3 - σ)).le
  nlinarith [mul_le_mul_of_nonneg_right hle hf_pos.le]

end Papers.arxiv_2209_07207
