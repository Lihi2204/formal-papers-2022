module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.Semigroup
public import Papers.arxiv_2205_04337.FaedoGalerkin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Repaired Theorem 1, Uniqueness, Continuous Dependence, and Incompatible Initial Data

Section 2 (Theorem 1) of `arXiv:2205.04337v1` under standard Lean axioms:
1. Initial-data compatibility predicate `IsCompatibleInitialData P V₀`
   (`V₀ ∈ range (energySpaceToPhase P)`, equivalently `(W2.1a)–(W2.1b)` hold at `t = 0`),
   together with the explicit incompatible datum `incompatibleInitialData P` and disproof
   `not_exists_isWeakSolution_incompatible`.
2. Weak-solution existence for all compatible data (`isWeakSolution_porousOrbit`,
   `exists_isWeakSolution_iff_compatible`) via an `L²(0, T; H₀¹)` microtemperature lift extended
   continuously from `porousGeneratorDomain P` to `EnergySpace P`.
3. Uniqueness (`weakSolution_unique`, `eqOn_porousOrbit_of_isWeakSolution`) and continuous
   dependence (`energy_sub_le_of_isWeakSolution`, `exists_norm_sub_le_of_isWeakSolution`)
   on `[0, T]`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Stationary DAE compatibility predicate for initial data `V₀ ∈ PhaseSpaceH P.l`. -/
@[expose] def IsCompatibleInitialData (P : PorousCoefficients) (V₀ : PhaseSpaceH P.l) : Prop :=
  V₀ ∈ Set.range (energySpaceToPhase P)

theorem isCompatibleInitialData_iff (P : PorousCoefficients) (V₀ : PhaseSpaceH P.l) :
    IsCompatibleInitialData P V₀ ↔
      WeakEq1 P V₀.1 V₀.2.2.1 V₀.2.2.2.1 ∧
        WeakEq2Dist P V₀.1 V₀.2.2.1 V₀.2.2.2.1 V₀.2.2.2.2 := by
  refine ⟨fun ⟨X, hX⟩ ↦ hX ▸ weakEq1_and_weakEq2Dist_energySpaceToPhase P X, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨U, ⟨hU, hz, hφ⟩, -⟩ := existsUnique_h20_of_weakEq1_and_weakEq2Dist P h1 h2
  exact ⟨⟨U, V₀.2.1, V₀.2.2.2.2⟩, by rw [energySpaceToPhase_apply, hU, ← hz, ← hφ]⟩

/-- Explicit incompatible initial datum `(sineModeH10 P 0, 0, 0, 0, 0) ∈ PhaseSpaceH P.l`. -/
@[expose] def incompatibleInitialData (P : PorousCoefficients) : PhaseSpaceH P.l :=
  (sineModeH10 P 0, 0, 0, 0, 0)

theorem incompatibleInitialData_def (P : PorousCoefficients) :
    incompatibleInitialData P = (sineModeH10 P 0, 0, 0, 0, 0) := rfl

/-- `incompatibleInitialData P` violates `IsCompatibleInitialData P`. -/
theorem not_isCompatibleInitialData_incompatible (P : PorousCoefficients) :
    ¬IsCompatibleInitialData P (incompatibleInitialData P) := by
  rw [isCompatibleInitialData_iff, incompatibleInitialData_def]; rintro ⟨h1, -⟩
  have heq := h1 (sineModeH10 P 0)
  dsimp only at heq
  rw [map_zero, inner_zero_left, inner_zero_left, mul_zero, mul_zero, zero_add, add_zero,
    real_inner_self_eq_norm_sq] at heq
  have hg : h10GradL P.l (sineModeH10 P 0) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left P.μ_pos.ne'))
  have hz : sineModeH10 P 0 = 0 :=
    h10GradL_injective P.l_pos (hg.trans (map_zero (h10GradL P.l)).symm)
  rw [sineModeH10_apply] at hz
  exact sineModeH20_ne_zero P 0 (h20ToH10L_injective P.l (hz.trans (map_zero _).symm))

private theorem strong_microtemp_bound (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    (X₀ : porousGeneratorDomain P) :
    ∃ w : ℝ → BeamH10 P.l, ContinuousOn w (Ici 0) ∧
      (∀ t ≥ 0, h10ValL P.l (w t) = (porousOrbit P X₀.1 t).w) ∧
      min P.κ P.k * (∫ s in Ioo 0 T, ‖w s‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖X₀.1‖ ^ 2 := by
  obtain ⟨u, v, z, φ, w, z_t, φ_t, w_t, hsol, hw_cont, htraj⟩ :=
    exists_strongVariationalSolution_of_mem_domain P X₀.2
  have hw_eq : ∀ s ≥ 0, h10ValL P.l (w s) = (porousOrbit P X₀.1 s).w := fun s hs ↦ by
    have h := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.2) (htraj s hs)
    rwa [strongPhaseTrajectory_apply, energySpaceToPhase_apply] at h
  have hwc := hw_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
  have hEc : ContinuousOn (fun s ↦ energy P (strongPhaseTrajectory P u v z φ w s)) (Icc 0 T) :=
    (((((porousOrbit_continuousOn P X₀.1).mono Icc_subset_Ici_self).norm).pow 2).const_mul
      (1 / 2 : ℝ)).congr fun s hs ↦ by
      change _ = (1 / 2 : ℝ) * ‖porousOrbit P X₀.1 s‖ ^ 2
      rw [htraj s hs.1, energy_energySpaceToPhase_eq_half_norm_sq]
  have h1i : IntervalIntegrable (fun s ↦ ‖h10GradL P.l (w s)‖ ^ 2) volume 0 T :=
    (((h10GradL P.l).continuous.comp_continuousOn hwc).norm.pow 2).intervalIntegrable_of_Icc
      (μ := volume) hT.le
  have h2i : IntervalIntegrable (fun s ↦ ‖h10ValL P.l (w s)‖ ^ 2) volume 0 T :=
    (((h10ValL P.l).continuous.comp_continuousOn hwc).norm.pow 2).intervalIntegrable_of_Icc
      (μ := volume) hT.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hEc
    (fun s hs ↦ (hasDerivWithinAt_energy_of_strongVariational P hsol hs.1.le).mono
      (Ioi_subset_Ici hs.1.le)) ((h1i.const_mul (-P.κ)).sub (h2i.const_mul P.k))
  rw [intervalIntegral.integral_sub (h1i.const_mul (-P.κ)) (h2i.const_mul P.k),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, htraj T hT.le,
    htraj 0 le_rfl, porousOrbit_zero, energy_energySpaceToPhase_eq_half_norm_sq,
    energy_energySpaceToPhase_eq_half_norm_sq] at hftc
  have hadd : (∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2) =
      (∫ s in (0 : ℝ)..T, ‖h10ValL P.l (w s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..T, ‖h10GradL P.l (w s)‖ ^ 2 := by
    rw [← intervalIntegral.integral_add h2i h1i]
    exact intervalIntegral.integral_congr fun s _ ↦ norm_h10_sq_eq (w s)
  refine ⟨w, hw_cont, hw_eq, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le, hadd, mul_add]
  have hI1 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖h10GradL P.l (w s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) hT.le fun s _ ↦ sq_nonneg _
  have hI2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖h10ValL P.l (w s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) hT.le fun s _ ↦ sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left P.κ P.k) hI1,
    mul_le_mul_of_nonneg_right (min_le_right P.κ P.k) hI2, sq_nonneg ‖porousOrbit P X₀.1 T‖]

private def microtempLiftDomL (P : PorousCoefficients) {T : ℝ} (hT : 0 < T) :
    porousGeneratorDomain P →L[ℝ] Lp (BeamH10 P.l) 2 (volume.restrict (Ioo 0 T)) :=
  let μT := volume.restrict (Ioo 0 T)
  have hmem : ∀ X : porousGeneratorDomain P,
      MemLp (strong_microtemp_bound P hT X).choose 2 μT := fun X ↦
    ((strong_microtemp_bound P hT X).choose_spec.1.mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0))
        |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hae : ∀ X : porousGeneratorDomain P, ∀ᵐ s ∂μT,
      h10ValL P.l ((hmem X).toLp _ s) = (porousOrbit P X.1 s).w := fun X ↦ by
    filter_upwards [(hmem X).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s hs hI
    rw [hs]; exact (strong_microtemp_bound P hT X).choose_spec.2.1 s hI.1.le
  LinearMap.mkContinuous
    { toFun := fun X ↦ (hmem X).toLp _
      map_add' := fun X Y ↦ Lp.ext (by
        filter_upwards [hae (X + Y), hae X, hae Y, Lp.coeFn_add ((hmem X).toLp _) ((hmem Y).toLp _)]
          with s hXY hX hY hadd
        apply h10ValL_injective P.l; rw [hXY, hadd, Pi.add_apply, map_add, hX, hY]
        change (porousOrbit P (X.1 + Y.1) s).w = _; rw [porousOrbit_def, map_add]; rfl)
      map_smul' := fun c X ↦ Lp.ext (by
        filter_upwards [hae (c • X), hae X, Lp.coeFn_smul c ((hmem X).toLp _)] with s hcX hX hsm
        apply h10ValL_injective P.l; rw [RingHom.id_apply, hcX, hsm, Pi.smul_apply, map_smul, hX]
        change (porousOrbit P (c • X.1) s).w = _; rw [porousOrbit_def, map_smul]; rfl) }
    (Real.sqrt (1 / (2 * min P.κ P.k)))
    (fun X ↦ by
      have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
      have hbnd := (strong_microtemp_bound P hT X).choose_spec.2.2
      let I := ∫ s in Ioo 0 T, ‖(strong_microtemp_bound P hT X).choose s‖ ^ 2
      have hn : ‖(hmem X).toLp _‖ ^ 2 = I := (hmem X).norm_toLp_sq
      have hsq : ‖(hmem X).toLp _‖ ^ 2 ≤ (1 / (2 * min P.κ P.k)) * ‖X‖ ^ 2 := by
        rw [hn, one_div_mul_eq_div, le_div_iff₀ (mul_pos two_pos hmin)]
        exact (by linarith [hbnd] : I * (2 * min P.κ P.k) ≤ (1 / 2) * ‖X.1‖ ^ 2 * 2).trans_eq
          (by change _ = ‖X.1‖ ^ 2; ring)
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at hrt)

private theorem exists_porousOrbit_microtemp_lift (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    (X₀ : EnergySpace P) :
    ∃ W_lp : Lp (BeamH10 P.l) 2 (volume.restrict (Ioo 0 T)),
      ∀ᵐ s ∂volume.restrict (Ioo 0 T), h10ValL P.l (W_lp s) = (porousOrbit P X₀ s).w := by
  let μT := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μT := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hdense : DenseRange (porousGeneratorDomain P).subtypeL := by
    change Dense (Set.range (porousGeneratorDomain P).subtype)
    rw [Submodule.coe_subtype, Subtype.range_val]; exact dense_porousGeneratorDomain P
  have hind : IsUniformInducing (porousGeneratorDomain P).subtypeL :=
    (show Isometry (porousGeneratorDomain P).subtypeL from fun _ _ ↦ rfl).isUniformInducing
  let liftL := (microtempLiftDomL P hT).extend (porousGeneratorDomain P).subtypeL
  let W_lp : Lp (BeamH10 P.l) 2 μT := liftL X₀
  have hmemW : ∀ X : EnergySpace P, MemLp (fun s ↦ (porousOrbit P X s).w) 2 μT := fun X ↦
    (((energySpaceWL P).continuous.comp_continuousOn
      ((porousOrbit_continuousOn P X).mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0))).congr
      fun _ _ ↦ (energySpaceWL_apply P _).symm).memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
  let orbW : EnergySpace P →L[ℝ] Lp (BeamL2 P.l) 2 μT :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ (hmemW X).toLp _
        map_add' := fun X Y ↦ Lp.ext (by
          filter_upwards [(hmemW (X + Y)).coeFn_toLp, (hmemW X).coeFn_toLp, (hmemW Y).coeFn_toLp,
            Lp.coeFn_add ((hmemW X).toLp _) ((hmemW Y).toLp _)] with s hXY hX hY hadd
          rw [hXY, hadd, Pi.add_apply, hX, hY]; rw [porousOrbit_def, map_add]; rfl)
        map_smul' := fun c X ↦ Lp.ext (by
          filter_upwards [(hmemW (c • X)).coeFn_toLp, (hmemW X).coeFn_toLp,
            Lp.coeFn_smul c ((hmemW X).toLp _)] with s hcX hX hsm
          rw [RingHom.id_apply, hcX, hsm, Pi.smul_apply, hX]; rw [porousOrbit_def, map_smul]; rfl) }
      (volume.real (Ioo 0 T) ^ (2 : ℝ)⁻¹ * ‖energySpaceWL P‖)
      (fun X ↦ ((hmemW X).norm_toLp_le_measureReal_rpow_mul ENNReal.ofNat_ne_top
        measure_Ioo_lt_top.ne (Eventually.of_forall fun s ↦ by
          rw [← energySpaceWL_apply P]
          exact ((energySpaceWL P).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_porousOrbit_le P X s) (norm_nonneg _)))).trans_eq
            (by rw [ENNReal.toReal_ofNat, mul_assoc]))
  have hEqX : (h10ValL P.l).compLpL 2 μT W_lp = orbW X₀ :=
    closure_minimal (fun _ hX ↦ by
      let X : porousGeneratorDomain P := ⟨_, hX⟩
      change (h10ValL P.l).compLpL 2 μT (liftL X.1) = orbW X.1
      rw [show liftL X.1 = microtempLiftDomL P hT X from
        ContinuousLinearMap.extend_eq _ hdense hind X]
      apply Lp.ext
      have hmemX : MemLp (strong_microtemp_bound P hT X).choose 2 μT :=
        ((strong_microtemp_bound P hT X).choose_spec.1.mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)).memLp_restrict_of_subset_isCompact
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have hcoeD : (microtempLiftDomL P hT X : Lp (BeamH10 P.l) 2 μT) =ᵐ[μT]
          (strong_microtemp_bound P hT X).choose := hmemX.coeFn_toLp
      have hcoeO : (orbW X.1 : Lp (BeamL2 P.l) 2 μT) =ᵐ[μT] fun s ↦ (porousOrbit P X.1 s).w :=
        (hmemW X.1).coeFn_toLp
      filter_upwards [(h10ValL P.l).coeFn_compLpL (microtempLiftDomL P hT X), hcoeD,
        ae_restrict_mem measurableSet_Ioo, hcoeO] with s hs1 hs2 hI hs3
      rw [hs1, hs3, hs2]; exact (strong_microtemp_bound P hT X).choose_spec.2.1 s hI.1.le)
    (isClosed_eq (((h10ValL P.l).compLpL 2 μT).comp liftL).continuous orbW.continuous)
    (dense_porousGeneratorDomain P X₀)
  refine ⟨W_lp, ?_⟩
  have hcoeO0 : (orbW X₀ : Lp (BeamL2 P.l) 2 μT) =ᵐ[μT] fun s ↦ (porousOrbit P X₀ s).w :=
    (hmemW X₀).coeFn_toLp
  filter_upwards [(h10ValL P.l).coeFn_compLpL W_lp, Lp.ext_iff.mp hEqX, hcoeO0] with s hs1 hs2 hs3
  rw [← hs1, hs2, hs3]

private lemma porousOrbit_kinematic_u (P : PorousCoefficients) {T : ℝ} {X₀ : EnergySpace P}
    (hmild : TauCeti.Semigroups.IsMildSolution (porousGenerator P) X₀ (porousOrbit P X₀))
    (horb_int : ∀ {t : ℝ}, t ∈ Icc 0 T → IntervalIntegrable (porousOrbit P X₀) volume 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (energySpaceToPhase P (porousOrbit P X₀ t)).1 =
      (energySpaceToPhase P (porousOrbit P X₀ 0)).1 +
        ∫ s in (0 : ℝ)..t, (energySpaceToPhase P (porousOrbit P X₀ s)).2.1 := by
  let Yt : porousGeneratorDomain P := ⟨_, hmild.integral_mem_domain ht.1⟩
  have hu : domainVelH20 P Yt = (porousOrbit P X₀ t).u - X₀.u := by
    have hAY := congrArg EnergySpace.u (hmild.map_integral_eq_sub ht.1)
    rwa [porousGenerator_apply] at hAY
  have hv := ((energySpaceVL P).intervalIntegral_comp_comm (horb_int ht)).symm
  have hiv : (∫ s in (0 : ℝ)..t, (energySpaceToPhase P (porousOrbit P X₀ s)).2.1) =
      ∫ s in (0 : ℝ)..t, energySpaceVL P (porousOrbit P X₀ s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [energySpaceToPhase_apply, energySpaceVL_apply]
  rw [energySpaceToPhase_apply, energySpaceToPhase_apply, porousOrbit_zero, hiv, ← hv,
    intervalIntegral.integral_of_le ht.1, energySpaceVL_apply,
    ← h20ToH10L_domainVelH20 P Yt, hu, map_sub]
  abel

private lemma porousOrbit_kinematic_ut (P : PorousCoefficients) {T : ℝ} {X₀ : EnergySpace P}
    (hmild : TauCeti.Semigroups.IsMildSolution (porousGenerator P) X₀ (porousOrbit P X₀))
    (horb_int : ∀ {t : ℝ}, t ∈ Icc 0 T → IntervalIntegrable (porousOrbit P X₀) volume 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    h10ValL P.l (energySpaceToPhase P (porousOrbit P X₀ t)).2.1 =
      h10ValL P.l (energySpaceToPhase P (porousOrbit P X₀ 0)).2.1 +
        ∫ s in (0 : ℝ)..t, (energySpaceToPhase P (porousOrbit P X₀ s)).2.2.1 := by
  let Yt : porousGeneratorDomain P := ⟨_, hmild.integral_mem_domain ht.1⟩
  have hv_dom : domainAccelH10 P Yt = (porousOrbit P X₀ t).v - X₀.v := by
    have hAY := congrArg EnergySpace.v (hmild.map_integral_eq_sub ht.1)
    rwa [porousGenerator_apply] at hAY
  let uwL : EnergySpace P →L[ℝ] BeamH20 P.l × BeamL2 P.l :=
    (energySpaceUL P).prod (energySpaceWL P)
  let zL := (daeAccelL P).comp uwL
  have hz := (zL.intervalIntegral_comp_comm (horb_int ht)).symm
  have hiz : (∫ s in (0 : ℝ)..t, (energySpaceToPhase P (porousOrbit P X₀ s)).2.2.1) =
      ∫ s in (0 : ℝ)..t, zL (porousOrbit P X₀ s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [energySpaceToPhase_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, energySpaceUL_apply, energySpaceWL_apply]
  rw [energySpaceToPhase_apply, energySpaceToPhase_apply, porousOrbit_zero, hiz, ← hz,
    intervalIntegral.integral_of_le ht.1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, energySpaceUL_apply, energySpaceWL_apply,
    ← h10ValL_domainAccelH10 P Yt, hv_dom, map_sub]
  abel

private lemma porousOrbit_weakEq3 (P : PorousCoefficients) {T : ℝ} {X₀ : EnergySpace P}
    (hmild : TauCeti.Semigroups.IsMildSolution (porousGenerator P) X₀ (porousOrbit P X₀))
    (horb_int : ∀ {t : ℝ}, t ∈ Icc 0 T → IntervalIntegrable (porousOrbit P X₀) volume 0 t)
    {W_lp : Lp (BeamH10 P.l) 2 (volume.restrict (Ioo 0 T))}
    (hval_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T), h10ValL P.l (W_lp s) = (porousOrbit P X₀ s).w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (w_bar : BeamH10 P.l) :
    P.α * ⟪(energySpaceToPhase P (porousOrbit P X₀ t)).2.2.2.2 -
        (energySpaceToPhase P (porousOrbit P X₀ 0)).2.2.2.2, h10ValL P.l w_bar⟫_ℝ +
      P.κ * (∫ s in (0 : ℝ)..t, ⟪h10GradL P.l (W_lp s), h10GradL P.l w_bar⟫_ℝ) +
      P.d * ⟪h10GradL P.l ((energySpaceToPhase P (porousOrbit P X₀ t)).2.2.2.1 -
        (energySpaceToPhase P (porousOrbit P X₀ 0)).2.2.2.1), h10ValL P.l w_bar⟫_ℝ +
      P.k * (∫ s in (0 : ℝ)..t,
        ⟪(energySpaceToPhase P (porousOrbit P X₀ s)).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let Yt : porousGeneratorDomain P := ⟨_, hmild.integral_mem_domain ht.1⟩
  have hAY := hmild.map_integral_eq_sub ht.1
  have hu : domainVelH20 P Yt = (porousOrbit P X₀ t).u - X₀.u := by
    have h := congrArg EnergySpace.u hAY; rwa [porousGenerator_apply] at h
  have hw_r : domainTempRate P Yt = (porousOrbit P X₀ t).w - X₀.w := by
    have h := congrArg EnergySpace.w hAY; rwa [porousGenerator_apply] at h
  have hw_int : IntervalIntegrable W_lp volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((Lp.memLp W_lp).integrableOn_of_subset one_le_two (Ioo_subset_Ioo le_rfl ht.2)
        measure_Ioo_lt_top.ne)
  have hYw : (Yt : EnergySpace P).w = ∫ s in (0 : ℝ)..t, (porousOrbit P X₀ s).w := by
    have hcomm := (energySpaceWL P).intervalIntegral_comp_comm (horb_int ht)
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1] at hcomm
    have hcoe : (Yt : EnergySpace P).w = energySpaceWL P (∫ s in Ioc 0 t, porousOrbit P X₀ s) :=
      (energySpaceWL_apply P _).symm
    rw [hcoe, ← hcomm, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ energySpaceWL_apply P _)
  have hW_eq : h20ToH10L P.l (domainTempH20 P Yt) = ∫ s in (0 : ℝ)..t, W_lp s := by
    apply h10ValL_injective P.l
    have hcomm := (h10ValL P.l).intervalIntegral_comp_comm hw_int
    change (∫ s in (0 : ℝ)..t, h10ValL P.l (W_lp s)) = h10ValL P.l (∫ s in (0 : ℝ)..t, W_lp s)
      at hcomm
    rw [← h20ValL_apply, h20ValL_domainTempH20, hYw, ← hcomm,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hae' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl) hval_ae
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mp hae'] with s hs hI
    exact (hs hI).symm
  have he3 := weakEq3_of_domain P Yt w_bar
  have hφ_sub : daePhiL P (domainVelH20 P Yt, domainTempRate P Yt) =
      daePhiL P ((porousOrbit P X₀ t).u, (porousOrbit P X₀ t).w) - daePhiL P (X₀.u, X₀.w) := by
    rw [hu, hw_r, show ((porousOrbit P X₀ t).u - X₀.u, (porousOrbit P X₀ t).w - X₀.w) =
      ((porousOrbit P X₀ t).u, (porousOrbit P X₀ t).w) - (X₀.u, X₀.w) from rfl, map_sub]
  have hInt1 : ⟪h10GradL P.l (h20ToH10L P.l (domainTempH20 P Yt)), h10GradL P.l w_bar⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪h10GradL P.l (W_lp s), h10GradL P.l w_bar⟫_ℝ := by
    rw [hW_eq]
    have hcomm :=
      (((innerSL ℝ (h10GradL P.l w_bar)).comp (h10GradL P.l)).intervalIntegral_comp_comm hw_int)
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm (h10GradL P.l w_bar)] using hcomm.symm
  have hInt2 : ⟪h10ValL P.l (h20ToH10L P.l (domainTempH20 P Yt)), h10ValL P.l w_bar⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪(porousOrbit P X₀ s).w, h10ValL P.l w_bar⟫_ℝ := by
    rw [← h20ValL_apply, h20ValL_domainTempH20]
    have hcomm :=
      (((innerSL ℝ (h10ValL P.l w_bar)).comp (energySpaceWL P)).intervalIntegral_comp_comm
        (horb_int ht))
    simpa only [ContinuousLinearMap.comp_apply, energySpaceWL_apply, innerSL_apply_apply,
      real_inner_comm (h10ValL P.l w_bar), intervalIntegral.integral_of_le ht.1] using hcomm.symm
  change P.α * ⟪domainTempRate P Yt, _⟫_ℝ + P.κ * _ +
      P.d * ⟪h10GradL P.l (daePhiL P (domainVelH20 P Yt, domainTempRate P Yt)), _⟫_ℝ +
      P.k * _ = 0 at he3
  rw [hφ_sub, hw_r, hInt1, hInt2] at he3
  simpa only [energySpaceToPhase_apply, porousOrbit_zero] using he3

/-- Every compatible initial state `X₀ : EnergySpace P` generates a weak solution
`t ↦ energySpaceToPhase P (porousOrbit P X₀ t)` on `[0, T]` (`T > 0`). -/
theorem isWeakSolution_porousOrbit (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    (X₀ : EnergySpace P) :
    IsWeakSolution P T (energySpaceToPhase P X₀)
      (fun t ↦ energySpaceToPhase P (porousOrbit P X₀ t)) := by
  let μT := volume.restrict (Ioo 0 T)
  let S := (porousSemigroup P).toStronglyContinuousSemigroup
  have hmild : TauCeti.Semigroups.IsMildSolution (porousGenerator P) X₀ (porousOrbit P X₀) :=
    porousSemigroup_generator P ▸ S.isMildSolution_realOperator X₀
  obtain ⟨W_lp, hval_ae⟩ := exists_porousOrbit_microtemp_lift P hT X₀
  have horb_int : ∀ {t : ℝ}, t ∈ Icc 0 T →
      IntervalIntegrable (porousOrbit P X₀) volume 0 t := fun ht ↦
    ((porousOrbit_continuousOn P X₀).mono
      ((Icc_subset_Icc_right ht.2).trans Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.1
  have hval_ae' : ∀ᵐ t ∂μT, h10ValL P.l (W_lp t) =
      (energySpaceToPhase P (porousOrbit P X₀ t)).2.2.2.2 := by
    filter_upwards [hval_ae] with t ht; rwa [energySpaceToPhase_apply]
  refine ⟨(energySpaceToPhase P).continuous.comp_continuousOn
      ((porousOrbit_continuousOn P X₀).mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)),
    by rw [porousOrbit_zero],
    fun t ht ↦ porousOrbit_kinematic_u P hmild horb_int ht,
    fun t ht ↦ porousOrbit_kinematic_ut P hmild horb_int ht,
    W_lp, Lp.memLp W_lp, hval_ae', ?_,
    fun t ht w_bar ↦ porousOrbit_weakEq3 P hmild horb_int hval_ae ht w_bar⟩
  filter_upwards [hval_ae] with t ht
  obtain ⟨h1, h2⟩ := weakEq1_and_weakEq2Dist_energySpaceToPhase P (porousOrbit P X₀ t)
  exact ⟨h1, (weakEq2_iff_weakEq2Dist P _ _ _ _).mpr
    (by simpa only [energySpaceToPhase_apply, ht] using h2)⟩

private theorem eq_zero_on_Icc_of_ae_Ioo {T : ℝ} (hT : 0 < T) {r : ℝ → ℝ}
    (hrc : ContinuousOn r (Icc 0 T)) (hae : ∀ᵐ s ∂volume.restrict (Ioo 0 T), r s = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : r t = 0 := by
  have hIoo : ∀ s ∈ Ioo 0 T, r s = 0 := fun s hs ↦ by
    by_contra hne
    have hopen : IsOpen ((Ioo 0 T) ∩ {x | r x ≠ 0}) := by
      rw [isOpen_iff_mem_nhds]; rintro x ⟨hxI, hxr⟩
      exact Filter.inter_mem (isOpen_Ioo.mem_nhds hxI)
        ((hrc.continuousAt (Icc_mem_nhds hxI.1 hxI.2)).preimage_mem_nhds (isOpen_ne.mem_nhds hxr))
    have hzero : volume ({x | ¬r x = 0} ∩ Ioo 0 T) = 0 := by
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
    rw [Set.inter_comm] at hzero
    exact (hopen.measure_pos volume ⟨s, hs, hne⟩).ne' hzero
  have hcl : IsClosed (Icc 0 T ∩ r ⁻¹' {0}) :=
    hrc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Ioo 0 T ⊆ Icc 0 T ∩ r ⁻¹' {0} := fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hIoo s hs⟩
  have hmem : t ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ht
  exact (closure_minimal hsub hcl hmem).2

private theorem weakEq1_and_weakEq2Dist_on_Icc_of_isWeakSolution (P : PorousCoefficients) {T : ℝ}
    (hT : 0 < T) {V₀ : PhaseSpaceH P.l} {V : ℝ → PhaseSpaceH P.l}
    (hV : IsWeakSolution P T V₀ V) :
    ∀ t ∈ Icc 0 T, WeakEq1 P (V t).1 (V t).2.2.1 (V t).2.2.2.1 ∧
      WeakEq2Dist P (V t).1 (V t).2.2.1 (V t).2.2.2.1 (V t).2.2.2.2 := by
  obtain ⟨wH10, -, hw_ae, heq_ae, -⟩ := hV.exists_microtemp_lift
  have h12_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      WeakEq1 P (V s).1 (V s).2.2.1 (V s).2.2.2.1 ∧
        WeakEq2Dist P (V s).1 (V s).2.2.1 (V s).2.2.2.1 (V s).2.2.2.2 := by
    filter_upwards [hw_ae, heq_ae] with s hws ⟨h1, h2⟩
    exact ⟨h1, hws ▸ (weakEq2_iff_weakEq2Dist P _ _ _ _).mp h2⟩
  have hVc := hV.continuousOn
  refine fun t ht ↦ ⟨fun u_bar ↦ eq_zero_on_Icc_of_ae_Ioo hT ?_
    (h12_ae.mono fun x hx ↦ hx.1 u_bar) ht,
    fun φ_bar ↦ eq_zero_on_Icc_of_ae_Ioo hT ?_ (h12_ae.mono fun x hx ↦ hx.2 φ_bar) ht⟩
  · exact (((hVc.snd.snd.fst.inner (continuousOn_const (c := h10ValL P.l u_bar))).const_mul P.ρ).add
      ((((h10GradL P.l).continuous.comp_continuousOn hVc.fst).inner
        (continuousOn_const (c := h10GradL P.l u_bar))).const_mul P.μ)).add
      ((((h10ValL P.l).continuous.comp_continuousOn hVc.snd.snd.snd.fst).inner
        (continuousOn_const (c := h10GradL P.l u_bar))).const_mul P.b)
  · exact ((((((hVc.snd.snd.fst.inner (continuousOn_const (c := h10GradL P.l φ_bar))).const_mul
      P.J).add ((((h10GradL P.l).continuous.comp_continuousOn hVc.snd.snd.snd.fst).inner
        (continuousOn_const (c := h10GradL P.l φ_bar))).const_mul P.δ)).add
      ((((h10GradL P.l).continuous.comp_continuousOn hVc.fst).inner
        (continuousOn_const (c := h10ValL P.l φ_bar))).const_mul P.b)).add
      ((((h10ValL P.l).continuous.comp_continuousOn hVc.snd.snd.snd.fst).inner
        (continuousOn_const (c := h10ValL P.l φ_bar))).const_mul P.ξ)).sub
      ((hVc.snd.snd.snd.snd.inner (continuousOn_const (c := h10GradL P.l φ_bar))).const_mul P.d))

/-- Necessity of initial-data compatibility for weak solutions on `[0, T]` (`T > 0`). -/
theorem isCompatibleInitialData_of_isWeakSolution (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {V₀ : PhaseSpaceH P.l} {V : ℝ → PhaseSpaceH P.l} (hV : IsWeakSolution P T V₀ V) :
    IsCompatibleInitialData P V₀ := by
  rw [isCompatibleInitialData_iff, ← hV.init]
  exact weakEq1_and_weakEq2Dist_on_Icc_of_isWeakSolution P hT hV 0 ⟨le_rfl, hT.le⟩

private theorem isWeakSolution_sub (P : PorousCoefficients) {T : ℝ}
    {V₀ : PhaseSpaceH P.l} {V₁ V₂ : ℝ → PhaseSpaceH P.l}
    (h₁ : IsWeakSolution P T V₀ V₁) (h₂ : IsWeakSolution P T V₀ V₂) :
    IsWeakSolution P T 0 (fun t ↦ V₁ t - V₂ t) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  obtain ⟨w1, hm1, hae1, heq1, hint1⟩ := h₁.exists_microtemp_lift
  obtain ⟨w2, hm2, hae2, heq2, hint2⟩ := h₂.exists_microtemp_lift
  have h1c := h₁.continuousOn; have h2c := h₂.continuousOn
  refine ⟨h1c.sub h2c, by simp [h₁.init, h₂.init], fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun s ↦ w1 s - w2 s, hm1.sub hm2, ?_, ?_, fun t ht w_bar ↦ ?_⟩
  · have i1 := (h1c.snd.fst.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have i2 := (h2c.snd.fst.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    change (V₁ t).1 - (V₂ t).1 =
      ((V₁ 0).1 - (V₂ 0).1) + ∫ s in (0 : ℝ)..t, ((V₁ s).2.1 - (V₂ s).2.1)
    rw [intervalIntegral.integral_sub i1 i2, h₁.kinematic_u t ht, h₂.kinematic_u t ht]; abel
  · have i1 := (h1c.snd.snd.fst.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have i2 := (h2c.snd.snd.fst.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    change h10ValL P.l ((V₁ t).2.1 - (V₂ t).2.1) = h10ValL P.l ((V₁ 0).2.1 - (V₂ 0).2.1) +
      ∫ s in (0 : ℝ)..t, ((V₁ s).2.2.1 - (V₂ s).2.2.1)
    rw [map_sub, map_sub, intervalIntegral.integral_sub i1 i2, h₁.kinematic_ut t ht,
      h₂.kinematic_ut t ht]; abel
  · filter_upwards [hae1, hae2] with s h1s h2s; rw [map_sub, h1s, h2s]; rfl
  · filter_upwards [heq1, heq2] with s ⟨a1, b1⟩ ⟨a2, b2⟩
    refine ⟨fun u_bar ↦ ?_, fun φ_bar ↦ ?_⟩
    · have e1 := a1 u_bar; have e2 := a2 u_bar
      change _ = _ at e1 e2 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, inner_sub_left]; linarith
    · have e1 := b1 φ_bar; have e2 := b2 φ_bar
      change _ = _ at e1 e2 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, inner_sub_left]; linarith
  · have ig {w : ℝ → BeamH10 P.l} (hm : MemLp w 2 (volume.restrict (Ioo 0 T))) :
        IntervalIntegrable (fun s ↦ ⟪h10GradL P.l (w s), h10GradL P.l w_bar⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
      exact ((((innerSL ℝ (h10GradL P.l w_bar)).comp (h10GradL P.l)).comp_memLp'
        hm).integrableOn_of_subset one_le_two (Ioo_subset_Ioo le_rfl ht.2)
          measure_Ioo_lt_top.ne).congr
        (Eventually.of_forall fun s ↦ real_inner_comm (h10GradL P.l (w s)) (h10GradL P.l w_bar))
    have hc1 : ContinuousOn (fun s ↦ ⟪(V₁ s).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) (Icc 0 t) :=
      (h1c.snd.snd.snd.snd.mono (Icc_subset_Icc_right ht.2)).inner
        (continuousOn_const (c := h10ValL P.l w_bar))
    have hc2 : ContinuousOn (fun s ↦ ⟪(V₂ s).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) (Icc 0 t) :=
      (h2c.snd.snd.snd.snd.mono (Icc_subset_Icc_right ht.2)).inner
        (continuousOn_const (c := h10ValL P.l w_bar))
    have iw1 := hc1.intervalIntegrable_of_Icc (μ := volume) ht.1
    have iw2 := hc2.intervalIntegrable_of_Icc (μ := volume) ht.1
    have e1 := hint1 t ht w_bar; have e2 := hint2 t ht w_bar
    change P.α * ⟪(V₁ t).2.2.2.2 - (V₂ t).2.2.2.2 - ((V₁ 0).2.2.2.2 - (V₂ 0).2.2.2.2), _⟫_ℝ +
      P.κ * (∫ s in (0 : ℝ)..t, ⟪h10GradL P.l (w1 s - w2 s), _⟫_ℝ) +
      P.d * ⟪h10GradL P.l ((V₁ t).2.2.2.1 - (V₂ t).2.2.2.1 -
        ((V₁ 0).2.2.2.1 - (V₂ 0).2.2.2.1)), _⟫_ℝ +
      P.k * (∫ s in (0 : ℝ)..t, ⟪(V₁ s).2.2.2.2 - (V₂ s).2.2.2.2, _⟫_ℝ) = 0
    simp_rw [map_sub, inner_sub_left]; rw [intervalIntegral.integral_sub (ig hm1) (ig hm2),
      intervalIntegral.integral_sub iw1 iw2]
    have ht1 : (V₁ t).2.2.2.2 - (V₂ t).2.2.2.2 - ((V₁ 0).2.2.2.2 - (V₂ 0).2.2.2.2) =
        ((V₁ t).2.2.2.2 - (V₁ 0).2.2.2.2) - ((V₂ t).2.2.2.2 - (V₂ 0).2.2.2.2) := by abel
    have ht2 : (V₁ t).2.2.2.1 - (V₂ t).2.2.2.1 - ((V₁ 0).2.2.2.1 - (V₂ 0).2.2.2.1) =
        ((V₁ t).2.2.2.1 - (V₁ 0).2.2.2.1) - ((V₂ t).2.2.2.1 - (V₂ 0).2.2.2.1) := by abel
    change P.α * (⟪(V₁ t).2.2.2.2, _⟫_ℝ - ⟪(V₂ t).2.2.2.2, _⟫_ℝ -
        (⟪(V₁ 0).2.2.2.2, _⟫_ℝ - ⟪(V₂ 0).2.2.2.2, _⟫_ℝ)) +
      P.κ * _ + P.d * (⟪h10GradL P.l (V₁ t).2.2.2.1, _⟫_ℝ -
        ⟪h10GradL P.l (V₂ t).2.2.2.1, _⟫_ℝ - (⟪h10GradL P.l (V₁ 0).2.2.2.1, _⟫_ℝ -
          ⟪h10GradL P.l (V₂ 0).2.2.2.1, _⟫_ℝ)) + P.k * _ = 0
    simp only [inner_sub_left, map_sub] at e1 e2; linarith

private lemma weakSolution_zero_vel_eq (P : PorousCoefficients) {T : ℝ}
    {V : ℝ → PhaseSpaceH P.l} (hsub : IsWeakSolution P T 0 V)
    {X : ℝ → EnergySpace P} (hXV : ∀ t ∈ Icc 0 T, energySpaceToPhase P (X t) = V t)
    {X_ext : ℝ → EnergySpace P} (hX_ext_eq : ∀ s ∈ Icc 0 T, X_ext s = X s)
    (hX_ext_c : Continuous X_ext) {t : ℝ} (ht : t ∈ Icc 0 T) :
    h20ToH10L P.l (X t).u = (∫ s in (0 : ℝ)..t, X_ext s).v := by
  have hXi_t := hX_ext_c.intervalIntegrable (μ := volume) 0 t
  have hcongr_v : (∫ s in (0 : ℝ)..t, (X_ext s).v) = ∫ s in (0 : ℝ)..t, (X s).v :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [hX_ext_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hYv : (∫ s in (0 : ℝ)..t, X_ext s).v = ∫ s in (0 : ℝ)..t, (X s).v := by
    rw [← hcongr_v]
    simpa only [energySpaceVL_apply] using ((energySpaceVL P).intervalIntegral_comp_comm hXi_t).symm
  have hku := hsub.kinematic_u t ht; rw [hsub.init] at hku
  have h1 := congrArg Prod.fst (hXV t ht); rw [energySpaceToPhase_apply] at h1
  have h2 : (∫ s in (0 : ℝ)..t, (V s).2.1) = ∫ s in (0 : ℝ)..t, (X s).v :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have h := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.1) (hXV s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [energySpaceToPhase_apply] at h; rw [← h]
  change (V t).1 = 0 + _ at hku; rw [zero_add, ← h1, h2, ← hYv] at hku; exact hku

private lemma weakSolution_zero_accel_eq (P : PorousCoefficients) {T : ℝ}
    {V : ℝ → PhaseSpaceH P.l} (hsub : IsWeakSolution P T 0 V)
    {X : ℝ → EnergySpace P} (hXV : ∀ t ∈ Icc 0 T, energySpaceToPhase P (X t) = V t)
    {X_ext : ℝ → EnergySpace P} (hX_ext_eq : ∀ s ∈ Icc 0 T, X_ext s = X s)
    (hX_ext_c : Continuous X_ext) {t : ℝ} (ht : t ∈ Icc 0 T) :
    h10ValL P.l (X t).v =
      daeAccelL P ((∫ s in (0 : ℝ)..t, X_ext s).u, (∫ s in (0 : ℝ)..t, X_ext s).w) := by
  have hXi_t := hX_ext_c.intervalIntegrable (μ := volume) 0 t
  have hkut := hsub.kinematic_ut t ht; rw [hsub.init] at hkut
  have h1 := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.1) (hXV t ht)
  rw [energySpaceToPhase_apply] at h1
  have hcongr_z : (∫ s in (0 : ℝ)..t, daeAccelL P ((X_ext s).u, (X_ext s).w)) =
      ∫ s in (0 : ℝ)..t, daeAccelL P ((X s).u, (X s).w) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [hX_ext_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  have h2 : (∫ s in (0 : ℝ)..t, (V s).2.2.1) =
      ∫ s in (0 : ℝ)..t, daeAccelL P ((X_ext s).u, (X_ext s).w) := by
    rw [hcongr_z]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have h := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.1) (hXV s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [energySpaceToPhase_apply] at h; rw [← h]
  have hcomm := ((daeAccelL P).comp
    ((energySpaceUL P).prod (energySpaceWL P))).intervalIntegral_comp_comm hXi_t
  have hcomm_lhs : (∫ s in (0 : ℝ)..t, ((daeAccelL P).comp
      ((energySpaceUL P).prod (energySpaceWL P))) (X_ext s)) =
      ∫ s in (0 : ℝ)..t, daeAccelL P ((X_ext s).u, (X_ext s).w) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, energySpaceUL_apply,
        energySpaceWL_apply]
  have hcomm_rhs : ((daeAccelL P).comp ((energySpaceUL P).prod (energySpaceWL P)))
      (∫ s in (0 : ℝ)..t, X_ext s) =
      daeAccelL P ((∫ s in (0 : ℝ)..t, X_ext s).u, (∫ s in (0 : ℝ)..t, X_ext s).w) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, energySpaceUL_apply,
      energySpaceWL_apply]
  have hcomm' : (∫ s in (0 : ℝ)..t, daeAccelL P ((X_ext s).u, (X_ext s).w)) =
      daeAccelL P ((∫ s in (0 : ℝ)..t, X_ext s).u, (∫ s in (0 : ℝ)..t, X_ext s).w) :=
    hcomm_lhs.symm.trans (hcomm.trans hcomm_rhs)
  change h10ValL P.l (V t).2.1 = h10ValL P.l 0 + _ at hkut
  rw [map_zero, zero_add, ← h1, h2] at hkut; exact hkut.trans hcomm'

private lemma weakSolution_zero_temp_eq (P : PorousCoefficients) {T : ℝ}
    {V : ℝ → PhaseSpaceH P.l} (hsub : IsWeakSolution P T 0 V)
    {X : ℝ → EnergySpace P} (hXV : ∀ t ∈ Icc 0 T, energySpaceToPhase P (X t) = V t)
    {X_ext : ℝ → EnergySpace P} (hX_ext_eq : ∀ s ∈ Icc 0 T, X_ext s = X s)
    (hX_ext_c : Continuous X_ext) {wH10 : ℝ → BeamH10 P.l}
    (hmw : MemLp wH10 2 (volume.restrict (Ioo 0 T)))
    (hwae : ∀ᵐ s ∂volume.restrict (Ioo 0 T), h10ValL P.l (wH10 s) = (V s).2.2.2.2)
    (hint3 : ∀ t ∈ Icc 0 T, ∀ w_bar : BeamH10 P.l,
      P.α * ⟪(V t).2.2.2.2 - (V 0).2.2.2.2, h10ValL P.l w_bar⟫_ℝ +
      P.κ * (∫ s in (0 : ℝ)..t, ⟪h10GradL P.l (wH10 s), h10GradL P.l w_bar⟫_ℝ) +
      P.d * ⟪h10GradL P.l ((V t).2.2.2.1 - (V 0).2.2.2.1), h10ValL P.l w_bar⟫_ℝ +
      P.k * (∫ s in (0 : ℝ)..t, ⟪(V s).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ W : BeamH20 P.l, h20ValL P.l W = (∫ s in (0 : ℝ)..t, X_ext s).w ∧
      P.κ • h20LaplacianL P.l W = P.α • (X t).w +
        P.d • h10GradL P.l (daePhiL P ((X t).u, (X t).w)) +
        P.k • (∫ s in (0 : ℝ)..t, X_ext s).w := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let Yt : EnergySpace P := ∫ s in (0 : ℝ)..t, X_ext s
  have hXi_t := hX_ext_c.intervalIntegrable (μ := volume) 0 t
  have hcongr_w : (∫ s in (0 : ℝ)..t, (X_ext s).w) = ∫ s in (0 : ℝ)..t, (X s).w :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [hX_ext_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hYw : Yt.w = ∫ s in (0 : ℝ)..t, (X s).w := by
    rw [← hcongr_w]
    simpa only [energySpaceWL_apply] using ((energySpaceWL P).intervalIntegral_comp_comm hXi_t).symm
  have hw_int : IntervalIntegrable wH10 volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (hmw.integrableOn_of_subset one_le_two (Ioo_subset_Ioo le_rfl ht.2) measure_Ioo_lt_top.ne)
  let w1 : BeamH10 P.l := ∫ s in (0 : ℝ)..t, wH10 s
  have hw1_val : h10ValL P.l w1 = Yt.w := by
    have hcomm := (h10ValL P.l).intervalIntegral_comp_comm hw_int
    change (∫ s in (0 : ℝ)..t, h10ValL P.l (wH10 s)) = h10ValL P.l w1 at hcomm
    rw [← hcomm, hYw, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hae' : ∀ᵐ s ∂volume.restrict (Ioo 0 t), h10ValL P.l (wH10 s) = (V s).2.2.2.2 :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl) hwae
    rw [ae_restrict_iff' measurableSet_Ioo] at hae'
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hae'] with s hs hI
    have hXs :=
      congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.2) (hXV s ⟨hI.1.le, hI.2.le.trans ht.2⟩)
    rw [energySpaceToPhase_apply] at hXs; rw [hs hI, ← hXs]
  let gw : BeamL2 P.l := (1 / P.κ) • (P.α • (X t).w +
    P.d • h10GradL P.l (daePhiL P ((X t).u, (X t).w)) + P.k • Yt.w)
  have hw1_lap : ∀ w_bar : BeamH10 P.l,
      ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ = -⟪gw, h10ValL P.l w_bar⟫_ℝ := fun w_bar ↦ by
    have he3 := hint3 t ht w_bar; rw [hsub.init] at he3
    have hXw := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.2) (hXV t ht)
    have hXφ := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.1) (hXV t ht)
    rw [energySpaceToPhase_apply] at hXw hXφ
    have hInt1 : (∫ s in (0 : ℝ)..t, ⟪h10GradL P.l (wH10 s), h10GradL P.l w_bar⟫_ℝ) =
        ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ := by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm (h10GradL P.l w_bar)] using
        (((innerSL ℝ (h10GradL P.l w_bar)).comp (h10GradL P.l)).intervalIntegral_comp_comm hw_int)
    have hInt2 : (∫ s in (0 : ℝ)..t, ⟪(V s).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) =
        ⟪Yt.w, h10ValL P.l w_bar⟫_ℝ := by
      have hcongr2 : (∫ s in (0 : ℝ)..t, ⟪(X_ext s).w, h10ValL P.l w_bar⟫_ℝ) =
          ∫ s in (0 : ℝ)..t, ⟪(X s).w, h10ValL P.l w_bar⟫_ℝ :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs; rw [hX_ext_eq s ⟨hs.1, hs.2.trans ht.2⟩]
      have hc1 : (∫ s in (0 : ℝ)..t, ⟪(V s).2.2.2.2, h10ValL P.l w_bar⟫_ℝ) =
          ∫ s in (0 : ℝ)..t, ⟪(X_ext s).w, h10ValL P.l w_bar⟫_ℝ := by
        rw [hcongr2]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs
          have h := congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.2) (hXV s ⟨hs.1, hs.2.trans ht.2⟩)
          rw [energySpaceToPhase_apply] at h; rw [← h]
      have hc2 := (((innerSL ℝ (h10ValL P.l w_bar)).comp
        (energySpaceWL P)).intervalIntegral_comp_comm hXi_t)
      rw [hc1]; simpa only [ContinuousLinearMap.comp_apply, energySpaceWL_apply,
        innerSL_apply_apply, real_inner_comm (h10ValL P.l w_bar)] using hc2
    change P.α * ⟪(V t).2.2.2.2 - 0, _⟫_ℝ + P.κ * _ +
      P.d * ⟪h10GradL P.l ((V t).2.2.2.1 - 0), _⟫_ℝ + P.k * _ = 0 at he3
    rw [sub_zero, sub_zero, ← hXw, ← hXφ, hInt1, hInt2] at he3
    have hsum : P.κ * ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ =
        -(P.α * ⟪(X t).w, h10ValL P.l w_bar⟫_ℝ +
          P.d * ⟪h10GradL P.l (daePhiL P ((X t).u, (X t).w)), h10ValL P.l w_bar⟫_ℝ +
          P.k * ⟪Yt.w, h10ValL P.l w_bar⟫_ℝ) := by linarith
    apply mul_left_cancel₀ P.κ_pos.ne'
    rw [hsum]
    simp only [gw, inner_smul_left, inner_add_left, RCLike.conj_to_real]
    rw [mul_neg, ← mul_assoc, mul_one_div_cancel P.κ_pos.ne', one_mul]
  obtain ⟨W, ⟨hW_to, hW_lap⟩, -⟩ := exists_h20_of_weakLaplacian w1 gw hw1_lap
  refine ⟨W, by rw [h20ValL_apply, hW_to, hw1_val], ?_⟩
  rw [hW_lap]
  simp only [gw, smul_smul, mul_one_div_cancel P.κ_pos.ne', one_smul]
  rfl

private lemma weakSolution_zero_integral_mem_domain (P : PorousCoefficients) {T : ℝ}
    {V : ℝ → PhaseSpaceH P.l} (hsub : IsWeakSolution P T 0 V)
    {X : ℝ → EnergySpace P} (hXV : ∀ t ∈ Icc 0 T, energySpaceToPhase P (X t) = V t)
    {X_ext : ℝ → EnergySpace P} (hX_ext_eq : ∀ s ∈ Icc 0 T, X_ext s = X s)
    (hX_ext_c : Continuous X_ext) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ hmem : (∫ s in (0 : ℝ)..t, X_ext s) ∈ (porousGenerator P).domain,
      porousGenerator P ⟨∫ s in (0 : ℝ)..t, X_ext s, hmem⟩ = X t := by
  obtain ⟨wH10, hmw, hwae, -, hint3⟩ := hsub.exists_microtemp_lift
  let Yt : EnergySpace P := ∫ s in (0 : ℝ)..t, X_ext s
  have hV_eq : h20ToH10L P.l (X t).u = Yt.v :=
    weakSolution_zero_vel_eq P hsub hXV hX_ext_eq hX_ext_c ht
  have hZ_eq : h10ValL P.l (X t).v = daeAccelL P (Yt.u, Yt.w) :=
    weakSolution_zero_accel_eq P hsub hXV hX_ext_eq hX_ext_c ht
  obtain ⟨W, hW_val, hW_lap⟩ :=
    weakSolution_zero_temp_eq P hsub hXV hX_ext_eq hX_ext_c hmw hwae hint3 ht
  refine mem_domain_and_porousGenerator_eq P hV_eq hZ_eq hW_val ?_
  rw [thermalInertiaL_apply, hW_lap, daePhiL_eq_add, map_add, smul_add]; abel

private lemma energySpace_integral_zero_of_domain (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {X : ℝ → EnergySpace P} (hXc : ContinuousOn X (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, ∃ hmem : (∫ s in (0 : ℝ)..t,
        X (max 0 (min T s))) ∈ (porousGenerator P).domain,
      porousGenerator P ⟨∫ s in (0 : ℝ)..t, X (max 0 (min T s)), hmem⟩ = X t) →
    ∀ t ∈ Icc 0 T, X t = 0 := by
  intro hY_mem
  let X_ext : ℝ → EnergySpace P := fun s ↦ X (max 0 (min T s))
  have hX_ext_eq : ∀ s ∈ Icc 0 T, X_ext s = X s := fun s hs ↦ by
    dsimp [X_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hX_ext_c : Continuous X_ext := continuousOn_univ.mp
    (hXc.comp (continuous_const.max (continuous_const.min continuous_id)).continuousOn
      fun s _ ↦ ⟨le_max_left 0 _, max_le hT.le (min_le_left T s)⟩)
  let Y : ℝ → EnergySpace P := fun t ↦ ∫ s in (0 : ℝ)..t, X_ext s
  have hYd : ∀ t : ℝ, HasDerivAt Y (X_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hX_ext_c.intervalIntegrable 0 t)
      hX_ext_c.aestronglyMeasurable.stronglyMeasurableAtFilter hX_ext_c.continuousAt
  have hnorm_d : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖Y s‖ ^ 2) (2 * ⟪X_ext t, Y t⟫_ℝ) t := fun t ↦
    ((HasDerivAt.inner ℝ (hYd t) (hYd t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (Y s)).symm)).congr_deriv
      (by rw [real_inner_comm (Y t) (X_ext t), two_mul])
  have hanti : AntitoneOn (fun s ↦ ‖Y s‖ ^ 2) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      ((continuous_iff_continuousAt.mpr fun t ↦ (hnorm_d t).continuousAt).continuousOn)
      (fun t _ ↦ (hnorm_d t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have htI : t ∈ Icc 0 T := interior_subset ht
        rw [(hnorm_d t).deriv, hX_ext_eq t htI]
        obtain ⟨hmem, hgen⟩ := hY_mem t htI
        have hdiss := (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mp
          (isDissipative_porousGenerator P) ⟨Y t, hmem⟩
        rw [hgen] at hdiss; linarith)
  intro t ht; obtain ⟨hmem, hgen⟩ := hY_mem t ht
  have hle : ‖Y t‖ ^ 2 ≤ ‖Y 0‖ ^ 2 := hanti ⟨le_rfl, hT.le⟩ ht ht.1
  rw [show Y 0 = 0 from intervalIntegral.integral_same, norm_zero, zero_pow two_ne_zero] at hle
  have hY0 : Y t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  rw [← hgen, show (⟨Y t, hmem⟩ : (porousGenerator P).domain) = 0 from Subtype.ext hY0,
    LinearPMap.map_zero]

private lemma weakSolution_eq_zero_of_zero_init (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {V : ℝ → PhaseSpaceH P.l} (hsub : IsWeakSolution P T 0 V) :
    ∀ t ∈ Icc 0 T, V t = 0 := by
  have h12 := weakEq1_and_weakEq2Dist_on_Icc_of_isWeakSolution P hT hsub
  let X : ℝ → EnergySpace P := fun t ↦
    if ht : t ∈ Icc 0 T then
      ⟨(existsUnique_h20_of_weakEq1_and_weakEq2Dist P (h12 t ht).1 (h12 t ht).2).choose,
        (V t).2.1, (V t).2.2.2.2⟩
    else 0
  have hXV : ∀ t ∈ Icc 0 T, energySpaceToPhase P (X t) = V t := fun t ht ↦ by
    have hsp :=
      (existsUnique_h20_of_weakEq1_and_weakEq2Dist P (h12 t ht).1 (h12 t ht).2).choose_spec.1
    rw [show X t = ⟨_, (V t).2.1, (V t).2.2.2.2⟩ from dite_eq_left_of_eq_true (eq_true ht),
      energySpaceToPhase_apply, hsp.1, ← hsp.2.1, ← hsp.2.2]
  have hXc : ContinuousOn X (Icc 0 T) := fun t ht ↦ by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    let K := Real.sqrt
      (P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hsub.continuousOn t ht)).const_mul K)
    simpa only [map_sub, hXV s hs, hXV t ht] using norm_energySpace_le_norm_phase P (X s - X t)
  let X_ext : ℝ → EnergySpace P := fun s ↦ X (max 0 (min T s))
  have hX_ext_eq : ∀ s ∈ Icc 0 T, X_ext s = X s := fun s hs ↦ by
    dsimp [X_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hX_ext_c : Continuous X_ext := continuousOn_univ.mp
    (hXc.comp (continuous_const.max (continuous_const.min continuous_id)).continuousOn
      fun s _ ↦ ⟨le_max_left 0 _, max_le hT.le (min_le_left T s)⟩)
  have hX0 := energySpace_integral_zero_of_domain P hT hXc fun t ht ↦
    weakSolution_zero_integral_mem_domain P hsub hXV hX_ext_eq hX_ext_c ht
  intro t ht; rw [← hXV t ht, hX0 t ht, map_zero]

/-- Uniqueness of weak solutions on `[0, T]` (`0 ≤ T`). -/
theorem weakSolution_unique (P : PorousCoefficients) {T : ℝ} (hT : 0 ≤ T)
    {V₀ : PhaseSpaceH P.l} {V₁ V₂ : ℝ → PhaseSpaceH P.l}
    (h₁ : IsWeakSolution P T V₀ V₁) (h₂ : IsWeakSolution P T V₀ V₂) :
    EqOn V₁ V₂ (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · intro t ht; have ht0 := le_antisymm ht.2 ht.1; subst ht0; rw [h₁.init, h₂.init]
  have hzero := weakSolution_eq_zero_of_zero_init P hTpos (isWeakSolution_sub P h₁ h₂)
  intro t ht; exact sub_eq_zero.mp (hzero t ht)

/-- Every weak solution starting at `energySpaceToPhase P X₀` agrees with the semigroup orbit. -/
theorem eqOn_porousOrbit_of_isWeakSolution (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {X₀ : EnergySpace P} {V : ℝ → PhaseSpaceH P.l}
    (hV : IsWeakSolution P T (energySpaceToPhase P X₀) V) :
    EqOn V (fun t ↦ energySpaceToPhase P (porousOrbit P X₀ t)) (Icc 0 T) :=
  weakSolution_unique P hT.le hV (isWeakSolution_porousOrbit P hT X₀)

/-- Exact energy contraction for the difference of two weak solutions on `[0, T]` (`T > 0`). -/
theorem energy_sub_le_of_isWeakSolution (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {V₀₁ V₀₂ : PhaseSpaceH P.l} {V₁ V₂ : ℝ → PhaseSpaceH P.l}
    (h₁ : IsWeakSolution P T V₀₁ V₁) (h₂ : IsWeakSolution P T V₀₂ V₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy P (V₁ t - V₂ t) ≤ energy P (V₀₁ - V₀₂) := by
  obtain ⟨X₁, hX₁⟩ := isCompatibleInitialData_of_isWeakSolution P hT h₁
  obtain ⟨X₂, hX₂⟩ := isCompatibleInitialData_of_isWeakSolution P hT h₂
  have h1t : V₁ t = energySpaceToPhase P (porousOrbit P X₁ t) :=
    eqOn_porousOrbit_of_isWeakSolution P hT (hX₁ ▸ h₁) ht
  have h2t : V₂ t = energySpaceToPhase P (porousOrbit P X₂ t) :=
    eqOn_porousOrbit_of_isWeakSolution P hT (hX₂ ▸ h₂) ht
  have horb : porousOrbit P X₁ t - porousOrbit P X₂ t = porousOrbit P (X₁ - X₂) t := by
    rw [porousOrbit_def, porousOrbit_def, porousOrbit_def, map_sub]
  rw [h1t, h2t, ← hX₁, ← hX₂, ← map_sub, ← map_sub, horb]
  exact energy_porousOrbit_le P (X₁ - X₂) t

/-- Continuous dependence in the ambient phase-space norm on `PhaseSpaceH P.l`. -/
theorem exists_norm_sub_le_of_isWeakSolution (P : PorousCoefficients) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {V₀₁ V₀₂ : PhaseSpaceH P.l} {V₁ V₂ : ℝ → PhaseSpaceH P.l},
      IsWeakSolution P T V₀₁ V₁ → IsWeakSolution P T V₀₂ V₂ →
      ∀ t ∈ Icc 0 T, ‖V₁ t - V₂ t‖ ≤ C * ‖V₀₁ - V₀₂‖ := by
  let K := Real.sqrt
    (P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b)
  have hK : 0 < K := Real.sqrt_pos.mpr (by
    have := P.ρ_pos; have := P.μ_pos; have := P.δ_pos; have := P.ξ_pos
    have := P.Jρ_div_b_pos; have := P.Jμ_div_b_pos; have := P.α_pos; have := P.b_pos; positivity)
  refine ⟨‖energySpaceToPhase P‖ * K + 1, by positivity, ?_⟩
  intro T hT V₀₁ V₀₂ V₁ V₂ h₁ h₂ t ht
  obtain ⟨X₁, hX₁⟩ := isCompatibleInitialData_of_isWeakSolution P hT h₁
  obtain ⟨X₂, hX₂⟩ := isCompatibleInitialData_of_isWeakSolution P hT h₂
  have h1t : V₁ t = energySpaceToPhase P (porousOrbit P X₁ t) :=
    eqOn_porousOrbit_of_isWeakSolution P hT (hX₁ ▸ h₁) ht
  have h2t : V₂ t = energySpaceToPhase P (porousOrbit P X₂ t) :=
    eqOn_porousOrbit_of_isWeakSolution P hT (hX₂ ▸ h₂) ht
  have horb : porousOrbit P X₁ t - porousOrbit P X₂ t = porousOrbit P (X₁ - X₂) t := by
    rw [porousOrbit_def, porousOrbit_def, porousOrbit_def, map_sub]
  rw [h1t, h2t, ← map_sub, horb]
  have hbd : ‖energySpaceToPhase P (porousOrbit P (X₁ - X₂) t)‖ ≤
      ‖energySpaceToPhase P‖ * (K * ‖V₀₁ - V₀₂‖) :=
    ((energySpaceToPhase P).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_porousOrbit_le P (X₁ - X₂) t).trans
        (by simpa only [map_sub, hX₁, hX₂] using norm_energySpace_le_norm_phase P (X₁ - X₂)))
        (norm_nonneg _))
  calc _ ≤ (‖energySpaceToPhase P‖ * K) * ‖V₀₁ - V₀₂‖ := by linarith
    _ ≤ (‖energySpaceToPhase P‖ * K + 1) * ‖V₀₁ - V₀₂‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Sharp existence characterization for weak solutions on `[0, T]` (`T > 0`). -/
theorem exists_isWeakSolution_iff_compatible (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    (V₀ : PhaseSpaceH P.l) :
    (∃ V : ℝ → PhaseSpaceH P.l, IsWeakSolution P T V₀ V) ↔ IsCompatibleInitialData P V₀ :=
  ⟨fun ⟨_, hV⟩ ↦ isCompatibleInitialData_of_isWeakSolution P hT hV,
    fun ⟨X₀, hX₀⟩ ↦ ⟨fun t ↦ energySpaceToPhase P (porousOrbit P X₀ t),
      hX₀ ▸ isWeakSolution_porousOrbit P hT X₀⟩⟩

/-- Explicit counterexample to unconditional existence on all of `PhaseSpaceH P.l`. -/
theorem not_exists_isWeakSolution_incompatible (P : PorousCoefficients) {T : ℝ} (hT : 0 < T) :
    ¬∃ V : ℝ → PhaseSpaceH P.l, IsWeakSolution P T (incompatibleInitialData P) V := by
  rw [exists_isWeakSolution_iff_compatible P hT]
  exact not_isCompatibleInitialData_incompatible P

end Papers.arxiv_2205_04337
