module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12249.TransportEvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Three-Dimensional Unit-Ball Transport Setup, Mass Loss, and Isotropic Scattering

This module constructs the concrete 3D bounded-domain setup on $B_1(0) \subset \mathbb{R}^3$
for Section 3.2 of Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy
inequality for Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`, verified under
standard Lean axioms:

- `unitBall3`, `unitBall3_def`, `mem_unitBall3_iff`, `isOpen_unitBall3`, `isBounded_unitBall3`,
  `frontier_unitBall3`, `unitBallInitialDensity`, `unitBall_initial_pos`: open unit ball
  $B_1(0) \subset \mathbb{R}^3$, its boundedness/frontier API, and constant initial phase-space
  density $\mathbf{1}_{B_1(0) \times B_1(0)}$.
- `unitBall_transportSemigroup_pos_on_core`: strict positivity of the perturbed transport
  evolution on the core $B_{1/4}(0) \times B_1(0)$ for small times $0 \le t \le 1/4$.
- `unitBall_strict_mass_loss` & `unitBall_freeStream_strict_mass_loss`: strict boundary mass
  loss under pure absorption ($K = 0$, $\sigma \ge 0$) at $t = 4$ and under free streaming for
  every $t > 0$.
- `unitBallIsotropicScattering` & `unitBall_isotropic_strict_mass_loss`: conservative isotropic
  velocity scattering operator on $L^1(B_1(0))$ and strict boundary mass loss of the coupled
  transport semigroup for every $t > 0$.
-/

public section

namespace Papers.arxiv_2206_12249

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

section Concrete3DUnitBall

/-- Concrete bounded 3D open domain: the open unit ball `B₁(0) ⊂ ℝ³`. -/
@[expose] noncomputable def unitBall3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  ball (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Definitional characterization of `unitBall3` as `ball 0 1`. -/
theorem unitBall3_def : unitBall3 = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := rfl

/-- Pointwise membership criterion for `unitBall3`. -/
@[simp, grind =]
theorem mem_unitBall3_iff {x : EuclideanSpace ℝ (Fin 3)} : x ∈ unitBall3 ↔ ‖x‖ < 1 := by
  rw [unitBall3_def, mem_ball, dist_zero_right]

/-- `unitBall3` is bounded in `ℝ³`. -/
theorem isBounded_unitBall3 : Bornology.IsBounded unitBall3 := isBounded_ball

/-- The topological frontier of `unitBall3` is the unit sphere in `ℝ³`. -/
theorem frontier_unitBall3 :
    frontier unitBall3 = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  frontier_ball 0 one_ne_zero

/-- `unitBall3` is open in `ℝ³`. -/
theorem isOpen_unitBall3 : IsOpen unitBall3 := isOpen_ball

/-- The Lebesgue measure of the open unit ball `unitBall3` in `ℝ³` is strictly positive. -/
theorem volume_unitBall3_pos : 0 < volume unitBall3 :=
  measure_ball_pos volume 0 zero_lt_one

/-- The Lebesgue measure of the open unit ball `unitBall3` in `ℝ³` is finite. -/
theorem volume_unitBall3_lt_top : volume unitBall3 < ⊤ :=
  measure_ball_lt_top

/-- The indicator function `1_{B₁(0) × B₁(0)}` belongs to `L¹(phaseMeasure unitBall3 unitBall3)`. -/
theorem memLp_indicator_unitBall3_prod :
    MemLp ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) 1
      (phaseMeasure unitBall3 unitBall3) := by
  rw [memLp_one_iff_integrable]
  refine (integrableOn_const (hs := ?_)).integrable_indicator
    (isOpen_unitBall3.measurableSet.prod isOpen_unitBall3.measurableSet)
  rw [phaseMeasure_def, Measure.prod_prod]
  exact (ENNReal.mul_lt_top
    ((Measure.restrict_apply_le _ _).trans_lt volume_unitBall3_lt_top)
    ((Measure.restrict_apply_le _ _).trans_lt volume_unitBall3_lt_top)).ne

/-- Initial density `1_{B₁(0) × B₁(0)}` in `TransportL1 unitBall3 unitBall3`. -/
noncomputable def unitBallInitialDensity : TransportL1 unitBall3 unitBall3 :=
  memLp_indicator_unitBall3_prod.toLp _

/-- Almost-everywhere representative of `unitBallInitialDensity`. -/
theorem coeFn_unitBallInitialDensity :
    (unitBallInitialDensity : PhaseSpace 3 → ℝ) =ᵐ[phaseMeasure unitBall3 unitBall3]
      (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) :=
  memLp_indicator_unitBall3_prod.coeFn_toLp

/-- Almost every point with respect to `phaseMeasure unitBall3 unitBall3` lies in
`unitBall3 ×ˢ unitBall3`. -/
theorem ae_mem_unitBall3_prod :
    ∀ᵐ p ∂phaseMeasure unitBall3 unitBall3, p ∈ unitBall3 ×ˢ unitBall3 := by
  rw [phaseMeasure_def, Measure.prod_restrict]
  exact (ae_restrict_iff' (isOpen_unitBall3.measurableSet.prod
    isOpen_unitBall3.measurableSet)).mpr (Eventually.of_forall fun p hp ↦ hp)

/-- `unitBallInitialDensity` is nonnegative and has strictly positive phase-space integral. -/
theorem unitBall_initial_pos :
    0 ≤ unitBallInitialDensity ∧
      0 < ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 := by
  have hnn : 0 ≤ unitBallInitialDensity := by
    rw [← Lp.coeFn_le]
    filter_upwards [MemLp.coeFn_toLp memLp_indicator_unitBall3_prod,
      Lp.coeFn_zero ℝ 1 (phaseMeasure unitBall3 unitBall3)] with p hp h0
    have hp' : (unitBallInitialDensity : PhaseSpace 3 → ℝ) p =
        (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) p := hp
    rw [h0, Pi.zero_apply, hp']
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  refine ⟨hnn, ?_⟩
  have hint_eq : ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 =
      ((volume unitBall3).toReal) ^ 2 := by
    have hae : (unitBallInitialDensity : PhaseSpace 3 → ℝ) =ᵐ[phaseMeasure unitBall3 unitBall3]
        (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) :=
      MemLp.coeFn_toLp memLp_indicator_unitBall3_prod
    rw [integral_congr_ae hae,
      integral_indicator (isOpen_unitBall3.measurableSet.prod isOpen_unitBall3.measurableSet),
      setIntegral_const, smul_eq_mul, mul_one, phaseMeasure_def, measureReal_prod_prod]
    simp only [MeasureTheory.measureReal_def, Measure.restrict_apply isOpen_unitBall3.measurableSet,
      Set.inter_self, sq]
  rw [hint_eq]
  have hpos : 0 < (volume unitBall3).toReal :=
    ENNReal.toReal_pos volume_unitBall3_pos.ne' volume_unitBall3_lt_top.ne
  exact sq_pos_of_pos hpos

private lemma survivesSet_ball_core_subset {d : ℕ} {t : ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1 / 4) (hv : ‖v‖ < 1)
    (ht_small : t ≤ 1 / 4) :
    (x, v) ∈ survivesSet (ball (0 : EuclideanSpace ℝ (Fin d)) 1) t := by
  intro s hs
  rw [mem_ball, dist_zero_right]
  have hs1 : 0 ≤ s := hs.1
  have hs2 : s ≤ 1 / 4 := hs.2.trans ht_small
  calc ‖x - s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_sub_le _ _
    _ = ‖x‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs1]
    _ < 1 / 4 + (1 / 4) * 1 :=
        add_lt_add_of_lt_of_le hx (mul_le_mul hs2 hv.le (norm_nonneg _) (by positivity))
    _ = 1 / 2 := by ring
    _ < 1 := by norm_num

private lemma shifted_core_mem_ball {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {x v : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ < 1 / 4) (hv : ‖v‖ < 1) (ht_small : t ≤ 1 / 4) :
    (x - t • v, v) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨survivesSet_ball_core_subset hx hv ht_small t ⟨ht, le_rfl⟩,
    by rw [mem_ball, dist_zero_right]; exact hv⟩

private def shearEquiv {d : ℕ} (t : ℝ) : PhaseSpace d ≃ᵐ PhaseSpace d where
  toFun p := (p.1 - t • p.2, p.2)
  invFun p := (p.1 + t • p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearEquiv {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite ν] (t : ℝ) :
    MeasurePreserving (shearEquiv t) (volume.prod ν) (volume.prod ν) where
  measurable := (shearEquiv t).measurable
  map_eq := by
    symm
    refine Measure.prod_eq fun s t' hs ht' ↦ ?_
    have hpre : MeasurableSet ((shearEquiv (d := d) t) ⁻¹' (s ×ˢ t')) :=
      (hs.prod ht').preimage (shearEquiv t).measurable
    have h1 : (volume.prod ν) ((shearEquiv (d := d) t) ⁻¹' (s ×ˢ t')) =
        ∫⁻ y, (volume : Measure (EuclideanSpace ℝ (Fin d)))
          ((fun x ↦ (x, y)) ⁻¹' ((shearEquiv (d := d) t) ⁻¹' (s ×ˢ t'))) ∂ν :=
      Measure.prod_apply_symm (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d)) hpre
    have h2 : (volume.prod ν) (s ×ˢ t') =
        ∫⁻ y, (volume : Measure (EuclideanSpace ℝ (Fin d)))
          ((fun x ↦ (x, y)) ⁻¹' (s ×ˢ t')) ∂ν :=
      Measure.prod_apply_symm (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d))
        (hs.prod ht')
    rw [Measure.map_apply (shearEquiv t).measurable (hs.prod ht'), h1, ← Measure.prod_prod, h2]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ t'
    · have hp1 : (fun x ↦ (x, y)) ⁻¹' (shearEquiv t ⁻¹' (s ×ˢ t')) =
          (fun x ↦ x - t • y) ⁻¹' s := by
        ext x; simp [shearEquiv, hy]
      have hp2 : (fun x ↦ (x, y)) ⁻¹' (s ×ˢ t') = s := by
        ext x; simp [hy]
      rw [hp1, hp2]
      exact (measurePreserving_sub_right volume (t • y)).measure_preimage hs.nullMeasurableSet
    · have hp1 : (fun x ↦ (x, y)) ⁻¹' (shearEquiv t ⁻¹' (s ×ˢ t')) = ∅ := by
        ext x; simp [shearEquiv, hy]
      have hp2 : (fun x ↦ (x, y)) ⁻¹' (s ×ˢ t') = ∅ := by
        ext x; simp [hy]
      rw [hp1, hp2]

/-- Raw free-streaming `freeStreamRaw Ω t` preserves almost-everywhere equality on
`phaseMeasure Ω V` when `Ω` is open and `0 ≤ t`. -/
theorem freeStreamRaw_ae_eq_of_ae_eq {d : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 ≤ t)
    {g₁ g₂ : PhaseSpace d → ℝ} (h : g₁ =ᵐ[phaseMeasure Ω V] g₂) :
    freeStreamRaw Ω t g₁ =ᵐ[phaseMeasure Ω V] freeStreamRaw Ω t g₂ := by
  have _ : SigmaFinite (volume.restrict V) := inferInstance
  have h_prod : (Ω ×ˢ Set.univ).indicator g₁ =ᵐ[volume.prod (volume.restrict V)]
      (Ω ×ˢ Set.univ).indicator g₂ := by
    have hrest : g₁ =ᵐ[(volume.prod (volume.restrict V)).restrict (Ω ×ˢ Set.univ)] g₂ := by
      rwa [phaseMeasure_def, Measure.restrict_prod_eq_prod_univ] at h
    filter_upwards [(ae_restrict_iff' (hΩ.measurableSet.prod MeasurableSet.univ)).mp hrest]
      with p hp
    by_cases hmem : p ∈ Ω ×ˢ Set.univ
    · simpa [hmem] using hp hmem
    · simp [hmem]
  have hcomp :
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₁) (shearEquiv t p)) =ᵐ[
        volume.prod (volume.restrict V)]
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₂) (shearEquiv t p)) :=
    (measurePreserving_shearEquiv (volume.restrict V) t).quasiMeasurePreserving.ae_eq_comp h_prod
  have hsub :
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₁) (shearEquiv t p)) =ᵐ[phaseMeasure Ω V]
      (fun p ↦ ((Ω ×ˢ Set.univ).indicator g₂) (shearEquiv t p)) :=
    ae_mono (by
      rw [phaseMeasure_def, Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_le_self) hcomp
  filter_upwards [hsub] with p hp
  classical
  rw [freeStreamRaw_def, freeStreamRaw_def]
  split_ifs with hsurv
  · have hmem : (p.1 - t • p.2, p.2) ∈ Ω ×ˢ Set.univ := ⟨hsurv t ⟨ht, le_rfl⟩, trivial⟩
    simpa only [shearEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Set.indicator_of_mem hmem] using hp
  · rfl

/-- On the unit-ball 3D phase space, for small positive times `0 ≤ t ≤ 1 / 4`, the perturbed
transport evolution `(T_t unitBallInitialDensity)` is strictly positive a.e. on the core
`B_{1/4}(0) × B₁(0)`. -/
theorem unitBall_transportSemigroup_pos_on_core
    (K : Lp ℝ 1 (volume.restrict unitBall3) →L[ℝ] Lp ℝ 1 (volume.restrict unitBall3))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict unitBall3), 0 ≤ g → 0 ≤ K g)
    {σ : ℝ} (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 ≤ t) (ht_small : t ≤ 1 / 4) :
    ∀ᵐ p ∂((phaseMeasure unitBall3 unitBall3).restrict
        (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) ×ˢ unitBall3)),
      0 < (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 K σ).realOperator t
        unitBallInitialDensity p := by
  let core : Set (PhaseSpace 3) := ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) ×ˢ unitBall3
  have hcore_meas : MeasurableSet core :=
    isOpen_ball.measurableSet.prod isOpen_unitBall3.measurableSet
  rw [ae_restrict_iff' hcore_meas]
  have hdom := expShift_freeStream_le_neutronTransportSemigroup
    unitBall3 unitBall3 isOpen_unitBall3 K hK_pos hσ ht unitBall_initial_pos.1
  have hae_dom := (Lp.coeFn_le _ _).mpr hdom
  have hae_smul := Lp.coeFn_smul (Real.exp (-(σ * t)))
    ((freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator t
      unitBallInitialDensity)
  have hae_free := freeStreamOp_apply unitBall3 unitBall3 isOpen_unitBall3 t ht
    unitBallInitialDensity
  have hraw : freeStreamRaw unitBall3 t (unitBallInitialDensity : PhaseSpace 3 → ℝ) =ᵐ[
      phaseMeasure unitBall3 unitBall3]
      freeStreamRaw unitBall3 t
        ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) :=
    freeStreamRaw_ae_eq_of_ae_eq isOpen_unitBall3 ht
      (MemLp.coeFn_toLp memLp_indicator_unitBall3_prod)
  filter_upwards [hae_dom, hae_smul, hae_free, hraw] with p hle hsmul hfree hc
  intro hp_core
  rw [freeStreamSemigroup_realOperator_of_nonneg
    unitBall3 unitBall3 isOpen_unitBall3 ht] at hsmul hle
  have hval : ((freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 t ht
      unitBallInitialDensity : PhaseSpace 3 → ℝ) p) = 1 := by
    rw [hfree, hc, freeStreamRaw_def]
    have hx : ‖p.1‖ < 1 / 4 := by simpa [core, dist_zero_right] using hp_core.1
    have hv : ‖p.2‖ < 1 := by simpa [core, unitBall3, dist_zero_right] using hp_core.2
    classical
    have hsurv : p ∈ survivesSet unitBall3 t := survivesSet_ball_core_subset hx hv ht_small
    split_ifs
    exact Set.indicator_of_mem (shifted_core_mem_ball ht hx hv ht_small) _
  have hpos_left : 0 < ((Real.exp (-(σ * t)) •
      freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 t ht
        unitBallInitialDensity : TransportL1 unitBall3 unitBall3) : PhaseSpace 3 → ℝ) p := by
    change ((Real.exp (-(σ * t)) •
        freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 t ht
          unitBallInitialDensity : TransportL1 unitBall3 unitBall3) : PhaseSpace 3 → ℝ) p =
        (Real.exp (-(σ * t)) •
          (freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 t ht
            unitBallInitialDensity : PhaseSpace 3 → ℝ)) p at hsmul
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hval, mul_one]
    exact Real.exp_pos _
  exact lt_of_lt_of_le hpos_left hle

private lemma neutronTransport_zero_kernel_realOperator {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω) {σ : ℝ} (hσ : 0 ≤ σ)
    {t : ℝ} (ht : 0 ≤ t) :
    (neutronTransportSemigroup Ω V hΩ 0 σ).realOperator t =
      Real.exp (-(σ * t)) • (freeStreamSemigroup Ω V hΩ).realOperator t := by
  let T0 := neutronTransportSemigroup Ω V hΩ 0 σ
  let S_shift :=
    (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.expShift σ
  have hgen_T0 := neutronTransportSemigroup_generator Ω V hΩ 0 hσ
  have hpert0 : transportPerturbation Ω V 0 σ =
      (-σ) • ContinuousLinearMap.id ℝ (TransportL1 Ω V) := by
    ext f : 1
    simp [transportPerturbation_apply, fiberScatteringOp_zero]
  have hgen_shift : S_shift.generator =
      LinearPMap.subScalar
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator σ :=
    (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator_expShift σ
  have hgen_eq : T0.generator = S_shift.generator := by
    rw [hgen_T0, hgen_shift]
    calc (transportPerturbation Ω V 0 σ : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
            (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator
        = (((0 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) -
              σ • LinearMap.id) +ᵥ
            (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator) := by
            congr 1
            rw [hpert0]
            ext f
            simp
      _ = LinearPMap.subScalar
            (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator σ := by
            rw [← LinearPMap.subScalar_vadd (f := (0 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V)) σ,
              zero_vadd]
  have heq := TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq hgen_eq
  dsimp only [T0] at heq
  rw [heq]
  exact (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.expShift_realOperator_of_nonneg
    σ t ht

private noncomputable def unitBallAxisVec (c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![c, 0, 0]

private lemma unitBallAxisVec_apply_zero (c : ℝ) : unitBallAxisVec c 0 = c := rfl
private lemma unitBallAxisVec_apply_one (c : ℝ) : unitBallAxisVec c 1 = 0 := rfl
private lemma unitBallAxisVec_apply_two (c : ℝ) : unitBallAxisVec c 2 = 0 := rfl

private lemma norm_unitBallAxisVec (c : ℝ) : ‖unitBallAxisVec c‖ = |c| := by
  have hsq : ∑ i : Fin 3, ‖unitBallAxisVec c i‖ ^ 2 = |c| ^ 2 := by
    rw [Fin.sum_univ_three, unitBallAxisVec_apply_zero, unitBallAxisVec_apply_one,
      unitBallAxisVec_apply_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq (abs_nonneg c)]

private lemma phaseMeasure_ball_prod_pos {x₀ v₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (hx : ball x₀ r ⊆ unitBall3) (hv : ball v₀ r ⊆ unitBall3) :
    0 < phaseMeasure unitBall3 unitBall3 (ball x₀ r ×ˢ ball v₀ r) := by
  rw [phaseMeasure_def, Measure.prod_prod]
  have h1 : 0 < volume.restrict unitBall3 (ball x₀ r) := by
    rw [Measure.restrict_apply isOpen_ball.measurableSet, Set.inter_eq_left.mpr hx]
    exact measure_ball_pos volume x₀ hr
  have h2 : 0 < volume.restrict unitBall3 (ball v₀ r) := by
    rw [Measure.restrict_apply isOpen_ball.measurableSet, Set.inter_eq_left.mpr hv]
    exact measure_ball_pos volume v₀ hr
  exact ENNReal.mul_pos h1.ne' h2.ne'

private lemma unitBall_freeStream_strict_mass_loss_of_escape {t : ℝ} (ht : 0 ≤ t)
    {escapeSet : Set (PhaseSpace 3)}
    (hescape_pos : 0 < phaseMeasure unitBall3 unitBall3 escapeSet)
    (hescape_sub : escapeSet ⊆ unitBall3 ×ˢ unitBall3)
    (hescape_zero : ∀ p ∈ escapeSet,
      freeStreamRaw unitBall3 t
        ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) p = 0) :
    ∫ p, (freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator t
        unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 <
      ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 := by
  let μ := phaseMeasure unitBall3 unitBall3
  rw [freeStreamSemigroup_realOperator_of_nonneg unitBall3 unitBall3 isOpen_unitBall3 ht]
  let g1 : PhaseSpace 3 → ℝ :=
    freeStreamRaw unitBall3 t ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)))
  let g2 : PhaseSpace 3 → ℝ := (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))
  have hint_eq1 : ∫ p, freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 t ht
      unitBallInitialDensity p ∂μ = ∫ p, g1 p ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [freeStreamOp_apply unitBall3 unitBall3 isOpen_unitBall3 t ht
        unitBallInitialDensity,
      freeStreamRaw_ae_eq_of_ae_eq isOpen_unitBall3 ht
        (MemLp.coeFn_toLp memLp_indicator_unitBall3_prod)] with p hp1 hp2
    exact hp1.trans hp2
  have hint_eq2 : ∫ p, unitBallInitialDensity p ∂μ = ∫ p, g2 p ∂μ :=
    integral_congr_ae (MemLp.coeFn_toLp memLp_indicator_unitBall3_prod)
  rw [hint_eq1, hint_eq2]
  have hg1_int : Integrable g1 μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp (freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 t ht
      unitBallInitialDensity))).congr
      ((freeStreamOp_apply unitBall3 unitBall3 isOpen_unitBall3 t ht
        unitBallInitialDensity).trans
        (freeStreamRaw_ae_eq_of_ae_eq isOpen_unitBall3 ht
          (MemLp.coeFn_toLp memLp_indicator_unitBall3_prod)))
  have hg2_int : Integrable g2 μ := memLp_one_iff_integrable.mp memLp_indicator_unitBall3_prod
  have hle_ae : g1 ≤ᵐ[μ] g2 := by
    filter_upwards [ae_mem_unitBall3_prod] with p hp
    simp only [g2, Set.indicator_of_mem hp]
    dsimp only [g1]
    classical
    rw [freeStreamRaw_def]
    split_ifs
    · by_cases hmem' : (p.1 - t • p.2, p.2) ∈ unitBall3 ×ˢ unitBall3
      · rw [Set.indicator_of_mem hmem']
      · rw [Set.indicator_of_notMem hmem']; exact zero_le_one
    · exact zero_le_one
  have hdiff_pos : 0 < ∫ p, (g2 p - g1 p) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hle_ae.mono fun _ h ↦ sub_nonneg.mpr h)
      (hg2_int.sub hg1_int)]
    refine lt_of_lt_of_le hescape_pos (measure_mono fun p hp ↦ ?_)
    have hp1 : p ∈ unitBall3 ×ˢ unitBall3 := hescape_sub hp
    simp only [Function.mem_support, ne_eq]
    have hg2_p : g2 p = 1 := Set.indicator_of_mem hp1 _
    have hg1_p : g1 p = 0 := hescape_zero p hp
    rw [hg2_p, hg1_p, sub_zero]
    exact one_ne_zero
  have hsub := integral_sub hg2_int hg1_int
  linarith

/-- With pure absorption (`K = 0`, `σ ≥ 0`), particles in `unitBallInitialDensity` with
`1 / 2 < ‖v‖ < 1` escape `unitBall3` by time `t = 4`, causing strict boundary mass loss. -/
theorem unitBall_strict_mass_loss {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ p, (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 0 σ).realOperator 4
        unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 <
      ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 := by
  let μ := phaseMeasure unitBall3 unitBall3
  rw [neutronTransport_zero_kernel_realOperator unitBall3 unitBall3 isOpen_unitBall3 hσ
    (by norm_num)]
  have hsmul_le : ∫ p, (Real.exp (-(σ * 4)) •
        (freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator 4
          unitBallInitialDensity) p ∂μ ≤
      ∫ p, (freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator 4
          unitBallInitialDensity p ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_smul _ _)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    have hexp_le : Real.exp (-(σ * 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hint_nn : 0 ≤ ∫ p,
        (freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator 4
          unitBallInitialDensity p ∂μ := by
      refine integral_nonneg_of_ae ?_
      have hfree_nn : (0 : TransportL1 unitBall3 unitBall3) ≤
          (freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator 4
            unitBallInitialDensity :=
        freeStreamSemigroup_nonneg unitBall3 unitBall3 isOpen_unitBall3 (by norm_num)
          unitBall_initial_pos.1
      filter_upwards [(Lp.coeFn_le 0 _).mpr hfree_nn, Lp.coeFn_zero ℝ 1 μ] with p hp h0
      rwa [h0, Pi.zero_apply] at hp
    exact mul_le_of_le_one_left hint_nn hexp_le
  refine hsmul_le.trans_lt ?_
  let escapeSet : Set (PhaseSpace 3) :=
    unitBall3 ×ˢ (unitBall3 \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
  have hescape_zero : ∀ p ∈ escapeSet,
      freeStreamRaw unitBall3 4
        ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) p = 0 := by
    rintro ⟨x, v⟩ ⟨hx, _, hv_out⟩
    classical
    rw [freeStreamRaw_def]
    split_ifs with hsurv
    · exfalso
      have h4 := hsurv 4 ⟨by norm_num, le_rfl⟩
      rw [unitBall3, mem_ball, dist_zero_right] at hx h4
      rw [mem_closedBall, dist_zero_right, not_le] at hv_out
      have htri : ‖(4 : ℝ) • v‖ ≤ ‖x‖ + ‖x - (4 : ℝ) • v‖ := by
        calc ‖(4 : ℝ) • v‖ = ‖x - (x - (4 : ℝ) • v)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - (4 : ℝ) • v‖ := norm_sub_le _ _
      have h4v : 2 < ‖(4 : ℝ) • v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      linarith
    · rfl
  have hescape_pos : 0 < μ escapeSet := by
    change 0 < phaseMeasure unitBall3 unitBall3 escapeSet
    rw [phaseMeasure_def, Measure.prod_prod]
    have hV_sub_nonempty :
        (unitBall3 \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)).Nonempty := by
      let v₀ : EuclideanSpace ℝ (Fin 3) := unitBallAxisVec (3 / 4)
      have hv₀_norm : ‖v₀‖ = 3 / 4 := by
        rw [norm_unitBallAxisVec, abs_of_pos (by norm_num)]
      refine ⟨v₀, ?_, ?_⟩
      · rw [unitBall3, mem_ball, dist_zero_right, hv₀_norm]
        norm_num
      · rw [mem_closedBall, dist_zero_right, not_le, hv₀_norm]
        norm_num
    have hV_sub_open : IsOpen (unitBall3 \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) :=
      isOpen_unitBall3.sdiff isClosed_closedBall
    have h1 : 0 < volume.restrict unitBall3 unitBall3 := by
      rw [Measure.restrict_apply isOpen_unitBall3.measurableSet, Set.inter_self]
      exact volume_unitBall3_pos
    have h2 : 0 < volume.restrict unitBall3
        (unitBall3 \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) := by
      rw [Measure.restrict_apply hV_sub_open.measurableSet,
        Set.inter_eq_left.mpr Set.sdiff_subset]
      exact hV_sub_open.measure_pos volume hV_sub_nonempty
    exact ENNReal.mul_pos h1.ne' h2.ne'
  exact unitBall_freeStream_strict_mass_loss_of_escape (by norm_num) hescape_pos
    (fun _ hp ↦ ⟨hp.1, hp.2.1⟩) hescape_zero

/-- The Lebesgue measure restricted to `unitBall3` is a finite measure. -/
theorem isFiniteMeasure_restrict_unitBall3 :
    IsFiniteMeasure (volume.restrict unitBall3) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply_univ]
    exact volume_unitBall3_lt_top

/-- The real-valued volume `(volume unitBall3).toReal` of the unit ball in `ℝ³` is strictly
positive. -/
theorem volume_unitBall3_toReal_pos : 0 < (volume unitBall3).toReal :=
  ENNReal.toReal_pos volume_unitBall3_pos.ne' volume_unitBall3_lt_top.ne

private noncomputable def unitBallVelocityIntegralCLM :
    Lp ℝ 1 (volume.restrict unitBall3) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ v, g v ∂volume.restrict unitBall3
      map_add' := fun g₁ g₂ ↦
        (integral_congr_ae (Lp.coeFn_add g₁ g₂)).trans
          (integral_add (memLp_one_iff_integrable.mp (Lp.memLp g₁))
            (memLp_one_iff_integrable.mp (Lp.memLp g₂)))
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (integral_congr_ae (Lp.coeFn_smul c g)).trans
          (integral_const_mul c (g : EuclideanSpace ℝ (Fin 3) → ℝ)) }
    1
    fun g ↦ by
      rw [one_mul, Real.norm_eq_abs, MeasureTheory.L1.norm_eq_integral_norm]
      exact abs_integral_le_integral_abs

/-- Conservative isotropic velocity scattering operator on `L¹(B₁(0))`, mapping `φ` to
`|B₁(0)|⁻¹ (∫_{B₁(0)} φ) 1_{B₁(0)}`. -/
noncomputable def unitBallIsotropicScattering :
    Lp ℝ 1 (volume.restrict unitBall3) →L[ℝ] Lp ℝ 1 (volume.restrict unitBall3) :=
  let _ : IsFiniteMeasure (volume.restrict unitBall3) := isFiniteMeasure_restrict_unitBall3
  (volume unitBall3).toReal⁻¹ •
    unitBallVelocityIntegralCLM.smulRight (Lp.const 1 (volume.restrict unitBall3) (1 : ℝ))

/-- Formula for applying `unitBallIsotropicScattering` to an element `g ∈ L¹(B₁(0))`. -/
theorem unitBallIsotropicScattering_apply (g : Lp ℝ 1 (volume.restrict unitBall3)) :
    let _ : IsFiniteMeasure (volume.restrict unitBall3) := isFiniteMeasure_restrict_unitBall3
    unitBallIsotropicScattering g =
      (((volume unitBall3).toReal⁻¹ * ∫ v, g v ∂volume.restrict unitBall3) : ℝ) •
        Lp.const 1 (volume.restrict unitBall3) (1 : ℝ) := by
  let _ : IsFiniteMeasure (volume.restrict unitBall3) := isFiniteMeasure_restrict_unitBall3
  change ((volume unitBall3).toReal⁻¹ •
      unitBallVelocityIntegralCLM.smulRight (Lp.const 1 (volume.restrict unitBall3) (1 : ℝ))) g = _
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
  rfl

/-- `unitBallIsotropicScattering` preserves nonnegativity in `L¹(B₁(0))`. -/
theorem unitBallIsotropicScattering_nonneg (g : Lp ℝ 1 (volume.restrict unitBall3))
    (hg : 0 ≤ g) :
    0 ≤ unitBallIsotropicScattering g := by
  let _ : IsFiniteMeasure (volume.restrict unitBall3) := isFiniteMeasure_restrict_unitBall3
  rw [unitBallIsotropicScattering_apply]
  have hint_nn : 0 ≤ ∫ v, g v ∂volume.restrict unitBall3 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [(Lp.coeFn_le 0 g).mpr hg,
      Lp.coeFn_zero ℝ 1 (volume.restrict unitBall3)] with v hv h0
    rwa [h0, Pi.zero_apply] at hv
  have hc_nn : 0 ≤ (volume unitBall3).toReal⁻¹ * ∫ v, g v ∂volume.restrict unitBall3 :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hint_nn
  have hconst_nn : (0 : Lp ℝ 1 (volume.restrict unitBall3)) ≤
      Lp.const 1 (volume.restrict unitBall3) (1 : ℝ) := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_const 1 (volume.restrict unitBall3) (1 : ℝ),
      Lp.coeFn_zero ℝ 1 (volume.restrict unitBall3)] with v hv h0
    rw [h0, Pi.zero_apply, hv]
    exact zero_le_one
  exact smul_nonneg hc_nn hconst_nn

/-- `unitBallIsotropicScattering` conserves the velocity integral on `B₁(0)`. -/
theorem unitBallIsotropicScattering_integral_eq (g : Lp ℝ 1 (volume.restrict unitBall3)) :
    ∫ v, unitBallIsotropicScattering g v ∂volume.restrict unitBall3 =
      ∫ v, g v ∂volume.restrict unitBall3 := by
  let _ : IsFiniteMeasure (volume.restrict unitBall3) := isFiniteMeasure_restrict_unitBall3
  rw [unitBallIsotropicScattering_apply]
  let c : ℝ := (volume unitBall3).toReal⁻¹ * ∫ v, g v ∂volume.restrict unitBall3
  rw [integral_congr_ae (Lp.coeFn_smul c (Lp.const 1 (volume.restrict unitBall3) (1 : ℝ)))]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_congr_ae (Lp.coeFn_const 1 (volume.restrict unitBall3) (1 : ℝ))]
  simp only [Function.const_apply, integral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply_univ]
  have hvol_ne : (volume unitBall3).toReal ≠ 0 := volume_unitBall3_toReal_pos.ne'
  dsimp only [c]
  field_simp [hvol_ne]

/-- Almost-everywhere evaluation of `unitBallIsotropicScattering` on the indicator of a centered
open ball `ball 0 ρ` in `L¹(B₁(0))`. -/
theorem unitBallIsotropicScattering_indicator_ball {ρ : ℝ}
    (hW_mem : MemLp ((ball (0 : EuclideanSpace ℝ (Fin 3)) ρ).indicator
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))) 1 (volume.restrict unitBall3)) :
    (unitBallIsotropicScattering
      (hW_mem.toLp ((ball (0 : EuclideanSpace ℝ (Fin 3)) ρ).indicator
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)))) :
      EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict unitBall3]
      fun _ ↦ ((volume unitBall3).toReal⁻¹ *
        (volume (unitBall3 ∩ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)).toReal) := by
  let _ : IsFiniteMeasure (volume.restrict unitBall3) := isFiniteMeasure_restrict_unitBall3
  let g := hW_mem.toLp
    ((ball (0 : EuclideanSpace ℝ (Fin 3)) ρ).indicator (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)))
  have hg_int : ∫ v, g v ∂volume.restrict unitBall3 =
      (volume (unitBall3 ∩ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)).toReal := by
    rw [integral_congr_ae (MemLp.coeFn_toLp hW_mem),
      integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply isOpen_ball.measurableSet, Set.inter_comm]
  rw [unitBallIsotropicScattering_apply, hg_int]
  filter_upwards [Lp.coeFn_smul
      ((volume unitBall3).toReal⁻¹ *
        (volume (unitBall3 ∩ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)).toReal)
      (Lp.const 1 (volume.restrict unitBall3) (1 : ℝ)),
    Lp.coeFn_const 1 (volume.restrict unitBall3) (1 : ℝ)] with v hsmul hconst
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hconst, Function.const_apply, mul_one]

/-- Under the free-streaming semigroup on `B₁(0) × B₁(0)`, `unitBallInitialDensity` undergoes
strict boundary mass loss for every `t > 0`. -/
theorem unitBall_freeStream_strict_mass_loss {t : ℝ} (ht : 0 < t) :
    ∫ p, (freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3).realOperator t
        unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 <
      ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 := by
  let μ := phaseMeasure unitBall3 unitBall3
  let δ : ℝ := min (t / 8) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_quart : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_t8 : δ ≤ t / 8 := min_le_left _ _
  let x₀ : EuclideanSpace ℝ (Fin 3) := unitBallAxisVec (-1 + δ)
  let v₀ : EuclideanSpace ℝ (Fin 3) := unitBallAxisVec (3 / 4)
  have hx₀_norm : ‖x₀‖ = 1 - δ := by
    rw [norm_unitBallAxisVec, abs_of_nonpos (by linarith)]
    ring
  have hv₀_norm : ‖v₀‖ = 3 / 4 := by
    rw [norm_unitBallAxisVec, abs_of_pos (by norm_num)]
  let r_esc : ℝ := min (δ / 2) (min (1 / 8) (δ / (2 * (t + 1))))
  have hr_esc_pos : 0 < r_esc := by positivity
  let escapeSet : Set (PhaseSpace 3) := ball x₀ r_esc ×ˢ ball v₀ r_esc
  have hx_sub : ball x₀ r_esc ⊆ unitBall3 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [unitBall3, mem_ball, dist_zero_right]
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    calc ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := htri
      _ < r_esc + (1 - δ) := add_lt_add_of_lt_of_le hx hx₀_norm.le
      _ ≤ δ / 2 + (1 - δ) := by gcongr; exact min_le_left _ _
      _ = 1 - δ / 2 := by ring
      _ < 1 := by linarith
  have hv_sub : ball v₀ r_esc ⊆ unitBall3 := fun v hv ↦ by
    rw [mem_ball, dist_eq_norm] at hv
    rw [unitBall3, mem_ball, dist_zero_right]
    have htri : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by
      calc ‖v‖ = ‖(v - v₀) + v₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
    calc ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := htri
      _ < r_esc + 3 / 4 := add_lt_add_of_lt_of_le hv hv₀_norm.le
      _ ≤ 1 / 8 + 3 / 4 := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ < 1 := by norm_num
  have hescape_sub : escapeSet ⊆ unitBall3 ×ˢ unitBall3 := Set.prod_mono hx_sub hv_sub
  have hx₀_0 : x₀ 0 = -1 + δ := unitBallAxisVec_apply_zero _
  have hv₀_0 : v₀ 0 = 3 / 4 := unitBallAxisVec_apply_zero _
  have hescape_zero : ∀ p ∈ escapeSet,
      freeStreamRaw unitBall3 t
        ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) p = 0 := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    rw [mem_ball, dist_eq_norm] at hx hv
    classical
    rw [freeStreamRaw_def]
    split_ifs with hsurv
    · exfalso
      have h_end := hsurv t ⟨ht.le, le_rfl⟩
      rw [unitBall3, mem_ball, dist_zero_right] at h_end
      have hr1 : r_esc ≤ δ / 2 := min_le_left _ _
      have hr2 : r_esc ≤ δ / (2 * (t + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hcoord : (x - t • v) 0 < -1 := by
        have hx0 : x 0 - x₀ 0 ≤ ‖x - x₀‖ := by
          have := PiLp.norm_apply_le (x - x₀) 0
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans this
        have hv0 : -(v 0 - v₀ 0) ≤ ‖v - v₀‖ := by
          have := PiLp.norm_apply_le (v - v₀) 0
          rw [Real.norm_eq_abs] at this
          exact (neg_le_abs _).trans this
        have hx_ub : x 0 < -1 + δ + δ / 2 := by linarith [hx₀_0]
        have hv_lb : 3 / 4 - δ / (2 * (t + 1)) < v 0 := by linarith [hv₀_0]
        have htr : t * (δ / (2 * (t + 1))) ≤ δ / 2 := by
          have ht1 : (0 : ℝ) < t + 1 := by positivity
          have hfrac : t / (t + 1) ≤ 1 := (div_le_one ht1).mpr (by linarith)
          have hmul : (t / (t + 1)) * (δ / 2) ≤ 1 * (δ / 2) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
          have heq : t * (δ / (2 * (t + 1))) = (t / (t + 1)) * (δ / 2) := by
            field_simp [ht1.ne']
          linarith
        have htv : t * (3 / 4) - t * (δ / (2 * (t + 1))) < t * v 0 := by
          have h1 : t * (3 / 4 - δ / (2 * (t + 1))) < t * v 0 :=
            mul_lt_mul_of_pos_left hv_lb ht
          linarith
        have hcomp : (x - t • v) 0 = x 0 - t * v 0 := by simp [smul_eq_mul]
        rw [hcomp]
        linarith [show 8 * δ ≤ t from by linarith]
      have hnorm_ge : 1 < ‖x - t • v‖ := by
        have := PiLp.norm_apply_le (x - t • v) 0
        rw [Real.norm_eq_abs] at this
        linarith [neg_le_abs ((x - t • v) 0)]
      linarith
    · rfl
  exact unitBall_freeStream_strict_mass_loss_of_escape ht.le
    (phaseMeasure_ball_prod_pos hr_esc_pos hx_sub hv_sub) hescape_sub hescape_zero

/-- Under the coupled transport semigroup with conservative isotropic scattering
`unitBallIsotropicScattering` and unit collision frequency `σ = 1` on `B₁(0) × B₁(0)`,
`unitBallInitialDensity` undergoes strict boundary mass loss for every `t > 0`. -/
theorem unitBall_isotropic_strict_mass_loss {t : ℝ} (ht : 0 < t) :
    ∫ p, (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
        unitBallIsotropicScattering 1).realOperator t unitBallInitialDensity p
      ∂phaseMeasure unitBall3 unitBall3 <
      ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 := by
  let μ := phaseMeasure unitBall3 unitBall3
  let K := unitBallIsotropicScattering
  let T := neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 K 1
  let S₀ := freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3
  let I₁ : TransportL1 unitBall3 unitBall3 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ p, h p ∂μ
        map_add' := fun h₁ h₂ ↦
          (integral_congr_ae (Lp.coeFn_add h₁ h₂)).trans
            (integral_add (memLp_one_iff_integrable.mp (Lp.memLp h₁))
              (memLp_one_iff_integrable.mp (Lp.memLp h₂)))
        map_smul' := fun c h ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          exact (integral_congr_ae (Lp.coeFn_smul c h)).trans
            (integral_const_mul c (h : PhaseSpace 3 → ℝ)) }
      1
      fun h ↦ by
        rw [one_mul, Real.norm_eq_abs, MeasureTheory.L1.norm_eq_integral_norm]
        exact abs_integral_le_integral_abs
  have hduh := neutronTransportSemigroup_duhamel_left unitBall3 unitBall3 isOpen_unitBall3 K
    zero_le_one ht.le unitBallInitialDensity
  have hI₁_duh : I₁ (T.realOperator t unitBallInitialDensity) =
      Real.exp (-t) * I₁ (S₀.realOperator t unitBallInitialDensity) +
        I₁ (∫ s in Set.Ioc 0 t,
          (Real.exp (-(t - s))) •
            S₀.realOperator (t - s) (fiberScatteringOp unitBall3 unitBall3 K
              (T.realOperator s unitBallInitialDensity))) := by
    have hduh' := congrArg I₁ hduh
    simpa [T, S₀, K, one_mul, map_add, map_smul] using hduh'
  have hint_on : IntegrableOn (fun s : ℝ ↦
      (Real.exp (-(t - s))) •
        S₀.realOperator (t - s) (fiberScatteringOp unitBall3 unitBall3 K
          (T.realOperator s unitBallInitialDensity))) (Set.Ioc 0 t) := by
    have hcont : Continuous fun s : ℝ ↦
        (Real.exp (-(t - s))) •
          S₀.realOperator (t - s) (fiberScatteringOp unitBall3 unitBall3 K
            (T.realOperator s unitBallInitialDensity)) := by
      have h1 : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) := by fun_prop
      have h2 : Continuous fun s : ℝ ↦
          S₀.toStronglyContinuousSemigroup.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K (T.realOperator s unitBallInitialDensity)) :=
        continuous_iff_continuousAt.mpr fun s ↦
          S₀.toStronglyContinuousSemigroup.tendsto_realOperator_apply
            ((continuous_const.sub continuous_id).continuousAt (x := s))
            (((fiberScatteringOp unitBall3 unitBall3 K).continuous.comp
              (T.continuous_realOperator_apply unitBallInitialDensity)).continuousAt (x := s))
      exact h1.smul h2
    exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcomm := ContinuousLinearMap.integral_comp_comm I₁ hint_on
  rw [← hcomm] at hI₁_duh
  have hbound_int : ∫ s in Set.Ioc 0 t,
      I₁ ((Real.exp (-(t - s))) •
        S₀.realOperator (t - s) (fiberScatteringOp unitBall3 unitBall3 K
          (T.realOperator s unitBallInitialDensity))) ≤
      ∫ s in Set.Ioc 0 t, Real.exp (-(t - s)) * I₁ unitBallInitialDensity := by
    refine setIntegral_mono_on (I₁.integrable_comp hint_on)
      (((by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(t - s)) * I₁ unitBallInitialDensity).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun s hs ↦ ?_
    rw [map_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hTs_nn : 0 ≤ T.realOperator s unitBallInitialDensity :=
      neutronTransportSemigroup_nonneg unitBall3 unitBall3 isOpen_unitBall3 K
        unitBallIsotropicScattering_nonneg zero_le_one hs.1.le unitBall_initial_pos.1
    have hKTs_nn : 0 ≤ fiberScatteringOp unitBall3 unitBall3 K
        (T.realOperator s unitBallInitialDensity) :=
      fiberScatteringOp_nonneg unitBall3 unitBall3 unitBallIsotropicScattering_nonneg hTs_nn
    calc I₁ (S₀.realOperator (t - s) (fiberScatteringOp unitBall3 unitBall3 K
            (T.realOperator s unitBallInitialDensity)))
        ≤ I₁ (fiberScatteringOp unitBall3 unitBall3 K
            (T.realOperator s unitBallInitialDensity)) :=
          integral_freeStreamSemigroup_le unitBall3 unitBall3 isOpen_unitBall3
            (sub_nonneg.mpr hs.2) hKTs_nn
      _ ≤ I₁ (T.realOperator s unitBallInitialDensity) :=
          integral_fiberScatteringOp_le unitBall3 unitBall3 unitBallIsotropicScattering_nonneg
            (fun g _ ↦ (unitBallIsotropicScattering_integral_eq g).le) hTs_nn
      _ ≤ I₁ unitBallInitialDensity :=
          integral_neutronTransportSemigroup_le unitBall3 unitBall3 isOpen_unitBall3 K
            unitBallIsotropicScattering_nonneg
            (fun g _ ↦ (unitBallIsotropicScattering_integral_eq g).le)
            zero_le_one hs.1.le unitBall_initial_pos.1
  have hexp_int : ∫ s in Set.Ioc 0 t, Real.exp (-(t - s)) * I₁ unitBallInitialDensity =
      (1 - Real.exp (-t)) * I₁ unitBallInitialDensity := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le ht.le]
    have hftc : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) =
        Real.exp (-(t - t)) - Real.exp (-(t - 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (-(t - s)))
        (fun s _ ↦ ?_) ((by fun_prop : Continuous fun s ↦ Real.exp (-(t - s))).intervalIntegrable
          0 t)
      have hd : HasDerivAt (fun s : ℝ ↦ s - t) 1 s := (hasDerivAt_id s).sub_const t
      have hexp : HasDerivAt (Real.exp ∘ fun s : ℝ ↦ s - t) (Real.exp (s - t) * 1) s :=
        (Real.hasDerivAt_exp (s - t)).comp s hd
      simpa [Function.comp_def, neg_sub] using hexp
    rw [hftc, sub_self, neg_zero, Real.exp_zero, sub_zero]
  have hS0_strict : I₁ (S₀.realOperator t unitBallInitialDensity) < I₁ unitBallInitialDensity :=
    unitBall_freeStream_strict_mass_loss ht
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  change I₁ (T.realOperator t unitBallInitialDensity) < I₁ unitBallInitialDensity
  calc I₁ (T.realOperator t unitBallInitialDensity)
      = Real.exp (-t) * I₁ (S₀.realOperator t unitBallInitialDensity) +
          ∫ s in Set.Ioc 0 t,
            I₁ ((Real.exp (-(t - s))) •
              S₀.realOperator (t - s) (fiberScatteringOp unitBall3 unitBall3 K
                (T.realOperator s unitBallInitialDensity))) := hI₁_duh
    _ ≤ Real.exp (-t) * I₁ (S₀.realOperator t unitBallInitialDensity) +
          (1 - Real.exp (-t)) * I₁ unitBallInitialDensity := by
        gcongr
        exact hbound_int.trans_eq hexp_int
    _ < Real.exp (-t) * I₁ unitBallInitialDensity +
          (1 - Real.exp (-t)) * I₁ unitBallInitialDensity := by
        gcongr
    _ = I₁ unitBallInitialDensity := by ring

end Concrete3DUnitBall

end Papers.arxiv_2206_12249
end
