module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2206_00572.ContinuousBGK
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Sequences
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Existence of Discrete Equilibrium Multipliers (Section 3, Theorem 2.1, Remark 3.6)

Formalization of Section 3 (`sec:dis_equil`), Theorem 2.1 (`thm:alpha`), and Remark 3.6
(`L543–556`, with Erratum #1) of Huang, Chen, and Yong, *Discrete-velocity-direction models of
BGK-type with minimum entropy: I. Basic idea* (`arXiv:2206.00572v1`), under standard Lean axioms:

* **Realizability (Lemma 3.1, `prop:rhoimage`)**: `dvdmRhoPos_of_ne_zero`,
  `dvdmMinimumSlipFactor`, `dvdmVelSlipFactor`, `dvdm_energy_gt_realizability_bound`,
  `exists_dvdmRealizabilityWeights`.
* **Boundary & ray coercivity (Lemmas 3.3–3.4)**: `dvdmDualObj_ge_linear_exp`,
  `dvdmDualObj_tendsto_atTop_of_last_tendsto_zero`, `dvdmNegSphere`,
  `dvdmDualObj_uniform_ray_tendsto`.
* **Compactness & Theorem 2.1**: `isCompact_dvdmDualObj_sublevel`, `exists_dvdmDualObj_isMinOn`,
  `exists_dvdmExpEquil_of_macroVec`.
* **Variance relation (Remark 3.6) & Erratum #1**: `dvdmEquil_energy_temperature_eq`,
  `dvdmSigmaSq_le_mul_contTemperature`, `dvdmSigmaSq_lt_mul_contTemperature_of_vel_ne_zero`,
  `erratum1_sigmaSq_eq_mul_contTemperature_at_zero_velocity`.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! ## Section 1: Moment Integrability and Macroscopic Realizability (Lemma 3.1) -/

private lemma integrable_of_smul_dvdmElemMoment {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {f : Fin N → ℝ → ℝ}
    (hf : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) (m : Fin N) :
    Integrable (f m) :=
  ((innerSL ℝ (dvdmPack (1 : ℝ) (0 : EuclideanSpace ℝ (Fin D)) 0)).integrable_comp (hf m)).congr
    (Eventually.of_forall fun ξ ↦ by simp [dvdmElemMoment_def, inner_smul_right])

private lemma integrable_sq_mul_of_smul_dvdmElemMoment {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {f : Fin N → ℝ → ℝ}
    (hf : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2 * f m ξ) :=
  ((innerSL ℝ (dvdmPack (0 : ℝ) (0 : EuclideanSpace ℝ (Fin D)) 2)).integrable_comp (hf m)).congr
    (Eventually.of_forall fun ξ ↦ by simp [dvdmElemMoment_def, inner_smul_right]; ring)

private lemma integrable_mul_of_smul_dvdmElemMoment {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {f : Fin N → ℝ → ℝ} (hf_nn : ∀ m ξ, 0 ≤ f m ξ)
    (hf : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ ξ * f m ξ) := by
  have h0 := integrable_of_smul_dvdmElemMoment l hf m
  refine (h0.add (integrable_sq_mul_of_smul_dvdmElemMoment l hf m)).mono'
    (measurable_id.aestronglyMeasurable.mul h0.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn m ξ), Pi.add_apply]
  nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1), abs_nonneg ξ, hf_nn m ξ]

/-- **Positivity of macroscopic density and direction count (`prop:rhoimage`, part 1)**:
for nonnegative `f` with integrable elementary moments and `dvdmMacroVec l f ≠ 0`, both the total
density `ρ = dvdmHead (dvdmMacroVec l f)` and the direction count `N` are strictly positive. -/
theorem dvdmRhoPos_of_ne_zero {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    {f : Fin N → ℝ → ℝ} (hf_nonneg : ∀ m ξ, 0 ≤ f m ξ)
    (hf_mom : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_ne : dvdmMacroVec l f ≠ 0) :
    0 < dvdmHead (dvdmMacroVec l f) ∧ 0 < N := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ by
    subst hN0; exact h_ne (by simp [dvdmMacroVec_apply])
  have hρ_nn : 0 ≤ dvdmHead (dvdmMacroVec l f) := by
    rw [dvdmHead_dvdmMacroVec l hf_mom]; exact dvdmBracket_nonneg hf_nonneg
  refine ⟨lt_of_le_of_ne hρ_nn (Ne.symm fun h0 ↦ h_ne ?_), hN⟩
  rw [dvdmHead_dvdmMacroVec l hf_mom, dvdmBracket_apply] at h0; rw [dvdmMacroVec_apply]
  refine Finset.sum_eq_zero fun m _ ↦ integral_eq_zero_of_ae ?_
  have hm0 : (∫ ξ : ℝ, f m ξ) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    integral_nonneg (hf_nonneg k)).mp h0 m (Finset.mem_univ m)
  exact ((integral_eq_zero_iff_of_nonneg (hf_nonneg m)
    (integrable_of_smul_dvdmElemMoment l hf_mom m)).mp hm0).mono fun ξ hξ ↦ by simp [hξ]

/-- Minimum `ℓ¹`-norm factor `s_min(e) = inf { ∑_m |a_m| : ∑_m a_m l_m = e }` for representing
a direction `e ∈ ℝ^D` by the discrete velocity directions `l`. -/
noncomputable def dvdmMinimumSlipFactor {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (e : EuclideanSpace ℝ (Fin D)) : ℝ :=
  sInf {s : ℝ | ∃ a : Fin N → ℝ, (∑ m : Fin N, a m • l m) = e ∧ s = ∑ m : Fin N, |a m|}

theorem dvdmMinimumSlipFactor_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) :
    dvdmMinimumSlipFactor l = fun e : EuclideanSpace ℝ (Fin D) ↦
      sInf {s : ℝ | ∃ a : Fin N → ℝ, (∑ m : Fin N, a m • l m) = e ∧ s = ∑ m : Fin N, |a m|} := by
  rfl

@[simp, grind =]
theorem dvdmMinimumSlipFactor_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (e : EuclideanSpace ℝ (Fin D)) : dvdmMinimumSlipFactor l e =
      sInf {s : ℝ | ∃ a : Fin N → ℝ, (∑ m : Fin N, a m • l m) = e ∧ s = ∑ m : Fin N, |a m|} := by
  rfl

/-- Direction-dependent slip factor `s_min(U)` equal to `1` when `U = 0` and
`dvdmMinimumSlipFactor l (‖U‖⁻¹ • U)` when `U ≠ 0`. -/
noncomputable def dvdmVelSlipFactor {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if U = 0 then 1 else dvdmMinimumSlipFactor l (‖U‖⁻¹ • U)

theorem dvdmVelSlipFactor_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) :
    dvdmVelSlipFactor l = fun U : EuclideanSpace ℝ (Fin D) ↦
      if U = 0 then 1 else dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) := by rfl

@[simp, grind =]
theorem dvdmVelSlipFactor_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) :
    dvdmVelSlipFactor l U = if U = 0 then 1 else dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) := by rfl

/-- Surjectivity of the direction span: whenever `IsDvdmDirectionSet l`, every vector
`e : EuclideanSpace ℝ (Fin D)` is a linear combination `∑ m, a m • l m`. -/
theorem exists_dvdm_coeff_of_isDvdmDirectionSet {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l)
    (e : EuclideanSpace ℝ (Fin D)) :
    ∃ a : Fin N → ℝ, (∑ m : Fin N, a m • l m) = e := by
  let T : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    { toFun := fun a ↦ ∑ m : Fin N, a m • l m
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin D)) := LinearMap.range T
  have _ : K.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_completeSpace.mpr (FiniteDimensional.completeSpace ℝ K)
  have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr fun η hη ↦ by
    rw [Submodule.mem_bot]
    exact hl.full_rank η fun m ↦ by simpa [real_inner_comm] using
      (Submodule.mem_orthogonal K η).mp hη (l m) ⟨Pi.single m 1, by simp [T]⟩)
  have he : e ∈ K := htop ▸ Submodule.mem_top
  exact he

private lemma bddBelow_dvdmSlipSet {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (e : EuclideanSpace ℝ (Fin D)) :
    BddBelow {s : ℝ | ∃ a : Fin N → ℝ, (∑ m : Fin N, a m • l m) = e ∧ s = ∑ m : Fin N, |a m|} :=
  ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩

private lemma norm_inv_smul_eq_one {D : ℕ} {U : EuclideanSpace ℝ (Fin D)} (hU : U ≠ 0) :
    ‖‖U‖⁻¹ • U‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU)]

/-- Lower bound `1 ≤ dvdmMinimumSlipFactor l e` for any unit vector `‖e‖ = 1`. -/
theorem one_le_dvdmMinimumSlipFactor {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    (hl : IsDvdmDirectionSet l) {e : EuclideanSpace ℝ (Fin D)} (he : ‖e‖ = 1) :
    1 ≤ dvdmMinimumSlipFactor l e := by
  rw [dvdmMinimumSlipFactor_apply]
  obtain ⟨a₀, ha₀⟩ := exists_dvdm_coeff_of_isDvdmDirectionSet hl e
  refine le_csInf ⟨∑ m, |a₀ m|, a₀, ha₀, rfl⟩ fun s ⟨a, ha, hs⟩ ↦ hs ▸ ?_
  calc (1 : ℝ) = ‖e‖ := he.symm
    _ = ‖∑ m : Fin N, a m • l m‖ := by rw [ha]
    _ ≤ ∑ m : Fin N, ‖a m • l m‖ := norm_sum_le _ _
    _ = ∑ m : Fin N, |a m| := Finset.sum_congr rfl fun m _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, hl.unit_norm m, mul_one]

/-- Upper bound `dvdmMinimumSlipFactor l e ≤ ∑ m, |a m|` when `∑ m, a m • l m = e`. -/
theorem dvdmMinimumSlipFactor_le_sum_abs {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {e : EuclideanSpace ℝ (Fin D)} {a : Fin N → ℝ} (ha : (∑ m : Fin N, a m • l m) = e) :
    dvdmMinimumSlipFactor l e ≤ ∑ m : Fin N, |a m| := by
  rw [dvdmMinimumSlipFactor_apply]; exact csInf_le (bddBelow_dvdmSlipSet l e) ⟨a, ha, rfl⟩

/-- `1 ≤ dvdmVelSlipFactor l U` for every velocity `U` when `IsDvdmDirectionSet l`. -/
theorem one_le_dvdmVelSlipFactor {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    (hl : IsDvdmDirectionSet l) (U : EuclideanSpace ℝ (Fin D)) :
    1 ≤ dvdmVelSlipFactor l U := by
  rw [dvdmVelSlipFactor_apply]; split_ifs with hU
  · exact le_rfl
  · exact one_le_dvdmMinimumSlipFactor hl (norm_inv_smul_eq_one hU)

/-- **Strict energy-momentum inequality (`prop:rhoimage`, Eq. `eq:3.2`)**:
for nonnegative `f` with `dvdmMacroVec l f ≠ 0`,
`2 * ρ * E > ρ⁻¹ * (∑ m, |∫ ξ, ξ * f m ξ|) ^ 2`. -/
theorem two_mul_rho_mul_energy_gt_sq_sum_abs_momentum {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)}
    {f : Fin N → ℝ → ℝ} (hf_nonneg : ∀ m ξ, 0 ≤ f m ξ)
    (hf_mom : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_ne : dvdmMacroVec l f ≠ 0) :
    let ρ := dvdmHead (dvdmMacroVec l f)
    let E := ρ⁻¹ * dvdmLast (dvdmMacroVec l f)
    ρ⁻¹ * (∑ m : Fin N, |∫ ξ : ℝ, ξ * f m ξ|) ^ 2 < 2 * ρ * E := by
  dsimp only
  obtain ⟨hρ_pos, _⟩ := dvdmRhoPos_of_ne_zero hf_nonneg hf_mom h_ne
  let ρ : ℝ := dvdmHead (dvdmMacroVec l f); let ρHat : Fin N → ℝ := fun m ↦ ∫ ξ : ℝ, f m ξ
  let mom1 : Fin N → ℝ := fun m ↦ ∫ ξ : ℝ, ξ * f m ξ
  let mom2 : Fin N → ℝ := fun m ↦ ∫ ξ : ℝ, ξ ^ 2 * f m ξ
  let uHat : Fin N → ℝ := fun m ↦ (ρHat m)⁻¹ * mom1 m
  have hf0 := integrable_of_smul_dvdmElemMoment l hf_mom
  have hf1 := integrable_mul_of_smul_dvdmElemMoment l hf_nonneg hf_mom
  have hf2 := integrable_sq_mul_of_smul_dvdmElemMoment l hf_mom
  have hρHat_nn : ∀ m, 0 ≤ ρHat m := fun m ↦ integral_nonneg (hf_nonneg m)
  have hρ_eq : ρ = ∑ m : Fin N, ρHat m := by
    dsimp only [ρ]; rw [dvdmHead_dvdmMacroVec l hf_mom, dvdmBracket_apply]
  have hm0_ae : ∀ m, ρHat m = 0 → f m =ᵐ[volume] 0 := fun m hm ↦
    (integral_eq_zero_iff_of_nonneg (hf_nonneg m) (hf0 m)).mp hm
  have hm1_eq : ∀ m, ρHat m * uHat m = mom1 m := fun m ↦ by
    rcases eq_or_lt_of_le (hρHat_nn m) with hm | hm
    · rw [← hm, zero_mul, eq_comm]
      exact integral_eq_zero_of_ae ((hm0_ae m hm.symm).mono fun _ h ↦ by simp [h])
    · simp only [uHat]; field_simp [hm.ne']
  have hterm_lt : ∀ m, 0 < ρHat m → ρHat m * uHat m ^ 2 < mom2 m := fun m hm_pos ↦ by
    have h12 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * f m ξ - 2 * uHat m * (ξ * f m ξ)) :=
      (hf2 m).sub ((hf1 m).const_mul (2 * uHat m))
    have hdiff_nn : ∀ ξ, 0 ≤ (ξ - uHat m) ^ 2 * f m ξ :=
      fun ξ ↦ mul_nonneg (sq_nonneg _) (hf_nonneg m ξ)
    have hdiff_pos : 0 < ∫ ξ : ℝ, (ξ - uHat m) ^ 2 * f m ξ := by
      refine lt_of_le_of_ne (integral_nonneg hdiff_nn) (Ne.symm fun h0 ↦ hm_pos.ne' ?_)
      have hae := (integral_eq_zero_iff_of_nonneg hdiff_nn
        ((h12.add ((hf0 m).const_mul (uHat m ^ 2))).congr
          (Eventually.of_forall fun ξ ↦ by simp only [Pi.add_apply]; ring))).mp h0
      have hne_ae : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ uHat m := by simp [ae_iff]
      simpa [ρHat] using integral_eq_zero_of_ae (by
        filter_upwards [hae, hne_ae] with ξ hξ hne
        exact (mul_eq_zero.mp hξ).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
    rw [show (fun ξ : ℝ ↦ (ξ - uHat m) ^ 2 * f m ξ) =
        fun ξ ↦ (ξ ^ 2 * f m ξ - 2 * uHat m * (ξ * f m ξ)) + uHat m ^ 2 * f m ξ from by
      ext ξ; ring, integral_add h12 ((hf0 m).const_mul _),
      integral_sub (hf2 m) ((hf1 m).const_mul _), integral_const_mul,
      integral_const_mul] at hdiff_pos
    change 0 < mom2 m - 2 * uHat m * mom1 m + uHat m ^ 2 * ρHat m at hdiff_pos
    rw [← hm1_eq m] at hdiff_pos; linarith
  have hterm_le : ∀ m, ρHat m * uHat m ^ 2 ≤ mom2 m := fun m ↦ by
    rcases eq_or_lt_of_le (hρHat_nn m) with hm | hm
    · rw [← hm, zero_mul]
      exact (integral_eq_zero_of_ae ((hm0_ae m hm.symm).mono fun _ h ↦ by simp [h])).ge
    · exact (hterm_lt m hm).le
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin N, 0 < ρHat m₀ := by
    by_contra hn; push Not at hn
    exact hρ_pos.ne' (hρ_eq.trans (Finset.sum_eq_zero fun m _ ↦ le_antisymm (hn m) (hρHat_nn m)))
  have hsum_lt :=
    Finset.sum_lt_sum (fun m _ ↦ hterm_le m) ⟨m₀, Finset.mem_univ m₀, hterm_lt m₀ hm₀⟩
  have h2E_eq : 2 * ρ * (ρ⁻¹ * dvdmLast (dvdmMacroVec l f)) = ∑ m : Fin N, mom2 m := by
    rw [mul_assoc, mul_inv_cancel_left₀ hρ_pos.ne', dvdmLast_dvdmMacroVec l hf_mom,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [show (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * f m ξ) = fun ξ ↦ (ξ ^ 2 * f m ξ) / 2 from
        funext fun _ ↦ by ring, integral_div]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ Real.sqrt (ρHat m))
    (fun m ↦ Real.sqrt (ρHat m) * |uHat m|)
  rw [show (∑ m : Fin N, Real.sqrt (ρHat m) * (Real.sqrt (ρHat m) * |uHat m|)) =
        ∑ m : Fin N, |mom1 m| from Finset.sum_congr rfl fun m _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hρHat_nn m), ← abs_of_nonneg (hρHat_nn m), ← abs_mul,
        hm1_eq m],
    show (∑ m : Fin N, Real.sqrt (ρHat m) ^ 2) = ρ from
      hρ_eq ▸ Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hρHat_nn m),
    show (∑ m : Fin N, (Real.sqrt (ρHat m) * |uHat m|) ^ 2) = ∑ m : Fin N, ρHat m * uHat m ^ 2
      from Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (hρHat_nn m), sq_abs]]
    at hcs
  have hle : ρ⁻¹ * (∑ m : Fin N, |mom1 m|) ^ 2 ≤ ∑ m : Fin N, ρHat m * uHat m ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hρ_pos.le))
      (inv_mul_cancel_left₀ hρ_pos.ne' _).le
  rw [h2E_eq]; exact lt_of_le_of_lt hle hsum_lt

/-- **Lemma 3.1 (`prop:rhoimage`, L349–388)**:
for nonnegative `f` with integrable moments and `dvdmMacroVec l f ≠ 0`, setting `ρ`, `U`, `E` via
`dvdmMacroVec l f = contMacroState ρ U E`, we have `0 < ρ` and `∃ s_min ≥ 1, ‖U‖² s_min² / 2 < E`
(with `s_min = dvdmVelSlipFactor l U`). -/
theorem dvdm_energy_gt_realizability_bound {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l)
    {f : Fin N → ℝ → ℝ} (hf_nonneg : ∀ m ξ, 0 ≤ f m ξ)
    (hf_mom : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_ne : dvdmMacroVec l f ≠ 0) :
    let ρ := dvdmHead (dvdmMacroVec l f)
    let U := ρ⁻¹ • dvdmMid (dvdmMacroVec l f)
    let E := ρ⁻¹ * dvdmLast (dvdmMacroVec l f)
    0 < ρ ∧ 1 ≤ dvdmVelSlipFactor l U ∧
      ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E := by
  dsimp only
  obtain ⟨hρ_pos, _⟩ := dvdmRhoPos_of_ne_zero hf_nonneg hf_mom h_ne
  let ρ := dvdmHead (dvdmMacroVec l f); let U := ρ⁻¹ • dvdmMid (dvdmMacroVec l f)
  let E := ρ⁻¹ * dvdmLast (dvdmMacroVec l f)
  have hE_gt := two_mul_rho_mul_energy_gt_sq_sum_abs_momentum hf_nonneg hf_mom h_ne
  change ρ⁻¹ * (∑ m : Fin N, |∫ ξ : ℝ, ξ * f m ξ|) ^ 2 < 2 * ρ * E at hE_gt
  refine ⟨hρ_pos, one_le_dvdmVelSlipFactor hl U, ?_⟩
  by_cases hU : U = 0
  · change ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E
    rw [hU, norm_zero, zero_pow two_ne_zero, zero_mul, zero_div]
    nlinarith [show 0 ≤ ρ⁻¹ * (∑ m : Fin N, |∫ ξ : ℝ, ξ * f m ξ|) ^ 2 from by positivity]
  · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
    have hsum_dir : (∑ m : Fin N, (ρ⁻¹ * ‖U‖⁻¹ * ∫ ξ : ℝ, ξ * f m ξ) • l m) = ‖U‖⁻¹ • U := by
      calc (∑ m : Fin N, (ρ⁻¹ * ‖U‖⁻¹ * ∫ ξ : ℝ, ξ * f m ξ) • l m)
          = (‖U‖⁻¹ * ρ⁻¹) • ∑ m : Fin N, (∫ ξ : ℝ, ξ * f m ξ) • l m := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, mul_comm ρ⁻¹]
        _ = ‖U‖⁻¹ • U := by rw [← dvdmMid_dvdmMacroVec l hf_mom, smul_smul]
    have hmul_le : ρ * ‖U‖ * dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) ≤
        ∑ m : Fin N, |∫ ξ : ℝ, ξ * f m ξ| := by
      have hs_le := dvdmMinimumSlipFactor_le_sum_abs l hsum_dir
      have habs : (∑ m : Fin N, |ρ⁻¹ * ‖U‖⁻¹ * ∫ ξ : ℝ, ξ * f m ξ|) =
          (ρ * ‖U‖)⁻¹ * ∑ m : Fin N, |∫ ξ : ℝ, ξ * f m ξ| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ * ‖U‖⁻¹), mul_inv_rev,
            mul_comm ‖U‖⁻¹]
      rw [habs] at hs_le
      have hmul := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ ρ * ‖U‖)
      rwa [mul_inv_cancel_left₀ (by positivity)] at hmul
    have hs_nn : 0 ≤ ρ * ‖U‖ * dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) :=
      mul_nonneg (by positivity)
        (le_trans zero_le_one (one_le_dvdmMinimumSlipFactor hl (norm_inv_smul_eq_one hU)))
    have hlt := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hmul_le 2) (inv_nonneg.mpr hρ_pos.le))
      hE_gt
    rw [show ρ⁻¹ * (ρ * ‖U‖ * dvdmMinimumSlipFactor l (‖U‖⁻¹ • U)) ^ 2 =
        2 * ρ * (‖U‖ ^ 2 * dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) ^ 2 / 2) from by
      field_simp [hρ_pos.ne']] at hlt
    change ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E
    rw [dvdmVelSlipFactor_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hU]
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * ρ)).mp hlt

/-- **Realizability weights for nonzero bulk velocity (`L453`)**:
whenever `U ≠ 0` and `‖U‖² * dvdmVelSlipFactor l U² / 2 < E`, there exist weights `a : Fin N → ℝ`
such that `∑ m, a m • l m = ‖U‖⁻¹ • U` and `‖U‖ * ∑ m, |a m| < √(2 * E)`. -/
theorem exists_dvdmRealizabilityWeights {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l)
    {U : EuclideanSpace ℝ (Fin D)} (hU : U ≠ 0) {E : ℝ}
    (hE : ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E) :
    ∃ a : Fin N → ℝ, (∑ m : Fin N, a m • l m) = ‖U‖⁻¹ • U ∧
      ‖U‖ * ∑ m : Fin N, |a m| < Real.sqrt (2 * E) := by
  have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
  rw [dvdmVelSlipFactor_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hU] at hE
  have hE_pos : 0 < 2 * E := by
    nlinarith [show 0 ≤ ‖U‖ ^ 2 * dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) ^ 2 from by positivity]
  have hs_lt : dvdmMinimumSlipFactor l (‖U‖⁻¹ • U) < Real.sqrt (2 * E) / ‖U‖ := by
    rw [lt_div_iff₀ hU_pos, mul_comm]
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hE_pos.le]; nlinarith
  obtain ⟨a₀, ha₀⟩ := exists_dvdm_coeff_of_isDvdmDirectionSet hl (‖U‖⁻¹ • U)
  obtain ⟨_, ⟨a, ha, rfl⟩, hs_bound⟩ := (csInf_lt_iff (bddBelow_dvdmSlipSet l (‖U‖⁻¹ • U))
    ⟨∑ m, |a₀ m|, a₀, ha₀, rfl⟩).mp hs_lt
  exact ⟨a, ha, by rw [mul_comm]; exact (lt_div_iff₀ hU_pos).mp hs_bound⟩

/-! ## Section 2: Boundary Coercivity as `α_{D+1} → 0⁻` (Lemma 3.3) -/

/-- **Exponential lower bound for the dual objective (`lem:alpha_to_0`, Eq. `eq:estimate_J`)**:
for any valid direction set `l` with `0 < N` and nonnegative `ρ, E`, there exist constants
`C₁, C₂ > 0` depending only on `l, N` such that every `α ∈ dvdmDomain` satisfies
`eq:estimate_J`. -/
theorem dvdmDualObj_ge_linear_exp {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    (hl : IsDvdmDirectionSet l) (hN : 0 < N) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (ρ E : ℝ) (U : EuclideanSpace ℝ (Fin D)), 0 ≤ ρ → 0 ≤ E →
        ∀ α ∈ dvdmDomain,
          (C1 / Real.sqrt (-dvdmLast α)) *
              Real.exp (dvdmHead α + C2 * ‖dvdmMid α‖ ^ 2 / (-dvdmLast α)) -
            ρ * (dvdmHead α + ‖U‖ * ‖dvdmMid α‖) ≤
            dvdmDualObj l (contMacroState ρ U E) α := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hl.exists_coercive_bound
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let C1 : ℝ := (N : ℝ) * Real.sqrt (2 * Real.pi); let C2 : ℝ := C₀ / (2 * (N : ℝ))
  refine ⟨C1, C2, mul_pos hN_pos (Real.sqrt_pos.mpr (by positivity)),
    div_pos hC₀_pos (by positivity), fun ρ E U hρ hE α hα ↦ ?_⟩
  have hα_neg : dvdmLast α < 0 := mem_dvdmDomain_iff.mp hα
  have hs_pos : 0 < -dvdmLast α := neg_pos.mpr hα_neg
  have hjensen := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹)
    (p := fun m : Fin N ↦ ⟪l m, dvdmMid α⟫_ℝ ^ 2 / (2 * (-dvdmLast α)))
    (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) (by simp [hN_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hjensen' : (N : ℝ) * Real.exp ((∑ m : Fin N, ⟪l m, dvdmMid α⟫_ℝ ^ 2 /
      (2 * (-dvdmLast α))) / (N : ℝ)) ≤
      ∑ m : Fin N, Real.exp (⟪l m, dvdmMid α⟫_ℝ ^ 2 / (2 * (-dvdmLast α))) := by
    rw [div_eq_mul_inv, mul_comm _ (N : ℝ)⁻¹]
    simpa [mul_inv_cancel_left₀ hN_pos.ne'] using mul_le_mul_of_nonneg_left hjensen hN_pos.le
  have hexp_arg_le : C2 * ‖dvdmMid α‖ ^ 2 / (-dvdmLast α) ≤
      (∑ m : Fin N, ⟪l m, dvdmMid α⟫_ℝ ^ 2 / (2 * (-dvdmLast α))) / (N : ℝ) := by
    rw [← Finset.sum_div, div_div, mul_comm (2 * (-dvdmLast α)) (N : ℝ),
      show C2 * ‖dvdmMid α‖ ^ 2 / (-dvdmLast α) =
        C₀ * ‖dvdmMid α‖ ^ 2 / ((N : ℝ) * (2 * (-dvdmLast α))) from by dsimp only [C2]; ring]
    exact div_le_div_of_nonneg_right (hC₀ (dvdmMid α)) (by positivity)
  have hsum_exp : (C1 / Real.sqrt (-dvdmLast α)) *
        Real.exp (dvdmHead α + C2 * ‖dvdmMid α‖ ^ 2 / (-dvdmLast α)) ≤
      ∑ m : Fin N, Real.sqrt (2 * Real.pi / (-dvdmLast α)) *
        Real.exp (dvdmHead α + ⟪l m, dvdmMid α⟫_ℝ ^ 2 / (2 * (-dvdmLast α))) := by
    have hsc := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp_arg_le) hN_pos.le) hjensen')
      (by positivity : 0 ≤ Real.sqrt (2 * Real.pi / (-dvdmLast α)) * Real.exp (dvdmHead α))
    rw [show (C1 / Real.sqrt (-dvdmLast α)) *
          Real.exp (dvdmHead α + C2 * ‖dvdmMid α‖ ^ 2 / (-dvdmLast α)) =
        Real.sqrt (2 * Real.pi / (-dvdmLast α)) * Real.exp (dvdmHead α) *
          ((N : ℝ) * Real.exp (C2 * ‖dvdmMid α‖ ^ 2 / (-dvdmLast α))) from by
      rw [Real.sqrt_div (by positivity), Real.exp_add]; dsimp only [C1]; ring]
    refine hsc.trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [Real.exp_add]; ring
  have hlin_le : ⟪contMacroState ρ U E, α⟫_ℝ ≤ ρ * (dvdmHead α + ‖U‖ * ‖dvdmMid α‖) := by
    rw [inner_eq_dvdmHead_mid_last, dvdmHead_contMacroState, dvdmMid_contMacroState,
      dvdmLast_contMacroState, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm U (dvdmMid α)) hρ,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ hE) hα_neg.le]
  rw [dvdmDualObj_eq_sum_gaussian l (contMacroState ρ U E) hα]; linarith

private lemma dvdmDualObj_ge_log_last {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    (hl : IsDvdmDirectionSet l) (hN : 0 < N) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ {ρ E : ℝ} (U : EuclideanSpace ℝ (Fin D)), 0 < ρ → 0 ≤ E →
        ∀ α ∈ dvdmDomain,
          ρ * (1 - Real.log ρ + Real.log C1 - (1 / 2 : ℝ) * Real.log (-dvdmLast α) -
              ‖U‖ ^ 2 * (-dvdmLast α) / (4 * C2)) ≤
            dvdmDualObj l (contMacroState ρ U E) α := by
  obtain ⟨C1, C2, hC1, hC2, hge⟩ := dvdmDualObj_ge_linear_exp hl hN
  refine ⟨C1, C2, hC1, hC2, fun {ρ E} U hρ hE α hα ↦ ?_⟩
  have hs_pos : 0 < -dvdmLast α := neg_pos.mpr (mem_dvdmDomain_iff.mp hα)
  let s : ℝ := -dvdmLast α; let X : ℝ := C2 * ‖dvdmMid α‖ ^ 2 / s; let A : ℝ := C1 / Real.sqrt s
  have hA_pos : 0 < A := div_pos hC1 (Real.sqrt_pos.mpr hs_pos)
  have hexp_bound : ρ * (1 + Real.log (A / ρ)) ≤
      A * Real.exp (dvdmHead α + X) - ρ * (dvdmHead α + X) := by
    have h1 := Real.add_one_le_exp (dvdmHead α + X + Real.log (A / ρ))
    rw [Real.exp_add, Real.exp_log (div_pos hA_pos hρ), mul_comm _ (A / ρ)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hρ.le
    rw [show ρ * (A / ρ * Real.exp (dvdmHead α + X)) = A * Real.exp (dvdmHead α + X) from by
      field_simp [hρ.ne']] at hmul; linarith
  have hlog_A : Real.log (A / ρ) = Real.log C1 - (1 / 2 : ℝ) * Real.log s - Real.log ρ := by
    have hsq : Real.log (Real.sqrt s ^ 2) = Real.log s := by rw [Real.sq_sqrt hs_pos.le]
    rw [Real.log_pow] at hsq; norm_cast at hsq
    dsimp only [A]; rw [Real.log_div hA_pos.ne' hρ.ne',
      Real.log_div hC1.ne' (Real.sqrt_pos.mpr hs_pos).ne']; linarith
  have hquad : -(‖U‖ ^ 2 * s / (4 * C2)) ≤ X - ‖U‖ * ‖dvdmMid α‖ := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    rw [le_sub_iff_add_le,
      show -(‖U‖ ^ 2 * s / (4 * C2)) + ‖U‖ * ‖dvdmMid α‖ =
          (4 * C2 * ‖U‖ * ‖dvdmMid α‖ * s - ‖U‖ ^ 2 * s ^ 2) / (4 * C2 * s) from by
        field_simp [hC2.ne', hs_ne]; ring,
      show X = (4 * C2 ^ 2 * ‖dvdmMid α‖ ^ 2) / (4 * C2 * s) from by
        dsimp only [X]; field_simp [hC2.ne', hs_ne]]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (2 * C2 * ‖dvdmMid α‖ - ‖U‖ * s)]) (by positivity)
  rw [hlog_A] at hexp_bound
  have hmul_quad := mul_le_mul_of_nonneg_left hquad hρ.le
  dsimp only [s, X, A] at hexp_bound hmul_quad
  linarith [hge ρ E U hρ.le hE α hα]

private lemma tendsto_dvdmLogLowerBound_nhdsGT_zero {D : ℕ} (ρ C1 C2 : ℝ) (hρ : 0 < ρ)
    (U : EuclideanSpace ℝ (Fin D)) :
    Tendsto (fun s : ℝ ↦
        ρ * (1 - Real.log ρ + Real.log C1 - (1 / 2 : ℝ) * Real.log s - ‖U‖ ^ 2 * s / (4 * C2)))
      (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  have hneg : Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log s) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [Function.comp_def, neg_mul] using Filter.tendsto_neg_atBot_atTop.comp
      (Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2) Real.tendsto_log_nhdsGT_zero)
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
  have hlin : Tendsto (fun s : ℝ ↦ ‖U‖ ^ 2 * s / (4 * C2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hid.const_mul (‖U‖ ^ 2)).div_const (4 * C2)
  filter_upwards [hneg.eventually_ge_atTop (B / ρ + 1 - (1 - Real.log ρ + Real.log C1)),
    (hlin.eventually (Iio_mem_nhds one_pos)).mono fun _ hs ↦ hs.le] with s hs1 hs2
  exact le_trans (by rw [mul_div_cancel₀ _ hρ.ne'])
    (mul_le_mul_of_nonneg_left (by linarith) hρ.le)

/-- **Boundary divergence (`lem:alpha_to_0`, L399–427)**:
if `αseq p ∈ dvdmDomain` satisfies `dvdmLast (αseq p) → 0`, then
`dvdmDualObj ... (αseq p) → +∞`. -/
theorem dvdmDualObj_tendsto_atTop_of_last_tendsto_zero {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) (U : EuclideanSpace ℝ (Fin D))
    {αseq : ℕ → EuclideanSpace ℝ (Fin (D + 2))} (hα : ∀ p, αseq p ∈ dvdmDomain)
    (hlast : Tendsto (fun p ↦ dvdmLast (αseq p)) atTop (𝓝 0)) :
    Tendsto (fun p ↦ dvdmDualObj l (contMacroState ρ U E) (αseq p)) atTop atTop := by
  obtain ⟨C1, C2, _, _, hlog⟩ := dvdmDualObj_ge_log_last hl hN
  have hs_nhds : Tendsto (fun p ↦ -dvdmLast (αseq p)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlast.neg,
      Eventually.of_forall fun p ↦ neg_pos.mpr (mem_dvdmDomain_iff.mp (hα p))⟩
  exact Filter.tendsto_atTop_mono (fun p ↦ hlog U hρ hE (αseq p) (hα p))
    ((tendsto_dvdmLogLowerBound_nhdsGT_zero ρ C1 C2 hρ U).comp hs_nhds)

/-- Uniform separation from `α_{D+1} = 0` on any sublevel set `{α ∈ dvdmDomain | J(α) ≤ M}`. -/
theorem exists_neg_bound_of_dvdmDualObj_le {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) (U : EuclideanSpace ℝ (Fin D)) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ α ∈ dvdmDomain, dvdmDualObj l (contMacroState ρ U E) α ≤ M → dvdmLast α ≤ -δ := by
  obtain ⟨C1, C2, _, _, hlog⟩ := dvdmDualObj_ge_log_last hl hN
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_dvdmLogLowerBound_nhdsGT_zero ρ C1 C2 hρ U).eventually_gt_atTop M)) with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun α hα hJ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hs_pos : 0 < -dvdmLast α := neg_pos.mpr (mem_dvdmDomain_iff.mp hα)
  have hdist : dist (-dvdmLast α) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; linarith
  linarith [hδ hdist hs_pos, hlog U hρ hE α hα]

/-! ## Section 3: Uniform Directional Ray Coercivity on `𝕊^{D+1}_-` (Lemma 3.4) -/

/-- Lower unit hemisphere `𝕊^{D+1}_- = {w ∈ ℝ^{D+2} : ‖w‖ = 1 ∧ dvdmLast w < 0}`. -/
def dvdmNegSphere (D : ℕ) : Set (EuclideanSpace ℝ (Fin (D + 2))) :=
  {w : EuclideanSpace ℝ (Fin (D + 2)) | ‖w‖ = 1 ∧ dvdmLast w < 0}

theorem dvdmNegSphere_def (D : ℕ) :
    dvdmNegSphere D = {w : EuclideanSpace ℝ (Fin (D + 2)) | ‖w‖ = 1 ∧ dvdmLast w < 0} := by rfl

@[simp]
theorem mem_dvdmNegSphere_iff {D : ℕ} {w : EuclideanSpace ℝ (Fin (D + 2))} :
    w ∈ dvdmNegSphere D ↔ ‖w‖ = 1 ∧ dvdmLast w < 0 := Iff.rfl

private lemma tendsto_exp_div_sqrt_sub_linear (A d C : ℝ) (hA : 0 < A) (hd : 0 < d) :
    ∀ B : ℝ, ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ t → B ≤ (A / Real.sqrt t) * Real.exp (d * t) - C * t := by
  intro B; have hcoeff : 0 < A * d ^ 3 / 6 := by positivity
  refine ⟨max 1 (max ((|C| + 1) / (A * d ^ 3 / 6)) (max B 0)), by positivity, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht; have ht0 : 0 < t := by linarith
  have hsqrt_le : Real.sqrt t ≤ t := by
    nth_rw 2 [← Real.sqrt_sq ht0.le]; exact Real.sqrt_le_sqrt (by nlinarith [ht1])
  have hexp_lb : (d * t) ^ 3 / 6 ≤ Real.exp (d * t) := le_trans (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]; norm_num; positivity)
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ d * t) 4)
  have hdiv_lb : (A * d ^ 3 / 6) * t ^ 2 ≤ (A / Real.sqrt t) * Real.exp (d * t) := by
    have h1 := mul_le_mul (div_le_div_of_nonneg_left hA.le (Real.sqrt_pos.mpr ht0) hsqrt_le)
      hexp_lb (by positivity) (by positivity)
    rwa [show (A / t) * ((d * t) ^ 3 / 6) = (A * d ^ 3 / 6) * t ^ 2 from by
      field_simp [ht0.ne']] at h1
  have hmul : |C| + 1 ≤ (A * d ^ 3 / 6) * t := by
    rw [mul_comm]; exact (div_le_iff₀ hcoeff).mp (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) ht)
  have hB_le : B ≤ t := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  linarith [show (|C| + 1) * t ≤ (A * d ^ 3 / 6) * t ^ 2 from by nlinarith,
    mul_le_mul_of_nonneg_right (le_abs_self C) ht0.le]

/-- **Lemma 3.4 (`lem:uniform_on_ball`, L431–468)**:
for every direction `w ∈ dvdmNegSphere D`, there is an open neighborhood `Ω` of `w` in
`ℝ^{D+2}` on which `J(t w') → +∞` uniformly over `w' ∈ Ω ∩ dvdmNegSphere D` as `t → +∞`. -/
theorem dvdmDualObj_uniform_ray_tendsto {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin D)}
    (hE : ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E)
    {w : EuclideanSpace ℝ (Fin (D + 2))} (hw : w ∈ dvdmNegSphere D) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin (D + 2))), IsOpen Ω ∧ w ∈ Ω ∧
      ∀ B : ℝ, ∃ T : ℝ, 0 < T ∧
        ∀ t : ℝ, T ≤ t → ∀ w' ∈ Ω ∩ dvdmNegSphere D,
          B ≤ dvdmDualObj l (contMacroState ρ U E) (t • w') := by
  let ρVec := contMacroState ρ U E
  have hE_pos : 0 < E := by
    nlinarith [show 0 ≤ ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 from by positivity]
  have hlin_cont : Continuous (fun w' : EuclideanSpace ℝ (Fin (D + 2)) ↦ ⟪ρVec, w'⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hlast_neg_cont : Continuous (fun w' : EuclideanSpace ℝ (Fin (D + 2)) ↦ -dvdmLast w') :=
    continuous_dvdmLast.neg
  by_cases hex : ∃ m : Fin N, 2 * dvdmHead w * dvdmLast w < ⟪l m, dvdmMid w⟫_ℝ ^ 2
  · rcases hex with ⟨m, hm⟩
    have hw_last_pos : 0 < -dvdmLast w := neg_pos.mpr hw.2
    let g₁ : EuclideanSpace ℝ (Fin (D + 2)) → ℝ :=
      fun w' ↦ dvdmHead w' + ⟪l m, dvdmMid w'⟫_ℝ ^ 2 / (2 * (-dvdmLast w'))
    have hg₁_pos : 0 < g₁ w := by
      have h2 := div_pos (by linarith : 0 < dvdmHead w * (2 * (-dvdmLast w)) +
        ⟪l m, dvdmMid w⟫_ℝ ^ 2) (by positivity : 0 < 2 * (-dvdmLast w))
      rwa [add_div, mul_div_cancel_right₀ _ (by positivity : 2 * (-dvdmLast w) ≠ 0)] at h2
    let d : ℝ := g₁ w / 2; have hd_pos : 0 < d := by dsimp only [d]; positivity
    have hg₁_cont : ContinuousAt g₁ w := continuous_dvdmHead.continuousAt.add
      (((continuous_const.inner continuous_dvdmMid).pow 2).continuousAt.div
        (continuous_const.mul continuous_dvdmLast.neg).continuousAt (by positivity))
    obtain ⟨Ω, hΩ_sub, hΩ_open, hw_mem⟩ := mem_nhds_iff.mp
      ((hg₁_cont.eventually (Ioi_mem_nhds (by dsimp only [d]; linarith : d < g₁ w))).and
        ((hlast_neg_cont.continuousAt.eventually
            (Iio_mem_nhds (by linarith : -dvdmLast w < 2 * (-dvdmLast w)))).and
          (hlin_cont.continuousAt.eventually
            (Iio_mem_nhds (by linarith : ⟪ρVec, w⟫_ℝ < ⟪ρVec, w⟫_ℝ + 1)))))
    let C_lin : ℝ := ⟪ρVec, w⟫_ℝ + 1; let A : ℝ := Real.sqrt (Real.pi / (-dvdmLast w))
    refine ⟨Ω, hΩ_open, hw_mem, fun B ↦ ?_⟩
    obtain ⟨T0, _, hT0⟩ := tendsto_exp_div_sqrt_sub_linear A d C_lin
      (Real.sqrt_pos.mpr (div_pos Real.pi_pos hw_last_pos)) hd_pos B
    refine ⟨max T0 1, by positivity, fun t ht w' ⟨hw'_Ω, hw'_sph⟩ ↦ ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    have htw' : t • w' ∈ dvdmDomain := by
      rw [mem_dvdmDomain_iff, dvdmLast_smul]; exact mul_neg_of_pos_of_neg ht0 hw'_sph.2
    obtain ⟨hg₁_w', hlast_w', hlin_w'⟩ := hΩ_sub hw'_Ω
    have hw'_last_pos : 0 < -dvdmLast w' := neg_pos.mpr hw'_sph.2
    rw [dvdmDualObj_eq_sum_gaussian l ρVec htw']
    have hterm_ge := Finset.single_le_sum (f := fun k : Fin N ↦
      Real.sqrt (2 * Real.pi / (-dvdmLast (t • w'))) * Real.exp (dvdmHead (t • w') +
        ⟪l k, dvdmMid (t • w')⟫_ℝ ^ 2 / (2 * (-dvdmLast (t • w')))))
      (fun k _ ↦ by positivity) (Finset.mem_univ m)
    have hsqrt_ge : A / Real.sqrt t ≤ Real.sqrt (2 * Real.pi / (-dvdmLast (t • w'))) := by
      rw [show A / Real.sqrt t = Real.sqrt (Real.pi / (-dvdmLast w) / t) from
        (Real.sqrt_div (div_pos Real.pi_pos hw_last_pos).le t).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [dvdmLast_smul, neg_mul_eq_mul_neg, div_div, mul_comm (-dvdmLast w) t,
        show 2 * Real.pi / (t * (-dvdmLast w')) = Real.pi / (t * ((-dvdmLast w') / 2)) from by
          field_simp [ht0.ne', hw'_last_pos.ne']]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
    have hexp_ge : Real.exp (d * t) ≤ Real.exp (dvdmHead (t • w') +
        ⟪l m, dvdmMid (t • w')⟫_ℝ ^ 2 / (2 * (-dvdmLast (t • w')))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show dvdmHead (t • w') + ⟪l m, dvdmMid (t • w')⟫_ℝ ^ 2 / (2 * (-dvdmLast (t • w'))) =
          t * g₁ w' from by
        rw [dvdmHead_smul, dvdmMid_smul, dvdmLast_smul, real_inner_smul_right]
        dsimp only [g₁]; field_simp [ht0.ne', hw'_last_pos.ne'], mul_comm d t]
      exact mul_le_mul_of_nonneg_left hg₁_w'.le ht0.le
    have hlin_bound : ⟪ρVec, t • w'⟫_ℝ ≤ C_lin * t := by
      rw [real_inner_smul_right, mul_comm C_lin t]
      exact mul_le_mul_of_nonneg_left hlin_w'.le ht0.le
    linarith [mul_le_mul hsqrt_ge hexp_ge (Real.exp_pos _).le (by positivity),
      hT0 t (le_trans (le_max_left _ _) ht)]
  · push Not at hex
    have hw_last_neg : dvdmLast w < 0 := hw.2
    have hw_head_le : dvdmHead w ≤ 0 := by
      have hm0 := hex ⟨0, hN⟩; nlinarith [sq_nonneg ⟪l ⟨0, hN⟩, dvdmMid w⟫_ℝ]
    have hinner_neg : ⟪ρVec, w⟫_ℝ < 0 := by
      rw [show ⟪ρVec, w⟫_ℝ = ρ * (dvdmHead w + ⟪U, dvdmMid w⟫_ℝ + E * dvdmLast w) by
        dsimp only [ρVec]; rw [inner_eq_dvdmHead_mid_last, dvdmHead_contMacroState,
          dvdmMid_contMacroState, dvdmLast_contMacroState, real_inner_smul_left]; ring]
      refine mul_neg_of_pos_of_neg hρ ?_
      rcases eq_or_lt_of_le hw_head_le with h0 | hw_head_neg
      · have hmid0 : dvdmMid w = 0 := hl.full_rank (dvdmMid w) fun m ↦ by
          have hm := hex m; rw [h0, mul_zero, zero_mul] at hm
          exact sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _))
        rw [h0, hmid0, inner_zero_right, zero_add, zero_add]
        exact mul_neg_of_pos_of_neg hE_pos hw_last_neg
      · let q := dvdmHead w * dvdmLast w
        have hq_pos : 0 < q := mul_pos_of_neg_of_neg hw_head_neg hw_last_neg
        have h4 : Real.sqrt (-dvdmHead w) * Real.sqrt (-E * dvdmLast w) = Real.sqrt (E * q) := by
          rw [← Real.sqrt_mul (by linarith)]; congr 1; dsimp only [q]; ring
        have ham_gm : 2 * Real.sqrt (E * q) ≤ -dvdmHead w - E * dvdmLast w := by
          nlinarith [sq_nonneg (Real.sqrt (-dvdmHead w) - Real.sqrt (-E * dvdmLast w)),
            Real.sq_sqrt (by linarith : 0 ≤ -dvdmHead w),
            Real.sq_sqrt (by nlinarith : 0 ≤ -E * dvdmLast w)]
        have hdot_lt : |⟪U, dvdmMid w⟫_ℝ| < 2 * Real.sqrt (E * q) := by
          by_cases hU0 : U = 0
          · simp only [hU0, inner_zero_left, abs_zero]
            exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hE_pos hq_pos))
          · obtain ⟨a, ha_sum, ha_lt⟩ := exists_dvdmRealizabilityWeights hl hU0 hE
            have h1 := mul_lt_mul_of_pos_right ha_lt
              (Real.sqrt_pos.mpr (by positivity : 0 < 2 * q))
            rw [show Real.sqrt (2 * E) * Real.sqrt (2 * q) = 2 * Real.sqrt (E * q) from by
              rw [← Real.sqrt_mul (by positivity), show 2 * E * (2 * q) = 2 ^ 2 * (E * q) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]] at h1
            have hsum_le : |∑ m : Fin N, a m * ⟪l m, dvdmMid w⟫_ℝ| ≤
                (∑ m : Fin N, |a m|) * Real.sqrt (2 * q) := by
              rw [Finset.sum_mul]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left
                  (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (by linarith [hex m]))
                  (abs_nonneg _))
            have heq_dot :
                ‖U‖ * |∑ m : Fin N, a m * ⟪l m, dvdmMid w⟫_ℝ| = |⟪U, dvdmMid w⟫_ℝ| := by
              rw [show (∑ m : Fin N, a m * ⟪l m, dvdmMid w⟫_ℝ) = ⟪‖U‖⁻¹ • U, dvdmMid w⟫_ℝ from by
                rw [← ha_sum, sum_inner]
                exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_smul_left],
                real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg U)),
                ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hU0), one_mul]
            linarith [mul_le_mul_of_nonneg_left hsum_le (norm_nonneg U)]
        linarith [le_abs_self ⟪U, dvdmMid w⟫_ℝ]
    let d : ℝ := -⟪ρVec, w⟫_ℝ / 2; have hd_pos : 0 < d := by dsimp only [d]; linarith
    obtain ⟨Ω, hΩ_sub, hΩ_open, hw_mem⟩ := mem_nhds_iff.mp (hlin_cont.continuousAt.eventually
      (Iio_mem_nhds (by dsimp only [d]; linarith : ⟪ρVec, w⟫_ℝ < -d)))
    refine ⟨Ω, hΩ_open, hw_mem, fun B ↦ ⟨max 1 (B / d), by positivity, fun t ht w' hw' ↦ ?_⟩⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
    have hB_le : B ≤ t * d := (div_le_iff₀ hd_pos).mp (le_trans (le_max_right _ _) ht)
    have hw'_in : ⟪ρVec, w'⟫_ℝ < -d := hΩ_sub hw'.1
    rw [dvdmDualObj_def, real_inner_smul_right]
    linarith [dvdmBracket_nonneg fun m ξ ↦ dvdmExpEquil_nonneg l (t • w') m ξ,
      mul_le_mul_of_nonneg_left (by linarith : d ≤ -⟪ρVec, w'⟫_ℝ) ht_pos.le]

/-! ## Section 4: Compactness of Sublevel Sets and Theorem 2.1 (`thm:alpha`) -/

private lemma continuousOn_dvdmDualObj {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) :
    ContinuousOn (dvdmDualObj l ρVec) dvdmDomain :=
  fun _ hα ↦ (hasGradientAt_dvdmDualObj l ρVec hα).continuousAt.continuousWithinAt

private lemma abs_dvdmHead_le_norm {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    |dvdmHead α| ≤ ‖α‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg α)]
  exact Real.sqrt_le_sqrt <| by
    rw [norm_sq_eq_dvdmHead_mid_last]
    nlinarith [sq_nonneg ‖dvdmMid α‖, sq_nonneg (dvdmLast α)]

private lemma abs_dvdmLast_le_norm {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    |dvdmLast α| ≤ ‖α‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg α)]
  exact Real.sqrt_le_sqrt <| by
    rw [norm_sq_eq_dvdmHead_mid_last]
    nlinarith [sq_nonneg (dvdmHead α), sq_nonneg ‖dvdmMid α‖]

private lemma norm_dvdmMid_le_norm {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    ‖dvdmMid α‖ ≤ ‖α‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [norm_sq_eq_dvdmHead_mid_last]; nlinarith [sq_nonneg (dvdmHead α), sq_nonneg (dvdmLast α)])

/-- Closedness of the dual objective sublevel set `{α ∈ dvdmDomain | J(α) ≤ M}` in `ℝ^{D+2}`. -/
theorem isClosed_dvdmDualObj_sublevel {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) (U : EuclideanSpace ℝ (Fin D)) (M : ℝ) :
    IsClosed {α : EuclideanSpace ℝ (Fin (D + 2)) |
      α ∈ dvdmDomain ∧ dvdmDualObj l (contMacroState ρ U E) α ≤ M} := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_neg_bound_of_dvdmDualObj_le hl hN hρ hE U M
  let F : Set (EuclideanSpace ℝ (Fin (D + 2))) := {α | dvdmLast α ≤ -δ}
  have hF_sub : F ⊆ dvdmDomain := fun α hα ↦
    mem_dvdmDomain_iff.mpr (lt_of_le_of_lt hα (neg_lt_zero.mpr hδ_pos))
  rw [show {α : EuclideanSpace ℝ (Fin (D + 2)) |
      α ∈ dvdmDomain ∧ dvdmDualObj l (contMacroState ρ U E) α ≤ M} =
      F ∩ (dvdmDualObj l (contMacroState ρ U E)) ⁻¹' Set.Iic M from
    Set.ext fun _ ↦ ⟨fun ⟨hα, hJ⟩ ↦ ⟨hδ _ hα hJ, hJ⟩, fun ⟨hαF, hJ⟩ ↦ ⟨hF_sub hαF, hJ⟩⟩]
  exact ((continuousOn_dvdmDualObj l (contMacroState ρ U E)).mono
    hF_sub).preimage_isClosed_of_isClosed (isClosed_Iic.preimage continuous_dvdmLast) isClosed_Iic

/-- Boundedness of the dual objective sublevel set `{α ∈ dvdmDomain | J(α) ≤ M}` in `ℝ^{D+2}`. -/
theorem isBounded_dvdmDualObj_sublevel {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin D)}
    (hE : ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E) (M : ℝ) :
    Bornology.IsBounded {α : EuclideanSpace ℝ (Fin (D + 2)) |
      α ∈ dvdmDomain ∧ dvdmDualObj l (contMacroState ρ U E) α ≤ M} := by
  by_contra hnb
  have hnb_seq : ∀ p : ℕ, ∃ α : EuclideanSpace ℝ (Fin (D + 2)),
      (α ∈ dvdmDomain ∧ dvdmDualObj l (contMacroState ρ U E) α ≤ M) ∧ (p + 1 : ℝ) < ‖α‖ :=
    fun p ↦ by_contra fun hle ↦ hnb (Metric.isBounded_closedBall.subset fun α hα ↦ by
      push Not at hle; rw [Metric.mem_closedBall, dist_zero_right]; exact hle α hα)
  choose α hα_mem hα_norm using hnb_seq
  have hnorm_pos : ∀ p : ℕ, 0 < ‖α p‖ := fun p ↦ lt_of_lt_of_le (by positivity) (hα_norm p).le
  let w : ℕ → EuclideanSpace ℝ (Fin (D + 2)) := fun p ↦ ‖α p‖⁻¹ • α p
  have hαw : ∀ p : ℕ, ‖α p‖ • w p = α p := fun p ↦ by
    simp only [w, smul_smul, mul_inv_cancel₀ (hnorm_pos p).ne', one_smul]
  have hw_sph : ∀ p : ℕ, w p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 2))) 1 := fun p ↦ by
    simp [w, norm_smul, (hnorm_pos p).ne']
  obtain ⟨w₀, hw₀_sph, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (D + 2))) 1).tendsto_subseq hw_sph
  have hw₀_norm : ‖w₀‖ = 1 := by simpa using hw₀_sph
  have hlast_seq_neg : ∀ p, dvdmLast (w p) < 0 := fun p ↦ by
    rw [dvdmLast_smul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hnorm_pos p)) (mem_dvdmDomain_iff.mp (hα_mem p).1)
  have hlast_w₀_le : dvdmLast w₀ ≤ 0 :=
    le_of_tendsto (continuous_dvdmLast.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k ↦ (hlast_seq_neg (φ k)).le)
  have ht_top : Tendsto (fun k ↦ ‖α (φ k)‖) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by
      have : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      linarith [hα_norm (φ k)]) tendsto_natCast_atTop_atTop
  have hE_nn : 0 ≤ E := by
    nlinarith [show 0 ≤ ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 from by positivity]
  rcases lt_or_eq_of_le hlast_w₀_le with hlast_neg | hlast_zero
  · obtain ⟨Ω, hΩ_open, hw₀_Ω, hray⟩ :=
      dvdmDualObj_uniform_ray_tendsto hl hN hρ hE ⟨hw₀_norm, hlast_neg⟩
    obtain ⟨T, _, hT⟩ := hray (M + 1)
    obtain ⟨k, hk1, hk2⟩ := ((hφ_lim.eventually (hΩ_open.mem_nhds hw₀_Ω)).and
      (ht_top.eventually (Filter.eventually_ge_atTop T))).exists
    have hge := hT (‖α (φ k)‖) hk2 (w (φ k))
      ⟨hk1, by simpa using hw_sph (φ k), hlast_seq_neg (φ k)⟩
    rw [hαw (φ k)] at hge; linarith [(hα_mem (φ k)).2]
  · have hnorm_sq : dvdmHead w₀ ^ 2 + ‖dvdmMid w₀‖ ^ 2 = 1 := by
      simpa [hw₀_norm, hlast_zero] using (norm_sq_eq_dvdmHead_mid_last w₀).symm
    obtain ⟨C1, C2, hC1, hC2, hge⟩ := dvdmDualObj_ge_linear_exp hl hN
    let B_lin : ℝ := ρ * (1 + ‖U‖)
    have hsub_ge : ∀ k, (C1 / Real.sqrt ‖α (φ k)‖) *
          Real.exp (dvdmHead (α (φ k)) + C2 * ‖dvdmMid (α (φ k))‖ ^ 2 / (-dvdmLast (α (φ k)))) -
          B_lin * ‖α (φ k)‖ ≤ dvdmDualObj l (contMacroState ρ U E) (α (φ k)) := fun k ↦ by
      have hαk := (hα_mem (φ k)).1
      have hsqrt_le : C1 / Real.sqrt ‖α (φ k)‖ ≤ C1 / Real.sqrt (-dvdmLast (α (φ k))) :=
        div_le_div_of_nonneg_left hC1.le (Real.sqrt_pos.mpr
          (neg_pos.mpr (mem_dvdmDomain_iff.mp hαk)))
          (Real.sqrt_le_sqrt (le_trans (neg_le_abs _) (abs_dvdmLast_le_norm (α (φ k)))))
      have hprod := mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos (dvdmHead (α (φ k)) +
        C2 * ‖dvdmMid (α (φ k))‖ ^ 2 / (-dvdmLast (α (φ k))))).le
      have hlin_le : ρ * (dvdmHead (α (φ k)) + ‖U‖ * ‖dvdmMid (α (φ k))‖) ≤
          B_lin * ‖α (φ k)‖ := by
        dsimp only [B_lin]
        nlinarith [le_trans (le_abs_self _) (abs_dvdmHead_le_norm (α (φ k))),
          mul_le_mul_of_nonneg_left (norm_dvdmMid_le_norm (α (φ k))) (norm_nonneg U)]
      linarith [hge ρ E U hρ.le hE_nn (α (φ k)) hαk]
    have hclose : ∀ d T0 : ℝ,
        (∀ t, T0 ≤ t → M + 1 ≤ (C1 / Real.sqrt t) * Real.exp (d * t) - B_lin * t) →
        ∀ k, T0 ≤ ‖α (φ k)‖ →
          d * ‖α (φ k)‖ ≤ dvdmHead (α (φ k)) +
            C2 * ‖dvdmMid (α (φ k))‖ ^ 2 / (-dvdmLast (α (φ k))) → False :=
      fun d T0 hT0 k hk2 harg ↦ by
        have hprod := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
          (by positivity : 0 ≤ C1 / Real.sqrt ‖α (φ k)‖)
        linarith [hT0 ‖α (φ k)‖ hk2, hsub_ge k, (hα_mem (φ k)).2]
    by_cases hmid0 : dvdmMid w₀ = 0
    · rw [hmid0, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm_sq
      have hhead_ne : dvdmHead w₀ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hnorm_sq; norm_num at hnorm_sq
      rcases lt_or_gt_of_ne hhead_ne with hhead_neg | hhead_pos
      · have hlim_pos : 0 < -⟪contMacroState ρ U E, w₀⟫_ℝ := by
          rw [inner_eq_dvdmHead_mid_last, dvdmHead_contMacroState, dvdmMid_contMacroState,
            dvdmLast_contMacroState, hmid0, hlast_zero, inner_zero_right]; nlinarith
        let d : ℝ := -⟪contMacroState ρ U E, w₀⟫_ℝ / 2
        have hd_pos : 0 < d := by dsimp only [d]; positivity
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (D + 2)) ↦
            -⟪contMacroState ρ U E, x⟫_ℝ) := (continuous_const.inner continuous_id).neg
        obtain ⟨k, hk1, hk2⟩ := ((hcont.continuousAt.tendsto.comp hφ_lim).eventually
            (Ioi_mem_nhds (by dsimp only [d]; linarith : d < -⟪contMacroState ρ U E, w₀⟫_ℝ))
            |>.and (ht_top.eventually (Filter.eventually_ge_atTop ((M + 1) / d)))).exists
        change d < -⟪contMacroState ρ U E, w (φ k)⟫_ℝ at hk1
        have hM1 : M + 1 ≤ ‖α (φ k)‖ * d := (div_le_iff₀ hd_pos).mp hk2
        have heq_dot : -⟪contMacroState ρ U E, α (φ k)⟫_ℝ =
            ‖α (φ k)‖ * (-⟪contMacroState ρ U E, w (φ k)⟫_ℝ) := by
          nth_rw 1 [← hαw (φ k)]; rw [real_inner_smul_right]; ring
        have hJ_le := (hα_mem (φ k)).2; rw [dvdmDualObj_def] at hJ_le
        linarith [hJ_le, dvdmBracket_nonneg fun m ξ ↦ dvdmExpEquil_nonneg l (α (φ k)) m ξ,
          mul_le_mul_of_nonneg_left hk1.le (hnorm_pos (φ k)).le]
      · let d : ℝ := dvdmHead w₀ / 2; have hd_pos : 0 < d := by dsimp only [d]; positivity
        obtain ⟨T0, _, hT0⟩ := tendsto_exp_div_sqrt_sub_linear C1 d B_lin hC1 hd_pos (M + 1)
        obtain ⟨k, hk1, hk2⟩ := (((continuous_dvdmHead.continuousAt.tendsto.comp
            hφ_lim).eventually (Ioi_mem_nhds (by dsimp only [d]; linarith :
              d < dvdmHead w₀))).and (ht_top.eventually (Filter.eventually_ge_atTop T0))).exists
        dsimp only [Function.comp_def] at hk1
        have hhead_ge : d * ‖α (φ k)‖ ≤ dvdmHead (α (φ k)) := by
          have h := mul_le_mul_of_nonneg_left hk1.le (hnorm_pos (φ k)).le
          rw [← dvdmHead_smul, hαw (φ k)] at h; linarith
        exact hclose d T0 hT0 k hk2 (by
          linarith [div_nonneg (mul_nonneg hC2.le (sq_nonneg ‖dvdmMid (α (φ k))‖))
            (neg_pos.mpr (mem_dvdmDomain_iff.mp (hα_mem (φ k)).1)).le])
    · have hs_lim : Tendsto (fun k ↦ -dvdmLast (w (φ k))) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def, hlast_zero] using
          (continuous_dvdmLast.neg.continuousAt.tendsto.comp hφ_lim),
          Eventually.of_forall fun k ↦ neg_pos.mpr (hlast_seq_neg (φ k))⟩
      have hratio_top : Tendsto (fun k ↦
          C2 * ‖dvdmMid (w (φ k))‖ ^ 2 * (-dvdmLast (w (φ k)))⁻¹) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop (mul_pos hC2 (sq_pos_of_pos (norm_pos_iff.mpr hmid0)))
          ((continuous_const.mul ((continuous_norm.comp continuous_dvdmMid).pow
            2)).continuousAt.tendsto.comp hφ_lim) (tendsto_inv_nhdsGT_zero.comp hs_lim)
      obtain ⟨T0, _, hT0⟩ := tendsto_exp_div_sqrt_sub_linear C1 1 B_lin hC1 one_pos (M + 1)
      obtain ⟨k, hk1, hk2⟩ := ((hratio_top.eventually (Filter.eventually_ge_atTop 2)).and
        (ht_top.eventually (Filter.eventually_ge_atTop T0))).exists
      have hratio_eq : C2 * ‖dvdmMid (α (φ k))‖ ^ 2 / (-dvdmLast (α (φ k))) =
          ‖α (φ k)‖ * (C2 * ‖dvdmMid (w (φ k))‖ ^ 2 * (-dvdmLast (w (φ k)))⁻¹) := by
        simp only [w, dvdmMid_smul, dvdmLast_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (hnorm_pos (φ k)).le), div_eq_mul_inv]
        field_simp [(hnorm_pos (φ k)).ne',
          (neg_pos.mpr (mem_dvdmDomain_iff.mp (hα_mem (φ k)).1)).ne']
      exact hclose 1 T0 hT0 k hk2 (by
        rw [hratio_eq]
        linarith [le_trans (neg_le_neg (abs_dvdmHead_le_norm (α (φ k)))) (neg_abs_le _),
          mul_le_mul_of_nonneg_left hk1 (hnorm_pos (φ k)).le])

/-- Compactness of the dual objective sublevel set `{α ∈ dvdmDomain | J(α) ≤ M}` in `ℝ^{D+2}`. -/
theorem isCompact_dvdmDualObj_sublevel {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin D)}
    (hE : ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E) (M : ℝ) :
    IsCompact {α : EuclideanSpace ℝ (Fin (D + 2)) |
      α ∈ dvdmDomain ∧ dvdmDualObj l (contMacroState ρ U E) α ≤ M} :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_dvdmDualObj_sublevel hl hN hρ
        (le_trans (by positivity : 0 ≤ ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2) hE.le) U M,
      isBounded_dvdmDualObj_sublevel hl hN hρ hE M⟩

/-- **Existence of a minimizer of the dual objective on `dvdmDomain` (`sec:dis_equil`)**:
for any realizable macroscopic fluid state `(ρ, U, E)`, `dvdmDualObj l (contMacroState ρ U E)`
attains a global minimum on `dvdmDomain`. -/
theorem exists_dvdmDualObj_isMinOn {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin D)}
    (hE : ‖U‖ ^ 2 * dvdmVelSlipFactor l U ^ 2 / 2 < E) :
    ∃ α ∈ dvdmDomain, IsMinOn (dvdmDualObj l (contMacroState ρ U E)) dvdmDomain α := by
  let α₀ : EuclideanSpace ℝ (Fin (D + 2)) := dvdmPack 0 0 (-1)
  have hα₀ : α₀ ∈ dvdmDomain := by rw [mem_dvdmDomain_iff]; simp [α₀]
  let M : ℝ := dvdmDualObj l (contMacroState ρ U E) α₀
  let S : Set (EuclideanSpace ℝ (Fin (D + 2))) :=
    {α | α ∈ dvdmDomain ∧ dvdmDualObj l (contMacroState ρ U E) α ≤ M}
  obtain ⟨α_min, hα_min_S, hα_min⟩ :=
    (isCompact_dvdmDualObj_sublevel hl hN hρ hE M).exists_isMinOn ⟨α₀, hα₀, le_rfl⟩
      ((continuousOn_dvdmDualObj l (contMacroState ρ U E)).mono fun _ h ↦ h.1)
  refine ⟨α_min, hα_min_S.1, fun β hβ ↦ ?_⟩
  by_cases hβ_S : β ∈ S
  · exact hα_min hβ_S
  · exact le_trans hα_min_S.2 (le_of_not_ge fun hle ↦ hβ_S ⟨hβ, hle⟩)

/-- **Theorem 2.1 (`thm:alpha`, complete existence and uniqueness)**:
given a valid DVDM direction set `l` and a nonnegative distribution `f` with integrable elementary
moments and `dvdmMacroVec l f ≠ 0`, there exists a unique multiplier `α ∈ dvdmDomain` such that
`dvdmMacroVec l (dvdmExpEquil l α) = dvdmMacroVec l f`, and `dvdmExpEquil l α` is the unique
minimizer of the discrete kinetic entropy `dvdmEntropy` subject to matching `dvdmMacroVec l f`. -/
theorem exists_dvdmExpEquil_of_macroVec {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l)
    {f : Fin N → ℝ → ℝ} (hf_nonneg : ∀ m ξ, 0 ≤ f m ξ)
    (hf_mom : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_ne : dvdmMacroVec l f ≠ 0) :
    ∃ α : EuclideanSpace ℝ (Fin (D + 2)),
      α ∈ dvdmDomain ∧
      dvdmMacroVec l (dvdmExpEquil l α) = dvdmMacroVec l f ∧
      (∀ α' ∈ dvdmDomain, dvdmMacroVec l (dvdmExpEquil l α') = dvdmMacroVec l f → α' = α) ∧
      (∀ g : Fin N → ℝ → ℝ, (∀ m ξ, 0 ≤ g m ξ) →
        (∀ m, Integrable (fun ξ ↦ g m ξ * Real.log (g m ξ) - g m ξ)) →
        (∀ m, Integrable (fun ξ ↦ g m ξ • dvdmElemMoment l m ξ)) →
        dvdmMacroVec l g = dvdmMacroVec l f →
        dvdmEntropy (dvdmExpEquil l α) ≤ dvdmEntropy g ∧
          (dvdmEntropy (dvdmExpEquil l α) = dvdmEntropy g ↔
            ∀ m : Fin N, g m =ᵐ[volume] dvdmExpEquil l α m)) := by
  obtain ⟨hρ_pos, hN_pos⟩ := dvdmRhoPos_of_ne_zero hf_nonneg hf_mom h_ne
  obtain ⟨_, _, hE_bound⟩ := dvdm_energy_gt_realizability_bound hl hf_nonneg hf_mom h_ne
  let ρ := dvdmHead (dvdmMacroVec l f); let U := ρ⁻¹ • dvdmMid (dvdmMacroVec l f)
  let E := ρ⁻¹ * dvdmLast (dvdmMacroVec l f)
  have hmacro_eq : contMacroState ρ U E = dvdmMacroVec l f := dvdm_ext
    (dvdmHead_contMacroState ρ U E)
    (by rw [dvdmMid_contMacroState]; dsimp only [U]; rw [smul_smul,
      mul_inv_cancel₀ hρ_pos.ne', one_smul])
    (by rw [dvdmLast_contMacroState]; dsimp only [E]; rw [← mul_assoc,
      mul_inv_cancel₀ hρ_pos.ne', one_mul])
  obtain ⟨α, hα_dom, hα_min⟩ := exists_dvdmDualObj_isMinOn hl hN_pos hρ_pos hE_bound
  have hα_sol := (dvdmDualObj_isMinOn_iff l (contMacroState ρ U E) hα_dom).mp hα_min
  rw [hmacro_eq] at hα_sol
  exact ⟨α, hα_dom, hα_sol, fun α' hα'_dom hα'_sol ↦
      dvdmExpEquil_eq_of_macroVec_eq hl hN_pos hα_dom hα'_dom (hα'_sol.trans hα_sol.symm),
    fun g hg_nn hg_ent hg_mom hg_eq ↦ dvdmEntropy_dvdmExpEquil_le l hα_dom hg_nn hg_ent hg_mom
      (hg_eq.trans hα_sol.symm)⟩

/-! ## Section 5: Equilibrium Temperature-Variance Relation (Remark 3.6) and Erratum #1 -/

/-- **Equilibrium energy-temperature identity (Remark 3.6, L555)**:
`ρ ‖U‖² + D ρ θ = ∑_m ρ_m u_m² + ρ σ²`. -/
theorem dvdmEquil_energy_temperature_eq {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hD : 0 < D)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain)
    {ρ E : ℝ} {U : EuclideanSpace ℝ (Fin D)}
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ U E) :
    ρ * ‖U‖ ^ 2 + (D : ℝ) * ρ * contTemperature D U E =
      (∑ m : Fin N, dvdmDirDensity l α m * dvdmDirVel l α m ^ 2) + ρ * dvdmSigmaSq α := by
  let ρm := dvdmDirDensity l α; let um := dvdmDirVel l α
  have hmacro := dvdmMacroVec_dvdmExpEquil l hα; rw [h_eq] at hmacro
  have hρ_eq : ρ = ∑ m : Fin N, ρm m := by simpa using congrArg dvdmHead hmacro
  have hE_eq : ρ * E = ∑ m : Fin N, ρm m * (um m ^ 2 + dvdmSigmaSq α) / 2 := by
    simpa using congrArg dvdmLast hmacro
  rw [show (D : ℝ) * ρ * contTemperature D U E = 2 * (ρ * E) - ρ * ‖U‖ ^ 2 from by
      rw [contTemperature_def]; field_simp [Nat.cast_ne_zero.mpr hD.ne'], hE_eq, Finset.mul_sum,
    show (∑ m : Fin N, 2 * (ρm m * (um m ^ 2 + dvdmSigmaSq α) / 2)) =
        (∑ m : Fin N, ρm m * um m ^ 2) + (∑ m : Fin N, ρm m) * dvdmSigmaSq α from by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring, ← hρ_eq]
  ring

/-- **Velocity variance identity (Remark 3.6, L550–553)**:
`∑_m ρ_m u_m² - ρ ‖U‖² = (2 ρ)⁻¹ ∑_{m,n} ρ_m ρ_n ‖u_m l_m - u_n l_n‖²`. -/
theorem dvdmEquil_vel_variance_eq {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin D)}
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ U E) :
    (∑ m : Fin N, dvdmDirDensity l α m * dvdmDirVel l α m ^ 2) - ρ * ‖U‖ ^ 2 =
      (2 * ρ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N,
        dvdmDirDensity l α m * dvdmDirDensity l α n *
          ‖dvdmDirVel l α m • l m - dvdmDirVel l α n • l n‖ ^ 2 := by
  let ρm := dvdmDirDensity l α; let um := dvdmDirVel l α
  have hmacro := dvdmMacroVec_dvdmExpEquil l hα; rw [h_eq] at hmacro
  have hρ_eq : ρ = ∑ m : Fin N, ρm m := by simpa using congrArg dvdmHead hmacro
  have hU_eq : ρ • U = ∑ m : Fin N, (ρm m * um m) • l m := by simpa using congrArg dvdmMid hmacro
  have hnorm_l : ∀ m : Fin N, ‖um m • l m‖ ^ 2 = um m ^ 2 := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs, hl.unit_norm m, mul_one, sq_abs]
  have hU_sq : ρ ^ 2 * ‖U‖ ^ 2 =
      ∑ m : Fin N, ∑ n : Fin N, ρm m * ρm n * ⟪um m • l m, um n • l n⟫_ℝ := by
    rw [show ρ ^ 2 * ‖U‖ ^ 2 = ‖ρ • U‖ ^ 2 from by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow],
      ← real_inner_self_eq_norm_sq, hU_eq, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right]; ring
  have hs : ρ * (∑ m : Fin N, ρm m * um m ^ 2) =
      ∑ m : Fin N, ∑ n : Fin N, ρm m * ρm n * ‖um m • l m‖ ^ 2 := by
    rw [hρ_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hnorm_l m]; ring
  have hdouble : 2 * ρ * ((∑ m : Fin N, ρm m * um m ^ 2) - ρ * ‖U‖ ^ 2) =
      ∑ m : Fin N, ∑ n : Fin N, ρm m * ρm n * ‖um m • l m - um n • l n‖ ^ 2 := by
    rw [show 2 * ρ * ((∑ m : Fin N, ρm m * um m ^ 2) - ρ * ‖U‖ ^ 2) =
        ρ * (∑ m : Fin N, ρm m * um m ^ 2) + ρ * (∑ m : Fin N, ρm m * um m ^ 2) -
          2 * (ρ ^ 2 * ‖U‖ ^ 2) by ring, hs]
    nth_rw 2 [Finset.sum_comm]
    rw [hU_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_sub_sq_real, mul_comm (ρm n) (ρm m)]; ring
  dsimp only [ρm, um] at hdouble; rw [← hdouble]; field_simp [hρ.ne']

/-- **Remark 3.6 (`σ² ≤ D θ` and exact strict-inequality characterization)**:
for `0 < D`, `dvdmSigmaSq α ≤ D * contTemperature D U E`, with strict inequality `<` iff two
directional velocities `u_m l_m` and `u_n l_n` differ. -/
theorem dvdmSigmaSq_le_mul_contTemperature {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hD : 0 < D)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain)
    {ρ E : ℝ} {U : EuclideanSpace ℝ (Fin D)}
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ U E) :
    dvdmSigmaSq α ≤ (D : ℝ) * contTemperature D U E ∧
      (dvdmSigmaSq α < (D : ℝ) * contTemperature D U E ↔
        ∃ m n : Fin N, dvdmDirVel l α m • l m ≠ dvdmDirVel l α n • l n) := by
  let ρm := dvdmDirDensity l α; let um := dvdmDirVel l α
  have hN_pos : 0 < N := hl.pos_directions hD
  have hmacro := dvdmMacroVec_dvdmExpEquil l hα; rw [h_eq] at hmacro
  have hρ_eq : ρ = ∑ m : Fin N, ρm m := by simpa using congrArg dvdmHead hmacro
  have hρ_pos : 0 < ρ :=
    hρ_eq ▸ Finset.sum_pos (fun m _ ↦ dvdmDirDensity_pos l hα m) ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  have hdiff_eq : ρ * ((D : ℝ) * contTemperature D U E - dvdmSigmaSq α) =
      (2 * ρ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, ρm m * ρm n * ‖um m • l m - um n • l n‖ ^ 2 := by
    linarith [dvdmEquil_energy_temperature_eq hD hα h_eq,
      dvdmEquil_vel_variance_eq hl hα hρ_pos h_eq]
  have hterm_nn : ∀ m n : Fin N, 0 ≤ ρm m * ρm n * ‖um m • l m - um n • l n‖ ^ 2 := fun m n ↦
    mul_nonneg (mul_nonneg (dvdmDirDensity_pos l hα m).le (dvdmDirDensity_pos l hα n).le)
      (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ m : Fin N, ∑ n : Fin N, ρm m * ρm n * ‖um m • l m - um n • l n‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn m n
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hdiff_eq ▸ mul_nonneg (by positivity) hsum_nn) hρ_pos), ⟨fun hlt ↦ ?_, fun ⟨m, n, hne⟩ ↦ ?_⟩⟩
  · by_contra hall; push Not at hall
    have hsum0 : (∑ m : Fin N, ∑ n : Fin N, ρm m * ρm n * ‖um m • l m - um n • l n‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ by
        rw [hall m n, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [hsum0, mul_zero] at hdiff_eq; linarith [(mul_eq_zero.mp hdiff_eq).resolve_left hρ_pos.ne']
  · have hterm_pos : 0 < ρm m * ρm n * ‖um m • l m - um n • l n‖ ^ 2 :=
      mul_pos (mul_pos (dvdmDirDensity_pos l hα m) (dvdmDirDensity_pos l hα n))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    have hsum_pos := lt_of_lt_of_le hterm_pos (le_trans
      (Finset.single_le_sum (fun j _ ↦ hterm_nn m j) (Finset.mem_univ n))
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
        (Finset.mem_univ m)))
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hρ_pos).mp
      (hdiff_eq ▸ mul_pos (by positivity) hsum_pos))

/-- **Strict inequality `σ² < D θ` for nonzero bulk velocity in `D ≥ 2` (Remark 3.6)**:
for `2 ≤ D` and `U ≠ 0`, `dvdmSigmaSq α < D * contTemperature D U E`. -/
theorem dvdmSigmaSq_lt_mul_contTemperature_of_vel_ne_zero {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hD : 2 ≤ D)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain)
    {ρ E : ℝ} {U : EuclideanSpace ℝ (Fin D)} (hU : U ≠ 0)
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ U E) :
    dvdmSigmaSq α < (D : ℝ) * contTemperature D U E := by
  have hD_pos : 0 < D := by omega
  have hN_pos : 0 < N := hl.pos_directions hD_pos
  rw [(dvdmSigmaSq_le_mul_contTemperature hl hD_pos hα h_eq).2]
  by_contra hall; push Not at hall
  let m0 : Fin N := ⟨0, hN_pos⟩; let v := dvdmDirVel l α m0 • l m0
  have hmacro := dvdmMacroVec_dvdmExpEquil l hα; rw [h_eq] at hmacro
  have hρ_eq : ρ = ∑ m : Fin N, dvdmDirDensity l α m := by simpa using congrArg dvdmHead hmacro
  have hρ_pos : 0 < ρ :=
    hρ_eq ▸ Finset.sum_pos (fun m _ ↦ dvdmDirDensity_pos l hα m) ⟨m0, Finset.mem_univ _⟩
  have hU_eq : ρ • U = ρ • v := by
    have hmid : ρ • U = ∑ m : Fin N, (dvdmDirDensity l α m * dvdmDirVel l α m) • l m := by
      simpa using congrArg dvdmMid hmacro
    rw [hmid, hρ_eq, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← smul_smul, hall m m0]
  have hv_ne : v ≠ 0 := by
    rwa [← smul_right_injective (EuclideanSpace ℝ (Fin D)) hρ_pos.ne' hU_eq]
  have hl_col : ∀ m : Fin N, l m = (dvdmDirVel l α m)⁻¹ • v := fun m ↦ by
    have hu : dvdmDirVel l α m ≠ 0 := fun hm ↦
      hv_ne ((hall m m0).symm.trans (by rw [hm, zero_smul]))
    dsimp only [v]; rw [← hall m m0, smul_smul, inv_mul_cancel₀ hu, one_smul]
  let i0 : Fin D := ⟨0, by omega⟩; let i1 : Fin D := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hdot : ∀ i : Fin D, ⟪v, WithLp.toLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = v i := fun i ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp [Pi.single_eq_same]
  have hex_ortho : ∃ η : EuclideanSpace ℝ (Fin D), η ≠ 0 ∧ ⟪v, η⟫_ℝ = 0 := by
    let e0 : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (Pi.single i0 1)
    let e1 : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (Pi.single i1 1)
    by_cases hv0 : v i0 = 0
    · exact ⟨e0, fun h0 ↦ by have := congrFun (congrArg WithLp.ofLp h0) i0; simp [e0] at this,
        by rw [hdot i0, hv0]⟩
    · refine ⟨v i1 • e0 - v i0 • e1, fun h0 ↦ hv0 (neg_eq_zero.mp ?_), by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hdot i0, hdot i1]
        ring⟩
      simpa [e0, e1, hi01.symm] using congrFun (congrArg WithLp.ofLp h0) i1
  rcases hex_ortho with ⟨η, hη_ne, hη_ortho⟩
  exact hη_ne (hl.full_rank η fun m ↦ by rw [hl_col m, real_inner_smul_left, hη_ortho, mul_zero])

/-- **Erratum #1 (Remark 3.6 equality at zero bulk velocity `U = 0`)**:
for `D > 0`, `N > 0`, direction family `l`, `ρ > 0`, and `θ > 0`, the zero-velocity isotropic
Maxwellian multiplier `α = (log (ρ / (N √(2π D θ))), 0, -(D θ)⁻¹)` belongs to `dvdmDomain`,
realizes `(ρ, 0, D θ / 2)` with continuous temperature `contTemperature D 0 (D θ / 2) = θ`,
and satisfies `dvdmSigmaSq α = D * θ`, refuting the paper's unconditional strict inequality
`σ² < D θ`. -/
theorem erratum1_sigmaSq_eq_mul_contTemperature_at_zero_velocity {D N : ℕ}
    (hD : 0 < D) (hN : 0 < N) (l : Fin N → EuclideanSpace ℝ (Fin D))
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    let E : ℝ := (D : ℝ) * θ / 2
    let α : EuclideanSpace ℝ (Fin (D + 2)) :=
      dvdmPack (Real.log (ρ / ((N : ℝ) * Real.sqrt (2 * Real.pi * ((D : ℝ) * θ)))))
        0 (-((D : ℝ) * θ)⁻¹)
    α ∈ dvdmDomain ∧
      dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ 0 E ∧
      contTemperature D 0 E = θ ∧
      dvdmSigmaSq α = (D : ℝ) * contTemperature D 0 E ∧
      ¬ (dvdmSigmaSq α < (D : ℝ) * contTemperature D 0 E) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let E : ℝ := (D : ℝ) * θ / 2
  let α : EuclideanSpace ℝ (Fin (D + 2)) :=
    dvdmPack (Real.log (ρ / ((N : ℝ) * Real.sqrt (2 * Real.pi * ((D : ℝ) * θ)))))
      0 (-((D : ℝ) * θ)⁻¹)
  have hα_dom : α ∈ dvdmDomain := by
    rw [mem_dvdmDomain_iff]; dsimp only [α]; rw [dvdmLast_dvdmPack]
    exact neg_lt_zero.mpr (inv_pos.mpr (mul_pos hD_pos hθ))
  have hσ_eq : dvdmSigmaSq α = (D : ℝ) * θ := by rw [dvdmSigmaSq_def]; simp [α]
  have hu_eq : ∀ m : Fin N, dvdmDirVel l α m = 0 := fun m ↦ by simp [dvdmDirVel_def, α]
  have hρm_eq : ∀ m : Fin N, dvdmDirDensity l α m = ρ / (N : ℝ) := fun m ↦ by
    have harg_pos : 0 < ρ / ((N : ℝ) * Real.sqrt (2 * Real.pi * ((D : ℝ) * θ))) := by positivity
    rw [dvdmDirDensity_def, hσ_eq, hu_eq m]
    simp only [α, dvdmHead_dvdmPack, zero_pow two_ne_zero, zero_div, add_zero]
    rw [Real.exp_log harg_pos]; field_simp [hN_pos.ne',
      (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi * ((D : ℝ) * θ))).ne']
  have hmacro : dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ 0 E := by
    rw [dvdmMacroVec_dvdmExpEquil l hα_dom, contMacroState_def]
    refine dvdm_ext (by simp [hρm_eq]; field_simp [hN_pos.ne']) (by simp [hu_eq])
      (by simp [hρm_eq, hu_eq, hσ_eq, E]; field_simp [hN_pos.ne'])
  have hT_eq : contTemperature D 0 E = θ := by
    rw [contTemperature_def]; simp [E]; field_simp [hD_pos.ne']
  exact ⟨hα_dom, hmacro, hT_eq, by rw [hσ_eq, hT_eq], fun hlt ↦ by
    change dvdmSigmaSq α < (D : ℝ) * contTemperature D 0 E at hlt
    rw [hσ_eq, hT_eq] at hlt; exact lt_irrefl _ hlt⟩

/-- Concrete 2D witness of Erratum #1 for `coordDir 2` (`D = 2`, `N = 2`, `U = 0`, `ρ = 1`,
`θ = 1`, `E = 1`), where `dvdmSigmaSq α = 2 * contTemperature 2 0 1 = 2`. -/
theorem erratum1_witness_2d :
    ∃ (l : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α : EuclideanSpace ℝ (Fin (2 + 2))) (ρ E : ℝ),
      IsDvdmDirectionSet l ∧ 0 < ρ ∧ α ∈ dvdmDomain ∧
        dvdmMacroVec l (dvdmExpEquil l α) = contMacroState ρ 0 E ∧
        0 < contTemperature 2 0 E ∧
        dvdmSigmaSq α = (2 : ℝ) * contTemperature 2 0 E := by
  obtain ⟨hα, hmacro, hT, hσ, _⟩ :=
    erratum1_sigmaSq_eq_mul_contTemperature_at_zero_velocity (D := 2) (N := 2)
      (by omega) (by omega) (coordDir 2) (one_pos : (0 : ℝ) < 1) (one_pos : (0 : ℝ) < 1)
  exact ⟨coordDir 2, _, 1, ((2 : ℕ) : ℝ) * 1 / 2, isDvdmDirectionSet_coordDir 2, one_pos, hα,
    hmacro, by rw [hT]; exact one_pos, by simpa using hσ⟩

end Papers.arxiv_2206_00572
