module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.SubgradientBounds
public import Papers.arxiv_2201_07222.ReparamApproximation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Speed-Reparametrization Convergence and Energy Engine (Section 4.3)

This module formalizes the shared piecewise speed-reparametrization engine from Section 4.3
(Steps vi–xviii and Steps ix'–xviii') of Carlo Mariconda, *Avoidance of the Lavrentiev gap for
one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».reparamSpeed`,
  `Papers.«arxiv-2201.07222».reparamSpeed_of_mem_left`,
  `Papers.«arxiv-2201.07222».reparamSpeed_of_mem_right`,
  `Papers.«arxiv-2201.07222».reparamSpeed_of_not_mem`,
  `Papers.«arxiv-2201.07222».reparamSpeed_props`:
  the three-regime reparametrization speed function (high-speed truncation on `S`, slow-down `μ`
  on `Σ`, unit speed elsewhere) and its integrability, total-mass, `L¹`-deviation, and velocity
  bounds.
* `Papers.«arxiv-2201.07222».tendstoInW1pInterval_reparam`:
  `W^{1,p}` convergence of the reparametrized trajectories `y ∘ reparamInvOn (φ h) t T` to `y`
  (Steps xviii and xviii').
* `Papers.«arxiv-2201.07222».factoredEnergy_reparam_bound`:
  asymptotic energy upper bound `limsup F(y ∘ reparamInvOn (φ h) t T) ≤ F(y)` combining the
  subgradient bounds, Condition (S) time shift, and continuity of `Ψ` (Steps xii–xvii).

## Source correspondence

* Section 4.3 (Proof of Theorem 3.2, Steps vi–xviii and Steps ix'–xviii'):
  `reparamSpeed`, `reparamSpeed_props`, `tendstoInW1pInterval_reparam`,
  `factoredEnergy_reparam_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Speed-Reparametrization Convergence and Energy Engine (Section 4.3) -/

section ReparamEngine


private lemma rpow_norm_sub_le_two {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) {p : ℝ} (hp : 0 ≤ p) :
    ‖a - b‖ ^ p ≤ (2 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
  let M := max ‖a‖ ‖b‖
  have hM0 : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have hsum : ‖a - b‖ ≤ 2 * M := by
    linarith [norm_sub_le a b, le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  have h1 := (Real.rpow_le_rpow (norm_nonneg _) hsum hp).trans_eq
    (Real.mul_rpow (by positivity) hM0)
  have h2 : M ^ p ≤ ‖a‖ ^ p + ‖b‖ ^ p := by
    have ha0 : 0 ≤ ‖a‖ ^ p := by positivity
    have hb0 : 0 ≤ ‖b‖ ^ p := by positivity
    rcases max_choice ‖a‖ ‖b‖ with hMa | hMb <;>
      [rw [show M = ‖a‖ from hMa]; rw [show M = ‖b‖ from hMb]] <;> linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma tendsto_setIntegral_zero_of_measure_tendsto_zero {t T : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Icc t T) volume)
    {E : ℕ → Set ℝ} (hE_sub : ∀ h, E h ⊆ Icc t T)
    (hE_vol : Tendsto (fun h ↦ volume (E h)) atTop (𝓝 0)) :
    Tendsto (fun h ↦ ∫ s in E h, f s) atTop (𝓝 0) := by
  have hvol_res : Tendsto (fun h ↦ (volume.restrict (Icc t T)) (E h)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_vol (fun _ ↦ bot_le) fun h ↦ by
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono inter_subset_left
  exact (hf_int.tendsto_setIntegral_nhds_zero hvol_res).congr fun h ↦
    congr_arg (∫ s, f s ∂·) (Measure.restrict_restrict_of_subset (hE_sub h) (μ := volume))

/-- Piecewise reparametrization speed function: `‖u_mk τ‖ / ν` on `S`, `μ` on `Sig`, and
`1` elsewhere (Section 4.3, Steps ix and ix'). -/
def reparamSpeed {n : ℕ} (u_mk : ℝ → EuclideanSpace ℝ (Fin n))
    (S Sig : Set ℝ) (μ ν τ : ℝ) : ℝ := by
  classical
  exact if τ ∈ S then ‖u_mk τ‖ / ν else if τ ∈ Sig then μ else 1

/-- Value of `reparamSpeed` on the high-speed set `S`. -/
theorem reparamSpeed_of_mem_left {n : ℕ} (u_mk : ℝ → EuclideanSpace ℝ (Fin n))
    {S Sig : Set ℝ} {μ ν τ : ℝ} (hS : τ ∈ S) :
    reparamSpeed u_mk S Sig μ ν τ = ‖u_mk τ‖ / ν := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hS).elim

/-- Value of `reparamSpeed` on the slow-down set `Sig` outside `S`. -/
theorem reparamSpeed_of_mem_right {n : ℕ} (u_mk : ℝ → EuclideanSpace ℝ (Fin n))
    {S Sig : Set ℝ} {μ ν τ : ℝ} (hS : τ ∉ S) (hSig : τ ∈ Sig) :
    reparamSpeed u_mk S Sig μ ν τ = μ := by
  classical
  exact (ite_eq_right_iff.mpr fun h ↦ (hS h).elim).trans (ite_eq_left_iff.mpr fun h ↦ (h hSig).elim)

/-- Value of `reparamSpeed` outside `S ∪ Sig`. -/
theorem reparamSpeed_of_not_mem {n : ℕ} (u_mk : ℝ → EuclideanSpace ℝ (Fin n))
    {S Sig : Set ℝ} {μ ν τ : ℝ} (hS : τ ∉ S) (hSig : τ ∉ Sig) :
    reparamSpeed u_mk S Sig μ ν τ = 1 := by
  classical
  exact (ite_eq_right_iff.mpr fun h ↦ (hS h).elim).trans
    (ite_eq_right_iff.mpr fun h ↦ (hSig h).elim)

private lemma reparamSpeed_eq_indicator {n : ℕ} (u_mk : ℝ → EuclideanSpace ℝ (Fin n))
    {S Sig : Set ℝ} (hdisj : Disjoint S Sig) (μ ν τ : ℝ) :
    reparamSpeed u_mk S Sig μ ν τ =
      1 + S.indicator (fun u ↦ ‖u_mk u‖ / ν - 1) τ + Sig.indicator (fun _ ↦ μ - 1) τ := by
  by_cases hS : τ ∈ S
  · rw [reparamSpeed_of_mem_left _ hS, Set.indicator_of_mem hS,
      Set.indicator_of_notMem (Disjoint.notMem_of_mem_left hdisj hS)]; ring
  · by_cases hSig : τ ∈ Sig
    · rw [reparamSpeed_of_mem_right _ hS hSig, Set.indicator_of_notMem hS,
        Set.indicator_of_mem hSig]; ring
    · rw [reparamSpeed_of_not_mem _ hS hSig, Set.indicator_of_notMem hS,
        Set.indicator_of_notMem hSig]; ring

/-- Basic measurability, integrability, mass, `L¹`-deviation, and velocity bounds for
`reparamSpeed` (Section 4.3, Steps vi, ix, xi, xii). -/
theorem reparamSpeed_props {t T μ ν : ℝ} {n : ℕ}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hy_int : IntegrableOn (deriv y) (Icc t T) volume)
    (hu_sm : StronglyMeasurable u_mk) (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hμ_le : μ ≤ 1) (hν_pos : 0 < ν)
    {Sig : Set ℝ} (hSig_meas : MeasurableSet Sig) (hSig_sub : Sig ⊆ Icc t T)
    (hSig_disj : Disjoint {τ ∈ Icc t T | ν < ‖u_mk τ‖} Sig)
    (hSig_speed : ∀ τ ∈ Sig, ‖u_mk τ‖ ≤ μ * ν) :
    let S := {τ ∈ Icc t T | ν < ‖u_mk τ‖}
    let w := reparamSpeed u_mk S Sig μ ν
    let ε := ∫ τ in S, (‖u_mk τ‖ / ν - 1)
    MeasurableSet S ∧ IntegrableOn (fun τ ↦ ‖u_mk τ‖ / ν - 1) S volume ∧
      IntegrableOn w (Icc t T) volume ∧ 0 ≤ ε ∧ ε ≤ (∫ τ in Icc t T, ‖deriv y τ‖) / ν ∧
      (volume S).toReal ≤ (∫ τ in Icc t T, ‖deriv y τ‖) / ν ∧
      (∫ τ in Icc t T, w τ) = (T - t) + ε + (μ - 1) * (volume Sig).toReal ∧
      (∫ τ in Icc t T, |w τ - 1|) = ε + (1 - μ) * (volume Sig).toReal ∧
      (∀ τ, μ ≤ w τ) ∧ (∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * w τ) := by
  intro S w ε
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hu_sm.norm.measurable)
  have hS_sub : S ⊆ Icc t T := fun _ h ↦ h.1
  have hS_fin : volume S ≠ ⊤ := ((measure_mono hS_sub).trans_lt measure_Icc_lt_top).ne
  have hSig_fin : volume Sig ≠ ⊤ := ((measure_mono hSig_sub).trans_lt measure_Icc_lt_top).ne
  have hu_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖) (Icc t T) volume :=
    hy_int.norm.congr (hu_ae.mono fun _ h ↦ by simp [h])
  have hex_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖ / ν - 1) S volume :=
    ((hu_int.mono_set hS_sub).div_const ν).sub (integrableOn_const (hs := hS_fin))
  have hindS_int : IntegrableOn (S.indicator fun u ↦ ‖u_mk u‖ / ν - 1) (Icc t T) volume := by
    rwa [IntegrableOn, integrable_indicator_iff hS_meas, IntegrableOn,
      Measure.restrict_restrict_of_subset hS_sub]
  have hindSig_int : IntegrableOn (Sig.indicator fun _ ↦ μ - 1) (Icc t T) volume := by
    rw [IntegrableOn, integrable_indicator_iff hSig_meas, IntegrableOn,
      Measure.restrict_restrict_of_subset hSig_sub]
    exact integrableOn_const (hs := hSig_fin)
  have hw_eq := reparamSpeed_eq_indicator u_mk hSig_disj μ ν
  have hw_int : IntegrableOn w (Icc t T) volume :=
    (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hindS_int).add hindSig_int).congr_fun
      (fun τ _ ↦ (hw_eq τ).symm) measurableSet_Icc
  have hε_nonneg : 0 ≤ ε :=
    setIntegral_nonneg hS_meas fun τ hτ ↦ sub_nonneg.mpr ((one_lt_div hν_pos).mpr hτ.2).le
  have hu_eq_int : ∫ τ in Icc t T, ‖u_mk τ‖ = ∫ τ in Icc t T, ‖deriv y τ‖ :=
    integral_congr_ae (hu_ae.mono fun _ h ↦ by simp [h])
  have hε_le : ε ≤ (∫ τ in Icc t T, ‖deriv y τ‖) / ν := by
    have h1 := integral_mono hex_int ((hu_int.mono_set hS_sub).div_const ν) fun _ ↦ by linarith
    have h2 := setIntegral_mono_set (hu_int.div_const ν)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall hS_sub)
    exact h1.trans (h2.trans_eq (by rw [integral_div, hu_eq_int]))
  have hvolS_le : (volume S).toReal ≤ (∫ τ in Icc t T, ‖deriv y τ‖) / ν := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hS_fin)) (hu_int.mono_set hS_sub)
      hS_meas fun τ hτ ↦ hτ.2.le
    have h2 := setIntegral_mono_set hu_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hS_sub)
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at h1
    exact (le_div_iff₀' hν_pos).mpr (h1.trans (h2.trans_eq hu_eq_int))
  have hw_integral : (∫ τ in Icc t T, w τ) = (T - t) + ε + (μ - 1) * (volume Sig).toReal := by
    have h1 : ∫ τ in Icc t T, (1 + S.indicator (fun u ↦ ‖u_mk u‖ / ν - 1) τ +
          Sig.indicator (fun _ ↦ μ - 1) τ) =
        (∫ τ in Icc t T, (1 + S.indicator (fun u ↦ ‖u_mk u‖ / ν - 1) τ)) +
          ∫ τ in Icc t T, Sig.indicator (fun _ ↦ μ - 1) τ :=
      integral_add ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hindS_int) hindSig_int
    have h2 : ∫ τ in Icc t T, (1 + S.indicator (fun u ↦ ‖u_mk u‖ / ν - 1) τ) =
        (∫ _ in Icc t T, (1 : ℝ)) + ∫ τ in Icc t T, S.indicator (fun u ↦ ‖u_mk u‖ / ν - 1) τ :=
      integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hindS_int
    rw [setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ hw_eq τ, h1, h2,
      setIntegral_const, Real.volume_real_Icc_of_le htT, smul_eq_mul, mul_one,
      setIntegral_indicator hS_meas, inter_eq_right.mpr hS_sub,
      setIntegral_indicator hSig_meas, inter_eq_right.mpr hSig_sub,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm (volume Sig).toReal]
  have hw_abs : (∫ τ in Icc t T, |w τ - 1|) = ε + (1 - μ) * (volume Sig).toReal := by
    have hindSig_abs : IntegrableOn (Sig.indicator fun _ ↦ 1 - μ) (Icc t T) volume := by
      rw [IntegrableOn, integrable_indicator_iff hSig_meas, IntegrableOn,
        Measure.restrict_restrict_of_subset hSig_sub]
      exact integrableOn_const (hs := hSig_fin)
    have habs_eq : ∀ τ, |w τ - 1| =
        S.indicator (fun u ↦ ‖u_mk u‖ / ν - 1) τ + Sig.indicator (fun _ ↦ 1 - μ) τ := fun τ ↦ by
      by_cases hS : τ ∈ S
      · rw [show w τ = reparamSpeed u_mk S Sig μ ν τ from rfl, reparamSpeed_of_mem_left _ hS,
          Set.indicator_of_mem hS,
          Set.indicator_of_notMem (Disjoint.notMem_of_mem_left hSig_disj hS), add_zero,
          abs_of_nonneg (sub_nonneg.mpr ((one_lt_div hν_pos).mpr hS.2).le)]
      · by_cases hSig : τ ∈ Sig
        · rw [show w τ = reparamSpeed u_mk S Sig μ ν τ from rfl,
            reparamSpeed_of_mem_right _ hS hSig, Set.indicator_of_notMem hS,
            Set.indicator_of_mem hSig, zero_add, abs_of_nonpos (sub_nonpos.mpr hμ_le), neg_sub]
        · rw [show w τ = reparamSpeed u_mk S Sig μ ν τ from rfl,
            reparamSpeed_of_not_mem _ hS hSig, Set.indicator_of_notMem hS,
            Set.indicator_of_notMem hSig, sub_self, abs_zero, add_zero]
    rw [setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ habs_eq τ,
      integral_add hindS_int hindSig_abs, setIntegral_indicator hS_meas, inter_eq_right.mpr hS_sub,
      setIntegral_indicator hSig_meas, inter_eq_right.mpr hSig_sub,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm (volume Sig).toReal]
  have hw_ge : ∀ τ, μ ≤ w τ := fun τ ↦ by
    by_cases hS : τ ∈ S
    · exact (hμ_le.trans ((one_lt_div hν_pos).mpr hS.2).le).trans_eq
        (reparamSpeed_of_mem_left _ hS).symm
    · by_cases hSig : τ ∈ Sig
      · exact le_of_eq (reparamSpeed_of_mem_right _ hS hSig).symm
      · exact hμ_le.trans_eq (reparamSpeed_of_not_mem _ hS hSig).symm
  have hspeed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * w τ := by
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with τ hτ_eq hτI
    rw [hτ_eq]
    by_cases hS : τ ∈ S
    · rw [show w τ = reparamSpeed u_mk S Sig μ ν τ from rfl, reparamSpeed_of_mem_left _ hS,
        mul_div_cancel₀ _ hν_pos.ne']
    · by_cases hSig : τ ∈ Sig
      · rw [show w τ = reparamSpeed u_mk S Sig μ ν τ from rfl, reparamSpeed_of_mem_right _ hS hSig]
        simpa [mul_comm] using hSig_speed τ hSig
      · rw [show w τ = reparamSpeed u_mk S Sig μ ν τ from rfl, reparamSpeed_of_not_mem _ hS hSig,
          mul_one]
        exact not_lt.mp fun hgt ↦ hS ⟨hτI, hgt⟩
  exact ⟨hS_meas, hex_int, hw_int, hε_nonneg, hε_le, hvolS_le, hw_integral, hw_abs, hw_ge, hspeed⟩

private lemma reparam_ae_deriv_and_dev_tendsto {t T μ : ℝ} {n : ℕ}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℕ → ℝ} {Sig : ℕ → Set ℝ} {φ : ℕ → ℝ → ℝ}
    (htT : t ≤ T) (hy_int : IntegrableOn (deriv y) (Icc t T) volume)
    (hu_sm : StronglyMeasurable u_mk) (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1)
    (hν_pos : ∀ h, 0 < ν h) (hν_tendsto : Tendsto ν atTop atTop)
    (hSig_meas : ∀ h, MeasurableSet (Sig h)) (hSig_sub : ∀ h, Sig h ⊆ Icc t T)
    (hSig_disj : ∀ h, Disjoint {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h))
    (hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h)
    (hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0))
    (hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)]
      reparamSpeed u_mk {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h) μ (ν h))
    (hφ_dev : ∀ h, ∀ τ ∈ Icc t T, |φ h τ - τ| ≤
      ∫ u in Icc t T,
        |reparamSpeed u_mk {s ∈ Icc t T | ν h < ‖u_mk s‖} (Sig h) μ (ν h) u - 1|) :
    let S : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
    let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (S h) (Sig h) μ (ν h)
    (∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv (φ h) τ) ∧
      (∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ) ∧
      (∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ) ∧
      Tendsto (fun h ↦ (∫ τ in Icc t T, ‖deriv y τ‖) / ν h) atTop (𝓝 0) ∧
      Tendsto (fun h ↦ (volume (Sig h)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun h ↦ ∫ u in Icc t T, |w h u - 1|) atTop (𝓝 0) ∧
      TendstoUniformlyOn φ id atTop (Icc t T) := by
  intro S w
  have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_le (hν_pos h)
    (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
  have hφ_ge : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv (φ h) τ := fun h ↦
    (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
    (hφ_ge h).mono fun _ hle ↦ hμ_pos.trans_le hle
  have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
    fun h ↦ by
      filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
  have hinv_zero : Tendsto (fun h ↦ (∫ τ in Icc t T, ‖deriv y τ‖) / ν h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hν_tendsto
  have hSig_real_zero : Tendsto (fun h ↦ (volume (Sig h)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hSig_vol |>.trans_eq (by simp)
  have hdev_zero : Tendsto (fun h ↦ ∫ u in Icc t T, |w h u - 1|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun h ↦ ?_)
      (by simpa using hinv_zero.add (hSig_real_zero.const_mul (1 - μ)))
    rw [(hprops h).2.2.2.2.2.2.2.1]
    exact add_le_add (hprops h).2.2.2.2.1 le_rfl
  have hφ_unif : TendstoUniformlyOn φ id atTop (Icc t T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hdev_zero.eventually (gt_mem_nhds hε)] with h hh τ hτ
    rw [Real.dist_eq, id_eq, abs_sub_comm]; exact (hφ_dev h τ hτ).trans_lt hh
  exact ⟨hφ_ge, hφ_pos, hy_speed, hinv_zero, hSig_real_zero, hdev_zero, hφ_unif⟩

/-- `W^{1,p}` convergence of the reparametrized sequence `y ∘ reparamInvOn (φ h) t T` to `y`
(Section 4.3, Steps xviii and xviii'). -/
theorem tendstoInW1pInterval_reparam {p t T μ : ℝ} {n : ℕ}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hyW : MemW1pInterval p t T y) (hu_sm : StronglyMeasurable u_mk)
    (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk) (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1)
    {ν : ℕ → ℝ} {Sig : ℕ → Set ℝ} {φ : ℕ → ℝ → ℝ}
    (hν_pos : ∀ h, 0 < ν h) (hν_tendsto : Tendsto ν atTop atTop)
    (hSig_meas : ∀ h, MeasurableSet (Sig h)) (hSig_sub : ∀ h, Sig h ⊆ Icc t T)
    (hSig_disj : ∀ h, Disjoint {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h))
    (hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h)
    (hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0))
    (hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T)
    (hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)]
      reparamSpeed u_mk {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h) μ (ν h))
    (hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T))
    (hφ_dev : ∀ h, ∀ τ ∈ Icc t T, |φ h τ - τ| ≤
      ∫ u in Icc t T,
        |reparamSpeed u_mk {s ∈ Icc t T | ν h < ‖u_mk s‖} (Sig h) μ (ν h) u - 1|) :
    TendstoInW1pInterval p t T (fun h ↦ y ∘ reparamInvOn (φ h) t T) y := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  obtain ⟨hy_ac, hy_lp⟩ := memW1pInterval_iff.mp hyW
  have hy_int := hyW.integrableOn_deriv hp htT
  let S : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
  let ψ : ℕ → ℝ → ℝ := fun h ↦ reparamInvOn (φ h) t T
  let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ ψ h
  have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_le (hν_pos h)
    (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
  obtain ⟨hφ_ge, hφ_pos, hy_speed, hinv_zero, -, hdev_zero, hφ_unif⟩ :=
    reparam_ae_deriv_and_dev_tendsto htT hy_int hu_sm hu_ae hμ_pos hμ_le hν_pos hν_tendsto
      hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol hφ_deriv hφ_dev
  have hW_seq := fun h ↦ memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h)
    hμ_pos (hν_pos h).le (hφ_ge h) (hy_speed h) (hφ_surj h)
  have hy_unif : TendstoUniformlyOn ySeq y atTop (Icc t T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hy_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hyW.continuousOn htT)) ε hε
    filter_upwards [hdev_zero.eventually (gt_mem_nhds hδ_pos)] with h hh s hs
    obtain ⟨hinv, hbij_inv, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
    have hψs_mem := hbij_inv.mapsTo (hφ_surj h hs)
    have hdist_eq : dist s (ψ h s) = |φ h (ψ h s) - ψ h s| := by
      rw [Real.dist_eq, hinv.2 (hφ_surj h hs)]
    exact hy_uc s hs (ψ h s) hψs_mem
      (hdist_eq ▸ (hφ_dev h (ψ h s) hψs_mem).trans_lt hh)
  refine tendstoInW1pInterval_of_tendstoUniformlyOn_of_integral_rpow hp htT
    (fun h ↦ (hW_seq h).2.1.continuousOn htT) (hyW.continuousOn htT)
    (fun h ↦ (memW1pInterval_iff.mp (hW_seq h).2.1).2) hy_lp hy_unif ?_
  have hy_rpow_int : IntegrableOn (fun s ↦ ‖deriv y s‖ ^ p) (Icc t T) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp_pos.le] using
      hy_lp.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hS_vol : Tendsto (fun h ↦ volume (S h)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hinv_zero) (fun _ ↦ bot_le) fun h ↦ ?_
    have hfin : volume (S h) ≠ ⊤ :=
      ((measure_mono (fun _ hτ ↦ hτ.1 : S h ⊆ Icc t T)).trans_lt measure_Icc_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hprops h).2.2.2.2.2.1
  have hlip_ψ : ∀ h, LipschitzOnWith (Real.toNNReal μ⁻¹) (ψ h) (Icc t T) := fun h ↦
    (lipschitzOnWith_reparamInvOn htT (hφ_ac h) hμ_pos (hφ_ge h)).mono (hφ_surj h)
  have hφ_surj_img : ∀ h, Icc t T ⊆ φ h '' Icc t T := fun h ↦
    (hφ_surj h).trans (image_Icc_eq_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)).symm.subset
  have hleft_ψ : ∀ h, LeftInvOn (ψ h) (φ h) (Icc t T ∩ (φ h) ⁻¹' Icc t T) := fun h ↦
    (invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)).1.1.mono inter_subset_left
  have hterm1 := tendsto_integral_norm_comp_sub_rpow_on_preimage htT hp_pos hy_lp hφ_ac hφ_pos
    hφ_surj_img hleft_ψ hlip_ψ hφ_unif
  have hterm_Sig1 := tendsto_setIntegral_zero_of_measure_tendsto_zero hy_rpow_int hSig_sub hSig_vol
  have hterm_S1 := tendsto_setIntegral_zero_of_measure_tendsto_zero hy_rpow_int
    (fun _ (_ : ℝ) (hτ : _ ∈ S _) ↦ hτ.1) hS_vol
  let D : ℕ → Set ℝ := fun h ↦ Icc (ψ h t) (ψ h T)
  have hD_info := fun h ↦ preimage_Icc_eq_Icc_reparamInvOn htT htT (hφ_ac h) (hφ_pos h) (hφ_surj h)
  have hD_sub : ∀ h, D h ⊆ Icc t T := fun h ↦ Icc_subset_Icc (hD_info h).1.1 (hD_info h).2.1.2
  have himg_Sig_sub : ∀ h, φ h '' (D h ∩ Sig h) ⊆ Icc t T := fun h ↦
    (image_mono inter_subset_left).trans (hD_info h).2.2.2.2.1.image_eq.subset
  have himg_S_sub : ∀ h, φ h '' (D h ∩ S h) ⊆ Icc t T := fun h ↦
    (image_mono inter_subset_left).trans (hD_info h).2.2.2.2.1.image_eq.subset
  have himg_Sig_vol : Tendsto (fun h ↦ volume (φ h '' (D h ∩ Sig h))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hSig_vol (Or.inr (ENNReal.ofReal_ne_top (r := μ))))
      (fun _ ↦ bot_le) fun h ↦ ?_
    rw [measure_image_eq_setLIntegral_deriv_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)
      (inter_subset_left.trans (hD_sub h))]
    have hle1 : ∫⁻ τ in D h ∩ Sig h, ENNReal.ofReal (deriv (φ h) τ) ≤
        ∫⁻ _ in D h ∩ Sig h, ENNReal.ofReal μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          ((inter_subset_left : D h ∩ Sig h ⊆ D h).trans (hD_sub h)) (hφ_deriv h),
        ae_restrict_mem (measurableSet_Icc.inter (hSig_meas h))] with τ h1 hτ
      rw [h1, reparamSpeed_of_mem_right _ (Disjoint.notMem_of_mem_right (hSig_disj h) hτ.2) hτ.2]
    exact hle1.trans ((by simp : ∫⁻ _ in D h ∩ Sig h, ENNReal.ofReal μ =
      ENNReal.ofReal μ * volume (D h ∩ Sig h)).trans_le
      (mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) zero_le))
  have himg_S_vol : Tendsto (fun h ↦ volume (φ h '' (D h ∩ S h))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hinv_zero) (fun _ ↦ bot_le) fun h ↦ ?_
    rw [measure_image_eq_setLIntegral_deriv_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)
      (inter_subset_left.trans (hD_sub h))]
    have hle1 : ∫⁻ τ in D h ∩ S h, ENNReal.ofReal (deriv (φ h) τ) ≤
        ∫⁻ τ in Icc t T, ENNReal.ofReal (‖deriv y τ‖ / ν h) := by
      refine (lintegral_mono_ae ?_).trans
        (lintegral_mono_set ((inter_subset_left : D h ∩ S h ⊆ D h).trans (hD_sub h)))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          ((inter_subset_left : D h ∩ S h ⊆ D h).trans (hD_sub h)) ((hφ_deriv h).and hu_ae),
        ae_restrict_mem (measurableSet_Icc.inter (hprops h).1)] with τ ⟨h1, h2⟩ hτ
      rw [h1, reparamSpeed_of_mem_left _ hτ.2, h2]
    rwa [← ofReal_integral_eq_lintegral_ofReal (hy_int.norm.div_const (ν h))
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (hν_pos h).le),
      integral_div] at hle1
  have hterm_Sig2 := tendsto_setIntegral_zero_of_measure_tendsto_zero hy_rpow_int
    himg_Sig_sub himg_Sig_vol
  have hterm_S2 := tendsto_setIntegral_zero_of_measure_tendsto_zero hy_rpow_int
    himg_S_sub himg_S_vol
  let U : ℕ → ℝ := fun h ↦
    (∫ τ in Icc t T ∩ (φ h) ⁻¹' Icc t T, ‖deriv y (φ h τ) - deriv y τ‖ ^ p) +
      (2 : ℝ) ^ p * (((μ⁻¹) ^ p * μ) * (∫ τ in Sig h, ‖deriv y τ‖ ^ p) +
        ∫ s in φ h '' (D h ∩ Sig h), ‖deriv y s‖ ^ p) +
      (2 : ℝ) ^ p * ((∫ τ in S h, ‖deriv y τ‖ ^ p) + ∫ s in φ h '' (D h ∩ S h), ‖deriv y s‖ ^ p)
  have hU_zero : Tendsto U atTop (𝓝 0) := by
    simpa [U] using (hterm1.add
      (((hterm_Sig1.const_mul ((μ⁻¹) ^ p * μ)).add hterm_Sig2).const_mul ((2 : ℝ) ^ p))).add
      ((hterm_S1.add hterm_S2).const_mul ((2 : ℝ) ^ p))
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun h ↦ ?_) hU_zero
  rw [setIntegral_norm_deriv_comp_reparamInvOn_sub_rpow_eq htT htT hy_ac (hφ_ac h) hμ_pos
    (hν_pos h).le (hφ_ge h) (hy_speed h) (hφ_surj h)]
  let g : ℝ → ℝ := fun τ ↦ ‖(deriv (φ h) τ)⁻¹ • deriv y τ - deriv y (φ h τ)‖ ^ p * deriv (φ h) τ
  have hbij_D := (hD_info h).2.2.2.2.1
  have hφ_ac_D : AbsolutelyContinuousOnInterval (φ h) (ψ h t) (ψ h T) :=
    (hφ_ac h).mono (by rw [uIcc_of_le (hD_info h).2.2.1, uIcc_of_le htT]; exact hD_sub h)
  have hg_int : IntegrableOn g (D h) volume := by
    have hi_s : IntegrableOn (fun s ↦ ‖deriv (ySeq h) s - deriv y s‖ ^ p) (Icc t T) volume := by
      simpa [IntegrableOn, ENNReal.toReal_ofReal hp_pos.le] using
        ((memW1pInterval_iff.mp (hW_seq h).2.1).2.sub hy_lp).integrable_norm_rpow
          hp_ne0 ENNReal.ofReal_ne_top
    have hi_pull := (integrableOn_iff_of_ac_bijOn (hD_info h).2.2.1 htT hφ_ac_D hbij_D
      (ae_restrict_of_ae_restrict_of_subset (hD_sub h) (hφ_pos h)) Subset.rfl).mp hi_s
    rw [inter_eq_left.mpr hbij_D.mapsTo] at hi_pull
    refine hi_pull.congr_fun_ae ?_
    filter_upwards [ae_deriv_comp_reparamInvOn_apply htT htT hy_ac (hφ_ac h) hμ_pos (hν_pos h).le
      (hφ_ge h) (hy_speed h) (hφ_surj h)] with τ hcr
    dsimp [g, ySeq, ψ]; rw [hcr, mul_comm]
  obtain ⟨hmem_comp, -⟩ := memLp_comp_and_integral_rpow_le_of_lipschitz_inv htT hp_pos (hφ_ac h)
    (hφ_pos h) (hφ_surj_img h) (hleft_ψ h) (hlip_ψ h) hy_lp
  have hcomp_int_D : IntegrableOn (fun τ ↦ ‖deriv y (φ h τ)‖ ^ p * deriv (φ h) τ) (D h) volume := by
    have hi := (integrableOn_iff_of_ac_bijOn (hD_info h).2.2.1 htT hφ_ac_D hbij_D
      (ae_restrict_of_ae_restrict_of_subset (hD_sub h) (hφ_pos h)) Subset.rfl).mp hy_rpow_int
    rw [inter_eq_left.mpr hbij_D.mapsTo] at hi
    exact hi.congr_fun (fun τ _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Icc
  let D₁ := D h \ (S h ∪ Sig h); let D₂ := D h ∩ Sig h; let D₃ := D h ∩ S h
  have hD₁_meas : MeasurableSet D₁ := measurableSet_Icc.diff ((hprops h).1.union (hSig_meas h))
  have hD₂_meas : MeasurableSet D₂ := measurableSet_Icc.inter (hSig_meas h)
  have hD₃_meas : MeasurableSet D₃ := measurableSet_Icc.inter (hprops h).1
  have hpart : D h = D₁ ∪ D₂ ∪ D₃ := by
    ext τ; simp only [D₁, D₂, D₃, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
  have hdisj12 : Disjoint D₁ D₂ := disjoint_left.mpr fun _ h1 h2 ↦ h1.2 (Or.inr h2.2)
  have hdisj12_3 : Disjoint (D₁ ∪ D₂) D₃ := disjoint_left.mpr fun τ h12 h3 ↦ by
    rcases h12 with h1 | h2
    · exact h1.2 (Or.inl h3.2)
    · exact Disjoint.notMem_of_mem_left (hSig_disj h) h3.2 h2.2
  have hsplit : ∫ τ in D h, g τ = (∫ τ in D₁, g τ) + (∫ τ in D₂, g τ) + (∫ τ in D₃, g τ) := by
    conv_lhs => rw [hpart]
    rw [setIntegral_union hdisj12_3 hD₃_meas
        (hg_int.mono_set (by rw [hpart]; exact subset_union_left))
        (hg_int.mono_set inter_subset_left),
      setIntegral_union hdisj12 hD₂_meas (hg_int.mono_set sdiff_subset)
        (hg_int.mono_set inter_subset_left)]
  have hb₁ : ∫ τ in D₁, g τ ≤
      ∫ τ in Icc t T ∩ (φ h) ⁻¹' Icc t T, ‖deriv y (φ h τ) - deriv y τ‖ ^ p := by
    have hdiff_int : IntegrableOn (fun τ ↦ ‖deriv y (φ h τ) - deriv y τ‖ ^ p)
        (Icc t T ∩ (φ h) ⁻¹' Icc t T) volume := by
      simpa [IntegrableOn, ENNReal.toReal_ofReal hp_pos.le] using
        (hmem_comp.sub
          (hy_lp.mono_measure
            (Measure.restrict_mono inter_subset_left le_rfl))).integrable_norm_rpow
          hp_ne0 ENNReal.ofReal_ne_top
    have heq₁ : ∫ τ in D₁, g τ = ∫ τ in D₁, ‖deriv y (φ h τ) - deriv y τ‖ ^ p := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans (hD_sub h))
        (hφ_deriv h), ae_restrict_mem hD₁_meas] with τ h1 hτ
      have hw1 : deriv (φ h) τ = 1 :=
        h1.trans (reparamSpeed_of_not_mem _ (fun hs ↦ hτ.2 (Or.inl hs)) (fun hσ ↦ hτ.2 (Or.inr hσ)))
      dsimp [g]; rw [hw1, inv_one, one_smul, mul_one, norm_sub_rev]
    exact heq₁.trans_le (setIntegral_mono_set hdiff_int
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall (sdiff_subset.trans (hD_info h).2.2.2.1.symm.subset)))
  have hb₂ : ∫ τ in D₂, g τ ≤ (2 : ℝ) ^ p * (((μ⁻¹) ^ p * μ) * (∫ τ in Sig h, ‖deriv y τ‖ ^ p) +
      ∫ s in φ h '' D₂, ‖deriv y s‖ ^ p) := by
    have hpt_ae : ∀ᵐ τ ∂volume.restrict D₂, g τ ≤ (2 : ℝ) ^ p *
        (((μ⁻¹) ^ p * μ) * ‖deriv y τ‖ ^ p + ‖deriv y (φ h τ)‖ ^ p * deriv (φ h) τ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans (hD_sub h))
        (hφ_deriv h), ae_restrict_mem hD₂_meas] with τ h1 hτ
      have hwμ : deriv (φ h) τ = μ :=
        h1.trans (reparamSpeed_of_mem_right _
          (Disjoint.notMem_of_mem_right (hSig_disj h) hτ.2) hτ.2)
      refine (mul_le_mul_of_nonneg_right
        (rpow_norm_sub_le_two ((deriv (φ h) τ)⁻¹ • deriv y τ) (deriv y (φ h τ)) hp_pos.le)
        (hwμ ▸ hμ_pos.le)).trans_eq ?_
      rw [hwμ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_pos),
        Real.mul_rpow (inv_nonneg.mpr hμ_pos.le) (norm_nonneg _)]; ring
    have hle := integral_mono_ae (hg_int.mono_set inter_subset_left)
      ((((hy_rpow_int.mono_set (inter_subset_right.trans (hSig_sub h))).const_mul
        ((μ⁻¹) ^ p * μ)).add (hcomp_int_D.mono_set inter_subset_left)).const_mul ((2 : ℝ) ^ p))
      hpt_ae
    simp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add
      ((hy_rpow_int.mono_set (inter_subset_right.trans (hSig_sub h))).const_mul _)
      (hcomp_int_D.mono_set inter_subset_left), integral_const_mul] at hle
    have himg_eq : ∫ τ in D₂, ‖deriv y (φ h τ)‖ ^ p * deriv (φ h) τ =
        ∫ s in φ h '' D₂, ‖deriv y s‖ ^ p := by
      rw [setIntegral_image_eq_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)
        (inter_subset_left.trans (hD_sub h))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])
    have hsub_Sig : ∫ τ in D₂, ‖deriv y τ‖ ^ p ≤ ∫ τ in Sig h, ‖deriv y τ‖ ^ p :=
      setIntegral_mono_set (hy_rpow_int.mono_set (hSig_sub h))
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall inter_subset_right)
    rw [himg_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hsub_Sig (by positivity)) le_rfl) (by positivity))
  have hb₃ : ∫ τ in D₃, g τ ≤
      (2 : ℝ) ^ p * ((∫ τ in S h, ‖deriv y τ‖ ^ p) + ∫ s in φ h '' D₃, ‖deriv y s‖ ^ p) := by
    have hpt_ae : ∀ᵐ τ ∂volume.restrict D₃, g τ ≤
        (2 : ℝ) ^ p * (‖deriv y τ‖ ^ p + ‖deriv y (φ h τ)‖ ^ p * deriv (φ h) τ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans (hD_sub h))
        ((hφ_deriv h).and hu_ae), ae_restrict_mem hD₃_meas] with τ ⟨h1, h2⟩ hτ
      have ha_gt : ν h < ‖deriv y τ‖ := h2.symm ▸ hτ.2.2
      have ha_pos : 0 < ‖deriv y τ‖ := (hν_pos h).trans ha_gt
      have hwS : deriv (φ h) τ = ‖deriv y τ‖ / ν h := by
        rw [h1, h2, reparamSpeed_of_mem_left _ hτ.2]
      have htri := rpow_norm_sub_le_two ((deriv (φ h) τ)⁻¹ • deriv y τ) (deriv y (φ h τ)) hp_pos.le
      have hmul := mul_le_mul_of_nonneg_right htri (hwS ▸ (div_pos ha_pos (hν_pos h)).le)
      rw [mul_assoc, add_mul] at hmul
      have hterm_norm : ‖(deriv (φ h) τ)⁻¹ • deriv y τ‖ ^ p * deriv (φ h) τ ≤ ‖deriv y τ‖ ^ p := by
        have hnorm_smul : ‖(deriv (φ h) τ)⁻¹ • deriv y τ‖ = ν h := by
          rw [hwS, inv_div, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hν_pos h) ha_pos),
            div_mul_cancel₀ _ ha_pos.ne']
        rw [hnorm_smul, hwS]
        have hrp := Real.rpow_le_rpow (hν_pos h).le ha_gt.le (sub_nonneg.mpr hp)
        calc
          (ν h) ^ p * (‖deriv y τ‖ / ν h)
            = ((ν h) ^ (p - 1) * (ν h) ^ (1 : ℝ)) * (‖deriv y τ‖ / ν h) := by
                rw [← Real.rpow_add (hν_pos h), sub_add_cancel]
          _ = (ν h) ^ (p - 1) * ‖deriv y τ‖ := by rw [Real.rpow_one]; field_simp [(hν_pos h).ne']
          _ ≤ ‖deriv y τ‖ ^ (p - 1) * ‖deriv y τ‖ := mul_le_mul_of_nonneg_right hrp ha_pos.le
          _ = ‖deriv y τ‖ ^ (p - 1) * ‖deriv y τ‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖deriv y τ‖ ^ p := by rw [← Real.rpow_add ha_pos, sub_add_cancel]
      exact hmul.trans (mul_le_mul_of_nonneg_left (add_le_add hterm_norm le_rfl) (by positivity))
    have hle := integral_mono_ae (hg_int.mono_set inter_subset_left)
      (((hy_rpow_int.mono_set (inter_subset_left.trans (hD_sub h))).add
        (hcomp_int_D.mono_set inter_subset_left)).const_mul ((2 : ℝ) ^ p)) hpt_ae
    simp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add (hy_rpow_int.mono_set (inter_subset_left.trans (hD_sub h)))
      (hcomp_int_D.mono_set inter_subset_left)] at hle
    have himg_eq : ∫ τ in D₃, ‖deriv y (φ h τ)‖ ^ p * deriv (φ h) τ =
        ∫ s in φ h '' D₃, ‖deriv y s‖ ^ p := by
      rw [setIntegral_image_eq_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)
        (inter_subset_left.trans (hD_sub h))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])
    have hsub_S : ∫ τ in D₃, ‖deriv y τ‖ ^ p ≤ ∫ τ in S h, ‖deriv y τ‖ ^ p :=
      setIntegral_mono_set (hy_rpow_int.mono_set fun _ hτ ↦ hτ.1)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall inter_subset_right)
    rw [himg_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add hsub_S le_rfl) (by positivity))
  change ∫ τ in D h, g τ ≤ U h
  rw [hsplit]; dsimp [U, D₂, D₃] at hb₂ hb₃ ⊢; linarith

private lemma reparam_psi_diff_tendsto_zero {t T MΨ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℝ → ℝ}
    (htT : t ≤ T) (hΨ_meas : Measurable Ψ) (hy_cont : ContinuousOn y (Icc t T))
    (hΛ_int : IntegrableOn (fun τ ↦ (Λ (τ, y τ, deriv y τ)).toReal) (Icc t T) volume)
    (hMΨ_nn : 0 ≤ MΨ) (hBΨ : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T)
    (hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ)
    (hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T))
    (hφ_unif : TendstoUniformlyOn φ id atTop (Icc t T)) :
    let D : ℕ → Set ℝ := fun h ↦ Icc (reparamInvOn (φ h) t T t) (reparamInvOn (φ h) t T T)
    let G : ℕ → ℝ → ℝ := fun h τ ↦ (D h).indicator
      (fun τ ↦ (Λ (τ, y τ, deriv y τ)).toReal * |(Ψ (φ h τ, y τ)).toReal - (Ψ (τ, y τ)).toReal|) τ
    Tendsto (fun h ↦ ∫ τ in Icc t T, G h τ) atTop (𝓝 0) := by
  intro D G
  have hD_info := fun h ↦ preimage_Icc_eq_Icc_reparamInvOn htT htT (hφ_ac h) (hφ_pos h) (hφ_surj h)
  have hy_aem : AEMeasurable (fun τ ↦ y τ) (volume.restrict (Icc t T)) :=
    (hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hG_bound : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T),
      ‖G h τ‖ ≤ (2 * MΨ) * (Λ (τ, y τ, deriv y τ)).toReal := by
    intro h; filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
    by_cases hτD : τ ∈ D h
    · rw [Set.indicator_of_mem hτD]
      have h1 : |(Ψ (φ h τ, y τ)).toReal| ≤ MΨ := (abs_of_nonneg ENNReal.toReal_nonneg).symm ▸
        ENNReal.toReal_le_of_le_ofReal hMΨ_nn
          (hBΨ (φ h τ) ((hD_info h).2.2.2.2.1.mapsTo hτD) (y τ) ⟨τ, hτ, rfl⟩)
      have h2 : |(Ψ (τ, y τ)).toReal| ≤ MΨ := (abs_of_nonneg ENNReal.toReal_nonneg).symm ▸
        ENNReal.toReal_le_of_le_ofReal hMΨ_nn (hBΨ τ hτ (y τ) ⟨τ, hτ, rfl⟩)
      have hd : |(Ψ (φ h τ, y τ)).toReal - (Ψ (τ, y τ)).toReal| ≤ 2 * MΨ := by
        linarith [abs_sub (Ψ (φ h τ, y τ)).toReal (Ψ (τ, y τ)).toReal]
      exact (mul_le_mul_of_nonneg_left hd ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    · rw [Set.indicator_of_notMem hτD]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hG_aem : ∀ h, AEStronglyMeasurable (G h) (volume.restrict (Icc t T)) := fun h ↦ by
    have hφ_aem : AEMeasurable (fun τ ↦ φ h τ) (volume.restrict (Icc t T)) :=
      ((uIcc_of_le htT ▸ (hφ_ac h).continuousOn).aestronglyMeasurable
        measurableSet_Icc).aemeasurable
    have hΨφ :=
      (hΨ_meas.comp_aemeasurable (hφ_aem.prodMk hy_aem)).ennreal_toReal.aestronglyMeasurable
    have hΨτ := (hΨ_meas.comp_aemeasurable
      (aemeasurable_id.prodMk hy_aem)).ennreal_toReal.aestronglyMeasurable
    exact (hΛ_int.aestronglyMeasurable.mul (hΨφ.sub hΨτ).norm).indicator measurableSet_Icc
  have hlim : Tendsto (fun h ↦ ∫ τ in Icc t T, G h τ) atTop (𝓝 (∫ _ in Icc t T, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun τ ↦ (2 * MΨ) * (Λ (τ, y τ, deriv y τ)).toReal) hG_aem (hΛ_int.const_mul (2 * MΨ))
      hG_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hfin_τ : Ψ (τ, y τ) ≠ ⊤ :=
      ((hBΨ τ hτ (y τ) ⟨τ, hτ, rfl⟩).trans_lt ENNReal.ofReal_lt_top).ne
    have hcont_at : ContinuousWithinAt (fun s ↦ (Ψ (s, y τ)).toReal) (Icc t T) τ :=
      (ENNReal.continuousAt_toReal hfin_τ).comp_continuousWithinAt
        (f := fun s ↦ Ψ (s, y τ)) (hCΨ (y τ) ⟨τ, hτ, rfl⟩ τ hτ)
    rw [Metric.tendsto_atTop]; intro r hr
    by_cases hL0 : (Λ (τ, y τ, deriv y τ)).toReal = 0
    · refine ⟨0, fun h _ ↦ ?_⟩
      have hG0 : G h τ = 0 := by dsimp [G]; by_cases hτD : τ ∈ D h <;> simp [hτD, hL0]
      simpa [hG0] using hr
    · have hL_pos : 0 < (Λ (τ, y τ, deriv y τ)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL0)
      obtain ⟨δc, hδc_pos, hδc_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_at
        (r / (2 * (Λ (τ, y τ, deriv y τ)).toReal)) (div_pos hr (by positivity))
      obtain ⟨N₀, hN₀⟩ :=
        (Metric.tendstoUniformlyOn_iff.mp hφ_unif δc hδc_pos).exists_forall_of_atTop
      refine ⟨N₀, fun h hh ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      change (D h).indicator _ τ < r
      by_cases hτD : τ ∈ D h
      · rw [Set.indicator_of_mem hτD]
        have hd_Ψ := hδc_ball ((hD_info h).2.2.2.2.1.mapsTo hτD)
          (by simpa [dist_comm] using hN₀ h hh τ hτ)
        rw [Real.dist_eq] at hd_Ψ
        have hmul_lt := mul_lt_mul_of_pos_left hd_Ψ hL_pos
        have hr_half : (Λ (τ, y τ, deriv y τ)).toReal *
            (r / (2 * (Λ (τ, y τ, deriv y τ)).toReal)) = r / 2 := by field_simp [hL_pos.ne']
        linarith
      · rw [Set.indicator_of_notMem hτD]; exact hr
  simpa using hlim

private lemma condS_shift_le_dev_mul {p t T K κ β εStar dev : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {γ : ℝ → ℝ} {τ s₂ : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    (hS_pt : ∀ s₁ ∈ Icc (τ - εStar) (τ + εStar) ∩ Icc t T,
      ∀ s₂' ∈ Icc (τ - εStar) (τ + εStar) ∩ Icc t T,
      ∀ z' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ v' : EuclideanSpace ℝ (Fin n), Λ (τ, z', v') < ⊤ →
        |(Λ (s₂', z', v')).toReal - (Λ (s₁, z', v')).toReal| ≤
          (κ * (Λ (τ, z', v')).toReal + β * ‖v'‖ ^ p + γ τ) * |s₂' - s₁|)
    (hτI : τ ∈ Icc t T) (hs₂I : s₂ ∈ Icc t T) (hεStar : 0 < εStar)
    (hdev_le : dev ≤ εStar) (hs₂_dev : |s₂ - τ| ≤ dev)
    (hzK : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K) (hv_fin : Λ (τ, z, v) < ⊤)
    {err : ℝ} (herr_nn : 0 ≤ err)
    (herr_ge : κ * (Λ (τ, z, v)).toReal + β * ‖v‖ ^ p + γ τ ≤ err) :
    (Λ (s₂, z, v)).toReal ≤ (Λ (τ, z, v)).toReal + dev * err := by
  have hshift := (abs_le.mp (hS_pt τ ⟨⟨by linarith, by linarith⟩, hτI⟩ s₂
    ⟨⟨by linarith [(abs_le.mp (hs₂_dev.trans hdev_le)).1],
      by linarith [(abs_le.mp (hs₂_dev.trans hdev_le)).2]⟩, hs₂I⟩ z hzK v hv_fin)).2
  have h1 := mul_le_mul_of_nonneg_right herr_ge (abs_nonneg (s₂ - τ))
  have h2 := mul_le_mul_of_nonneg_left hs₂_dev herr_nn
  linarith [mul_comm err dev]

private lemma reparam_pointwise_energy_le_of_mul_bounds
    {p t T μ ν₀ M_high C_low lam₁ M MΨ K κ β εStar ν τ s₂ wτ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)} {γ : ℝ → ℝ} {S Sig : Set ℝ}
    (hp : 1 ≤ p)
    (htime_inv : ∀ s₁ ∈ Icc t T, ∀ s₂' ∈ Icc t T,
      ∀ z v : EuclideanSpace ℝ (Fin n), Λ (s₁, z, v) < ⊤ ↔ Λ (s₂', z, v) < ⊤)
    (hstar : HasStarShapedVelDom t T Λ)
    (hMΨ_nn : 0 ≤ MΨ) (hBΨ : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hν₀ : 0 < ν₀) (hM_high_nn : 0 ≤ M_high) (hC_low_nn : 0 ≤ C_low)
    (hlam₁ : 0 < lam₁) (hν_ge : max ν₀ lam₁ ≤ ν)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) (hM_nn : 0 ≤ M)
    (hSig_empty_if : μ = 1 → Sig = ∅)
    (hinv_fin : τ ∈ Sig → Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤)
    (hinv_le : τ ∈ Sig → (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M)
    (hdy_le : τ ∈ Sig → ‖deriv y τ‖ ≤ lam₁)
    (hhigh : ∀ v : EuclideanSpace ℝ (Fin n), ν₀ ≤ ν → ν < ‖v‖ → Λ (s₂, y τ, v) < ⊤ →
      (Λ (s₂, y τ, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν) ≤
        (Λ (s₂, y τ, v)).toReal + M_high * (‖v‖ / ν - 1))
    (hlow : τ ∈ Sig → μ < 1 → Λ (τ, y τ, deriv y τ) < ⊤ →
      Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤ →
      μ * (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ (Λ (τ, y τ, deriv y τ)).toReal + C_low * (1 - μ))
    (hκ_nn : 0 ≤ κ) (hβ_nn : 0 ≤ β) (hεStar : 0 < εStar)
    (hS_pt : ∀ s₁ ∈ Icc (τ - εStar) (τ + εStar) ∩ Icc t T,
      ∀ s₂' ∈ Icc (τ - εStar) (τ + εStar) ∩ Icc t T,
      ∀ z' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ v' : EuclideanSpace ℝ (Fin n), Λ (τ, z', v') < ⊤ →
        |(Λ (s₂', z', v')).toReal - (Λ (s₁, z', v')).toReal| ≤
          (κ * (Λ (τ, z', v')).toReal + β * ‖v'‖ ^ p + γ τ) * |s₂' - s₁|)
    (hτI : τ ∈ Icc t T) (hs₂I : s₂ ∈ Icc t T)
    (hyK : y τ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K)
    (hΛ_fin : Λ (τ, y τ, deriv y τ) < ⊤) (hu_eq : deriv y τ = u_mk τ)
    (hw_eq : wτ = reparamSpeed u_mk S Sig μ ν τ) (hS_gt : τ ∈ S → ν < ‖u_mk τ‖)
    {dev : ℝ} (hdev_le : dev ≤ εStar) (hs₂_dev : |s₂ - τ| ≤ dev) :
    let err₁ := κ * (Λ (τ, y τ, deriv y τ)).toReal + β * ‖deriv y τ‖ ^ p + |γ τ|
    let err₂ := κ * M + β * (μ⁻¹ * lam₁) ^ p + |γ τ|
    let extra := MΨ * (dev * err₁ +
      Sig.indicator (fun _ ↦ C_low * (1 - μ) + dev * err₂) τ +
      S.indicator (fun u ↦ M_high * (‖u_mk u‖ / ν - 1)) τ)
    let g_diff := (Λ (τ, y τ, deriv y τ)).toReal * |(Ψ (s₂, y τ)).toReal - (Ψ (τ, y τ)).toReal|
    Λ (s₂, y τ, wτ⁻¹ • deriv y τ) * Ψ (s₂, y τ) * ENNReal.ofReal wτ ≤
      ENNReal.ofReal ((Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal + g_diff + extra) := by
  intro err₁ err₂ extra g_diff
  have hy_img : y τ ∈ y '' Icc t T := ⟨τ, hτI, rfl⟩
  have hΨφ_le : (Ψ (s₂, y τ)).toReal ≤ MΨ :=
    ENNReal.toReal_le_of_le_ofReal hMΨ_nn (hBΨ s₂ hs₂I (y τ) hy_img)
  have hΨφ_fin : Ψ (s₂, y τ) < ⊤ := (hBΨ s₂ hs₂I (y τ) hy_img).trans_lt ENNReal.ofReal_lt_top
  have hbase_shift : (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (s₂, y τ)).toReal ≤
      (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal + g_diff := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [le_abs_self ((Ψ (s₂, y τ)).toReal - (Ψ (τ, y τ)).toReal)] :
        (Ψ (s₂, y τ)).toReal ≤ (Ψ (τ, y τ)).toReal + |(Ψ (s₂, y τ)).toReal - (Ψ (τ, y τ)).toReal|)
      (ENNReal.toReal_nonneg (a := Λ (τ, y τ, deriv y τ)))
    dsimp [g_diff]; linarith
  have herr₁_nn : 0 ≤ err₁ := by dsimp [err₁]; positivity
  have herr₂_nn : 0 ≤ err₂ := by dsimp [err₂]; have := hlam₁.le; positivity
  have hdev_nn : 0 ≤ dev := (abs_nonneg _).trans hs₂_dev
  have hν_pos : 0 < ν := (hν₀.trans_le (le_max_left _ _)).trans_le hν_ge
  have herr₁_ge : κ * (Λ (τ, y τ, deriv y τ)).toReal + β * ‖deriv y τ‖ ^ p + γ τ ≤ err₁ := by
    dsimp [err₁]; linarith [le_abs_self (γ τ)]
  have hΛ_φ_fin : Λ (s₂, y τ, deriv y τ) < ⊤ := (htime_inv τ hτI s₂ hs₂I _ _).mp hΛ_fin
  have hSig_nn : 0 ≤ Sig.indicator (fun _ ↦ C_low * (1 - μ) + dev * err₂) τ :=
    Set.indicator_nonneg (fun _ _ ↦ add_nonneg (mul_nonneg hC_low_nn
      (sub_nonneg.mpr hμ_le)) (mul_nonneg hdev_nn herr₂_nn)) _
  have hmain : Λ (s₂, y τ, wτ⁻¹ • deriv y τ) < ⊤ ∧
      (Λ (s₂, y τ, wτ⁻¹ • deriv y τ)).toReal * wτ * (Ψ (s₂, y τ)).toReal ≤
        (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal + g_diff + extra := by
    by_cases hτS : τ ∈ S
    · have ha_gt : ν < ‖deriv y τ‖ := hu_eq ▸ hS_gt hτS
      have ha_pos : 0 < ‖deriv y τ‖ := hν_pos.trans ha_gt
      have hw_val : wτ = ‖deriv y τ‖ / ν := by rw [hw_eq, reparamSpeed_of_mem_left _ hτS, hu_eq]
      have hfin_w : Λ (s₂, y τ, wτ⁻¹ • deriv y τ) < ⊤ := by
        rw [hw_val, inv_div]
        exact hasStarShapedVelDom_iff.mp hstar s₂ hs₂I (y τ) (deriv y τ) (ν / ‖deriv y τ‖)
          hΛ_φ_fin (div_pos hν_pos ha_pos) ((div_le_one ha_pos).mpr ha_gt.le)
      have hhigh_pt := hhigh (deriv y τ) ((le_max_left _ _).trans hν_ge) ha_gt hΛ_φ_fin
      rw [← inv_div ‖deriv y τ‖ ν, ← hw_val] at hhigh_pt
      have hshift := condS_shift_le_dev_mul hS_pt hτI hs₂I hεStar hdev_le hs₂_dev hyK hΛ_fin
        herr₁_nn herr₁_ge
      have hcomb : (Λ (s₂, y τ, wτ⁻¹ • deriv y τ)).toReal * wτ ≤
          (Λ (τ, y τ, deriv y τ)).toReal + (dev * err₁ + M_high * (‖u_mk τ‖ / ν - 1)) := by
        rw [← hu_eq, ← hw_val]; linarith
      have hex_nn : 0 ≤ dev * err₁ + M_high * (‖u_mk τ‖ / ν - 1) := by
        have := sub_nonneg.mpr ((one_lt_div hν_pos).mpr (hS_gt hτS)).le
        exact add_nonneg (mul_nonneg hdev_nn herr₁_nn) (mul_nonneg hM_high_nn this)
      have hex_le_extra : (dev * err₁ + M_high * (‖u_mk τ‖ / ν - 1)) * (Ψ (s₂, y τ)).toReal ≤
          extra :=
        ((mul_le_mul_of_nonneg_left hΨφ_le hex_nn).trans_eq (mul_comm _ _)).trans
          (mul_le_mul_of_nonneg_left (by rw [Set.indicator_of_mem hτS]; linarith) hMΨ_nn)
      have hmul := mul_le_mul_of_nonneg_right hcomb (ENNReal.toReal_nonneg (a := Ψ (s₂, y τ)))
      exact ⟨hfin_w, by linarith⟩
    · by_cases hτSig : τ ∈ Sig
      · have hμ_lt : μ < 1 := lt_of_le_of_ne hμ_le fun h1 ↦ by
          rw [hSig_empty_if h1] at hτSig; exact hτSig
        have hw_val : wτ = μ := hw_eq ▸ reparamSpeed_of_mem_right _ hτS hτSig
        have hfin_inv_τ : Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤ := hinv_fin hτSig
        have hfin_inv_φ := (htime_inv τ hτI s₂ hs₂I _ _).mp hfin_inv_τ
        have herr₂_ge : κ * (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal +
            β * ‖μ⁻¹ • deriv y τ‖ ^ p + γ τ ≤ err₂ := by
          have hnorm_inv : ‖μ⁻¹ • deriv y τ‖ ≤ μ⁻¹ * lam₁ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_pos)]
            exact mul_le_mul_of_nonneg_left (hdy_le hτSig) (inv_nonneg.mpr hμ_pos.le)
          have hrp := Real.rpow_le_rpow (norm_nonneg _) hnorm_inv (zero_le_one.trans hp)
          dsimp [err₂]; linarith [mul_le_mul_of_nonneg_left (hinv_le hτSig) hκ_nn,
            mul_le_mul_of_nonneg_left hrp hβ_nn, le_abs_self (γ τ)]
        have hshift_inv := condS_shift_le_dev_mul hS_pt hτI hs₂I hεStar hdev_le hs₂_dev hyK
          hfin_inv_τ herr₂_nn herr₂_ge
        have hmul_low := hlow hτSig hμ_lt hΛ_fin hfin_inv_τ
        have hcomb : (Λ (s₂, y τ, wτ⁻¹ • deriv y τ)).toReal * wτ ≤
            (Λ (τ, y τ, deriv y τ)).toReal + (C_low * (1 - μ) + dev * err₂) := by
          rw [hw_val]
          have h1 := mul_le_mul_of_nonneg_right hshift_inv hμ_pos.le
          have h2 : μ * (dev * err₂) ≤ dev * err₂ :=
            mul_le_of_le_one_left (mul_nonneg hdev_nn herr₂_nn) hμ_le
          linarith [mul_comm (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal μ]
        have hex_nn : 0 ≤ C_low * (1 - μ) + dev * err₂ :=
          add_nonneg (mul_nonneg hC_low_nn (sub_nonneg.mpr hμ_le))
            (mul_nonneg hdev_nn herr₂_nn)
        have hex_le_extra : (C_low * (1 - μ) + dev * err₂) * (Ψ (s₂, y τ)).toReal ≤ extra :=
          ((mul_le_mul_of_nonneg_left hΨφ_le hex_nn).trans_eq (mul_comm _ _)).trans
            (mul_le_mul_of_nonneg_left (by
              rw [Set.indicator_of_mem hτSig, Set.indicator_of_notMem hτS]
              linarith [mul_nonneg hdev_nn herr₁_nn]) hMΨ_nn)
        have hmul := mul_le_mul_of_nonneg_right hcomb (ENNReal.toReal_nonneg (a := Ψ (s₂, y τ)))
        exact ⟨hw_val ▸ hfin_inv_φ, by linarith⟩
      · have hw_val : wτ = 1 := hw_eq ▸ reparamSpeed_of_not_mem _ hτS hτSig
        have hfin_w : Λ (s₂, y τ, wτ⁻¹ • deriv y τ) < ⊤ := by simpa [hw_val] using hΛ_φ_fin
        have hshift := condS_shift_le_dev_mul hS_pt hτI hs₂I hεStar hdev_le hs₂_dev hyK hΛ_fin
          herr₁_nn herr₁_ge
        have hcomb : (Λ (s₂, y τ, wτ⁻¹ • deriv y τ)).toReal * wτ ≤
            (Λ (τ, y τ, deriv y τ)).toReal + dev * err₁ := by simpa [hw_val] using hshift
        have hex_nn : 0 ≤ dev * err₁ := mul_nonneg hdev_nn herr₁_nn
        have hex_le_extra : (dev * err₁) * (Ψ (s₂, y τ)).toReal ≤ extra :=
          ((mul_le_mul_of_nonneg_left hΨφ_le hex_nn).trans_eq (mul_comm _ _)).trans
            (mul_le_mul_of_nonneg_left (by
              rw [Set.indicator_of_notMem hτS, Set.indicator_of_notMem hτSig]
              linarith [mul_nonneg hdev_nn herr₁_nn]) hMΨ_nn)
        have hmul := mul_le_mul_of_nonneg_right hcomb (ENNReal.toReal_nonneg (a := Ψ (s₂, y τ)))
        exact ⟨hfin_w, by linarith⟩
  calc
    Λ (s₂, y τ, wτ⁻¹ • deriv y τ) * Ψ (s₂, y τ) * ENNReal.ofReal wτ
      = ENNReal.ofReal (Λ (s₂, y τ, wτ⁻¹ • deriv y τ)).toReal *
          ENNReal.ofReal (Ψ (s₂, y τ)).toReal * ENNReal.ofReal wτ := by
        rw [ENNReal.ofReal_toReal hmain.1.ne, ENNReal.ofReal_toReal hΨφ_fin.ne]
    _ = ENNReal.ofReal ((Λ (s₂, y τ, wτ⁻¹ • deriv y τ)).toReal * wτ * (Ψ (s₂, y τ)).toReal) := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal + g_diff + extra) :=
        ENNReal.ofReal_le_ofReal hmain.2

/-- Generalized asymptotic energy upper bound `limsup F(y ∘ reparamInvOn (φ h) t T) ≤ F(y)`
assuming Condition (S), star-shaped velocity effective domain, and abstract high- and low-speed
multiplicative perspective estimates `M_high` and `C_low`. -/
theorem factoredEnergy_reparam_bound_of_mul_bounds
    {p t T μ lam₁ ν₀ M_high C_low M : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℕ → ℝ} {Sig : ℕ → Set ℝ} {φ : ℕ → ℝ → ℝ}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hstar : HasStarShapedVelDom t T Λ)
    (hyW : MemW1pInterval p t T y) (hu_sm : StronglyMeasurable u_mk)
    (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hν₀ : 0 < ν₀) (hM_high_nn : 0 ≤ M_high) (hC_low_nn : 0 ≤ C_low)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) (hM_nn : 0 ≤ M) (hlam₁ : 0 < lam₁)
    (hν_ge_lam : ∀ h, lam₁ ≤ ν h) (hν_tendsto : Tendsto ν atTop atTop)
    (hSig_meas : ∀ h, MeasurableSet (Sig h)) (hSig_sub : ∀ h, Sig h ⊆ Icc t T)
    (hSig_disj : ∀ h, Disjoint {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h))
    (hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h)
    (hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0))
    (hSig_empty_if : μ = 1 → ∀ h, Sig h = ∅)
    (hSig_inv_fin : ∀ h, ∀ τ ∈ Sig h, Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤)
    (hSig_inv_le : ∀ h, ∀ τ ∈ Sig h, (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M)
    (hSig_dy_le : ∀ h, ∀ τ ∈ Sig h, ‖deriv y τ‖ ≤ lam₁)
    (hHigh_ae : ∀ᵐ s₂ ∂volume.restrict (Icc t T),
      ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n), ∀ νh : ℝ,
        ν₀ ≤ νh → νh < ‖v‖ → Λ (s₂, z, v) < ⊤ →
        (Λ (s₂, z, (νh / ‖v‖) • v)).toReal * (‖v‖ / νh) ≤
          (Λ (s₂, z, v)).toReal + M_high * (‖v‖ / νh - 1))
    (hLow_ae : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T),
      τ ∈ Sig h → μ < 1 → Λ (τ, y τ, deriv y τ) < ⊤ →
      Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤ →
      μ * (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ (Λ (τ, y τ, deriv y τ)).toReal + C_low * (1 - μ))
    (hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T)
    (hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)]
      reparamSpeed u_mk {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h) μ (ν h))
    (hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T))
    (hφ_dev : ∀ h, ∀ τ ∈ Icc t T, |φ h τ - τ| ≤
      ∫ u in Icc t T,
        |reparamSpeed u_mk {s ∈ Icc t T | ν h < ‖u_mk s‖} (Sig h) μ (ν h) u - 1|) :
    Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (y ∘ reparamInvOn (φ h) t T)) atTop ≤
      factoredEnergy t T Λ Ψ y := by
  obtain ⟨hΛ_meas, hΨ_meas, htime_inv⟩ := isFactoredLagrangianOn_iff.mp hBasic
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ
  have hy_cont := hyW.continuousOn htT
  obtain ⟨hy_ac, hy_lp⟩ := memW1pInterval_iff.mp hyW
  have hy_int := hyW.integrableOn_deriv hp htT
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hK_nn : 0 ≤ K := (norm_nonneg (y t)).trans (hK t (left_mem_Icc.mpr htT))
  obtain ⟨κ, hκ_nn, β, hβ_nn, γ, hγ_int, εStar, hεStar, hS_ae⟩ :=
    (hasConditionSOn_iff.mp hS) K hK_nn
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hy_rpow_int : IntegrableOn (fun s ↦ ‖deriv y s‖ ^ p) (Icc t T) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp_pos.le] using
      hy_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hhy_aem : AEMeasurable (fun τ ↦ y τ) (volume.restrict (Icc t T)) :=
    (hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hΛy_aem : AEMeasurable (fun τ ↦ Λ (τ, y τ, deriv y τ)) (volume.restrict (Icc t T)) :=
    hΛ_meas.comp_aemeasurable
      (aemeasurable_id.prodMk (hhy_aem.prodMk hy_int.aestronglyMeasurable.aemeasurable))
  have hΛ_ae_fin : ∀ᵐ τ ∂volume.restrict (Icc t T), Λ (τ, y τ, deriv y τ) < ⊤ :=
    ae_lt_top' hΛy_aem hΛ_int.ne
  have hΛ_real_int : IntegrableOn (fun τ ↦ (Λ (τ, y τ, deriv y τ)).toReal) (Icc t T) volume :=
    integrable_toReal_of_lintegral_ne_top hΛy_aem hΛ_int.ne
  have hΨ_aem : AEStronglyMeasurable (fun τ ↦ (Ψ (τ, y τ)).toReal) (volume.restrict (Icc t T)) :=
    (hΨ_meas.comp_aemeasurable (aemeasurable_id.prodMk hhy_aem)).ennreal_toReal.aestronglyMeasurable
  have hΨ_bdd_ae : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖(Ψ (τ, y τ)).toReal‖ ≤ MΨ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hMΨ_nn (hBΨ' τ hτ (y τ) ⟨τ, hτ, rfl⟩)
  have hbase_int : IntegrableOn (fun τ ↦ (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal)
      (Icc t T) volume :=
    IntegrableOn.congr_fun (hΛ_real_int.bdd_mul hΨ_aem hΨ_bdd_ae)
      (fun τ _ ↦ mul_comm _ _) measurableSet_Icc
  have hFy_eq : factoredEnergy t T Λ Ψ y =
      ENNReal.ofReal (∫ τ in Icc t T, (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal hbase_int
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), factoredEnergy_apply]
    refine lintegral_congr_ae ?_
    filter_upwards [hΛ_ae_fin, ae_restrict_mem measurableSet_Icc] with τ hfin hτ
    have hΨ_fin := (hBΨ' τ hτ (y τ) ⟨τ, hτ, rfl⟩).trans_lt ENNReal.ofReal_lt_top
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne,
      ENNReal.ofReal_toReal hΨ_fin.ne]
  let S : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
  let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (S h) (Sig h) μ (ν h)
  let dev : ℕ → ℝ := fun h ↦ ∫ u in Icc t T, |w h u - 1|
  have hν_pos : ∀ h, 0 < ν h := fun h ↦ hlam₁.trans_le (hν_ge_lam h)
  have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_le (hν_pos h)
    (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
  obtain ⟨hφ_ge, hφ_pos, hy_speed, hinv_zero, hSig_real_zero, hdev_zero, hφ_unif⟩ :=
    reparam_ae_deriv_and_dev_tendsto htT hy_int hu_sm hu_ae hμ_pos hμ_le hν_pos hν_tendsto
      hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol hφ_deriv hφ_dev
  let D : ℕ → Set ℝ := fun h ↦ Icc (reparamInvOn (φ h) t T t) (reparamInvOn (φ h) t T T)
  let G : ℕ → ℝ → ℝ := fun h τ ↦ (D h).indicator
    (fun τ ↦ (Λ (τ, y τ, deriv y τ)).toReal * |(Ψ (φ h τ, y τ)).toReal - (Ψ (τ, y τ)).toReal|) τ
  have hG_zero := reparam_psi_diff_tendsto_zero htT hΨ_meas hy_cont hΛ_real_int hMΨ_nn hBΨ' hCΨ
    hφ_ac hφ_pos hφ_surj hφ_unif
  let err₁ : ℝ → ℝ := fun τ ↦ κ * (Λ (τ, y τ, deriv y τ)).toReal + β * ‖deriv y τ‖ ^ p + |γ τ|
  let err₂ : ℝ → ℝ := fun τ ↦ κ * M + β * (μ⁻¹ * lam₁) ^ p + |γ τ|
  have herr₁_int : IntegrableOn err₁ (Icc t T) volume :=
    ((hΛ_real_int.const_mul κ).add (hy_rpow_int.const_mul β)).add hγ_int.norm
  have herr₂_int : IntegrableOn err₂ (Icc t T) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hγ_int.norm
  let rest : ℕ → ℝ := fun h ↦
    (∫ τ in Icc t T, G h τ) + MΨ * (dev h * (∫ τ in Icc t T, err₁ τ) +
      (C_low * (1 - μ) * (volume (Sig h)).toReal + dev h * (∫ τ in Icc t T, err₂ τ)) +
      M_high * ((∫ τ in Icc t T, ‖deriv y τ‖) / ν h))
  have hrest_zero : Tendsto rest atTop (𝓝 0) := by
    have hsum := (((hdev_zero.mul_const (∫ τ in Icc t T, err₁ τ)).add
      ((hSig_real_zero.const_mul (C_low * (1 - μ))).add
        (hdev_zero.mul_const (∫ τ in Icc t T, err₂ τ)))).add
      (hinv_zero.const_mul M_high)).const_mul MΨ
    have hcomb := (hG_zero : Tendsto (fun h ↦ ∫ τ in Icc t T, G h τ) atTop (𝓝 0)).add hsum
    simpa only [add_zero, mul_zero, zero_mul] using hcomb
  have hev_bound : ∀ᶠ h in atTop,
      factoredEnergy t T Λ Ψ (y ∘ reparamInvOn (φ h) t T) ≤
        ENNReal.ofReal ((∫ τ in Icc t T,
          (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) + rest h) := by
    filter_upwards [hν_tendsto.eventually_ge_atTop (max ν₀ lam₁),
      hdev_zero.eventually (gt_mem_nhds hεStar)] with h hν_ge hdev_lt
    have hdev_le : dev h ≤ εStar := hdev_lt.le
    have hD_info := preimage_Icc_eq_Icc_reparamInvOn htT htT (hφ_ac h) (hφ_pos h) (hφ_surj h)
    have hD_sub : D h ⊆ Icc t T := Icc_subset_Icc hD_info.1.1 hD_info.2.1.2
    have hbij_D := hD_info.2.2.2.2.1
    have hφ_ac_D : AbsolutelyContinuousOnInterval (φ h)
        (reparamInvOn (φ h) t T t) (reparamInvOn (φ h) t T T) :=
      (hφ_ac h).mono (by rw [uIcc_of_le hD_info.2.2.1, uIcc_of_le htT]; exact hD_sub)
    have hhigh_φ_ae : ∀ᵐ τ ∂volume.restrict (D h),
        ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n), ∀ νh : ℝ,
          ν₀ ≤ νh → νh < ‖v‖ → Λ (φ h τ, z, v) < ⊤ →
          (Λ (φ h τ, z, (νh / ‖v‖) • v)).toReal * (‖v‖ / νh) ≤
            (Λ (φ h τ, z, v)).toReal + M_high * (‖v‖ / νh - 1) := by
      have hae := (ae_restrict_iff_ae_restrict_preimage_of_ac_bijOn hD_info.2.2.1 htT hφ_ac_D
        hbij_D (ae_restrict_of_ae_restrict_of_subset hD_sub (hφ_pos h)) Subset.rfl).mp hHigh_ae
      rwa [inter_eq_left.mpr hbij_D.mapsTo] at hae
    let extra : ℝ → ℝ := fun τ ↦ MΨ * (dev h * err₁ τ +
      (Sig h).indicator (fun _ ↦ C_low * (1 - μ) + dev h * err₂ τ) τ +
      (S h).indicator (fun u ↦ M_high * (‖u_mk u‖ / ν h - 1)) τ)
    let U_fn : ℝ → ℝ := fun τ ↦
      (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal + G h τ + extra τ
    rw [factoredEnergy_comp_reparamInvOn_eq Λ Ψ htT htT hy_ac (hφ_ac h) hμ_pos (hν_pos h).le
      (hφ_ge h) (hy_speed h) (hφ_surj h)]
    have hpt_le : ∫⁻ τ in D h,
        Λ (φ h τ, y τ, (deriv (φ h) τ)⁻¹ • deriv y τ) * Ψ (φ h τ, y τ) *
          ENNReal.ofReal (deriv (φ h) τ) ≤ ∫⁻ τ in D h, ENNReal.ofReal (U_fn τ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        hhigh_φ_ae,
        ae_restrict_of_ae_restrict_of_subset hD_sub (hLow_ae h),
        ae_restrict_of_ae_restrict_of_subset hD_sub hS_ae,
        ae_restrict_of_ae_restrict_of_subset hD_sub hΛ_ae_fin,
        ae_restrict_of_ae_restrict_of_subset hD_sub hu_ae,
        ae_restrict_of_ae_restrict_of_subset hD_sub (hφ_deriv h)]
        with τ hτD hhighφ hlowτ hSτ hfinτ hu_eq hw_eq
      have hτI : τ ∈ Icc t T := hD_sub hτD
      simpa only [U_fn, G, extra, err₁, err₂, Set.indicator_of_mem hτD] using
        reparam_pointwise_energy_le_of_mul_bounds hp htime_inv hstar hMΨ_nn hBΨ' hν₀ hM_high_nn
          hC_low_nn hlam₁ hν_ge hμ_pos hμ_le hM_nn (hSig_empty_if · h)
          (hSig_inv_fin h τ) (hSig_inv_le h τ) (hSig_dy_le h τ)
          (fun v hνv hgt hfinv ↦ hhighφ (y τ) ⟨τ, hτI, rfl⟩ v (ν h) hνv hgt hfinv)
          hlowτ hκ_nn hβ_nn hεStar hSτ hτI (hbij_D.mapsTo hτD)
          (mem_closedBall_zero_iff.mpr (hK τ hτI)) hfinτ hu_eq hw_eq
          (fun hτS ↦ hτS.2) hdev_le (hφ_dev h τ hτI)
    have hG_int : IntegrableOn (G h) (Icc t T) volume := by
      have hφ_aem : AEMeasurable (fun τ ↦ φ h τ) (volume.restrict (Icc t T)) :=
        ((uIcc_of_le htT ▸ (hφ_ac h).continuousOn).aestronglyMeasurable
          measurableSet_Icc).aemeasurable
      have hΨφ :=
        (hΨ_meas.comp_aemeasurable (hφ_aem.prodMk hhy_aem)).ennreal_toReal.aestronglyMeasurable
      refine (hΛ_real_int.const_mul (2 * MΨ)).mono'
        ((hΛ_real_int.aestronglyMeasurable.mul (hΨφ.sub hΨ_aem).norm).indicator
          measurableSet_Icc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      by_cases hτD : τ ∈ D h
      · rw [Set.indicator_of_mem hτD]
        have h1 : |(Ψ (φ h τ, y τ)).toReal| ≤ MΨ := (abs_of_nonneg ENNReal.toReal_nonneg).symm ▸
          ENNReal.toReal_le_of_le_ofReal hMΨ_nn
            (hBΨ' (φ h τ) (hbij_D.mapsTo hτD) (y τ) ⟨τ, hτ, rfl⟩)
        have h2 : |(Ψ (τ, y τ)).toReal| ≤ MΨ := (abs_of_nonneg ENNReal.toReal_nonneg).symm ▸
          ENNReal.toReal_le_of_le_ofReal hMΨ_nn (hBΨ' τ hτ (y τ) ⟨τ, hτ, rfl⟩)
        have hd : |(Ψ (φ h τ, y τ)).toReal - (Ψ (τ, y τ)).toReal| ≤ 2 * MΨ := by
          linarith [abs_sub (Ψ (φ h τ, y τ)).toReal (Ψ (τ, y τ)).toReal]
        exact (mul_le_mul_of_nonneg_left hd ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
      · rw [Set.indicator_of_notMem hτD]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have hSig_ind_int : IntegrableOn
        ((Sig h).indicator fun τ ↦ C_low * (1 - μ) + dev h * err₂ τ) (Icc t T) volume := by
      rw [IntegrableOn, integrable_indicator_iff (hSig_meas h), IntegrableOn,
        Measure.restrict_restrict_of_subset (hSig_sub h)]
      exact (integrableOn_const (hs := ((measure_mono (hSig_sub h)).trans_lt
        measure_Icc_lt_top).ne)).add ((herr₂_int.mono_set (hSig_sub h)).const_mul _)
    have hS_ind_int : IntegrableOn
        ((S h).indicator fun u ↦ M_high * (‖u_mk u‖ / ν h - 1)) (Icc t T) volume := by
      rw [IntegrableOn, integrable_indicator_iff (hprops h).1, IntegrableOn,
        Measure.restrict_restrict_of_subset (fun _ hτ ↦ hτ.1 : S h ⊆ Icc t T)]
      exact (hprops h).2.1.const_mul _
    have hSig_pt : ∀ τ, (Sig h).indicator (fun _ ↦ C_low * (1 - μ) + dev h * err₂ τ) τ =
        (Sig h).indicator (fun u ↦ C_low * (1 - μ) + dev h * err₂ u) τ := fun τ ↦ by
      by_cases hτ : τ ∈ Sig h <;> simp [hτ]
    have hSig_int' := hSig_ind_int.congr_fun (fun τ _ ↦ (hSig_pt τ).symm) measurableSet_Icc
    have hex_int : IntegrableOn extra (Icc t T) volume :=
      (((herr₁_int.const_mul (dev h)).add hSig_int').add hS_ind_int).const_mul MΨ
    have hU_int : IntegrableOn U_fn (Icc t T) volume := (hbase_int.add hG_int).add hex_int
    have hU_nn : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 ≤ U_fn τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ _
      have hdev_nn : 0 ≤ dev h := integral_nonneg fun _ ↦ abs_nonneg _
      have herr₁_nn : 0 ≤ err₁ τ := by dsimp [err₁]; positivity
      have herr₂_nn : 0 ≤ err₂ τ := by dsimp [err₂]; have := hlam₁.le; positivity
      have h3 : 0 ≤ extra τ := mul_nonneg hMΨ_nn
        (add_nonneg (add_nonneg (mul_nonneg hdev_nn herr₁_nn)
          (Set.indicator_nonneg (fun _ _ ↦ add_nonneg (mul_nonneg hC_low_nn
            (sub_nonneg.mpr hμ_le)) (mul_nonneg hdev_nn herr₂_nn)) _))
          (Set.indicator_nonneg (fun u hu ↦ by
            have := sub_nonneg.mpr ((one_lt_div (hν_pos h)).mpr hu.2).le
            exact mul_nonneg hM_high_nn this) _))
      exact add_nonneg (add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)) h3
    have hU_int_le : ∫ τ in Icc t T, U_fn τ ≤
        (∫ τ in Icc t T, (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) + rest h := by
      have hU_eq : ∫ τ in Icc t T, U_fn τ =
          (∫ τ in Icc t T, (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) +
          (∫ τ in Icc t T, G h τ) + ∫ τ in Icc t T, extra τ := by
        have h1 := integral_add (hbase_int.add hG_int) hex_int
        have h2 := integral_add hbase_int hG_int
        exact h1.trans (congrArg (· + _) h2)
      have hex_eq : ∫ τ in Icc t T, extra τ = MΨ * (dev h * (∫ τ in Icc t T, err₁ τ) +
          (∫ τ in Sig h, C_low * (1 - μ) + dev h * err₂ τ) +
          M_high * (∫ u in S h, (‖u_mk u‖ / ν h - 1))) := by
        have h3 : ∫ τ in Icc t T, (Sig h).indicator (fun _ ↦ C_low * (1 - μ) + dev h * err₂ τ) τ =
            ∫ τ in Sig h, C_low * (1 - μ) + dev h * err₂ τ := by
          rw [setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ hSig_pt τ,
            setIntegral_indicator (hSig_meas h), inter_eq_right.mpr (hSig_sub h)]
        have h4 : ∫ τ in Icc t T, (S h).indicator (fun u ↦ M_high * (‖u_mk u‖ / ν h - 1)) τ =
            M_high * (∫ u in S h, (‖u_mk u‖ / ν h - 1)) := by
          rw [setIntegral_indicator (hprops h).1,
            inter_eq_right.mpr (fun _ hτ ↦ hτ.1 : S h ⊆ Icc t T), integral_const_mul]
        dsimp [extra]
        rw [integral_const_mul]
        have hsum_eq : ∫ τ in Icc t T, (dev h * err₁ τ +
              (Sig h).indicator (fun _ ↦ C_low * (1 - μ) + dev h * err₂ τ) τ +
              (S h).indicator (fun u ↦ M_high * (‖u_mk u‖ / ν h - 1)) τ) =
            (∫ τ in Icc t T, dev h * err₁ τ) +
              (∫ τ in Icc t T, (Sig h).indicator (fun _ ↦ C_low * (1 - μ) + dev h * err₂ τ) τ) +
              ∫ τ in Icc t T, (S h).indicator (fun u ↦ M_high * (‖u_mk u‖ / ν h - 1)) τ := by
          have h1 := integral_add ((herr₁_int.const_mul (dev h)).add hSig_int') hS_ind_int
          have h2 := integral_add (herr₁_int.const_mul (dev h)) hSig_int'
          exact h1.trans (congrArg (· + _) h2)
        rw [hsum_eq, h3, h4, integral_const_mul]
      have hSig_int_le : ∫ τ in Sig h, (C_low * (1 - μ) + dev h * err₂ τ) ≤
          C_low * (1 - μ) * (volume (Sig h)).toReal + dev h * (∫ τ in Icc t T, err₂ τ) := by
        rw [integral_add (integrableOn_const (hs := ((measure_mono (hSig_sub h)).trans_lt
            measure_Icc_lt_top).ne)) ((herr₂_int.mono_set (hSig_sub h)).const_mul _),
          setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm (volume (Sig h)).toReal,
          integral_const_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (setIntegral_mono_set herr₂_int
          (Filter.Eventually.of_forall fun _ ↦ by dsimp [err₂]; have := hlam₁.le; positivity)
          (Filter.Eventually.of_forall (hSig_sub h))) (integral_nonneg fun _ ↦ abs_nonneg _))
      have hS_int_le := mul_le_mul_of_nonneg_left (hprops h).2.2.2.2.1 hM_high_nn
      rw [hU_eq, hex_eq]
      have h_mul_le := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_refl (dev h * ∫ τ in Icc t T, err₁ τ)) hSig_int_le) hS_int_le)
        hMΨ_nn
      dsimp [rest]; linarith
    calc
      ∫⁻ τ in D h, Λ (φ h τ, y τ, (deriv (φ h) τ)⁻¹ • deriv y τ) * Ψ (φ h τ, y τ) *
          ENNReal.ofReal (deriv (φ h) τ)
        ≤ ∫⁻ τ in D h, ENNReal.ofReal (U_fn τ) := hpt_le
      _ ≤ ∫⁻ τ in Icc t T, ENNReal.ofReal (U_fn τ) := lintegral_mono_set hD_sub
      _ = ENNReal.ofReal (∫ τ in Icc t T, U_fn τ) :=
          (ofReal_integral_eq_lintegral_ofReal hU_int hU_nn).symm
      _ ≤ ENNReal.ofReal ((∫ τ in Icc t T,
            (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) + rest h) :=
          ENNReal.ofReal_le_ofReal hU_int_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hev_le : ∀ᶠ h in atTop,
      factoredEnergy t T Λ Ψ (y ∘ reparamInvOn (φ h) t T) ≤ factoredEnergy t T Λ Ψ y + ε := by
    filter_upwards [hev_bound, hrest_zero.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))]
      with h hf hrest
    refine hf.trans ?_
    have hI₀_nn : 0 ≤ ∫ τ in Icc t T, (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal :=
      integral_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc
      ENNReal.ofReal ((∫ τ in Icc t T,
            (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) + rest h)
        ≤ ENNReal.ofReal ((∫ τ in Icc t T,
            (Λ (τ, y τ, deriv y τ)).toReal * (Ψ (τ, y τ)).toReal) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = factoredEnergy t T Λ Ψ y + ε := by
          rw [ENNReal.ofReal_add hI₀_nn (NNReal.coe_nonneg ε), hFy_eq, ENNReal.ofReal_coe_nnreal]
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev_le

/-- Asymptotic energy upper bound `limsup F(y ∘ reparamInvOn (φ h) t T) ≤ F(y)` under
Condition (S), radial convexity, and subgradient bounds (Section 4.3, Steps xii–xvii). -/
theorem factoredEnergy_reparam_bound {p t T μ lam₁ δ M : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℕ → ℝ} {Sig : ℕ → Set ℝ} {φ : ℕ → ℝ → ℝ}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hyW : MemW1pInterval p t T y) (hu_sm : StronglyMeasurable u_mk)
    (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) (hδ : 0 < δ) (hM_nn : 0 ≤ M) (hlam₁ : 0 < lam₁)
    (hν_ge_lam : ∀ h, lam₁ ≤ ν h) (hν_tendsto : Tendsto ν atTop atTop)
    (hSig_meas : ∀ h, MeasurableSet (Sig h)) (hSig_sub : ∀ h, Sig h ⊆ Icc t T)
    (hSig_disj : ∀ h, Disjoint {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h))
    (hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h)
    (hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0))
    (hSig_empty_if : μ = 1 → ∀ h, Sig h = ∅)
    (hSig_shift_fin : ∀ h, ∀ τ ∈ Sig h, Λ (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) < ⊤)
    (hSig_shift_le : ∀ h, ∀ τ ∈ Sig h, (Λ (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ))).toReal ≤ M)
    (hSig_inv_le : ∀ h, ∀ τ ∈ Sig h, (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M)
    (hSig_dy_le : ∀ h, ∀ τ ∈ Sig h, ‖deriv y τ‖ ≤ lam₁)
    (hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T)
    (hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)]
      reparamSpeed u_mk {τ ∈ Icc t T | ν h < ‖u_mk τ‖} (Sig h) μ (ν h))
    (hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T))
    (hφ_dev : ∀ h, ∀ τ ∈ Icc t T, |φ h τ - τ| ≤
      ∫ u in Icc t T,
        |reparamSpeed u_mk {s ∈ Icc t T | ν h < ‖u_mk s‖} (Sig h) μ (ν h) u - 1|) :
    Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (y ∘ reparamInvOn (φ h) t T)) atTop ≤
      factoredEnergy t T Λ Ψ y := by
  obtain ⟨hstar, hrad⟩ := hasStructurePropsOn_iff.mp hStruct
  have hconv_ae := isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hrad
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw
  refine factoredEnergy_reparam_bound_of_mul_bounds htT hp hBasic hS hstar hyW hu_sm hu_ae
    hΛ_int hBΨ hCΨ hν₀ (by positivity : 0 ≤ 3 * M₀) (div_nonneg hM_nn hδ.le)
    hμ_pos hμ_le hM_nn hlam₁ hν_ge_lam hν_tendsto hSig_meas hSig_sub hSig_disj hSig_speed
    hSig_vol hSig_empty_if ?_ hSig_inv_le hSig_dy_le ?_ ?_ hφ_ac hφ_deriv hφ_surj hφ_dev
  · intro h τ hτSig
    have hs := hasStarShapedVelDom_iff.mp hstar τ (hSig_sub h hτSig) (y τ)
      ((1 + δ) • (μ⁻¹ • deriv y τ)) (1 + δ)⁻¹ (hSig_shift_fin h τ hτSig)
      (inv_pos.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith))
    rwa [smul_smul, inv_mul_cancel₀ (by linarith : 1 + δ ≠ 0), one_smul] at hs
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hconv_ae] with s₂ hs₂ hconv
    intro z hz v νh hνh hgt hfin
    exact highSpeed_lagrangian_mul_le hstar hν₀ hνh hBw' hconv
      (mem_effectiveDom_iff.mpr ⟨hs₂, hfin⟩) hz hgt
  · intro h
    filter_upwards [hconv_ae] with τ hconv
    intro hτSig hμ_lt hfin _
    exact mul_toReal_inv_smul_le_of_radiallyConvex hconv hμ_pos hμ_lt hδ hfin
      (hSig_shift_fin h τ hτSig) (hSig_shift_le h τ hτSig)

end ReparamEngine

end Papers.arxiv_2201_07222
