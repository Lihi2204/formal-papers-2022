module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Papers.arxiv_2207_09116.PeriodicH2Pairing

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proposition 4.1: $H^2$ Energy Estimate for Smooth Time-Periodic Solutions

Formalization of Proposition 4.1 (`\label{Pro1}`, `(4.7)`) for general period $P > 0$ and for
unit period $P = 1$, combining Schwarz mixed-partial symmetry on the closed strip with Leibniz
differentiation under the integral sign and `exists_periodicH2_rhs_pairing_le`
(`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.proposition4_1_energy_estimate`,
  `Papers.arxiv_2207_09116.proposition4_1_energy_estimate_period_one`: Proposition 4.1
  (`\label{Pro1}`, `(4.7)`) for general $P > 0$ and $P = 1$.

## Formalization notes

None for the statement of Proposition 4.1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set TauCeti intervalIntegral
open scoped ContDiff Real Topology

section Proposition41

private lemma partialX_partialT_eq_partialT_partialX {L : ℝ} (hL : 0 < L)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (fullStripDomain L)) :
    ∀ p ∈ fullStripDomain L,
      partialX (fullStripDomain L) (partialT (fullStripDomain L) g) p =
        partialT (fullStripDomain L) (partialX (fullStripDomain L) g) p := by
  let Ω := fullStripDomain L; let U : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo 0 L
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hU_sub : U ⊆ Ω := fun _ hp ↦ ⟨trivial, Ioo_subset_Icc_self hp.2⟩
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_fullStripDomain hL
  have hcdT : ContDiffOn ℝ 1 (partialT Ω g) Ω := by
    have heq : partialT Ω g = fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
        (fderivWithin ℝ g Ω p) := funext fun p ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderivWithin hΩ (by norm_num))
  have hcdX : ContDiffOn ℝ 1 (partialX Ω g) Ω := by
    have heq : partialX Ω g = fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
        (fderivWithin ℝ g Ω p) := funext fun p ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderivWithin hΩ (by norm_num))
  have hcontL : ContinuousOn (partialX Ω (partialT Ω g)) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp_continuousOn
      (hcdT.continuousOn_fderivWithin hΩ le_rfl)
  have hcontR : ContinuousOn (partialT Ω (partialX Ω g)) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp_continuousOn
      (hcdX.continuousOn_fderivWithin hΩ le_rfl)
  have hU_eq : ∀ p ∈ U, partialX Ω (partialT Ω g) p = partialT Ω (partialX Ω g) p := fun p hp ↦ by
    have hnhds : Ω ∈ 𝓝 p := mem_of_superset (hU_open.mem_nhds hp) hU_sub
    have hcdAt : ContDiffAt ℝ 2 g p := (hg p (hU_sub hp)).contDiffAt hnhds
    have hsym := hcdAt.isSymmSndFDerivAt (by simp)
    have hfd_loc : fderivWithin ℝ g Ω =ᶠ[𝓝 p] fderiv ℝ g := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      exact fderivWithin_of_mem_nhds (mem_of_superset (hU_open.mem_nhds hq) hU_sub)
    have hT_eq : partialT Ω g =ᶠ[𝓝 p] fun q ↦ fderiv ℝ g q (1, 0) :=
      hfd_loc.mono fun q hq ↦ by simp only [partialT_def, hq]
    have hX_eq : partialX Ω g =ᶠ[𝓝 p] fun q ↦ fderiv ℝ g q (0, 1) :=
      hfd_loc.mono fun q hq ↦ by simp only [partialX_def, hq]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hcdAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hL : partialX Ω (partialT Ω g) p = fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0) := by
      rw [partialX_def, fderivWithin_of_mem_nhds hnhds, hT_eq.fderiv_eq]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
          hfd_diff.hasFDerivAt).fderiv
    have hR : partialT Ω (partialX Ω g) p = fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1) := by
      rw [partialT_def, fderivWithin_of_mem_nhds hnhds, hX_eq.fderiv_eq]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
          hfd_diff.hasFDerivAt).fderiv
    rw [hL, hR]; exact hsym.eq (0, 1) (1, 0)
  intro p hp
  have hcl : p ∈ closure U := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hL.ne]; exact hp
  have htend := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hL_t : Tendsto (partialX Ω (partialT Ω g)) (𝓝[U] p) (𝓝 (partialX Ω (partialT Ω g) p)) :=
    (hcontL p hp).mono_left (nhdsWithin_mono p hU_sub)
  have hR_t : Tendsto (partialT Ω (partialX Ω g)) (𝓝[U] p) (𝓝 (partialT Ω (partialX Ω g) p)) :=
    (hcontR p hp).mono_left (nhdsWithin_mono p hU_sub)
  exact tendsto_nhds_unique hL_t
    (hR_t.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun q hq ↦ (hU_eq q hq).symm))

/-- Periodic $H^2$ spatial energy differential inequality for general period $P > 0$: for
sufficiently small $\delta > 0$, there exists $C > 0$ such that every smooth ($C^3$) $P$-periodic
solution `m` of the perturbation system satisfying the $H^2(T_0, T_0 + P)$ a-priori bound `< δ`
satisfies `d/dx (‖w₁ x‖^2 + ‖w₂ x‖^2) ≤ C * (‖w₁ x‖^2 + ‖w₂ x‖^2)` on `[0, L]`. -/
theorem proposition4_1_energy_estimate {a γ L P T₀ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ > 0, ∃ C > 0, ∀ (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (w₁ w₂ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + P)) 2 2),
      ContDiffOn ℝ 3 m (fullStripDomain L) →
      SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m →
      (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m (t, x)) P) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₁ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))]
        fun t ↦ m (t, x) 0) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₂ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))]
        fun t ↦ m (t, x) 1) →
      (∀ x ∈ Icc 0 L, Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) < δ) →
      ∀ x ∈ Icc 0 L, ∃ D : ℝ,
        HasDerivWithinAt (fun ξ ↦ ‖w₁ ξ‖ ^ 2 + ‖w₂ ξ‖ ^ 2) D (Icc 0 L) x ∧
        D ≤ C * (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) := by
  obtain ⟨δ, hδ, C, hC, _, _, hpair⟩ :=
    exists_periodicH2_rhs_pairing_le ha hγ hP hρBar huBar hsnc hα
  refine ⟨δ, hδ, C, hC, fun m w₁ w₂ hm_cd hm_pde hm_per hw₁ hw₂ hsmall ↦ ?_⟩
  let Ω := fullStripDomain L; have hΩ := uniqueDiffOn_fullStripDomain hL
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ m p 0; let u₂ : ℝ × ℝ → ℝ := fun p ↦ m p 1
  have hu₁_cd : ContDiffOn ℝ 3 u₁ Ω := contDiffOn_coord_of_euclidean2 hm_cd 0
  have hu₂_cd : ContDiffOn ℝ 3 u₂ Ω := contDiffOn_coord_of_euclidean2 hm_cd 1
  have hT_cd : ∀ {g : ℝ × ℝ → ℝ} {k : ℕ}, ContDiffOn ℝ (k + 1) g Ω →
      ContDiffOn ℝ k (partialT Ω g) Ω := fun {g k} hg ↦ by
    have heq : partialT Ω g = fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
        (fderivWithin ℝ g Ω p) := funext fun _ ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderivWithin hΩ (by norm_cast))
  have hX_cd : ∀ {g : ℝ × ℝ → ℝ} {k : ℕ}, ContDiffOn ℝ (k + 1) g Ω →
      ContDiffOn ℝ k (partialX Ω g) Ω := fun {g k} hg ↦ by
    have heq : partialX Ω g = fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
        (fderivWithin ℝ g Ω p) := funext fun _ ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderivWithin hΩ (by norm_cast))
  have hu₁T_cd : ContDiffOn ℝ 2 (partialT Ω u₁) Ω := hT_cd hu₁_cd
  have hu₂T_cd : ContDiffOn ℝ 2 (partialT Ω u₂) Ω := hT_cd hu₂_cd
  have hu₁TT_cd : ContDiffOn ℝ 1 (partialT Ω (partialT Ω u₁)) Ω := hT_cd hu₁T_cd
  have hu₂TT_cd : ContDiffOn ℝ 1 (partialT Ω (partialT Ω u₂)) Ω := hT_cd hu₂T_cd
  have hslice_cd : ∀ {g : ℝ × ℝ → ℝ} {n : ℕ}, ContDiffOn ℝ n g Ω → ∀ x ∈ Icc 0 L,
      ContDiff ℝ n (fun t ↦ g (t, x)) := fun hg x hx ↦
    contDiffOn_univ.mp <|
      hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, hx⟩
  have hslice_T : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 g Ω → ∀ x ∈ Icc 0 L, ∀ t,
      deriv (fun s ↦ g (s, x)) t = partialT Ω g (t, x) := fun hg x hx t ↦
    (hasDerivAt_slice_t_fullStrip hx (hg.differentiableOn one_ne_zero (t, x) ⟨trivial, hx⟩)).deriv
  have hslice_TT : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 g Ω → ∀ x ∈ Icc 0 L, ∀ t,
      iteratedDeriv 2 (fun s ↦ g (s, x)) t = partialT Ω (partialT Ω g) (t, x) :=
    fun {g} hg x hx t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun s ↦ g (s, x)) = fun s ↦ partialT Ω g (s, x) from
          funext (hslice_T (hg.of_le one_le_two) x hx)]
      exact hslice_T (hT_cd (k := 1) hg) x hx t
  have hslice_X : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 g Ω → ∀ t, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun ξ ↦ g (t, ξ)) (partialX Ω g (t, x)) (Icc 0 L) x := fun hg t x hx ↦ by
    have hinj : MapsTo (fun ξ : ℝ ↦ (t, ξ)) (Icc 0 L) Ω := fun _ hξ ↦ ⟨trivial, hξ⟩
    have hfd := (hg.differentiableOn one_ne_zero (t, x) ⟨trivial, hx⟩).hasFDerivWithinAt
    exact hfd.comp_hasDerivWithinAt
      x ((hasDerivWithinAt_const x _ t).prodMk (hasDerivWithinAt_id x _)) hinj
  have hEn_eq : ∀ x ∈ Icc 0 L, ‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2 =
      ∫ t in T₀..T₀ + P, (u₁ (t, x) ^ 2 + partialT Ω u₁ (t, x) ^ 2 +
        partialT Ω (partialT Ω u₁) (t, x) ^ 2 +
        u₂ (t, x) ^ 2 + partialT Ω u₂ (t, x) ^ 2 +
        partialT Ω (partialT Ω u₂) (t, x) ^ 2) := fun x hx ↦ by
    have hlt : T₀ < T₀ + P := lt_add_of_pos_right T₀ hP
    have heq_one : ∀ (w : TauCeti.Wkp volume (intervalOpens T₀ (T₀ + P)) 2 2) (g : ℝ × ℝ → ℝ),
        ContDiffOn ℝ 2 g Ω →
        TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))] (fun t ↦ g (t, x)) →
        ‖w‖ ^ 2 = ∫ t in T₀..T₀ + P, (g (t, x) ^ 2 + partialT Ω g (t, x) ^ 2 +
          partialT Ω (partialT Ω g) (t, x) ^ 2) := fun w g hg hw ↦ by
      obtain ⟨w', hw0, hw1, hw2⟩ :=
        exists_wkp_two_of_contDiffOn_Icc hlt (hslice_cd hg x hx).contDiffOn
      have hww : w = w' := by
        apply Wkp.ext 2; apply Lp.ext
        filter_upwards [hw, hw0] with t h1 h2; rw [h1, h2]
      rw [hww, norm_sq_wkp_two_eq_intervalIntegral hlt.le w']
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hlt.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [hw0, hw1, hw2] with t h0 h1 h2
      rw [h0, h1, h2, hslice_T (hg.of_le one_le_two) x hx t, hslice_TT hg x hx t]
    have h1c : Continuous fun t ↦ u₁ (t, x) ^ 2 + partialT Ω u₁ (t, x) ^ 2 +
        partialT Ω (partialT Ω u₁) (t, x) ^ 2 :=
      (((hslice_cd (hu₁_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) x hx).continuous.pow 2).add
        ((hslice_cd (hu₁T_cd.of_le one_le_two) x hx).continuous.pow 2)).add
        ((hslice_cd hu₁TT_cd x hx).continuous.pow 2)
    have h2c : Continuous fun t ↦ u₂ (t, x) ^ 2 + partialT Ω u₂ (t, x) ^ 2 +
        partialT Ω (partialT Ω u₂) (t, x) ^ 2 :=
      (((hslice_cd (hu₂_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) x hx).continuous.pow 2).add
        ((hslice_cd (hu₂T_cd.of_le one_le_two) x hx).continuous.pow 2)).add
        ((hslice_cd hu₂TT_cd x hx).continuous.pow 2)
    rw [heq_one (w₁ x) u₁ (hu₁_cd.of_le (by norm_num)) (hw₁ x hx),
      heq_one (w₂ x) u₂ (hu₂_cd.of_le (by norm_num)) (hw₂ x hx),
      ← intervalIntegral.integral_add (h1c.intervalIntegrable T₀ (T₀ + P))
        (h2c.intervalIntegrable T₀ (T₀ + P))]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  let F : ℝ → ℝ → ℝ := fun t ξ ↦ u₁ (t, ξ) ^ 2 + partialT Ω u₁ (t, ξ) ^ 2 +
    partialT Ω (partialT Ω u₁) (t, ξ) ^ 2 + u₂ (t, ξ) ^ 2 + partialT Ω u₂ (t, ξ) ^ 2 +
    partialT Ω (partialT Ω u₂) (t, ξ) ^ 2
  let Fx : ℝ → ℝ → ℝ := fun t ξ ↦ 2 * (u₁ (t, ξ) * partialX Ω u₁ (t, ξ) +
    partialT Ω u₁ (t, ξ) * partialX Ω (partialT Ω u₁) (t, ξ) +
    partialT Ω (partialT Ω u₁) (t, ξ) * partialX Ω (partialT Ω (partialT Ω u₁)) (t, ξ) +
    u₂ (t, ξ) * partialX Ω u₂ (t, ξ) +
    partialT Ω u₂ (t, ξ) * partialX Ω (partialT Ω u₂) (t, ξ) +
    partialT Ω (partialT Ω u₂) (t, ξ) * partialX Ω (partialT Ω (partialT Ω u₂)) (t, ξ))
  have hsubR : Icc T₀ (T₀ + P) ×ˢ Icc 0 L ⊆ Ω := fun _ hp ↦ ⟨trivial, hp.2⟩
  have hF_c : ContinuousOn (Function.uncurry F) (Icc T₀ (T₀ + P) ×ˢ Icc 0 L) :=
    ((((((hu₁_cd.continuousOn.pow 2).add (hu₁T_cd.continuousOn.pow 2)).add
      (hu₁TT_cd.continuousOn.pow 2)).add (hu₂_cd.continuousOn.pow 2)).add
      (hu₂T_cd.continuousOn.pow 2)).add (hu₂TT_cd.continuousOn.pow 2)).mono hsubR
  have hFx_c : ContinuousOn (Function.uncurry Fx) (Icc T₀ (T₀ + P) ×ˢ Icc 0 L) :=
    (continuousOn_const.mul ((((((hu₁_cd.continuousOn.mul (hX_cd hu₁_cd).continuousOn).add
      (hu₁T_cd.continuousOn.mul (hX_cd hu₁T_cd).continuousOn)).add
      (hu₁TT_cd.continuousOn.mul (hX_cd hu₁TT_cd).continuousOn)).add
      (hu₂_cd.continuousOn.mul (hX_cd hu₂_cd).continuousOn)).add
      (hu₂T_cd.continuousOn.mul (hX_cd hu₂T_cd).continuousOn)).add
      (hu₂TT_cd.continuousOn.mul (hX_cd hu₂TT_cd).continuousOn))).mono hsubR
  have hF_d : ∀ t ∈ Icc T₀ (T₀ + P), ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun ξ ↦ F t ξ) (Fx t x) (Icc 0 L) x := fun t _ x hx ↦ by
    have d1 := (hslice_X (hu₁_cd.of_le (by norm_num)) t x hx).pow 2
    have d2 := (hslice_X (hu₁T_cd.of_le one_le_two) t x hx).pow 2
    have d3 := (hslice_X hu₁TT_cd t x hx).pow 2
    have d4 := (hslice_X (hu₂_cd.of_le (by norm_num)) t x hx).pow 2
    have d5 := (hslice_X (hu₂T_cd.of_le one_le_two) t x hx).pow 2
    have d6 := (hslice_X hu₂TT_cd t x hx).pow 2
    exact (((((d1.add d2).add d3).add d4).add d5).add d6).congr_deriv (by dsimp only [Fx]; ring)
  intro x hx
  have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF_c hFx_c hF_d hx
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hP.le⟩)
    (Eventually.of_forall fun _ ↦ ⟨le_add_of_nonneg_right hP.le, le_rfl⟩)
    (hasDerivWithinAt_const x (Icc 0 L) T₀)
    (hasDerivWithinAt_const x (Icc 0 L) (T₀ + P))
  simp only [mul_zero, sub_zero, zero_add] at hleib
  have hder : HasDerivWithinAt (fun ξ ↦ ‖w₁ ξ‖ ^ 2 + ‖w₂ ξ‖ ^ 2)
      (∫ t in T₀..T₀ + P, Fx t x) (Icc 0 L) x :=
    hleib.congr hEn_eq (hEn_eq x hx)
  refine ⟨∫ t in T₀..T₀ + P, Fx t x, hder, ?_⟩
  let f₁ : ℝ → ℝ := fun t ↦ u₁ (t, x); let f₂ : ℝ → ℝ := fun t ↦ u₂ (t, x)
  have hR_eq : ∀ t, partialX Ω u₁ (t, x) = pertRhs1 a γ ρBar uBar α f₁ f₂ t ∧
      partialX Ω u₂ (t, x) = pertRhs2 a γ ρBar uBar α f₁ f₂ t := fun t ↦ by
    have hmd := hm_cd.differentiableOn (by norm_num) (t, x) ⟨trivial, hx⟩
    have hpde := hm_pde.2.2 (t, x) ⟨trivial, hx⟩
    have hX0 := partialX_euclidean2_apply hΩ ⟨trivial, hx⟩ hmd 0
    have hT0 := partialT_euclidean2_apply hΩ ⟨trivial, hx⟩ hmd 0
    have hX1 := partialX_euclidean2_apply hΩ ⟨trivial, hx⟩ hmd 1
    have hT1 := partialT_euclidean2_apply hΩ ⟨trivial, hx⟩ hmd 1
    rw [pertRhs1_def, pertRhs2_def, pertLambda1_def, pertLambda2_def,
      hslice_T (hu₁_cd.of_le (by norm_num)) x hx t,
      hslice_T (hu₂_cd.of_le (by norm_num)) x hx t]
    exact ⟨by dsimp only [f₁, f₂, u₁, u₂] at hX0 hT0 ⊢; linear_combination hpde.1 - hX0 -
        (1 / lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
          (bgRiemannS a γ ρBar uBar α t + m (t, x) 1)) * hT0,
      by dsimp only [f₁, f₂, u₁, u₂] at hX1 hT1 ⊢; linear_combination hpde.2 - hX1 -
        (1 / lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
          (bgRiemannS a γ ρBar uBar α t + m (t, x) 1)) * hT1⟩
  have hFX_eq : ∀ t, Fx t x = 2 * (f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
      deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
      iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
      f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
      deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
      iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t) := fun t ↦ by
    have hX1_eq : (fun s ↦ partialX Ω u₁ (s, x)) = pertRhs1 a γ ρBar uBar α f₁ f₂ :=
      funext fun s ↦ (hR_eq s).1
    have hX2_eq : (fun s ↦ partialX Ω u₂ (s, x)) = pertRhs2 a γ ρBar uBar α f₁ f₂ :=
      funext fun s ↦ (hR_eq s).2
    have hsw1 : partialX Ω (partialT Ω u₁) (t, x) = deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t := by
      rw [partialX_partialT_eq_partialT_partialX hL (hu₁_cd.of_le (by norm_num)) (t, x)
          ⟨trivial, hx⟩,
        ← hslice_T ((hX_cd hu₁_cd).of_le one_le_two) x hx t, hX1_eq]
    have hsw2 : partialX Ω (partialT Ω u₂) (t, x) = deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t := by
      rw [partialX_partialT_eq_partialT_partialX hL (hu₂_cd.of_le (by norm_num)) (t, x)
          ⟨trivial, hx⟩,
        ← hslice_T ((hX_cd hu₂_cd).of_le one_le_two) x hx t, hX2_eq]
    have hsw11 : partialX Ω (partialT Ω (partialT Ω u₁)) (t, x) =
        iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t := by
      rw [partialX_partialT_eq_partialT_partialX hL hu₁T_cd (t, x) ⟨trivial, hx⟩]
      have hcon : (fun s ↦ partialX Ω (partialT Ω u₁) (s, x)) =
          fun s ↦ partialT Ω (partialX Ω u₁) (s, x) :=
        funext fun s ↦ partialX_partialT_eq_partialT_partialX hL (hu₁_cd.of_le (by norm_num))
          (s, x) ⟨trivial, hx⟩
      rw [← hslice_T (hX_cd hu₁T_cd) x hx t, hcon,
        show (fun s ↦ partialT Ω (partialX Ω u₁) (s, x)) =
          deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) from funext fun s ↦ by
            rw [← hslice_T ((hX_cd hu₁_cd).of_le one_le_two) x hx s, hX1_eq],
        iteratedDeriv_succ, iteratedDeriv_one]
    have hsw22 : partialX Ω (partialT Ω (partialT Ω u₂)) (t, x) =
        iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t := by
      rw [partialX_partialT_eq_partialT_partialX hL hu₂T_cd (t, x) ⟨trivial, hx⟩]
      have hcon : (fun s ↦ partialX Ω (partialT Ω u₂) (s, x)) =
          fun s ↦ partialT Ω (partialX Ω u₂) (s, x) :=
        funext fun s ↦ partialX_partialT_eq_partialT_partialX hL (hu₂_cd.of_le (by norm_num))
          (s, x) ⟨trivial, hx⟩
      rw [← hslice_T (hX_cd hu₂T_cd) x hx t, hcon,
        show (fun s ↦ partialT Ω (partialX Ω u₂) (s, x)) =
          deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) from funext fun s ↦ by
            rw [← hslice_T ((hX_cd hu₂_cd).of_le one_le_two) x hx s, hX2_eq],
        iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [Fx]
    rw [(hR_eq t).1, (hR_eq t).2, hsw1, hsw2, hsw11, hsw22,
      ← hslice_T (hu₁_cd.of_le (by norm_num)) x hx t,
      ← hslice_T (hu₂_cd.of_le (by norm_num)) x hx t,
      ← hslice_TT (hu₁_cd.of_le (by norm_num)) x hx t,
      ← hslice_TT (hu₂_cd.of_le (by norm_num)) x hx t]
  have hEn_f : ∫ t in T₀..T₀ + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
      f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) = ‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2 := by
    rw [hEn_eq x hx]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [hslice_T (hu₁_cd.of_le (by norm_num)) x hx t,
        hslice_T (hu₂_cd.of_le (by norm_num)) x hx t,
        hslice_TT (hu₁_cd.of_le (by norm_num)) x hx t,
        hslice_TT (hu₂_cd.of_le (by norm_num)) x hx t]
  have hEn_le : ∫ t in T₀..T₀ + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
      f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ≤ δ ^ 2 := by
    rw [hEn_f]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsmall x hx).le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hres := hpair T₀ f₁ f₂ (hslice_cd hu₁_cd x hx) (hslice_cd hu₂_cd x hx)
    (fun t ↦ congrArg (fun v ↦ v 0) (hm_per x hx t))
    (fun t ↦ congrArg (fun v ↦ v 1) (hm_per x hx t)) hEn_le
  have hrew : ∫ t in T₀..T₀ + P, Fx t x = 2 * ∫ t in T₀..T₀ + P,
      (f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
       deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
       iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
       f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
       deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
       iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ hFX_eq t
  rw [hrew]
  have habs := (le_abs_self _).trans hres.2.2.2.2.2.1
  rw [hEn_f] at habs; linarith

/-- Periodic $H^2$ spatial energy differential inequality for unit period $P = 1$: specialization
of `proposition4_1_energy_estimate` to $P = 1$. -/
theorem proposition4_1_energy_estimate_period_one {a γ L T₀ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing 1 α) :
    ∃ δ > 0, ∃ C > 0, ∀ (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (w₁ w₂ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2),
      ContDiffOn ℝ 3 m (fullStripDomain L) →
      SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m →
      (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m (t, x)) 1) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₁ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))]
        fun t ↦ m (t, x) 0) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₂ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))]
        fun t ↦ m (t, x) 1) →
      (∀ x ∈ Icc 0 L, Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) < δ) →
      ∀ x ∈ Icc 0 L, ∃ D : ℝ,
        HasDerivWithinAt (fun ξ ↦ ‖w₁ ξ‖ ^ 2 + ‖w₂ ξ‖ ^ 2) D (Icc 0 L) x ∧
        D ≤ C * (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) :=
  proposition4_1_energy_estimate ha hγ hL one_pos hρBar huBar hsnc hα

end Proposition41

end Papers.arxiv_2207_09116

end
