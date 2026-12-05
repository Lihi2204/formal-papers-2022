module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.ConnectingOrbit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ODE Comparison, Near-$s = 1$ Asymptotics `(3.20)`--`(3.21)`, and Uniqueness Criterion

Analytical core of Section 3.3 (, `ms.tex:794-858`) in Mitra, Hughes,
Sonner, Eberl, and Dockery (`arXiv:2202.07748`), structured for reuse in both `OrbitUniqueness`
and `WaveSpeedOrder`:

1. `eqOn_of_phi_ode_eq_at_right`: backward Gr\"onwall uniqueness on compact positivity intervals.
2. `sub_ode_lt_epsMMap` and `sub_ode_le_limitMMap`: upper comparison `(3.23)` against
   $\mathfrak{M}^\varepsilon$ and $\mathfrak{M}$.
3. `sub_ode_strict_above_ell_near_one`, `sub_ode_tendsto_ratio_one_sub`: near-$s = 1$
   monotonicity, `(3.20)` ($\widetilde{\mathfrak{M}}(s)/(1 - s) \to \infty$), and `(3.21)`
   ($\ell(s)/\widetilde{\mathfrak{M}}(s) \to 0$) from integrability of
   $(f \widetilde{\mathfrak{M}})^{-1}$.
4. `phiFunc_rpow_le_const_mul_deriv`: power-law estimate `(3.29)` with $\nu = (a + 1)/(a + 2)$.
5. `limitMMap_eq_of_sub_ode_integrable`: uniqueness of positive `(3.10b)` solutions
   vanishing at $s = 1$ with $(f \widetilde{\mathfrak{M}})^{-1} \in L^1$.

## Source correspondence

- `ms.tex`: Section 3.3 (--
  , `ms.tex:794-858`).

## Formalization Notes

None in this module; `(3.20)` and `(3.21)` are proved directly via monotonicity and integral
tail bounds without L'H\^opital's rule.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section OrbitComparison

/-- Backward Gr\"onwall uniqueness for ordered positive solutions of `(3.10b)` matching at the
right endpoint `b₀` of a compact subinterval `[a₀, b₀] ⊆ (s_{-∞}, 1)`. -/
theorem eqOn_of_phi_ode_eq_at_right {D f : ℝ → ℝ} {a b κ lam γ v a₀ b₀ m_lo : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hab : a₀ ≤ b₀) (ha₀ : sMinusInf f lam < a₀) (hb₀ : b₀ < 1) (hm_lo : 0 < m_lo)
    {M₁ M₂ : ℝ → ℝ} (hcont₁ : ContinuousOn M₁ (Icc a₀ b₀)) (hcont₂ : ContinuousOn M₂ (Icc a₀ b₀))
    (hbd : ∀ r ∈ Icc a₀ b₀, m_lo ≤ M₁ r ∧ M₁ r ≤ M₂ r ∧ M₂ r < 1)
    (hode₁ : ∀ r ∈ Ioo a₀ b₀,
      HasDerivAt (fun s ↦ phiFunc D (M₁ s)) ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M₁ r)) r)
    (hode₂ : ∀ r ∈ Ioo a₀ b₀,
      HasDerivAt (fun s ↦ phiFunc D (M₂ s)) ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M₂ r)) r)
    (heq : M₁ b₀ = M₂ b₀) : EqOn M₁ M₂ (Icc a₀ b₀) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have ha₀_oc : a₀ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans ha₀, hab.trans hb₀.le⟩
  have hfa₀_pos : 0 < f a₀ := hf.base.pos a₀ ha₀_oc
  have hm_lo_oo : m_lo ∈ Ioo 0 1 := ⟨hm_lo, (hbd a₀ ⟨le_rfl, hab⟩).1.trans_lt
    ((hbd a₀ ⟨le_rfl, hab⟩).2.1.trans_lt (hbd a₀ ⟨le_rfl, hab⟩).2.2)⟩
  have hmD_pos : 0 < m_lo * D m_lo := mul_pos hm_lo (hD.pos m_lo hm_lo_oo)
  let C : ℝ := (v ^ 2 / (γ * f a₀)) * (m_lo * D m_lo)⁻¹
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (sq_nonneg v) (mul_pos hγ hfa₀_pos).le)
    (inv_nonneg.mpr hmD_pos.le)
  let h : ℝ → ℝ := fun r ↦ (phiFunc D (M₂ r) - phiFunc D (M₁ r)) * Real.exp (C * r)
  have hcont_h : ContinuousOn h (Icc a₀ b₀) :=
    ((hD.continuousOn_phiFunc.comp hcont₂ fun r hr ↦
        ⟨hm_lo.le.trans ((hbd r hr).1.trans (hbd r hr).2.1), (hbd r hr).2.2⟩).sub
      (hD.continuousOn_phiFunc.comp hcont₁ fun r hr ↦
        ⟨hm_lo.le.trans (hbd r hr).1, (hbd r hr).2.1.trans_lt (hbd r hr).2.2⟩)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hmono : MonotoneOn h (Icc a₀ b₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a₀ b₀) hcont_h (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      have hdiff := (hode₂ r hr).sub (hode₁ r hr)
      have hexp : HasDerivAt (fun s ↦ Real.exp (C * s)) (C * Real.exp (C * r)) r :=
        ((Real.hasDerivAt_exp (C * r)).comp r
          (by simpa using (hasDerivAt_id r).const_mul C)).congr_deriv (mul_comm _ _)
      exact (hdiff.mul hexp).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr_cc : r ∈ Icc a₀ b₀ := Ioo_subset_Icc_self hr
      have hdiff := (hode₂ r hr).sub (hode₁ r hr)
      have hexp : HasDerivAt (fun s ↦ Real.exp (C * s)) (C * Real.exp (C * r)) r :=
        ((Real.hasDerivAt_exp (C * r)).comp r
          (by simpa using (hasDerivAt_id r).const_mul C)).congr_deriv (mul_comm _ _)
      have h_der : HasDerivAt h
          (((v ^ 2 / (γ * f r) * (ell f lam γ r - M₂ r) -
              v ^ 2 / (γ * f r) * (ell f lam γ r - M₁ r)) +
            C * (phiFunc D (M₂ r) - phiFunc D (M₁ r))) * Real.exp (C * r)) r :=
        (hdiff.mul hexp).congr_deriv (by simp only [Pi.sub_apply]; ring)
      rw [h_der.deriv]
      refine mul_nonneg ?_ (Real.exp_pos (C * r)).le
      have hm1_ico : M₁ r ∈ Ico 0 1 :=
        ⟨hm_lo.le.trans (hbd r hr_cc).1, (hbd r hr_cc).2.1.trans_lt (hbd r hr_cc).2.2⟩
      have hm2_ico : M₂ r ∈ Ico 0 1 :=
        ⟨hm_lo.le.trans ((hbd r hr_cc).1.trans (hbd r hr_cc).2.1), (hbd r hr_cc).2.2⟩
      have hΦ1_pos : 0 < phiFunc D (M₁ r) :=
        phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ hm1_ico
          (hm_lo.trans_le (hbd r hr_cc).1)
      have hΦ_le : phiFunc D (M₁ r) ≤ phiFunc D (M₂ r) :=
        hD.strictMonoOn_phiFunc.monotoneOn hm1_ico hm2_ico (hbd r hr_cc).2.1
      have hM_sub : M₂ r - M₁ r ≤ (m_lo * D m_lo)⁻¹ * (phiFunc D (M₂ r) - phiFunc D (M₁ r)) := by
        have h1 := hD.phiInv_sub_le hΦ1_pos hΦ_le
        rw [hD.phiInv_phiFunc hm2_ico, hD.phiInv_phiFunc hm1_ico] at h1
        have hmD_le : m_lo * D m_lo ≤ M₁ r * D (M₁ r) := mul_le_mul (hbd r hr_cc).1
          (hD.monotoneOn (Ioo_subset_Ico_self hm_lo_oo) hm1_ico (hbd r hr_cc).1)
          (hD.pos m_lo hm_lo_oo).le (hm_lo.le.trans (hbd r hr_cc).1)
        exact h1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hmD_pos hmD_le)
          (sub_nonneg.mpr hΦ_le))
      have hf_ge : f a₀ ≤ f r := hf.base.monotoneOn ⟨ha₀_oc.1.le, ha₀_oc.2⟩
        ⟨(ha₀_oc.1.trans_le hr_cc.1).le, hr_cc.2.trans hb₀.le⟩ hr_cc.1
      have hk_le : v ^ 2 / (γ * f r) ≤ v ^ 2 / (γ * f a₀) :=
        div_le_div_of_nonneg_left (sq_nonneg v) (mul_pos hγ hfa₀_pos)
          (mul_le_mul_of_nonneg_left hf_ge hγ.le)
      have hbound : (v ^ 2 / (γ * f r)) * (M₂ r - M₁ r) ≤
          C * (phiFunc D (M₂ r) - phiFunc D (M₁ r)) := calc
        (v ^ 2 / (γ * f r)) * (M₂ r - M₁ r)
            ≤ (v ^ 2 / (γ * f a₀)) * (M₂ r - M₁ r) :=
              mul_le_mul_of_nonneg_right hk_le (sub_nonneg.mpr (hbd r hr_cc).2.1)
        _ ≤ (v ^ 2 / (γ * f a₀)) * ((m_lo * D m_lo)⁻¹ * (phiFunc D (M₂ r) - phiFunc D (M₁ r))) :=
              mul_le_mul_of_nonneg_left hM_sub (div_nonneg (sq_nonneg v) (mul_pos hγ hfa₀_pos).le)
        _ = C * (phiFunc D (M₂ r) - phiFunc D (M₁ r)) := by dsimp [C]; ring
      have heq_sub : (v ^ 2 / (γ * f r) * (ell f lam γ r - M₂ r) -
          v ^ 2 / (γ * f r) * (ell f lam γ r - M₁ r)) =
          -(v ^ 2 / (γ * f r) * (M₂ r - M₁ r)) := by ring
      rw [heq_sub]; linarith
  intro r hr
  have hle0 : h r ≤ 0 := by
    have h1 := hmono hr ⟨hab, le_rfl⟩ hr.2
    dsimp only [h] at h1
    rw [heq, sub_self, zero_mul] at h1
    exact h1
  have hnn : 0 ≤ h r := by
    have hm1_ico : M₁ r ∈ Ico 0 1 :=
      ⟨hm_lo.le.trans (hbd r hr).1, (hbd r hr).2.1.trans_lt (hbd r hr).2.2⟩
    have hm2_ico : M₂ r ∈ Ico 0 1 :=
      ⟨hm_lo.le.trans ((hbd r hr).1.trans (hbd r hr).2.1), (hbd r hr).2.2⟩
    exact mul_nonneg (sub_nonneg.mpr (hD.strictMonoOn_phiFunc.monotoneOn
      hm1_ico hm2_ico (hbd r hr).2.1)) (Real.exp_pos _).le
  have hΦ_eq : phiFunc D (M₁ r) = phiFunc D (M₂ r) := by
    have hz : (phiFunc D (M₂ r) - phiFunc D (M₁ r)) * Real.exp (C * r) = 0 := le_antisymm hle0 hnn
    rw [mul_eq_zero] at hz
    linarith [hz.resolve_right (Real.exp_pos _).ne']
  exact hD.strictMonoOn_phiFunc.injOn
    ⟨hm_lo.le.trans (hbd r hr).1, (hbd r hr).2.1.trans_lt (hbd r hr).2.2⟩
    ⟨hm_lo.le.trans ((hbd r hr).1.trans (hbd r hr).2.1), (hbd r hr).2.2⟩ hΦ_eq

/-- Strict upper comparison `(3.23)` against every regularized solution $\mathfrak{M}^\varepsilon$:
any continuous positive solution of `(3.10b)` on `(s₀, 1)` with $\widetilde{\mathfrak{M}}(1) = 0$
satisfies $\widetilde{\mathfrak{M}}(r) < \mathfrak{M}^\varepsilon(r)$ on $[s_0, 1]$. -/
theorem sub_ode_lt_epsMMap {D f : ℝ → ℝ} {a b κ lam γ v s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₀ : s₀ ∈ Ico (sMinusInf f lam) 1) {M_sub : ℝ → ℝ}
    (hcont : ContinuousOn M_sub (Icc s₀ 1)) (hmem : ∀ r ∈ Icc s₀ 1, M_sub r ∈ Ico (0 : ℝ) 1)
    (hone : M_sub 1 = 0)
    (hode : ∀ r ∈ Ioo s₀ 1,
      HasDerivAt (fun s ↦ phiFunc D (M_sub s)) ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r)) r)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ r ∈ Icc s₀ 1, M_sub r < epsMMap D f lam γ v ε r := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  intro r hr
  by_contra hle; push Not at hle
  let Z : Set ℝ := {s ∈ Icc s₀ 1 | epsMMap D f lam γ v ε s ≤ M_sub s}
  have heps_cont : ContinuousOn (epsMMap D f lam γ v ε) (Icc s₀ 1) :=
    (epsMMap_continuousOn hD hf hreg hv hε).mono (Icc_subset_Icc_left hs₀.1)
  have hZ_cl : IsClosed Z := by
    convert (hcont.sub heps_cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := (0 : ℝ))) using 1
    ext s; simp [Z]
  let s₁ := sSup Z
  have hs₁_Z : s₁ ∈ Z := hZ_cl.csSup_mem ⟨r, hr, hle⟩ ⟨1, fun _ h ↦ h.1.2⟩
  have hs₁_lt : s₁ < 1 := lt_of_le_of_ne hs₁_Z.1.2 fun h1 ↦ by
    have := hs₁_Z.2
    rw [h1, epsMMap_one hD hf hreg hv hε, hone] at this
    linarith [hε.1]
  have hlt_right : ∀ ρ ∈ Ioc s₁ 1, M_sub ρ < epsMMap D f lam γ v ε ρ := fun ρ hρ ↦ by
    by_contra hge; push Not at hge
    exact (le_csSup (⟨1, fun _ q ↦ q.1.2⟩ : BddAbove Z)
      ⟨⟨hs₁_Z.1.1.trans hρ.1.le, hρ.2⟩, hge⟩).not_gt hρ.1
  have hpos_right : ∀ ρ ∈ Ioo s₁ 1, 0 < epsMMap D f lam γ v ε ρ := fun ρ hρ ↦
    (hmem ρ ⟨hs₁_Z.1.1.trans hρ.1.le, hρ.2.le⟩).1.trans_lt (hlt_right ρ ⟨hρ.1, hρ.2.le⟩)
  have hm_eq : epsMMap D f lam γ v ε s₁ = M_sub s₁ := by
    refine le_antisymm hs₁_Z.2 ?_
    have hle_nhds : 𝓝[>] s₁ ≤ 𝓝[Icc s₀ 1] s₁ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi s₁) (Iio_mem_nhds hs₁_lt))
      fun ρ hρ ↦ ⟨hs₁_Z.1.1.trans hρ.1.le, hρ.2.le⟩)
    exact le_of_tendsto_of_tendsto ((hcont s₁ hs₁_Z.1).tendsto.mono_left hle_nhds)
      ((heps_cont s₁ hs₁_Z.1).tendsto.mono_left hle_nhds)
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi s₁) (Iio_mem_nhds hs₁_lt))
        fun ρ hρ ↦ (hlt_right ρ ⟨hρ.1, hρ.2.le⟩).le)
  have hIε := epsMMap_integral_eq hD hf hreg hv hε ⟨hs₀.1.trans hs₁_Z.1.1, hs₁_Z.1.2⟩ hpos_right
  have hI_sub : phiFunc D (M_sub s₁) =
      (v ^ 2 / γ) * ∫ ρ in s₁..1, (M_sub ρ - ell f lam γ ρ) / f ρ := by
    have hsub : Icc s₁ 1 ⊆ Icc s₀ 1 := fun _ hρ ↦ ⟨hs₁_Z.1.1.trans hρ.1, hρ.2⟩
    have hsub_oc : Icc s₁ 1 ⊆ Ioc 0 1 := fun _ hρ ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans (hsub hρ).1), hρ.2⟩
    have hΦ_cont : ContinuousOn (fun ρ ↦ phiFunc D (M_sub ρ)) (Icc s₁ 1) :=
      hD.continuousOn_phiFunc.comp (hcont.mono hsub) fun ρ hρ ↦ hmem ρ (hsub hρ)
    let g : ℝ → ℝ := fun ρ ↦ (v ^ 2 / (γ * f ρ)) * (ell f lam γ ρ - M_sub ρ)
    have hg_cont : ContinuousOn g (Icc s₁ 1) :=
      (continuousOn_const.div (continuousOn_const.mul (hf.base.continuousOn.mono
        (hsub_oc.trans Ioc_subset_Icc_self))) fun ρ hρ ↦
          (mul_pos hγ (hf.base.pos ρ (hsub_oc hρ))).ne').mul
        (((hf.base.continuousOn_ell lam γ).mono hsub_oc).sub (hcont.mono hsub))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₁_lt.le hΦ_cont
      (fun ρ hρ ↦ hode ρ ⟨hs₁_Z.1.1.trans_lt hρ.1, hρ.2⟩)
      ((uIcc_of_le hs₁_lt.le).symm ▸ hg_cont).intervalIntegrable
    rw [hone, phiFunc_zero, zero_sub] at hFTC
    have hneg : ∫ ρ in s₁..1, g ρ =
        -((v ^ 2 / γ) * ∫ ρ in s₁..1, (M_sub ρ - ell f lam γ ρ) / f ρ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun ρ _ ↦ by dsimp only [g]; ring
    linarith
  have hi_eps : IntervalIntegrable (fun ρ ↦ (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ)
      volume s₁ 1 := by
    have hsub : Icc s₁ 1 ⊆ Icc s₀ 1 := fun _ hρ ↦ ⟨hs₁_Z.1.1.trans hρ.1, hρ.2⟩
    have hsub_oc : Icc s₁ 1 ⊆ Ioc 0 1 := fun _ hρ ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans (hsub hρ).1), hρ.2⟩
    exact ((uIcc_of_le hs₁_lt.le).symm ▸ (((heps_cont.mono (Icc_subset_Icc_left hs₁_Z.1.1)).sub
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne')).intervalIntegrable
  have hi_sub : IntervalIntegrable (fun ρ ↦ (M_sub ρ - ell f lam γ ρ) / f ρ) volume s₁ 1 := by
    have hsub : Icc s₁ 1 ⊆ Icc s₀ 1 := fun _ hρ ↦ ⟨hs₁_Z.1.1.trans hρ.1, hρ.2⟩
    have hsub_oc : Icc s₁ 1 ⊆ Ioc 0 1 := fun _ hρ ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans (hsub hρ).1), hρ.2⟩
    exact ((uIcc_of_le hs₁_lt.le).symm ▸ (((hcont.mono hsub).sub
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne')).intervalIntegrable
  have hle_int : ∫ ρ in s₁..1, (M_sub ρ - ell f lam γ ρ) / f ρ ≤
      ∫ ρ in s₁..1, (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ :=
    intervalIntegral.integral_mono_on hs₁_lt.le hi_sub hi_eps fun ρ hρ ↦ by
      have hf_pos : 0 < f ρ := hf.base.pos ρ
        ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans (hs₁_Z.1.1.trans hρ.1)), hρ.2⟩
      refine div_le_div_of_nonneg_right ?_ hf_pos.le
      rcases eq_or_lt_of_le hρ.1 with rfl | hgt
      · linarith [hm_eq]
      · linarith [hlt_right ρ ⟨hgt, hρ.2⟩]
  have hΦ_pos : 0 < phiFunc D ε :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ ⟨hε.1.le, hε.2⟩ hε.1
  have hΦ_eq : phiFunc D (epsMMap D f lam γ v ε s₁) = phiFunc D (M_sub s₁) := by rw [hm_eq]
  have hmul := mul_le_mul_of_nonneg_left hle_int (div_nonneg (sq_nonneg v) hγ.le)
  linarith

/-- Upper comparison against $\mathfrak{M} = \lim_{\varepsilon \searrow 0}
\mathfrak{M}^\varepsilon$: $\widetilde{\mathfrak{M}}(r) \le \mathfrak{M}(r)$ on $[s_0, 1]$. -/
theorem sub_ode_le_limitMMap {D f : ℝ → ℝ} {a b κ lam γ v s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₀ : s₀ ∈ Ico (sMinusInf f lam) 1) {M_sub : ℝ → ℝ}
    (hcont : ContinuousOn M_sub (Icc s₀ 1)) (hmem : ∀ r ∈ Icc s₀ 1, M_sub r ∈ Ico (0 : ℝ) 1)
    (hone : M_sub 1 = 0)
    (hode : ∀ r ∈ Ioo s₀ 1,
      HasDerivAt (fun s ↦ phiFunc D (M_sub s))
        ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r)) r) :
    ∀ r ∈ Icc s₀ 1, M_sub r ≤ limitMMap D f lam γ v r := by
  intro r hr
  rw [limitMMap_apply]
  refine le_csInf ⟨epsMMap D f lam γ v (1 / 2) r, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨ε, hε, rfl⟩
  exact (sub_ode_lt_epsMMap hD hf hreg hv hs₀ hcont hmem hone hode hε r hr).le

/-- Near $s = 1$, any positive solution $\widetilde{\mathfrak{M}}$ of `(3.10b)` with
$\widetilde{\mathfrak{M}}(1) = 0$ stays strictly above $\ell(s)$ and is strictly decreasing. -/
theorem sub_ode_strict_above_ell_near_one {D f : ℝ → ℝ} {a b κ lam γ v s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hs₀ : s₀ ∈ Ico (sMinusInf f lam) 1) {M_sub : ℝ → ℝ}
    (hcont : ContinuousOn M_sub (Icc s₀ 1)) (hmem : ∀ r ∈ Icc s₀ 1, M_sub r ∈ Ico (0 : ℝ) 1)
    (hpos : ∀ r ∈ Ioo s₀ 1, 0 < M_sub r) (hone : M_sub 1 = 0)
    (hode : ∀ r ∈ Ioo s₀ 1,
      HasDerivAt (fun s ↦ phiFunc D (M_sub s))
        ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r)) r) :
    ∃ r₁ ∈ Ioo (max s₀ (sM f lam)) 1,
      (∀ r ∈ Ico r₁ 1, ell f lam γ r < M_sub r) ∧ AntitoneOn M_sub (Icc r₁ 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let s_a := max s₀ (sM f lam)
  have hs_a_lt : s_a < 1 := max_lt hs₀.2 hf.sM_mem_Ioo.2
  have hex : ∃ r₁ ∈ Ioo s_a 1, ell f lam γ r₁ < M_sub r₁ := by
    by_contra hnot; push Not at hnot
    let r_mid := (s_a + 1) / 2
    have hr_mid_gt : s_a < r_mid := by dsimp [r_mid]; linarith
    have hr_mid_lt : r_mid < 1 := by dsimp [r_mid]; linarith
    have hΦ_mono : MonotoneOn (fun r ↦ phiFunc D (M_sub r)) (Icc r_mid 1) := by
      have hsub : Icc r_mid 1 ⊆ Icc s₀ 1 :=
        fun _ hr ↦ ⟨(le_max_left s₀ _).trans (hr_mid_gt.le.trans hr.1), hr.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc r_mid 1)
        (hD.continuousOn_phiFunc.comp (hcont.mono hsub) fun r hr ↦ hmem r (hsub hr))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hode r ⟨(le_max_left s₀ _).trans_lt (hr_mid_gt.trans hr.1),
            hr.2⟩).differentiableAt.differentiableWithinAt)
        fun r hr ↦ by
          rw [interior_Icc] at hr
          have hr_sa : r ∈ Ioo s_a 1 := ⟨hr_mid_gt.trans hr.1, hr.2⟩
          have hr_oo : r ∈ Ioo s₀ 1 := ⟨(le_max_left s₀ _).trans_lt hr_sa.1, hr_sa.2⟩
          rw [(hode r hr_oo).deriv]
          have hf_pos := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hr_oo.1),
            hr_oo.2.le⟩
          exact mul_nonneg (div_nonneg (sq_nonneg v) (mul_pos hγ hf_pos).le)
            (sub_nonneg.mpr (hnot r hr_sa))
    have hΦ_le := hΦ_mono ⟨le_rfl, hr_mid_lt.le⟩ ⟨hr_mid_lt.le, le_rfl⟩ hr_mid_lt.le
    dsimp only at hΦ_le
    rw [hone, phiFunc_zero] at hΦ_le
    have hr_mid_oo : r_mid ∈ Ioo s₀ 1 := ⟨(le_max_left s₀ _).trans_lt hr_mid_gt, hr_mid_lt⟩
    have hΦ_pos : 0 < phiFunc D (M_sub r_mid) :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩
        (hmem r_mid (Ioo_subset_Icc_self hr_mid_oo)) (hpos r_mid hr_mid_oo)
    linarith
  obtain ⟨r₁, hr₁_oo, hr₁_above⟩ := hex
  have habove : ∀ r ∈ Ico r₁ 1, ell f lam γ r < M_sub r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_gt; · exact hr₁_above
    by_contra hle; push Not at hle
    have hsub : Icc r₁ r ⊆ Icc s₀ 1 := fun _ hρ ↦
      ⟨(le_max_left s₀ _).trans (hr₁_oo.1.le.trans hρ.1), hρ.2.trans hr.2.le⟩
    have hsub_oc : Icc r₁ r ⊆ Ioc 0 1 := fun _ hρ ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans (hsub hρ).1), (hsub hρ).2⟩
    let Z : Set ℝ := {ρ ∈ Icc r₁ r | M_sub ρ ≤ ell f lam γ ρ}
    have hZ_cl : IsClosed Z := by
      convert ((hcont.mono hsub).sub ((hf.base.continuousOn_ell lam γ).mono
        hsub_oc)).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ))) using 1
      ext ρ; simp [Z]
    let r₃ := sInf Z
    have hr₃_Z : r₃ ∈ Z := hZ_cl.csInf_mem ⟨r, ⟨hr_gt.le, le_rfl⟩, hle⟩ ⟨r₁, fun _ h ↦ h.1.1⟩
    have hr₃_gt : r₁ < r₃ := lt_of_le_of_ne hr₃_Z.1.1 fun h ↦ by linarith [h ▸ hr₃_Z.2, hr₁_above]
    have hlt_left : ∀ ρ ∈ Ico r₁ r₃, ell f lam γ ρ < M_sub ρ := fun ρ hρ ↦ by
      by_contra hge; push Not at hge
      exact hρ.2.not_ge (csInf_le ⟨r₁, fun _ q ↦ q.1.1⟩ ⟨⟨hρ.1, hρ.2.le.trans hr₃_Z.1.2⟩, hge⟩)
    have hr₃_eq : M_sub r₃ = ell f lam γ r₃ := by
      refine le_antisymm hr₃_Z.2 ?_
      have hle_nhds : 𝓝[<] r₃ ≤ 𝓝[Icc r₁ r] r₃ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Iio r₃) (Ioi_mem_nhds hr₃_gt))
        fun ρ hρ ↦ ⟨hρ.2.le, hρ.1.le.trans hr₃_Z.1.2⟩)
      exact sub_nonneg.mp (ge_of_tendsto
        (((hcont.mono hsub).sub ((hf.base.continuousOn_ell lam γ).mono hsub_oc) r₃
          hr₃_Z.1).tendsto.mono_left hle_nhds)
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iio r₃) (Ioi_mem_nhds hr₃_gt))
          fun ρ hρ ↦ sub_nonneg.mpr (hlt_left ρ ⟨hρ.2.le, hρ.1⟩).le))
    have hr₃_oo : r₃ ∈ Ioo s₀ 1 := ⟨(le_max_left s₀ _).trans_lt (hr₁_oo.1.trans hr₃_gt),
      hr₃_Z.1.2.trans_lt hr.2⟩
    have hm₃_oo : M_sub r₃ ∈ Ioo 0 1 := ⟨hpos r₃ hr₃_oo, (hmem r₃ (Ioo_subset_Icc_self hr₃_oo)).2⟩
    have hΦ₃_pos : 0 < phiFunc D (M_sub r₃) :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self hm₃_oo)
        hm₃_oo.1
    have hM_der : HasDerivAt M_sub 0 r₃ := by
      have hcomp := (hD.hasDerivAt_phiInv hΦ₃_pos).comp r₃ (hode r₃ hr₃_oo)
      refine (hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hr₃_oo.1 hr₃_oo.2)
        fun ρ hρ ↦ (hD.phiInv_phiFunc (hmem ρ (Ioo_subset_Icc_self hρ))).symm)).congr_deriv ?_
      rw [hr₃_eq, sub_self, mul_zero, mul_zero]
    have hr₃_01 : r₃ ∈ Ioo (0 : ℝ) 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hr₃_oo.1),
      hr₃_oo.2⟩
    have hell_der : HasDerivAt (ell f lam γ) (γ⁻¹ * (lam / f r₃ - 1)) r₃ :=
      (hf.base.hasDerivWithinAt_ell lam γ (Ioo_subset_Ioc_self hr₃_01)).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hr₃_01.1 hr₃_01.2) Ioo_subset_Ioc_self)
    have hf_gt_lam : lam < f r₃ := by
      rw [← hf.f_sM]
      exact hf.base.strictMonoOn ⟨hf.sM_mem_Ioo.1.le, hf.sM_mem_Ioo.2.le⟩
        ⟨hr₃_01.1.le, hr₃_01.2.le⟩ ((le_max_right s₀ (sM f lam)).trans_lt (hr₁_oo.1.trans hr₃_gt))
    have hell_neg : γ⁻¹ * (lam / f r₃ - 1) < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hγ)
      (sub_neg.mpr ((div_lt_one (hf.base.pos r₃ (Ioo_subset_Ioc_self hr₃_01))).mpr hf_gt_lam))
    have hsub_der : HasDerivAt (fun ρ ↦ M_sub ρ - ell f lam γ ρ)
        (-(γ⁻¹ * (lam / f r₃ - 1))) r₃ :=
      (hM_der.sub hell_der).congr_deriv (zero_sub _)
    obtain ⟨u, ⟨hu_sl, hu_gt⟩, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hsub_der).mono_left
      (nhdsWithin_mono r₃ fun _ (ht : _ ∈ Iio r₃) ↦ ne_of_lt ht)).eventually
      (Ioi_mem_nhds (neg_pos.mpr hell_neg)) |>.and (Ioo_mem_nhdsLT hr₃_gt) |>.and
      self_mem_nhdsWithin).exists
    rw [slope_def_field, hr₃_eq, sub_self, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
    have hlt_u : M_sub u < ell f lam γ u := by nlinarith [sub_neg.mpr hu_lt]
    exact (hlt_left u ⟨hu_gt.1.le, hu_lt⟩).not_gt hlt_u
  have hanti : AntitoneOn M_sub (Icc r₁ 1) := by
    have hsub : Icc r₁ 1 ⊆ Icc s₀ 1 := fun _ hr ↦
      ⟨(le_max_left s₀ _).trans (hr₁_oo.1.le.trans hr.1), hr.2⟩
    have hΦ_anti : AntitoneOn (fun r ↦ phiFunc D (M_sub r)) (Icc r₁ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r₁ 1)
        (hD.continuousOn_phiFunc.comp (hcont.mono hsub) fun r hr ↦ hmem r (hsub hr))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hode r ⟨(le_max_left s₀ _).trans_lt (hr₁_oo.1.trans hr.1),
            hr.2⟩).differentiableAt.differentiableWithinAt)
        fun r hr ↦ by
          rw [interior_Icc] at hr
          have hr_oo : r ∈ Ioo s₀ 1 := ⟨(le_max_left s₀ _).trans_lt (hr₁_oo.1.trans hr.1), hr.2⟩
          rw [(hode r hr_oo).deriv]
          have hf_pos := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hr_oo.1),
            hr_oo.2.le⟩
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg v) (mul_pos hγ hf_pos).le)
            (sub_nonpos.mpr (habove r ⟨hr.1.le, hr.2⟩).le)
    intro x hx y hy hxy
    exact (hD.strictMonoOn_phiFunc.le_iff_le (hmem y (hsub hy)) (hmem x (hsub hx))).mp
      (hΦ_anti hx hy hxy)
  exact ⟨r₁, hr₁_oo, habove, hanti⟩

/-- Equations `(3.20)` and `(3.21)` from integrability of $(f \widetilde{\mathfrak{M}})^{-1}$:
$(1 - r)/\widetilde{\mathfrak{M}}(r) \to 0$, slope
$\widetilde{\mathfrak{M}}(r)/(r - 1) \to -\infty$, and
$\ell(r)/\widetilde{\mathfrak{M}}(r) \to 0$ as $r \nearrow 1$. -/
theorem sub_ode_tendsto_ratio_one_sub {D f : ℝ → ℝ} {a b κ lam γ v s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hs₀ : s₀ ∈ Ico (sMinusInf f lam) 1) {M_sub : ℝ → ℝ}
    (hcont : ContinuousOn M_sub (Icc s₀ 1)) (hmem : ∀ r ∈ Icc s₀ 1, M_sub r ∈ Ico (0 : ℝ) 1)
    (hpos : ∀ r ∈ Ioo s₀ 1, 0 < M_sub r) (hone : M_sub 1 = 0)
    (hode : ∀ r ∈ Ioo s₀ 1,
      HasDerivAt (fun s ↦ phiFunc D (M_sub s)) ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r)) r)
    (hint : IntegrableOn (fun ρ ↦ (f ρ * M_sub ρ)⁻¹) (Ioo s₀ 1)) :
    Tendsto (fun r ↦ (1 - r) / M_sub r) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun r ↦ (M_sub r - M_sub 1) / (r - 1)) (𝓝[<] 1) atBot ∧
      Tendsto (fun r ↦ ell f lam γ r / M_sub r) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨r₁, hr₁_oo, _, hanti⟩ :=
    sub_ode_strict_above_ell_near_one hD hf hreg hs₀ hcont hmem hpos hone hode
  have hr₁_gt : s₀ < r₁ := (le_max_left s₀ _).trans_lt hr₁_oo.1
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * M_sub ρ)⁻¹
  have hint_r₁ : Integrable ((Ioo r₁ 1).indicator φ) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (hint.mono_set (Ioo_subset_Ioo_left hr₁_gt.le))
  have hvol : Tendsto (fun r ↦ volume (Ioo r 1)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hsub0 : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] 1) (𝓝 0) := by
      simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio 1) (a := 1)))
    have hz : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    exact (hz ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hsub0).congr fun r ↦
      (Real.volume_Ioo (a := r) (b := 1)).symm
  have htail : Tendsto (fun r ↦ ∫ ρ in Ioo r 1, φ ρ) (𝓝[<] 1) (𝓝 0) := by
    have hset := hint_r₁.tendsto_setIntegral_nhds_zero hvol
    refine hset.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁_oo.2) fun r hr ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [Set.indicator_of_mem (s := Ioo r₁ 1) ⟨hr.1.trans hρ.1, hρ.2⟩]
  have hf1_pos : 0 < f 1 := hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩
  have hbound : ∀ r ∈ Ioo r₁ 1, 0 ≤ (1 - r) / M_sub r ∧
      (1 - r) / M_sub r ≤ (2 * f 1) * ∫ ρ in Ioo r 1, φ ρ := fun r hr ↦ by
    have hr_oo : r ∈ Ioo s₀ 1 := ⟨hr₁_gt.trans hr.1, hr.2⟩
    have hm_pos : 0 < M_sub r := hpos r hr_oo
    refine ⟨div_nonneg (sub_pos.mpr hr.2).le hm_pos.le, ?_⟩
    let r' := (r + 1) / 2
    have hr_lt_r' : r < r' := by dsimp [r']; linarith [hr.2]
    have hr'_lt_1 : r' < 1 := by dsimp [r']; linarith [hr.2]
    have hIoo_sub : Ioo r r' ⊆ Ioo r 1 := Ioo_subset_Ioo_right hr'_lt_1.le
    have hφ_nn : ∀ ρ ∈ Ioo r 1, 0 ≤ φ ρ := fun ρ hρ ↦ inv_nonneg.mpr (mul_nonneg
      (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt (hr₁_gt.trans
        (hr.1.trans hρ.1))), hρ.2.le⟩).le
      (hpos ρ ⟨hr₁_gt.trans (hr.1.trans hρ.1), hρ.2⟩).le)
    have h_int_sub : ∫ ρ in Ioo r r', φ ρ ≤ ∫ ρ in Ioo r 1, φ ρ :=
      setIntegral_mono_set (hint.mono_set (Ioo_subset_Ioo_left hr_oo.1.le))
        (ae_restrict_of_forall_mem measurableSet_Ioo hφ_nn) (Eventually.of_forall hIoo_sub)
    have hconst_le : ∫ _ in Ioo r r', (f 1 * M_sub r)⁻¹ ≤ ∫ ρ in Ioo r r', φ ρ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        ((hint.mono_set (Ioo_subset_Ioo_left hr_oo.1.le)).mono_set hIoo_sub)
        measurableSet_Ioo fun ρ hρ ↦ ?_
      have hρ_oo : ρ ∈ Ioo s₀ 1 := ⟨hr_oo.1.trans hρ.1, (hρ.2.trans hr'_lt_1)⟩
      have hf_pos : 0 < f ρ := hf.base.pos ρ
        ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hρ_oo.1), hρ_oo.2.le⟩
      have hf_le : f ρ ≤ f 1 := hf.base.monotoneOn
        ⟨(hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hρ_oo.1)).le, hρ_oo.2.le⟩
        ⟨zero_le_one, le_rfl⟩ hρ_oo.2.le
      have hm_le : M_sub ρ ≤ M_sub r :=
        hanti ⟨hr.1.le, hr.2.le⟩ ⟨hr.1.le.trans hρ.1.le, (hρ.2.trans hr'_lt_1).le⟩ hρ.1.le
      exact inv_anti₀ (mul_pos hf_pos (hpos ρ hρ_oo)) (mul_le_mul hf_le hm_le (hpos ρ hρ_oo).le
        hf1_pos.le)
    have hconst_val : ∫ _ in Ioo r r', (f 1 * M_sub r)⁻¹ =
        ((1 - r) / M_sub r) / (2 * f 1) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hr_lt_r'.le, smul_eq_mul]
      dsimp [r']; field_simp [hf1_pos.ne', hm_pos.ne']; ring
    have hle_div : ((1 - r) / M_sub r) / (2 * f 1) ≤ ∫ ρ in Ioo r 1, φ ρ :=
      hconst_val ▸ hconst_le.trans h_int_sub
    exact ((div_le_iff₀ (mul_pos zero_lt_two hf1_pos)).mp hle_div).trans_eq (mul_comm _ _)
  have hratio_lim : Tendsto (fun r ↦ (1 - r) / M_sub r) (𝓝[<] 1) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * f 1)).mul htail)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₁_oo.2) fun r hr ↦ (hbound r hr).1)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₁_oo.2) fun r hr ↦ (hbound r hr).2)
  have hslope_lim : Tendsto (fun r ↦ (M_sub r - M_sub 1) / (r - 1)) (𝓝[<] 1) atBot := by
    have h_pos_ratio : Tendsto (fun r ↦ ((1 - r) / M_sub r)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hratio_lim,
        Filter.mem_of_superset (Ioo_mem_nhdsLT hr₁_oo.2) fun r hr ↦
          div_pos (sub_pos.mpr hr.2) (hpos r ⟨hr₁_gt.trans hr.1, hr.2⟩)⟩)
    refine (tendsto_neg_atBot_iff.mpr h_pos_ratio).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁_oo.2) fun r hr ↦ ?_)
    have hm_ne : M_sub r ≠ 0 := (hpos r ⟨hr₁_gt.trans hr.1, hr.2⟩).ne'
    have hr1_ne : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
    have hr_ne : r - 1 ≠ 0 := (sub_neg.mpr hr.2).ne
    dsimp only; rw [hone]; field_simp [hm_ne, hr1_ne, hr_ne]; ring
  let c₀ : ℝ := max (1 / 2) (sMinusInf f lam)
  have hc₀_gt0 : 0 < c₀ := lt_max_of_lt_left (by norm_num)
  have hc₀_lt1 : c₀ < 1 := max_lt (by norm_num) hf.sMinusInf_mem_Ioo_one.2
  have hsub_c0 : Icc c₀ 1 ⊆ Ioc 0 1 := fun _ hr ↦ ⟨hc₀_gt0.trans_le hr.1, hr.2⟩
  have hcont_ell' : ContinuousOn (fun r ↦ γ⁻¹ * (lam / f r - 1)) (Icc c₀ 1) :=
    continuousOn_const.mul ((continuousOn_const.div (hf.base.continuousOn.mono
      (hsub_c0.trans Ioc_subset_Icc_self)) fun r hr ↦ (hf.base.pos r (hsub_c0 hr)).ne').sub
      continuousOn_const)
  obtain ⟨r_max, _, hr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨c₀, left_mem_Icc.mpr hc₀_lt1.le⟩
    (ContinuousOn.abs hcont_ell')
  let C_ell := max 1 |γ⁻¹ * (lam / f r_max - 1)|
  have hell_ratio_lim : Tendsto (fun r ↦ ell f lam γ r / M_sub r) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C_ell)).mul hratio_lim)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hs₀.2 hc₀_lt1)) fun r hr ↦ ?_)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hs₀.2 hc₀_lt1)) fun r hr ↦ ?_)
    · have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 := ⟨hs₀.1.trans_lt ((le_max_left _ _).trans_lt hr.1),
        hr.2⟩
      exact div_nonneg (hf.ell_pos_on_Ioo (parameterRegime_iff.mp hreg).2.2.1 r hr_oo).le
        (hpos r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩).le
    · obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope (ell f lam γ)
        (fun ρ ↦ γ⁻¹ * (lam / f ρ - 1)) hr.2
        ((hf.base.continuousOn_ell lam γ).mono (fun ρ hρ ↦ hsub_c0 ⟨(le_max_right _ _).trans
          (hr.1.le.trans hρ.1), hρ.2⟩)) fun ρ hρ ↦ by
          have hρ_01 : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hc₀_gt0.trans_le ((le_max_right _ _).trans
            (hr.1.le.trans hρ.1.le)), hρ.2⟩
          exact (hf.base.hasDerivWithinAt_ell lam γ (Ioo_subset_Ioc_self hρ_01)).hasDerivAt
            (mem_of_superset (Ioo_mem_nhds hρ_01.1 hρ_01.2) Ioo_subset_Ioc_self)
      have hc_mem : c ∈ Icc c₀ 1 := ⟨(le_max_right _ _).trans (hr.1.le.trans hc_oo.1.le),
        hc_oo.2.le⟩
      have hell_abs : ell f lam γ r ≤ C_ell * (1 - r) := by
        have h_abs : |ell f lam γ 1 - ell f lam γ r| / (1 - r) ≤ C_ell := by
          have heq : |ell f lam γ 1 - ell f lam γ r| / (1 - r) =
              |γ⁻¹ * (lam / f c - 1)| := by
            rw [hc_eq, abs_div, abs_of_pos (sub_pos.mpr hr.2)]
          rw [heq]
          exact (hr_max hc_mem).trans (le_max_right _ _)
        rw [ell_one, zero_sub, abs_neg, abs_of_nonneg (hf.ell_pos_on_Ioo
          (parameterRegime_iff.mp hreg).2.2.1 r ⟨hs₀.1.trans_lt ((le_max_left _ _).trans_lt hr.1),
          hr.2⟩).le, div_le_iff₀ (sub_pos.mpr hr.2)] at h_abs
        exact h_abs
      have hm_pos : 0 < M_sub r := hpos r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
      calc ell f lam γ r / M_sub r ≤ (C_ell * (1 - r)) / M_sub r :=
            div_le_div_of_nonneg_right hell_abs hm_pos.le
        _ = C_ell * ((1 - r) / M_sub r) := by ring
  exact ⟨hratio_lim, hslope_lim, hell_ratio_lim⟩

/-- Exponent growth estimate `(3.29)`: for `ν = (a + 1) / (a + 2)` and any
`η ∈ (0, 1)`, there exists `C₂ > 0` such that `Φ(m) ^ ν ≤ C₂ * (m * D m)` for all
`m ∈ Ioc 0 (1 - η)`. -/
theorem phiFunc_rpow_le_const_mul_deriv {D : ℝ → ℝ} {a b η : ℝ}
    (hD : DiffusionAssump D a b) (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ C₂ > (0 : ℝ), ∀ m ∈ Ioc 0 (1 - η),
      (phiFunc D m) ^ ((a + 1) / (a + 2)) ≤ C₂ * (m * D m) := by
  let ν : ℝ := (a + 1) / (a + 2)
  have ha1_pos : 0 < a + 1 := by linarith [hD.one_lt_a]
  have ha2_pos : 0 < a + 2 := by linarith [hD.one_lt_a]
  have hν_pos : 0 < ν := div_pos ha1_pos ha2_pos
  obtain ⟨L₀, hL₀_pos, hlim⟩ := hD.tendsto_zero_ratio
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (inter_mem (Iio_mem_nhds (lt_add_one L₀))
      (Ioi_mem_nhds (half_lt_self hL₀_pos))))
  let m₀ := min ((1 - η) / 2) (δ / 2)
  have hm₀_pos : 0 < m₀ := lt_min (half_pos (sub_pos.mpr hη.2)) (half_pos hδ_pos)
  have hm₀_lt : m₀ < 1 - η := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hη.2))
  have hm₀_lt1 : m₀ < 1 := hm₀_lt.trans (sub_lt_self 1 hη.1)
  have hm₀_ltδ : m₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have h_small : ∀ m ∈ Ioo 0 m₀, (phiFunc D m) ^ ν ≤
      (((L₀ + 1) / (a + 2)) ^ ν / (L₀ / 2)) * (m * D m) := fun m hm ↦ by
    have hm_lt1 : m < 1 := hm.2.trans hm₀_lt1
    have hi1 : IntervalIntegrable (fun ρ ↦ ρ * D ρ) volume 0 m :=
      (continuousOn_id.mul (hD.continuousOn.mono (uIcc_of_le hm.1.le ▸ fun ρ hρ ↦
        ⟨hρ.1, hρ.2.trans_lt hm_lt1⟩))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun ρ : ℝ ↦ (L₀ + 1) * ρ ^ (a + 1)) volume 0 m :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun ρ _ ↦
        Or.inr ha1_pos.le)).intervalIntegrable
    have hΦ_le : phiFunc D m ≤ ((L₀ + 1) / (a + 2)) * m ^ (a + 2) := by
      have hint_le : phiFunc D m ≤ ∫ ρ in (0 : ℝ)..m, (L₀ + 1) * ρ ^ (a + 1) := by
        rw [phiFunc_apply]
        refine intervalIntegral.integral_mono_on hm.1.le hi1 hi2 fun ρ hρ ↦ ?_
        rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
        · simp only [zero_mul]
          exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
        · have hρ_ltδ : ρ < δ := (hρ.2.trans_lt hm.2).trans hm₀_ltδ
          have hdiv := (hball ⟨Metric.mem_ball.mpr (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; exact hρ_ltδ), hρ_pos⟩).1.le
          rw [Real.rpow_add hρ_pos a 1, Real.rpow_one]
          calc ρ * D ρ = (D ρ / ρ ^ a) * (ρ ^ a * ρ) := by
                field_simp [(Real.rpow_pos_of_pos hρ_pos a).ne']
            _ ≤ (L₀ + 1) * (ρ ^ a * ρ) := mul_le_mul_of_nonneg_right hdiv
                (mul_nonneg (Real.rpow_pos_of_pos hρ_pos a).le hρ_pos.le)
      have heval : ∫ ρ in (0 : ℝ)..m, (L₀ + 1) * ρ ^ (a + 1) =
          ((L₀ + 1) / (a + 2)) * m ^ (a + 2) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hD.one_lt_a])),
          Real.zero_rpow (by linarith [hD.one_lt_a]), sub_zero, show a + 1 + 1 = a + 2 by ring]
        ring
      exact heval ▸ hint_le
    have hΦ_nn : 0 ≤ phiFunc D m := phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn
      ⟨le_rfl, zero_lt_one⟩ ⟨hm.1.le, hm_lt1⟩ hm.1.le
    have hrpow_le := Real.rpow_le_rpow hΦ_nn hΦ_le hν_pos.le
    have hexp : (a + 2) * ν = a + 1 := by dsimp [ν]; field_simp [ha2_pos.ne']
    rw [Real.mul_rpow (div_nonneg (by linarith) ha2_pos.le) (Real.rpow_nonneg hm.1.le _),
      ← Real.rpow_mul hm.1.le, hexp] at hrpow_le
    have hD_lb : (L₀ / 2) * m ^ a ≤ D m := by
      have hdiv := (hball ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]; exact hm.2.trans hm₀_ltδ), hm.1⟩).2.le
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hm.1 a)).mp hdiv
    have hm_pow : m ^ (a + 1) = m * m ^ a := by
      rw [Real.rpow_add hm.1 a 1, Real.rpow_one]; ring
    rw [hm_pow] at hrpow_le
    have hmD_ge : (L₀ / 2) * m ^ (a + 1) ≤ m * D m := by
      rw [hm_pow]
      nlinarith [mul_le_mul_of_nonneg_left hD_lb hm.1.le]
    have hdiv_le : m * m ^ a ≤ (L₀ / 2)⁻¹ * (m * D m) := by
      rw [← hm_pow]
      exact (le_inv_mul_iff₀ (half_pos hL₀_pos)).mpr hmD_ge
    calc (phiFunc D m) ^ ν ≤ ((L₀ + 1) / (a + 2)) ^ ν * (m * m ^ a) := hrpow_le
      _ ≤ ((L₀ + 1) / (a + 2)) ^ ν * ((L₀ / 2)⁻¹ * (m * D m)) :=
          mul_le_mul_of_nonneg_left hdiv_le
            (Real.rpow_nonneg (div_nonneg (by linarith) ha2_pos.le) _)
      _ = (((L₀ + 1) / (a + 2)) ^ ν / (L₀ / 2)) * (m * D m) := by ring
  have hsub_ico : Icc m₀ (1 - η) ⊆ Ico 0 1 := fun _ hm ↦
    ⟨hm₀_pos.le.trans hm.1, hm.2.trans_lt (sub_lt_self 1 hη.1)⟩
  have h_Φν_cont : ContinuousOn (fun m ↦ (phiFunc D m) ^ ν) (Icc m₀ (1 - η)) :=
    (hD.continuousOn_phiFunc.mono hsub_ico).rpow_const fun m hm ↦ Or.inr hν_pos.le
  have h_mD_cont : ContinuousOn (fun m ↦ m * D m) (Icc m₀ (1 - η)) :=
    continuousOn_id.mul (hD.continuousOn.mono hsub_ico)
  obtain ⟨m_max, _, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨m₀, left_mem_Icc.mpr hm₀_lt.le⟩
    h_Φν_cont
  obtain ⟨m_min, hm_min_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨m₀, left_mem_Icc.mpr hm₀_lt.le⟩ h_mD_cont
  have hm_min_pos : 0 < m_min * D m_min :=
    mul_pos (hm₀_pos.trans_le hm_min_mem.1)
      (hD.pos m_min ⟨hm₀_pos.trans_le hm_min_mem.1, (hsub_ico hm_min_mem).2⟩)
  let C₁ := ((L₀ + 1) / (a + 2)) ^ ν / (L₀ / 2)
  let C₂_mid := max 1 ((phiFunc D m_max) ^ ν) / (m_min * D m_min)
  refine ⟨max C₁ C₂_mid, lt_max_of_lt_left (div_pos (Real.rpow_pos_of_pos
    (div_pos (by linarith) ha2_pos) _) (half_pos hL₀_pos)), fun m hm ↦ ?_⟩
  rcases lt_or_ge m m₀ with hm_lt | hm_ge
  · exact (h_small m ⟨hm.1, hm_lt⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hm.1.le
        (hD.nonneg m ⟨hm.1.le, hm.2.trans_lt (sub_lt_self 1 hη.1)⟩)))
  · have hm_cc : m ∈ Icc m₀ (1 - η) := ⟨hm_ge, hm.2⟩
    calc (phiFunc D m) ^ ν ≤ max 1 ((phiFunc D m_max) ^ ν) :=
          (hm_max hm_cc).trans (le_max_right _ _)
      _ = C₂_mid * (m_min * D m_min) := by
          dsimp [C₂_mid]; exact (div_mul_cancel₀ _ hm_min_pos.ne').symm
      _ ≤ C₂_mid * (m * D m) := mul_le_mul_of_nonneg_left (hm_min hm_cc)
          (div_nonneg (le_trans zero_le_one (le_max_left _ _)) hm_min_pos.le)
      _ ≤ max C₁ C₂_mid * (m * D m) := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hm.1.le (hD.nonneg m ⟨hm.1.le, hm.2.trans_lt (sub_lt_self 1 hη.1)⟩))

/-- Uniqueness criterion: any continuous positive solution
$\widetilde{\mathfrak{M}}$ of `(3.10b)` on `(s₀, 1)` with $\widetilde{\mathfrak{M}}(1) = 0$ and
integrable $(f \widetilde{\mathfrak{M}})^{-1}$ on `(s₀, 1)` coincides identically with
`limitMMap` on `[s₀, 1]`. -/
theorem limitMMap_eq_of_sub_ode_integrable {D f : ℝ → ℝ} {a b κ lam γ v s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₀ : s₀ ∈ Ico (sMinusInf f lam) 1) {M_sub : ℝ → ℝ}
    (hcont : ContinuousOn M_sub (Icc s₀ 1)) (hmem : ∀ r ∈ Icc s₀ 1, M_sub r ∈ Ico (0 : ℝ) 1)
    (hpos : ∀ r ∈ Ioo s₀ 1, 0 < M_sub r) (hone : M_sub 1 = 0)
    (hode : ∀ r ∈ Ioo s₀ 1,
      HasDerivAt (fun s ↦ phiFunc D (M_sub s)) ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r)) r)
    (hint : IntegrableOn (fun ρ ↦ (f ρ * M_sub ρ)⁻¹) (Ioo s₀ 1)) :
    EqOn M_sub (limitMMap D f lam γ v) (Icc s₀ 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hle_all := sub_ode_le_limitMMap hD hf hreg hv hs₀ hcont hmem hone hode
  have heq_Ioo : ∀ r ∈ Ioo s₀ 1, M_sub r = limitMMap D f lam γ v r := by
    by_contra hnot; push Not at hnot
    obtain ⟨s₁, hs₁_oo, hs₁_ne⟩ := hnot
    have hs₁_lt : M_sub s₁ < limitMMap D f lam γ v s₁ :=
      lt_of_le_of_ne (hle_all s₁ (Ioo_subset_Icc_self hs₁_oo)) hs₁_ne
    let ν : ℝ := (a + 1) / (a + 2)
    have hν_pos : 0 < ν := div_pos (by linarith [hD.one_lt_a]) (by linarith [hD.one_lt_a])
    have hν_lt1 : ν < 1 := (div_lt_one (by linarith [hD.one_lt_a])).mpr (by linarith)
    obtain ⟨r₁, hr₁_oo, hell_abv, hanti⟩ :=
      sub_ode_strict_above_ell_near_one hD hf hreg hs₀ hcont hmem hpos hone hode
    have h_ratio_lim :=
      (sub_ode_tendsto_ratio_one_sub hD hf hreg hs₀ hcont hmem hpos hone hode hint).2.2
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (h_ratio_lim.eventually (Iio_mem_nhds (sub_pos.mpr hν_lt1)))
    obtain ⟨s_st, hs_st_oo, m_st, hm_st_oo, _, hIci_sub, hlim_top, hS_strict, h_orb_eq⟩ :=
      limitMMap_eq_orbitMMap hD hf hreg hv
    let orb := phaseOrbit D f lam γ v (m_st, s_st)
    have hp_st : (m_st, s_st) ∈ phaseRect (sMinusInf f lam) :=
      mem_phaseRect_iff.mpr ⟨⟨hm_st_oo.1.le, hm_st_oo.2⟩, ⟨hs_st_oo.1.le, hs_st_oo.2.le⟩⟩
    have hS_lim : Tendsto (fun τ ↦ (orb τ).2) atTop (𝓝 1) :=
      continuous_snd.continuousAt.tendsto.comp hlim_top
    let s_thr := max s₁ (max r₁ (max (1 - δ / 2) s_st))
    have hs_thr_lt1 : s_thr < 1 :=
      max_lt hs₁_oo.2 (max_lt hr₁_oo.2 (max_lt (by linarith) hs_st_oo.2))
    obtain ⟨τ_ν, hs_thr_lt, hτ_ν_nn⟩ :=
      ((hS_lim.eventually (Ioi_mem_nhds hs_thr_lt1)).and (eventually_ge_atTop (0 : ℝ))).exists
    let s_ν := (orb τ_ν).2
    have hS_ν_lt1 : s_ν < 1 := by
      rcases (interior_orbit_forward hD hf hreg hv (p₀ := (m_st, s_st))
          hm_st_oo hs_st_oo).2.2 with
        ⟨τ₁, hτ₁_pos, hJ_eq, _, _⟩ | ⟨_, _, h_band⟩
      · have hmem : τ₁ + 1 ∈ phaseOrbitDom D f lam γ v (m_st, s_st) ∩ Ici 0 :=
          ⟨hIci_sub (mem_Ici.mpr (by linarith)), mem_Ici.mpr (by linarith)⟩
        rw [hJ_eq, mem_Icc] at hmem
        exact absurd hmem.2 (by linarith)
      · exact (h_band τ_ν hτ_ν_nn).2.2
    have hs₁_le_sν : s₁ ≤ s_ν := (le_max_left _ _).trans hs_thr_lt.le
    have hr₁_le_sν : r₁ ≤ s_ν :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_thr_lt.le
    have hδ_le_sν : 1 - δ / 2 ≤ s_ν :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        hs_thr_lt.le
    have hsν_oo : s_ν ∈ Ioo s₀ 1 := ⟨hs₁_oo.1.trans_le hs₁_le_sν, hS_ν_lt1⟩
    have hm_sub_lt : M_sub s_ν < limitMMap D f lam γ v s_ν := by
      refine lt_of_le_of_ne (hle_all s_ν (Ioo_subset_Icc_self hsν_oo)) fun heq_ν ↦ ?_
      have hcont_l := (limitMMap_continuousOn hD hf hreg hv).mono
        (Icc_subset_Icc (hs₀.1.trans hs₁_oo.1.le) hS_ν_lt1.le)
      have hcont_m := hcont.mono (Icc_subset_Icc hs₁_oo.1.le hS_ν_lt1.le)
      obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨s₁, left_mem_Icc.mpr hs₁_le_sν⟩ hcont_m
      have heq_on := eqOn_of_phi_ode_eq_at_right hD hf hreg hs₁_le_sν
        (hs₀.1.trans_lt hs₁_oo.1) hS_ν_lt1
        (hpos s_min ⟨hs₁_oo.1.trans_le hs_min_mem.1, hs_min_mem.2.trans_lt hS_ν_lt1⟩)
        hcont_m hcont_l
        (fun r hr ↦ ⟨hs_min hr, hle_all r ⟨hs₁_oo.1.le.trans hr.1,
          hr.2.trans hS_ν_lt1.le⟩, limitMMap_mem_Ico.2⟩)
        (fun r hr ↦ hode r ⟨hs₁_oo.1.trans hr.1, hr.2.trans hS_ν_lt1⟩)
        (fun r hr ↦ limitMMap_phi_hasDerivAt hD hf hreg hv
          ⟨hs₀.1.trans_lt (hs₁_oo.1.trans hr.1), hr.2.trans hS_ν_lt1⟩
          ((hpos r ⟨hs₁_oo.1.trans hr.1, hr.2.trans hS_ν_lt1⟩).trans_le
            (hle_all r ⟨hs₁_oo.1.le.trans hr.1.le, hr.2.le.trans hS_ν_lt1.le⟩)))
        heq_ν
      exact hs₁_lt.ne (heq_on ⟨le_rfl, hs₁_le_sν⟩)
    let w : ℝ → ℝ := fun r ↦
      (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M_sub r)) * (M_sub r) ^ (-1 / ν)
    have hm_sub_deriv : ∀ r ∈ Ioo s_ν 1, HasDerivAt M_sub
        ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) / (M_sub r * D (M_sub r))) r :=
      fun r hr ↦ by
        have hr_oo : r ∈ Ioo s₀ 1 := ⟨hsν_oo.1.trans hr.1, hr.2⟩
        have hm_oo : M_sub r ∈ Ioo 0 1 := ⟨hpos r hr_oo, (hmem r (Ioo_subset_Icc_self hr_oo)).2⟩
        have hΦ_pos : 0 < phiFunc D (M_sub r) :=
          phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self hm_oo)
            hm_oo.1
        have hcomp := (hD.hasDerivAt_phiInv hΦ_pos).comp r (hode r hr_oo)
        refine (hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hr_oo.1 hr_oo.2)
          fun ρ hρ ↦ (hD.phiInv_phiFunc (hmem ρ (Ioo_subset_Icc_self hρ))).symm)).congr_deriv ?_
        rw [hD.phiInv_phiFunc (Ioo_subset_Ico_self hm_oo)]; ring
    have hw_mono : ∀ r₂ ∈ Ico s_ν 1, MonotoneOn w (Icc s_ν r₂) := fun r₂ hr₂ ↦ by
      have hsub_s : Icc s_ν r₂ ⊆ Icc s₀ 1 :=
        fun _ hρ ↦ ⟨hsν_oo.1.le.trans hρ.1, hρ.2.trans hr₂.2.le⟩
      have hw_cont : ContinuousOn w (Icc s_ν r₂) := by
        have hΦ₁ := hD.continuousOn_phiFunc.comp
          ((limitMMap_continuousOn hD hf hreg hv).mono
            (fun ρ hρ ↦ ⟨hs₀.1.trans (hsub_s hρ).1, (hsub_s hρ).2⟩))
          fun _ _ ↦ limitMMap_mem_Ico
        have hΦ₂ := hD.continuousOn_phiFunc.comp (hcont.mono hsub_s)
          fun ρ hρ ↦ hmem ρ (hsub_s hρ)
        refine (hΦ₁.sub hΦ₂).mul (ContinuousOn.rpow_const (hcont.mono hsub_s) fun ρ hρ ↦ ?_)
        exact Or.inl (hpos ρ ⟨hsν_oo.1.trans_le hρ.1, hρ.2.trans_lt hr₂.2⟩).ne'
      refine monotoneOn_of_deriv_nonneg (convex_Icc s_ν r₂) hw_cont (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · rw [interior_Icc] at hr
        have hr_oo : r ∈ Ioo s₀ 1 := ⟨hsν_oo.1.trans hr.1, hr.2.trans hr₂.2⟩
        have hm_pos : 0 < M_sub r := hpos r hr_oo
        have hl_pos : 0 < limitMMap D f lam γ v r :=
          hm_pos.trans_le (hle_all r (Ioo_subset_Icc_self hr_oo))
        have hd1 := (limitMMap_phi_hasDerivAt hD hf hreg hv ⟨hs₀.1.trans_lt hr_oo.1, hr_oo.2⟩
          hl_pos).sub (hode r hr_oo)
        have hd2 := ((hm_sub_deriv r ⟨hr.1, hr.2.trans hr₂.2⟩).rpow_const (p := -1 / ν)
          (Or.inl hm_pos.ne'))
        exact (hd1.mul hd2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hr
        have hr_oo : r ∈ Ioo s₀ 1 := ⟨hsν_oo.1.trans hr.1, hr.2.trans hr₂.2⟩
        have hm_pos : 0 < M_sub r := hpos r hr_oo
        have hm_ico : M_sub r ∈ Ico 0 1 := hmem r (Ioo_subset_Icc_self hr_oo)
        have hl_pos : 0 < limitMMap D f lam γ v r :=
          hm_pos.trans_le (hle_all r (Ioo_subset_Icc_self hr_oo))
        have hd1 := (limitMMap_phi_hasDerivAt hD hf hreg hv ⟨hs₀.1.trans_lt hr_oo.1, hr_oo.2⟩
          hl_pos).sub (hode r hr_oo)
        have hM_der := hm_sub_deriv r ⟨hr.1, hr.2.trans hr₂.2⟩
        have hd2 := hM_der.rpow_const (p := -1 / ν) (Or.inl hm_pos.ne')
        have hw_der : HasDerivAt w
            ((v ^ 2 / (γ * f r) * (ell f lam γ r - limitMMap D f lam γ v r) -
                v ^ 2 / (γ * f r) * (ell f lam γ r - M_sub r)) * (M_sub r) ^ (-1 / ν) +
              (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M_sub r)) *
                ((-1 / ν) * (M_sub r) ^ (-1 / ν - 1) *
                  ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
                    (M_sub r * D (M_sub r))))) r :=
          (hd1.mul hd2).congr_deriv (by simp only [Pi.sub_apply]; ring)
        rw [hw_der.deriv]
        have hf_pos := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hr_oo.1),
          hr_oo.2.le⟩
        have hD_pos := hD.pos (M_sub r) ⟨hm_pos, hm_ico.2⟩
        have hΦ_sub_pos : 0 < phiFunc D (M_sub r) :=
          phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ hm_ico hm_pos
        have hΦ_le : phiFunc D (M_sub r) ≤ phiFunc D (limitMMap D f lam γ v r) :=
          hD.strictMonoOn_phiFunc.monotoneOn hm_ico limitMMap_mem_Ico
            (hle_all r (Ioo_subset_Icc_self hr_oo))
        have h_conc : limitMMap D f lam γ v r - M_sub r ≤
            (M_sub r * D (M_sub r))⁻¹ *
              (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M_sub r)) := by
          have h1 := hD.phiInv_sub_le hΦ_sub_pos hΦ_le
          rwa [hD.phiInv_phiFunc limitMMap_mem_Ico, hD.phiInv_phiFunc hm_ico] at h1
        have h_ell_abv : ell f lam γ r < M_sub r :=
          hell_abv r ⟨hr₁_le_sν.trans hr.1.le, hr.2.trans hr₂.2⟩
        have h_ell_ratio : ell f lam γ r / M_sub r < 1 - ν := hball ⟨Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_oo.2)]
          linarith [hδ_le_sν, hr.1]), hr_oo.2⟩
        have h_one_sub_gt : ν < 1 - ell f lam γ r / M_sub r := by linarith
        have h_M'_neg : (v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
            (M_sub r * D (M_sub r)) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
            (div_pos (sq_nonneg v |>.lt_of_ne' (sq_pos_of_pos hv).ne') (mul_pos hγ hf_pos))
            (sub_neg.mpr h_ell_abv)) (mul_pos hm_pos hD_pos)
        have h_inv_lt : (1 - ell f lam γ r / M_sub r)⁻¹ < ν⁻¹ :=
          inv_strictAnti₀ hν_pos h_one_sub_gt
        have hrpow_id : (M_sub r) ^ (-1 / ν - 1) * ((v ^ 2 / (γ * f r)) *
            (ell f lam γ r - M_sub r) / (M_sub r * D (M_sub r))) =
            (M_sub r) ^ (-1 / ν) * (((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
              (M_sub r * D (M_sub r))) / M_sub r) := by
          rw [Real.rpow_sub hm_pos (-1 / ν) 1, Real.rpow_one]; ring
        have hM'_div_neg : ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
            (M_sub r * D (M_sub r))) / M_sub r < 0 := div_neg_of_neg_of_pos h_M'_neg hm_pos
        have h_eq_coef : -(v ^ 2 / (γ * f r) * (M_sub r * D (M_sub r))⁻¹) =
            (1 - ell f lam γ r / M_sub r)⁻¹ *
              (((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
                (M_sub r * D (M_sub r))) / M_sub r) := by
          have h1mr : 1 - ell f lam γ r / M_sub r ≠ 0 := (hν_pos.trans h_one_sub_gt).ne'
          field_simp [hγ.ne', hf_pos.ne', hm_pos.ne', hD_pos.ne', h1mr]; ring
        have h_ineq_coef : ν⁻¹ * (((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
            (M_sub r * D (M_sub r))) / M_sub r) ≤
            -(v ^ 2 / (γ * f r) * (M_sub r * D (M_sub r))⁻¹) := by
          rw [h_eq_coef]
          exact mul_le_mul_of_nonpos_right h_inv_lt.le hM'_div_neg.le
        have h_diff_le : -(v ^ 2 / (γ * f r) * (limitMMap D f lam γ v r - M_sub r)) ≥
            -(v ^ 2 / (γ * f r) * (M_sub r * D (M_sub r))⁻¹) *
              (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M_sub r)) := by
          have := mul_le_mul_of_nonneg_left h_conc (div_nonneg (sq_nonneg v) (mul_pos hγ hf_pos).le)
          linarith
        have h_deriv_rw :
            (v ^ 2 / (γ * f r) * (ell f lam γ r - limitMMap D f lam γ v r) -
              v ^ 2 / (γ * f r) * (ell f lam γ r - M_sub r)) * (M_sub r) ^ (-1 / ν) +
            (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M_sub r)) *
              ((-1 / ν) * (M_sub r) ^ (-1 / ν - 1) *
                ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) / (M_sub r * D (M_sub r)))) =
            (M_sub r) ^ (-1 / ν) * (-(v ^ 2 / (γ * f r) * (limitMMap D f lam γ v r - M_sub r)) -
              (ν⁻¹ * (((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r) /
                (M_sub r * D (M_sub r))) / M_sub r)) *
                (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M_sub r))) := by
          rw [mul_assoc (-1 / ν), hrpow_id]; ring
        rw [h_deriv_rw]
        refine mul_nonneg (Real.rpow_pos_of_pos hm_pos _).le ?_
        have hmul := mul_le_mul_of_nonneg_right h_ineq_coef (sub_nonneg.mpr hΦ_le)
        linarith
    have hw_ν_pos : 0 < w s_ν := by
      have hm_ν_ico : M_sub s_ν ∈ Ico 0 1 := hmem s_ν (Ioo_subset_Icc_self hsν_oo)
      have hΦ_lt : phiFunc D (M_sub s_ν) < phiFunc D (limitMMap D f lam γ v s_ν) :=
        hD.strictMonoOn_phiFunc hm_ν_ico limitMMap_mem_Ico hm_sub_lt
      exact mul_pos (sub_pos.mpr hΦ_lt) (Real.rpow_pos_of_pos (hpos s_ν hsν_oo) _)
    obtain ⟨η, hη, h_ub⟩ := limitMMap_exists_uniform_upper_bound hD hf hreg hv
    obtain ⟨C₂, hC₂_pos, h_phi_pow⟩ := phiFunc_rpow_le_const_mul_deriv hD hη
    let C₁ : ℝ := (w s_ν) ^ (-ν)
    have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos hw_ν_pos _
    have hm_le_deriv : ∀ r ∈ Ico s_ν 1,
        M_sub r ≤ (C₁ * C₂) * (limitMMap D f lam γ v r * D (limitMMap D f lam γ v r)) := by
      intro r hr
      have hw_le := hw_mono r hr ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
      have hr_oo : r ∈ Ioo s₀ 1 := ⟨hsν_oo.1.trans_le hr.1, hr.2⟩
      have hm_pos : 0 < M_sub r := hpos r hr_oo
      have hΦ_m_nn : 0 ≤ phiFunc D (M_sub r) :=
        phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩
          (hmem r (Ioo_subset_Icc_self hr_oo)) hm_pos.le
      have h_pow_inv : w s_ν * (M_sub r) ^ (1 / ν) ≤ phiFunc D (limitMMap D f lam γ v r) := by
        have h1 : w s_ν ≤ phiFunc D (limitMMap D f lam γ v r) * (M_sub r) ^ (-1 / ν) := by
          dsimp [w] at hw_le
          have := mul_nonneg hΦ_m_nn (Real.rpow_pos_of_pos hm_pos (-1 / ν)).le
          linarith
        calc w s_ν * (M_sub r) ^ (1 / ν)
            ≤ (phiFunc D (limitMMap D f lam γ v r) * (M_sub r) ^ (-1 / ν)) *
                (M_sub r) ^ (1 / ν) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hm_pos (1 / ν)).le
          _ = phiFunc D (limitMMap D f lam γ v r) *
                ((M_sub r) ^ (-1 / ν) * (M_sub r) ^ (1 / ν)) := by ring
          _ = phiFunc D (limitMMap D f lam γ v r) := by
              rw [← Real.rpow_add hm_pos, show -1 / ν + 1 / ν = 0 by ring, Real.rpow_zero,
                mul_one]
      have h_pow_inv2 : (M_sub r) ^ (1 / ν) ≤
          (w s_ν)⁻¹ * phiFunc D (limitMMap D f lam γ v r) := by
        rw [← div_eq_inv_mul, le_div_iff₀' hw_ν_pos]; exact h_pow_inv
      have hrpow_r := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) h_pow_inv2 hν_pos.le
      rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hν_pos.ne', Real.rpow_one,
        Real.mul_rpow (inv_nonneg.mpr hw_ν_pos.le)
          (phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩
            limitMMap_mem_Ico limitMMap_mem_Ico.1),
        Real.inv_rpow hw_ν_pos.le, ← Real.rpow_neg hw_ν_pos.le] at hrpow_r
      have hl_pos : 0 < limitMMap D f lam γ v r :=
        hm_pos.trans_le (hle_all r (Ioo_subset_Icc_self hr_oo))
      have hl_le := h_ub r ⟨hs₀.1.trans (hsν_oo.1.le.trans hr.1), hr.2.le⟩
      exact hrpow_r.trans ((mul_le_mul_of_nonneg_left (h_phi_pow (limitMMap D f lam γ v r)
        ⟨hl_pos, hl_le⟩) hC₁_pos.le).trans_eq (by ring))
    let I_bd : ℝ := ∫ ρ in Ioo s_ν 1, (f ρ * M_sub ρ)⁻¹
    have hI_bd_nn : 0 ≤ I_bd := setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ inv_nonneg.mpr
      (mul_nonneg (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt (hsν_oo.1.trans
        hρ.1)), hρ.2.le⟩).le (hpos ρ ⟨hsν_oo.1.trans hρ.1, hρ.2⟩).le)
    let target : ℝ := C₁ * C₂ * I_bd + 1
    let τ₂ : ℝ := τ_ν + (v / γ) * target + 1
    have htarget_pos : 0 < target := by
      dsimp [target]
      linarith [mul_nonneg (mul_nonneg hC₁_pos.le hC₂_pos.le) hI_bd_nn]
    have hτ₂_gt : τ_ν + (v / γ) * target < τ₂ := by dsimp [τ₂]; linarith
    have hτ_lt : τ_ν < τ₂ := by
      have h_mul_nn : 0 ≤ (v / γ) * target := mul_nonneg (div_pos hv hγ).le htarget_pos.le
      dsimp [τ₂]; linarith
    let r₂ := (orb τ₂).2
    have hr₂_gt : s_ν < r₂ :=
      hS_strict (hIci_sub hτ_ν_nn) (hIci_sub (hτ_ν_nn.trans hτ_lt.le)) hτ_lt
    have hr₂_lt1 : r₂ < 1 := by
      rcases (interior_orbit_forward hD hf hreg hv (p₀ := (m_st, s_st))
          hm_st_oo hs_st_oo).2.2 with
        ⟨τ₁, hτ₁_pos, hJ_eq, _, _⟩ | ⟨_, _, h_band⟩
      · have hmem : τ₁ + 1 ∈ phaseOrbitDom D f lam γ v (m_st, s_st) ∩ Ici 0 :=
          ⟨hIci_sub (mem_Ici.mpr (by linarith)), mem_Ici.mpr (by linarith)⟩
        rw [hJ_eq, mem_Icc] at hmem
        exact absurd hmem.2 (by linarith)
      · exact (h_band τ₂ (hτ_ν_nn.trans hτ_lt.le)).2.2
    let ψ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ * D (limitMMap D f lam γ v ρ))⁻¹
    have hψ_cont : ContinuousOn ψ (Icc s_ν r₂) := by
      have hsub : Icc s_ν r₂ ⊆ Ioo s₀ 1 :=
        fun ρ hρ ↦ ⟨hsν_oo.1.trans_le hρ.1, hρ.2.trans_lt hr₂_lt1⟩
      have hsub_si : Icc s_ν r₂ ⊆ Icc (sMinusInf f lam) 1 :=
        fun ρ hρ ↦ ⟨hs₀.1.trans (hsub hρ).1.le, (hsub hρ).2.le⟩
      refine ContinuousOn.inv₀ (((hf.base.continuousOn.mono fun ρ hρ ↦
        ⟨(hf.sMinusInf_mem_Ioo.1.trans_le (hsub_si hρ).1).le, (hsub_si hρ).2⟩).mul
        ((limitMMap_continuousOn hD hf hreg hv).mono hsub_si)).mul
        (hD.continuousOn.comp ((limitMMap_continuousOn hD hf hreg hv).mono hsub_si)
          fun _ _ ↦ limitMMap_mem_Ico)) fun ρ hρ ↦ ?_
      have hρ_oo := hsub hρ
      have hl_pos : 0 < limitMMap D f lam γ v ρ :=
        (hpos ρ hρ_oo).trans_le (hle_all ρ (Ioo_subset_Icc_self hρ_oo))
      exact (mul_pos (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub_si hρ).1,
        (hsub_si hρ).2⟩) hl_pos) (hD.pos _ ⟨hl_pos, limitMMap_mem_Ico.2⟩)).ne'
    let H : ℝ → ℝ := fun τ ↦ ∫ ρ in s_ν..(orb τ).2, ψ ρ
    have hH_cont : ContinuousOn H (Icc τ_ν τ₂) := by
      have hS_cont : ContinuousOn (fun τ ↦ (orb τ).2) (Icc τ_ν τ₂) := fun τ hτ ↦
        continuous_snd.continuousAt.comp_continuousWithinAt
          ((phaseOrbit_hasDerivWithinAt hD hf
              (hIci_sub (hτ_ν_nn.trans hτ.1))).continuousWithinAt.mono
            fun u hu ↦ hIci_sub (hτ_ν_nn.trans hu.1))
      have hprim : ContinuousOn (fun s ↦ ∫ ρ in s_ν..s, ψ ρ) (Icc s_ν r₂) :=
        uIcc_of_le hr₂_gt.le ▸ intervalIntegral.continuousOn_primitive_interval'
          ((uIcc_of_le hr₂_gt.le).symm ▸ hψ_cont).intervalIntegrable left_mem_uIcc
      exact hprim.comp hS_cont fun τ hτ ↦
        ⟨hS_strict.monotoneOn (hIci_sub hτ_ν_nn) (hIci_sub (hτ_ν_nn.trans hτ.1)) hτ.1,
          hS_strict.monotoneOn (hIci_sub (hτ_ν_nn.trans hτ.1))
            (hIci_sub (hτ_ν_nn.trans hτ_lt.le)) hτ.2⟩
    have hH_der : ∀ τ ∈ Ioo τ_ν τ₂, HasDerivAt H (γ / v) τ := fun τ hτ ↦ by
      have hτ_nn : 0 ≤ τ := hτ_ν_nn.trans hτ.1.le
      have hSτ_oo : (orb τ).2 ∈ Ioo s_ν r₂ :=
        ⟨hS_strict (hIci_sub hτ_ν_nn) (hIci_sub hτ_nn) hτ.1,
          hS_strict (hIci_sub hτ_nn) (hIci_sub (hτ_ν_nn.trans hτ_lt.le)) hτ.2⟩
      have hSτ_oo0 : (orb τ).2 ∈ Ioo s₀ 1 := ⟨hsν_oo.1.trans hSτ_oo.1, hSτ_oo.2.trans hr₂_lt1⟩
      have hSτ_si : (orb τ).2 ∈ Icc (sMinusInf f lam) 1 :=
        ⟨hs₀.1.trans hSτ_oo0.1.le, hSτ_oo0.2.le⟩
      have h_orb_M : (orb τ).1 = limitMMap D f lam γ v (orb τ).2 := by
        rw [h_orb_eq _ hSτ_si, interior_orbitMMap_eq_of_mem_dom hD hf hreg hv
          (p₀ := (m_st, s_st)) hm_st_oo hs_st_oo (hIci_sub hτ_nn) rfl]
      have h_int_prim : HasDerivAt (fun s ↦ ∫ ρ in s_ν..s, ψ ρ) (ψ (orb τ).2) (orb τ).2 :=
        intervalIntegral.integral_hasDerivAt_right
          (((uIcc_of_le hr₂_gt.le).symm ▸ hψ_cont).intervalIntegrable.mono_set (by
            rw [uIcc_of_le hSτ_oo.1.le, uIcc_of_le hr₂_gt.le]
            exact Icc_subset_Icc_right hSτ_oo.2.le))
          ((hψ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (orb τ).2
            hSτ_oo) (hψ_cont.continuousAt (Icc_mem_nhds hSτ_oo.1 hSτ_oo.2))
      have hS_der : HasDerivAt (fun t ↦ (orb t).2)
          ((γ / v) * f (orb τ).2 * limitMMap D f lam γ v (orb τ).2 *
            D (limitMMap D f lam γ v (orb τ).2)) τ := by
        have hτ_int : τ ∈ interior (phaseOrbitDom D f lam γ v (m_st, s_st)) :=
          interior_mono hIci_sub (by rw [interior_Ici]; exact hτ_ν_nn.trans_lt hτ.1)
        have hxt := phaseOrbit_hasDerivAt hD hf hτ_int
        have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxt
        refine hsnd.congr_deriv ?_
        change (geField D f lam γ v (orb τ)).2 = _
        have hSτ_le1 : (orb τ).2 ≤ 1 := hSτ_si.2
        have hMτ_pos : 0 < (orb τ).1 := by
          rw [h_orb_M]
          exact (hpos (orb τ).2 hSτ_oo0).trans_le (hle_all (orb τ).2 (Ioo_subset_Icc_self hSτ_oo0))
        rw [← Prod.eta (orb τ), geField_apply, fExt_of_le_one f hSτ_le1, dExt_of_pos D hMτ_pos,
          h_orb_M]
      have hcomp := h_int_prim.comp τ hS_der
      refine hcomp.congr_deriv ?_
      have hl_pos : 0 < limitMMap D f lam γ v (orb τ).2 :=
        (hpos _ hSτ_oo0).trans_le (hle_all _ (Ioo_subset_Icc_self hSτ_oo0))
      have hf_ne : f (orb τ).2 ≠ 0 := (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hSτ_si.1,
        hSτ_si.2⟩).ne'
      have hD_ne : D (limitMMap D f lam γ v (orb τ).2) ≠ 0 :=
        (hD.pos _ ⟨hl_pos, limitMMap_mem_Ico.2⟩).ne'
      dsimp only [ψ]
      field_simp [hf_ne, hl_pos.ne', hD_ne, hv.ne', hγ.ne']
    obtain ⟨τ_m, _, h_mvt⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ γ / v) hτ_lt hH_cont hH_der
    have hH_ν : H τ_ν = 0 := by dsimp [H, s_ν]; rw [intervalIntegral.integral_same]
    have hH_r₂ : H τ₂ = (γ / v) * (τ₂ - τ_ν) := by
      rw [hH_ν, sub_zero, eq_div_iff (sub_pos.mpr hτ_lt).ne'] at h_mvt
      exact h_mvt.symm
    have h_int_cmp :
        ∫ ρ in s_ν..r₂, ψ ρ ≤ (C₁ * C₂) * ∫ ρ in s_ν..r₂, (f ρ * M_sub ρ)⁻¹ := by
      have hsub_oo : Icc s_ν r₂ ⊆ Ioo s₀ 1 :=
        fun ρ hρ ↦ ⟨hsν_oo.1.trans_le hρ.1, hρ.2.trans_lt hr₂_lt1⟩
      have hφ_cont : ContinuousOn (fun ρ ↦ (f ρ * M_sub ρ)⁻¹) (Icc s_ν r₂) := ContinuousOn.inv₀
        ((hf.base.continuousOn.mono fun ρ hρ ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt (hsub_oo hρ).1)).le,
            (hsub_oo hρ).2.le⟩).mul (hcont.mono fun ρ hρ ↦
          ⟨hsν_oo.1.le.trans hρ.1, hρ.2.trans hr₂_lt1.le⟩))
        fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans
          (hs₀.1.trans_lt (hsub_oo hρ).1), (hsub_oo hρ).2.le⟩) (hpos ρ (hsub_oo hρ))).ne'
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr₂_gt.le
        ((uIcc_of_le hr₂_gt.le).symm ▸ hψ_cont).intervalIntegrable
        (((uIcc_of_le hr₂_gt.le).symm ▸ hφ_cont).intervalIntegrable.const_mul _)
        fun ρ hρ ↦ ?_
      have hρ_oo : ρ ∈ Ioo s₀ 1 := hsub_oo hρ
      have hm_pos : 0 < M_sub ρ := hpos ρ hρ_oo
      have hl_pos : 0 < limitMMap D f lam γ v ρ :=
        hm_pos.trans_le (hle_all ρ (Ioo_subset_Icc_self hρ_oo))
      have hf_pos : 0 < f ρ := hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₀.1.trans_lt hρ_oo.1),
        hρ_oo.2.le⟩
      have hD_pos : 0 < D (limitMMap D f lam γ v ρ) := hD.pos _ ⟨hl_pos, limitMMap_mem_Ico.2⟩
      have hm_le := hm_le_deriv ρ ⟨hρ.1, hρ.2.trans_lt hr₂_lt1⟩
      have hden_pos : 0 < f ρ * M_sub ρ := mul_pos hf_pos hm_pos
      have hmul_le : f ρ * M_sub ρ ≤
          (C₁ * C₂) * (f ρ * limitMMap D f lam γ v ρ * D (limitMMap D f lam γ v ρ)) := by
        calc f ρ * M_sub ρ
            ≤ f ρ * ((C₁ * C₂) *
                (limitMMap D f lam γ v ρ * D (limitMMap D f lam γ v ρ))) :=
              mul_le_mul_of_nonneg_left hm_le hf_pos.le
          _ = (C₁ * C₂) * (f ρ * limitMMap D f lam γ v ρ * D (limitMMap D f lam γ v ρ)) := by ring
      have hinv := inv_anti₀ hden_pos hmul_le
      rw [mul_inv] at hinv
      calc ψ ρ = (C₁ * C₂) * ((C₁ * C₂)⁻¹ * (f ρ * limitMMap D f lam γ v ρ *
            D (limitMMap D f lam γ v ρ))⁻¹) := by
              dsimp only [ψ]; field_simp [hC₁_pos.ne', hC₂_pos.ne']
        _ ≤ (C₁ * C₂) * (f ρ * M_sub ρ)⁻¹ := mul_le_mul_of_nonneg_left hinv
            (mul_nonneg hC₁_pos.le hC₂_pos.le)
    have h_tail_le : ∫ ρ in s_ν..r₂, (f ρ * M_sub ρ)⁻¹ ≤ I_bd := by
      rw [intervalIntegral.integral_of_le hr₂_gt.le]
      exact (setIntegral_mono_set (hint.mono_set (Ioo_subset_Ioo_left hsν_oo.1.le))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ inv_nonneg.mpr
          (mul_nonneg (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans
            (hs₀.1.trans_lt (hsν_oo.1.trans hρ.1)), hρ.2.le⟩).le
            (hpos ρ ⟨hsν_oo.1.trans hρ.1, hρ.2⟩).le))
        (Eventually.of_forall fun ρ (hρ : ρ ∈ Ioc s_ν r₂) ↦ ⟨hρ.1, hρ.2.trans_lt hr₂_lt1⟩))
    have h_target : target < (γ / v) * (τ₂ - τ_ν) := by
      have h1 : (v / γ) * target < τ₂ - τ_ν := by linarith
      calc target = (γ / v) * ((v / γ) * target) := by field_simp [hv.ne', hγ.ne']
        _ < (γ / v) * (τ₂ - τ_ν) := mul_lt_mul_of_pos_left h1 (div_pos hγ hv)
    have h_contra : (γ / v) * (τ₂ - τ_ν) ≤ C₁ * C₂ * I_bd :=
      hH_r₂ ▸ h_int_cmp.trans
        (mul_le_mul_of_nonneg_left h_tail_le (mul_nonneg hC₁_pos.le hC₂_pos.le))
    linarith [show C₁ * C₂ * I_bd < target by dsimp [target]; linarith]
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
  · have hle_nhds : 𝓝[>] s₀ ≤ 𝓝[Icc s₀ 1] s₀ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi s₀) (Iio_mem_nhds hs₀.2))
      fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
    have h_ev : M_sub =ᶠ[𝓝[>] s₀] limitMMap D f lam γ v := Filter.eventually_of_mem
      (inter_mem_nhdsWithin (Ioi s₀) (Iio_mem_nhds hs₀.2)) fun r hr ↦ heq_Ioo r hr
    exact tendsto_nhds_unique ((hcont s₀ hs).tendsto.mono_left hle_nhds)
      ((((limitMMap_continuousOn hD hf hreg hv s₀ ⟨hs₀.1, hs₀.2.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ioi s₀) (Iio_mem_nhds hs₀.2))
          fun r hr ↦ ⟨hs₀.1.trans hr.1.le, hr.2.le⟩))).congr' h_ev.symm))
  · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [hone, limitMMap_one hD hf hreg hv]
    · exact heq_Ioo s ⟨hs_gt, hs_lt⟩

end OrbitComparison

end Papers.arxiv_2202_07748
