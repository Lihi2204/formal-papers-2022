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

public import Papers.arxiv_2202_07748.GlobalLimitODE

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The $\zeta$-Mapping and Exit Threshold `orbitExitS`

Formalization of the $\zeta$-mapping `(3.14)`, improper integrability of $(f\mathfrak{M})^{-1}$
near $s = 1$ via the lower barrier $\underline{\mathfrak{M}}$, the positivity threshold
`orbitExitS`, strict monotonicity of $\zeta$, and $\zeta(1^-) = 0$ in Mitra, Hughes, Sonner,
Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.zetaMap`, `Papers.arxiv_2202_07748.orbitExitS`
* `Papers.arxiv_2202_07748.limitMMap_inv_integrableOn_Ioo_of_pos`
* `Papers.arxiv_2202_07748.zetaMap_sub_eq`, `Papers.arxiv_2202_07748.zetaMap_hasDerivAt`
* `Papers.arxiv_2202_07748.mem_Ioo_orbitExitS_iff`
* `Papers.arxiv_2202_07748.zetaMap_strictMonoOn`, `Papers.arxiv_2202_07748.zetaMap_tendsto_one`

## Source correspondence

- `ms.tex`:
  - Section 3.2 (, , `ms.tex:679-684, 774-779`):
    definition of `zetaMap`, improper integrability near $s = 1$, differentiability,
    monotonicity, $\zeta \le 0$, and $\lim_{s \nearrow 1} \zeta(s) = 0$.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section ZetaMap

/-- The $\zeta$-mapping `(3.14)` associated with `limitMMap`:
$\zeta(s) = -\frac{v}{\gamma} \int_s^1 \frac{d\varrho}{f(\varrho)\,\mathfrak{M}(\varrho)}$. -/
noncomputable def zetaMap (D f : ℝ → ℝ) (lam γ v s : ℝ) : ℝ :=
  -(v / γ) * ∫ ρ in Ioo s 1, (f ρ * limitMMap D f lam γ v ρ)⁻¹

/-- Defining equality for `zetaMap`. -/
theorem zetaMap_def (D f : ℝ → ℝ) (lam γ v : ℝ) :
    zetaMap D f lam γ v = fun s ↦
      -(v / γ) * ∫ ρ in Ioo s 1, (f ρ * limitMMap D f lam γ v ρ)⁻¹ := by
  rfl

/-- Pointwise equality for `zetaMap`. -/
theorem zetaMap_apply (D f : ℝ → ℝ) (lam γ v s : ℝ) :
    zetaMap D f lam γ v s = -(v / γ) * ∫ ρ in Ioo s 1, (f ρ * limitMMap D f lam γ v ρ)⁻¹ := by
  rfl

/-- Endpoint value $\zeta(s) = 0$ for $s \ge 1$. -/
theorem zetaMap_one_le (D f : ℝ → ℝ) (lam γ v : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    zetaMap D f lam γ v s = 0 := by
  rw [zetaMap_apply, Ioo_eq_empty_of_le hs, setIntegral_empty, mul_zero]

/-- Endpoint value $\zeta(1) = 0$. -/
@[simp]
theorem zetaMap_one (D f : ℝ → ℝ) (lam γ v : ℝ) : zetaMap D f lam γ v 1 = 0 :=
  zetaMap_one_le D f lam γ v le_rfl

/-- Nonpositivity $\zeta(s) \le 0$ for all $s \ge 0$ when $v, \gamma > 0$. -/
theorem zetaMap_nonpos {D f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ)
    {lam γ v s : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hs : 0 ≤ s) :
    zetaMap D f lam γ v s ≤ 0 := by
  rw [zetaMap_apply]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hv.le hγ.le))
    (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ inv_nonneg.mpr ?_)
  exact mul_nonneg (hf.mem_Icc ρ ⟨hs.trans hρ.1.le, hρ.2.le⟩).1 limitMMap_mem_Ico.1

private noncomputable def lowerDecayRatio (D : ℝ → ℝ) (a L₀ m : ℝ) : ℝ :=
  if m ≤ 0 then L₀ else D m / m ^ a

private lemma continuousOn_lowerDecayRatio {D : ℝ → ℝ} {a b L₀ : ℝ}
    (hD : DiffusionAssump D a b) (hL₀ : Tendsto (fun m ↦ D m / m ^ a) (𝓝[>] 0) (𝓝 L₀)) :
    ContinuousOn (lowerDecayRatio D a L₀) (Ico 0 1) := by
  intro m hm
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · rw [ContinuousWithinAt, lowerDecayRatio, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hL₀.eventually (Metric.ball_mem_nhds L₀ hε))
    refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simpa [lowerDecayRatio] using hε
    · rw [lowerDecayRatio, ite_eq_right_iff.mpr fun h ↦ absurd hx_pos h.not_gt]
      exact hball ⟨hdist, hx_pos⟩
  · have hcont : ContinuousOn (fun ρ ↦ D ρ / ρ ^ a) (Ioo 0 1) :=
      (hD.continuousOn.mono Ioo_subset_Ico_self).div
        (ContinuousOn.rpow_const continuousOn_id fun ρ (hρ : ρ ∈ Ioo 0 1) ↦ Or.inl hρ.1.ne')
        fun ρ (hρ : ρ ∈ Ioo 0 1) ↦ (Real.rpow_pos_of_pos hρ.1 a).ne'
    have hev : lowerDecayRatio D a L₀ =ᶠ[𝓝 m] fun ρ ↦ D ρ / ρ ^ a :=
      eventually_of_mem (Ioo_mem_nhds hm_pos hm.2) fun ρ hρ ↦ by
        rw [lowerDecayRatio, ite_eq_right_iff.mpr fun h ↦ absurd hρ.1 h.not_gt]
    exact ((hcont.continuousAt (Ioo_mem_nhds hm_pos hm.2)).congr_of_eventuallyEq
      hev).continuousWithinAt

private lemma integrableOn_inv_f_lowerMMap {D f : ℝ → ℝ} {a b κ γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceBaseAssump f κ) (hγ : 0 < γ) (hv : 0 < v)
    (hs : s ∈ Ioo 0 1) :
    IntegrableOn (fun ρ ↦ (f ρ * lowerMMap D f a γ v ρ)⁻¹) (Ioo s 1) := by
  obtain ⟨L₀, hL₀_pos, hL₀⟩ := hD.tendsto_zero_ratio
  let g : ℝ → ℝ := lowerDecayRatio D a L₀
  have hg_cont : ContinuousOn g (Ico 0 1) := continuousOn_lowerDecayRatio hD hL₀
  let G : ℝ → ℝ := fun m ↦ ∫ ρ in (0 : ℝ)..m, g ρ
  have hG_nn : ∀ m ∈ Ico (0 : ℝ) 1, 0 ≤ G m := fun m hm ↦ by
    refine intervalIntegral.integral_nonneg hm.1 fun ρ hρ ↦ ?_
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
    · dsimp only [g, lowerDecayRatio]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      exact hL₀_pos.le
    · dsimp only [g, lowerDecayRatio]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hρ_pos h.not_gt)]
      exact div_nonneg (hD.nonneg ρ ⟨hρ_pos.le, hρ.2.trans_lt hm.2⟩)
        (Real.rpow_pos_of_pos hρ_pos a).le
  have hG_der : ∀ m ∈ Ioo (0 : ℝ) 1, HasDerivAt G (D m / m ^ a) m := fun m hm ↦ by
    have hInt : IntervalIntegrable g volume 0 m :=
      (hg_cont.mono (uIcc_of_le hm.1.le ▸ fun _ (hρ : _ ∈ Icc 0 m) ↦
        ⟨hρ.1, hρ.2.trans_lt hm.2⟩)).intervalIntegrable
    have hder := intervalIntegral.integral_hasDerivAt_right hInt
      ((hg_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo m hm)
      (hg_cont.continuousAt (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) Ioo_subset_Ico_self))
    have hg_eq : g m = D m / m ^ a := by
      dsimp only [g, lowerDecayRatio]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hm.1 h.not_gt
    exact hder.congr_deriv hg_eq
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * lowerMMap D f a γ v ρ)⁻¹
  have hφ_cont : ContinuousOn φ (Ioo 0 1) :=
    ContinuousOn.inv₀ ((hf.continuousOn.mono Ioo_subset_Icc_self).mul
      ((lowerMMap_continuousOn hD hf hγ).mono Ioo_subset_Ioc_self))
      fun ρ hρ ↦ (mul_pos (hf.pos ρ (Ioo_subset_Ioc_self hρ))
        (lowerMMap_mem_Ioo hD hf hγ hv hρ).1).ne'
  have hφ_int : ∀ r ∈ Ico s 1, IntegrableOn φ (Ioc s r) := fun r hr ↦
    ((hφ_cont.mono fun ρ (hρ : ρ ∈ Icc s r) ↦
      ⟨hs.1.trans_le hρ.1, hρ.2.trans_lt hr.2⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ r ∈ Ico s 1,
      ∫ ρ in Ioc s r, ‖φ ρ‖ ≤ (γ / v ^ 2) * G (lowerMMap D f a γ v s) := fun r hr ↦ by
    have hsub : Icc s r ⊆ Ioo 0 1 := fun ρ hρ ↦ ⟨hs.1.trans_le hρ.1, hρ.2.trans_lt hr.2⟩
    have hφ_cc : ContinuousOn φ (Icc s r) := hφ_cont.mono hsub
    have hm_oo : ∀ ρ ∈ Icc s r, lowerMMap D f a γ v ρ ∈ Ioo 0 1 := fun ρ hρ ↦
      lowerMMap_mem_Ioo hD hf hγ hv (hsub hρ)
    have hcomp_cont : ContinuousOn (fun ρ ↦ G (lowerMMap D f a γ v ρ)) (Icc s r) := fun ρ hρ ↦
      (hG_der _ (hm_oo ρ hρ)).continuousAt.comp_continuousWithinAt
        (((lowerMMap_continuousOn hD hf hγ).mono (hsub.trans Ioo_subset_Ioc_self)) ρ hρ)
    have hcomp_der : ∀ ρ ∈ Ioo s r,
        HasDerivAt (fun t ↦ G (lowerMMap D f a γ v t)) (-(v ^ 2 / γ) * φ ρ) ρ := fun ρ hρ ↦ by
      have hρ_oo : ρ ∈ Ioo 0 1 := hsub (Ioo_subset_Icc_self hρ)
      have hm_ρ := hm_oo ρ (Ioo_subset_Icc_self hρ)
      have hder := (hG_der _ hm_ρ).comp ρ (lowerMMap_hasDerivAt hD hf hγ hv hρ_oo)
      refine hder.congr_deriv ?_
      have hD_ne : D (lowerMMap D f a γ v ρ) ≠ 0 := (hD.pos _ hm_ρ).ne'
      have hm_ne : lowerMMap D f a γ v ρ ≠ 0 := hm_ρ.1.ne'
      have ha_ne : (lowerMMap D f a γ v ρ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hm_ρ.1 a).ne'
      have hrpow_div : (lowerMMap D f a γ v ρ) ^ (a - 1) / (lowerMMap D f a γ v ρ) ^ a =
          (lowerMMap D f a γ v ρ)⁻¹ := by
        rw [Real.rpow_sub hm_ρ.1 a 1, Real.rpow_one]
        field_simp [hm_ne, ha_ne]
      dsimp only [φ]
      calc (D (lowerMMap D f a γ v ρ) / (lowerMMap D f a γ v ρ) ^ a) *
            (-(v ^ 2 / γ) * (lowerMMap D f a γ v ρ) ^ (a - 1) /
              (f ρ * D (lowerMMap D f a γ v ρ)))
          = -(v ^ 2 / γ) * ((lowerMMap D f a γ v ρ) ^ (a - 1) / (lowerMMap D f a γ v ρ) ^ a) *
              (D (lowerMMap D f a γ v ρ) / D (lowerMMap D f a γ v ρ)) * (f ρ)⁻¹ := by ring
        _ = -(v ^ 2 / γ) * (f ρ * lowerMMap D f a γ v ρ)⁻¹ := by
            rw [hrpow_div, div_self hD_ne, mul_one, mul_inv]; ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hcomp_cont hcomp_der
      ((uIcc_of_le hr.1).symm ▸ (continuousOn_const.mul hφ_cc)).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hFTC
    have hGr_nn : 0 ≤ G (lowerMMap D f a γ v r) :=
      hG_nn _ (Ioo_subset_Ico_self (hm_oo r ⟨hr.1, le_rfl⟩))
    have h_int_le : ∫ ρ in s..r, φ ρ ≤ (γ / v ^ 2) * G (lowerMMap D f a γ v s) := by
      have hmul : (v ^ 2 / γ) * ∫ ρ in s..r, φ ρ ≤ G (lowerMMap D f a γ v s) := by linarith
      calc ∫ ρ in s..r, φ ρ = (γ / v ^ 2) * ((v ^ 2 / γ) * ∫ ρ in s..r, φ ρ) := by
            field_simp [hv.ne', hγ.ne']
        _ ≤ (γ / v ^ 2) * G (lowerMMap D f a γ v s) :=
            mul_le_mul_of_nonneg_left hmul (div_nonneg hγ.le (sq_nonneg v))
    have heq_norm : ∫ ρ in Ioc s r, ‖φ ρ‖ = ∫ ρ in s..r, φ ρ := by
      rw [intervalIntegral.integral_of_le hr.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg
        (hf.pos ρ ⟨hs.1.trans hρ.1, (hρ.2.trans_lt hr.2).le⟩).le
        (lowerMMap_mem_Ioo hD hf hγ hv ⟨hs.1.trans hρ.1, hρ.2.trans_lt hr.2⟩).1.le))]
    exact heq_norm ▸ h_int_le
  let rSeq : ℕ → ℝ := fun n ↦ 1 - (1 - s) / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, rSeq n ∈ Ico s 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
    refine ⟨?_, sub_lt_self 1 (div_pos (sub_pos.mpr hs.2) (by linarith))⟩
    have hle : (1 - s) / ((n : ℝ) + 2) ≤ (1 - s) / 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hs.2.le) zero_lt_two hn
    dsimp [rSeq]; linarith [hs.2]
  have hr_lim : Tendsto rSeq atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 - s)).div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  have hIoc := integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
    (I := (γ / v ^ 2) * G (lowerMMap D f a γ v s))
    (fun n ↦ hφ_int (rSeq n) (hr_mem n)) hr_lim
    (Eventually.of_forall fun n ↦ hbound (rSeq n) (hr_mem n))
  exact hIoc.mono_set Ioo_subset_Ioc_self

/-- Improper integrability of $\varrho \mapsto (f(\varrho)\,\mathfrak{M}(\varrho))^{-1}$ on
$(s, 1)$ whenever $s \in (s_{-\infty}, 1)$ satisfies $\mathfrak{M}(s) > 0$. -/
theorem limitMMap_inv_integrableOn_Ioo_of_pos {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ioo (sMinusInf f lam) 1) (hpos : 0 < limitMMap D f lam γ v s) :
    IntegrableOn (fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹) (Ioo s 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  let s₁ := max s s_lo
  have hs₁_oo : s₁ ∈ Ioo (sMinusInf f lam) 1 := ⟨lt_max_of_lt_left hs.1, max_lt hs.2 hs_lo.2⟩
  have hs₁_01 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans hs₁_oo.1, hs₁_oo.2⟩
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hcont_right : ContinuousOn φ (Icc s₁ 1 \ {1}) := by
    have hsub_oo : Icc s₁ 1 \ {1} ⊆ Ioo (sMinusInf f lam) 1 := fun ρ hρ ↦
      ⟨hs₁_oo.1.trans_le hρ.1.1, lt_of_le_of_ne hρ.1.2 (by simpa using hρ.2)⟩
    have hsub_cc : Icc s₁ 1 \ {1} ⊆ Icc (sMinusInf f lam) 1 := hsub_oo.trans Ioo_subset_Icc_self
    refine ContinuousOn.inv₀ ((hf.base.continuousOn.mono fun ρ hρ ↦
      ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub_oo hρ).1).le, (hsub_oo hρ).2.le⟩).mul
      ((limitMMap_continuousOn hD hf hreg hv).mono hsub_cc)) fun ρ hρ ↦ ?_
    have hρ_oo := hsub_oo hρ
    exact (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans hρ_oo.1, hρ_oo.2.le⟩)
      (limitMMap_pos_upward hD hf hreg hv hs.1.le (le_max_left s s_lo |>.trans hρ.1.1)
        hρ_oo.2 hpos)).ne'
  have hmeas_right : AEStronglyMeasurable φ (volume.restrict (Ioo s₁ 1)) :=
    (hcont_right.mono fun _ (hρ : _ ∈ Ioo s₁ 1) ↦
      ⟨⟨hρ.1.le, hρ.2.le⟩, ne_of_lt hρ.2⟩).aestronglyMeasurable measurableSet_Ioo
  have hint_right : IntegrableOn φ (Ioo s₁ 1) := by
    refine (integrableOn_inv_f_lowerMMap hD hf.base hγ hv hs₁_01).mono' hmeas_right
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_)
    have hρ_ico : ρ ∈ Ico s_lo 1 := ⟨(le_max_right s s_lo).trans hρ.1.le, hρ.2⟩
    have hρ_01 : ρ ∈ Ioo 0 1 := ⟨hs₁_01.1.trans hρ.1, hρ.2⟩
    have hmL_pos := (lowerMMap_mem_Ioo hD hf.base hγ hv hρ_01).1
    have hf_pos := hf.base.pos ρ (Ioo_subset_Ioc_self hρ_01)
    have hM_ge := (hlb ρ hρ_ico).2
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hf_pos.le
      (hmL_pos.trans_le hM_ge).le))]
    exact inv_anti₀ (mul_pos hf_pos hmL_pos) (mul_le_mul_of_nonneg_left hM_ge hf_pos.le)
  have hint_ioc_right : IntegrableOn φ (Ioc s₁ 1) :=
    hint_right.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint_left : IntegrableOn φ (Ioc s s₁) := by
    have hcont_left : ContinuousOn φ (Icc s s₁) := by
      have hsub : Icc s s₁ ⊆ Ioo (sMinusInf f lam) 1 := fun ρ hρ ↦
        ⟨hs.1.trans_le hρ.1, hρ.2.trans_lt hs₁_oo.2⟩
      refine ContinuousOn.inv₀ ((hf.base.continuousOn.mono fun ρ hρ ↦
        ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub hρ).1).le, (hsub hρ).2.le⟩).mul
        ((limitMMap_continuousOn hD hf hreg hv).mono (hsub.trans Ioo_subset_Icc_self)))
        fun ρ hρ ↦ ?_
      exact (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub hρ).1, (hsub hρ).2.le⟩)
        (limitMMap_pos_upward hD hf hreg hv hs.1.le hρ.1 (hsub hρ).2 hpos)).ne'
    exact hcont_left.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoc_union : Ioc s 1 = Ioc s s₁ ∪ Ioc s₁ 1 :=
    (Ioc_union_Ioc_eq_Ioc (le_max_left s s_lo) hs₁_oo.2.le).symm
  exact (hIoc_union ▸ hint_left.union hint_ioc_right).mono_set Ioo_subset_Ioc_self

/-- Difference identity $\zeta(s_2) - \zeta(s_1) = \frac{v}{\gamma} \int_{s_1}^{s_2}
\frac{d\varrho}{f(\varrho)\,\mathfrak{M}(\varrho)}$ when $\mathfrak{M}(s_1) > 0$. -/
theorem zetaMap_sub_eq {D f : ℝ → ℝ} {a b κ lam γ v s₁ s₂ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₁ : s₁ ∈ Ioo (sMinusInf f lam) 1) (hs₂ : s₂ ∈ Ioo (sMinusInf f lam) 1)
    (hle : s₁ ≤ s₂) (hpos : 0 < limitMMap D f lam γ v s₁) :
    zetaMap D f lam γ v s₂ - zetaMap D f lam γ v s₁ =
      (v / γ) * ∫ ρ in s₁..s₂, (f ρ * limitMMap D f lam γ v ρ)⁻¹ := by
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hint₁ : IntegrableOn φ (Ioc s₁ 1) :=
    (limitMMap_inv_integrableOn_Ioo_of_pos hD hf hreg hv hs₁ hpos).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint₂ : IntegrableOn φ (Ioc s₂ 1) := hint₁.mono_set (Ioc_subset_Ioc_left hle)
  have hint₁₂ : IntegrableOn φ (Ioc s₁ s₂) := hint₁.mono_set (Ioc_subset_Ioc_right hs₂.2.le)
  have hdisj : Disjoint (Ioc s₁ s₂) (Ioc s₂ 1) := by
    rw [disjoint_left]; intro ρ h₁ h₂; exact h₁.2.not_gt h₂.1
  have hsplit : ∫ ρ in Ioc s₁ 1, φ ρ = (∫ ρ in Ioc s₁ s₂, φ ρ) + ∫ ρ in Ioc s₂ 1, φ ρ := by
    rw [← setIntegral_union hdisj measurableSet_Ioc hint₁₂ hint₂,
      Ioc_union_Ioc_eq_Ioc hle hs₂.2.le]
  rw [zetaMap_apply, zetaMap_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, hsplit, intervalIntegral.integral_of_le hle]
  ring

/-- Derivative of $\zeta$ at any $s \in (s_{-\infty}, 1)$ where $\mathfrak{M}(s) > 0$:
$\zeta'(s) = \frac{v}{\gamma} \frac{1}{f(s)\,\mathfrak{M}(s)}$. -/
theorem zetaMap_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ioo (sMinusInf f lam) 1) (hpos : 0 < limitMMap D f lam γ v s) :
    HasDerivAt (zetaMap D f lam γ v)
      ((v / γ) * (f s * limitMMap D f lam γ v s)⁻¹) s := by
  have hcont := (limitMMap_continuousOn hD hf hreg hv).continuousAt (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto (Ioi_mem_nhds hpos))
  let s₀ := max ((sMinusInf f lam + s) / 2) (s - δ / 2)
  let s₂ := min ((s + 1) / 2) (s + δ / 2)
  have hs₀_gt : sMinusInf f lam < s₀ := lt_max_of_lt_left (by linarith [hs.1])
  have hs₀_lt : s₀ < s := max_lt (by linarith [hs.1]) (by linarith)
  have hs₂_gt : s < s₂ := lt_min (by linarith [hs.2]) (by linarith)
  have hs₂_lt1 : s₂ < 1 := min_lt_of_left_lt (by linarith [hs.2])
  have hs₀_oo : s₀ ∈ Ioo (sMinusInf f lam) 1 := ⟨hs₀_gt, hs₀_lt.trans hs.2⟩
  have hs₀_pos : 0 < limitMMap D f lam γ v s₀ := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs₀_lt)]
    linarith [le_max_right ((sMinusInf f lam + s) / 2) (s - δ / 2)]
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hsub : Icc s₀ s₂ ⊆ Ioo (sMinusInf f lam) 1 := fun ρ hρ ↦
    ⟨hs₀_gt.trans_le hρ.1, hρ.2.trans_lt hs₂_lt1⟩
  have hφ_cont : ContinuousOn φ (Icc s₀ s₂) :=
    ContinuousOn.inv₀ ((hf.base.continuousOn.mono fun ρ hρ ↦
      ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub hρ).1).le, (hsub hρ).2.le⟩).mul
      ((limitMMap_continuousOn hD hf hreg hv).mono (hsub.trans Ioo_subset_Icc_self)))
      fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub hρ).1,
        (hsub hρ).2.le⟩) (limitMMap_pos_upward hD hf hreg hv hs₀_oo.1.le hρ.1 (hsub hρ).2
        hs₀_pos)).ne'
  have hInt : IntervalIntegrable φ volume s₀ s₂ :=
    (uIcc_of_le (hs₀_lt.trans hs₂_gt).le ▸ hφ_cont).intervalIntegrable
  have hprim : HasDerivAt (fun r ↦ zetaMap D f lam γ v s₀ + (v / γ) * ∫ ρ in s₀..r, φ ρ)
      ((v / γ) * φ s) s :=
    ((intervalIntegral.integral_hasDerivAt_right
      (hInt.mono_set (by rw [uIcc_of_le hs₀_lt.le, uIcc_of_le (hs₀_lt.trans hs₂_gt).le]
                         exact Icc_subset_Icc_right hs₂_gt.le))
      ((hφ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
        ⟨hs₀_lt, hs₂_gt⟩)
      (hφ_cont.continuousAt (Icc_mem_nhds hs₀_lt hs₂_gt))).const_mul (v / γ)).const_add
        (zetaMap D f lam γ v s₀)
  refine hprim.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs₀_lt hs₂_gt)
    fun r hr ↦ ?_)
  dsimp only
  have hsub_eq := zetaMap_sub_eq hD hf hreg hv hs₀_oo
    (hsub (Ioo_subset_Icc_self hr)) hr.1.le hs₀_pos
  linarith

/-- Leftmost threshold $s_0 \in [s_{-\infty}, 1)$ above which $\mathfrak{M} > 0$ on $(s_0, 1)$. -/
noncomputable def orbitExitS (D f : ℝ → ℝ) (lam γ v : ℝ) : ℝ :=
  sInf {s ∈ Icc (sMinusInf f lam) 1 | ∀ r ∈ Ioo s 1, 0 < limitMMap D f lam γ v r}

/-- Defining equality for `orbitExitS`. -/
theorem orbitExitS_def (D f : ℝ → ℝ) (lam γ v : ℝ) :
    orbitExitS D f lam γ v =
      sInf {s ∈ Icc (sMinusInf f lam) 1 | ∀ r ∈ Ioo s 1, 0 < limitMMap D f lam γ v r} := by
  rfl

/-- Membership `orbitExitS ∈ [s_{-∞}, 1)`. -/
theorem orbitExitS_mem_Ico {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : orbitExitS D f lam γ v ∈ Ico (sMinusInf f lam) 1 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  let S : Set ℝ := {s ∈ Icc (sMinusInf f lam) 1 | ∀ r ∈ Ioo s 1, 0 < limitMMap D f lam γ v r}
  have hs_lo_mem : s_lo ∈ S := ⟨⟨hs_lo.1.le, hs_lo.2.le⟩, fun r hr ↦
    (lowerMMap_mem_Ioo hD hf.base hγ hv
      ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_lo.1.trans hr.1), hr.2⟩).1.trans_le
      (hlb r ⟨hr.1.le, hr.2⟩).2⟩
  exact ⟨le_csInf ⟨s_lo, hs_lo_mem⟩ fun _ (h : _ ∈ S) ↦ h.1.1,
    (csInf_le ⟨sMinusInf f lam, fun _ (h : _ ∈ S) ↦ h.1.1⟩ hs_lo_mem).trans_lt hs_lo.2⟩

/-- Characterization of the open positivity domain of `limitMMap`:
`{s ∈ (s_{-∞}, 1) | 0 < limitMMap s} = (orbitExitS, 1)`. -/
theorem mem_Ioo_orbitExitS_iff {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    s ∈ Ioo (orbitExitS D f lam γ v) 1 ↔
      s ∈ Ioo (sMinusInf f lam) 1 ∧ 0 < limitMMap D f lam γ v s := by
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  let S : Set ℝ := {u ∈ Icc (sMinusInf f lam) 1 | ∀ r ∈ Ioo u 1, 0 < limitMMap D f lam γ v r}
  have hS_ne : S.Nonempty := ⟨1, ⟨⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩,
    fun r hr ↦ absurd (hr.1.trans hr.2) (lt_irrefl _)⟩⟩
  have hS_bdd : BddBelow S := ⟨sMinusInf f lam, fun _ h ↦ h.1.1⟩
  constructor
  · intro hs
    obtain ⟨u, hu_mem, hu_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hs.1
    exact ⟨⟨hexit.1.trans_lt hs.1, hs.2⟩, hu_mem.2 s ⟨hu_lt, hs.2⟩⟩
  · rintro ⟨hs, hpos⟩
    have hcont := (limitMMap_continuousOn hD hf hreg hv).continuousAt (Icc_mem_nhds hs.1 hs.2)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto (Ioi_mem_nhds hpos))
    let u := max ((sMinusInf f lam + s) / 2) (s - δ / 2)
    have hu_gt : sMinusInf f lam < u := lt_max_of_lt_left (by linarith [hs.1])
    have hu_lt : u < s := max_lt (by linarith [hs.1]) (by linarith)
    have hu_pos : 0 < limitMMap D f lam γ v u := by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu_lt)]
      linarith [le_max_right ((sMinusInf f lam + s) / 2) (s - δ / 2)]
    have hu_mem : u ∈ S := ⟨⟨hu_gt.le, (hu_lt.trans hs.2).le⟩, fun r hr ↦
      limitMMap_pos_upward hD hf hreg hv hu_gt.le hr.1.le hr.2 hu_pos⟩
    exact ⟨(csInf_le hS_bdd hu_mem).trans_lt hu_lt, hs.2⟩

/-- Positivity on `(orbitExitS, 1)`. -/
theorem limitMMap_pos_of_orbitExitS_lt {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ioo (orbitExitS D f lam γ v) 1) :
    0 < limitMMap D f lam γ v s :=
  ((mem_Ioo_orbitExitS_iff hD hf hreg hv).mp hs).2

/-- At `s = orbitExitS`, if `sMinusInf f lam < orbitExitS`, then `limitMMap` vanishes at `s`. -/
theorem limitMMap_orbitExitS_eq_zero_of_lt {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hlt : sMinusInf f lam < orbitExitS D f lam γ v) :
    limitMMap D f lam γ v (orbitExitS D f lam γ v) = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  exact (((mem_Ioo_orbitExitS_iff hD hf hreg hv).mpr ⟨⟨hlt, hexit.2⟩, hpos⟩).1).false

/-- If `0 < limitMMap (sMinusInf f lam)`, then `orbitExitS = sMinusInf f lam`. -/
theorem orbitExitS_eq_sMinusInf_of_pos {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hpos : 0 < limitMMap D f lam γ v (sMinusInf f lam)) :
    orbitExitS D f lam γ v = sMinusInf f lam := by
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  refine le_antisymm ?_ hexit.1
  exact csInf_le ⟨sMinusInf f lam, fun _ h ↦ h.1.1⟩
    ⟨⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩,
      fun r hr ↦ limitMMap_pos_upward hD hf hreg hv le_rfl hr.1.le hr.2 hpos⟩

/-- Strict monotonicity of $\zeta$ on `(orbitExitS, 1]`. -/
theorem zetaMap_strictMonoOn {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    StrictMonoOn (zetaMap D f lam γ v) (Ioc (orbitExitS D f lam γ v) 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁_oo : s₁ ∈ Ioo (sMinusInf f lam) 1 := ⟨hexit.1.trans_lt hs₁.1, hlt.trans_le hs₂.2⟩
  have hpos₁ : 0 < limitMMap D f lam γ v s₁ :=
    limitMMap_pos_of_orbitExitS_lt hD hf hreg hv ⟨hs₁.1, hs₁_oo.2⟩
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hsub_oo : Ioo s₁ 1 ⊆ Ioo (sMinusInf f lam) 1 := fun _ hρ ↦ ⟨hs₁_oo.1.trans hρ.1, hρ.2⟩
  have hφ_pos : ∀ ρ ∈ Ioo s₁ 1, 0 < φ ρ := fun ρ hρ ↦ inv_pos.mpr (mul_pos
    (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_oo hρ).1, hρ.2.le⟩)
    (limitMMap_pos_upward hD hf hreg hv hs₁_oo.1.le hρ.1.le hρ.2 hpos₁))
  rcases eq_or_lt_of_le hs₂.2 with rfl | hs₂_lt1
  · rw [zetaMap_one, zetaMap_apply]
    refine mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hv hγ)) ?_
    let sₘ := (s₁ + 1) / 2
    let sᵣ := (sₘ + 1) / 2
    have hsₘ_lt : s₁ < sₘ := by dsimp [sₘ]; linarith [hlt]
    have hsᵣ_gt : sₘ < sᵣ := by dsimp [sₘ, sᵣ]; linarith [hlt]
    have hsᵣ_lt1 : sᵣ < 1 := by dsimp [sₘ, sᵣ]; linarith [hlt]
    have hsub_mr : Icc sₘ sᵣ ⊆ Ioo s₁ 1 := fun _ hρ ↦
      ⟨hsₘ_lt.trans_le hρ.1, hρ.2.trans_lt hsᵣ_lt1⟩
    have hφ_cont : ContinuousOn φ (Icc sₘ sᵣ) := ContinuousOn.inv₀
      ((hf.base.continuousOn.mono fun ρ hρ ↦
        ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub_oo (hsub_mr hρ)).1).le,
          (hsub_oo (hsub_mr hρ)).2.le⟩).mul
        ((limitMMap_continuousOn hD hf hreg hv).mono
          (hsub_mr.trans (hsub_oo.trans Ioo_subset_Icc_self))))
      fun ρ hρ ↦ (inv_pos.mp (hφ_pos ρ (hsub_mr hρ))).ne'
    have hpos_int : 0 < ∫ ρ in sₘ..sᵣ, φ ρ := intervalIntegral.integral_pos hsᵣ_gt hφ_cont
      (fun ρ hρ ↦ (hφ_pos ρ (hsub_mr (Ioc_subset_Icc_self hρ))).le)
      ⟨sₘ, left_mem_Icc.mpr hsᵣ_gt.le, hφ_pos sₘ ⟨hsₘ_lt, hsᵣ_gt.trans hsᵣ_lt1⟩⟩
    have hint := limitMMap_inv_integrableOn_Ioo_of_pos hD hf hreg hv hs₁_oo hpos₁
    have hle_int := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo
      fun ρ hρ ↦ (hφ_pos ρ hρ).le)
      (Filter.Eventually.of_forall fun ρ (hρ : ρ ∈ Ioc sₘ sᵣ) ↦ hsub_mr (Ioc_subset_Icc_self hρ))
    rw [intervalIntegral.integral_of_le hsᵣ_gt.le] at hpos_int
    exact hpos_int.trans_le hle_int
  · have hs₂_oo : s₂ ∈ Ioo (sMinusInf f lam) 1 := ⟨hexit.1.trans_lt hs₂.1, hs₂_lt1⟩
    have hsub_12 : Icc s₁ s₂ ⊆ Ioo (sMinusInf f lam) 1 := fun ρ hρ ↦
      ⟨hs₁_oo.1.trans_le hρ.1, hρ.2.trans_lt hs₂_lt1⟩
    have hφ_cont : ContinuousOn φ (Icc s₁ s₂) := ContinuousOn.inv₀
      ((hf.base.continuousOn.mono fun ρ hρ ↦
        ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub_12 hρ).1).le, (hsub_12 hρ).2.le⟩).mul
        ((limitMMap_continuousOn hD hf hreg hv).mono (hsub_12.trans Ioo_subset_Icc_self)))
      fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_12 hρ).1,
        (hsub_12 hρ).2.le⟩) (limitMMap_pos_upward hD hf hreg hv hs₁_oo.1.le hρ.1
          (hsub_12 hρ).2 hpos₁)).ne'
    have hpos_int : 0 < ∫ ρ in s₁..s₂, φ ρ := intervalIntegral.integral_pos hlt hφ_cont
      (fun ρ hρ ↦ (inv_nonneg.mpr (mul_nonneg (hf.base.pos ρ
        ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_12 (Ioc_subset_Icc_self hρ)).1,
          (hsub_12 (Ioc_subset_Icc_self hρ)).2.le⟩).le
        (limitMMap_pos_upward hD hf hreg hv hs₁_oo.1.le hρ.1.le
          (hsub_12 (Ioc_subset_Icc_self hρ)).2 hpos₁).le)))
      ⟨s₁, left_mem_Icc.mpr hlt.le, inv_pos.mpr (mul_pos (hf.base.pos s₁
        ⟨hf.sMinusInf_mem_Ioo.1.trans hs₁_oo.1, hs₁_oo.2.le⟩) hpos₁)⟩
    have hdiff := zetaMap_sub_eq hD hf hreg hv hs₁_oo hs₂_oo hlt.le hpos₁
    have hmul : 0 < (v / γ) * ∫ ρ in s₁..s₂, φ ρ := mul_pos (div_pos hv hγ) hpos_int
    linarith

/-- Left limit $\lim_{s \nearrow 1} \zeta(s) = 0$. -/
theorem zetaMap_tendsto_one {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : Tendsto (zetaMap D f lam γ v) (𝓝[≤] 1) (𝓝 0) := by
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hs_lo_pos : 0 < limitMMap D f lam γ v s_lo :=
    (lowerMMap_mem_Ioo hD hf.base hγ hv
      ⟨hf.sMinusInf_mem_Ioo.1.trans hs_lo.1, hs_lo.2⟩).1.trans_le (hlb s_lo ⟨le_rfl, hs_lo.2⟩).2
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hint : Integrable ((Ioo s_lo 1).indicator φ) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (limitMMap_inv_integrableOn_Ioo_of_pos hD hf hreg hv hs_lo hs_lo_pos)
  have hvol : Tendsto (fun r ↦ volume (Ioo r 1)) (𝓝[≤] (1 : ℝ)) (𝓝 0) := by
    have hsub0 : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[≤] 1) (𝓝 0) := by
      simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iic 1) (a := 1)))
    have h0 : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hsub0).congr fun r ↦
      (Real.volume_Ioo (a := r) (b := 1)).symm
  have hset := hint.tendsto_setIntegral_nhds_zero hvol
  have hev : (fun r ↦ -(v / γ) * ∫ ρ in Ioo r 1, (Ioo s_lo 1).indicator φ ρ) =ᶠ[𝓝[≤] 1]
      zetaMap D f lam γ v := by
    filter_upwards [inter_mem_nhdsWithin (Iic 1) (Ioi_mem_nhds hs_lo.2)] with r hr
    rw [zetaMap_apply]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ (hρ : ρ ∈ Ioo r 1) ↦ ?_
    rw [Set.indicator_of_mem (s := Ioo s_lo 1) ⟨hr.2.trans hρ.1, hρ.2⟩]
  simpa only [mul_zero] using ((tendsto_const_nhds (x := -(v / γ))).mul hset).congr' hev

end ZetaMap

end Papers.arxiv_2202_07748
