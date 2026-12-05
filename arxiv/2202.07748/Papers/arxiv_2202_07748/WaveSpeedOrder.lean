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

public import Papers.arxiv_2202_07748.OrbitUniqueness

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ordering, Bounds, and Asymptotic Limits of $\mathfrak{M}_v$

Monotonicity, scaling inequality `(3.33)`, $\mathcal{G}$-bounds, small-$v$ uniform convergence
$\mathfrak{M}_v \to 0$, and large-$v$ limit
$\mathfrak{M}_v \to 1$ from Section 3.4 of Mitra, Hughes, Sonner, Eberl, and Dockery
(`arXiv:2202.07748`). Continuity with respect to $v$ and the combined Theorem 3.5 are proved in
`Papers/arxiv_2202_07748/WaveSpeedContinuity.lean`.

## Main declarations

* `Papers.arxiv_2202_07748.limitMMap_le_epsMMap_of_v_lt`
* `Papers.arxiv_2202_07748.limitMMap_v_mono`
* `Papers.arxiv_2202_07748.limitMMap_v_phi_scale_le`
* `Papers.arxiv_2202_07748.limitMMap_v_strictMono_of_pos`
* `Papers.arxiv_2202_07748.limitMMap_v_phi_lt_gIntegral`
* `Papers.arxiv_2202_07748.limitMMap_v_phi_le_max_gIntegral`
* `Papers.arxiv_2202_07748.cor_Bounds`
* `Papers.arxiv_2202_07748.limitMMap_v_tendsto_zero_uniform`
* `Papers.arxiv_2202_07748.limitMMap_v_tendsto_zero`
* `Papers.arxiv_2202_07748.limitMMap_v_tendsto_one`

## Source correspondence

- `ms.tex`:
  - Section 3.4 (--, `ms.tex:935-999, 1012-1016`).

## Formalization Notes

See `README.md#formalization-notes` for  `(i)` and :
1. Monotonicity in $v$ is non-decreasing globally and strictly increasing wherever
   $\mathfrak{M}_{v_2}(s) > 0$ (as shown in Section 3.5, $\mathfrak{M}_v(s) = 0$ for small $v$).
2. The strict integral estimate at `ms.tex:949` omitted $-\Phi(\varepsilon)$ on the left-hand side;
   comparing $\mathfrak{M}_{v_1}$ directly against $\mathfrak{M}_{v_2}^\varepsilon$ retains
   $+\Phi(\varepsilon) > 0$ on the right-hand side.
3. The upper bound $\Phi(\mathfrak{M}_v(s)) \le (v/\gamma)^2 \mathcal{G}(s)$ requires
   $\mathcal{G}(s) \ge 0$ (or $\mathfrak{M}_v(s) > 0$), and holds with equality at $s = 1$.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Ordering, Scaling `(3.33)`, and Strict Monotonicity in $v$ -/

section WaveSpeedOrder

/-- Cross-speed upper comparison: if `0 < v₁ < v₂`, then `limitMMap v₁ s ≤ epsMMap v₂ ε s`
on `[s_{-∞}, 1]` for every `ε ∈ (0, 1)`. -/
theorem limitMMap_le_epsMMap_of_v_lt {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ ε s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂) (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (sMinusInf f lam) 1) :
    limitMMap D f lam γ v₁ s ≤ epsMMap D f lam γ v₂ ε s := by
  have hv₂ : 0 < v₂ := hv₁.trans hv₁₂
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  by_contra hlt; push Not at hlt
  have hpos_s : 0 < limitMMap D f lam γ v₁ s := epsMMap_mem_Ico.1.trans_lt hlt
  let Z : Set ℝ := {r ∈ Icc s 1 | epsMMap D f lam γ v₂ ε r ≤ limitMMap D f lam γ v₁ r}
  have hc₁ : ContinuousOn (limitMMap D f lam γ v₁) (Icc s 1) :=
    (limitMMap_continuousOn hD hf hreg hv₁).mono (Icc_subset_Icc_left hs.1)
  have hc₂ : ContinuousOn (epsMMap D f lam γ v₂ ε) (Icc s 1) :=
    (epsMMap_continuousOn hD hf hreg hv₂ hε).mono (Icc_subset_Icc_left hs.1)
  have hZ_cl : IsClosed Z := by
    convert (hc₂.sub hc₁).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      using 1
    ext r; simp [Z]
  let s₁ := sSup Z
  have hs₁_Z : s₁ ∈ Z := hZ_cl.csSup_mem ⟨s, ⟨le_rfl, hs.2⟩, hlt.le⟩ ⟨1, fun _ h ↦ h.1.2⟩
  have hs₁_lt : s₁ < 1 := lt_of_le_of_ne hs₁_Z.1.2 fun h1 ↦ by
    have hle := hs₁_Z.2
    rw [h1, epsMMap_one hD hf hreg hv₂ hε, limitMMap_one hD hf hreg hv₁] at hle
    linarith [hε.1]
  have hlt_right : ∀ ρ ∈ Ioc s₁ 1, limitMMap D f lam γ v₁ ρ < epsMMap D f lam γ v₂ ε ρ := by
    intro ρ hρ; by_contra hge; push Not at hge
    exact (le_csSup (⟨1, fun _ q ↦ q.1.2⟩ : BddAbove Z)
      ⟨⟨hs₁_Z.1.1.trans hρ.1.le, hρ.2⟩, hge⟩).not_gt hρ.1
  have hm_eq : epsMMap D f lam γ v₂ ε s₁ = limitMMap D f lam γ v₁ s₁ := by
    refine le_antisymm hs₁_Z.2 ?_
    have hle_nhds : 𝓝[>] s₁ ≤ 𝓝[Icc s 1] s₁ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi s₁) (Iio_mem_nhds hs₁_lt))
      fun ρ hρ ↦ ⟨hs₁_Z.1.1.trans hρ.1.le, hρ.2.le⟩)
    exact le_of_tendsto_of_tendsto ((hc₁ s₁ hs₁_Z.1).tendsto.mono_left hle_nhds)
      ((hc₂ s₁ hs₁_Z.1).tendsto.mono_left hle_nhds)
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi s₁) (Iio_mem_nhds hs₁_lt))
        fun ρ hρ ↦ (hlt_right ρ ⟨hρ.1, hρ.2.le⟩).le)
  have hm₁_pos : 0 < limitMMap D f lam γ v₁ s₁ :=
    limitMMap_pos_upward hD hf hreg hv₁ hs.1 hs₁_Z.1.1 hs₁_lt hpos_s
  have hpos₂ : ∀ ρ ∈ Ioo s₁ 1, 0 < epsMMap D f lam γ v₂ ε ρ := fun ρ hρ ↦
    limitMMap_mem_Ico.1.trans_lt (hlt_right ρ ⟨hρ.1, hρ.2.le⟩)
  have hs₁_cc : s₁ ∈ Icc (sMinusInf f lam) 1 := ⟨hs.1.trans hs₁_Z.1.1, hs₁_lt.le⟩
  have hI₁ := limitMMap_integral_eq hD hf hreg hv₁ hs₁_cc hm₁_pos
  have hI₂ := epsMMap_integral_eq hD hf hreg hv₂ hε hs₁_cc hpos₂
  have hi₁ : IntervalIntegrable (fun ρ ↦ (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ)
      volume s₁ 1 := limitMMap_intervalIntegrable_Icc hD hf hreg hv₁ hs₁_cc
  have hi₂ : IntervalIntegrable (fun ρ ↦ (epsMMap D f lam γ v₂ ε ρ - ell f lam γ ρ) / f ρ)
      volume s₁ 1 := by
    have hsub_oc : Icc s₁ 1 ⊆ Ioc 0 1 := fun _ hρ ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₁_cc.1.trans hρ.1), hρ.2⟩
    exact ((uIcc_of_le hs₁_lt.le).symm ▸
      (((hc₂.mono (Icc_subset_Icc_left hs₁_Z.1.1)).sub
        ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
        (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
        fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne')).intervalIntegrable
  have hle_int : ∫ ρ in s₁..1, (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ ≤
      ∫ ρ in s₁..1, (epsMMap D f lam γ v₂ ε ρ - ell f lam γ ρ) / f ρ :=
    intervalIntegral.integral_mono_on hs₁_lt.le hi₁ hi₂ fun ρ hρ ↦ by
      have hf_pos := hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₁_cc.1.trans hρ.1), hρ.2⟩
      refine div_le_div_of_nonneg_right ?_ hf_pos.le
      rcases eq_or_lt_of_le hρ.1 with rfl | hgt
      · linarith [hm_eq]
      · linarith [hlt_right ρ ⟨hgt, hρ.2⟩]
  have hΦ₁_pos : 0 < phiFunc D (limitMMap D f lam γ v₁ s₁) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hm₁_pos
  have hint₁_pos : 0 < ∫ ρ in s₁..1, (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ := by
    have hmul : 0 < (v₁ ^ 2 / γ) *
        ∫ ρ in s₁..1, (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ := hI₁ ▸ hΦ₁_pos
    exact (mul_pos_iff_of_pos_left (div_pos (sq_pos_of_pos hv₁) hγ)).mp hmul
  have hΦ_ε_pos : 0 < phiFunc D ε :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ ⟨hε.1.le, hε.2⟩ hε.1
  have hv_sq : v₁ ^ 2 / γ < v₂ ^ 2 / γ :=
    div_lt_div_of_pos_right (sq_lt_sq' (by linarith) hv₁₂) hγ
  have hcmp : phiFunc D (limitMMap D f lam γ v₁ s₁) < phiFunc D (epsMMap D f lam γ v₂ ε s₁) := by
    have hmul1 : (v₁ ^ 2 / γ) * ∫ ρ in s₁..1, (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ <
        (v₂ ^ 2 / γ) * ∫ ρ in s₁..1, (epsMMap D f lam γ v₂ ε ρ - ell f lam γ ρ) / f ρ :=
      (mul_lt_mul_of_pos_right hv_sq hint₁_pos).trans_le
        (mul_le_mul_of_nonneg_left hle_int (div_nonneg (sq_nonneg v₂) hγ.le))
    linarith [hI₁, hI₂, hΦ_ε_pos]
  linarith [hm_eq ▸ hcmp]

/-- Weak monotonicity in wave speed `v`: if `0 < v₁ ≤ v₂`, then
`limitMMap v₁ s ≤ limitMMap v₂ s` for all `s ∈ [s_{-∞}, 1]`. -/
theorem limitMMap_v_mono {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₁ : 0 < v₁) (hv₁₂ : v₁ ≤ v₂) (hs : s ∈ Icc (sMinusInf f lam) 1) :
    limitMMap D f lam γ v₁ s ≤ limitMMap D f lam γ v₂ s := by
  rcases eq_or_lt_of_le hv₁₂ with rfl | hlt
  · exact le_rfl
  · rw [limitMMap_apply (v := v₂)]
    refine le_csInf ⟨epsMMap D f lam γ v₂ (1 / 2) s, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    exact limitMMap_le_epsMMap_of_v_lt hD hf hreg hv₁ hlt hε hs

/-- Scaling inequality `(3.33)`: for `0 < v₁ ≤ v₂` and
`s ∈ [s_{-∞}, 1]`, `(v₂ / v₁)^2 * Φ(M_{v₁}(s)) ≤ Φ(M_{v₂}(s))`. -/
theorem limitMMap_v_phi_scale_le {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₁ : 0 < v₁) (hv₁₂ : v₁ ≤ v₂) (hs : s ∈ Icc (sMinusInf f lam) 1) :
    (v₂ / v₁) ^ 2 * phiFunc D (limitMMap D f lam γ v₁ s) ≤
      phiFunc D (limitMMap D f lam γ v₂ s) := by
  have hv₂ : 0 < v₂ := hv₁.trans_le hv₁₂
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  rcases eq_or_lt_of_le (limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v₁)
      (s := s)).1 with h0 | hpos₁
  · rw [← h0, phiFunc_zero, mul_zero, ← phiFunc_zero D]
    exact hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico
      limitMMap_mem_Ico.1
  · have hpos₂ : 0 < limitMMap D f lam γ v₂ s :=
      hpos₁.trans_le (limitMMap_v_mono hD hf hreg hv₁ hv₁₂ hs)
    have hI₁ := limitMMap_integral_eq hD hf hreg hv₁ hs hpos₁
    have hI₂ := limitMMap_integral_eq hD hf hreg hv₂ hs hpos₂
    have hi₁ := limitMMap_intervalIntegrable_Icc hD hf hreg hv₁ hs
    have hi₂ := limitMMap_intervalIntegrable_Icc hD hf hreg hv₂ hs
    have hle_int : ∫ ρ in s..1, (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ ≤
        ∫ ρ in s..1, (limitMMap D f lam γ v₂ ρ - ell f lam γ ρ) / f ρ :=
      intervalIntegral.integral_mono_on hs.2 hi₁ hi₂ fun ρ hρ ↦ by
        have hf_pos := hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs.1.trans hρ.1), hρ.2⟩
        refine div_le_div_of_nonneg_right ?_ hf_pos.le
        linarith [limitMMap_v_mono hD hf hreg hv₁ hv₁₂ ⟨hs.1.trans hρ.1, hρ.2⟩]
    have hmul := mul_le_mul_of_nonneg_left hle_int (div_nonneg (sq_nonneg v₂) hγ.le)
    have h_eq : (v₂ / v₁) ^ 2 * phiFunc D (limitMMap D f lam γ v₁ s) =
        (v₂ ^ 2 / γ) * ∫ ρ in s..1, (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ := by
      rw [hI₁]; field_simp [hv₁.ne', hγ.ne']
    linarith [h_eq, hI₂]

/-- Sharp strict monotonicity in wave speed `v`: if
`0 < v₁ < v₂` and `0 < M_{v₂}(s)`, then `M_{v₁}(s) < M_{v₂}(s)`. -/
theorem limitMMap_v_strictMono_of_pos {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂) (hs : s ∈ Icc (sMinusInf f lam) 1)
    (hpos₂ : 0 < limitMMap D f lam γ v₂ s) :
    limitMMap D f lam γ v₁ s < limitMMap D f lam γ v₂ s := by
  rcases eq_or_lt_of_le (limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v₁)
      (s := s)).1 with h0 | hpos₁
  · exact h0 ▸ hpos₂
  · have hΦ₁_pos : 0 < phiFunc D (limitMMap D f lam γ v₁ s) :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hpos₁
    have h_one_lt : 1 < (v₂ / v₁) ^ 2 := by
      rw [one_lt_sq_iff_one_lt_abs, abs_of_pos (div_pos (hv₁.trans hv₁₂) hv₁), one_lt_div hv₁]
      exact hv₁₂
    have hΦ_lt : phiFunc D (limitMMap D f lam γ v₁ s) <
        phiFunc D (limitMMap D f lam γ v₂ s) :=
      (lt_mul_of_one_lt_left hΦ₁_pos h_one_lt).trans_le
        (limitMMap_v_phi_scale_le hD hf hreg hv₁ hv₁₂.le hs)
    exact (hD.strictMonoOn_phiFunc.lt_iff_lt limitMMap_mem_Ico limitMMap_mem_Ico).mp hΦ_lt

end WaveSpeedOrder

/-! ## 2. Upper Bounds and Small-$v$ Limit ( `(ii)`) -/

section UpperBoundsAndSmallV

/-- Strict $\mathcal{G}$-upper bound on positivity points: if `s ∈ [s_{-∞}, 1)` and
`0 < M_v(s)`, then `Φ(M_v(s)) < (v / γ)^2 * 𝒢(s)`. -/
theorem limitMMap_v_phi_lt_gIntegral {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ico (sMinusInf f lam) 1) (hpos : 0 < limitMMap D f lam γ v s) :
    phiFunc D (limitMMap D f lam γ v s) < (v / γ) ^ 2 * gIntegral f lam γ s := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨η, hη, hub⟩ := limitMMap_exists_uniform_upper_bound hD hf hreg hv
  have hI := limitMMap_integral_eq hD hf hreg hv ⟨hs.1, hs.2.le⟩ hpos
  have hi_m := limitMMap_intervalIntegrable_Icc hD hf hreg hv ⟨hs.1, hs.2.le⟩
  have hi_ell : IntervalIntegrable (fun ρ ↦ (1 - ell f lam γ ρ) / f ρ) volume s 1 := by
    have hsub_oc : Icc s 1 ⊆ Ioc 0 1 := fun _ hρ ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs.1.trans hρ.1), hρ.2⟩
    exact ((uIcc_of_le hs.2.le).symm ▸ ((continuousOn_const.sub
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne')).intervalIntegrable
  have hf1_pos : 0 < f 1 := hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩
  let c := η / f 1
  have hc_pos : 0 < c := div_pos hη.1 hf1_pos
  have hint_le : (∫ ρ in s..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ) + c * (1 - s) ≤
      ∫ ρ in s..1, (1 - ell f lam γ ρ) / f ρ := by
    have hconst_int : c * (1 - s) = ∫ _ in s..1, c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst_int, ← intervalIntegral.integral_add hi_m continuousOn_const.intervalIntegrable]
    refine intervalIntegral.integral_mono_on hs.2.le
      (hi_m.add continuousOn_const.intervalIntegrable) hi_ell fun ρ hρ ↦ ?_
    have hρ_cc : ρ ∈ Icc (sMinusInf f lam) 1 := ⟨hs.1.trans hρ.1, hρ.2⟩
    have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_cc.1, hρ_cc.2⟩
    have hf_pos := hf.base.pos ρ hρ_oc
    have hf_le : f ρ ≤ f 1 := hf.base.monotoneOn ⟨hρ_oc.1.le, hρ_oc.2⟩ ⟨zero_le_one, le_rfl⟩ hρ.2
    have hc_le : c ≤ η / f ρ := div_le_div_of_nonneg_left hη.1.le hf_pos hf_le
    have hnum_le : limitMMap D f lam γ v ρ - ell f lam γ ρ + η ≤ 1 - ell f lam γ ρ := by
      linarith [hub ρ hρ_cc]
    calc (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ + c
        ≤ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ + η / f ρ := by gcongr
      _ = (limitMMap D f lam γ v ρ - ell f lam γ ρ + η) / f ρ := by ring
      _ ≤ (1 - ell f lam γ ρ) / f ρ := div_le_div_of_nonneg_right hnum_le hf_pos.le
  have hint_lt : ∫ ρ in s..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ <
      ∫ ρ in s..1, (1 - ell f lam γ ρ) / f ρ := by
    linarith [mul_pos hc_pos (sub_pos.mpr hs.2)]
  have hG_eq := gIntegral_eq_gamma_integral_ell f lam hγ.ne' s
  have hmul := mul_lt_mul_of_pos_left hint_lt (div_pos (sq_pos_of_pos hv) hγ)
  have h_rhs : (v ^ 2 / γ) * ∫ ρ in s..1, (1 - ell f lam γ ρ) / f ρ =
      (v / γ) ^ 2 * gIntegral f lam γ s := by
    rw [hG_eq]; field_simp [hγ.ne']
  linarith [hI, hmul, h_rhs]

/-- Unconditional $\mathcal{G}$-upper bound on `[s_{-∞}, 1]`:
`Φ(M_v(s)) ≤ (v / γ)^2 * max (𝒢(s)) 0`. -/
theorem limitMMap_v_phi_le_max_gIntegral {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Icc (sMinusInf f lam) 1) :
    phiFunc D (limitMMap D f lam γ v s) ≤ (v / γ) ^ 2 * max (gIntegral f lam γ s) 0 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  rcases eq_or_lt_of_le (limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
      (s := s)).1 with h0 | hpos
  · rw [← h0, phiFunc_zero]
    exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
  · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦ by
      rw [h1, limitMMap_one hD hf hreg hv] at hpos; exact lt_irrefl 0 hpos
    have hlt := limitMMap_v_phi_lt_gIntegral hD hf hreg hv ⟨hs.1, hs_lt⟩ hpos
    exact hlt.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))

/-- Upper and scaling bounds on $\Phi(\mathfrak{M}_v)$: for `0 < v₀ ≤ v` and `s ∈ [s_{-∞}, 1]`,
`(v / v₀)^2 * Φ(M_{v₀}(s)) ≤ Φ(M_v(s))`, and whenever `0 ≤ 𝒢(s)`,
`Φ(M_v(s)) ≤ (v / γ)^2 * 𝒢(s)`. -/
theorem cor_Bounds {D f : ℝ → ℝ} {a b κ lam γ v₀ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₀ : 0 < v₀) (hv₀v : v₀ ≤ v) (hs : s ∈ Icc (sMinusInf f lam) 1) :
    (v / v₀) ^ 2 * phiFunc D (limitMMap D f lam γ v₀ s) ≤
        phiFunc D (limitMMap D f lam γ v s) ∧
      (0 ≤ gIntegral f lam γ s →
        phiFunc D (limitMMap D f lam γ v s) ≤ (v / γ) ^ 2 * gIntegral f lam γ s) :=
  ⟨limitMMap_v_phi_scale_le hD hf hreg hv₀ hv₀v hs, fun hG ↦ by
    simpa only [max_eq_left hG] using
      limitMMap_v_phi_le_max_gIntegral hD hf hreg (hv₀.trans_le hv₀v) hs⟩

/-- Uniform convergence $\mathfrak{M}_v(s) \to 0$ as $v \searrow 0$ over
$s \in [s_{-\infty}, 1]$. -/
theorem limitMMap_v_tendsto_zero_uniform {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) δ, ∀ s ∈ Icc (sMinusInf f lam) 1,
      limitMMap D f lam γ v s < ε := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hG_cont : ContinuousOn (gIntegral f lam γ) (Icc (sMinusInf f lam) 1) :=
    (hf.base.continuousOn_gIntegral lam γ).mono fun s hs ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs.1, hs.2⟩
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨sMinusInf f lam, left_mem_Icc.mpr hf.sMinusInf_mem_Ioo_one.2.le⟩ hG_cont
  let C_G : ℝ := max 1 (gIntegral f lam γ s_max)
  have hC_G_pos : 0 < C_G := lt_max_of_lt_left zero_lt_one
  intro ε hε
  let ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hΦ_pos : 0 < phiFunc D ε' :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ ⟨hε'_pos.le, hε'_lt1⟩ hε'_pos
  let δ := γ * Real.sqrt (phiFunc D ε' / C_G)
  have hδ_pos : 0 < δ := mul_pos hγ (Real.sqrt_pos.mpr (div_pos hΦ_pos hC_G_pos))
  refine ⟨δ, hδ_pos, fun v hv s hs ↦ ?_⟩
  have hv_sq : (v / γ) ^ 2 < phiFunc D ε' / C_G := by
    have h1 : v / γ < Real.sqrt (phiFunc D ε' / C_G) := (div_lt_iff₀ hγ).mpr (by
      simpa [δ, mul_comm] using hv.2)
    have h2 : (v / γ) ^ 2 < (Real.sqrt (phiFunc D ε' / C_G)) ^ 2 :=
      sq_lt_sq' (by linarith [div_pos hv.1 hγ]) h1
    rwa [Real.sq_sqrt (div_pos hΦ_pos hC_G_pos).le] at h2
  have hG_le : max (gIntegral f lam γ s) 0 ≤ C_G :=
    max_le ((hs_max hs).trans (le_max_right _ _)) hC_G_pos.le
  have hΦ_lt : phiFunc D (limitMMap D f lam γ v s) < phiFunc D ε' := calc
    phiFunc D (limitMMap D f lam γ v s)
        ≤ (v / γ) ^ 2 * max (gIntegral f lam γ s) 0 :=
          limitMMap_v_phi_le_max_gIntegral hD hf hreg hv.1 hs
    _ ≤ (v / γ) ^ 2 * C_G := mul_le_mul_of_nonneg_left hG_le (sq_nonneg _)
    _ < (phiFunc D ε' / C_G) * C_G := mul_lt_mul_of_pos_right hv_sq hC_G_pos
    _ = phiFunc D ε' := div_mul_cancel₀ _ hC_G_pos.ne'
  have hM_lt := (hD.strictMonoOn_phiFunc.lt_iff_lt limitMMap_mem_Ico ⟨hε'_pos.le, hε'_lt1⟩).mp
    hΦ_lt
  exact hM_lt.trans_le (min_le_left _ _)

/-- Pointwise small-$v$ convergence $\lim_{v \searrow 0} \mathfrak{M}_v(s) = 0$. -/
theorem limitMMap_v_tendsto_zero {D f : ℝ → ℝ} {a b κ lam γ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hs : s ∈ Icc (sMinusInf f lam) 1) :
    Tendsto (fun v ↦ limitMMap D f lam γ v s) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hbd⟩ := limitMMap_v_tendsto_zero_uniform hD hf hreg ε hε
  refine ⟨δ, hδ_pos, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg limitMMap_mem_Ico.1]
  have hv_lt : v < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv] at hdist; exact hdist
  exact hbd v ⟨hv, hv_lt⟩ s hs

end UpperBoundsAndSmallV

/-! ## 3. Large-$v$ Convergence $\mathfrak{M}_v(s) \to 1$ ( `(iii)`) -/

section LargeVLimit

private lemma phiInv_tendsto_atTop {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    Tendsto (phiInv D) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1mδ : 1 - δ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hδ_lt1.le, sub_lt_self 1 hδ_pos⟩
  filter_upwards [eventually_ge_atTop (phiFunc D (1 - δ))] with y hy
  have hΦ_nn : 0 ≤ phiFunc D (1 - δ) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ h1mδ h1mδ.1
  have hy_nn : 0 ≤ y := hΦ_nn.trans hy
  have h_le : 1 - δ ≤ phiInv D y := by
    rw [← hD.phiInv_phiFunc h1mδ]
    exact hD.strictMonoOn_phiInv.monotoneOn hΦ_nn hy_nn hy
  have h_lt : phiInv D y < 1 := (hD.phiInv_mem_Ico hy_nn).2
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr h_lt)]
  linarith [min_le_left (ε / 2) (1 / 2)]

private lemma limitMMap_antitoneOn_above_cross {D f : ℝ → ℝ} {a b κ lam γ v S_dag : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hS_oo : S_dag ∈ Ioo (sUpperStar f lam γ) 1)
    (habove : ∀ s ∈ Ioo S_dag 1, ell f lam γ s < limitMMap D f lam γ v s) :
    AntitoneOn (limitMMap D f lam γ v) (Icc S_dag 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsu := sUpperStar_mem_Ioo hf hreg
  have hS_si : S_dag ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hS_oo.1), hS_oo.2⟩
  have hΦ_anti : AntitoneOn (fun r ↦ phiFunc D (limitMMap D f lam γ v r)) (Icc S_dag 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc S_dag 1)
      (hD.continuousOn_phiFunc.comp ((limitMMap_continuousOn hD hf hreg hv).mono
        (Icc_subset_Icc_left hS_si.1.le)) fun _ _ ↦ limitMMap_mem_Ico)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 := ⟨hS_si.1.trans hr.1, hr.2⟩
        have hr_pos : 0 < limitMMap D f lam γ v r :=
          (hf.ell_pos_on_Ioo hγ r hr_oo).trans (habove r hr)
        exact (limitMMap_phi_hasDerivAt hD hf hreg hv hr_oo hr_pos).differentiableAt
          |>.differentiableWithinAt)
      fun r hr ↦ by
        rw [interior_Icc] at hr
        have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 := ⟨hS_si.1.trans hr.1, hr.2⟩
        have hr_pos : 0 < limitMMap D f lam γ v r :=
          (hf.ell_pos_on_Ioo hγ r hr_oo).trans (habove r hr)
        rw [(limitMMap_phi_hasDerivAt hD hf hreg hv hr_oo hr_pos).deriv]
        have hf_pos := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans hr_oo.1, hr_oo.2.le⟩
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg v) (mul_pos hγ hf_pos).le)
          (sub_nonpos.mpr (habove r hr).le)
  intro r₁ hr₁ r₂ hr₂ h₁₂
  exact (hD.strictMonoOn_phiFunc.le_iff_le limitMMap_mem_Ico limitMMap_mem_Ico).mp
    (hΦ_anti hr₁ hr₂ h₁₂)

/-- Strict decrease of the unique nullcline crossing $S^\dagger_v$ with respect to $v$. -/
private lemma nullclineCross_lt {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ s₁ s₂ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂)
    (hs₁ : s₁ ∈ Ioo (sUpperStar f lam γ) 1) (heq₁ : limitMMap D f lam γ v₁ s₁ = ell f lam γ s₁)
    (heq₂ : limitMMap D f lam γ v₂ s₂ = ell f lam γ s₂)
    (hbelow₂ : ∀ s ∈ Ico (sLowerStar f lam γ) s₂, limitMMap D f lam γ v₂ s < ell f lam γ s) :
    s₂ < s₁ := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsl := sLowerStar_mem_Ioo hf hreg
  have hsu := sUpperStar_mem_Ioo hf hreg
  have hs₁_si : s₁ ∈ Icc (sMinusInf f lam) 1 :=
    ⟨(hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hs₁.1)).le, hs₁.2.le⟩
  have hs₁_oo : s₁ ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hs₁.1), hs₁.2⟩
  have hm₁_pos : 0 < limitMMap D f lam γ v₁ s₁ := heq₁ ▸ hf.ell_pos_on_Ioo hγ s₁ hs₁_oo
  have hm₂_pos : 0 < limitMMap D f lam γ v₂ s₁ :=
    hm₁_pos.trans_le (limitMMap_v_mono hD hf hreg hv₁ hv₁₂.le hs₁_si)
  have hm_lt := limitMMap_v_strictMono_of_pos hD hf hreg hv₁ hv₁₂ hs₁_si hm₂_pos
  have hell_lt : ell f lam γ s₁ < limitMMap D f lam γ v₂ s₁ := heq₁ ▸ hm_lt
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hell_lt.ne' heq₂
  · exact (hbelow₂ s₁ ⟨(hsl.2.trans hsu.1).le.trans hs₁.1.le, hlt⟩).not_gt hell_lt

private lemma limitMMap_v_tendsto_one_above_sUpperStar {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    ∀ s ∈ Ioo (sUpperStar f lam γ) 1, Tendsto (fun v ↦ limitMMap D f lam γ v s) atTop (𝓝 1) := by
  classical
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsu := sUpperStar_mem_Ioo hf hreg
  let S_dag : ℝ → ℝ := fun v ↦
    if h : 0 < v then Classical.choose (exists_unique_nullcline_crossing hD hf hreg h) else 1
  have hS_spec : ∀ {v : ℝ} (hv : 0 < v), S_dag v ∈ Ioo (sUpperStar f lam γ) 1 ∧
      limitMMap D f lam γ v (S_dag v) = ell f lam γ (S_dag v) ∧
      (∀ s ∈ Ico (sLowerStar f lam γ) (S_dag v), limitMMap D f lam γ v s < ell f lam γ s) ∧
      (∀ s ∈ Ioo (S_dag v) 1, ell f lam γ s < limitMMap D f lam γ v s) := fun {v} hv ↦ by
    dsimp only [S_dag]
    split_ifs
    exact Classical.choose_spec (exists_unique_nullcline_crossing hD hf hreg hv)
  have hS_anti : ∀ {v₁ v₂ : ℝ}, 0 < v₁ → v₁ < v₂ → S_dag v₂ < S_dag v₁ := fun hv₁ h12 ↦ by
    have sp₁ := hS_spec hv₁
    have sp₂ := hS_spec (hv₁.trans h12)
    exact nullclineCross_lt hD hf hreg hv₁ h12 sp₁.1 sp₁.2.1 sp₂.2.1 sp₂.2.2.1
  let S_seq : ℕ → ℝ := fun n ↦ S_dag ((n : ℝ) + 1)
  have hS_bdd : BddBelow (Set.range S_seq) := ⟨sUpperStar f lam γ, by
    rintro _ ⟨n, rfl⟩; exact (hS_spec (by positivity : 0 < (n : ℝ) + 1)).1.1.le⟩
  let S_inf := sInf (Set.range S_seq)
  have hS_ge : sUpperStar f lam γ ≤ S_inf := le_csInf (Set.range_nonempty S_seq) (by
    rintro _ ⟨n, rfl⟩; exact (hS_spec (by positivity : 0 < (n : ℝ) + 1)).1.1.le)
  have hS_inf_eq : S_inf = sUpperStar f lam γ := by
    refine le_antisymm ?_ hS_ge
    by_contra hgt; push Not at hgt
    have sp1 := hS_spec zero_lt_one
    have hS_inf_lt1 : S_inf < 1 :=
      (csInf_le hS_bdd ⟨0, by simp [S_seq]⟩).trans_lt sp1.1.2
    have hell_lt1 : ell f lam γ S_inf < 1 := ell_lt_one_right hf hreg S_inf ⟨hgt, hS_inf_lt1⟩
    have hell_pos : 0 < ell f lam γ S_inf := hf.ell_pos_on_Ioo hγ S_inf
      ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hgt), hS_inf_lt1⟩
    have hS_inf_ico : S_inf ∈ Ico (0 : ℝ) 1 := ⟨(hsu.1.trans hgt).le.trans' hf.sM_mem_Ioo.1.le,
      hS_inf_lt1⟩
    have hS1_oo : S_dag 1 ∈ Ioo (sMinusInf f lam) 1 :=
      ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans sp1.1.1), sp1.1.2⟩
    have hm1_pos : 0 < limitMMap D f lam γ 1 (S_dag 1) :=
      sp1.2.1 ▸ hf.ell_pos_on_Ioo hγ (S_dag 1) hS1_oo
    have hΦ1_pos : 0 < phiFunc D (limitMMap D f lam γ 1 (S_dag 1)) :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hm1_pos
    have hbound : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * phiFunc D (limitMMap D f lam γ 1 (S_dag 1)) ≤
        phiFunc D (ell f lam γ S_inf) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have spn := hS_spec hn_pos
      have hSn_le : S_dag ((n : ℝ) + 1) ≤ S_dag 1 := by
        rcases eq_or_lt_of_le (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)) with
            heq | hlt
        · rw [← heq]
        · exact (hS_anti zero_lt_one hlt).le
      have hM_anti := limitMMap_antitoneOn_above_cross hD hf hreg hn_pos spn.1 spn.2.2.2
      have hM_le1 : limitMMap D f lam γ ((n : ℝ) + 1) (S_dag 1) ≤ ell f lam γ S_inf := by
        calc limitMMap D f lam γ ((n : ℝ) + 1) (S_dag 1)
            ≤ limitMMap D f lam γ ((n : ℝ) + 1) (S_dag ((n : ℝ) + 1)) :=
              hM_anti ⟨le_rfl, spn.1.2.le⟩ ⟨hSn_le, sp1.1.2.le⟩ hSn_le
          _ = ell f lam γ (S_dag ((n : ℝ) + 1)) := spn.2.1
          _ ≤ ell f lam γ S_inf := (hf.strictAntiOn_ell_right hγ).antitoneOn
              ⟨(hsu.1.trans hgt).le, hS_inf_lt1.le⟩ ⟨(hsu.1.trans spn.1.1).le, spn.1.2.le⟩
              (csInf_le hS_bdd ⟨n, rfl⟩)
      have hscale := limitMMap_v_phi_scale_le hD hf hreg zero_lt_one
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)) ⟨hS1_oo.1.le, hS1_oo.2.le⟩
      rw [div_one] at hscale
      exact hscale.trans (hD.strictMonoOn_phiFunc.monotoneOn limitMMap_mem_Ico
        ⟨hell_pos.le, hell_lt1⟩ hM_le1)
    have h_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
        phiFunc D (limitMMap D f lam γ 1 (S_dag 1))) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).atTop_mul_const
        hΦ1_pos
    obtain ⟨N, hN⟩ := (h_top.eventually (Ioi_mem_atTop (phiFunc D (ell f lam γ S_inf)))).exists
    linarith [hbound N, hN]
  intro s hs
  obtain ⟨_, ⟨n, rfl⟩, hSn_lt⟩ := (csInf_lt_iff hS_bdd (Set.range_nonempty S_seq)).mp
    (hS_inf_eq ▸ hs.1)
  let v₁ := (n : ℝ) + 1
  have hv₁_pos : 0 < v₁ := by positivity
  have sp₁ := hS_spec hv₁_pos
  have hs_si : s ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hs.1), hs.2⟩
  have hm₁_pos : 0 < limitMMap D f lam γ v₁ s :=
    (hf.ell_pos_on_Ioo hγ s hs_si).trans (sp₁.2.2.2 s ⟨hSn_lt, hs.2⟩)
  have hΦ₁_pos : 0 < phiFunc D (limitMMap D f lam γ v₁ s) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hm₁_pos
  have h_scale_top : Tendsto (fun v ↦ (v / v₁) ^ 2 * phiFunc D (limitMMap D f lam γ v₁ s))
      atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_id.atTop_div_const hv₁_pos)).atTop_mul_const hΦ₁_pos
  have hΦ_top : Tendsto (fun v ↦ phiFunc D (limitMMap D f lam γ v s)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ h_scale_top
    filter_upwards [eventually_ge_atTop v₁] with v hv
    exact limitMMap_v_phi_scale_le hD hf hreg hv₁_pos hv ⟨hs_si.1.le, hs_si.2.le⟩
  exact ((phiInv_tendsto_atTop hD).comp hΦ_top).congr fun v ↦ by
    dsimp only [Function.comp_apply]
    exact hD.phiInv_phiFunc limitMMap_mem_Ico

/-- Large-$v$ limit $\lim_{v \to \infty} \mathfrak{M}_v(s) = 1$,
proved uniformly down to $s = s_{-\infty}$ when $\mathcal{G} > 0$ on $(s_{-\infty}, 1)$. -/
theorem limitMMap_v_tendsto_one {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hG_pos : ∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < gIntegral f lam γ s) :
    ∀ s ∈ Ico (sMinusInf f lam) 1, Tendsto (fun v ↦ limitMMap D f lam γ v s) atTop (𝓝 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsu := sUpperStar_mem_Ioo hf hreg
  have hsi_lt_su : sMinusInf f lam < sUpperStar f lam γ := hf.sMinusInf_mem_Ioo.2.trans hsu.1
  have hsub_oc : Icc (sMinusInf f lam) (sUpperStar f lam γ) ⊆ Ioc 0 1 := fun ρ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ.1, hρ.2.trans hsu.2.le⟩
  have hG_cont : ContinuousOn (gIntegral f lam γ) (Icc (sMinusInf f lam) (sUpperStar f lam γ)) :=
    (hf.base.continuousOn_gIntegral lam γ).mono hsub_oc
  obtain ⟨u_min, hu_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨sMinusInf f lam, left_mem_Icc.mpr hsi_lt_su.le⟩ hG_cont
  let m_G := gIntegral f lam γ u_min
  have hm_G_pos : 0 < m_G := by
    rcases eq_or_lt_of_le hu_mem.1 with heq | hgt
    · dsimp [m_G]; rw [← heq]; exact gIntegral_sMinusInf_pos_of_Ioo hf hreg hG_pos
    · exact hG_pos u_min ⟨hgt, hu_mem.2.trans_lt hsu.2⟩
  have hell_f_cont : ContinuousOn (fun ρ ↦ ell f lam γ ρ / f ρ)
      (Icc (sMinusInf f lam) (sUpperStar f lam γ)) :=
    ((hf.base.continuousOn_ell lam γ).mono hsub_oc).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  obtain ⟨ρ_max, _, hρ_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨sMinusInf f lam, left_mem_Icc.mpr hsi_lt_su.le⟩ hell_f_cont
  let L_ell := max 1 (ell f lam γ ρ_max / f ρ_max)
  have hL_ell_pos : 0 < L_ell := lt_max_of_lt_left zero_lt_one
  let δ := m_G / (2 * γ * L_ell)
  have hδ_pos : 0 < δ := div_pos hm_G_pos (mul_pos (mul_pos two_pos hγ) hL_ell_pos)
  have h_step : ∀ k : ℕ, ∀ s ∈ Ico (sMinusInf f lam) 1, sUpperStar f lam γ - (k : ℝ) * δ < s →
      Tendsto (fun v ↦ limitMMap D f lam γ v s) atTop (𝓝 1) := by
    intro k
    induction k with
    | zero =>
      intro s hs hgt
      rw [Nat.cast_zero, zero_mul, sub_zero] at hgt
      exact limitMMap_v_tendsto_one_above_sUpperStar hD hf hreg s ⟨hgt, hs.2⟩
    | succ k ih =>
      intro s hs hgt
      rcases lt_or_ge (sUpperStar f lam γ - (k : ℝ) * δ) s with h_ih | hle_u
      · exact ih s hs h_ih
      · let u := sUpperStar f lam γ - (k : ℝ) * δ
        have hu_mem_Icc : u ∈ Icc (sMinusInf f lam) (sUpperStar f lam γ) :=
          ⟨hs.1.trans hle_u, sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le)⟩
        have hu_lt1 : u < 1 := hu_mem_Icc.2.trans_lt hsu.2
        have hu_si : u ∈ Icc (sMinusInf f lam) 1 := ⟨hu_mem_Icc.1, hu_lt1.le⟩
        have h_lim_u : ∀ r ∈ Ioo u 1, Tendsto (fun v ↦ limitMMap D f lam γ v r) atTop (𝓝 1) :=
          fun r hr ↦ ih r ⟨hu_mem_Icc.1.trans hr.1.le, hr.2⟩ hr.1
        let B := (1 + max 1 (ell f lam γ (sM f lam))) / f u
        have hsub_u1 : Icc u 1 ⊆ Icc (sMinusInf f lam) 1 := Icc_subset_Icc_left hu_mem_Icc.1
        have hsub_u1_oc : Icc u 1 ⊆ Ioc 0 1 := fun _ hρ ↦
          ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hu_mem_Icc.1.trans hρ.1), hρ.2⟩
        have h_int_lim : Tendsto (fun v ↦ ∫ ρ in u..1,
            (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ)
            atTop (𝓝 (∫ ρ in u..1, (1 - ell f lam γ ρ) / f ρ)) := by
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (l := atTop) (fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
            exact ((((limitMMap_continuousOn hD hf hreg hv).mono hsub_u1).sub
              ((hf.base.continuousOn_ell lam γ).mono hsub_u1_oc)).div
              (hf.base.continuousOn.mono (hsub_u1_oc.trans Ioc_subset_Icc_self))
              fun ρ hρ ↦ (hf.base.pos ρ (hsub_u1_oc hρ)).ne').mono
                (uIcc_of_le hu_lt1.le ▸ uIoc_subset_uIcc) |>.aestronglyMeasurable
                  measurableSet_uIoc
          · refine Eventually.of_forall fun v ↦ Eventually.of_forall fun ρ hρ ↦ ?_
            have hρ_cc : ρ ∈ Icc u 1 := uIcc_of_le hu_lt1.le ▸ uIoc_subset_uIcc hρ
            have hρ_oc := hsub_u1_oc hρ_cc
            have hf_pos := hf.base.pos ρ hρ_oc
            have hf_u_pos := hf.base.pos u (hsub_oc hu_mem_Icc)
            have hf_ge : f u ≤ f ρ := hf.base.monotoneOn
              ⟨(hsub_oc hu_mem_Icc).1.le, (hsub_oc hu_mem_Icc).2⟩ ⟨hρ_oc.1.le, hρ_oc.2⟩ hρ_cc.1
            have hell_nn : 0 ≤ ell f lam γ ρ := by
              rcases eq_or_lt_of_le (hu_mem_Icc.1.trans hρ_cc.1) with heq | hgt_si
              · rw [← heq, hf.ell_sMinusInf]
              · rcases eq_or_lt_of_le hρ_cc.2 with rfl | hlt1
                · rw [ell_one]
                · exact (hf.ell_pos_on_Ioo hγ ρ ⟨hgt_si, hlt1⟩).le
            have hell_le : ell f lam γ ρ ≤ ell f lam γ (sM f lam) := by
              rcases le_or_gt ρ (sM f lam) with hsm | hsm
              · exact (hf.strictMonoOn_ell_left hγ).monotoneOn ⟨hρ_oc.1, hsm⟩
                  ⟨hf.sM_mem_Ioo.1, le_rfl⟩ hsm
              · exact (hf.strictAntiOn_ell_right hγ).antitoneOn ⟨le_rfl, hf.sM_mem_Ioo.2.le⟩
                  ⟨hsm.le, hρ_oc.2⟩ hsm.le
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hf_pos]
            refine div_le_div₀ (by positivity) ?_ hf_u_pos hf_ge
            rw [abs_le]
            exact ⟨by linarith [(limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ)
                (v := v) (s := ρ)).1, le_max_right (1 : ℝ) (ell f lam γ (sM f lam))],
              by linarith [(limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ)
                (v := v) (s := ρ)).2, le_max_left (1 : ℝ) (ell f lam γ (sM f lam)),
                le_max_right (1 : ℝ) (ell f lam γ (sM f lam))]⟩
          · have h_ne1 : ∀ᵐ ρ : ℝ ∂volume, ρ ≠ 1 := by rw [ae_iff]; simp
            filter_upwards [h_ne1] with ρ hρ_ne hρ
            have hρ_ioc : ρ ∈ Ioc u 1 := uIoc_of_le hu_lt1.le ▸ hρ
            have hlt1 : ρ < 1 := lt_of_le_of_ne hρ_ioc.2 hρ_ne
            exact ((h_lim_u ρ ⟨hρ_ioc.1, hlt1⟩).sub tendsto_const_nhds).div_const (f ρ)
        have hell_nn_all : ∀ ρ ∈ Icc (sMinusInf f lam) 1, 0 ≤ ell f lam γ ρ := fun ρ hρ ↦ by
          rcases eq_or_lt_of_le hρ.1 with rfl | hgt_si
          · rw [hf.ell_sMinusInf]
          · rcases eq_or_lt_of_le hρ.2 with rfl | hlt1
            · rw [ell_one]
            · exact (hf.ell_pos_on_Ioo hγ ρ ⟨hgt_si, hlt1⟩).le
        have hL_ge : m_G / γ ≤ ∫ ρ in u..1, (1 - ell f lam γ ρ) / f ρ := by
          have hG_eq := gIntegral_eq_gamma_integral_ell f lam hγ.ne' u
          have hm_le : m_G ≤ gIntegral f lam γ u := hu_min hu_mem_Icc
          rw [hG_eq] at hm_le
          exact (div_le_iff₀' hγ).mpr hm_le
        have hsub_su : Icc s u ⊆ Icc (sMinusInf f lam) (sUpperStar f lam γ) :=
          fun ρ hρ ↦ ⟨hs.1.trans hρ.1, hρ.2.trans hu_mem_Icc.2⟩
        have hi_ell_su : IntervalIntegrable (fun ρ ↦ ell f lam γ ρ / f ρ) volume s u :=
          ((uIcc_of_le hle_u).symm ▸ hell_f_cont.mono hsub_su).intervalIntegrable
        have h_ell_su : ∫ ρ in s..u, ell f lam γ ρ / f ρ < m_G / (2 * γ) := by
          have h_mono := intervalIntegral.integral_mono_on hle_u hi_ell_su
            continuousOn_const.intervalIntegrable fun ρ hρ ↦
              (hρ_max (hsub_su hρ)).trans (le_max_right 1 _)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
          have hus_lt : u - s < δ := by
            have : sUpperStar f lam γ - (↑(k + 1) : ℝ) * δ = u - δ := by
              dsimp [u]; push_cast; ring
            linarith
          have hmul_lt : L_ell * (u - s) < m_G / (2 * γ) := calc
            L_ell * (u - s) < L_ell * δ := mul_lt_mul_of_pos_left hus_lt hL_ell_pos
            _ = m_G / (2 * γ) := by dsimp [δ]; field_simp [hγ.ne', hL_ell_pos.ne']
          linarith
        let r₀ := (u + 1) / 2
        have hr₀_oo : r₀ ∈ Ioo u 1 := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
        have hr₀_si : r₀ ∈ Ico (sMinusInf f lam) 1 :=
          ⟨hu_mem_Icc.1.trans hr₀_oo.1.le, hr₀_oo.2⟩
        have h_int_thr : 3 * m_G / (4 * γ) < ∫ ρ in u..1, (1 - ell f lam γ ρ) / f ρ := by
          have : 3 * m_G / (4 * γ) < m_G / γ := by
            have hdiv : 0 < m_G / γ := div_pos hm_G_pos hγ
            linarith [show 3 * m_G / (4 * γ) = (3 / 4 : ℝ) * (m_G / γ) by ring]
          exact this.trans_le hL_ge
        have h_ev_int : ∀ᶠ v in atTop,
            3 * m_G / (4 * γ) < ∫ ρ in u..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ :=
          h_int_lim.eventually (Ioi_mem_nhds h_int_thr)
        have h_pos_s : ∀ᶠ v in atTop, 0 < limitMMap D f lam γ v s := by
          filter_upwards [eventually_gt_atTop (0 : ℝ),
            (h_lim_u r₀ hr₀_oo).eventually (Ioi_mem_nhds zero_lt_one), h_ev_int] with
            v hv hv_r₀ hv_int
          by_contra hnot; push Not at hnot
          have hm_s0 : limitMMap D f lam γ v s = 0 := le_antisymm hnot limitMMap_mem_Ico.1
          let Z : Set ℝ := {r ∈ Icc s r₀ | limitMMap D f lam γ v r = 0}
          have hsub_sr0 : Icc s r₀ ⊆ Icc (sMinusInf f lam) 1 :=
            fun ρ hρ ↦ ⟨hs.1.trans hρ.1, hρ.2.trans hr₀_oo.2.le⟩
          have hZ_cl : IsClosed Z := by
            convert ((limitMMap_continuousOn hD hf hreg hv).mono
              hsub_sr0).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0))
              using 1
            ext r; simp [Z]
          let s_hit := sSup Z
          have hs_hit_Z : s_hit ∈ Z := hZ_cl.csSup_mem
            ⟨s, ⟨le_rfl, hle_u.trans hr₀_oo.1.le⟩, hm_s0⟩ ⟨r₀, fun _ h ↦ h.1.2⟩
          have hs_hit_lt_r₀ : s_hit < r₀ :=
            lt_of_le_of_ne hs_hit_Z.1.2 fun h ↦ by linarith [h ▸ hs_hit_Z.2]
          have hs_hit_lt1 : s_hit < 1 := hs_hit_lt_r₀.trans hr₀_oo.2
          have hpos_hit : ∀ r ∈ Ioo s_hit 1, 0 < limitMMap D f lam γ v r := fun r hr ↦ by
            rcases lt_or_ge r r₀ with hrr | hrr
            · have hr_ne : limitMMap D f lam γ v r ≠ 0 := fun h0 ↦
                (le_csSup ⟨r₀, fun _ (q : _ ∈ Z) ↦ q.1.2⟩
                  ⟨⟨hs_hit_Z.1.1.trans hr.1.le, hrr.le⟩, h0⟩).not_gt hr.1
              exact lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hr_ne)
            · exact limitMMap_pos_upward hD hf hreg hv hr₀_si.1 hrr hr.2 hv_r₀
          have hI_hit := limitMMap_integral_eq_of_pos hD hf hreg hv
            ⟨hs.1.trans hs_hit_Z.1.1, hs_hit_lt1.le⟩ hpos_hit
          rw [hs_hit_Z.2, phiFunc_zero] at hI_hit
          have hint_eq0 : ∫ ρ in s_hit..1,
              (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ = 0 := by
            have h0 := hI_hit.symm
            rw [mul_eq_zero] at h0
            exact h0.resolve_left (div_pos (sq_pos_of_pos hv) hγ).ne'
          have hi_s1 := limitMMap_intervalIntegrable_Icc hD hf hreg hv ⟨hs.1, hs.2.le⟩
          rcases le_or_gt u s_hit with hu_hit | hhit_u
          · have hadj := intervalIntegral.integral_add_adjacent_intervals
              (a := u) (b := s_hit) (c := 1)
              (hi_s1.mono_set (by
                rw [uIcc_of_le hs.2.le, uIcc_of_le hu_hit]
                exact Icc_subset_Icc hle_u hs_hit_lt1.le))
              (hi_s1.mono_set (by
                rw [uIcc_of_le hs.2.le, uIcc_of_le hs_hit_lt1.le]
                exact Icc_subset_Icc (hle_u.trans hu_hit) le_rfl))
            rw [hint_eq0, add_zero] at hadj
            have hint_nonpos : ∫ ρ in u..s_hit,
                (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ ≤ 0 := by
              refine (intervalIntegral.integral_mono_on hu_hit
                (hi_s1.mono_set (by
                  rw [uIcc_of_le hs.2.le, uIcc_of_le hu_hit]
                  exact Icc_subset_Icc hle_u hs_hit_lt1.le))
                intervalIntegrable_const fun ρ hρ ↦ ?_).trans_eq
                  intervalIntegral.integral_zero
              have hm_ρ0 : limitMMap D f lam γ v ρ = 0 := by
                by_contra hne
                have hpos_ρ := lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
                rcases eq_or_lt_of_le hρ.2 with rfl | hlt
                · linarith [hs_hit_Z.2]
                · linarith [limitMMap_pos_upward hD hf hreg hv
                    (hu_mem_Icc.1.trans hρ.1) hlt.le hs_hit_lt1 hpos_ρ, hs_hit_Z.2]
              have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 :=
                ⟨hu_mem_Icc.1.trans hρ.1, hρ.2.trans hs_hit_lt1.le⟩
              have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_si.1, hρ_si.2⟩
              rw [hm_ρ0, zero_sub]
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hell_nn_all ρ hρ_si))
                (hf.base.pos ρ hρ_oc).le
            have hthr_pos : 0 < 3 * m_G / (4 * γ) := by positivity
            linarith [hadj, hint_nonpos, hv_int, hthr_pos]
          · have hadj := intervalIntegral.integral_add_adjacent_intervals
              (a := s_hit) (b := u) (c := 1)
              (hi_s1.mono_set (by
                rw [uIcc_of_le hs.2.le, uIcc_of_le hhit_u.le]
                exact Icc_subset_Icc hs_hit_Z.1.1 hu_lt1.le))
              (hi_s1.mono_set (by
                rw [uIcc_of_le hs.2.le, uIcc_of_le hu_lt1.le]
                exact Icc_subset_Icc hle_u le_rfl))
            rw [hint_eq0] at hadj
            have hi_neg_ell : IntervalIntegrable (fun ρ ↦ -(ell f lam γ ρ / f ρ))
                volume s_hit u :=
              (hi_ell_su.mono_set (by
                rw [uIcc_of_le hhit_u.le, uIcc_of_le hle_u]
                exact Icc_subset_Icc_left hs_hit_Z.1.1)).neg
            have h_lo_split := intervalIntegral.integral_mono_on hhit_u.le hi_neg_ell
              (hi_s1.mono_set (by
                rw [uIcc_of_le hs.2.le, uIcc_of_le hhit_u.le]
                exact Icc_subset_Icc hs_hit_Z.1.1 hu_lt1.le)) fun ρ hρ ↦ by
              have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 :=
                ⟨(hs.1.trans hs_hit_Z.1.1).trans hρ.1, hρ.2.trans hu_lt1.le⟩
              have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_si.1, hρ_si.2⟩
              have hf_pos := hf.base.pos ρ hρ_oc
              calc -(ell f lam γ ρ / f ρ) = (0 - ell f lam γ ρ) / f ρ := by ring
                _ ≤ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ :=
                  div_le_div_of_nonneg_right (by linarith [(limitMMap_mem_Ico
                    (D := D) (f := f) (lam := lam) (γ := γ) (v := v) (s := ρ)).1]) hf_pos.le
            have h_ell_sub : ∫ ρ in s_hit..u, ell f lam γ ρ / f ρ ≤
                ∫ ρ in s..u, ell f lam γ ρ / f ρ := by
              have hadj2 := intervalIntegral.integral_add_adjacent_intervals
                (a := s) (b := s_hit) (c := u)
                (hi_ell_su.mono_set (by
                  rw [uIcc_of_le hle_u, uIcc_of_le hs_hit_Z.1.1]
                  exact Icc_subset_Icc_right hhit_u.le))
                (hi_ell_su.mono_set (by
                  rw [uIcc_of_le hle_u, uIcc_of_le hhit_u.le]
                  exact Icc_subset_Icc_left hs_hit_Z.1.1))
              have h_nn : 0 ≤ ∫ ρ in s..s_hit, ell f lam γ ρ / f ρ :=
                intervalIntegral.integral_nonneg hs_hit_Z.1.1 fun ρ hρ ↦ by
                  have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 :=
                    ⟨hs.1.trans hρ.1, hρ.2.trans hs_hit_lt1.le⟩
                  have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_si.1, hρ_si.2⟩
                  exact div_nonneg (hell_nn_all ρ hρ_si) (hf.base.pos ρ hρ_oc).le
              linarith
            rw [intervalIntegral.integral_neg] at h_lo_split
            have hq_pos : 0 < m_G / (4 * γ) := by positivity
            linarith [hadj, h_lo_split, h_ell_sub, h_ell_su, hv_int, hq_pos,
              (by ring : 3 * m_G / (4 * γ) - m_G / (2 * γ) = m_G / (4 * γ))]
        have h_lb_top : Tendsto (fun v : ℝ ↦ (v ^ 2 / γ) * (m_G / (4 * γ))) atTop atTop :=
          ((tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).atTop_div_const hγ).atTop_mul_const
            (div_pos hm_G_pos (mul_pos (by norm_num) hγ))
        have hΦ_top : Tendsto (fun v ↦ phiFunc D (limitMMap D f lam γ v s)) atTop atTop := by
          refine tendsto_atTop_mono' _ ?_ h_lb_top
          filter_upwards [eventually_gt_atTop (0 : ℝ), h_pos_s, h_ev_int] with
            v hv hpos_v hv_int
          have hI_s := limitMMap_integral_eq hD hf hreg hv ⟨hs.1, hs.2.le⟩ hpos_v
          have hi_s1 := limitMMap_intervalIntegrable_Icc hD hf hreg hv ⟨hs.1, hs.2.le⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (a := s) (b := u) (c := 1)
            (hi_s1.mono_set (by
              rw [uIcc_of_le hs.2.le, uIcc_of_le hle_u]
              exact Icc_subset_Icc_right hu_lt1.le))
            (hi_s1.mono_set (by
              rw [uIcc_of_le hs.2.le, uIcc_of_le hu_lt1.le]
              exact Icc_subset_Icc_left hle_u))
          have hi_neg_ell_su : IntervalIntegrable (fun ρ ↦ -(ell f lam γ ρ / f ρ)) volume s u :=
            hi_ell_su.neg
          have h_lo_su := intervalIntegral.integral_mono_on hle_u hi_neg_ell_su
            (hi_s1.mono_set (by
              rw [uIcc_of_le hs.2.le, uIcc_of_le hle_u]
              exact Icc_subset_Icc_right hu_lt1.le)) fun ρ hρ ↦ by
            have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 := ⟨hs.1.trans hρ.1, hρ.2.trans hu_lt1.le⟩
            have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_si.1, hρ_si.2⟩
            calc -(ell f lam γ ρ / f ρ) = (0 - ell f lam γ ρ) / f ρ := by ring
              _ ≤ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ :=
                div_le_div_of_nonneg_right (by linarith [(limitMMap_mem_Ico
                  (D := D) (f := f) (lam := lam) (γ := γ) (v := v) (s := ρ)).1])
                  (hf.base.pos ρ hρ_oc).le
          rw [intervalIntegral.integral_neg] at h_lo_su
          have hint_ge : m_G / (4 * γ) ≤
              ∫ ρ in s..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ := by
            linarith [hadj, h_lo_su, h_ell_su, hv_int,
              (by ring : 3 * m_G / (4 * γ) - m_G / (2 * γ) = m_G / (4 * γ))]
          rw [hI_s]
          exact mul_le_mul_of_nonneg_left hint_ge (div_pos (sq_pos_of_pos hv) hγ).le
        exact ((phiInv_tendsto_atTop hD).comp hΦ_top).congr fun v ↦ by
          dsimp only [Function.comp_apply]
          exact hD.phiInv_phiFunc limitMMap_mem_Ico
  let k := Nat.ceil ((sUpperStar f lam γ - sMinusInf f lam) / δ) + 1
  intro s hs
  refine h_step k s hs ?_
  have hk_gt : (sUpperStar f lam γ - sMinusInf f lam) / δ < k := by
    have := Nat.le_ceil ((sUpperStar f lam γ - sMinusInf f lam) / δ)
    push_cast [k]; linarith
  have hk_mul : sUpperStar f lam γ - sMinusInf f lam < (k : ℝ) * δ :=
    (div_lt_iff₀ hδ_pos).mp hk_gt
  linarith [hs.1]

end LargeVLimit

end Papers.arxiv_2202_07748
