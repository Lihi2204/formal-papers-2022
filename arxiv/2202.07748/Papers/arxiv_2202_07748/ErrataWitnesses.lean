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

public import Papers.arxiv_2202_07748.Stability
public import Papers.arxiv_2202_07748.WaveSpeedAndMain

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample Witnesses for Source Discrepancies

Formal counterexamples verifying every confirmed mathematical inaccuracy reported in
`Papers/arxiv_2202_07748/README.md#formalization-notes` for `ms.tex`,
each stated on genuine canonical carriers satisfying all standing and regime assumptions of the
paper:

1. ** (`ms.tex:579-585`)**:
   - `erratum_lemma_orbit_exists_backward_asymptotic`: exhibits an interior non-equilibrium
     orbit point on the `theo_main_monod_witness` TW orbit whose backward trajectory stays in
     the strict interior `(0, 1) × (s_{-∞}, 1)` for all `τ ≤ 0` and converges to `(0, s_{-∞})`
     as `τ → -∞`, never hitting `{m = 0}` or `{s = s_{-∞}}` in finite backward time.
   - `erratum_lemma_orbit_exists_backward_exit`: exhibits a boundary point `(0, s₀) ∈ phaseRect`
     whose trajectory exits `phaseRect` immediately for `τ < 0`, showing no global `(C^1(ℝ))^2`
     orbit stays inside `phaseRect`.
2. ** (`ms.tex:791-792, 849`)**:
   - `erratum_pros_unique_not_c1`: the unique finite-arrival connecting orbit fails
     differentiability at `ξ = 0`, so `(M̃, S̃) ∈ (C^1(ℝ))^2` fails on the solution itself.
   - `erratum_pros_unique_phi_ratio_inf_zero`: for `D(m) = m^2 / (1 - m)^2` and `ν ∈ (0, 1)`,
     `Φ(m)^ν / Φ'(m) → 0` as `m ↗ 1`, so `ms.tex:849` requires `sup`/`max` rather than `min`.
3. ** `(i)` (`ms.tex:928`)**:
   - `erratum_theo_order_not_strictMono`: `M_v(s) = 0` for sufficiently small `v > 0`, so `v ↦
     M_v(s)` is constant `0` on `(0, v̂]` and fails global strict monotonicity.
4. ** (`ms.tex:1012-1015`)**:
   - `erratum_cor_Bounds_neg_gIntegral`: explicit Monod parameter set `(κ, λ, γ) = (1/100, 3/10,
     3/10)` at `s = 1/10 ∈ (s_{-∞}, 1)` with `𝒢(1/10) < 0 ≤ Φ(M_1(1/10))`, falsifying the upper
     bound without `0 ≤ 𝒢(s)`.
5. **Sharp-front asymptotic typo (`ms.tex:1059`)**:
   - `erratum_sharp_front_prefactor_typo`: explicit TW solution under `(D, f, L₀, v)` showing
     `M(ξ) / (-ξ)^(1/2)` converges to `(2 v / L₀)^(1/2)` and not `2 v / L₀`.
6. ** (`ms.tex:1186`)**:
   - `erratum_theo_stability_zero_not_strict`: on the `theo_main_monod_witness` TW background with
     `Λ_1^2 > 2 f(1) - λ > 0`, the zero perturbation `(0, 0)` satisfies `IsLinearizedModeSol` yet
     fails strict decrease in `(4.12)`.

## Main declarations

* `Papers.arxiv_2202_07748.erratum_lemma_orbit_exists_backward_asymptotic`
* `Papers.arxiv_2202_07748.erratum_lemma_orbit_exists_backward_exit`
* `Papers.arxiv_2202_07748.erratum_pros_unique_not_c1`
* `Papers.arxiv_2202_07748.erratum_pros_unique_phi_ratio_inf_zero`
* `Papers.arxiv_2202_07748.erratum_theo_order_not_strictMono`
* `Papers.arxiv_2202_07748.erratum_cor_Bounds_neg_gIntegral`
* `Papers.arxiv_2202_07748.erratum_sharp_front_prefactor_typo`
* `Papers.arxiv_2202_07748.erratum_theo_stability_zero_not_strict`
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section ErrataWitnesses

/-- Counterexample to finite-time backward entry for interior orbits: on the
`theo_main_monod_witness` TW orbit, there exists a non-equilibrium interior point
`p₀ ∈ Ioo 0 1 ×ˢ Ioo (sMinusInf f (3/8)) 1` whose `phaseOrbit` is globally defined on `ℝ`, remains
strictly inside `(0, 1) × (s_{-∞}, 1)` for all `τ ∈ ℝ` (never touching `{m = 0}` or `{s = s_{-∞}}`
in finite backward time), and converges to `(0, s_{-∞})` as `τ → -∞` and `(0, 1)` as `τ → +∞`. -/
theorem erratum_lemma_orbit_exists_backward_asymptotic :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    ∃ v > (0 : ℝ), ∃ p₀ ∈ phaseRect (sMinusInf f (3 / 8)),
      p₀ ≠ (0, sMinusInf f (3 / 8)) ∧ p₀ ≠ (0, 1) ∧
      phaseOrbitDom D f (3 / 8) (1 / 2) v p₀ = univ ∧
      (∀ τ : ℝ, (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).1 ∈ Ioo 0 1 ∧
        (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).2 ∈ Ioo (sMinusInf f (3 / 8)) 1) ∧
      Tendsto (phaseOrbit D f (3 / 8) (1 / 2) v p₀) atBot (𝓝 (0, sMinusInf f (3 / 8))) ∧
      Tendsto (phaseOrbit D f (3 / 8) (1 / 2) v p₀) atTop (𝓝 (0, 1)) := by
  intro D f
  obtain ⟨hD, hf, hreg, _, v, ⟨hv_pos, M, S, hTW⟩, _⟩ := theo_main_monod_witness
  obtain ⟨hex, h0, _, _⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
  obtain ⟨s₁, hs₁_oo, m₁, hm₁_oo, hm₁_eq, hIci, hlim_fw, hstrict, heq_all⟩ :=
    limitMMap_eq_orbitMMap hD hf hreg hv_pos
  let p₀ := (m₁, s₁)
  have hp₀_rect : p₀ ∈ phaseRect (sMinusInf f (3 / 8)) :=
    mem_phaseRect_iff.mpr ⟨⟨hm₁_oo.1.le, hm₁_oo.2⟩, ⟨hs₁_oo.1.le, hs₁_oo.2.le⟩⟩
  have hp₀_ne : p₀ ≠ (0, sMinusInf f (3 / 8)) ∧ p₀ ≠ (0, 1) :=
    ⟨fun h ↦ hm₁_oo.1.ne' (congrArg Prod.fst h), fun h ↦ hm₁_oo.1.ne' (congrArg Prod.fst h)⟩
  have hM_pos_Ioo : ∀ s ∈ Ioo (sMinusInf f (3 / 8)) 1,
      0 < limitMMap D f (3 / 8) (1 / 2) v s := fun s hs ↦
    limitMMap_pos_of_orbitExitS_lt hD hf hreg hv_pos (hex ▸ hs)
  have hbw_res : Iic 0 ⊆ phaseOrbitDom D f (3 / 8) (1 / 2) v p₀ ∧
      Tendsto (phaseOrbit D f (3 / 8) (1 / 2) v p₀) atBot (𝓝 (0, sMinusInf f (3 / 8))) := by
    rcases lemma_orbit_exists_backward hD hf hreg hv_pos hp₀_rect hp₀_ne with
      ⟨τ₀, hτ₀_le, hτ₀_dom, hτ₀_bd, h_oo⟩ | hres
    · exfalso
      have hτ₀_neg : τ₀ < 0 := lt_of_le_of_ne hτ₀_le fun h0_eq ↦ by
        have horb0 : phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀ = p₀ := by
          rw [h0_eq]; exact phaseOrbit_zero hD hf hp₀_rect
        rw [horb0] at hτ₀_bd
        rcases hτ₀_bd with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hm₁_oo.1.ne' h1
        · exact hs₁_oo.1.ne' h2
      have hS_lt_s₁ : (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀).2 < s₁ := by
        have h1 := hstrict hτ₀_dom (zero_mem_phaseOrbitDom hp₀_rect) hτ₀_neg
        change (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀).2 <
          (phaseOrbit D f (3 / 8) (1 / 2) v p₀ 0).2 at h1
        rwa [phaseOrbit_zero hD hf hp₀_rect] at h1
      have hS_lt1 : (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀).2 < 1 := hS_lt_s₁.trans hs₁_oo.2
      have h_eq_mmap : limitMMap D f (3 / 8) (1 / 2) v
            (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀).2 =
          (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀).1 := by
        have hs_mem := (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect hτ₀_dom)).2
        rw [heq_all _ hs_mem]
        exact interior_orbitMMap_eq_of_mem_dom hD hf hreg hv_pos hm₁_oo hs₁_oo hτ₀_dom rfl
      have horb_eq_si : phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀ = (0, sMinusInf f (3 / 8)) := by
        rcases hτ₀_bd with ⟨hm0, hs_cc⟩ | ⟨hs0, _⟩
        · rcases eq_or_lt_of_le hs_cc.1 with hsi | hs_gt
          · exact Prod.ext hm0 hsi.symm
          · exfalso
            have hm_pos := hM_pos_Ioo _ ⟨hs_gt, hS_lt1⟩
            linarith [h_eq_mmap, hm0]
        · have hm0 : (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ₀).1 = 0 := by
            rw [← h_eq_mmap, hs0, h0]
          exact Prod.ext hm0 hs0
      have hτ₀_sub : Icc τ₀ 0 ⊆ phaseOrbitDom D f (3 / 8) (1 / 2) v p₀ := by
        have hseg := convex_phaseOrbitDom.segment_subset hτ₀_dom (zero_mem_phaseOrbitDom hp₀_rect)
        rwa [segment_eq_Icc hτ₀_neg.le] at hseg
      have hdom_open : ∀ p ∈ phaseRect (sMinusInf f (3 / 8)), p ∈ Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        fun p hp ↦ ⟨(mem_phaseRect_iff.mp hp).1.2,
          hf.sMinusInf_mem_Ioo.1.trans_le (mem_phaseRect_iff.mp hp).2.1⟩
      have hc_rect : (0, sMinusInf f (3 / 8)) ∈ phaseRect (sMinusInf f (3 / 8)) :=
        mem_phaseRect_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩⟩
      have hsol1 : ODE.IsLocalODESolIcc (geField D f (3 / 8) (1 / 2) v)
          (Iio 1 ×ˢ Ioi 0) τ₀ 0 (phaseOrbit D f (3 / 8) (1 / 2) v p₀) :=
        ⟨hτ₀_neg.le, fun t ht ↦ hdom_open _ (phaseOrbit_mem_phaseRect (hτ₀_sub ht)),
          fun t ht ↦ (phaseOrbit_hasDerivWithinAt hD hf (hτ₀_sub ht)).mono hτ₀_sub⟩
      have hzero : geField D f (3 / 8) (1 / 2) v (0, sMinusInf f (3 / 8)) = 0 :=
        (geField_eq_zero_iff hD hf hreg hv_pos hc_rect).mpr (Or.inl rfl)
      have hsol2 : ODE.IsLocalODESolIcc (geField D f (3 / 8) (1 / 2) v)
          (Iio 1 ×ˢ Ioi 0) τ₀ 0 (fun _ ↦ (0, sMinusInf f (3 / 8))) :=
        ⟨hτ₀_neg.le, fun _ _ ↦ hdom_open _ hc_rect,
          fun t _ ↦ hzero ▸ hasDerivWithinAt_const t _ (0, sMinusInf f (3 / 8))⟩
      have heq0 := ODE.eqOn_Icc_of_locallyLipschitzOn_mem
        (locallyLipschitzOn_geField hD hf.base (3 / 8) (1 / 2) v)
        hsol1 hsol2 ⟨le_rfl, hτ₀_neg.le⟩ horb_eq_si ⟨hτ₀_neg.le, le_rfl⟩
      rw [phaseOrbit_zero hD hf hp₀_rect] at heq0
      exact hm₁_oo.1.ne' (congrArg Prod.fst heq0)
    · exact hres
  have hdom_univ : phaseOrbitDom D f (3 / 8) (1 / 2) v p₀ = univ :=
    eq_univ_iff_forall.mpr fun τ ↦
      (le_or_gt τ 0).elim (fun h ↦ hbw_res.1 h) (fun h ↦ hIci h.le)
  have h_interior : ∀ τ : ℝ, (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).1 ∈ Ioo 0 1 ∧
      (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).2 ∈ Ioo (sMinusInf f (3 / 8)) 1 := fun τ ↦ by
    have hτ_dom : τ ∈ phaseOrbitDom D f (3 / 8) (1 / 2) v p₀ := hdom_univ ▸ trivial
    have hτ_rect := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect hτ_dom)
    have hS_lt1 : (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).2 < 1 := by
      have h1 := hstrict hτ_dom (hdom_univ ▸ trivial : (τ + 1) ∈ _) (by linarith)
      exact h1.trans_le (mem_phaseRect_iff.mp
        (phaseOrbit_mem_phaseRect (hdom_univ ▸ trivial))).2.2
    have hS_gt : sMinusInf f (3 / 8) < (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).2 := by
      have h1 := hstrict (hdom_univ ▸ trivial : (τ - 1) ∈ _) hτ_dom (by linarith)
      exact (mem_phaseRect_iff.mp
        (phaseOrbit_mem_phaseRect (hdom_univ ▸ trivial))).2.1.trans_lt h1
    have hm_eq : limitMMap D f (3 / 8) (1 / 2) v
          (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).2 =
        (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).1 := by
      rw [heq_all _ hτ_rect.2]
      exact interior_orbitMMap_eq_of_mem_dom hD hf hreg hv_pos hm₁_oo hs₁_oo hτ_dom rfl
    have hm_pos : 0 < (phaseOrbit D f (3 / 8) (1 / 2) v p₀ τ).1 := by
      rw [← hm_eq]; exact hM_pos_Ioo _ ⟨hS_gt, hS_lt1⟩
    exact ⟨⟨hm_pos, hτ_rect.1.2⟩, ⟨hS_gt, hS_lt1⟩⟩
  exact ⟨v, hv_pos, p₀, hp₀_rect, hp₀_ne.1, hp₀_ne.2, hdom_univ, h_interior, hbw_res.2, hlim_fw⟩

/-- Counterexample for global `(C^1(ℝ))^2` orbits in `phaseRect`:
starting from the non-equilibrium boundary point `p₀ = (0, (s_{-∞} + 1) / 2) ∈ phaseRect`, any
differentiable trajectory of `geField` near `0` satisfies `M(τ) < 0` for small `τ < 0`, exiting
`phaseRect` in finite backward time. -/
theorem erratum_lemma_orbit_exists_backward_exit :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    let p₀ : ℝ × ℝ := (0, (sMinusInf f (3 / 8) + 1) / 2)
    p₀ ∈ phaseRect (sMinusInf f (3 / 8)) ∧
      p₀ ≠ (0, sMinusInf f (3 / 8)) ∧ p₀ ≠ (0, 1) ∧
      ∀ v > (0 : ℝ), ∀ y : ℝ → ℝ × ℝ, y 0 = p₀ →
        (∃ δ > (0 : ℝ), ∀ τ ∈ Ioo (-δ) δ, HasDerivAt y (geField D f (3 / 8) (1 / 2) v (y τ)) τ) →
        ∃ δ > (0 : ℝ), ∀ τ ∈ Ioo (-δ) 0, (y τ).1 < 0 ∧ y τ ∉ phaseRect (sMinusInf f (3 / 8)) := by
  intro D f p₀
  have hf : SourceAssump f (1 / 64) (3 / 8) :=
    monod_sourceAssump (by norm_num) (by norm_num) (by norm_num) (by dsimp [f]; norm_num)
  have hs_oo : p₀.2 ∈ Ioo (sMinusInf f (3 / 8)) 1 :=
    ⟨by dsimp [p₀]; linarith [hf.sMinusInf_mem_Ioo_one.2],
     by dsimp [p₀]; linarith [hf.sMinusInf_mem_Ioo_one.2]⟩
  refine ⟨mem_phaseRect_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨hs_oo.1.le, hs_oo.2.le⟩⟩,
    fun h ↦ hs_oo.1.ne' (congrArg Prod.snd h), fun h ↦ hs_oo.2.ne (congrArg Prod.snd h), ?_⟩
  intro v hv y hy0 ⟨_, _, hy_der⟩
  have hy0_der : HasDerivAt y (geField D f (3 / 8) (1 / 2) v p₀) 0 := by
    simpa only [hy0] using hy_der 0 ⟨neg_lt_zero.mpr (by assumption), by assumption⟩
  have hfst : HasDerivAt (fun τ ↦ (y τ).1) (v * ell f (3 / 8) (1 / 2) p₀.2) 0 := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hy0_der).congr_deriv ?_
    change (geField D f (3 / 8) (1 / 2) v p₀).1 = _
    rw [← Prod.eta p₀, geField_apply, ellExt_eq_ell f _ _ hs_oo.2.le]; simp [p₀]
  have hpos_der : 0 < v * ell f (3 / 8) (1 / 2) p₀.2 :=
    mul_pos hv (hf.ell_pos_on_Ioo (by norm_num) p₀.2 hs_oo)
  have hsl : Tendsto (slope (fun τ ↦ (y τ).1) 0) (𝓝[<] 0)
      (𝓝 (v * ell f (3 / 8) (1 / 2) p₀.2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hfst).mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hsl.eventually (Ioi_mem_nhds hpos_der))
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  have hτ_ball : τ ∈ Metric.ball 0 δ := Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_neg hτ.2]; linarith [hτ.1])
  have h_gt : 0 < slope (fun τ ↦ (y τ).1) 0 τ := hball ⟨hτ_ball, hτ.2⟩
  rw [slope_def_field, hy0, show p₀.1 = (0 : ℝ) from rfl, sub_zero, sub_zero,
    lt_div_iff_of_neg hτ.2, zero_mul] at h_gt
  exact ⟨h_gt, fun hrect ↦ h_gt.not_ge (mem_phaseRect_iff.mp hrect).1.1⟩

/-- Counterexample for global `(C^1(ℝ))^2` regularity of the finite-arrival connecting orbit:
on the `theo_main_monod_witness` TW solution, the unique
connecting orbit `(connectingM, connectingS)` is not differentiable (hence not `C^1`) at `ξ = 0`. -/
theorem erratum_pros_unique_not_c1 :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    ∃ v > (0 : ℝ), ∃ M S : ℝ → ℝ,
      IsReducedTW D f (3 / 8) (1 / 2) v (sMinusInf f (3 / 8)) M S ∧
      ¬ DifferentiableAt ℝ M 0 ∧ ¬ ContDiff ℝ 1 M := by
  intro D f
  obtain ⟨hD, hf, hreg, _, v, ⟨hv_pos, M, S, hTW⟩, _⟩ := theo_main_monod_witness
  obtain ⟨_, _, hM_eq, _⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
  have h_not_diff : ¬ DifferentiableAt ℝ M 0 := by
    have hfun : M = connectingM D f (3 / 8) (1 / 2) v := funext fun ξ ↦ hM_eq trivial
    rw [hfun]
    exact not_differentiableAt_zero_connectingM hD hf hreg hv_pos
  exact ⟨v, hv_pos, M, S, hTW, h_not_diff, fun hc ↦ h_not_diff (hc.differentiable one_ne_zero 0)⟩

/-- Counterexample for the `Φ^ν / Φ'` lower bound: for `D(m) = m^2 / (1 - m)^2` (`b = 2`)
and any `ν ∈ (0, 1)`, `Φ(m)^ν / Φ'(m) → 0` as `m ↗ 1`, so `inf_{m ∈ (ε, 1)} Φ(m)^ν (Φ'(m))^{-1} = 0`
(meaning the constant requires the `sup`/`max` of `Φ(m)^ν / Φ'(m)`, not `min`). -/
theorem erratum_pros_unique_phi_ratio_inf_zero {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    Tendsto (fun m ↦ phiFunc D m ^ ν / deriv (phiFunc D) m) (𝓝[<] 1) (𝓝 0) := by
  intro D
  have hD : DiffusionAssump D 2 2 := theo_main_monod_witness.1
  have h2m_pos : 0 < 2 - ν := by linarith [hν.2]
  have hlim_zero : Tendsto (fun m : ℝ ↦ 8 * (1 - m) ^ (2 - ν)) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun m : ℝ ↦ 1 - m) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun m : ℝ ↦ (1 : ℝ) - m) 1 := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.continuousWithinAt.tendsto
    have h0 := Real.zero_rpow h2m_pos.ne' ▸
      ((Real.continuousAt_rpow_const 0 (2 - ν) (Or.inr h2m_pos.le)).tendsto.comp hsub)
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := (8 : ℝ))).mul h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with m hm
    have hm_oo : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
    have hm_ico : m ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hm_oo
    have hΦ_nn : 0 ≤ phiFunc D m :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ hm_ico hm_ico.1
    rw [(hD.hasDerivAt_phiFunc hm_oo).deriv]
    exact div_nonneg (Real.rpow_nonneg hΦ_nn ν) (mul_pos hm_oo.1 (hD.pos m hm_oo)).le
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with m hm
    have hm_oo : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
    have hm_ico : m ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hm_oo
    have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
    have hΦ_nn : 0 ≤ phiFunc D m :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ hm_ico hm_ico.1
    have hΦ_le : phiFunc D m ≤ 1 / (1 - m) := by
      rw [phiFunc_apply]
      have hsub_uIcc : uIcc 0 m = Icc 0 m := uIcc_of_le hm_oo.1.le
      have hint1 : IntervalIntegrable (fun t ↦ t * D t) volume 0 m :=
        (hsub_uIcc ▸ (continuousOn_id.mul (hD.continuousOn.mono
          (Icc_subset_Ico_right hm.2)))).intervalIntegrable
      have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-2 : ℝ)) (Icc 0 m) :=
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ Or.inl (sub_pos.mpr (ht.2.trans_lt hm.2)).ne')
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-2 : ℝ)) volume 0 m :=
        (hsub_uIcc ▸ hc2).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hm_oo.1.le hint1 hint2 fun t ht ↦ by
        have ht1 : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hm.2)
        have ht3 : t * D t = t ^ 3 / (1 - t) ^ 2 := by dsimp [D]; ring
        have hpow2 : (1 - t) ^ (-2 : ℝ) = 1 / (1 - t) ^ 2 := by
          rw [Real.rpow_neg ht1.le, one_div]; norm_cast
        rw [ht3, hpow2]
        exact div_le_div_of_nonneg_right (pow_le_one₀ ht.1 (ht.2.trans hm.2.le)) (sq_nonneg _)
      have hF : ∀ t ∈ uIcc 0 m,
          HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) ((1 - t) ^ (-2 : ℝ)) t := fun t ht ↦ by
        rw [hsub_uIcc] at ht
        have ht1 : 1 - t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hm.2)).ne'
        have hd := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).inv ht1
        refine hd.congr_deriv ?_
        rw [Real.rpow_neg (sub_pos.mpr (ht.2.trans_lt hm.2)).le, Real.rpow_two]
        dsimp; ring
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2
      simp only [sub_zero, inv_one] at heval
      rw [heval] at hmono
      linarith [(one_div (1 - m)).symm]
    have hpow_le : phiFunc D m ^ ν ≤ (1 - m) ^ (-ν) := by
      have h1 : phiFunc D m ^ ν ≤ (1 / (1 - m)) ^ ν :=
        Real.rpow_le_rpow hΦ_nn hΦ_le hν.1.le
      rwa [one_div, Real.inv_rpow h1m_pos.le, ← Real.rpow_neg h1m_pos.le] at h1
    have hder_eq : deriv (phiFunc D) m = m ^ 3 / (1 - m) ^ 2 := by
      rw [(hD.hasDerivAt_phiFunc hm_oo).deriv]; dsimp [D]; ring
    have hder_ge : (1 / 8 : ℝ) / (1 - m) ^ 2 ≤ deriv (phiFunc D) m := by
      rw [hder_eq]
      exact div_le_div_of_nonneg_right (by
        have h3 : (1 / 2 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm.1.le 3
        linarith) (sq_nonneg _)
    calc phiFunc D m ^ ν / deriv (phiFunc D) m
        ≤ (1 - m) ^ (-ν) / ((1 / 8 : ℝ) / (1 - m) ^ 2) :=
          div_le_div₀ (Real.rpow_nonneg h1m_pos.le _) hpow_le
            (div_pos (by norm_num) (sq_pos_of_pos h1m_pos)) hder_ge
      _ = 8 * ((1 - m) ^ (-ν) * (1 - m) ^ (2 : ℝ)) := by
          rw [Real.rpow_two, div_div_eq_mul_div]; ring
      _ = 8 * (1 - m) ^ (2 - ν) := by
          rw [← Real.rpow_add h1m_pos]; ring_nf

/-- Counterexample for global strict monotonicity in `v`:
on `theo_main_monod_witness`, for any `s ∈ [s_{-∞}, 1)`, `limitMMap D f (3/8) (1/2) v s = 0` for
all sufficiently small `v > 0`, so `v ↦ limitMMap ... v s` is constant `0` near `0⁺`. -/
theorem erratum_theo_order_not_strictMono :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    let s₀ := (sMinusInf f (3 / 8) + 1) / 2
    DiffusionAssump D 2 2 ∧ SourceAssump f (1 / 64) (3 / 8) ∧
      ParameterRegime f (3 / 8) (1 / 2) ∧
      s₀ ∈ Ioo (sMinusInf f (3 / 8)) 1 ∧
      ∃ v₁ v₂ : ℝ, 0 < v₁ ∧ v₁ < v₂ ∧
        limitMMap D f (3 / 8) (1 / 2) v₁ s₀ = limitMMap D f (3 / 8) (1 / 2) v₂ s₀ := by
  intro D f s₀
  obtain ⟨hD, hf, hreg, _, _⟩ := theo_main_monod_witness
  have hs_oo : s₀ ∈ Ioo (sMinusInf f (3 / 8)) 1 :=
    ⟨by dsimp [s₀]; linarith [hf.sMinusInf_mem_Ioo_one.2],
     by dsimp [s₀]; linarith [hf.sMinusInf_mem_Ioo_one.2]⟩
  obtain ⟨v_hat, hv_hat_pos, hv_hat⟩ :=
    exists_small_v_zero_at hD hf hreg (Ioo_subset_Ico_self hs_oo)
  refine ⟨hD, hf, hreg, hs_oo, v_hat / 2, v_hat, half_pos hv_hat_pos, half_lt_self hv_hat_pos, ?_⟩
  rw [hv_hat (v_hat / 2) ⟨half_pos hv_hat_pos, (half_lt_self hv_hat_pos).le⟩,
    hv_hat v_hat ⟨hv_hat_pos, le_rfl⟩]

/-- Counterexample for the upper bound `(v / γ)^2 * 𝒢(s)` without the `0 ≤ 𝒢(s)` guard:
for `D(m) = m^2 / (1 - m)^2`, `f(s) = s / (1/100 + s)`, `λ = 3/10`, `γ = 3/10`, `s = 1/10`, and
`v = 1`, all standing and regime hypotheses hold and `1/10 ∈ (s_{-∞}, 1)`, yet
`(v / γ)^2 * 𝒢(1/10) < 0 ≤ Φ(M_1(1/10))`. -/
theorem erratum_cor_Bounds_neg_gIntegral :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 100 + s)
    DiffusionAssump D 2 2 ∧
      SourceAssump f (1 / 100) (3 / 10) ∧
      ParameterRegime f (3 / 10) (3 / 10) ∧
      (1 / 10 : ℝ) ∈ Ioo (sMinusInf f (3 / 10)) 1 ∧
      gIntegral f (3 / 10) (3 / 10) (1 / 10) < 0 ∧
      (1 / (3 / 10 : ℝ)) ^ 2 * gIntegral f (3 / 10) (3 / 10) (1 / 10) <
        phiFunc D (limitMMap D f (3 / 10) (3 / 10) 1 (1 / 10)) := by
  intro D f
  have hD : DiffusionAssump D 2 2 := theo_main_monod_witness.1
  have hlam1 : (3 / 10 : ℝ) < f 1 := by dsimp [f]; norm_num
  have hf : SourceAssump f (1 / 100) (3 / 10) :=
    monod_sourceAssump (by norm_num) (by norm_num) (by norm_num) hlam1
  have hlog_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_lt9 : Real.log 10 < 9 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 10) (by norm_num)
    linarith
  have hreg : ParameterRegime f (3 / 10) (3 / 10) := by
    refine parameterRegime_monod (by norm_num) (by norm_num) (by norm_num) hlam1
      (by norm_num) (by norm_num) ?_
    have h1 : (1 / 100 * (3 / 10) : ℝ)⁻¹ = 1000 / 3 := by norm_num
    have hneg_log : -Real.log (1 / 100 * (3 / 10)) > 0 := by
      rw [← Real.log_inv, h1]; exact Real.log_pos (by norm_num)
    have hlog2 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
    have hlog_ub : -Real.log (1 / 100 * (3 / 10)) < 9 := by
      rw [← Real.log_inv, h1]
      have h2 : Real.log (1000 / 3 : ℝ) < Real.log (2 ^ 9) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h2; linarith
    nlinarith
  have hsM_lt : sM f (3 / 10) < (1 / 10 : ℝ) := by
    have hf_lt : f (sM f (3 / 10)) < f (1 / 10) := by
      rw [hf.f_sM]; dsimp [f]; norm_num
    by_contra hge; push Not at hge
    have hmono := hf.base.strictMonoOn.monotoneOn
      (⟨by norm_num, by norm_num⟩ : (1 / 10 : ℝ) ∈ Icc 0 1)
      (Ioo_subset_Icc_self hf.sM_mem_Ioo) hge
    linarith
  have hg_lt1 : gFunc f (3 / 10) (1 / 10) < 1 := by
    rw [gFunc_apply, cumulRecip_monod (by norm_num : (0 : ℝ) < 1 / 10)]
    have hinv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
    rw [hinv]
    nlinarith [hlog_pos, hlog_lt9]
  have hs_oo : (1 / 10 : ℝ) ∈ Ioo (sMinusInf f (3 / 10)) 1 := by
    refine ⟨?_, by norm_num⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h1 := hf.gFunc_sMinusInf; rw [← heq] at h1; linarith
    · have h1 : 1 < gFunc f (3 / 10) (1 / 10) :=
        hf.one_lt_gFunc_of_mem_Ioo ⟨by norm_num, hlt⟩
      linarith
  have hG_neg : gIntegral f (3 / 10) (3 / 10) (1 / 10) < 0 := by
    rw [hf.base.gIntegral_eq_alt (3 / 10) (3 / 10) ⟨by norm_num, by norm_num⟩,
      cumulRecip_monod (by norm_num : (0 : ℝ) < 1 / 10)]
    have hcon : ∫ ρ in (1 / 10 : ℝ)..1, ρ / f ρ =
        ∫ ρ in (1 / 10 : ℝ)..1, ((1 / 100 : ℝ) + ρ) := by
      refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
      have hρ_pos : 0 < ρ := (by norm_num : (0 : ℝ) < 1 / 10).trans_le
        ((uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1) ▸ hρ).1)
      dsimp only [f]; field_simp [hρ_pos.ne']
    have hF : ∀ ρ ∈ uIcc (1 / 10 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 / 100 : ℝ) * x + x ^ 2 / 2) ((1 / 100 : ℝ) + ρ) ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 100 : ℝ) * x) (1 / 100 : ℝ) ρ := by
        simpa using (hasDerivAt_id ρ).const_mul (1 / 100 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ρ ρ :=
        ((hasDerivAt_pow 2 ρ).div_const 2).congr_deriv (by ring)
      exact h1.add h2
    have hint_eq : ∫ ρ in (1 / 10 : ℝ)..1, ρ / f ρ = (504 / 1000 : ℝ) := by
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by continuity) _ _)]
      norm_num
    have hinv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
    rw [hint_eq, hinv]
    have hsq_lt : (Real.log 10) ^ 2 < 81 := by nlinarith [hlog_pos, hlog_lt9]
    nlinarith [hlog_pos, hlog_lt9, hsq_lt]
  have hΦ_nn : 0 ≤ phiFunc D (limitMMap D f (3 / 10) (3 / 10) 1 (1 / 10)) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩
      limitMMap_mem_Ico limitMMap_mem_Ico.1
  have hrhs_neg : (1 / (3 / 10 : ℝ)) ^ 2 * gIntegral f (3 / 10) (3 / 10) (1 / 10) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hG_neg
  exact ⟨hD, hf, hreg, hs_oo, hG_neg, hrhs_neg.trans_le hΦ_nn⟩

/-- Counterexample for the sharp-front asymptotic prefactor omitting the `1 / a` exponent,
which wrote `M(ξ) ~ (a * v / δ) * (-ξ)^(1 / a)` instead of `(a * v / δ)^(1 / a) * (-ξ)^(1 / a)`,
exhibiting a genuine TW solution with `(P1)`, `(P2)`, `(2.13)`, and `D(m) / m^2 → L₀ > 0` where
`M(ξ) / (-ξ)^(1 / 2)` converges to `(2 * v / L₀)^(1 / 2)` and fails to converge to `2 * v / L₀`. -/
theorem erratum_sharp_front_prefactor_typo :
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    ∃ D : ℝ → ℝ, ∃ L₀ v : ℝ, ∃ M S : ℝ → ℝ,
      DiffusionAssump D 2 2 ∧ SourceAssump f (1 / 64) (3 / 8) ∧
      ParameterRegime f (3 / 8) (1 / 2) ∧ 0 < L₀ ∧
      Tendsto (fun m ↦ D m / m ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 L₀) ∧
      IsReducedTW D f (3 / 8) (1 / 2) v (sMinusInf f (3 / 8)) M S ∧
      Tendsto (fun ξ ↦ M ξ / (-ξ) ^ (1 / 2 : ℝ)) (𝓝[<] 0) (𝓝 ((2 * v / L₀) ^ (1 / 2 : ℝ))) ∧
      ¬ Tendsto (fun ξ ↦ M ξ / (-ξ) ^ (1 / 2 : ℝ)) (𝓝[<] 0) (𝓝 (2 * v / L₀)) := by
  intro f
  obtain ⟨hD, hf, hreg, _, v, ⟨hv_pos, M, S, hTW⟩, _⟩ := theo_main_monod_witness
  let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
  have hL1 : Tendsto (fun m ↦ D m / m ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun m : ℝ ↦ (1 : ℝ) / (1 - m) ^ 2) 0 :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
    refine (by simpa using hc.continuousWithinAt.tendsto :
      Tendsto (fun m : ℝ ↦ (1 : ℝ) / (1 - m) ^ 2) (𝓝[>] 0) (𝓝 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    dsimp [D]; rw [Real.rpow_two, div_div, mul_comm ((1 - m) ^ 2), ← div_div,
      div_self (pow_ne_zero 2 hm.ne')]
  have hasymp1 := (sharp_front_asymptotics hD hf hreg hTW zero_lt_one hL1).2.1
  by_cases hne1 : 2 * v ≠ 1
  · refine ⟨D, 1, v, M, S, hD, hf, hreg, zero_lt_one, hL1, hTW,
      by simpa only [div_one] using hasymp1, ?_⟩
    intro hbad
    have heq := tendsto_nhds_unique (by simpa only [div_one] using hasymp1) hbad
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [← Real.rpow_natCast ((2 * v) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (mul_pos two_pos hv_pos).le] at hsq
    norm_num at hsq
    have h01 : 2 * v = 0 ∨ 2 * v = 1 := by
      have : (2 * v) * (2 * v - 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).imp id (fun h ↦ by linarith)
    rcases h01 with h0 | h1
    · linarith
    · exact hne1 h1
  · push Not at hne1
    let D₄ : ℝ → ℝ := fun m ↦ 4 * D m
    let v₂ : ℝ := 2 * v
    let M₂ : ℝ → ℝ := fun ξ ↦ M (ξ / 2)
    let S₂ : ℝ → ℝ := fun ξ ↦ S (ξ / 2)
    have hL₄ : Tendsto (fun m ↦ D₄ m / m ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 4) := by
      simpa only [D₄, mul_one, mul_div_assoc] using (tendsto_const_nhds (x := (4 : ℝ))).mul hL1
    have hD₄ : DiffusionAssump D₄ 2 2 := by
      rw [diffusionAssump_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · intro m hm; exact mul_nonneg (by norm_num) (hD.nonneg m hm)
      · intro m₁ hm₁ m₂ hm₂ h12
        exact mul_le_mul_of_nonneg_left (hD.monotoneOn hm₁ hm₂ h12) (by norm_num)
      · exact contDiffOn_const.mul hD.contDiffOn
      · exact ⟨4, by norm_num, hL₄⟩
      · obtain ⟨R₀, hR₀_pos, hR₀⟩ := hD.tendsto_one_mul
        refine ⟨4 * R₀, mul_pos (by norm_num) hR₀_pos, ?_⟩
        simpa only [D₄, mul_left_comm] using (tendsto_const_nhds (x := (4 : ℝ))).mul hR₀
    obtain ⟨hv, hMS_mem, hM_cont, hψ_c1, hS_c1, h_neg, hS_ode, hM_bot, hS_bot, h_right⟩ :=
      Eq.mp (isReducedTW_def D f (3 / 8) (1 / 2) v (sMinusInf f (3 / 8)) M S) hTW
    have h_half_bot : Tendsto (fun ξ : ℝ ↦ ξ / 2) atBot atBot :=
      tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2)
    have h_half_cont : Continuous (fun ξ : ℝ ↦ ξ / 2) := continuous_id.div_const 2
    have hψ₄_eq : (fun ξ ↦ kirchhoff D₄ (M₂ ξ)) = fun ξ ↦ 4 * kirchhoff D (M (ξ / 2)) := by
      ext ξ
      rw [kirchhoff_apply, kirchhoff_apply, ← intervalIntegral.integral_const_mul]
    have hTW₄ : IsReducedTW D₄ f (3 / 8) (1 / 2) v₂ (sMinusInf f (3 / 8)) M₂ S₂ := by
      rw [isReducedTW_def]
      refine ⟨mul_pos two_pos hv, fun ξ ↦ hMS_mem (ξ / 2), hM_cont.comp h_half_cont, ?_,
        hS_c1.comp (contDiff_id.div_const 2), fun ξ hξ ↦ ?_, fun ξ ↦ ?_, hM_bot.comp h_half_bot,
        hS_bot.comp h_half_bot, fun ξ hξ ↦ h_right (ξ / 2) (by linarith)⟩
      · rw [hψ₄_eq]
        exact contDiff_const.mul (hψ_c1.comp (contDiff_id.div_const 2))
      · obtain ⟨hM_oo, hS_oo, hM_der⟩ := h_neg (ξ / 2) (by linarith)
        have hd_half : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) ξ := by
          simpa using (hasDerivAt_id ξ).div_const 2
        refine ⟨hM_oo, hS_oo, ((hM_der.comp ξ hd_half).congr_deriv ?_)⟩
        dsimp [D₄, v₂, M₂, S₂]
        field_simp [(hD.pos _ hM_oo).ne']
        ring
      · have hd_S : HasDerivAt S₂ ((1 / 2) * deriv S (ξ / 2)) ξ := by
          have hd_half : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) ξ := by
            simpa using (hasDerivAt_id ξ).div_const 2
          have hc : HasDerivAt (fun x : ℝ ↦ S (x / 2)) (deriv S (ξ / 2) * (1 / 2)) ξ :=
            (hS_c1.differentiable_one (ξ / 2)).hasDerivAt.comp ξ hd_half
          exact hc.congr_deriv (by ring)
        rw [hd_S.deriv]
        have := hS_ode (ξ / 2)
        dsimp [v₂, M₂, S₂]; linarith
    have hasymp₄ := (sharp_front_asymptotics hD₄ hf hreg hTW₄ (by norm_num) hL₄).2.1
    refine ⟨D₄, 4, v₂, M₂, S₂, hD₄, hf, hreg, by norm_num, hL₄, hTW₄, hasymp₄, ?_⟩
    intro hbad
    have heq := tendsto_nhds_unique hasymp₄ hbad
    have hval : 2 * v₂ / 4 = 1 / 2 := by dsimp [v₂]; linarith
    rw [hval] at heq
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsq
    norm_num at hsq

/-- Counterexample for strict decrease of the weighted $L^1$ perturbation energy: on the
`theo_main_monod_witness` TW background with `L = 1`, `n = 1` (`Λ_1 = 2 π`), all parameter and
width conditions `Λ_1^2 > 2 f(1) - λ > 0` hold, yet the zero perturbation `(0, 0)` satisfies
`IsLinearizedModeSol` while `l1PerturbEnergy` is constant `0` and fails `StrictAntiOn`. -/
theorem erratum_theo_stability_zero_not_strict :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    let Λ := transverseMode 1 1
    ∃ v > (0 : ℝ), ∃ M0 S0 : ℝ → ℝ,
      IsReducedTW D f (3 / 8) (1 / 2) v (sMinusInf f (3 / 8)) M0 S0 ∧
      0 < 2 * f 1 - (3 / 8) ∧ 2 * f 1 - (3 / 8) < Λ ^ 2 ∧
      IsLinearizedModeSol D f (3 / 8) (1 / 2) v Λ M0 S0 0 0 ∧
      ¬ StrictAntiOn (l1PerturbEnergy (1 / 2) 0 0) (Ioi 0) := by
  intro D f Λ
  obtain ⟨_, _, _, _, v, ⟨hv_pos, M0, S0, hTW⟩, _⟩ := theo_main_monod_witness
  have hf1 : f 1 = 64 / 65 := by dsimp [f]; norm_num
  have hpos : 0 < 2 * f 1 - (3 / 8) := by rw [hf1]; norm_num
  have hΛ_gt : 2 * f 1 - (3 / 8) < Λ ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hΛ_eq : Λ = 2 * Real.pi := by dsimp [Λ]; rw [transverseMode_apply]; norm_num
    rw [hΛ_eq, hf1]
    nlinarith
  have hzero := isLinearizedModeSol_zero D f (3 / 8) (1 / 2) v Λ M0 S0
  exact ⟨v, hv_pos, M0, S0, hTW, hpos, hΛ_gt, hzero.1, hzero.2⟩

end ErrataWitnesses

end Papers.arxiv_2202_07748
