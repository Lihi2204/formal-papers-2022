module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Terry Haut, Beth
   Wingate, "Multilevel Parareal Algorithm with Averaging for Oscillatory Problems",
   arXiv:2211.17239, https://arxiv.org/abs/2211.17239, DOI: https://doi.org/10.1137/23m1547123.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import PaperLib.NumericalAnalysis.TimeIntegration.ModulationAveraging
public import Papers.arxiv_2211_17239.Defs
public import Papers.arxiv_2211_17239.MultilevelConvergence
public import TauCeti.Dynamics.Flow.TimeDependent

import PaperLib.NumericalAnalysis.TimeIntegration.ModulationStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multilevel Parareal Convergence With Temporal Averaging (`arXiv:2211.17239v4`)

Formalization of Section 3.3 (Theorem 3.5) of Juliane Rosemeier, Terry Haut, and Beth Wingate,
*"Multilevel Parareal Algorithm with Averaging for Oscillatory Problems"* (`arXiv:2211.17239v4`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Exact flow rollout and `M₁ = E - Ē` error bounds**: equivalence between single-step exact
   multilevel rollouts and `TauCeti.timeDependentFlow` (`exactMultilevelRollout_timeDependentFlow`),
   slow-time rescaling (`lipschitzWith_timeDependentSuspension_slowRescaled`), and level-wise
   `O(ε * η)` local error and Lipschitz defect bounds (`modErrorM1_timeDependentFlow_bounds`).
2. **Multilevel Parareal with averaging (Theorem 3.5)**: general level-wise spectral-factor
   convergence theorem (`thm_3_5_multilevel_with_averaging`) and its explicit finite-spectrum
   specialization matching the paper's `max_{ω₀ ≤ ω} {|ε / ω| κ(ε, η_l, ω)}` notation
   (`thm_3_5_multilevel_with_averaging_spectral`).
3. **Non-vacuity witness**: unconditional 3-level (`l = 2`, `N = 2`) nonlinear oscillatory ODE
   instantiation (`oscillatory_multilevel_averaging_witness`) on `y'(t) = cos (t / ε) * sin (y t)`
   with Forward Euler coarse/fine propagators and distinct level averaging windows `η₁ ≠ η₂`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2211_17239

open Filter MeasureTheory NumericalAnalysis NumericalAnalysis.Parareal TauCeti

/-! ### 1. Exact Flow Rollouts and Modulation Error `M₁` Bounds -/

section AveragedMultilevel

/-- Exact multilevel rollout of single-step `TauCeti.timeDependentFlow` propagators equals the
direct continuous-time flow from `offset * (N ^ l * ΔT₀)` to `(offset + n) * (N ^ l * ΔT₀)`. -/
theorem exactMultilevelRollout_timeDependentFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (timeDependentSuspension v))
    (ΔT₀ : ℝ) (N l offset : ℕ) (x : E) (n : ℕ) :
    exactMultilevelRollout
        (fun m y ↦ timeDependentFlow v hv ((m : ℝ) * ΔT₀) (((m + 1 : ℕ) : ℝ) * ΔT₀) y)
        N l offset x n =
      timeDependentFlow v hv
        ((offset : ℝ) * ((N : ℝ) ^ l * ΔT₀))
        (((offset + n : ℕ) : ℝ) * ((N : ℝ) ^ l * ΔT₀)) x := by
  let flow := timeDependentFlow v hv
  have hseq : ∀ (off k : ℕ),
      seqTraj (fun m y ↦ flow (((off + m : ℕ) : ℝ) * ΔT₀) (((off + m + 1 : ℕ) : ℝ) * ΔT₀) y)
          x k =
        flow ((off : ℝ) * ΔT₀) (((off + k : ℕ) : ℝ) * ΔT₀) x := by
    intro off k
    induction k with
    | zero => simp [flow, timeDependentFlow_self]
    | succ k ih =>
      rw [seqTraj_succ, ih]
      exact timeDependentFlow_trans v hv _ _ _ x
  rw [exactMultilevelRollout_eq_seqTraj]
  have hrewrite := hseq (offset * N ^ l) (n * N ^ l)
  have hs : ((offset * N ^ l : ℕ) : ℝ) * ΔT₀ = (offset : ℝ) * ((N : ℝ) ^ l * ΔT₀) := by
    push_cast; ring
  have ht : (((offset * N ^ l + n * N ^ l : ℕ) : ℝ) * ΔT₀) =
      (((offset + n : ℕ) : ℝ) * ((N : ℝ) ^ l * ΔT₀)) := by
    push_cast; ring
  simpa only [hs, ht] using hrewrite

/-- Slow-time suspension Lipschitz bound for `slowRescaledVecField Nvec ε` derived from the
physical-time suspension Lipschitz bound on `fun t x ↦ Nvec (t / ε) x`. -/
lemma lipschitzWith_timeDependentSuspension_slowRescaled {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Nvec : ℝ → E → E) {ε : ℝ} (hε : 0 < ε) {K_phys : ℝ≥0}
    (hphys : LipschitzWith K_phys (timeDependentSuspension fun t x ↦ Nvec (t / ε) x)) :
    LipschitzWith (⟨ε, hε.le⟩ * K_phys * max ⟨ε, hε.le⟩ 1)
      (timeDependentSuspension (slowRescaledVecField Nvec ε)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩
  rw [timeDependentSuspension_apply, timeDependentSuspension_apply, Prod.dist_eq, dist_self,
    max_eq_right dist_nonneg, slowRescaledVecField_apply, slowRescaledVecField_apply,
    dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
  have hdist := hphys.dist_le_mul (ε * τ₁, x₁) (ε * τ₂, x₂)
  rw [timeDependentSuspension_apply, timeDependentSuspension_apply, Prod.dist_eq, dist_self,
    max_eq_right dist_nonneg, dist_eq_norm,
    mul_div_cancel_left₀ _ hε.ne', mul_div_cancel_left₀ _ hε.ne'] at hdist
  have hmax : dist (ε * τ₁, x₁) (ε * τ₂, x₂) ≤ max ε 1 * dist (τ₁, x₁) (τ₂, x₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε,
      ← Real.dist_eq]
    exact max_le
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg (by positivity))
      (calc dist x₁ x₂ = 1 * dist x₁ x₂ := (one_mul _).symm
        _ ≤ max ε 1 * max (dist τ₁ τ₂) (dist x₁ x₂) :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg (by positivity))
  have hcoe : ((⟨ε, hε.le⟩ * K_phys * max ⟨ε, hε.le⟩ 1 : ℝ≥0) : ℝ) =
      ε * (K_phys : ℝ) * max ε 1 := by
    change ε * (K_phys : ℝ) * max ε 1 = _; rfl
  calc ε * ‖Nvec τ₁ x₁ - Nvec τ₂ x₂‖
      ≤ ε * ((K_phys : ℝ) * dist (ε * τ₁, x₁) (ε * τ₂, x₂)) :=
        mul_le_mul_of_nonneg_left hdist hε.le
    _ ≤ ε * ((K_phys : ℝ) * (max ε 1 * dist (τ₁, x₁) (τ₂, x₂))) := by gcongr
    _ = ((⟨ε, hε.le⟩ * K_phys * max ⟨ε, hε.le⟩ 1 : ℝ≥0) : ℝ) * dist (τ₁, x₁) (τ₂, x₂) := by
        rw [hcoe]; ring

private lemma continuous_of_suspension_lipschitz {E : Type*} [NormedAddCommGroup E]
    (v : ℝ → E → E) {K : ℝ≥0} (hv : LipschitzWith K (timeDependentSuspension v)) :
    Continuous fun p : ℝ × E ↦ v p.1 p.2 := by
  have hlip : LipschitzWith K (fun p : ℝ × E ↦ v p.1 p.2) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro p q
    have h := hv.dist_le_mul p q
    rw [timeDependentSuspension_apply, timeDependentSuspension_apply,
      Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
    exact h
  exact hlip.continuous

/-- Level-wise `M₁ = E - Ē` local error and Lipschitz defect bounds on `[m * ΔT, (m + 1) * ΔT]`
derived from `Nvec`'s spatial `C^{1,1}` bounds `(M, K₁, K₂)` on `[-η_max / 2, T / ε + η_max / 2]`
via `ModulationStability`. -/
theorem modErrorM1_timeDependentFlow_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Nvec : ℝ → E → E) (DN : ℝ → E → E →L[ℝ] E) {ε η η_max M K₁ K₂ ΔT T : ℝ}
    {K_phys : ℝ≥0} (hε : 0 < ε) (hη0 : 0 ≤ η) (hηmax : η ≤ η_max)
    (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hΔT0 : 0 ≤ ΔT) (hΔT_T : ΔT ≤ T)
    (hphys : LipschitzWith K_phys (timeDependentSuspension fun t x ↦ Nvec (t / ε) x))
    (hbnd : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E, ‖Nvec τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E,
      HasFDerivAt (Nvec τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ u v : E,
      ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    {m : ℕ} (hmT : ((m + 1 : ℕ) : ℝ) * ΔT ≤ T) :
    let hphys_avg := lipschitzWith_timeDependentSuspension_averaged_div Nvec hε η hphys
    let E_step : E → E :=
      timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
        ((m : ℝ) * ΔT) (((m + 1 : ℕ) : ℝ) * ΔT)
    let Ebar_step : E → E :=
      timeDependentFlow (fun t z ↦ averagedVecField Nvec η (t / ε) z)
        hphys_avg ((m : ℝ) * ΔT) (((m + 1 : ℕ) : ℝ) * ΔT)
    let Mtilde1 : ℝ := M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)
    let C_M1 : ℝ :=
      Real.exp (2 * K₁ * T) *
        (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T))
    (∀ x : E, ‖modErrorM1 E_step Ebar_step x‖ ≤ η * ε * Mtilde1) ∧
    (∀ x y : E, ‖modErrorM1 E_step Ebar_step x - modErrorM1 E_step Ebar_step y‖ ≤
      C_M1 * η * ε * ‖x - y‖) := by
  intro hphys_avg E_step Ebar_step Mtilde1 C_M1
  let hsusp_slow := lipschitzWith_timeDependentSuspension_slowRescaled Nvec hε hphys
  let hsusp_avg_slow :
      LipschitzWith (⟨ε, hε.le⟩ * K_phys * max ⟨ε, hε.le⟩ 1)
        (timeDependentSuspension (slowRescaledAvgVecField Nvec ε η)) :=
    lipschitzWith_timeDependentSuspension_smul_averagedVecField Nvec ε η hsusp_slow
  let s₀ : ℝ := ((m : ℝ) * ΔT) / ε
  let δ : ℝ := ΔT / ε
  have hδ0 : 0 ≤ δ := div_nonneg hΔT0 hε.le
  have hs0_nn : 0 ≤ s₀ := by dsimp only [s₀]; positivity
  have hs0_add : (((m + 1 : ℕ) : ℝ) * ΔT) / ε = s₀ + δ := by
    dsimp only [s₀, δ]; push_cast; ring
  have hs0_add_le : s₀ + δ ≤ T / ε := by
    rw [← hs0_add]; exact div_le_div_of_nonneg_right hmT hε.le
  let N_shift : ℝ → E → E := shiftedVecField Nvec s₀
  have hshift_mem : ∀ τ ∈ Set.Icc (-η / 2) (δ + η / 2),
      s₀ + τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2) := fun τ hτ ↦ by
    constructor <;> linarith [hτ.1, hτ.2, hs0_nn, hs0_add_le, hηmax]
  have hcont_N : Continuous fun p : ℝ × E ↦ Nvec p.1 p.2 := by
    have hcont_phys := continuous_of_suspension_lipschitz _ hphys
    have heq : (fun p : ℝ × E ↦ Nvec p.1 p.2) =
        fun p : ℝ × E ↦ Nvec ((ε * p.1) / ε) p.2 := by
      ext ⟨τ, x⟩; rw [mul_div_cancel_left₀ _ hε.ne']
    rw [heq]; exact hcont_phys.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hcont_shift : ContinuousOn (fun p : ℝ × E ↦ N_shift p.1 p.2)
      (Set.Icc (-η / 2) (δ + η / 2) ×ˢ Set.univ) := by
    have hrew : (fun p : ℝ × E ↦ N_shift p.1 p.2) = fun p : ℝ × E ↦ Nvec (s₀ + p.1) p.2 := by
      ext ⟨τ, x⟩; dsimp only [N_shift]; rw [shiftedVecField_apply]
    rw [hrew]
    exact (hcont_N.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)).continuousOn
  have hlip_shift : ∀ τ ∈ Set.Icc (-η / 2) (δ + η / 2), ∀ x y : E,
      ‖N_shift τ x - N_shift τ y‖ ≤ K₁ * ‖x - y‖ := fun τ hτ x y ↦
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ ↦ (hfderiv (s₀ + τ) (hshift_mem τ hτ) w).hasFDerivWithinAt)
      (fun w _ ↦ hDN_bnd (s₀ + τ) (hshift_mem τ hτ) w) (Set.mem_univ y) (Set.mem_univ x)
  have hN_shift_eq : (fun τ z ↦ ε • N_shift τ z) =
      shiftedVecField (slowRescaledVecField Nvec ε) s₀ := by
    ext τ z; simp only [N_shift, shiftedVecField_apply, slowRescaledVecField_apply]
  have hsusp_N_shift :
      LipschitzWith (⟨ε, hε.le⟩ * K_phys * max ⟨ε, hε.le⟩ 1)
        (timeDependentSuspension fun τ z ↦ ε • N_shift τ z) := by
    rw [hN_shift_eq]; exact lipschitzWith_timeDependentSuspension_shifted hsusp_slow s₀
  have hNavg_shift_eq : (fun τ z ↦ ε • averagedVecField N_shift η τ z) =
      shiftedVecField (slowRescaledAvgVecField Nvec ε η) s₀ := by
    ext τ z
    rw [shiftedVecField_apply, slowRescaledAvgVecField_apply,
      ← shiftedVecField_apply (averagedVecField Nvec η) s₀ τ z, shiftedVecField_averagedVecField]
  have hsusp_Navg_shift :
      LipschitzWith (⟨ε, hε.le⟩ * K_phys * max ⟨ε, hε.le⟩ 1)
        (timeDependentSuspension fun τ z ↦ ε • averagedVecField N_shift η τ z) := by
    rw [hNavg_shift_eq]; exact lipschitzWith_timeDependentSuspension_shifted hsusp_avg_slow s₀
  have hcongr_flow :
      ∀ {v₁ v₂ : ℝ → E → E} (hv : v₁ = v₂) {K₁ K₂ : ℝ≥0}
        (h₁ : LipschitzWith K₁ (timeDependentSuspension v₁))
        (h₂ : LipschitzWith K₂ (timeDependentSuspension v₂)) (x : E),
        timeDependentFlow v₁ h₁ 0 δ x = timeDependentFlow v₂ h₂ 0 δ x := by
    rintro v₁ _ rfl K₁ K₂ h₁ h₂ x
    exact congrFun (congrFun (congrFun (timeDependentFlow_congr v₁ h₁ h₂) 0) δ) x
  have hE_eq : ∀ x : E, E_step x =
      timeDependentFlow (fun τ z ↦ ε • N_shift τ z) hsusp_N_shift 0 δ x := fun x ↦ by
    dsimp only [E_step]
    rw [timeDependentFlow_physical_eq_slow Nvec hε.ne' hphys hsusp_slow, hs0_add,
      timeDependentFlow_shift hsusp_slow s₀ δ x]
    exact hcongr_flow hN_shift_eq.symm _ hsusp_N_shift x
  have hEbar_eq : ∀ x : E, Ebar_step x =
      timeDependentFlow (fun τ z ↦ ε • averagedVecField N_shift η τ z)
        hsusp_Navg_shift 0 δ x := fun x ↦ by
    dsimp only [Ebar_step]
    rw [timeDependentFlow_avg_physical_eq_slow Nvec hε.ne' η hphys_avg hsusp_avg_slow, hs0_add,
      timeDependentFlow_shift hsusp_avg_slow s₀ δ x]
    exact hcongr_flow hNavg_shift_eq.symm _ hsusp_Navg_shift x
  have hεδ : ε * δ = ΔT := by dsimp only [δ]; field_simp [hε.ne']
  have hT_nonneg : 0 ≤ T := hΔT0.trans hΔT_T
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [modErrorM1_apply, hE_eq x, hEbar_eq x]
    have h1 := norm_timeDependentFlow_sub_averaged_le hε.le hη0 hM hK₁
      hsusp_N_shift hsusp_Navg_shift hcont_shift
      (fun τ hτ z ↦ hbnd (s₀ + τ) (hshift_mem τ hτ) z) hlip_shift x δ ⟨hδ0, le_rfl⟩
    refine h1.trans ?_
    rw [show 1 / 2 * ε * K₁ * δ = 1 / 2 * K₁ * (ε * δ) by ring,
      show ε * K₁ * δ = K₁ * (ε * δ) by ring, hεδ]
    calc ε * η * M * (1 + (1 / 2 : ℝ) * K₁ * ΔT) * Real.exp (K₁ * ΔT)
        = η * ε * (M * (1 + (1 / 2 : ℝ) * K₁ * ΔT) * Real.exp (K₁ * ΔT)) := by ring
      _ ≤ η * ε * Mtilde1 := by dsimp only [Mtilde1]; gcongr
  · rw [modErrorM1_apply, modErrorM1_apply, hE_eq x, hEbar_eq x, hE_eq y, hEbar_eq y]
    have h2 := norm_timeDependentFlow_averaged_diff_le hδ0 hε.le hη0 hM hK₁ hK₂
      hsusp_N_shift hsusp_Navg_shift hcont_shift
      (fun τ hτ z ↦ hbnd (s₀ + τ) (hshift_mem τ hτ) z)
      (fun τ hτ z ↦ hfderiv (s₀ + τ) (hshift_mem τ hτ) z)
      (fun τ hτ ↦ hDN_cont (s₀ + τ) (hshift_mem τ hτ))
      (fun τ hτ z ↦ hDN_bnd (s₀ + τ) (hshift_mem τ hτ) z)
      (fun τ hτ u v ↦ hDN_lip (s₀ + τ) (hshift_mem τ hτ) u v) x y δ ⟨hδ0, le_rfl⟩
    refine h2.trans ?_
    rw [show 1 / 2 * ε * δ = 1 / 2 * (ε * δ) by ring,
      show 2 * ε * δ = 2 * (ε * δ) by ring,
      show 1 / 2 * ε * K₁ * δ = 1 / 2 * K₁ * (ε * δ) by ring,
      show ε * K₁ * δ = K₁ * (ε * δ) by ring, hεδ]
    have h_inner :
        K₁ + (1 / 2 : ℝ) * ΔT * (K₁ ^ 2 + 2 * K₂ * M) +
            2 * ΔT * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * ΔT) * Real.exp (K₁ * ΔT) ≤
          K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
            2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T) := by gcongr
    have hexp_sq : Real.exp (K₁ * ΔT) * Real.exp (K₁ * ΔT) ≤ Real.exp (2 * K₁ * T) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hnn1 : 0 ≤ Real.exp (K₁ * ΔT) * Real.exp (K₁ * ΔT) := by positivity
    have hnn2 : 0 ≤ K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
        2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T) := by positivity
    calc ε * η * ‖x - y‖ * Real.exp (K₁ * ΔT) *
            (K₁ + (1 / 2 : ℝ) * ΔT * (K₁ ^ 2 + 2 * K₂ * M) +
              2 * ΔT * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * ΔT) * Real.exp (K₁ * ΔT)) *
            Real.exp (K₁ * ΔT)
        = (Real.exp (K₁ * ΔT) * Real.exp (K₁ * ΔT) *
            (K₁ + (1 / 2 : ℝ) * ΔT * (K₁ ^ 2 + 2 * K₂ * M) +
              2 * ΔT * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * ΔT) * Real.exp (K₁ * ΔT))) *
            η * ε * ‖x - y‖ := by ring
      _ ≤ C_M1 * η * ε * ‖x - y‖ := by dsimp only [C_M1]; gcongr

/-! ### 2. Theorem 3.5: Multilevel Parareal With Averaging -/

/-- Multilevel Parareal convergence theorem with temporal averaging on levels `1, ..., l`:
combines `TauCeti.timeDependentFlow` exactness, the `O(ε * η_j)` modulation error and Lipschitz
defect bounds, averaged coarse propagator truncation/stability hypotheses on `Gbar`, and the
level-zero fine propagator bound. -/
theorem thm_3_5_multilevel_with_averaging {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Nvec : ℝ → E → E) (DN : ℝ → E → E →L[ℝ] E)
    (Gbar : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (η C₂ κ : ℕ → ℝ) (p_c p₀ : ℕ) {ε η_max M K₁ K₂ C_G Mtilde0 ΔT₀ c T : ℝ}
    {K_phys : ℝ≥0} (hl : 1 ≤ l) (hε : 0 < ε)
    (hphys : LipschitzWith K_phys (timeDependentSuspension fun t x ↦ Nvec (t / ε) x))
    (hη : ∀ j ∈ Finset.Icc 1 l, 0 ≤ η j ∧ η j ≤ η_max)
    (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hM0 : 0 ≤ Mtilde0)
    (hΔT₀ : 0 ≤ ΔT₀) (hc : 0 ≤ c)
    (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j) (hκ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ κ j)
    (hbnd : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E, ‖Nvec τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E,
      HasFDerivAt (Nvec τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ u v : E,
      ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hT : ((offset + n : ℕ) : ℝ) * levelStep ΔT₀ N l ≤ T)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N -
          timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
            ((off : ℝ) * ΔT₀) (((off + N : ℕ) : ℝ) * ΔT₀) x‖ ≤
        c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖Gbar j m x - Gbar j m y‖ ≤ (1 + C₂ j * levelStep ΔT₀ N j) * ‖x - y‖)
    (hM0_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖modErrorM0
            (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
              (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
              ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j))
            (Gbar j m) x -
          modErrorM0
            (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
              (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
              ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j))
            (Gbar j m) y‖ ≤
        C_G * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * ‖x - y‖)
    (hM0_loc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖modErrorM0
            (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
              (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
              ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j))
            (Gbar j m) x‖ ≤
        C_G * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * Mtilde0) :
    let Mtilde1 : ℝ := M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)
    let C_M1 : ℝ :=
      Real.exp (2 * K₁ * T) *
        (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T))
    let C : ℝ := max C_G (max C_M1 1)
    let alphaBar : ℕ → ℝ :=
      fun j ↦ C * η j * ε + C * levelStep ΔT₀ N j ^ (p_c + 1) * κ j
    let beta : ℕ → ℝ := fun j ↦ 1 + C₂ j * levelStep ΔT₀ N j
    let gammaBar : ℕ → ℝ :=
      fun j ↦ C * η j * ε * Mtilde1 + C * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * Mtilde0
    let delta0 : ℝ := c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀
    ∃ α₀ : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (alphaBar j)) ∧
      ‖multilevelParareal Gbar F₀ N iters l offset u₀ n -
          timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
            ((offset : ℝ) * levelStep ΔT₀ N l)
            (((offset + n : ℕ) : ℝ) * levelStep ΔT₀ N l) u₀‖ ≤
        ∑ j ∈ Finset.Icc 1 l,
          binomLevelErrorTerm (gammaBar j) (alphaBar j) (beta j) (if j = l then n else N)
              (iters j) *
            ∏ m ∈ Finset.Icc (j + 1) l, binomLevelAmpFactor (beta m) (α₀ m) N +
          delta0 * ∏ j ∈ Finset.Icc 1 l, binomLevelAmpFactor (beta j) (α₀ j) N := by
  intro Mtilde1 C_M1 C alphaBar beta gammaBar delta0
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) (levelStep_nonneg hΔT₀ N l)).trans hT
  have hC_ge1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCG_le : C_G ≤ C := le_max_left _ _
  have hCM1_le : C_M1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hM1_nn : 0 ≤ Mtilde1 := by dsimp only [Mtilde1]; positivity
  have hα_nn : ∀ j ∈ Finset.Icc 1 l, 0 ≤ alphaBar j := fun j hj ↦ by
    dsimp only [alphaBar]
    have h1 := (hη j hj).1; have h2 := hκ j hj; have h3 := levelStep_nonneg hΔT₀ N j; positivity
  have hβ_ge : ∀ j ∈ Finset.Icc 1 l, 1 ≤ beta j := fun j hj ↦ by
    dsimp only [beta]
    exact le_add_of_nonneg_right (mul_nonneg (hC₂ j hj) (levelStep_nonneg hΔT₀ N j))
  have hγ_nn : ∀ j ∈ Finset.Icc 1 l, 0 ≤ gammaBar j := fun j hj ↦ by
    dsimp only [gammaBar]
    have h1 := (hη j hj).1; have h2 := hκ j hj; have h3 := levelStep_nonneg hΔT₀ N j; positivity
  have hδ₀_nn : 0 ≤ delta0 := by
    dsimp only [delta0]; have h1 := levelStep_nonneg hΔT₀ N 1; positivity
  let E₀ : ℕ → E → E := fun m y ↦
    timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
      ((m : ℝ) * ΔT₀) (((m + 1 : ℕ) : ℝ) * ΔT₀) y
  have hroll_eq : ∀ lev off x m,
      exactMultilevelRollout E₀ N lev off x m =
        timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
          ((off : ℝ) * levelStep ΔT₀ N lev) (((off + m : ℕ) : ℝ) * levelStep ΔT₀ N lev) x :=
    fun lev off x m ↦ by
      rw [exactMultilevelRollout_timeDependentFlow _ hphys ΔT₀ N lev off x m,
        levelStep_eq_pow_mul]
  have hroll_sub : ∀ j ∈ Finset.Icc 1 l, ∀ m (x : E),
      exactMultilevelRollout E₀ N (j - 1) (m * N) x N =
        timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
          ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j) x := by
    intro j hj m x
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [hroll_eq]
    have hstep_rel : (N : ℝ) * levelStep ΔT₀ N (j - 1) = levelStep ΔT₀ N j := by
      rw [← levelStep_succ, Nat.sub_add_cancel hj1]
    have hs : ((m * N : ℕ) : ℝ) * levelStep ΔT₀ N (j - 1) = (m : ℝ) * levelStep ΔT₀ N j := by
      rw [Nat.cast_mul, mul_assoc, hstep_rel]
    have ht : (((m * N + N : ℕ) : ℝ) * levelStep ΔT₀ N (j - 1)) =
        ((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j := by
      rw [show m * N + N = (m + 1) * N by ring, Nat.cast_mul, mul_assoc, hstep_rel]
    rw [hs, ht]
  have hlevel0' : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤ delta0 := by
    intro off hoff x
    have hE0_roll : seqTraj (fun m ↦ E₀ (off + m)) x N =
        timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
          ((off : ℝ) * ΔT₀) (((off + N : ℕ) : ℝ) * ΔT₀) x := by
      simpa only [exactMultilevelRollout_zero, levelStep_zero] using hroll_eq 0 off x N
    rw [hE0_roll]; exact hlevel0 off hoff x
  have hm_bound : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j),
      ((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j ≤ T := by
    intro j hj m hm
    have hj_le : j ≤ l := (Finset.mem_Icc.mp hj).2
    have hΔj_nn : 0 ≤ levelStep ΔT₀ N j := levelStep_nonneg hΔT₀ N j
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((offset + n : ℕ) : ℝ) * (N : ℝ) ^ (l - j) := by
      exact_mod_cast (by omega : m + 1 ≤ (offset + n) * N ^ (l - j))
    calc ((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j
        ≤ (((offset + n : ℕ) : ℝ) * (N : ℝ) ^ (l - j)) * levelStep ΔT₀ N j :=
          mul_le_mul_of_nonneg_right hm1 hΔj_nn
      _ = ((offset + n : ℕ) : ℝ) * levelStep ΔT₀ N l := by
          rw [levelStep_eq_pow_mul, levelStep_eq_pow_mul, mul_assoc]; congr 1
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj_le]
      _ ≤ T := hT
  have hdiff_lip' : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - Gbar j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - Gbar j m y)‖ ≤
        alphaBar j * ‖x - y‖ := by
    intro j hj m hm x y
    rw [hroll_sub j hj m x, hroll_sub j hj m y]
    have hmT := hm_bound j hj m hm
    have hΔj0 : 0 ≤ levelStep ΔT₀ N j := levelStep_nonneg hΔT₀ N j
    have hΔj_T : levelStep ΔT₀ N j ≤ T :=
      (le_mul_of_one_le_left hΔj0 (by exact_mod_cast Nat.succ_pos m)).trans hmT
    have hM1 := (modErrorM1_timeDependentFlow_bounds Nvec DN hε (hη j hj).1 (hη j hj).2
      hM hK₁ hK₂ hΔj0 hΔj_T hphys hbnd hfderiv hDN_cont hDN_bnd hDN_lip hmT).2 x y
    have hM0 := hM0_lip j hj m hm x y
    set E_step := timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
      ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j)
    set Ebar_step := timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
      (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
      ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j)
    have hsplit : (E_step x - Gbar j m x) - (E_step y - Gbar j m y) =
        (modErrorM1 E_step Ebar_step x - modErrorM1 E_step Ebar_step y) +
          (modErrorM0 Ebar_step (Gbar j m) x - modErrorM0 Ebar_step (Gbar j m) y) := by
      simp only [modErrorM1_apply, modErrorM0_apply]; abel
    have hnorm := hsplit ▸ norm_add_le
      (modErrorM1 E_step Ebar_step x - modErrorM1 E_step Ebar_step y)
      (modErrorM0 Ebar_step (Gbar j m) x - modErrorM0 Ebar_step (Gbar j m) y)
    have h1 : C_M1 * η j * ε * ‖x - y‖ ≤ C * η j * ε * ‖x - y‖ := by
      have := (hη j hj).1; gcongr
    have h2 : C_G * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * ‖x - y‖ ≤
        C * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * ‖x - y‖ := by
      have := hκ j hj; gcongr
    exact hnorm.trans ((add_le_add (hM1.trans h1) (hM0.trans h2)).trans_eq
      (by dsimp only [alphaBar]; ring))
  have hloc' : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - Gbar j m x‖ ≤ gammaBar j := by
    intro j hj m hm x
    rw [hroll_sub j hj m x]
    have hmT := hm_bound j hj m hm
    have hΔj0 : 0 ≤ levelStep ΔT₀ N j := levelStep_nonneg hΔT₀ N j
    have hΔj_T : levelStep ΔT₀ N j ≤ T :=
      (le_mul_of_one_le_left hΔj0 (by exact_mod_cast Nat.succ_pos m)).trans hmT
    have hM1 := (modErrorM1_timeDependentFlow_bounds Nvec DN hε (hη j hj).1 (hη j hj).2
      hM hK₁ hK₂ hΔj0 hΔj_T hphys hbnd hfderiv hDN_cont hDN_bnd hDN_lip hmT).1 x
    have hM0 := hM0_loc j hj m hm x
    set E_step := timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
      ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j)
    set Ebar_step := timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
      (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
      ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j)
    have hsplit : E_step x - Gbar j m x =
        modErrorM1 E_step Ebar_step x + modErrorM0 Ebar_step (Gbar j m) x :=
      (modErrorM1_add_modErrorM0 E_step Ebar_step (Gbar j m) x).symm
    have hnorm := hsplit ▸ norm_add_le
      (modErrorM1 E_step Ebar_step x) (modErrorM0 Ebar_step (Gbar j m) x)
    have h1 : η j * ε * Mtilde1 ≤ C * η j * ε * Mtilde1 := by
      have := (hη j hj).1
      calc η j * ε * Mtilde1 = 1 * (η j * ε * Mtilde1) := (one_mul _).symm
        _ ≤ C * (η j * ε * Mtilde1) := mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
        _ = C * η j * ε * Mtilde1 := by ring
    have h2 : C_G * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * Mtilde0 ≤
        C * levelStep ΔT₀ N j ^ (p_c + 1) * κ j * Mtilde0 := by
      have := hκ j hj; gcongr
    exact hnorm.trans (add_le_add (hM1.trans h1) (hM0.trans h2))
  have hmain := multilevel_parareal_general_binom_le Gbar F₀ E₀ N l iters alphaBar beta gammaBar
    delta0 hl hδ₀_nn hα_nn hβ_ge hγ_nn offset u₀ hn hlevel0' hG_lip hdiff_lip' hloc'
  simpa only [hroll_eq] using hmain

/-- Finite-spectrum specialization of `thm_3_5_multilevel_with_averaging` instantiating the
level-wise spectral factor verbatim as `max_{ω ∈ Ω, ω₀ ≤ ω} {|ε / ω| * κSpec ε (η j) ω}` for a
positive frequency cutoff `0 < ω₀` (guarding division by zero). -/
theorem thm_3_5_multilevel_with_averaging_spectral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (Nvec : ℝ → E → E) (DN : ℝ → E → E →L[ℝ] E)
    (Gbar : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (η C₂ : ℕ → ℝ) (Ω : Finset ℝ) (ω₀ : ℝ) (κSpec : ℝ → ℝ → ℝ → ℝ)
    (p_c p₀ : ℕ) {ε η_max M K₁ K₂ C_G Mtilde0 ΔT₀ c T : ℝ} {K_phys : ℝ≥0}
    (hl : 1 ≤ l) (hε : 0 < ε) (hω₀ : 0 < ω₀)
    (hΩ : (Ω.filter (ω₀ ≤ ·)).Nonempty)
    (hphys : LipschitzWith K_phys (timeDependentSuspension fun t x ↦ Nvec (t / ε) x))
    (hη : ∀ j ∈ Finset.Icc 1 l, 0 ≤ η j ∧ η j ≤ η_max)
    (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hM0 : 0 ≤ Mtilde0)
    (hΔT₀ : 0 ≤ ΔT₀) (hc : 0 ≤ c)
    (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hκSpec : ∀ j ∈ Finset.Icc 1 l, ∀ ω ∈ Ω.filter (ω₀ ≤ ·), 0 ≤ κSpec ε (η j) ω)
    (hbnd : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E, ‖Nvec τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E,
      HasFDerivAt (Nvec τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η_max / 2) (T / ε + η_max / 2), ∀ u v : E,
      ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hT : ((offset + n : ℕ) : ℝ) * levelStep ΔT₀ N l ≤ T)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N -
          timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
            ((off : ℝ) * ΔT₀) (((off + N : ℕ) : ℝ) * ΔT₀) x‖ ≤
        c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖Gbar j m x - Gbar j m y‖ ≤ (1 + C₂ j * levelStep ΔT₀ N j) * ‖x - y‖)
    (hM0_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖modErrorM0
            (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
              (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
              ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j))
            (Gbar j m) x -
          modErrorM0
            (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
              (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
              ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j))
            (Gbar j m) y‖ ≤
        C_G * levelStep ΔT₀ N j ^ (p_c + 1) *
          ((Ω.filter (ω₀ ≤ ·)).sup' hΩ fun ω ↦ |ε / ω| * κSpec ε (η j) ω) * ‖x - y‖)
    (hM0_loc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖modErrorM0
            (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
              (lipschitzWith_timeDependentSuspension_averaged_div Nvec hε (η j) hphys)
              ((m : ℝ) * levelStep ΔT₀ N j) (((m + 1 : ℕ) : ℝ) * levelStep ΔT₀ N j))
            (Gbar j m) x‖ ≤
        C_G * levelStep ΔT₀ N j ^ (p_c + 1) *
          ((Ω.filter (ω₀ ≤ ·)).sup' hΩ fun ω ↦ |ε / ω| * κSpec ε (η j) ω) * Mtilde0) :
    let Mtilde1 : ℝ := M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)
    let C_M1 : ℝ :=
      Real.exp (2 * K₁ * T) *
        (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T))
    let C : ℝ := max C_G (max C_M1 1)
    let κMax : ℕ → ℝ := fun j ↦
      (Ω.filter (ω₀ ≤ ·)).sup' hΩ fun ω ↦ |ε / ω| * κSpec ε (η j) ω
    let alphaBar : ℕ → ℝ :=
      fun j ↦ C * η j * ε + C * levelStep ΔT₀ N j ^ (p_c + 1) * κMax j
    let beta : ℕ → ℝ := fun j ↦ 1 + C₂ j * levelStep ΔT₀ N j
    let gammaBar : ℕ → ℝ :=
      fun j ↦ C * η j * ε * Mtilde1 + C * levelStep ΔT₀ N j ^ (p_c + 1) * κMax j * Mtilde0
    let delta0 : ℝ := c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀
    ∃ α₀ : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (alphaBar j)) ∧
      ‖multilevelParareal Gbar F₀ N iters l offset u₀ n -
          timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
            ((offset : ℝ) * levelStep ΔT₀ N l)
            (((offset + n : ℕ) : ℝ) * levelStep ΔT₀ N l) u₀‖ ≤
        ∑ j ∈ Finset.Icc 1 l,
          binomLevelErrorTerm (gammaBar j) (alphaBar j) (beta j) (if j = l then n else N)
              (iters j) *
            ∏ m ∈ Finset.Icc (j + 1) l, binomLevelAmpFactor (beta m) (α₀ m) N +
          delta0 * ∏ j ∈ Finset.Icc 1 l, binomLevelAmpFactor (beta j) (α₀ j) N := by
  have hκ_nn : ∀ j ∈ Finset.Icc 1 l,
      0 ≤ (Ω.filter (ω₀ ≤ ·)).sup' hΩ fun ω ↦ |ε / ω| * κSpec ε (η j) ω := by
    intro j hj
    obtain ⟨ω, hω⟩ := hΩ
    have hω_pos : 0 < ω := hω₀.trans_le (Finset.mem_filter.mp hω).2
    have hterm_nn : 0 ≤ |ε / ω| * κSpec ε (η j) ω := by
      rw [abs_of_pos (div_pos hε hω_pos)]
      exact mul_nonneg (div_pos hε hω_pos).le (hκSpec j hj ω hω)
    exact Finset.le_sup'_of_le _ hω hterm_nn
  exact thm_3_5_multilevel_with_averaging Nvec DN Gbar F₀ N l iters η C₂
    (fun j ↦ (Ω.filter (ω₀ ≤ ·)).sup' hΩ fun ω ↦ |ε / ω| * κSpec ε (η j) ω)
    p_c p₀ hl hε hphys hη hM hK₁ hK₂ hM0 hΔT₀ hc hC₂ hκ_nn
    hbnd hfderiv hDN_cont hDN_bnd hDN_lip offset u₀ hn hT hlevel0 hG_lip hM0_lip hM0_loc

end AveragedMultilevel

/-! ### 3. Three-Level Oscillatory Non-Vacuity Witness -/

section MultilevelWitness

private lemma continuous_of_lip_real {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) : Continuous f := by
  have h : LipschitzWith (Real.toNNReal L) f :=
    lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL]
      exact hf t₁ t₂
  exact h.continuous

private lemma lipschitzWith_sin_prod (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf_bnd : ∀ t : ℝ, |f t| ≤ 1)
    (hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) :
    LipschitzWith (Real.toNNReal (L + 1))
      (timeDependentSuspension fun t x ↦ f t * Real.sin x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
  rw [timeDependentSuspension_apply, timeDependentSuspension_apply, Prod.dist_eq, Prod.dist_eq,
    dist_self, max_eq_right dist_nonneg, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal (L + 1) (by linarith)]
  have h1 : |f t₁ * Real.sin x₁ - f t₂ * Real.sin x₂| ≤ L * |t₁ - t₂| + |x₁ - x₂| := by
    have hsplit : f t₁ * Real.sin x₁ - f t₂ * Real.sin x₂ =
        (f t₁ - f t₂) * Real.sin x₁ + f t₂ * (Real.sin x₁ - Real.sin x₂) := by ring
    rw [hsplit]
    have ha : |(f t₁ - f t₂) * Real.sin x₁| ≤ L * |t₁ - t₂| := by
      rw [abs_mul]
      exact (mul_le_mul (hf_lip t₁ t₂) (Real.abs_sin_le_one x₁) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have hb : |f t₂ * (Real.sin x₁ - Real.sin x₂)| ≤ |x₁ - x₂| := by
      rw [abs_mul]
      exact (mul_le_mul (hf_bnd t₂) (Real.abs_sin_sub_sin_le x₁ x₂) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hmax : L * |t₁ - t₂| + |x₁ - x₂| ≤ (L + 1) * max |t₁ - t₂| |x₁ - x₂| := by
    have ha := mul_le_mul_of_nonneg_left (le_max_left |t₁ - t₂| |x₁ - x₂|) hL
    have hb := le_max_right |t₁ - t₂| |x₁ - x₂|
    linarith
  exact h1.trans hmax

private lemma sin_sub_sub_sin_sub_le (a b c d : ℝ) :
    |(Real.sin a - Real.sin b) - (Real.sin c - Real.sin d)| ≤
      |(a - b) - (c - d)| + (|a - c| + |b - d|) * |c - d| := by
  have hcont : ∀ x y : ℝ, Continuous fun s : ℝ ↦ Real.cos (y + s * (x - y)) * (x - y) := by
    intro x y; fun_prop
  have hftc : ∀ x y : ℝ,
      Real.sin x - Real.sin y = ∫ s in (0 : ℝ)..1, Real.cos (y + s * (x - y)) * (x - y) := by
    intro x y
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ Real.sin (y + s * (x - y)))
      (f' := fun s ↦ Real.cos (y + s * (x - y)) * (x - y))
      (fun s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ y + u * (x - y)) (x - y) s := by
          simpa using ((hasDerivAt_id' s).mul_const (x - y)).const_add y
        exact (Real.hasDerivAt_sin (y + s * (x - y))).comp s hlin)
      ((hcont x y).intervalIntegrable _ _)
    simpa using h.symm
  rw [hftc a b, hftc c d, ← intervalIntegral.integral_sub
    ((hcont a b).intervalIntegrable _ _) ((hcont c d).intervalIntegrable _ _)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |(a - b) - (c - d)| + (|a - c| + |b - d|) * |c - d|)
    (f := fun s ↦ Real.cos (b + s * (a - b)) * (a - b) - Real.cos (d + s * (c - d)) * (c - d))
    fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le; have hs1 : s ≤ 1 := hs.2
      rw [Real.norm_eq_abs, show Real.cos (b + s * (a - b)) * (a - b) -
          Real.cos (d + s * (c - d)) * (c - d) =
          Real.cos (b + s * (a - b)) * ((a - b) - (c - d)) +
            (Real.cos (b + s * (a - b)) - Real.cos (d + s * (c - d))) * (c - d) by ring]
      have h1 : |Real.cos (b + s * (a - b)) * ((a - b) - (c - d))| ≤ |(a - b) - (c - d)| := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) le_rfl (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have harg : |(b + s * (a - b)) - (d + s * (c - d))| ≤ |a - c| + |b - d| := by
        rw [show (b + s * (a - b)) - (d + s * (c - d)) =
            s * (a - c) + (1 - s) * (b - d) by ring]
        have hsa : |s| = s := abs_of_nonneg hs0
        have h1s : |1 - s| = 1 - s := abs_of_nonneg (by linarith)
        calc |s * (a - c) + (1 - s) * (b - d)|
            ≤ s * |a - c| + (1 - s) * |b - d| := by
              simpa only [abs_mul, hsa, h1s] using abs_add_le (s * (a - c)) ((1 - s) * (b - d))
          _ ≤ 1 * |a - c| + 1 * |b - d| := add_le_add
              (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
          _ = |a - c| + |b - d| := by ring
      have h2 : |(Real.cos (b + s * (a - b)) - Real.cos (d + s * (c - d))) * (c - d)| ≤
          (|a - c| + |b - d|) * |c - d| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((Real.abs_cos_sub_cos_le _ _).trans harg) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hle

private lemma sin_prod_flow_lip (f : ℝ → ℝ) (hf_bnd : ∀ t : ℝ, |f t| ≤ 1) {K : ℝ≥0}
    (hv : LipschitzWith K (timeDependentSuspension fun t x ↦ f t * Real.sin x))
    {t₀ t : ℝ} (ht0 : t₀ ≤ t) (x y : ℝ) :
    |timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t x -
        timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t y| ≤
      Real.exp (t - t₀) * |x - y| := by
  set φx := fun r ↦ timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ (t₀ + r) x
  set φy := fun r ↦ timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ (t₀ + r) y
  have hderiv : ∀ z r,
      HasDerivAt (fun u ↦ timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ (t₀ + u) z)
        ((1 : ℝ) • (f (t₀ + r) * Real.sin
          (timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ (t₀ + r) z))) r :=
    fun z r ↦ by
      rw [one_smul]
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_timeDependentFlow _ hv t₀ (t₀ + r) z).scomp r
          ((hasDerivAt_id' r).const_add t₀)
  have hgb := norm_sub_le_exp_of_hasDerivAt (N := fun r z ↦ f (t₀ + r) * Real.sin z)
    (S := Set.univ) (T := t - t₀) (ε := 1) (K := 1)
    (sub_nonneg.mpr ht0) zero_le_one
    (fun r _ u _ w _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, one_mul]
      exact (mul_le_mul (hf_bnd _) (Real.abs_sin_sub_sin_le u w)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun r _ ↦ hderiv x r) (fun r _ ↦ hderiv y r) (t - t₀) ⟨sub_nonneg.mpr ht0, le_rfl⟩
  have h0 : φx 0 - φy 0 = x - y := by simp [φx, φy, timeDependentFlow_self]
  simpa only [φx, φy, add_sub_cancel, h0, Real.norm_eq_abs, one_mul, mul_one, mul_comm] using hgb

private lemma sin_prod_flow_bounds (f : ℝ → ℝ) {L ΔT : ℝ} (hL : 0 ≤ L)
    (hΔT0 : 0 ≤ ΔT) (hΔT1 : ΔT ≤ 1) (hf_bnd : ∀ t : ℝ, |f t| ≤ 1)
    (hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ L * |t₁ - t₂|)
    {K : ℝ≥0}
    (hv : LipschitzWith K (timeDependentSuspension fun t x ↦ f t * Real.sin x)) :
    let step : ℝ → ℝ → ℝ := fun t₀ x ↦
      timeDependentFlow (fun t y ↦ f t * Real.sin y) hv t₀ (t₀ + ΔT) x
    let euler : ℝ → ℝ → ℝ := fun t₀ x ↦ x + ΔT * (f t₀ * Real.sin x)
    (∀ t₀ x y, ‖euler t₀ x - euler t₀ y‖ ≤ (1 + ΔT) * ‖x - y‖) ∧
      (∀ t₀ x, ‖step t₀ x - euler t₀ x‖ ≤ (L + 1) * ΔT ^ 2) ∧
      (∀ t₀ x y, ‖(step t₀ x - euler t₀ x) - (step t₀ y - euler t₀ y)‖ ≤
        (L + 7) * ΔT ^ 2 * ‖x - y‖) := by
  intro step euler
  have hcont_f : Continuous f := continuous_of_lip_real hL hf_lip
  have hcont_z : ∀ t₀ z : ℝ, Continuous fun s ↦
      f s * Real.sin (timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s z) :=
    fun _ _ ↦ hcont_f.mul (Real.continuous_sin.comp
      ((continuous_timeDependentFlow _ hv).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  have hstep_sub : ∀ t₀ z : ℝ, step t₀ z - euler t₀ z =
      ∫ s in t₀..(t₀ + ΔT),
        (f s * Real.sin (timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s z) -
          f t₀ * Real.sin z) := fun t₀ z ↦ by
    dsimp only [step, euler]
    rw [timeDependentFlow_eq_integral _ hv t₀ (t₀ + ΔT) z,
      show ΔT * (f t₀ * Real.sin z) = ∫ _ in t₀..(t₀ + ΔT), f t₀ * Real.sin z by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul],
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hcont_z t₀ z).intervalIntegrable _ _) intervalIntegrable_const]
  have hflow_bnd : ∀ t₀ t x, t ∈ Set.Icc t₀ (t₀ + ΔT) →
      |timeDependentFlow (fun s y ↦ f s * Real.sin y) hv t₀ t x - x| ≤ ΔT := by
    intro t₀ t x ht
    rw [timeDependentFlow_eq_integral _ hv t₀ t x, add_sub_cancel_left]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t) (C := 1)
      (f := fun s ↦ f s * Real.sin (timeDependentFlow _ hv t₀ s x)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf_bnd s) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
    exact hle.trans (by linarith [ht.2])
  have hflow_lip : ∀ t₀ t x y, t ∈ Set.Icc t₀ (t₀ + ΔT) →
      |timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t x -
          timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t y| ≤
        3 * |x - y| := fun t₀ t x y ht ↦ by
    have hexp : Real.exp (t - t₀) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [ht.2])).trans Real.exp_one_lt_three.le
    exact (sin_prod_flow_lip f hf_bnd hv ht.1 x y).trans
      (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · intro t₀ x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [euler]
    rw [show (x + ΔT * (f t₀ * Real.sin x)) - (y + ΔT * (f t₀ * Real.sin y)) =
        (x - y) + ΔT * (f t₀ * (Real.sin x - Real.sin y)) by ring]
    have h2 : |ΔT * (f t₀ * (Real.sin x - Real.sin y))| ≤ ΔT * |x - y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hΔT0]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (hf_bnd t₀) (Real.abs_sin_sub_sin_le x y)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hΔT0
    exact (abs_add_le _ _).trans ((add_le_add le_rfl h2).trans_eq (by ring))
  · intro t₀ x
    rw [hstep_sub t₀ x]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + ΔT)
      (C := (L + 1) * ΔT)
      (f := fun s ↦ f s * Real.sin (timeDependentFlow _ hv t₀ s x) - f t₀ * Real.sin x)
      fun s hs ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hs_mem : s ∈ Set.Icc t₀ (t₀ + ΔT) := Set.Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, show f s * Real.sin (timeDependentFlow _ hv t₀ s x) -
            f t₀ * Real.sin x =
            (f s - f t₀) * Real.sin (timeDependentFlow _ hv t₀ s x) +
              f t₀ * (Real.sin (timeDependentFlow _ hv t₀ s x) - Real.sin x) by ring]
        have ha : |(f s - f t₀) * Real.sin (timeDependentFlow _ hv t₀ s x)| ≤ L * ΔT := by
          rw [abs_mul]
          calc |f s - f t₀| * |Real.sin _|
              ≤ (L * |s - t₀|) * 1 := mul_le_mul (hf_lip s t₀) (Real.abs_sin_le_one _)
                (abs_nonneg _) (by positivity)
            _ ≤ L * ΔT := by
                rw [mul_one, abs_of_nonneg (sub_nonneg.mpr hs_mem.1)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs_mem.2]) hL
        have hb : |f t₀ * (Real.sin (timeDependentFlow _ hv t₀ s x) - Real.sin x)| ≤
            ΔT := by
          rw [abs_mul]
          exact ((mul_le_mul (hf_bnd t₀) (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)).trans (hflow_bnd t₀ s x hs_mem)
        exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    rw [add_sub_cancel_left, abs_of_nonneg hΔT0] at hle
    exact hle.trans_eq (by ring)
  · intro t₀ x y
    rw [hstep_sub t₀ x, hstep_sub t₀ y, ← intervalIntegral.integral_sub
      ((hcont_z t₀ x).intervalIntegrable _ _ |>.sub intervalIntegrable_const)
      ((hcont_z t₀ y).intervalIntegrable _ _ |>.sub intervalIntegrable_const)]
    have hdiff_flow : ∀ t ∈ Set.Icc t₀ (t₀ + ΔT),
        |(timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ t x - x) -
            (timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ t y - y)| ≤
          3 * ΔT * |x - y| := by
      intro t ht
      rw [timeDependentFlow_eq_integral _ hv t₀ t x,
        timeDependentFlow_eq_integral _ hv t₀ t y, add_sub_cancel_left,
        add_sub_cancel_left, ← intervalIntegral.integral_sub
          ((hcont_z t₀ x).intervalIntegrable t₀ t) ((hcont_z t₀ y).intervalIntegrable t₀ t)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
        (C := 3 * |x - y|)
        (f := fun s ↦ f s * Real.sin (timeDependentFlow _ hv t₀ s x) -
          f s * Real.sin (timeDependentFlow _ hv t₀ s y)) fun s hs ↦ by
          rw [Set.uIoc_of_le ht.1] at hs
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          exact ((mul_le_mul (hf_bnd s) (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)).trans
            (hflow_lip t₀ s x y ⟨hs.1.le, hs.2.trans ht.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
      exact (hle.trans (mul_le_mul_of_nonneg_left (b := t - t₀) (c := ΔT)
        (by linarith [ht.2]) (by positivity))).trans_eq (by ring)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + ΔT)
      (C := (L + 7) * ΔT * ‖x - y‖)
      (f := fun s ↦ (f s * Real.sin (timeDependentFlow _ hv t₀ s x) - f t₀ * Real.sin x) -
        (f s * Real.sin (timeDependentFlow _ hv t₀ s y) - f t₀ * Real.sin y))
      fun s hs ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hs_mem : s ∈ Set.Icc t₀ (t₀ + ΔT) := Set.Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        set φx := timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s x
        set φy := timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s y
        rw [show (f s * Real.sin φx - f t₀ * Real.sin x) -
            (f s * Real.sin φy - f t₀ * Real.sin y) =
            f s * ((Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y)) +
              (f s - f t₀) * (Real.sin x - Real.sin y) by ring]
        have ha1 : |(Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y)| ≤
            7 * ΔT * |x - y| := by
          have h1 := hdiff_flow s hs_mem
          have h2 := hflow_lip t₀ s x y hs_mem
          have h3 := hflow_bnd t₀ s y hs_mem
          calc |(Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y)|
              ≤ |(φx - x) - (φy - y)| + (|φx - φy| + |x - y|) * |φy - y| :=
                sin_sub_sub_sin_sub_le φx x φy y
            _ ≤ 3 * ΔT * |x - y| + (3 * |x - y| + |x - y|) * ΔT := by gcongr
            _ = 7 * ΔT * |x - y| := by ring
        have ha : |f s * ((Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y))| ≤
            7 * ΔT * |x - y| := by
          rw [abs_mul]
          exact (mul_le_mul (hf_bnd s) ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hb : |(f s - f t₀) * (Real.sin x - Real.sin y)| ≤ L * ΔT * |x - y| := by
          rw [abs_mul]
          have hfs : |f s - f t₀| ≤ L * ΔT := (hf_lip s t₀).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hs_mem.1)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs_mem.2]) hL)
          exact mul_le_mul hfs (Real.abs_sin_sub_sin_le x y) (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    rw [add_sub_cancel_left, abs_of_nonneg hΔT0] at hle
    exact hle.trans_eq (by ring)

private noncomputable def oscAvgKernel (η τ : ℝ) : ℝ :=
  if 0 < η then ∫ r in (-1 / 2 : ℝ)..(1 / 2), avgBump r * Real.cos (τ + η * r) else Real.cos τ

private lemma averagedVecField_cos_sin (η τ x : ℝ) :
    averagedVecField (fun s y ↦ Real.cos s * Real.sin y) η τ x =
      oscAvgKernel η τ * Real.sin x := by
  by_cases hη : 0 < η
  · rw [averagedVecField_eq_normalized _ hη]
    simp only [oscAvgKernel, hη, ↓reduceIte, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [smul_eq_mul]; ring
  · simp only [oscAvgKernel, averagedVecField_def, hη, ↓reduceIte]

private lemma oscAvgKernel_bnd (η τ : ℝ) : |oscAvgKernel η τ| ≤ 1 := by
  by_cases hη : 0 < η
  · simp only [oscAvgKernel, hη, ↓reduceIte]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num)
      (f := fun r ↦ avgBump r * Real.cos (τ + η * r))
      (Eventually.of_forall fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (avgBump_nonneg r)]
        exact mul_le_of_le_one_right (avgBump_nonneg r) (Real.abs_cos_le_one _))
      ((continuous_avgBump).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, integral_avgBump] at hle
    exact hle
  · simp only [oscAvgKernel, hη, ↓reduceIte]; exact Real.abs_cos_le_one τ

private lemma oscAvgKernel_lip (η τ₁ τ₂ : ℝ) :
    |oscAvgKernel η τ₁ - oscAvgKernel η τ₂| ≤ |τ₁ - τ₂| := by
  by_cases hη : 0 < η
  · simp only [oscAvgKernel, hη, ↓reduceIte]
    have hint : ∀ τ : ℝ, IntervalIntegrable
        (fun r : ℝ ↦ avgBump r * Real.cos (τ + η * r)) volume (-1 / 2 : ℝ) (1 / 2) := fun τ ↦
      (continuous_avgBump.mul (Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hint τ₁) (hint τ₂)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num)
      (f := fun r ↦ avgBump r * Real.cos (τ₁ + η * r) - avgBump r * Real.cos (τ₂ + η * r))
      (Eventually.of_forall fun r _ ↦ by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (avgBump_nonneg r)]
        refine mul_le_mul_of_nonneg_left ?_ (avgBump_nonneg r)
        simpa [add_sub_add_right_eq_sub] using Real.abs_cos_sub_cos_le (τ₁ + η * r) (τ₂ + η * r))
      ((continuous_avgBump.mul_const |τ₁ - τ₂|).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_avgBump, one_mul] at hle
    exact hle
  · simp only [oscAvgKernel, hη, ↓reduceIte]; exact Real.abs_cos_sub_cos_le τ₁ τ₂

private lemma oscAvgKernel_zero_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 < oscAvgKernel η 0 := by
  simp only [oscAvgKernel, hη0, ↓reduceIte]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_avgBump.mul (Real.continuous_cos.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    (fun r hr ↦ mul_pos (avgBump_pos_of_abs_lt (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩))
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hr.1, Real.two_le_pi],
        by nlinarith [hr.2, Real.two_le_pi]⟩))
    (by norm_num)

/-- Non-vacuity witness for `thm_3_5_multilevel_with_averaging` and
`thm_3_5_multilevel_with_averaging_spectral` (Theorem 3.5) on a 3-level
(`l = 2`, `N = 2`, `ΔT₀ = 1 / 4`, `ΔT₁ = 1 / 2`, `ΔT₂ = 1`, `T = 2`) nonlinear oscillatory ODE
`y'(t) = cos (t / ε) * sin (y t)` with `ε = 1 / 4`, distinct averaging windows
`η 1 = 1 / 4` and `η 2 = 1 / 2`, Forward Euler fine propagator `F₀`, and Forward Euler averaged
coarse propagators `Gbar`. -/
theorem oscillatory_multilevel_averaging_witness (u₀ : ℝ) (iters : ℕ → ℕ) :
    let Nvec : ℝ → ℝ → ℝ := fun τ x ↦ Real.cos τ * Real.sin x
    let ε : ℝ := 1 / 4
    let ΔT₀ : ℝ := 1 / 4
    let η : ℕ → ℝ := fun j ↦ if j = 1 then 1 / 4 else 1 / 2
    let F₀ : ℕ → ℝ → ℝ := fun m x ↦ x + ΔT₀ * Nvec ((m : ℝ) * ΔT₀ / ε) x
    let Gbar : ℕ → ℕ → ℝ → ℝ := fun j m x ↦
      x + levelStep ΔT₀ 2 j * averagedVecField Nvec (η j) ((m : ℝ) * levelStep ΔT₀ 2 j / ε) x
    Nvec 0 1 ≠ 0 ∧ Nvec Real.pi 1 ≠ Nvec 0 1 ∧ F₀ 0 1 ≠ 1 ∧ Gbar 1 0 1 ≠ 1 ∧ Gbar 2 0 1 ≠ 1 ∧
      ∃ (K_phys : ℝ≥0)
        (hphys : LipschitzWith K_phys (timeDependentSuspension fun t x ↦ Nvec (t / ε) x)),
        let Mtilde1 : ℝ := (1 : ℝ) * (1 + (1 / 2 : ℝ) * 1 * 2) * Real.exp (1 * 2)
        let C_M1 : ℝ :=
          Real.exp (2 * 1 * 2) *
            (1 + (1 / 2 : ℝ) * 2 * ((1 : ℝ) ^ 2 + 2 * 1 * 1) +
              2 * 2 * 1 * 1 * (1 + (1 / 2 : ℝ) * 1 * 2) * Real.exp (1 * 2))
        let C : ℝ := max (11 : ℝ) (max C_M1 1)
        let alphaBar : ℕ → ℝ := fun j ↦ C * η j * ε + C * levelStep ΔT₀ 2 j ^ 2 * 1
        let beta : ℕ → ℝ := fun j ↦ 1 + 1 * levelStep ΔT₀ 2 j
        let gammaBar : ℕ → ℝ :=
          fun j ↦ C * η j * ε * Mtilde1 + C * levelStep ΔT₀ 2 j ^ 2 * 1 * 1
        let delta0 : ℝ := 15 * levelStep ΔT₀ 2 1 * ΔT₀ ^ 1
        ∃ α₀ : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 2, α₀ j ∈ Set.Icc 0 (alphaBar j)) ∧
          ‖multilevelParareal Gbar F₀ 2 iters 2 0 u₀ 2 -
              timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
                ((0 : ℝ) * levelStep ΔT₀ 2 2) (((0 + 2 : ℕ) : ℝ) * levelStep ΔT₀ 2 2) u₀‖ ≤
            ∑ j ∈ Finset.Icc 1 2,
              binomLevelErrorTerm (gammaBar j) (alphaBar j) (beta j) 2 (iters j) *
                ∏ m ∈ Finset.Icc (j + 1) 2, binomLevelAmpFactor (beta m) (α₀ m) 2 +
              delta0 * ∏ j ∈ Finset.Icc 1 2, binomLevelAmpFactor (beta j) (α₀ j) 2 := by
  intro Nvec ε ΔT₀ η F₀ Gbar
  let DN : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun τ x ↦
    (Real.cos τ * Real.cos x) • ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → ℝ := fun t ↦ Real.cos (t / ε)
  have hf_bnd : ∀ t : ℝ, |f t| ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ 4 * |t₁ - t₂| := fun t₁ t₂ ↦
    (Real.abs_cos_sub_cos_le _ _).trans_eq (by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < ε)]; dsimp only [ε]; ring)
  have hphys := lipschitzWith_sin_prod f (L := 4) (by norm_num) hf_bnd hf_lip
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hstep1 : levelStep ΔT₀ 2 1 = 1 / 2 := by
    rw [levelStep_eq_pow_mul]; dsimp only [ΔT₀]; norm_num
  have hstep2 : levelStep ΔT₀ 2 2 = 1 := by
    rw [levelStep_eq_pow_mul]; dsimp only [ΔT₀]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, _, hphys, ?_⟩
  · dsimp only [Nvec]; rw [Real.cos_zero, one_mul]; exact hsin1.ne'
  · dsimp only [Nvec]; rw [Real.cos_pi, Real.cos_zero]; linarith
  · dsimp only [F₀, Nvec]; rw [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
    have hpos : 0 < ΔT₀ * Real.sin 1 := mul_pos (by dsimp only [ΔT₀]; norm_num) hsin1
    linarith
  · dsimp only [Gbar, Nvec]
    rw [Nat.cast_zero, zero_mul, zero_div, averagedVecField_cos_sin, hstep1]
    have hker : 0 < oscAvgKernel (η 1) 0 :=
      oscAvgKernel_zero_pos (by dsimp only [η]; norm_num) (by dsimp only [η]; norm_num)
    have hpos : 0 < (1 / 2 : ℝ) * (oscAvgKernel (η 1) 0 * Real.sin 1) :=
      mul_pos (by norm_num) (mul_pos hker hsin1)
    linarith
  · dsimp only [Gbar, Nvec]
    rw [Nat.cast_zero, zero_mul, zero_div, averagedVecField_cos_sin, hstep2]
    have hker : 0 < oscAvgKernel (η 2) 0 :=
      oscAvgKernel_zero_pos (by dsimp only [η]; norm_num) (by dsimp only [η]; norm_num)
    have hpos : 0 < (1 : ℝ) * (oscAvgKernel (η 2) 0 * Real.sin 1) :=
      mul_pos one_pos (mul_pos hker hsin1)
    linarith
  · obtain ⟨_, hPloc0, _⟩ := sin_prod_flow_bounds f (L := 4) (ΔT := ΔT₀)
      (by norm_num) (by norm_num) (by norm_num) hf_bnd hf_lip hphys
    have hlevel0 : ∀ off, off + 2 ≤ (0 + 2) * 2 ^ 2 → ∀ x : ℝ,
        ‖seqTraj (fun m ↦ F₀ (off + m)) x 2 -
            timeDependentFlow (fun t z ↦ Nvec (t / ε) z) hphys
              ((off : ℝ) * ΔT₀) (((off + 2 : ℕ) : ℝ) * ΔT₀) x‖ ≤
          15 * levelStep ΔT₀ 2 1 * ΔT₀ ^ 1 := by
      intro off _ x
      let z := seqTraj (fun m ↦ F₀ (off + m)) x
      let w : ℕ → ℝ := fun j ↦
        timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys
          ((off : ℝ) * ΔT₀) (((off + j : ℕ) : ℝ) * ΔT₀) x
      have hind : ∀ j : ℕ, ‖z j - w j‖ ≤ (j : ℝ) * Real.exp ((j : ℝ) * ΔT₀) * (5 * ΔT₀ ^ 2) := by
        intro j
        induction j with
        | zero =>
          dsimp only [z, w]
          rw [seqTraj_zero, Nat.add_zero, timeDependentFlow_self, sub_self, norm_zero]
          norm_num
        | succ j ih =>
          set tj : ℝ := ((off + j : ℕ) : ℝ) * ΔT₀
          have hw_next : w (j + 1) =
              timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (w j) := by
            dsimp only [w]
            rw [show ((off + (j + 1) : ℕ) : ℝ) * ΔT₀ = tj + ΔT₀ by dsimp only [tj]; push_cast; ring]
            exact (timeDependentFlow_trans _ hphys ((off : ℝ) * ΔT₀) tj (tj + ΔT₀) x).symm
          have hz_next : z (j + 1) = z j + ΔT₀ * (f tj * Real.sin (z j)) := by
            dsimp only [z]; rw [seqTraj_succ]
          rw [hz_next, hw_next]
          have ha : ‖(z j + ΔT₀ * (f tj * Real.sin (z j))) -
              timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (z j)‖ ≤
              5 * ΔT₀ ^ 2 := by
            rw [norm_sub_rev]; exact (hPloc0 tj (z j)).trans_eq (by norm_num)
          have hb : ‖timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (z j) -
              timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (w j)‖ ≤
              Real.exp ΔT₀ * ‖z j - w j‖ := by
            have ht0 : tj ≤ tj + ΔT₀ := by norm_num [ΔT₀]
            simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
              sin_prod_flow_lip f hf_bnd hphys ht0 (z j) (w j)
          have hexp_ge : 1 ≤ Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) := Real.one_le_exp (by positivity)
          have hexp_add : Real.exp ΔT₀ * Real.exp ((j : ℝ) * ΔT₀) =
              Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc ‖(z j + ΔT₀ * (f tj * Real.sin (z j))) -
                timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (w j)‖
              ≤ ‖(z j + ΔT₀ * (f tj * Real.sin (z j))) -
                  timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (z j)‖ +
                ‖timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (z j) -
                  timeDependentFlow (fun t y ↦ f t * Real.sin y) hphys tj (tj + ΔT₀) (w j)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 5 * ΔT₀ ^ 2 + Real.exp ΔT₀ * ((j : ℝ) * Real.exp ((j : ℝ) * ΔT₀) *
                  (5 * ΔT₀ ^ 2)) :=
                add_le_add ha (hb.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le))
            _ ≤ 5 * ΔT₀ ^ 2 * Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) +
                  (j : ℝ) * (Real.exp ΔT₀ * Real.exp ((j : ℝ) * ΔT₀)) * (5 * ΔT₀ ^ 2) :=
                add_le_add (le_mul_of_one_le_right (by positivity) hexp_ge) (le_of_eq (by ring))
            _ = ((j + 1 : ℕ) : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) * (5 * ΔT₀ ^ 2) := by
                rw [hexp_add]; push_cast; ring
      refine (hind 2).trans ?_
      have hexp_le : Real.exp ((2 : ℝ) * ΔT₀) ≤ 3 :=
        (Real.exp_le_exp.mpr (by dsimp only [ΔT₀]; norm_num)).trans Real.exp_one_lt_three.le
      rw [hstep1, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      calc 2 * Real.exp (2 * ΔT₀) * (5 * ΔT₀ ^ 2) ≤ 2 * 3 * (5 * ΔT₀ ^ 2) := by gcongr
        _ = 15 * (1 / 2) * ΔT₀ ^ 1 := by dsimp only [ΔT₀]; norm_num
    have hlevel_bounds : ∀ j ∈ Finset.Icc 1 2,
        let ΔTj := levelStep ΔT₀ 2 j
        (∀ (m : ℕ) (x y : ℝ), ‖Gbar j m x - Gbar j m y‖ ≤ (1 + 1 * ΔTj) * ‖x - y‖) ∧
        (∀ (m : ℕ) (x y : ℝ),
          ‖modErrorM0
                (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
                  (lipschitzWith_timeDependentSuspension_averaged_div Nvec
                    (by norm_num : 0 < ε) (η j) hphys)
                  ((m : ℝ) * ΔTj) (((m + 1 : ℕ) : ℝ) * ΔTj))
                (Gbar j m) x -
              modErrorM0
                (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
                  (lipschitzWith_timeDependentSuspension_averaged_div Nvec
                    (by norm_num : 0 < ε) (η j) hphys)
                  ((m : ℝ) * ΔTj) (((m + 1 : ℕ) : ℝ) * ΔTj))
                (Gbar j m) y‖ ≤
            11 * ΔTj ^ 2 * 1 * ‖x - y‖) ∧
        (∀ (m : ℕ) (x : ℝ),
          ‖modErrorM0
                (timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z)
                  (lipschitzWith_timeDependentSuspension_averaged_div Nvec
                    (by norm_num : 0 < ε) (η j) hphys)
                  ((m : ℝ) * ΔTj) (((m + 1 : ℕ) : ℝ) * ΔTj))
                (Gbar j m) x‖ ≤
            11 * ΔTj ^ 2 * 1 * 1) := by
      intro j hj ΔTj
      have hj_cases : j = 1 ∨ j = 2 := by have := Finset.mem_Icc.mp hj; omega
      have hΔTj_le1 : ΔTj ≤ 1 := by
        rcases hj_cases with rfl | rfl
        · dsimp only [ΔTj]; rw [hstep1]; norm_num
        · dsimp only [ΔTj]; rw [hstep2]
      have hΔTj_nn : 0 ≤ ΔTj := levelStep_nonneg (by norm_num) 2 j
      let fAvg : ℝ → ℝ := fun t ↦ oscAvgKernel (η j) (t / ε)
      have hfAvg_bnd : ∀ t, |fAvg t| ≤ 1 := fun t ↦ oscAvgKernel_bnd (η j) (t / ε)
      have hfAvg_lip : ∀ t₁ t₂, |fAvg t₁ - fAvg t₂| ≤ 4 * |t₁ - t₂| := fun t₁ t₂ ↦
        (oscAvgKernel_lip (η j) (t₁ / ε) (t₂ / ε)).trans_eq (by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < ε)]; dsimp only [ε]; ring)
      have hphys_avg := lipschitzWith_timeDependentSuspension_averaged_div Nvec
        (by norm_num : 0 < ε) (η j) hphys
      have hphys_avg' := lipschitzWith_sin_prod fAvg (by norm_num) hfAvg_bnd hfAvg_lip
      have havg_eq : (fun t x ↦ averagedVecField Nvec (η j) (t / ε) x) =
          fun t x ↦ fAvg t * Real.sin x := by
        ext t x; exact averagedVecField_cos_sin (η j) (t / ε) x
      have hstep_avg_eq : ∀ (m : ℕ) (x : ℝ),
          timeDependentFlow (fun t z ↦ averagedVecField Nvec (η j) (t / ε) z) hphys_avg
            ((m : ℝ) * ΔTj) (((m + 1 : ℕ) : ℝ) * ΔTj) x =
          timeDependentFlow (fun t y ↦ fAvg t * Real.sin y) hphys_avg'
            ((m : ℝ) * ΔTj) ((m : ℝ) * ΔTj + ΔTj) x := fun m x ↦ by
        rw [show (((m + 1 : ℕ) : ℝ) * ΔTj) = (m : ℝ) * ΔTj + ΔTj by push_cast; ring]
        let y : ℝ → ℝ := fun u ↦
          timeDependentFlow (fun t w ↦ averagedVecField Nvec (η j) (t / ε) w) hphys_avg
            ((m : ℝ) * ΔTj) u x
        have hy : ∀ u, HasDerivAt y (fAvg u * Real.sin (y u)) u := fun u ↦ by
          rw [← congrFun (congrFun havg_eq u) (y u)]
          exact hasDerivAt_timeDependentFlow _ hphys_avg ((m : ℝ) * ΔTj) u x
        exact (eq_timeDependentFlow _ hphys_avg' hy ((m : ℝ) * ΔTj) ((m : ℝ) * ΔTj + ΔTj)).trans
          (by dsimp only [y]; rw [timeDependentFlow_self])
      have hGbar_eq : ∀ (m : ℕ) (x : ℝ),
          Gbar j m x = x + ΔTj * (fAvg ((m : ℝ) * ΔTj) * Real.sin x) :=
        fun m x ↦ by dsimp only [Gbar, ΔTj]; rw [averagedVecField_cos_sin]
      obtain ⟨hGlip_b, hloc_b, hdiff_b⟩ :=
        sin_prod_flow_bounds fAvg (L := 4) (ΔT := ΔTj) (by norm_num) hΔTj_nn hΔTj_le1
          hfAvg_bnd hfAvg_lip hphys_avg'
      refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_, fun m x ↦ ?_⟩
      · simpa only [hGbar_eq, one_mul] using hGlip_b ((m : ℝ) * ΔTj) x y
      · simp only [modErrorM0_apply, hstep_avg_eq, hGbar_eq]
        exact (hdiff_b ((m : ℝ) * ΔTj) x y).trans_eq (by ring)
      · simp only [modErrorM0_apply, hstep_avg_eq, hGbar_eq]
        exact (hloc_b ((m : ℝ) * ΔTj) x).trans (by nlinarith [sq_nonneg ΔTj])
    let Ω : Finset ℝ := {1, 2}
    have hΩ : (Ω.filter (1 ≤ ·)).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨by simp [Ω], le_rfl⟩⟩
    have hκMax : (Ω.filter (1 ≤ ·)).sup' hΩ (fun ω ↦ |ε / ω| * (4 : ℝ)) = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le hΩ _ fun ω hω ↦ ?_
        have hω_mem : ω = 1 ∨ ω = 2 := by simpa [Ω] using (Finset.mem_filter.mp hω).1
        rcases hω_mem with rfl | rfl <;> dsimp only [ε] <;> norm_num
      · exact Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨by simp [Ω], le_rfl⟩)
          (by dsimp only [ε]; norm_num)
    simpa only [ite_self, Nat.cast_zero, hκMax] using
      thm_3_5_multilevel_with_averaging_spectral Nvec DN Gbar F₀ 2 2 iters η (fun _ ↦ 1) Ω 1
        (fun _ _ _ ↦ 4) 1 1
        (ε := ε) (η_max := 1 / 2) (M := 1) (K₁ := 1) (K₂ := 1) (C_G := 11) (Mtilde0 := 1)
        (ΔT₀ := ΔT₀) (c := 15) (T := 2) (by omega) (by norm_num) zero_lt_one hΩ hphys
        (fun j _ ↦ by dsimp only [η]; split_ifs <;> constructor <;> norm_num)
        zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num) (by norm_num)
        (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num)
        (fun τ _ x ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Nvec]; rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (fun τ _ x ↦ ((Real.hasDerivAt_sin x).const_mul (Real.cos τ)).hasFDerivAt.congr_fderiv
          (by ext; simp [DN, mul_comm]))
        (fun τ _ ↦ by dsimp only [DN]; fun_prop)
        (fun τ _ x ↦ by
          dsimp only [DN]
          refine (norm_smul_le _ _).trans ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
            ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (fun τ _ u v ↦ by
          dsimp only [DN]; rw [← sub_smul]
          refine (norm_smul_le _ _).trans ?_
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          have h1 : |Real.cos τ| * |Real.cos u - Real.cos v| ≤ 1 * |u - v| :=
            mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_sub_cos_le u v)
              (abs_nonneg _) zero_le_one
          exact (mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _)
            (by positivity)).trans_eq (by rw [mul_one, Real.norm_eq_abs]))
        0 u₀ le_rfl (by rw [hstep2]; norm_num) hlevel0
        (fun j hj m _ x y ↦ (hlevel_bounds j hj).1 m x y)
        (fun j hj m _ x y ↦ by rw [hκMax]; exact (hlevel_bounds j hj).2.1 m x y)
        (fun j hj m _ x ↦ by rw [hκMax]; exact (hlevel_bounds j hj).2.2 m x)

end MultilevelWitness

end Papers.arxiv_2211_17239
