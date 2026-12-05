/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.Defs
public import Papers.arxiv_2203_16808.SecondOrderAveraging
public import Papers.arxiv_2203_16808.NearIdentityShift
public import Papers.arxiv_2203_16808.NearIdentityBounds
public import Papers.arxiv_2203_16808.SingularPerturbationWellPosedness
public import Papers.arxiv_2203_16808.BoundaryLayerLyapunov
public import Papers.arxiv_2203_16808.BoundaryLayerSlowBounds

/-!
# Fast-Time Boundary-Layer Trajectory Approximation (`arXiv:2203.16808v1`, Lemma B.2)

Formalization of Lemma B.2 (`\thlabel{lem:A}`, lines 423–616) in Appendix B of Abdelgalil,
Eldesoukey, and Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source
Seeking* (`arXiv:2203.16808v1`, `3d_source_seeking.tex`):

* `Papers.arxiv_2203_16808.shifted_trajectory_approx_on`: Lemma B.2 (`\thlabel{lem:A}`) on a
  closed forward-invariant subset `X ⊆ E`, combining periodic block averaging of `v₁(x, 0, θ)`
  (`shifted_slow_block_gronwall`) with Hurwitz quadratic Lyapunov decay (`shifted_fast_exp_bound`).
* `Papers.arxiv_2203_16808.shifted_trajectory_approx`: unconstrained Lemma B.2 (`X = Set.univ`).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2203_16808

open ODE
universe u

/-! ### 3. Main Fast-Time Boundary-Layer Approximation Theorems (Lemma B.2) -/

section MainLemmaB2

/-- **Fast-Time Boundary-Layer Trajectory Approximation on `X` (`arXiv:2203.16808v1`, Lemma B.2)**
(`\thlabel{lem:A}`): if `S` is GUAS for the second-order reduced averaged system on a closed
forward-invariant subset `X ⊆ E`, then there exist `λ > 0` and `γ > 0` (depending only on `A`)
such that on every bounded initial set `B_x × B_z`, time horizon `t_f > 0`, and tolerance `D > 0`,
for all sufficiently small `ε > 0`, unique trajectories `(x, z)` of the shifted fast-time system
exist on `[0, t_f / ε²]` and satisfy `‖x(τ) - x̃(t₀ + ε² τ)‖ < D` and
`‖z(τ)‖ < γ ‖z₀‖ exp(-λ τ) + D`. -/
theorem shifted_trajectory_approx_on {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X S : Set E} (hX : IsClosed X) (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, ∀ y : ℝ → F, x a ∈ X →
      (∀ t ∈ Icc a b,
        HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t ∧
        HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hX_inv_red : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, x a ∈ X →
      (∀ t ∈ Icc a b, HasDerivWithinAt x
        (Real.sqrt ω • reducedTildeF1 φ₀ f₁ (x t) (ω * t) +
          reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x t) (ω * t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) X S) :
    ∃ lam > (0 : ℝ), ∃ gam > (0 : ℝ),
      ∀ {B_x : Set E}, Bornology.IsBounded B_x →
      ∀ {B_z : Set F}, Bornology.IsBounded B_z →
      ∀ {t_f D : ℝ}, 0 < t_f → 0 < D →
        ∃ eps_star > (0 : ℝ),
          ∀ ε ∈ Ioc (0 : ℝ) eps_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ B_x, ∀ z₀ ∈ B_z,
            (∃ x z, IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
              (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x z) ∧
            (∀ x₁ x₂ z₁ z₂,
              IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
                (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x₁ z₁ →
              IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
                (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x₂ z₂ →
              EqOn x₁ x₂ (Icc 0 (t_f / ε ^ 2)) ∧ EqOn z₁ z₂ (Icc 0 (t_f / ε ^ 2))) ∧
            (∀ x z x_tilde,
              IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
                (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x z →
              IsReducedSolIn X φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹ (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
              ∀ τ ∈ Icc (0 : ℝ) (t_f / ε ^ 2),
                ‖x τ - x_tilde (t₀ + (ε ^ 2) * τ)‖ < D ∧
                ‖z τ‖ < gam * ‖z₀‖ * Real.exp (-lam * τ) + D) := by
  obtain ⟨_, _, _, _, hT, _, ⟨ω₀, hω₀, h3_cont, h3_lip, h3_bdd⟩, _, _, hA⟩ :=
    isRegularSingPert_iff.mp hreg
  obtain ⟨lam, hlam, gam, hgam, hfast_bound⟩ := shifted_fast_exp_bound hA
  refine ⟨lam, hlam, gam, by linarith, fun {B_x} hBx {B_z} hBz {t_f D} htf hD ↦ ?_⟩
  have hguas' : IsAutGUASOn
      (secondOrderAvgField T (reducedTildeF1 φ₀ f₁) (reducedTildeF2 φ₀ A T f₁ f₂ g₁)) X S := by
    rw [← reducedAvgField_eq_secondOrderAvgField]; exact hguas
  obtain ⟨ω₁, hω₁, N_x, hNx_comp, _, hosc_glob⟩ := secondOrderAvg_global_bounded_on hX hS_comp hT
    (hreg.contDiffParam_reducedTildeF1.of_le (by decide)) hreg.contDiffParam_reducedTildeF2
    hreg.reducedTildeF1_periodic hreg.reducedTildeF2_periodic hreg.reducedTildeF1_integral_zero
    hX_inv_red hguas' hBx
  obtain ⟨R_Bz_raw, hRBz⟩ := hBz.subset_closedBall (0 : F)
  let R_Bz : ℝ := max R_Bz_raw 0 + 1; have hRBz0 : 0 < R_Bz := by dsimp [R_Bz]; positivity
  let M_x : Set E := cthickening 1 N_x; have hMx : IsCompact M_x := hNx_comp.cthickening
  let R_z : ℝ := gam * R_Bz + 2; have hRz : 0 < R_z := by dsimp [R_z]; positivity
  let M_z : Set F := closedBall (0 : F) R_z; have hMz : IsCompact M_z := isCompact_closedBall _ _
  obtain ⟨eps_fast, heps_fast, α_z, hαz, hfast⟩ := hfast_bound hreg hMx hRz
  obtain ⟨eps_slow, heps_slow, C_gron, hCgron, hslow⟩ :=
    shifted_slow_block_gronwall (gam := gam) hreg hMx hRz hlam (by linarith) hαz.le htf
  let eps_star : ℝ := min 1 (min (Real.sqrt ω₀)⁻¹ (min ((1 / 2) * (Real.sqrt ω₁)⁻¹)
    (min eps_fast (min eps_slow (min (D / (2 * C_gron))
      (min (1 / (2 * C_gron)) (min (Real.sqrt (1 / α_z)) (Real.sqrt (D / (2 * α_z))))))))))
  refine ⟨eps_star, by dsimp [eps_star]; positivity, fun ε hε t₀ x₀ hx₀ z₀ hz₀ ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε_all := hε.2; simp only [eps_star, le_min_iff] at hε_all
  obtain ⟨hε_le1, hε_ω0, hε_ω1, hε_fast, hε_slow, hε_DC, hε_1C, hε_1α, hε_Dα⟩ := hε_all
  have hCε_D : C_gron * ε ≤ D / 2 := by
    have h1 := (le_div_iff₀' (by positivity : 0 < 2 * C_gron)).mp hε_DC; linarith
  have hCε_1 : C_gron * ε ≤ 1 / 2 := by
    have h1 := (le_div_iff₀' (by positivity : 0 < 2 * C_gron)).mp hε_1C; linarith
  have hαε_1 : α_z * ε ^ 2 ≤ 1 := (le_div_iff₀' hαz).mp
    ((sq_le_sq.mpr (by rwa [abs_of_pos hε0, abs_of_nonneg (Real.sqrt_nonneg _)])).trans_eq
      (Real.sq_sqrt (by positivity)))
  have hαε_D : α_z * ε ^ 2 ≤ D / 2 := by
    have h2 := (le_div_iff₀' (by positivity : 0 < 2 * α_z)).mp
      ((sq_le_sq.mpr (by rwa [abs_of_pos hε0, abs_of_nonneg (Real.sqrt_nonneg _)])).trans_eq
        (Real.sq_sqrt (by positivity))); linarith
  have hω_gt1 : ω₁ < (ε ^ 2)⁻¹ := by
    have hlt : ε < (Real.sqrt ω₁)⁻¹ := by
      have hpos : 0 < (Real.sqrt ω₁)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hω₁); linarith
    have h2 : Real.sqrt ω₁ < ε⁻¹ := (lt_inv_comm₀ hε0 (Real.sqrt_pos.mpr hω₁)).mp hlt
    calc ω₁ = (Real.sqrt ω₁) ^ 2 := (Real.sq_sqrt hω₁.le).symm
      _ < (ε⁻¹) ^ 2 := sq_lt_sq.mpr (by
          rwa [abs_of_pos (Real.sqrt_pos.mpr hω₁), abs_of_pos (inv_pos.mpr hε0)])
      _ = (ε ^ 2)⁻¹ := inv_pow ε 2
  have hω_ge_0 : ω₀ ≤ (ε ^ 2)⁻¹ := by
    have h2 : Real.sqrt ω₀ ≤ ε⁻¹ := (le_inv_comm₀ hε0 (Real.sqrt_pos.mpr hω₀)).mp hε_ω0
    calc ω₀ = (Real.sqrt ω₀) ^ 2 := (Real.sq_sqrt hω₀.le).symm
      _ ≤ (ε⁻¹) ^ 2 := sq_le_sq.mpr (by
          rwa [abs_of_pos (Real.sqrt_pos.mpr hω₀), abs_of_pos (inv_pos.mpr hε0)])
      _ = (ε ^ 2)⁻¹ := inv_pow ε 2
  have hz0_norm : ‖z₀‖ ≤ R_Bz := by
    have h1 := mem_closedBall.mp (hRBz hz₀); rw [dist_zero_right] at h1
    exact h1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨⟨x_red, hx_red⟩, _, hx_red_Nx⟩ := hosc_glob (ε ^ 2)⁻¹ hω_gt1 t₀ x₀ hx₀
  let τ_max : ℝ := t_f / ε ^ 2; have hτ_max : 0 ≤ τ_max := by dsimp [τ_max]; positivity
  let P : ℝ → E → F → Prop := fun τ u v ↦
    0 ≤ τ ∧ ‖u - x_red (t₀ + (ε ^ 2) * τ)‖ ≤ 1 / 2 ∧ ‖v‖ ≤ gam * R_Bz + 1
  have hP0 : P 0 x₀ z₀ := ⟨le_rfl, by simp [hx_red.1], by nlinarith⟩
  have hP_mem : ∀ τ u v, P τ u v →
      (∀ u' : E, ‖u' - u‖ ≤ 1 / 2 → u' ∈ M_x) ∧ (∀ v' : F, ‖v' - v‖ ≤ 1 → v' ∈ M_z) := by
    intro τ u v ⟨hτ0, h1, h2⟩
    refine ⟨fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
    · have hred_mem : x_red (t₀ + (ε ^ 2) * τ) ∈ N_x := hx_red_Nx x_red hx_red
        (t₀ + (ε ^ 2) * τ) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hτ0))
      have hd : dist u' (x_red (t₀ + (ε ^ 2) * τ)) ≤ 1 := by
        rw [dist_eq_norm, show u' - x_red (t₀ + (ε ^ 2) * τ) =
          (u' - u) + (u - x_red (t₀ + (ε ^ 2) * τ)) by abel]
        exact (norm_add_le _ _).trans (by linarith)
      exact mem_cthickening_iff.mpr ((infEDist_le_edist_of_mem hred_mem).trans
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd))
    · rw [mem_closedBall, dist_zero_right]
      calc ‖v'‖ = ‖(v' - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖v' - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ R_z := by dsimp [R_z]; linarith
  have hz_bound_of_mem : ∀ {τ₁ : ℝ} {x : ℝ → E} {z : ℝ → F}, 0 ≤ τ₁ →
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ x z →
      (∀ τ ∈ Icc (0 : ℝ) τ₁, x τ ∈ M_x ∧ z τ ∈ M_z) →
      ∀ τ ∈ Icc (0 : ℝ) τ₁, ‖z τ‖ ≤ gam * R_z * Real.exp (-lam * τ) + α_z * ε ^ 2 ∧
        ‖z τ‖ ≤ gam * R_Bz + 1 := fun {τ₁ x z} hτ₁ hsol hmem τ hτ ↦ by
    have hf := hfast ε ⟨hε0, hε_fast⟩ t₀ τ₁ hτ₁ hsol hmem τ hτ
    have hexp_le1 : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    refine ⟨hf.trans (by gcongr; linarith [show R_Bz ≤ R_z by dsimp [R_z]; nlinarith]),
      (hf.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hz0_norm (by linarith))
        hexp_le1 (Real.exp_pos _).le (by positivity)) hαε_1)).trans_eq (by ring)⟩
  have hred_icc : IsReducedSolIn X φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹ (Icc t₀ (t₀ + t_f)) t₀ x₀ x_red :=
    ⟨hx_red.1, fun t ht ↦ hx_red.2 t ht.1 |>.imp id fun hd ↦ hd.mono Icc_subset_Ici_self⟩
  have hP_step : ∀ τ₁ ∈ Icc (0 : ℝ) τ_max, ∀ x z,
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ x z →
      (∀ τ ∈ Icc (0 : ℝ) τ₁, x τ ∈ M_x ∧ z τ ∈ M_z) →
      ∀ τ ∈ Icc (0 : ℝ) τ₁, P τ (x τ) (z τ) := fun τ₁ hτ₁ x z hsol hmem τ hτ ↦ by
    have hsl := hslow ε ⟨hε0, hε_slow⟩ t₀ τ₁ hτ₁.1 hτ₁.2 hsol hred_icc hmem
      (fun t ht ↦ mem_cthickening_iff.mpr
        ((infEDist_le_edist_of_mem (hx_red_Nx x_red hx_red t ht.1)).trans (by simp)))
      (fun s hs ↦ (hz_bound_of_mem hτ₁.1 hsol hmem s hs).1) τ hτ
    exact ⟨hτ.1, hsl.trans hCε_1, (hz_bound_of_mem hτ₁.1 hsol hmem τ hτ).2⟩
  obtain ⟨x_ex, z_ex, hsol_ex, hP_ex⟩ := exists_isShiftedSingPertSolIn_Icc_of_stepInvariant
    hreg hω₀ h3_cont h3_lip h3_bdd hX_inv hMx hMz (by norm_num) zero_lt_one
    ⟨hε0, le_min hε_le1 hε_ω0⟩ hτ_max hx₀.1 P hP0 hP_mem hP_step
  have huniq : ∀ x₁ x₂ z₁ z₂,
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ_max) x₀ z₀ x₁ z₁ →
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ_max) x₀ z₀ x₂ z₂ →
      EqOn x₁ x₂ (Icc 0 τ_max) ∧ EqOn z₁ z₂ (Icc 0 τ_max) := fun _ _ _ _ h1 h2 ↦
    isShiftedSingPertSolIn_Icc_eqOn hreg hω₀ h3_lip h3_bdd hε0 hω_ge_0 hτ_max h1 h2
  refine ⟨⟨x_ex, z_ex, hsol_ex⟩, huniq, fun x z x_tilde hsol hred τ hτ ↦ ?_⟩
  obtain ⟨hx_eq, hz_eq⟩ := huniq x x_ex z z_ex hsol hsol_ex
  have hmem_ex : ∀ s ∈ Icc (0 : ℝ) τ_max, x s ∈ M_x ∧ z s ∈ M_z := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hP_mem s (x_ex s) (z_ex s) (hP_ex s hs)
    rw [hx_eq hs, hz_eq hs]; exact ⟨h1 (x_ex s) (by norm_num), h2 (z_ex s) (by norm_num)⟩
  have hred_eq : EqOn x_tilde x_red (Icc t₀ (t₀ + t_f)) :=
    IsSecondOrderOscSolIn.eqOn_Icc hT (hreg.contDiffParam_reducedTildeF1.of_le (by decide))
      hreg.contDiffParam_reducedTildeF2 hreg.reducedTildeF1_periodic hreg.reducedTildeF2_periodic
      hred hred_icc
  have ht_mem : t₀ + (ε ^ 2) * τ ∈ Icc t₀ (t₀ + t_f) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hτ.1), by
      have h1 : (ε ^ 2) * τ ≤ t_f := (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg ε)).trans_eq
        (mul_div_cancel₀ _ (pow_ne_zero 2 hε0.ne'))
      linarith⟩
  have hsl := hslow ε ⟨hε0, hε_slow⟩ t₀ τ_max hτ_max le_rfl hsol hred_icc hmem_ex
    (fun t ht ↦ mem_cthickening_iff.mpr
      ((infEDist_le_edist_of_mem (hx_red_Nx x_red hx_red t ht.1)).trans (by simp)))
    (fun s hs ↦ (hz_bound_of_mem hτ_max hsol hmem_ex s hs).1) τ hτ
  have hf := hfast ε ⟨hε0, hε_fast⟩ t₀ τ_max hτ_max hsol hmem_ex τ hτ
  rw [hred_eq ht_mem]
  exact ⟨(hsl.trans hCε_D).trans_lt (half_lt_self hD),
    hf.trans_lt (add_lt_add_of_le_of_lt le_rfl (hαε_D.trans_lt (half_lt_self hD)))⟩

/-- **Fast-Time Boundary-Layer Trajectory Approximation on `E` (`arXiv:2203.16808v1`, Lemma B.2)**
(`X = Set.univ` specialization of `Papers.arxiv_2203_16808.shifted_trajectory_approx_on`). -/
theorem shifted_trajectory_approx {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set E} (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ} (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) univ S) :
    ∃ lam > (0 : ℝ), ∃ gam > (0 : ℝ),
      ∀ {B_x : Set E}, Bornology.IsBounded B_x → ∀ {B_z : Set F}, Bornology.IsBounded B_z →
      ∀ {t_f D : ℝ}, 0 < t_f → 0 < D → ∃ eps_star > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) eps_star, ∀ t₀ : ℝ, ∀ x₀ ∈ B_x, ∀ z₀ ∈ B_z,
          (∃ x z, IsShiftedSingPertSolOn φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
            (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x z) ∧
          (∀ x₁ x₂ z₁ z₂,
            IsShiftedSingPertSolOn φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x₁ z₁ →
            IsShiftedSingPertSolOn φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x₂ z₂ →
            EqOn x₁ x₂ (Icc 0 (t_f / ε ^ 2)) ∧ EqOn z₁ z₂ (Icc 0 (t_f / ε ^ 2))) ∧
          (∀ x z x_tilde,
            IsShiftedSingPertSolOn φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 (t_f / ε ^ 2)) x₀ z₀ x z →
            IsReducedSolOn φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹ (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
            ∀ τ ∈ Icc (0 : ℝ) (t_f / ε ^ 2),
              ‖x τ - x_tilde (t₀ + (ε ^ 2) * τ)‖ < D ∧
              ‖z τ‖ < gam * ‖z₀‖ * Real.exp (-lam * τ) + D) := by
  obtain ⟨lam, hlam, gam, hgam, hprop⟩ := shifted_trajectory_approx_on isClosed_univ hS_comp hreg
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) hguas
  refine ⟨lam, hlam, gam, hgam, ?_⟩
  intro _ hBx _ hBz _ _ htf hD
  obtain ⟨eps_star, heps, h⟩ := hprop hBx hBz htf hD
  exact ⟨eps_star, heps, fun ε hε t₀ x₀ hx₀ z₀ hz₀ ↦ h ε hε t₀ x₀ ⟨mem_univ x₀, hx₀⟩ z₀ hz₀⟩
end MainLemmaB2
end Papers.arxiv_2203_16808
