module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_12098.OneDimRecurrence
public import «Papers».arxiv_2211_12098.TwoDimProfiles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Fracture 2D Mode-`k` Reflection Factor and OSM Recurrence

Regularized mode frequency symbols `f_1(k), f_2(k)`, the two-fracture 2D mode-`k` reflection
factor `\rho(k, s_1^-, s_1^+)`, the two-step scalar OSM error recurrence for `k > 0` and `k = 0`,
and unconditional positive-mode non-vacuity witnesses for Section 3 of Stefano Berrone and Tommaso
Vanzan, *Weak scalability of domain decomposition methods for discrete fracture networks*
(`arXiv:2211.12098`, `Vanzan_mini06.tex`, lines 355–366).

## Main declarations

- **Regularized mode symbols**: `modeFreqFactor1`, `modeFreqFactor2` (with `_def`, `_of_ne_zero`,
  `_zero`, `continuous_*`, and `*_pos` API lemmas).
- **Two-fracture reflection factor and recurrence**: `twoFractureRho2D`, `twoFractureRho2D_def`,
  `twoFractureRho2D_zero`, `twoFracture2D_osm_recurrence`, `twoFracture2D_osm_recurrence_zero`.
- **Unconditional positive-mode witnesses**: `exists_nontrivial_twoFracture2D_osm_recurrence`,
  `exists_nontrivial_is2DOSMStep_pos_mode`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Topology

/-! ### 1. Regularized Mode Symbols -/

private def modeFreqFactor (L γ ν k : ℝ) : ℝ :=
  ν * (Real.mulCoth (k * Real.pi / L * γ) / γ +
    Real.mulCoth (k * Real.pi / L * (L - γ)) / (L - γ))

private lemma modeFreqFactor_of_ne_zero {L γ ν k : ℝ}
    (hL : L ≠ 0) (hγ : γ ≠ 0) (hLγ : L - γ ≠ 0) (hk : k ≠ 0) :
    modeFreqFactor L γ ν k = ν * (k * Real.pi / L) *
      (Real.coth (k * Real.pi / L * γ) + Real.coth (k * Real.pi / L * (L - γ))) := by
  have hω := div_ne_zero (mul_ne_zero hk Real.pi_ne_zero) hL
  unfold modeFreqFactor
  rw [Real.mulCoth_of_ne_zero (mul_ne_zero hω hγ),
    Real.mulCoth_of_ne_zero (mul_ne_zero hω hLγ)]; field_simp [hγ, hLγ]

private lemma modeFreqFactor_zero {L γ ν : ℝ} (hγ : γ ≠ 0) (hLγ : L - γ ≠ 0) :
    modeFreqFactor L γ ν 0 = ν * L / (γ * (L - γ)) := by
  unfold modeFreqFactor; simp only [zero_mul, zero_div, Real.mulCoth_zero]; field_simp; ring

/-- Regularized mode-`k` trace symbol `f_1(k)` on interface `γ₁` with diffusion `ν₂`. -/
def modeFreqFactor1 (L γ₁ ν₂ k : ℝ) : ℝ :=
  ν₂ * (Real.mulCoth (k * Real.pi / L * γ₁) / γ₁ +
    Real.mulCoth (k * Real.pi / L * (L - γ₁)) / (L - γ₁))

theorem modeFreqFactor1_def (L γ₁ ν₂ k : ℝ) :
    modeFreqFactor1 L γ₁ ν₂ k = ν₂ * (Real.mulCoth (k * Real.pi / L * γ₁) / γ₁ +
      Real.mulCoth (k * Real.pi / L * (L - γ₁)) / (L - γ₁)) := by unfold modeFreqFactor1; rfl

/-- Regularized mode-`k` trace symbol `f_2(k)` on interface `γ₂` with diffusion `ν₁`. -/
def modeFreqFactor2 (L γ₂ ν₁ k : ℝ) : ℝ :=
  ν₁ * (Real.mulCoth (k * Real.pi / L * γ₂) / γ₂ +
    Real.mulCoth (k * Real.pi / L * (L - γ₂)) / (L - γ₂))

theorem modeFreqFactor2_def (L γ₂ ν₁ k : ℝ) :
    modeFreqFactor2 L γ₂ ν₁ k = ν₁ * (Real.mulCoth (k * Real.pi / L * γ₂) / γ₂ +
      Real.mulCoth (k * Real.pi / L * (L - γ₂)) / (L - γ₂)) := by unfold modeFreqFactor2; rfl

/-- Classical hyperbolic-cotangent formula for `modeFreqFactor1` when `k ≠ 0`. -/
theorem modeFreqFactor1_of_ne_zero {L γ₁ ν₂ k : ℝ}
    (hL : L ≠ 0) (hγ₁ : γ₁ ≠ 0) (hL1 : L - γ₁ ≠ 0) (hk : k ≠ 0) :
    modeFreqFactor1 L γ₁ ν₂ k = ν₂ * (k * Real.pi / L) *
      (Real.coth (k * Real.pi / L * γ₁) + Real.coth (k * Real.pi / L * (L - γ₁))) :=
  (modeFreqFactor1_def L γ₁ ν₂ k).trans (modeFreqFactor_of_ne_zero hL hγ₁ hL1 hk)

/-- Value `modeFreqFactor1 L γ₁ ν₂ 0 = ν₂ * L / (γ₁ * (L - γ₁))` at `k = 0`. -/
@[simp]
theorem modeFreqFactor1_zero {L γ₁ ν₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hL1 : L - γ₁ ≠ 0) :
    modeFreqFactor1 L γ₁ ν₂ 0 = ν₂ * L / (γ₁ * (L - γ₁)) :=
  (modeFreqFactor1_def L γ₁ ν₂ 0).trans (modeFreqFactor_zero hγ₁ hL1)

/-- Continuity of `modeFreqFactor1 L γ₁ ν₂` for all `k : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_modeFreqFactor1 (L γ₁ ν₂ : ℝ) : Continuous (modeFreqFactor1 L γ₁ ν₂) := by
  rw [show modeFreqFactor1 L γ₁ ν₂ = modeFreqFactor L γ₁ ν₂ from
    funext (modeFreqFactor1_def L γ₁ ν₂)]; unfold modeFreqFactor; fun_prop

/-- Positivity of `modeFreqFactor1` for `0 < γ₁ < L` and `0 < ν₂`. -/
theorem modeFreqFactor1_pos {L γ₁ ν₂ : ℝ} (hγ₁ : 0 < γ₁) (hL1 : 0 < L - γ₁) (hν₂ : 0 < ν₂)
    (k : ℝ) : 0 < modeFreqFactor1 L γ₁ ν₂ k := by
  rw [modeFreqFactor1_def]; have h1 := Real.mulCoth_pos (k * Real.pi / L * γ₁)
  have h2 := Real.mulCoth_pos (k * Real.pi / L * (L - γ₁)); positivity

/-- Classical hyperbolic-cotangent formula for `modeFreqFactor2` when `k ≠ 0`. -/
theorem modeFreqFactor2_of_ne_zero {L γ₂ ν₁ k : ℝ}
    (hL : L ≠ 0) (hγ₂ : γ₂ ≠ 0) (hL2 : L - γ₂ ≠ 0) (hk : k ≠ 0) :
    modeFreqFactor2 L γ₂ ν₁ k = ν₁ * (k * Real.pi / L) *
      (Real.coth (k * Real.pi / L * γ₂) + Real.coth (k * Real.pi / L * (L - γ₂))) :=
  (modeFreqFactor2_def L γ₂ ν₁ k).trans (modeFreqFactor_of_ne_zero hL hγ₂ hL2 hk)

/-- Value `modeFreqFactor2 L γ₂ ν₁ 0 = ν₁ * L / (γ₂ * (L - γ₂))` at `k = 0`. -/
@[simp]
theorem modeFreqFactor2_zero {L γ₂ ν₁ : ℝ} (hγ₂ : γ₂ ≠ 0) (hL2 : L - γ₂ ≠ 0) :
    modeFreqFactor2 L γ₂ ν₁ 0 = ν₁ * L / (γ₂ * (L - γ₂)) :=
  (modeFreqFactor2_def L γ₂ ν₁ 0).trans (modeFreqFactor_zero hγ₂ hL2)

/-- Continuity of `modeFreqFactor2 L γ₂ ν₁` for all `k : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_modeFreqFactor2 (L γ₂ ν₁ : ℝ) : Continuous (modeFreqFactor2 L γ₂ ν₁) := by
  rw [show modeFreqFactor2 L γ₂ ν₁ = modeFreqFactor L γ₂ ν₁ from
    funext (modeFreqFactor2_def L γ₂ ν₁)]; unfold modeFreqFactor; fun_prop

/-- Positivity of `modeFreqFactor2` for `0 < γ₂ < L` and `0 < ν₁`. -/
theorem modeFreqFactor2_pos {L γ₂ ν₁ : ℝ} (hγ₂ : 0 < γ₂) (hL2 : 0 < L - γ₂) (hν₁ : 0 < ν₁)
    (k : ℝ) : 0 < modeFreqFactor2 L γ₂ ν₁ k := by
  rw [modeFreqFactor2_def]; have h1 := Real.mulCoth_pos (k * Real.pi / L * γ₂)
  have h2 := Real.mulCoth_pos (k * Real.pi / L * (L - γ₂)); positivity

/-! ### 2. Two-Fracture Reflection Factor and OSM Error Recurrence -/

/-- Two-fracture mode-`k` OSM reflection factor `\rho(k, s_1^-, s_1^+)`. -/
def twoFractureRho2D (L γ₁ γ₂ ν₁ ν₂ k sMinus sPlus : ℝ) : ℝ :=
  ((modeFreqFactor1 L γ₁ ν₂ k - sMinus) / (modeFreqFactor2 L γ₂ ν₁ k + sMinus)) *
    ((modeFreqFactor2 L γ₂ ν₁ k - sPlus) / (modeFreqFactor1 L γ₁ ν₂ k + sPlus))

theorem twoFractureRho2D_def (L γ₁ γ₂ ν₁ ν₂ k sMinus sPlus : ℝ) :
    twoFractureRho2D L γ₁ γ₂ ν₁ ν₂ k sMinus sPlus =
      ((modeFreqFactor1 L γ₁ ν₂ k - sMinus) / (modeFreqFactor2 L γ₂ ν₁ k + sMinus)) *
        ((modeFreqFactor2 L γ₂ ν₁ k - sPlus) / (modeFreqFactor1 L γ₁ ν₂ k + sPlus)) := by
  unfold twoFractureRho2D; rfl

/-- At `k = 0`, `twoFractureRho2D` agrees with `twoFractureRho1D`. -/
@[simp]
theorem twoFractureRho2D_zero {L γ₁ γ₂ ν₁ ν₂ sMinus sPlus : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hL1 : L - γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hL2 : L - γ₂ ≠ 0) :
    twoFractureRho2D L γ₁ γ₂ ν₁ ν₂ 0 sMinus sPlus =
      twoFractureRho1D L γ₁ γ₂ ν₁ ν₂ sMinus sPlus := by
  rw [twoFractureRho2D_def, twoFractureRho1D_def,
    modeFreqFactor1_zero hγ₁ hL1, modeFreqFactor2_zero hγ₂ hL2, div_mul_div_comm]

/-- Two-step scalar mode-`k` error recurrence for two Dirichlet fractures (`0 < k`). -/
theorem twoFracture2D_osm_recurrence {L γ₁ γ₂ k : ℝ} {ν : Fin 2 → ℝ}
    {e0 e1 e2 : Fin 2 → ℝ → ℝ} {sMinus sPlus : Fin 1 → ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hk : 0 < k)
    (hν0 : 0 < ν 0) (hν1 : 0 < ν 1) (hsM : 0 < sMinus 0) (hsP : 0 < sPlus 0)
    (he0 : ∀ j : Fin 2,
      SolvesModeFracture1D .dirichlet 2 L γ₁ γ₂ (ν j) (modeWaveNumber L k) (e0 j) j)
    (hstep1 : Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ ν (modeWaveNumber L k) e0 e1 sMinus sPlus)
    (hstep2 : Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ ν (modeWaveNumber L k) e1 e2 sMinus sPlus) :
    e2 0 γ₂ = twoFractureRho2D L γ₁ γ₂ (ν 0) (ν 1) k (sMinus 0) (sPlus 0) * e0 0 γ₂ ∧
      e2 1 γ₁ = twoFractureRho2D L γ₁ γ₂ (ν 0) (ν 1) k (sMinus 0) (sPlus 0) * e0 1 γ₁ := by
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' hk.ne'
  rw [is2DModeOSMStep_def] at hstep1 hstep2
  rcases hstep1 with ⟨_, _, hsol1, h1L, h1R⟩; rcases hstep2 with ⟨_, _, hsol2, h2L, h2R⟩
  rcases h1L 0 with ⟨_, _, _, _, hd10, hd01, hr10⟩; rcases h1R 0 with ⟨_, _, _, _, hd11, hd00, hr11⟩
  rcases h2L 0 with ⟨_, _, _, _, hd20, hd11', hr20⟩; rcases h2R 0 with ⟨_, _, _, _, hd21, hd10',
    hr21⟩
  have j00 := sinh_dirichlet_jump_γ₂ hgeom hν0.ne' hω (he0 0) (by decide) hd00
  have j01 := sinh_dirichlet_jump_γ₁ hgeom hν1.ne' hω (he0 1) (by decide) hd01
  have j10 := sinh_dirichlet_jump_γ₂ hgeom hν0.ne' hω (hsol1 0) (by decide) hd10
  have j10' := sinh_dirichlet_jump_γ₂ hgeom hν0.ne' hω (hsol1 0) (by decide) hd10'
  have j11 := sinh_dirichlet_jump_γ₁ hgeom hν1.ne' hω (hsol1 1) (by decide) hd11
  have j11' := sinh_dirichlet_jump_γ₁ hgeom hν1.ne' hω (hsol1 1) (by decide) hd11'
  have j20 := sinh_dirichlet_jump_γ₂ hgeom hν0.ne' hω (hsol2 0) (by decide) hd20
  have j21 := sinh_dirichlet_jump_γ₁ hgeom hν1.ne' hω (hsol2 1) (by decide) hd21
  have h0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte] at j00 j01 j10 j10' j11 j11' j20 j21
  simp only [h0, h1, j10, j10', j01, j11, j11', j00, j20, j21] at hr10 hr11 hr20 hr21
  have hf1_eq : ν 1 * (modeWaveNumber L k *
      (Real.coth (modeWaveNumber L k * γ₁) + Real.coth (modeWaveNumber L k * (L - γ₁)))) =
      modeFreqFactor1 L γ₁ (ν 1) k := by
    rw [modeFreqFactor1_of_ne_zero hgeom.L_pos.ne' hgeom.γ₁_pos.ne' hgeom.L_sub_γ₁_pos.ne' hk.ne',
      modeWaveNumber_def]; ring
  have hf2_eq : ν 0 * (modeWaveNumber L k *
      (Real.coth (modeWaveNumber L k * γ₂) + Real.coth (modeWaveNumber L k * (L - γ₂)))) =
      modeFreqFactor2 L γ₂ (ν 0) k := by
    rw [modeFreqFactor2_of_ne_zero hgeom.L_pos.ne' hgeom.γ₂_pos.ne' hgeom.L_sub_γ₂_pos.ne' hk.ne',
      modeWaveNumber_def]; ring
  set f₁ := modeFreqFactor1 L γ₁ (ν 1) k; set f₂ := modeFreqFactor2 L γ₂ (ν 0) k
  have hf1_pos := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν1 k
  have hf2_pos := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν0 k
  have hhr10 : (f₂ + sMinus 0) * e1 0 γ₂ = (sMinus 0 - f₁) * e0 1 γ₁ := by
    linear_combination hr10 - e1 0 γ₂ * hf2_eq - e0 1 γ₁ * hf1_eq
  have hhr11 : (f₁ + sPlus 0) * e1 1 γ₁ = (sPlus 0 - f₂) * e0 0 γ₂ := by
    linear_combination hr11 - e1 1 γ₁ * hf1_eq - e0 0 γ₂ * hf2_eq
  have hhr20 : (f₂ + sMinus 0) * e2 0 γ₂ = (sMinus 0 - f₁) * e1 1 γ₁ := by
    linear_combination hr20 - e2 0 γ₂ * hf2_eq - e1 1 γ₁ * hf1_eq
  have hhr21 : (f₁ + sPlus 0) * e2 1 γ₁ = (sPlus 0 - f₂) * e1 0 γ₂ := by
    linear_combination hr21 - e2 1 γ₁ * hf1_eq - e1 0 γ₂ * hf2_eq
  have hd : (f₂ + sMinus 0) * (f₁ + sPlus 0) ≠ 0 := by positivity
  rw [twoFractureRho2D_def]
  change _ = ((f₁ - sMinus 0) / (f₂ + sMinus 0)) * ((f₂ - sPlus 0) / (f₁ + sPlus 0)) * _ ∧ _
  constructor
  · have hmul : (f₂ + sMinus 0) * (f₁ + sPlus 0) * e2 0 γ₂ =
        (f₁ - sMinus 0) * (f₂ - sPlus 0) * e0 0 γ₂ := by
      linear_combination (f₁ + sPlus 0) * hhr20 + (sMinus 0 - f₁) * hhr11
    rw [div_mul_div_comm, eq_comm, div_mul_eq_mul_div, div_eq_iff hd]; linarith
  · have hmul : (f₂ + sMinus 0) * (f₁ + sPlus 0) * e2 1 γ₁ =
        (f₁ - sMinus 0) * (f₂ - sPlus 0) * e0 1 γ₁ := by
      linear_combination (f₂ + sMinus 0) * hhr21 + (sPlus 0 - f₂) * hhr10
    rw [div_mul_div_comm, eq_comm, div_mul_eq_mul_div, div_eq_iff hd]; linarith

/-- At `k = 0`, the two-fracture 2D mode-`0` error recurrence reduces to `twoFractureRho2D ... 0`
(which equals `twoFractureRho1D`). -/
theorem twoFracture2D_osm_recurrence_zero {L γ₁ γ₂ : ℝ} {ν : Fin 2 → ℝ}
    {e0 e1 e2 : Fin 2 → ℝ → ℝ} {sMinus sPlus : Fin 1 → ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hν0 : 0 < ν 0) (hν1 : 0 < ν 1) (hsM : 0 < sMinus 0) (hsP : 0 < sPlus 0)
    (he0 : ∀ j : Fin 2,
      SolvesModeFracture1D .dirichlet 2 L γ₁ γ₂ (ν j) (modeWaveNumber L 0) (e0 j) j)
    (hstep1 : Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ ν (modeWaveNumber L 0) e0 e1 sMinus sPlus)
    (hstep2 : Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ ν (modeWaveNumber L 0) e1 e2 sMinus sPlus) :
    e2 0 γ₂ = twoFractureRho2D L γ₁ γ₂ (ν 0) (ν 1) 0 (sMinus 0) (sPlus 0) * e0 0 γ₂ ∧
      e2 1 γ₁ = twoFractureRho2D L γ₁ γ₂ (ν 0) (ν 1) 0 (sMinus 0) (sPlus 0) * e0 1 γ₁ := by
  simp only [modeWaveNumber_zero, solvesModeFracture1D_zero_iff,
    is2DModeOSMStep_zero_iff] at he0 hstep1 hstep2
  rw [twoFractureRho2D_zero hgeom.γ₁_pos.ne' hgeom.L_sub_γ₁_pos.ne'
    hgeom.γ₂_pos.ne' hgeom.L_sub_γ₂_pos.ne']
  exact twoFracture_osm_recurrence hgeom hν0 hν1 hsM hsP he0 hstep1 hstep2

/-! ### 3. Unconditional Positive-Mode Witnesses -/

private lemma twoFracture2D_step_construct {L γ₁ γ₂ : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    {ePrev : Fin 2 → ℝ → ℝ}
    (hePrev : ∀ j : Fin 2,
      SolvesModeFracture1D .dirichlet 2 L γ₁ γ₂ 1 (modeWaveNumber L 1) (ePrev j) j) :
    ∃ eNext : Fin 2 → ℝ → ℝ,
      Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ (fun _ ↦ 1) (modeWaveNumber L 1)
        ePrev eNext (fun _ ↦ 1) (fun _ ↦ 1) ∧
      eNext 0 γ₂ = (1 - modeFreqFactor1 L γ₁ 1 1) / (modeFreqFactor2 L γ₂ 1 1 +
        1) * ePrev 1 γ₁ := by
  set ω := modeWaveNumber L 1
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' one_ne_zero
  have hf1_pos := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos zero_lt_one 1
  have hf2_pos := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos zero_lt_one 1
  set f₁ := modeFreqFactor1 L γ₁ 1 1; set f₂ := modeFreqFactor2 L γ₂ 1 1
  have hf1_eq : ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))) = f₁ := by
    dsimp [f₁, ω]; rw [modeFreqFactor1_of_ne_zero hgeom.L_pos.ne' hgeom.γ₁_pos.ne'
      hgeom.L_sub_γ₁_pos.ne' one_ne_zero, modeWaveNumber_def]; ring
  have hf2_eq : ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))) = f₂ := by
    dsimp [f₂, ω]; rw [modeFreqFactor2_of_ne_zero hgeom.L_pos.ne' hgeom.γ₂_pos.ne'
      hgeom.L_sub_γ₂_pos.ne' one_ne_zero, modeWaveNumber_def]; ring
  let v0 := (1 - f₁) / (f₂ + 1) * ePrev 1 γ₁; let v1 := (1 - f₂) / (f₁ + 1) * ePrev 0 γ₂
  let eNext : Fin 2 → ℝ → ℝ := fun j ↦
    if j.val = 0 then sinhFirstDirichlet L γ₂ ω v0 else sinhLastDirichlet L γ₁ ω v1
  have heNextSol : ∀ j : Fin 2, SolvesModeFracture1D .dirichlet 2 L γ₁ γ₂ 1 ω (eNext j) j := by
    intro j; rcases j with ⟨_ | _ | k, hk⟩
    · simpa [eNext] using solvesModeFracture1D_sinhFirstDirichlet (by norm_num) hgeom hω rfl
    · simpa [eNext] using solvesModeFracture1D_sinhLastDirichlet (by norm_num) hgeom hω rfl
    · omega
  have hev0 : eNext 0 γ₂ = v0 := by
    have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hω hgeom.γ₂_pos.ne')
    simp only [eNext, Fin.val_zero, ↓reduceIte, sinhFirstDirichlet_def, le_refl]
    exact mul_div_cancel_right₀ v0 hsh
  have hev1 : eNext 1 γ₁ = v1 := by
    have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hω hgeom.γ₁_pos.ne')
    simp only [eNext, Fin.val_one, one_ne_zero, ↓reduceIte, sinhLastDirichlet_def, le_refl]
    exact mul_div_cancel_right₀ v1 hsh
  refine ⟨eNext, (is2DModeOSMStep_def _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hgeom, by norm_num, heNextSol, fun m ↦ ?_, fun m ↦ ?_⟩, hev0⟩
  · have hm : m = 0 := Fin.ext (by omega); subst hm
    have hdN := hasOneSidedDerivAt_sinhFirstDirichlet hgeom.γ₂_pos hgeom.γ₂_lt_L hω
      (L := L) (e := v0)
    have hdN0 : HasOneSidedDerivAt (eNext 0) γ₂
        (ω * Real.coth (ω * γ₂) * v0) (-ω * Real.coth (ω * (L - γ₂)) * v0) := by
      simpa [eNext] using hdN
    obtain ⟨dLsP, dRsP, hdsP⟩ : ∃ dL dR, HasOneSidedDerivAt (ePrev 1) γ₁ dL dR := by
      have hs := hePrev 1; rw [solvesModeFracture1D_def] at hs; exact hs.2.2.2.1
    have hjN := derivJump_sinhFirstDirichlet hgeom.γ₂_pos hgeom.γ₂_lt_L hω hdN
    have hjP := sinh_dirichlet_jump_γ₁ hgeom one_ne_zero hω (hePrev 1) (by decide) hdsP
    simp only [Fin.val_one, Nat.reduceAdd, ↓reduceIte] at hjP
    refine ⟨_, _, dLsP, dRsP, hdN0, hdsP, ?_⟩
    have h0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
    rw [h0, h1, hjN, hjP, hev0]
    calc 1 * (ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))) * v0) + 1 * v0
        = (f₂ + 1) * v0 := by rw [hf2_eq]; ring
      _ = -(1 * (f₁ * ePrev 1 γ₁)) + 1 * ePrev 1 γ₁ := by
          dsimp [v0]; field_simp [(by positivity : f₂ + 1 ≠ 0)]; ring
      _ = -(1 * (ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))) * ePrev 1 γ₁)) +
            1 * ePrev 1 γ₁ := by rw [hf1_eq]
  · have hm : m = 0 := Fin.ext (by omega); subst hm
    have hγ₁L : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
    have hdN := hasOneSidedDerivAt_sinhLastDirichlet hgeom.γ₁_pos hγ₁L hω (L := L) (e := v1)
    have hdN1 : HasOneSidedDerivAt (eNext 1) γ₁
        (ω * Real.coth (ω * γ₁) * v1) (-ω * Real.coth (ω * (L - γ₁)) * v1) := by
      simpa [eNext] using hdN
    obtain ⟨dLmP, dRmP, hdmP⟩ : ∃ dL dR, HasOneSidedDerivAt (ePrev 0) γ₂ dL dR := by
      have hs := hePrev 0; rw [solvesModeFracture1D_def] at hs; exact hs.2.2.2.1
    have hjN := derivJump_sinhLastDirichlet hgeom.γ₁_pos hγ₁L hω hdN
    have hjP := sinh_dirichlet_jump_γ₂ hgeom one_ne_zero hω (hePrev 0) (by decide) hdmP
    simp only [Fin.val_zero, ↓reduceIte] at hjP
    refine ⟨_, _, dLmP, dRmP, hdN1, hdmP, ?_⟩
    have h0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
    rw [h0, h1, hjN, hjP, hev1]
    calc 1 * (ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))) * v1) + 1 * v1
        = (f₁ + 1) * v1 := by rw [hf1_eq]; ring
      _ = -(1 * (f₂ * ePrev 0 γ₂)) + 1 * ePrev 0 γ₂ := by
          dsimp [v1]; field_simp [(by positivity : f₁ + 1 ≠ 0)]; ring
      _ = -(1 * (ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))) * ePrev 0 γ₂)) +
            1 * ePrev 0 γ₂ := by rw [hf2_eq]

/-- Unconditional non-vacuity witness for `twoFracture2D_osm_recurrence` at `k = 1` with
`e0 0 γ₂ ≠ 0`. -/
theorem exists_nontrivial_twoFracture2D_osm_recurrence :
    ∃ (L γ₁ γ₂ k : ℝ) (ν : Fin 2 → ℝ) (e0 e1 e2 : Fin 2 → ℝ → ℝ) (sMinus sPlus : Fin 1 → ℝ),
      IsStaircaseGeom L γ₁ γ₂ ∧ 0 < k ∧ 0 < ν 0 ∧ 0 < ν 1 ∧ 0 < sMinus 0 ∧ 0 < sPlus 0 ∧
      (∀ j : Fin 2,
        SolvesModeFracture1D .dirichlet 2 L γ₁ γ₂ (ν j) (modeWaveNumber L k) (e0 j) j) ∧
      Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ ν (modeWaveNumber L k) e0 e1 sMinus sPlus ∧
      Is2DModeOSMStep .dirichlet 2 L γ₁ γ₂ ν (modeWaveNumber L k) e1 e2 sMinus sPlus ∧
      e0 0 γ₂ ≠ 0 := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (2 / 3) :=
    (isStaircaseGeom_iff 1 (1 / 3) (2 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' one_ne_zero
  let e0 : Fin 2 → ℝ → ℝ := fun j ↦
    if j.val = 0 then sinhFirstDirichlet 1 (2 / 3) (modeWaveNumber 1 1) 1
    else sinhLastDirichlet 1 (1 / 3) (modeWaveNumber 1 1) 1
  have he0 : ∀ j : Fin 2,
      SolvesModeFracture1D .dirichlet 2 1 (1 / 3) (2 / 3) 1 (modeWaveNumber 1 1) (e0 j) j := by
    intro j; rcases j with ⟨_ | _ | m, hm⟩
    · simpa [e0] using solvesModeFracture1D_sinhFirstDirichlet (by norm_num) hgeom hω rfl
    · simpa [e0] using solvesModeFracture1D_sinhLastDirichlet (by norm_num) hgeom hω rfl
    · omega
  obtain ⟨e1, hstep1, _⟩ := twoFracture2D_step_construct hgeom he0
  obtain ⟨e2, hstep2, _⟩ := twoFracture2D_step_construct hgeom
    ((is2DModeOSMStep_def _ _ _ _ _ _ _ _ _ _ _).mp hstep1).2.2.1
  have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hω hgeom.γ₂_pos.ne')
  exact ⟨1, 1 / 3, 2 / 3, 1, fun _ ↦ 1, e0, e1, e2, fun _ ↦ 1, fun _ ↦ 1, hgeom, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, he0, hstep1, hstep2,
    by simp [e0, sinhFirstDirichlet_def, hsh]⟩

/-- Unconditional positive-mode (`k = 1`) non-vacuity witness for `Is2DOSMStep`, exhibiting
solutions that vary non-trivially in the transverse coordinate `τ₂`. -/
theorem exists_nontrivial_is2DOSMStep_pos_mode :
    ∃ (L γ₁ γ₂ p : ℝ) (ePrev eNext : Fin 2 → ℝ × ℝ → ℝ),
      Is2DOSMStep .dirichlet 2 L γ₁ γ₂ (fun _ ↦ 1) ePrev eNext (fun _ ↦ p) (fun _ ↦ p) ∧
        0 < p ∧ ePrev 0 (γ₂, 0) ≠ 0 ∧ ePrev 0 (γ₂, L) ≠ ePrev 0 (γ₂, 0) ∧
        eNext 0 (γ₂, 0) ≠ 0 ∧ eNext 0 (γ₂, L) ≠ eNext 0 (γ₂, 0) := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (2 / 3) :=
    (isStaircaseGeom_iff 1 (1 / 3) (2 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hω := modeWaveNumber_ne_zero hgeom.L_pos.ne' one_ne_zero
  let e0 : Fin 2 → ℝ → ℝ := fun j ↦
    if j.val = 0 then sinhFirstDirichlet 1 (2 / 3) (modeWaveNumber 1 1) 1
    else sinhLastDirichlet 1 (1 / 3) (modeWaveNumber 1 1) 1
  have he0 : ∀ j : Fin 2,
      SolvesModeFracture1D .dirichlet 2 1 (1 / 3) (2 / 3) 1 (modeWaveNumber 1 1) (e0 j) j := by
    intro j; rcases j with ⟨_ | _ | m, hm⟩
    · simpa [e0] using solvesModeFracture1D_sinhFirstDirichlet (by norm_num) hgeom hω rfl
    · simpa [e0] using solvesModeFracture1D_sinhLastDirichlet (by norm_num) hgeom hω rfl
    · omega
  obtain ⟨e1, hstep1, he1_eq⟩ := twoFracture2D_step_construct hgeom he0
  have he0_0 : e0 0 (2 / 3) = 1 := by simp [e0, sinhFirstDirichlet_def, hω]
  have he0_1 : e0 1 (1 / 3) = 1 := by simp [e0, sinhLastDirichlet_def, hω]
  have hf1_gt : 1 < modeFreqFactor1 1 (1 / 3) 1 1 := by
    rw [modeFreqFactor1_def]
    have hmc1 : 1 < Real.mulCoth (Real.pi * (1 / 3)) :=
      Real.one_lt_mulCoth_of_ne_zero (by positivity)
    have hmc2 : 0 < Real.mulCoth (Real.pi * (2 / 3)) := Real.mulCoth_pos _
    norm_num; linarith
  have hf2_pos := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos zero_lt_one 1
  have he1_ne : e1 0 (2 / 3) ≠ 0 := by
    rw [he1_eq, he0_1, mul_one]
    exact div_ne_zero (by linarith) (by positivity)
  have hmode : Is2DModeOSMStep .dirichlet 2 1 (1 / 3) (2 / 3) (fun _ ↦ 1)
      (modeWaveNumber 1 ((1 : ℕ) : ℝ)) e0 e1 (fun _ ↦ 1) (fun _ ↦ 1) := by
    simpa using hstep1
  refine ⟨1, 1 / 3, 2 / 3, 1,
    fun j x ↦ e0 j x.1 * Real.cos (modeWaveNumber 1 ((1 : ℕ) : ℝ) * x.2),
    fun j x ↦ e1 j x.1 * Real.cos (modeWaveNumber 1 ((1 : ℕ) : ℝ) * x.2),
    is2DOSMStep_mul_cos hmode, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · simp [he0_0]
  · simp [modeWaveNumber_def, he0_0]; norm_num
  · simpa using he1_ne
  · simp only [Nat.cast_one, one_mul, div_one, modeWaveNumber_def, Real.cos_pi, mul_zero,
      Real.cos_zero, mul_one, mul_neg, ne_eq]
    intro h; apply he1_ne; linarith

end

end Papers.arxiv_2211_12098
