module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun and Jorge Nocedal, "A Trust
   Region Method for the Optimization of Noisy Functions", arXiv:2201.00973,
   https://arxiv.org/abs/2201.00973. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.CauchyReduction

/-!
# Problem Statement, Noise Model, Cauchy Reduction, and Noisy Trust-Region Algorithm

Formalization of Sections 2 and 3 (preamble) of Sun and Nocedal, *A Trust Region Method for the
Optimization of Noisy Functions* (`arXiv:2201.00973`), built over `TauCeti.HasLipschitzGrad` and
`PaperLib.Optimization.TrustRegion.CauchyReduction`.

## Main declarations

- **Cauchy-step radius minimum & Nocedal–Wright Lemma 4.3**:
  - `Papers.arxiv_2201_00973.cauchyMinStep`, `Papers.arxiv_2201_00973.cauchyMinStep_def`,
    `Papers.arxiv_2201_00973.cauchyMinStep_zero_op`,
    `Papers.arxiv_2201_00973.cauchyMinStep_eq_min`,
    `Papers.arxiv_2201_00973.cauchyMinStep_nonneg`, `Papers.arxiv_2201_00973.cauchyMinStep_le`,
    `Papers.arxiv_2201_00973.le_cauchyMinStep_of_opNorm_lt`.
  - `Papers.arxiv_2201_00973.quadraticModel_cauchyPoint_decrease_ge`,
    `Papers.arxiv_2201_00973.quadraticModel_decrease_ge_of_isCauchyDecrease`,
    `Papers.arxiv_2201_00973.quadraticModel_decrease_ge_of_opNorm_ne_zero`,
    `Papers.arxiv_2201_00973.isCauchyDecrease_iff_norm_le_and_model_decrease`.
- **Algorithm 1 parameters & noise model**:
  - `Papers.arxiv_2201_00973.NoisyTrustRegionParams`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.isAdmissible_def`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.isAdmissible_iff`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₀_pos`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₀_le_c₁`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₁_lt_c₂`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₂_lt_one`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.one_lt_ν`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₀_lt_one`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₁_pos`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.c₂_pos`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.ν_pos`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.IsAdmissible.one_sub_c₂_pos`.
  - `Papers.arxiv_2201_00973.NoisyTrustRegionParams.relaxConst`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.relaxConst_def`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.two_lt_relaxConst`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.relaxConst_pos`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.one_lt_relaxConst`,
    `Papers.arxiv_2201_00973.NoisyTrustRegionParams.two_div_relaxConst_eq`,
    `Papers.arxiv_2201_00973.defaultNoisyTRParams`,
    `Papers.arxiv_2201_00973.defaultNoisyTRParams_def`,
    `Papers.arxiv_2201_00973.defaultNoisyTRParams_isAdmissible`,
    `Papers.arxiv_2201_00973.defaultNoisyTRParams_relaxConst`.
  - `Papers.arxiv_2201_00973.IsNoisyOraclePair`,
    `Papers.arxiv_2201_00973.isNoisyOraclePair_def`,
    `Papers.arxiv_2201_00973.isNoisyOraclePair_iff`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.εf_nonneg`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.εg_nonneg`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.abs_f_sub_le`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.norm_g_sub_le`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.f_le_fTilde_add`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.fTilde_le_f_add`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.norm_gTilde_sub_norm_g_le`,
    `Papers.arxiv_2201_00973.IsNoisyOraclePair.norm_g_sub_norm_gTilde_le`.
- **Reduction ratios, transitions, and Algorithm 1 trajectories**:
  - `Papers.arxiv_2201_00973.classicalTrustRegionRatio`,
    `Papers.arxiv_2201_00973.classicalTrustRegionRatio_def`,
    `Papers.arxiv_2201_00973.noisyTrustRegionRatio`,
    `Papers.arxiv_2201_00973.noisyTrustRegionRatio_def`,
    `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_eq`.
  - `Papers.arxiv_2201_00973.noisyTRRadiusNext`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_def`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_of_lt`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_of_gt`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_of_mem`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_ge_div`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_le_mul`,
    `Papers.arxiv_2201_00973.noisyTRRadiusNext_pos`.
  - `Papers.arxiv_2201_00973.noisyTRPointNext`, `Papers.arxiv_2201_00973.noisyTRPointNext_def`,
    `Papers.arxiv_2201_00973.noisyTRPointNext_of_gt`,
    `Papers.arxiv_2201_00973.noisyTRPointNext_of_le`.
  - `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun`,
    `Papers.arxiv_2201_00973.isNoisyTrustRegionRun_def`,
    `Papers.arxiv_2201_00973.isNoisyTrustRegionRun_iff`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.radius_zero_pos`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.isCauchyDecrease`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.radius_succ_eq`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.point_succ_eq`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.radius_pos`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.radius_div_le_succ`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.radius_succ_le_mul`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.norm_step_le`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.norm_point_succ_sub_le`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.exists_int_radius_eq_mul_zpow`,
    `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.exists_min_radius_gt_of_pos`.
  - `Papers.arxiv_2201_00973.noisyTRIter`, `Papers.arxiv_2201_00973.noisyTRIter_zero`,
    `Papers.arxiv_2201_00973.noisyTRIter_succ`,
    `Papers.arxiv_2201_00973.noisyTRPoint`, `Papers.arxiv_2201_00973.noisyTRPoint_def`,
    `Papers.arxiv_2201_00973.noisyTRPoint_zero`, `Papers.arxiv_2201_00973.noisyTRPoint_succ`,
    `Papers.arxiv_2201_00973.noisyTRRadius`, `Papers.arxiv_2201_00973.noisyTRRadius_def`,
    `Papers.arxiv_2201_00973.noisyTRRadius_zero`, `Papers.arxiv_2201_00973.noisyTRRadius_succ`,
    `Papers.arxiv_2201_00973.noisyTRStep`, `Papers.arxiv_2201_00973.noisyTRStep_def`,
    `Papers.arxiv_2201_00973.noisyTRRadius_pos`,
    `Papers.arxiv_2201_00973.isNoisyTrustRegionRun_noisyTRIter`,
    `Papers.arxiv_2201_00973.isNoisyTrustRegionRun_cauchyRollout`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:Algorithm}`) and Section 3
  preamble (`\label{sec:convergence}`):
  - `\label{eq:tr-noise}`, `\label{eq:tr-asp1}`, `\label{assum2}`: `IsNoisyOraclePair`.
  - `\label{eq:old}`, `\label{eq:tr-ratio}`: `classicalTrustRegionRatio`, `noisyTrustRegionRatio`.
  - `\label{algorithm}`, `\label{eq:rdef}`: `NoisyTrustRegionParams`, `relaxConst`,
    `defaultNoisyTRParams`, `noisyTRRadiusNext`, `noisyTRPointNext`, `IsNoisyTrustRegionRun`,
    `noisyTRIter`.
  - `\label{eq:cauchy}`, `\label{eq:cauchy1}`, `\label{cdecrease}`, `\label{eq:mred}`,
    `\label{assum4}`: `cauchyMinStep`, `quadraticModel_cauchyPoint_decrease_ge`,
    `quadraticModel_decrease_ge_of_isCauchyDecrease`,
    `isCauchyDecrease_iff_norm_le_and_model_decrease`.
  - `\label{assum1}`, `\label{eq:lip}`: `TauCeti.HasLipschitzGrad`.
-/

@[expose] public section

open scoped InnerProductSpace
open Optimization

namespace Papers.arxiv_2201_00973

/-! ### Cauchy-step radius minimum and Nocedal–Wright Lemma 4.3 -/

section CauchyDecreaseBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sub_quadraticModel_zero_eq (f₀ : ℝ) (g : E) (B : E →L[ℝ] E) (u : E) :
    f₀ - quadraticModel f₀ g B 0 u = -⟪g, u⟫_ℝ - (1 / 2 : ℝ) * ⟪u, B u⟫_ℝ := by
  rw [quadraticModel_def, sub_zero]
  ring

private lemma sub_quadraticModel_neg_smul (f₀ : ℝ) (g : E) (B : E →L[ℝ] E) (t : ℝ) :
    f₀ - quadraticModel f₀ g B 0 ((-t) • g) =
      t * ‖g‖ ^ 2 - (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
  rw [sub_quadraticModel_zero_eq, map_smul, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  ring

private lemma sub_quadraticModel_eq_neg_zero (f₀ : ℝ) (g : E) (B : E →L[ℝ] E) (u : E) :
    f₀ - quadraticModel f₀ g B 0 u = -quadraticModel 0 g B 0 u := by
  rw [sub_quadraticModel_zero_eq, quadraticModel_def, sub_zero, zero_add]
  ring

/-- Effective step-radius scale `min Δ (‖g‖ / ‖B‖)` appearing in the Cauchy-decrease lower bound,
returning `Δ` when `‖B‖ = 0` to avoid division-by-zero totalization. -/
noncomputable def cauchyMinStep (Δ : ℝ) (g : E) (B : E →L[ℝ] E) : ℝ :=
  if ‖B‖ = 0 then Δ else min Δ (‖g‖ / ‖B‖)

/-- Definitional equality unfolding `Optimization.cauchyMinStep`. -/
theorem cauchyMinStep_def (Δ : ℝ) (g : E) (B : E →L[ℝ] E) :
    cauchyMinStep Δ g B = if ‖B‖ = 0 then Δ else min Δ (‖g‖ / ‖B‖) := rfl

/-- When `B = 0`, `cauchyMinStep Δ g 0 = Δ`. -/
@[simp, grind =]
theorem cauchyMinStep_zero_op (Δ : ℝ) (g : E) :
    cauchyMinStep Δ g (0 : E →L[ℝ] E) = Δ := by
  simp [cauchyMinStep_def]

/-- When `‖B‖ ≠ 0`, `cauchyMinStep Δ g B = min Δ (‖g‖ / ‖B‖)`. -/
theorem cauchyMinStep_eq_min {Δ : ℝ} {g : E} {B : E →L[ℝ] E} (hB : ‖B‖ ≠ 0) :
    cauchyMinStep Δ g B = min Δ (‖g‖ / ‖B‖) := by
  rw [cauchyMinStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hB]

/-- For `0 ≤ Δ`, `cauchyMinStep Δ g B` is nonnegative. -/
theorem cauchyMinStep_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (g : E) (B : E →L[ℝ] E) :
    0 ≤ cauchyMinStep Δ g B := by
  rw [cauchyMinStep_def]
  split_ifs
  · exact hΔ
  · exact le_min hΔ (div_nonneg (norm_nonneg g) (norm_nonneg B))

/-- `cauchyMinStep Δ g B` never exceeds `Δ`. -/
theorem cauchyMinStep_le (Δ : ℝ) (g : E) (B : E →L[ℝ] E) :
    cauchyMinStep Δ g B ≤ Δ := by
  rw [cauchyMinStep_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Any strict upper bound `‖B‖ < L_B` yields `min Δ (‖g‖ / L_B) ≤ cauchyMinStep Δ g B`. -/
theorem le_cauchyMinStep_of_opNorm_lt {Δ : ℝ} {g : E} {B : E →L[ℝ] E} {L_B : ℝ}
    (hB : ‖B‖ < L_B) : min Δ (‖g‖ / L_B) ≤ cauchyMinStep Δ g B := by
  rw [cauchyMinStep_def]
  split_ifs with hB0
  · exact min_le_left _ _
  · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
    exact min_le_min_left Δ (div_le_div_of_nonneg_left (norm_nonneg g) hB_pos hB.le)

/-- **Cauchy-point model decrease inequality**: for `0 ≤ Δ`, the Cauchy point
`cauchyPoint B g Δ` achieves quadratic model reduction at least
`(1 / 2) * ‖g‖ * cauchyMinStep Δ g B`, without requiring symmetry of `B`. -/
theorem quadraticModel_cauchyPoint_decrease_ge (f₀ : ℝ) (B : E →L[ℝ] E) (g : E)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    f₀ - quadraticModel f₀ g B 0 (cauchyPoint B g Δ) ≥
      (1 / 2 : ℝ) * ‖g‖ * cauchyMinStep Δ g B := by
  by_cases hg : g = 0
  · rw [hg, cauchyPoint_zero_grad, quadraticModel_self, sub_self, norm_zero, mul_zero, zero_mul]
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · rw [cauchyPoint_zero_radius, quadraticModel_self, sub_self, cauchyMinStep_def]
    split_ifs
    · simp
    · rw [min_eq_left (div_nonneg (norm_nonneg g) (norm_nonneg B)), mul_zero]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  set κ : ℝ := ⟪g, B g⟫_ℝ
  by_cases hcurv : ‖g‖ ^ 3 ≤ Δ * κ
  · have hprod_pos : 0 < Δ * κ := lt_of_lt_of_le (pow_pos hg_pos 3) hcurv
    have hκ_pos : 0 < κ := pos_of_mul_pos_right hprod_pos hΔ_pos.le
    have hκ_le : κ ≤ ‖B‖ * ‖g‖ ^ 2 := by
      calc κ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
        _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
        _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := mul_le_mul_of_nonneg_left (B.le_opNorm g) hg_pos.le
        _ = ‖B‖ * ‖g‖ ^ 2 := by ring
    have hB_ne : ‖B‖ ≠ 0 := by
      intro hB0
      have hle := hκ_le
      rw [hB0, zero_mul] at hle
      linarith
    have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB_ne)
    have hcp : cauchyPoint B g Δ = (-(‖g‖ ^ 2 / κ)) • g := by
      rw [cauchyPoint_of_le hΔ_pos hg hcurv, neg_smul]
    rw [hcp, sub_quadraticModel_neg_smul, cauchyMinStep_eq_min hB_ne]
    have hred_eq :
        (‖g‖ ^ 2 / κ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * (‖g‖ ^ 2 / κ) ^ 2 * κ =
          (1 / 2 : ℝ) * ‖g‖ * (‖g‖ ^ 3 / κ) := by
      field_simp [hκ_pos.ne']
      ring
    have hdiv_le : ‖g‖ / ‖B‖ ≤ ‖g‖ ^ 3 / κ := by
      rw [div_le_div_iff₀ hB_pos hκ_pos]
      calc ‖g‖ * κ ≤ ‖g‖ * (‖B‖ * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left hκ_le hg_pos.le
        _ = ‖g‖ ^ 3 * ‖B‖ := by ring
    have hmin_le : min Δ (‖g‖ / ‖B‖) ≤ ‖g‖ ^ 3 / κ := (min_le_right _ _).trans hdiv_le
    rw [ge_iff_le, hred_eq]
    exact mul_le_mul_of_nonneg_left hmin_le (by positivity)
  · have hcurv_lt : Δ * κ < ‖g‖ ^ 3 := lt_of_not_ge hcurv
    have hcp : cauchyPoint B g Δ = (-(Δ / ‖g‖)) • g := by
      rw [cauchyPoint_of_lt hΔ_pos hg hcurv_lt, neg_smul]
    rw [hcp, sub_quadraticModel_neg_smul]
    have hlin : (Δ / ‖g‖) * ‖g‖ ^ 2 = ‖g‖ * Δ := by
      field_simp [hg_pos.ne']
    have hquad_le : (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * κ ≤ (1 / 2 : ℝ) * ‖g‖ * Δ := by
      have hfac_nonneg : 0 ≤ (1 / 2 : ℝ) * Δ / ‖g‖ ^ 2 := by positivity
      have hrewrite :
          (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * κ = ((1 / 2 : ℝ) * Δ / ‖g‖ ^ 2) * (Δ * κ) := by
        ring
      have htarget : ((1 / 2 : ℝ) * Δ / ‖g‖ ^ 2) * ‖g‖ ^ 3 = (1 / 2 : ℝ) * ‖g‖ * Δ := by
        field_simp [hg_pos.ne']
      rw [hrewrite, ← htarget]
      exact mul_le_mul_of_nonneg_left hcurv_lt.le hfac_nonneg
    have hhalf_le :
        (1 / 2 : ℝ) * ‖g‖ * cauchyMinStep Δ g B ≤ (1 / 2 : ℝ) * ‖g‖ * Δ :=
      mul_le_mul_of_nonneg_left (cauchyMinStep_le Δ g B) (by positivity)
    linarith

/-- Any step `u` satisfying `IsCauchyDecrease B g Δ u` achieves at least the Cauchy-point
model decrease `(1 / 2) * ‖g‖ * cauchyMinStep Δ g B`. -/
theorem quadraticModel_decrease_ge_of_isCauchyDecrease (f₀ : ℝ) {B : E →L[ℝ] E} {g : E}
    {Δ : ℝ} {u : E} (hu : IsCauchyDecrease B g Δ u) :
    f₀ - quadraticModel f₀ g B 0 u ≥ (1 / 2 : ℝ) * ‖g‖ * cauchyMinStep Δ g B := by
  have hle : quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 (cauchyPoint B g Δ) :=
    ((isCauchyDecrease_iff_le_cauchyPoint B g hu.nonneg u).mp hu).2
  have hcp := quadraticModel_cauchyPoint_decrease_ge f₀ B g hu.nonneg
  rw [ge_iff_le, sub_quadraticModel_eq_neg_zero] at hcp ⊢
  linarith

/-- Explicit `min Δ (‖g‖ / ‖B‖)` form of Cauchy model decrease when `‖B‖ ≠ 0`. -/
theorem quadraticModel_decrease_ge_of_opNorm_ne_zero (f₀ : ℝ) {B : E →L[ℝ] E} {g : E}
    {Δ : ℝ} {u : E} (hB : ‖B‖ ≠ 0) (hu : IsCauchyDecrease B g Δ u) :
    f₀ - quadraticModel f₀ g B 0 u ≥ (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / ‖B‖) := by
  rw [← cauchyMinStep_eq_min hB]
  exact quadraticModel_decrease_ge_of_isCauchyDecrease f₀ hu

/-- Equivalence between `IsCauchyDecrease B g Δ u` and feasibility `‖u‖ ≤ Δ` together with
quadratic model reduction at least that of `cauchyPoint B g Δ`. -/
theorem isCauchyDecrease_iff_norm_le_and_model_decrease (f₀ : ℝ) (B : E →L[ℝ] E) (g : E)
    (Δ : ℝ) (u : E) :
    IsCauchyDecrease B g Δ u ↔
      ‖u‖ ≤ Δ ∧
        f₀ - quadraticModel f₀ g B 0 (cauchyPoint B g Δ) ≤
          f₀ - quadraticModel f₀ g B 0 u := by
  constructor
  · intro hu
    have hle := ((isCauchyDecrease_iff_le_cauchyPoint B g hu.nonneg u).mp hu).2
    refine ⟨hu.norm_le, ?_⟩
    rw [sub_quadraticModel_eq_neg_zero, sub_quadraticModel_eq_neg_zero]
    exact neg_le_neg hle
  · rintro ⟨huΔ, hred⟩
    have hΔ : 0 ≤ Δ := (norm_nonneg u).trans huΔ
    refine (isCauchyDecrease_iff_le_cauchyPoint B g hΔ u).mpr ⟨huΔ, ?_⟩
    rw [sub_quadraticModel_eq_neg_zero, sub_quadraticModel_eq_neg_zero] at hred
    exact neg_le_neg_iff.mp hred

end CauchyDecreaseBound

/-! ### Algorithm 1 parameters and bounded noise model -/

section Parameters

/-- Tunable parameters `(c₀, c₁, c₂, ν)` for the noisy trust-region algorithm: step acceptance
threshold `c₀`, radius shrink threshold `c₁`, radius expansion threshold `c₂`, and radius scaling
factor `ν`. -/
@[ext]
structure NoisyTrustRegionParams where
  /-- Step acceptance threshold `c₀`. -/
  c₀ : ℝ
  /-- Trust-region radius shrink threshold `c₁`. -/
  c₁ : ℝ
  /-- Trust-region radius expansion threshold `c₂`. -/
  c₂ : ℝ
  /-- Trust-region radius scaling factor `ν`. -/
  ν : ℝ

namespace NoisyTrustRegionParams

/-- Admissibility condition on noisy trust-region parameters:
`0 < c₀ ≤ c₁ < c₂ < 1` and `1 < ν`. -/
def IsAdmissible (cfg : NoisyTrustRegionParams) : Prop :=
  0 < cfg.c₀ ∧ cfg.c₀ ≤ cfg.c₁ ∧ cfg.c₁ < cfg.c₂ ∧ cfg.c₂ < 1 ∧ 1 < cfg.ν

/-- Definitional equality unfolding `Optimization.NoisyTrustRegionParams.IsAdmissible`. -/
theorem isAdmissible_def (cfg : NoisyTrustRegionParams) :
    cfg.IsAdmissible =
      (0 < cfg.c₀ ∧ cfg.c₀ ≤ cfg.c₁ ∧ cfg.c₁ < cfg.c₂ ∧ cfg.c₂ < 1 ∧ 1 < cfg.ν) := rfl

/-- Characterization of `Optimization.NoisyTrustRegionParams.IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff (cfg : NoisyTrustRegionParams) :
    cfg.IsAdmissible ↔
      0 < cfg.c₀ ∧ cfg.c₀ ≤ cfg.c₁ ∧ cfg.c₁ < cfg.c₂ ∧ cfg.c₂ < 1 ∧ 1 < cfg.ν := Iff.rfl

namespace IsAdmissible

/-- Step acceptance threshold `c₀` is positive. -/
theorem c₀_pos {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : 0 < cfg.c₀ := h.1

/-- `c₀ ≤ c₁`. -/
theorem c₀_le_c₁ {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : cfg.c₀ ≤ cfg.c₁ := h.2.1

/-- `c₁ < c₂`. -/
theorem c₁_lt_c₂ {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : cfg.c₁ < cfg.c₂ :=
  h.2.2.1

/-- `c₂ < 1`. -/
theorem c₂_lt_one {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : cfg.c₂ < 1 :=
  h.2.2.2.1

/-- Scaling factor `ν > 1`. -/
theorem one_lt_ν {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : 1 < cfg.ν :=
  h.2.2.2.2

/-- `c₀ < 1`. -/
theorem c₀_lt_one {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : cfg.c₀ < 1 :=
  h.c₀_le_c₁.trans_lt (h.c₁_lt_c₂.trans h.c₂_lt_one)

/-- `0 < c₁`. -/
theorem c₁_pos {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : 0 < cfg.c₁ :=
  h.c₀_pos.trans_le h.c₀_le_c₁

/-- `0 < c₂`. -/
theorem c₂_pos {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : 0 < cfg.c₂ :=
  h.c₁_pos.trans h.c₁_lt_c₂

/-- `0 < ν`. -/
theorem ν_pos {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : 0 < cfg.ν :=
  zero_lt_one.trans h.one_lt_ν

/-- `0 < 1 - c₂`. -/
theorem one_sub_c₂_pos {cfg : NoisyTrustRegionParams} (h : cfg.IsAdmissible) : 0 < 1 - cfg.c₂ :=
  sub_pos.mpr h.c₂_lt_one

end IsAdmissible

/-- Ratio relaxation constant `r = 2 / (1 - c₂)` for the noise-tolerant trust-region ratio. -/
noncomputable def relaxConst (cfg : NoisyTrustRegionParams) : ℝ :=
  2 / (1 - cfg.c₂)

/-- Definitional equality unfolding `Optimization.NoisyTrustRegionParams.relaxConst`. -/
theorem relaxConst_def (cfg : NoisyTrustRegionParams) :
    cfg.relaxConst = 2 / (1 - cfg.c₂) := rfl

/-- For admissible parameters, `2 < cfg.relaxConst`. -/
theorem two_lt_relaxConst {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible) :
    2 < cfg.relaxConst := by
  rw [relaxConst_def, lt_div_iff₀ hcfg.one_sub_c₂_pos]
  linarith [hcfg.c₂_pos]

/-- For admissible parameters, `0 < cfg.relaxConst`. -/
theorem relaxConst_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible) :
    0 < cfg.relaxConst :=
  zero_lt_two.trans (two_lt_relaxConst hcfg)

/-- For admissible parameters, `1 < cfg.relaxConst`. -/
theorem one_lt_relaxConst {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible) :
    1 < cfg.relaxConst :=
  one_lt_two.trans (two_lt_relaxConst hcfg)

/-- Inverse relation `2 / cfg.relaxConst = 1 - cfg.c₂`. -/
theorem two_div_relaxConst_eq {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible) :
    2 / cfg.relaxConst = 1 - cfg.c₂ := by
  rw [relaxConst_def, div_eq_iff (div_ne_zero two_ne_zero hcfg.one_sub_c₂_pos.ne')]
  field_simp [hcfg.one_sub_c₂_pos.ne']

end NoisyTrustRegionParams

/-- Standard noisy trust-region parameter choice `c₀ = 1 / 10`, `c₁ = 1 / 4`, `c₂ = 1 / 2`,
`ν = 2`. -/
noncomputable def defaultNoisyTRParams : NoisyTrustRegionParams :=
  { c₀ := 1 / 10, c₁ := 1 / 4, c₂ := 1 / 2, ν := 2 }

/-- Definitional equality unfolding `Optimization.defaultNoisyTRParams`. -/
theorem defaultNoisyTRParams_def :
    defaultNoisyTRParams = { c₀ := 1 / 10, c₁ := 1 / 4, c₂ := 1 / 2, ν := 2 } := rfl

/-- `defaultNoisyTRParams` satisfies `NoisyTrustRegionParams.IsAdmissible`. -/
theorem defaultNoisyTRParams_isAdmissible : defaultNoisyTRParams.IsAdmissible := by
  rw [NoisyTrustRegionParams.isAdmissible_iff, defaultNoisyTRParams_def]
  norm_num

/-- `defaultNoisyTRParams.relaxConst = 4`. -/
theorem defaultNoisyTRParams_relaxConst : defaultNoisyTRParams.relaxConst = 4 := by
  rw [NoisyTrustRegionParams.relaxConst_def, defaultNoisyTRParams_def]
  norm_num

end Parameters

section NoiseModel

variable {E : Type*} [NormedAddCommGroup E]

/-- Bounded-noise oracle condition: `0 ≤ εf`, `0 ≤ εg`, `|fTilde x - f x| ≤ εf`, and
`‖gTilde x - g x‖ ≤ εg` for all `x : E`. -/
def IsNoisyOraclePair (εf εg : ℝ) (f fTilde : E → ℝ) (g gTilde : E → E) : Prop :=
  0 ≤ εf ∧ 0 ≤ εg ∧ (∀ x : E, |fTilde x - f x| ≤ εf) ∧ ∀ x : E, ‖gTilde x - g x‖ ≤ εg

/-- Definitional equality unfolding `Optimization.IsNoisyOraclePair`. -/
theorem isNoisyOraclePair_def (εf εg : ℝ) (f fTilde : E → ℝ) (g gTilde : E → E) :
    IsNoisyOraclePair εf εg f fTilde g gTilde =
      (0 ≤ εf ∧ 0 ≤ εg ∧ (∀ x : E, |fTilde x - f x| ≤ εf) ∧
        ∀ x : E, ‖gTilde x - g x‖ ≤ εg) := rfl

/-- Characterization of `Optimization.IsNoisyOraclePair`. -/
@[simp, grind =]
theorem isNoisyOraclePair_iff (εf εg : ℝ) (f fTilde : E → ℝ) (g gTilde : E → E) :
    IsNoisyOraclePair εf εg f fTilde g gTilde ↔
      0 ≤ εf ∧ 0 ≤ εg ∧ (∀ x : E, |fTilde x - f x| ≤ εf) ∧
        ∀ x : E, ‖gTilde x - g x‖ ≤ εg := Iff.rfl

namespace IsNoisyOraclePair

/-- Function noise bound `εf` is nonnegative. -/
theorem εf_nonneg {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) : 0 ≤ εf := h.1

/-- Gradient noise bound `εg` is nonnegative. -/
theorem εg_nonneg {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) : 0 ≤ εg := h.2.1

/-- Pointwise function evaluation error bound `|fTilde x - f x| ≤ εf`. -/
theorem abs_f_sub_le {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) (x : E) : |fTilde x - f x| ≤ εf :=
  h.2.2.1 x

/-- Pointwise gradient evaluation error bound `‖gTilde x - g x‖ ≤ εg`. -/
theorem norm_g_sub_le {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) (x : E) : ‖gTilde x - g x‖ ≤ εg :=
  h.2.2.2 x

/-- Exact objective upper bound `f x ≤ fTilde x + εf`. -/
theorem f_le_fTilde_add {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) (x : E) : f x ≤ fTilde x + εf := by
  linarith [(abs_sub_le_iff.mp (h.abs_f_sub_le x)).2]

/-- Noisy objective upper bound `fTilde x ≤ f x + εf`. -/
theorem fTilde_le_f_add {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) (x : E) : fTilde x ≤ f x + εf := by
  linarith [(abs_sub_le_iff.mp (h.abs_f_sub_le x)).1]

/-- Gradient norm upper deviation `‖gTilde x‖ - ‖g x‖ ≤ εg`. -/
theorem norm_gTilde_sub_norm_g_le {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) (x : E) : ‖gTilde x‖ - ‖g x‖ ≤ εg :=
  (abs_sub_le_iff.mp ((abs_norm_sub_norm_le (gTilde x) (g x)).trans (h.norm_g_sub_le x))).1

/-- Gradient norm lower deviation `‖g x‖ - ‖gTilde x‖ ≤ εg`. -/
theorem norm_g_sub_norm_gTilde_le {εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (h : IsNoisyOraclePair εf εg f fTilde g gTilde) (x : E) : ‖g x‖ - ‖gTilde x‖ ≤ εg :=
  (abs_sub_le_iff.mp ((abs_norm_sub_norm_le (gTilde x) (g x)).trans (h.norm_g_sub_le x))).2

end IsNoisyOraclePair

end NoiseModel

/-! ### Reduction ratios, Algorithm 1 updates, and trajectory invariants -/

section Algorithm

/-- Classical actual-to-predicted reduction ratio evaluated on the noisy objective `fTilde` and
noisy gradient `gTilde`. -/
noncomputable def classicalTrustRegionRatio {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (fTilde : E → ℝ) (gTilde : E → E) (B : E →L[ℝ] E)
    (x p : E) : ℝ :=
  (fTilde x - fTilde (x + p)) /
    (quadraticModel (fTilde x) (gTilde x) B 0 0 -
      quadraticModel (fTilde x) (gTilde x) B 0 p)

/-- Definitional equality unfolding `Optimization.classicalTrustRegionRatio`. -/
theorem classicalTrustRegionRatio_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fTilde : E → ℝ) (gTilde : E → E) (B : E →L[ℝ] E) (x p : E) :
    classicalTrustRegionRatio fTilde gTilde B x p =
      (fTilde x - fTilde (x + p)) /
        (quadraticModel (fTilde x) (gTilde x) B 0 0 -
          quadraticModel (fTilde x) (gTilde x) B 0 p) := rfl

/-- Noise-tolerant relaxed actual-to-predicted reduction ratio with relaxation term `r * εf` in
both numerator and denominator. -/
noncomputable def noisyTrustRegionRatio {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E)
    (B : E →L[ℝ] E) (x p : E) : ℝ :=
  (fTilde x - fTilde (x + p) + r * εf) /
    (quadraticModel (fTilde x) (gTilde x) B 0 0 -
      quadraticModel (fTilde x) (gTilde x) B 0 p + r * εf)

/-- Definitional equality unfolding `Optimization.noisyTrustRegionRatio`. -/
theorem noisyTrustRegionRatio_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E) (B : E →L[ℝ] E) (x p : E) :
    noisyTrustRegionRatio r εf fTilde gTilde B x p =
      (fTilde x - fTilde (x + p) + r * εf) /
        (quadraticModel (fTilde x) (gTilde x) B 0 0 -
          quadraticModel (fTilde x) (gTilde x) B 0 p + r * εf) := rfl

/-- Exact error identity for `ρ - 1` when the relaxed denominator is positive. -/
theorem noisyTrustRegionRatio_sub_one_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r εf : ℝ} {fTilde : E → ℝ} {gTilde : E → E}
    {B : E →L[ℝ] E} {x p : E}
    (hden : 0 < quadraticModel (fTilde x) (gTilde x) B 0 0 -
      quadraticModel (fTilde x) (gTilde x) B 0 p + r * εf) :
    noisyTrustRegionRatio r εf fTilde gTilde B x p - 1 =
      (quadraticModel (fTilde x) (gTilde x) B 0 p - fTilde (x + p)) /
        (quadraticModel (fTilde x) (gTilde x) B 0 0 -
          quadraticModel (fTilde x) (gTilde x) B 0 p + r * εf) := by
  rw [noisyTrustRegionRatio_def, div_sub_one hden.ne']
  congr 1
  rw [quadraticModel_self]
  ring

/-- Next trust-region radius given by the noisy trust-region radius update rule. -/
noncomputable def noisyTRRadiusNext (cfg : NoisyTrustRegionParams) (ρ Δ : ℝ) : ℝ :=
  if ρ < cfg.c₁ then Δ / cfg.ν
  else if cfg.c₂ < ρ then cfg.ν * Δ
  else Δ

/-- Definitional equality unfolding `Optimization.noisyTRRadiusNext`. -/
theorem noisyTRRadiusNext_def (cfg : NoisyTrustRegionParams) (ρ Δ : ℝ) :
    noisyTRRadiusNext cfg ρ Δ =
      if ρ < cfg.c₁ then Δ / cfg.ν else if cfg.c₂ < ρ then cfg.ν * Δ else Δ := rfl

/-- When `ρ < cfg.c₁`, `noisyTRRadiusNext cfg ρ Δ = Δ / cfg.ν`. -/
theorem noisyTRRadiusNext_of_lt {cfg : NoisyTrustRegionParams} {ρ Δ : ℝ} (h : ρ < cfg.c₁) :
    noisyTRRadiusNext cfg ρ Δ = Δ / cfg.ν := by
  rw [noisyTRRadiusNext_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- When `cfg.c₂ < ρ` (for admissible parameters), `noisyTRRadiusNext cfg ρ Δ = cfg.ν * Δ`. -/
theorem noisyTRRadiusNext_of_gt {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {ρ Δ : ℝ} (h : cfg.c₂ < ρ) : noisyTRRadiusNext cfg ρ Δ = cfg.ν * Δ := by
  have hnot : ¬ ρ < cfg.c₁ := not_lt.mpr (hcfg.c₁_lt_c₂.trans h).le
  rw [noisyTRRadiusNext_def, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnot,
    ite_eq_left_iff.mpr fun h2 ↦ absurd h h2]

/-- When `ρ ∈ Set.Icc cfg.c₁ cfg.c₂`, `noisyTRRadiusNext cfg ρ Δ = Δ`. -/
theorem noisyTRRadiusNext_of_mem {cfg : NoisyTrustRegionParams} {ρ Δ : ℝ}
    (h : ρ ∈ Set.Icc cfg.c₁ cfg.c₂) : noisyTRRadiusNext cfg ρ Δ = Δ := by
  rw [noisyTRRadiusNext_def, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (not_lt.mpr h.1),
    ite_eq_right_iff.mpr fun h2 ↦ absurd h2 (not_lt.mpr h.2)]

/-- Lower bound `Δ / cfg.ν ≤ noisyTRRadiusNext cfg ρ Δ` for `0 ≤ Δ` and admissible parameters. -/
theorem noisyTRRadiusNext_ge_div {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {ρ Δ : ℝ} (hΔ : 0 ≤ Δ) : Δ / cfg.ν ≤ noisyTRRadiusNext cfg ρ Δ := by
  rw [noisyTRRadiusNext_def]
  have hdiv_le : Δ / cfg.ν ≤ Δ := div_le_self hΔ hcfg.one_lt_ν.le
  have hle_mul : Δ ≤ cfg.ν * Δ := le_mul_of_one_le_left hΔ hcfg.one_lt_ν.le
  split_ifs
  · exact le_rfl
  · exact hdiv_le.trans hle_mul
  · exact hdiv_le

/-- Upper bound `noisyTRRadiusNext cfg ρ Δ ≤ cfg.ν * Δ` for `0 ≤ Δ` and admissible parameters. -/
theorem noisyTRRadiusNext_le_mul {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {ρ Δ : ℝ} (hΔ : 0 ≤ Δ) : noisyTRRadiusNext cfg ρ Δ ≤ cfg.ν * Δ := by
  rw [noisyTRRadiusNext_def]
  have hdiv_le : Δ / cfg.ν ≤ Δ := div_le_self hΔ hcfg.one_lt_ν.le
  have hle_mul : Δ ≤ cfg.ν * Δ := le_mul_of_one_le_left hΔ hcfg.one_lt_ν.le
  split_ifs
  · exact hdiv_le.trans hle_mul
  · exact le_rfl
  · exact hle_mul

/-- Positivity preservation for `noisyTRRadiusNext` under admissible parameters. -/
theorem noisyTRRadiusNext_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {ρ Δ : ℝ} (hΔ : 0 < Δ) : 0 < noisyTRRadiusNext cfg ρ Δ := by
  rw [noisyTRRadiusNext_def]
  split_ifs
  · exact div_pos hΔ hcfg.ν_pos
  · exact mul_pos hcfg.ν_pos hΔ
  · exact hΔ

/-- Next iterate given by the noisy trust-region step-acceptance test. -/
noncomputable def noisyTRPointNext {E : Type*} [Add E] (cfg : NoisyTrustRegionParams)
    (ρ : ℝ) (x p : E) : E :=
  if cfg.c₀ < ρ then x + p else x

/-- Definitional equality unfolding `Optimization.noisyTRPointNext`. -/
theorem noisyTRPointNext_def {E : Type*} [Add E] (cfg : NoisyTrustRegionParams)
    (ρ : ℝ) (x p : E) : noisyTRPointNext cfg ρ x p = if cfg.c₀ < ρ then x + p else x := rfl

/-- When `cfg.c₀ < ρ`, the step `p` is accepted (`noisyTRPointNext cfg ρ x p = x + p`). -/
theorem noisyTRPointNext_of_gt {E : Type*} [Add E] {cfg : NoisyTrustRegionParams}
    {ρ : ℝ} {x p : E} (h : cfg.c₀ < ρ) : noisyTRPointNext cfg ρ x p = x + p := by
  rw [noisyTRPointNext_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- When `ρ ≤ cfg.c₀`, the step `p` is rejected (`noisyTRPointNext cfg ρ x p = x`). -/
theorem noisyTRPointNext_of_le {E : Type*} [Add E] {cfg : NoisyTrustRegionParams}
    {ρ : ℝ} {x p : E} (h : ρ ≤ cfg.c₀) : noisyTRPointNext cfg ρ x p = x := by
  rw [noisyTRPointNext_def, ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_lt.mpr h)]

/-- Trajectory specification for the noisy trust-region method: positive initial radius
`0 < Δ 0`, Cauchy decrease at every step `p k`, and exact radius and point updates driven by
`noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde`. -/
def IsNoisyTrustRegionRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E)
    (B : ℕ → E →L[ℝ] E) (x p : ℕ → E) (Δ : ℕ → ℝ) : Prop :=
  0 < Δ 0 ∧
    ∀ k : ℕ,
      IsCauchyDecrease (B k) (gTilde (x k)) (Δ k) (p k) ∧
        Δ (k + 1) =
          noisyTRRadiusNext cfg
            (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) (Δ k) ∧
        x (k + 1) =
          noisyTRPointNext cfg
            (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) (x k) (p k)

/-- Definitional equality unfolding `Optimization.IsNoisyTrustRegionRun`. -/
theorem isNoisyTrustRegionRun_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E)
    (B : ℕ → E →L[ℝ] E) (x p : ℕ → E) (Δ : ℕ → ℝ) :
    IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ =
      (0 < Δ 0 ∧
        ∀ k : ℕ,
          IsCauchyDecrease (B k) (gTilde (x k)) (Δ k) (p k) ∧
            Δ (k + 1) =
              noisyTRRadiusNext cfg
                (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k))
                (Δ k) ∧
            x (k + 1) =
              noisyTRPointNext cfg
                (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k))
                (x k) (p k)) := rfl

/-- Characterization of `Optimization.IsNoisyTrustRegionRun`. -/
@[simp, grind =]
theorem isNoisyTrustRegionRun_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E)
    (B : ℕ → E →L[ℝ] E) (x p : ℕ → E) (Δ : ℕ → ℝ) :
    IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ ↔
      0 < Δ 0 ∧
        ∀ k : ℕ,
          IsCauchyDecrease (B k) (gTilde (x k)) (Δ k) (p k) ∧
            Δ (k + 1) =
              noisyTRRadiusNext cfg
                (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k))
                (Δ k) ∧
            x (k + 1) =
              noisyTRPointNext cfg
                (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k))
                (x k) (p k) := Iff.rfl

namespace IsNoisyTrustRegionRun

section Invariants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {cfg : NoisyTrustRegionParams} {εf : ℝ} {fTilde : E → ℝ} {gTilde : E → E}
  {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}

/-- Initial trust-region radius `Δ 0` is positive. -/
theorem radius_zero_pos (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) :
    0 < Δ 0 := hrun.1

/-- Step `p k` satisfies Cauchy decrease at every iteration `k`. -/
theorem isCauchyDecrease (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (k : ℕ) :
    IsCauchyDecrease (B k) (gTilde (x k)) (Δ k) (p k) := (hrun.2 k).1

/-- Trust-region radius update at iteration `k`. -/
theorem radius_succ_eq (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (k : ℕ) :
    Δ (k + 1) =
      noisyTRRadiusNext cfg
        (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) (Δ k) :=
  (hrun.2 k).2.1

/-- Iterate point update at iteration `k`. -/
theorem point_succ_eq (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (k : ℕ) :
    x (k + 1) =
      noisyTRPointNext cfg
        (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) (x k) (p k) :=
  (hrun.2 k).2.2

/-- Under admissible parameters, all trust-region radii `Δ k` remain strictly positive. -/
theorem radius_pos (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hcfg : cfg.IsAdmissible) (k : ℕ) : 0 < Δ k := by
  induction k with
  | zero => exact hrun.radius_zero_pos
  | succ k ih =>
    rw [hrun.radius_succ_eq k]
    exact noisyTRRadiusNext_pos hcfg ih

/-- At every iteration `k`, `Δ k / cfg.ν ≤ Δ (k + 1)`. -/
theorem radius_div_le_succ (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hcfg : cfg.IsAdmissible) (k : ℕ) : Δ k / cfg.ν ≤ Δ (k + 1) := by
  rw [hrun.radius_succ_eq k]
  exact noisyTRRadiusNext_ge_div hcfg (hrun.radius_pos hcfg k).le

/-- At every iteration `k`, `Δ (k + 1) ≤ cfg.ν * Δ k`. -/
theorem radius_succ_le_mul (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hcfg : cfg.IsAdmissible) (k : ℕ) : Δ (k + 1) ≤ cfg.ν * Δ k := by
  rw [hrun.radius_succ_eq k]
  exact noisyTRRadiusNext_le_mul hcfg (hrun.radius_pos hcfg k).le

/-- Every step satisfies the trust-region constraint `‖p k‖ ≤ Δ k`. -/
theorem norm_step_le (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (k : ℕ) :
    ‖p k‖ ≤ Δ k := (hrun.isCauchyDecrease k).norm_le

/-- Successive iterates satisfy `‖x (k + 1) - x k‖ ≤ Δ k`. -/
theorem norm_point_succ_sub_le (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (k : ℕ) : ‖x (k + 1) - x k‖ ≤ Δ k := by
  rw [hrun.point_succ_eq k, noisyTRPointNext_def]
  split_ifs
  · simpa only [add_sub_cancel_left] using hrun.norm_step_le k
  · simpa only [sub_self, norm_zero] using (hrun.isCauchyDecrease k).nonneg

/-- Every trust-region radius `Δ k` equals `Δ 0 * cfg.ν ^ m` for some integer `m : ℤ`. -/
theorem exists_int_radius_eq_mul_zpow
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (hcfg : cfg.IsAdmissible)
    (k : ℕ) : ∃ m : ℤ, Δ k = Δ 0 * cfg.ν ^ m := by
  have hν_ne : cfg.ν ≠ 0 := hcfg.ν_pos.ne'
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rw [hrun.radius_succ_eq k, noisyTRRadiusNext_def]
    split_ifs
    · refine ⟨m - 1, ?_⟩
      rw [hm, div_eq_mul_inv, mul_assoc, ← zpow_sub_one₀ hν_ne]
    · refine ⟨m + 1, ?_⟩
      rw [hm, zpow_add_one₀ hν_ne]
      ring
    · exact ⟨m, hm⟩

/-- **Lattice-discreteness radius threshold**: for any `c > 0`, there exists `δ > c` such that
every trust-region radius along the trajectory satisfying `c < Δ k` also satisfies `δ ≤ Δ k`. -/
theorem exists_min_radius_gt_of_pos
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (hcfg : cfg.IsAdmissible)
    {c : ℝ} (hc : 0 < c) : ∃ δ > c, ∀ k : ℕ, c < Δ k → δ ≤ Δ k := by
  have hΔ₀ : 0 < Δ 0 := hrun.radius_zero_pos
  have hν : 1 < cfg.ν := hcfg.one_lt_ν
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  have hex : ∃ m₀ : ℤ, Δ 0 * cfg.ν ^ (m₀ - 1) ≤ c ∧ c < Δ 0 * cfg.ν ^ m₀ := by
    classical
    by_cases hcΔ : c < Δ 0
    · have hne : ∃ n : ℕ, Δ 0 ≤ c * cfg.ν ^ n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Δ 0 / c) hν
        exact ⟨n, (div_lt_iff₀' hc).mp hn |>.le⟩
      let n₀ := Nat.find hne
      have hn₀_spec : Δ 0 ≤ c * cfg.ν ^ n₀ := Nat.find_spec hne
      have hn₀_pos : 0 < n₀ := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        have hle : Δ 0 ≤ c * cfg.ν ^ 0 := h0 ▸ hn₀_spec
        simp only [pow_zero, mul_one] at hle
        linarith
      obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos.ne'
      have hlt_n₀ : n₁ < Nat.find hne := by change n₁ < n₀; omega
      have hn₁_lt : c * cfg.ν ^ n₁ < Δ 0 := lt_of_not_ge (Nat.find_min hne hlt_n₀)
      refine ⟨-(n₁ : ℤ), ?_, ?_⟩
      · have hneg : (-(n₁ : ℤ) - 1) = -((n₀ : ℤ)) := by omega
        rw [hneg, zpow_neg, zpow_natCast, mul_inv_le_iff₀ (pow_pos hν_pos n₀)]
        exact hn₀_spec
      · rw [zpow_neg, zpow_natCast, lt_mul_inv_iff₀ (pow_pos hν_pos n₁)]
        exact hn₁_lt
    · have hne : ∃ n : ℕ, c < Δ 0 * cfg.ν ^ n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / Δ 0) hν
        exact ⟨n, by rwa [div_lt_iff₀' hΔ₀] at hn⟩
      let n₀ := Nat.find hne
      have hn₀_spec : c < Δ 0 * cfg.ν ^ n₀ := Nat.find_spec hne
      have hn₀_pos : 0 < n₀ := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        have hlt : c < Δ 0 * cfg.ν ^ 0 := h0 ▸ hn₀_spec
        simp only [pow_zero, mul_one] at hlt
        exact absurd hlt hcΔ
      obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos.ne'
      have hlt_n₀ : n₁ < Nat.find hne := by change n₁ < n₀; omega
      have hn₁_le : Δ 0 * cfg.ν ^ n₁ ≤ c := le_of_not_gt (Nat.find_min hne hlt_n₀)
      refine ⟨(n₀ : ℤ), ?_, ?_⟩
      · have hsub : ((n₀ : ℤ) - 1) = (n₁ : ℤ) := by omega
        rwa [hsub, zpow_natCast]
      · rwa [zpow_natCast]
  obtain ⟨m₀, hm₀_le, hc_lt⟩ := hex
  refine ⟨Δ 0 * cfg.ν ^ m₀, hc_lt, fun k hk ↦ ?_⟩
  obtain ⟨m, hm⟩ := hrun.exists_int_radius_eq_mul_zpow hcfg k
  have hm_ge : m₀ ≤ m := by
    by_contra! hm_lt
    have hm_le : m ≤ m₀ - 1 := Int.le_sub_one_of_lt hm_lt
    have hpow : cfg.ν ^ m ≤ cfg.ν ^ (m₀ - 1) := zpow_le_zpow_right₀ hν.le hm_le
    have hle_c : Δ k ≤ c := by
      rw [hm]
      exact (mul_le_mul_of_nonneg_left hpow hΔ₀.le).trans hm₀_le
    linarith
  rw [hm]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hν.le hm_ge) hΔ₀.le

end Invariants

end IsNoisyTrustRegionRun

end Algorithm

/-! ### Constructive Algorithm 1 rollout -/

section Rollout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constructive state-pair `(x k, Δ k)` rollout of the noisy trust-region method driven by an
abstract subproblem solver `solve k x Δ`. -/
noncomputable def noisyTRIter (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) :
    ℕ → E × ℝ
  | 0 => (x₀, Δ₀)
  | k + 1 =>
    let st := noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ k
    let p := solve k st.1 st.2
    let ρ := noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) st.1 p
    (noisyTRPointNext cfg ρ st.1 p, noisyTRRadiusNext cfg ρ st.2)

/-- Initial state of `Optimization.noisyTRIter`. -/
@[simp, grind =]
theorem noisyTRIter_zero (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) :
    noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ 0 = (x₀, Δ₀) := rfl

/-- Step recurrence for `Optimization.noisyTRIter`. -/
theorem noisyTRIter_succ (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) (k : ℕ) :
    noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ (k + 1) =
      let st := noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ k
      let p := solve k st.1 st.2
      let ρ := noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) st.1 p
      (noisyTRPointNext cfg ρ st.1 p, noisyTRRadiusNext cfg ρ st.2) := rfl

/-- Iterate point sequence `(noisyTRIter ... k).1` produced by the noisy trust-region rollout. -/
noncomputable def noisyTRPoint (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ)
    (k : ℕ) : E :=
  (noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ k).1

/-- Definitional equality unfolding `Optimization.noisyTRPoint`. -/
theorem noisyTRPoint_def (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ)
    (k : ℕ) :
    noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ k =
      (noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ k).1 := rfl

/-- Initial iterate `noisyTRPoint ... 0 = x₀`. -/
@[simp, grind =]
theorem noisyTRPoint_zero (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) :
    noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ 0 = x₀ := rfl

/-- Trust-region radius sequence `(noisyTRIter ... k).2` produced by the rollout. -/
noncomputable def noisyTRRadius (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ)
    (k : ℕ) : ℝ :=
  (noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ k).2

/-- Definitional equality unfolding `Optimization.noisyTRRadius`. -/
theorem noisyTRRadius_def (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ)
    (k : ℕ) :
    noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ k =
      (noisyTRIter cfg εf fTilde gTilde B solve x₀ Δ₀ k).2 := rfl

/-- Initial trust-region radius `noisyTRRadius ... 0 = Δ₀`. -/
@[simp, grind =]
theorem noisyTRRadius_zero (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) :
    noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ 0 = Δ₀ := rfl

/-- Step sequence `solve k (noisyTRPoint ... k) (noisyTRRadius ... k)` produced by the rollout. -/
noncomputable def noisyTRStep (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ)
    (k : ℕ) : E :=
  solve k (noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ k)
    (noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ k)

/-- Definitional equality unfolding `Optimization.noisyTRStep`. -/
theorem noisyTRStep_def (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ)
    (k : ℕ) :
    noisyTRStep cfg εf fTilde gTilde B solve x₀ Δ₀ k =
      solve k (noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ k)
        (noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ k) := rfl

/-- Step recurrence for `Optimization.noisyTRPoint`. -/
theorem noisyTRPoint_succ (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) (k : ℕ) :
    noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ (k + 1) =
      noisyTRPointNext cfg
        (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k)
          (noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ k)
          (noisyTRStep cfg εf fTilde gTilde B solve x₀ Δ₀ k))
        (noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ k)
        (noisyTRStep cfg εf fTilde gTilde B solve x₀ Δ₀ k) := rfl

/-- Step recurrence for `Optimization.noisyTRRadius`. -/
theorem noisyTRRadius_succ (cfg : NoisyTrustRegionParams) (εf : ℝ) (fTilde : E → ℝ)
    (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E) (Δ₀ : ℝ) (k : ℕ) :
    noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ (k + 1) =
      noisyTRRadiusNext cfg
        (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k)
          (noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀ k)
          (noisyTRStep cfg εf fTilde gTilde B solve x₀ Δ₀ k))
        (noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ k) := rfl

/-- Positivity of `noisyTRRadius` along the constructive rollout for admissible parameters and
`0 < Δ₀`. -/
theorem noisyTRRadius_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible) (εf : ℝ)
    (fTilde : E → ℝ) (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E) (x₀ : E)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (k : ℕ) :
    0 < noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀ k := by
  induction k with
  | zero => exact hΔ₀
  | succ k ih =>
    rw [noisyTRRadius_succ]
    exact noisyTRRadiusNext_pos hcfg ih

/-- Any subproblem solver `solve` guaranteeing Cauchy decrease on nonnegative trust-region radii
produces a valid `IsNoisyTrustRegionRun` via `noisyTRIter`. -/
theorem isNoisyTrustRegionRun_noisyTRIter {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    (εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (solve : ℕ → E → ℝ → E)
    (hsolve : ∀ k : ℕ, ∀ y : E, ∀ d : ℝ, 0 ≤ d → IsCauchyDecrease (B k) (gTilde y) d (solve k y d))
    (x₀ : E) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    IsNoisyTrustRegionRun cfg εf fTilde gTilde B
      (noisyTRPoint cfg εf fTilde gTilde B solve x₀ Δ₀)
      (noisyTRStep cfg εf fTilde gTilde B solve x₀ Δ₀)
      (noisyTRRadius cfg εf fTilde gTilde B solve x₀ Δ₀) := by
  refine ⟨hΔ₀, fun k ↦ ⟨?_, noisyTRRadius_succ cfg εf fTilde gTilde B solve x₀ Δ₀ k,
    noisyTRPoint_succ cfg εf fTilde gTilde B solve x₀ Δ₀ k⟩⟩
  exact hsolve k _ _ (noisyTRRadius_pos hcfg εf fTilde gTilde B solve x₀ hΔ₀ k).le

/-- Canonical Cauchy-point instantiation of the noisy trust-region rollout: setting
`solve := fun k y d ↦ cauchyPoint (B k) (gTilde y) d` unconditionally produces an
`IsNoisyTrustRegionRun` for any `0 < Δ₀` and admissible parameters. -/
theorem isNoisyTrustRegionRun_cauchyRollout {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    (εf : ℝ) (fTilde : E → ℝ) (gTilde : E → E) (B : ℕ → E →L[ℝ] E) (x₀ : E) {Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) :
    IsNoisyTrustRegionRun cfg εf fTilde gTilde B
      (noisyTRPoint cfg εf fTilde gTilde B (fun k y d ↦ cauchyPoint (B k) (gTilde y) d) x₀ Δ₀)
      (noisyTRStep cfg εf fTilde gTilde B (fun k y d ↦ cauchyPoint (B k) (gTilde y) d) x₀ Δ₀)
      (noisyTRRadius cfg εf fTilde gTilde B (fun k y d ↦ cauchyPoint (B k) (gTilde y) d) x₀ Δ₀) :=
  isNoisyTrustRegionRun_noisyTRIter hcfg εf fTilde gTilde B
    (fun k y d ↦ cauchyPoint (B k) (gTilde y) d)
    (fun k y _ hd ↦ isCauchyDecrease_cauchyPoint (B k) (gTilde y) hd) x₀ hΔ₀

end Rollout

end Papers.arxiv_2201_00973

end
