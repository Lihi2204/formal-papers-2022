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

public import «Papers».arxiv_2211_12098.TwoDimReflection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Dimensional Min-Max Analysis and Optimal Robin Parameter

Formalization of the optimized two-fracture reflection factor `\widetilde{\rho}(k, p)`, the
equivalence of the truncated and extended min-max problems `\eqref{eq:minmax2}` and
`\eqref{eq:minmax3}`, and Theorem 2 (`\label{theorem1}`) establishing existence and uniqueness of
the optimal Robin parameter `p^*` via equioscillation from Section 3 of Stefano Berrone and Tommaso
Vanzan, *Weak scalability of domain decomposition methods for discrete fracture networks*
(`arXiv:2211.12098`, `Vanzan_mini06.tex`, lines 363–382).

## Main declarations

- **Optimized reflection factor and literal `\coth` correspondence**: `twoFractureRho2DOpt`,
  `twoFractureRho2DOpt_def`, `twoFractureRho2DOpt_eq_mul`, `twoFractureRho2DOpt_zero_eq`,
  `continuous_twoFractureRho2DOpt_fst`, `tendsto_twoFractureRho2DOpt_zero`,
  `continuous_twoFractureRho2DOpt_snd`, `modeFreqFactor1Raw`, `modeFreqFactor2Raw`,
  `twoFractureRho2DRaw`, `twoFractureRho2DRaw_eq_twoFractureRho2DOpt`,
  `tendsto_twoFractureRho2DRaw_zero`.
- **Strict monotonicity of mode frequency factors**: `strictMonoOn_mulCoth_Ici`,
  `strictMonoOn_modeFreqFactor1_Ici`, `strictMonoOn_modeFreqFactor2_Ici`.
- **Mode profile and min-max equivalence**: `twoFractureRho2DOpt_nonneg`,
  `twoFractureRho2DOpt_self`, `strictAntiOn_twoFractureRho2DOpt_Icc_left`,
  `strictMonoOn_twoFractureRho2DOpt_Ici_right`, `twoFractureRho2DOpt_le_max_endpoints`,
  `sSup_twoFractureRho2DOpt_Icc_eq_max`, `sSup_twoFractureRho2DOpt_Icc_pos_eq_max`,
  `sSup_twoFractureRho2DOpt_Icc_pos_eq_right`, `max_rho1D_sSup_Icc_eq_sSup_Icc_zero`,
  `max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero`.
- **Equioscillation and optimal Robin parameter**: `strictMonoOn_twoFractureRho2DOpt_zero_Ici`,
  `strictAntiOn_twoFractureRho2DOpt_kMax_Icc`, `existsUnique_equioscillation_param`,
  `existsUnique_optimal_robin_param`, `existsUnique_optimal_robin_param_raw`,
  `isMinOn_twoFractureRho2DOpt_iff_equioscillation`, `twoFractureRho2DOpt_equioscillation_lt_one`,
  `exists_optimal_robin_param_witness`.

## Source correspondence

- `Vanzan_mini06.tex`, lines 363–376 (`\eqref{eq:minmax2}`–`\eqref{eq:minmax3}`):
  `modeFreqFactor1Raw`, `modeFreqFactor2Raw`, `twoFractureRho2DRaw`,
  `twoFractureRho2DRaw_eq_twoFractureRho2DOpt`, `tendsto_twoFractureRho2DRaw_zero`,
  `twoFractureRho2DOpt`, `twoFractureRho2DOpt_zero_eq`, `tendsto_twoFractureRho2DOpt_zero`,
  `twoFractureRho2DOpt_le_max_endpoints`, `sSup_twoFractureRho2DOpt_Icc_eq_max`,
  `sSup_twoFractureRho2DOpt_Icc_pos_eq_max`, `sSup_twoFractureRho2DOpt_Icc_pos_eq_right`,
  `max_rho1D_sSup_Icc_eq_sSup_Icc_zero`, `max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero`.
- `Vanzan_mini06.tex`, lines 379–382 (Theorem 2, `\label{theorem1}`):
  `existsUnique_equioscillation_param`, `existsUnique_optimal_robin_param`,
  `existsUnique_optimal_robin_param_raw`, `isMinOn_twoFractureRho2DOpt_iff_equioscillation`,
  `twoFractureRho2DOpt_equioscillation_lt_one`, `exists_optimal_robin_param_witness`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Set Topology

/-! ### 1. Optimized Two-Fracture Reflection Factor and Continuous Extension -/

/-- Continuous extension `\widetilde{\rho}(k, p)` of the two-fracture 2D reflection factor with
Robin parameters `s_1^- = f_1(p)` and `s_1^+ = f_2(p)`, defined for all `k, p ∈ ℝ` via the
regularized trace symbols `modeFreqFactor1` and `modeFreqFactor2`. -/
def twoFractureRho2DOpt (L γ₁ γ₂ ν₁ ν₂ k p : ℝ) : ℝ :=
  twoFractureRho2D L γ₁ γ₂ ν₁ ν₂ k (modeFreqFactor1 L γ₁ ν₂ p) (modeFreqFactor2 L γ₂ ν₁ p)

theorem twoFractureRho2DOpt_def (L γ₁ γ₂ ν₁ ν₂ k p : ℝ) :
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p =
      twoFractureRho2D L γ₁ γ₂ ν₁ ν₂ k
        (modeFreqFactor1 L γ₁ ν₂ p) (modeFreqFactor2 L γ₂ ν₁ p) := by
  unfold twoFractureRho2DOpt; rfl

/-- Symmetric factored form of `\widetilde{\rho}(k, p)` grouping matching interface symbols. -/
theorem twoFractureRho2DOpt_eq_mul (L γ₁ γ₂ ν₁ ν₂ k p : ℝ) :
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p =
      ((modeFreqFactor1 L γ₁ ν₂ k - modeFreqFactor1 L γ₁ ν₂ p) /
        (modeFreqFactor1 L γ₁ ν₂ k + modeFreqFactor2 L γ₂ ν₁ p)) *
      ((modeFreqFactor2 L γ₂ ν₁ k - modeFreqFactor2 L γ₂ ν₁ p) /
        (modeFreqFactor2 L γ₂ ν₁ k + modeFreqFactor1 L γ₁ ν₂ p)) := by
  rw [twoFractureRho2DOpt_def, twoFractureRho2D_def, div_mul_div_comm,
    mul_comm (modeFreqFactor2 L γ₂ ν₁ k + modeFreqFactor1 L γ₁ ν₂ p), ← div_mul_div_comm]

/-- At `k = 0`, `\widetilde{\rho}(0, p)` coincides with the 1D reflection factor
`\rho_{1D}(f_1(p), f_2(p))`. -/
theorem twoFractureRho2DOpt_zero_eq {L γ₁ γ₂ : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (ν₁ ν₂ p : ℝ) :
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p =
      twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
        (modeFreqFactor1 L γ₁ ν₂ p) (modeFreqFactor2 L γ₂ ν₁ p) := by
  rw [twoFractureRho2DOpt_def]
  exact twoFractureRho2D_zero hgeom.γ₁_pos.ne' hgeom.L_sub_γ₁_pos.ne'
    hgeom.γ₂_pos.ne' hgeom.L_sub_γ₂_pos.ne'

/-- Continuity of `k ↦ \widetilde{\rho}(k, p)` on all of `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_twoFractureRho2DOpt_fst {L γ₁ γ₂ ν₁ ν₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    Continuous (fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) := by
  have hf1p := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ p
  have hf2p := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ p
  simp_rw [twoFractureRho2DOpt_def, twoFractureRho2D_def]
  refine (((continuous_modeFreqFactor1 L γ₁ ν₂).sub continuous_const).div
    ((continuous_modeFreqFactor2 L γ₂ ν₁).add continuous_const) fun k ↦
      (add_pos (modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ k) hf1p).ne').mul
    (((continuous_modeFreqFactor2 L γ₂ ν₁).sub continuous_const).div
      ((continuous_modeFreqFactor1 L γ₁ ν₂).add continuous_const) fun k ↦
        (add_pos (modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ k) hf2p).ne')

/-- Removable-singularity limit `\lim_{k \to 0} \rho(k, p) = \rho_{1D}(p)`. -/
theorem tendsto_twoFractureRho2DOpt_zero {L γ₁ γ₂ ν₁ ν₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    Tendsto (fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) (𝓝 0)
      (𝓝 (twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
        (modeFreqFactor1 L γ₁ ν₂ p) (modeFreqFactor2 L γ₂ ν₁ p))) := by
  rw [← twoFractureRho2DOpt_zero_eq hgeom ν₁ ν₂ p]
  exact (continuous_twoFractureRho2DOpt_fst hgeom hν₁ hν₂).tendsto 0

/-- Literal hyperbolic-cotangent first mode frequency factor `f_1(k)` for `k ≠ 0`. -/
def modeFreqFactor1Raw (L γ₁ ν₂ k : ℝ) : ℝ :=
  (ν₂ * k * Real.pi / L) *
    (Real.coth (k * Real.pi / L * γ₁) + Real.coth (k * Real.pi / L * (L - γ₁)))

theorem modeFreqFactor1Raw_def (L γ₁ ν₂ k : ℝ) :
    modeFreqFactor1Raw L γ₁ ν₂ k = (ν₂ * k * Real.pi / L) *
      (Real.coth (k * Real.pi / L * γ₁) + Real.coth (k * Real.pi / L * (L - γ₁))) := by
  unfold modeFreqFactor1Raw; rfl

/-- Literal hyperbolic-cotangent second mode frequency factor `f_2(k)` for `k ≠ 0`. -/
def modeFreqFactor2Raw (L γ₂ ν₁ k : ℝ) : ℝ :=
  (ν₁ * k * Real.pi / L) *
    (Real.coth (k * Real.pi / L * γ₂) + Real.coth (k * Real.pi / L * (L - γ₂)))

theorem modeFreqFactor2Raw_def (L γ₂ ν₁ k : ℝ) :
    modeFreqFactor2Raw L γ₂ ν₁ k = (ν₁ * k * Real.pi / L) *
      (Real.coth (k * Real.pi / L * γ₂) + Real.coth (k * Real.pi / L * (L - γ₂))) := by
  unfold modeFreqFactor2Raw; rfl

/-- Literal hyperbolic-cotangent two-fracture 2D reflection factor `\rho(k, p)` with
`s_1^- = f_1(p)` and `s_1^+ = f_2(p)`. -/
def twoFractureRho2DRaw (L γ₁ γ₂ ν₁ ν₂ k p : ℝ) : ℝ :=
  ((modeFreqFactor1Raw L γ₁ ν₂ k - modeFreqFactor1Raw L γ₁ ν₂ p) /
    (modeFreqFactor2Raw L γ₂ ν₁ k + modeFreqFactor1Raw L γ₁ ν₂ p)) *
  ((modeFreqFactor2Raw L γ₂ ν₁ k - modeFreqFactor2Raw L γ₂ ν₁ p) /
    (modeFreqFactor1Raw L γ₁ ν₂ k + modeFreqFactor2Raw L γ₂ ν₁ p))

theorem twoFractureRho2DRaw_def (L γ₁ γ₂ ν₁ ν₂ k p : ℝ) :
    twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k p =
      ((modeFreqFactor1Raw L γ₁ ν₂ k - modeFreqFactor1Raw L γ₁ ν₂ p) /
        (modeFreqFactor2Raw L γ₂ ν₁ k + modeFreqFactor1Raw L γ₁ ν₂ p)) *
      ((modeFreqFactor2Raw L γ₂ ν₁ k - modeFreqFactor2Raw L γ₂ ν₁ p) /
        (modeFreqFactor1Raw L γ₁ ν₂ k + modeFreqFactor2Raw L γ₂ ν₁ p)) := by
  unfold twoFractureRho2DRaw; rfl

private lemma modeFreqFactor1Raw_eq {L γ₁ γ₂ ν₂ k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hk : k ≠ 0) :
    modeFreqFactor1Raw L γ₁ ν₂ k = modeFreqFactor1 L γ₁ ν₂ k := by
  rw [modeFreqFactor1Raw_def, modeFreqFactor1_of_ne_zero hgeom.L_pos.ne' hgeom.γ₁_pos.ne'
    hgeom.L_sub_γ₁_pos.ne' hk]; ring

private lemma modeFreqFactor2Raw_eq {L γ₁ γ₂ ν₁ k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hk : k ≠ 0) :
    modeFreqFactor2Raw L γ₂ ν₁ k = modeFreqFactor2 L γ₂ ν₁ k := by
  rw [modeFreqFactor2Raw_def, modeFreqFactor2_of_ne_zero hgeom.L_pos.ne' hgeom.γ₂_pos.ne'
    hgeom.L_sub_γ₂_pos.ne' hk]; ring

/-- For `k > 0` and `p > 0`, `twoFractureRho2DRaw` equals `twoFractureRho2DOpt`. -/
theorem twoFractureRho2DRaw_eq_twoFractureRho2DOpt {L γ₁ γ₂ ν₁ ν₂ k p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hk : 0 < k) (hp : 0 < p) :
    twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k p = twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p := by
  rw [twoFractureRho2DRaw_def, twoFractureRho2DOpt_def, twoFractureRho2D_def,
    modeFreqFactor1Raw_eq hgeom hk.ne', modeFreqFactor1Raw_eq hgeom hp.ne',
    modeFreqFactor2Raw_eq hgeom hk.ne', modeFreqFactor2Raw_eq hgeom hp.ne']

/-- Literal singularity limit `\lim_{k \to 0^+} \rho(k, p) = \rho_{1D}(p)`. -/
theorem tendsto_twoFractureRho2DRaw_zero {L γ₁ γ₂ ν₁ ν₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hp : 0 < p) :
    Tendsto (fun k ↦ twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k p) (𝓝[>] 0)
      (𝓝 (twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
        (modeFreqFactor1Raw L γ₁ ν₂ p) (modeFreqFactor2Raw L γ₂ ν₁ p))) := by
  rw [modeFreqFactor1Raw_eq hgeom hp.ne', modeFreqFactor2Raw_eq hgeom hp.ne']
  refine ((tendsto_twoFractureRho2DOpt_zero hgeom hν₁ hν₂).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (twoFractureRho2DRaw_eq_twoFractureRho2DOpt hgeom hk hp).symm

/-- Continuity of `p ↦ \widetilde{\rho}(k, p)` on all of `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_twoFractureRho2DOpt_snd {L γ₁ γ₂ ν₁ ν₂ k : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    Continuous (fun p ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) := by
  have hf1k := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ k
  have hf2k := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ k
  simp_rw [twoFractureRho2DOpt_def, twoFractureRho2D_def]
  refine ((continuous_const.sub (continuous_modeFreqFactor1 L γ₁ ν₂)).div
    (continuous_const.add (continuous_modeFreqFactor1 L γ₁ ν₂)) fun p ↦
      (add_pos hf2k (modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ p)).ne').mul
    ((continuous_const.sub (continuous_modeFreqFactor2 L γ₂ ν₁)).div
      (continuous_const.add (continuous_modeFreqFactor2 L γ₂ ν₁)) fun p ↦
        (add_pos hf1k (modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ p)).ne')

/-! ### 2. Strict Monotonicity of `Real.mulCoth` and Mode Frequency Factors -/

private lemma hasDerivAt_mulCoth {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt Real.mulCoth (Real.coth u - u / Real.sinh u ^ 2) u := by
  have h1 : HasDerivAt (fun t ↦ t * Real.coth t)
      (1 * Real.coth u + u * (-1 / Real.sinh u ^ 2)) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_coth hu)
  have heq : Real.mulCoth =ᶠ[𝓝 u] fun t ↦ t * Real.coth t := by
    filter_upwards [isOpen_ne.mem_nhds hu] with t ht
    exact Real.mulCoth_of_ne_zero ht
  convert h1.congr_of_eventuallyEq heq using 1; ring

private lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hmono : StrictMonoOn (fun t ↦ Real.sinh t - t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv, sub_pos]; exact Real.one_lt_cosh.mpr ht.ne'
  have h0 := hmono le_rfl hx.le hx
  dsimp only at h0; rw [Real.sinh_zero, sub_zero, sub_pos] at h0; exact h0

private lemma deriv_mulCoth_pos {u : ℝ} (hu : 0 < u) :
    0 < Real.coth u - u / Real.sinh u ^ 2 := by
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have h2u : 2 * u < Real.sinh (2 * u) := lt_sinh_of_pos (by linarith)
  have h2sh : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := Real.sinh_two_mul u
  have hlt : u < Real.cosh u * Real.sinh u := by linarith
  rw [Real.coth_def, sub_pos, div_lt_div_iff₀ (pow_pos hsh 2) hsh]
  calc u * Real.sinh u < (Real.cosh u * Real.sinh u) * Real.sinh u :=
        mul_lt_mul_of_pos_right hlt hsh
    _ = Real.cosh u * Real.sinh u ^ 2 := by ring

/-- Strict monotonicity of the regularized hyperbolic symbol `Real.mulCoth` on `[0, ∞)`. -/
theorem strictMonoOn_mulCoth_Ici : StrictMonoOn Real.mulCoth (Set.Ici 0) := by
  have hIoi : StrictMonoOn Real.mulCoth (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) Real.continuous_mulCoth.continuousOn ?_
    intro u hu; rw [interior_Ioi] at hu
    rw [(hasDerivAt_mulCoth hu.ne').deriv]; exact deriv_mulCoth_pos hu
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0; rw [Real.mulCoth_zero]; exact Real.one_lt_mulCoth_of_ne_zero hab.ne'
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact hIoi ha_pos (ha_pos.trans hab) hab

private lemma strictAntiOn_mulCoth_div :
    StrictAntiOn (fun u ↦ Real.mulCoth u / u) (Set.Ioi 0) := by
  have heq : Set.EqOn (fun u ↦ Real.mulCoth u / u) Real.coth (Set.Ioi 0) := fun u hu ↦ by
    dsimp only; rw [Real.mulCoth_of_ne_zero hu.ne', mul_div_cancel_left₀ _ hu.ne']
  refine StrictAntiOn.congr (fun a ha b hb hab ↦ ?_) heq.symm
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u hu ↦ (Real.continuousAt_coth hu.ne').continuousWithinAt) ?_ ha hb hab
  intro u hu; rw [interior_Ioi] at hu; rw [(Real.hasDerivAt_coth hu.ne').deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (Real.sinh_pos_iff.mpr hu) 2)

private lemma strictMonoOn_mulCoth_sub_one_div :
    StrictMonoOn (fun u ↦ (Real.mulCoth u - 1) / u) (Set.Ioi 0) := by
  have heq : Set.EqOn (fun u ↦ (Real.mulCoth u - 1) / u)
      (fun u ↦ Real.coth u - u⁻¹) (Set.Ioi 0) := fun u hu ↦ by
    dsimp only; rw [Real.mulCoth_of_ne_zero hu.ne', sub_div, mul_div_cancel_left₀ _ hu.ne', one_div]
  refine StrictMonoOn.congr (fun a ha b hb hab ↦ ?_) heq.symm
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu ↦ ((Real.continuousAt_coth hu.ne').sub (continuousAt_inv₀ hu.ne')).continuousWithinAt)
    ?_ ha hb hab
  intro u hu; rw [interior_Ioi] at hu
  have hd : HasDerivAt (Real.coth - Inv.inv) (-1 / Real.sinh u ^ 2 - -(u ^ 2)⁻¹) u :=
    (Real.hasDerivAt_coth hu.ne').sub (hasDerivAt_inv hu.ne')
  rw [hd.deriv]
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hsq : u ^ 2 < Real.sinh u ^ 2 := by
    rw [sq, sq]; exact mul_self_lt_mul_self hu.le (lt_sinh_of_pos hu)
  have hpos : 0 < (u ^ 2)⁻¹ - 1 / Real.sinh u ^ 2 := by
    rw [one_div, sub_pos, inv_lt_inv₀ (pow_pos hsh 2) (pow_pos hu 2)]; exact hsq
  convert hpos using 1; ring

private lemma wave_arg_nonneg {L c a : ℝ} (hL : 0 < L) (hc : 0 < c) (ha : 0 ≤ a) :
    a * Real.pi / L * c ∈ Set.Ici (0 : ℝ) :=
  mul_nonneg (div_nonneg (mul_nonneg ha Real.pi_pos.le) hL.le) hc.le

private lemma wave_arg_pos {L c a : ℝ} (hL : 0 < L) (hc : 0 < c) (ha : 0 < a) :
    a * Real.pi / L * c ∈ Set.Ioi (0 : ℝ) :=
  mul_pos (div_pos (mul_pos ha Real.pi_pos) hL) hc

private lemma wave_arg_lt {L c a b : ℝ} (hL : 0 < L) (hc : 0 < c) (hab : a < b) :
    a * Real.pi / L * c < b * Real.pi / L * c := by
  have h : 0 < Real.pi / L * c := by positivity
  calc a * Real.pi / L * c = a * (Real.pi / L * c) := by ring
    _ < b * (Real.pi / L * c) := mul_lt_mul_of_pos_right hab h
    _ = b * Real.pi / L * c := by ring

private def symTraceSymbol (L γ ν k : ℝ) : ℝ :=
  ν * (Real.mulCoth (k * Real.pi / L * γ) / γ +
    Real.mulCoth (k * Real.pi / L * (L - γ)) / (L - γ))

private lemma strictMonoOn_symTraceSymbol_Ici {L γ ν : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hLγ : 0 < L - γ) (hν : 0 < ν) :
    StrictMonoOn (symTraceSymbol L γ ν) (Set.Ici 0) := by
  intro a ha b hb hab; dsimp only [symTraceSymbol]
  exact mul_lt_mul_of_pos_left (add_lt_add
    (div_lt_div_of_pos_right (strictMonoOn_mulCoth_Ici
      (wave_arg_nonneg hL hγ ha) (wave_arg_nonneg hL hγ hb) (wave_arg_lt hL hγ hab)) hγ)
    (div_lt_div_of_pos_right (strictMonoOn_mulCoth_Ici
      (wave_arg_nonneg hL hLγ ha) (wave_arg_nonneg hL hLγ hb) (wave_arg_lt hL hLγ hab)) hLγ)) hν

private lemma strictMonoOn_symTraceSymbol_comb {L γ ν : ℝ} {g : ℝ → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hLγ : 0 < L - γ) (hν : 0 < ν)
    (hg : StrictMonoOn g (Set.Ioi 0)) :
    StrictMonoOn (fun p ↦ (ν * Real.pi / L) *
      (g (p * Real.pi / L * γ) + g (p * Real.pi / L * (L - γ)))) (Set.Ioi 0) := by
  intro a ha b hb hab; dsimp only
  exact mul_lt_mul_of_pos_left (add_lt_add
    (hg (wave_arg_pos hL hγ ha) (wave_arg_pos hL hγ hb) (wave_arg_lt hL hγ hab))
    (hg (wave_arg_pos hL hLγ ha) (wave_arg_pos hL hLγ hb) (wave_arg_lt hL hLγ hab))) (by positivity)

private lemma strictAntiOn_symTraceSymbol_div {L γ ν : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hLγ : 0 < L - γ) (hν : 0 < ν) :
    StrictAntiOn (fun p ↦ symTraceSymbol L γ ν p / p) (Set.Ioi 0) := by
  have heq : Set.EqOn (fun p ↦ symTraceSymbol L γ ν p / p)
      (fun p ↦ (ν * Real.pi / L) *
        (Real.mulCoth (p * Real.pi / L * γ) / (p * Real.pi / L * γ) +
          Real.mulCoth (p * Real.pi / L * (L - γ)) / (p * Real.pi / L * (L - γ))))
      (Set.Ioi 0) := fun p hp ↦ by
    dsimp only [symTraceSymbol]; field_simp [hL.ne', hγ.ne', hLγ.ne', hp.ne', Real.pi_ne_zero]
  refine StrictAntiOn.congr (fun a ha b hb hab ↦ ?_) heq.symm
  exact mul_lt_mul_of_pos_left (add_lt_add
    (strictAntiOn_mulCoth_div
      (wave_arg_pos hL hγ ha) (wave_arg_pos hL hγ hb) (wave_arg_lt hL hγ hab))
    (strictAntiOn_mulCoth_div
      (wave_arg_pos hL hLγ ha) (wave_arg_pos hL hLγ hb) (wave_arg_lt hL hLγ hab))) (by positivity)

private lemma strictMonoOn_symTraceSymbol_sub_zero_div {L γ ν : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hLγ : 0 < L - γ) (hν : 0 < ν) :
    StrictMonoOn (fun p ↦ (symTraceSymbol L γ ν p - symTraceSymbol L γ ν 0) / p)
      (Set.Ioi 0) := by
  have heq : Set.EqOn (fun p ↦ (symTraceSymbol L γ ν p - symTraceSymbol L γ ν 0) / p)
      (fun p ↦ (ν * Real.pi / L) *
        ((Real.mulCoth (p * Real.pi / L * γ) - 1) / (p * Real.pi / L * γ) +
          (Real.mulCoth (p * Real.pi / L * (L - γ)) - 1) / (p * Real.pi / L * (L - γ))))
      (Set.Ioi 0) := fun p hp ↦ by
    dsimp only [symTraceSymbol]; simp only [zero_mul, zero_div, Real.mulCoth_zero]
    field_simp [hL.ne', hγ.ne', hLγ.ne', hp.ne', Real.pi_ne_zero]; ring
  exact StrictMonoOn.congr
    (strictMonoOn_symTraceSymbol_comb hL hγ hLγ hν strictMonoOn_mulCoth_sub_one_div) heq.symm

/-- Strict monotonicity of the first mode frequency factor `k ↦ f_1(k)` on `[0, ∞)`. -/
theorem strictMonoOn_modeFreqFactor1_Ici {L γ₁ γ₂ ν₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₂ : 0 < ν₂) :
    StrictMonoOn (modeFreqFactor1 L γ₁ ν₂) (Set.Ici 0) :=
  StrictMonoOn.congr
    (strictMonoOn_symTraceSymbol_Ici hgeom.L_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂)
    fun k _ ↦ (modeFreqFactor1_def L γ₁ ν₂ k).symm

/-- Strict monotonicity of the second mode frequency factor `k ↦ f_2(k)` on `[0, ∞)`. -/
theorem strictMonoOn_modeFreqFactor2_Ici {L γ₁ γ₂ ν₁ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) :
    StrictMonoOn (modeFreqFactor2 L γ₂ ν₁) (Set.Ici 0) :=
  StrictMonoOn.congr
    (strictMonoOn_symTraceSymbol_Ici hgeom.L_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁)
    fun k _ ↦ (modeFreqFactor2_def L γ₂ ν₁ k).symm

/-! ### 3. Mode Profile of `\widetilde{\rho}(k, p)` and Min-Max Equivalence -/

private lemma div_lt_div_nonneg {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    a / d < b / c := by
  rw [div_lt_div_iff₀ (hc.trans hcd) hc]; nlinarith

private lemma strictAntiOn_rev_ratio_prod {f g : ℝ → ℝ} {A B T : ℝ}
    (hf : StrictMonoOn f (Set.Ici 0)) (hg : StrictMonoOn g (Set.Ici 0))
    (hfT : f T ≤ A) (hgT : g T ≤ B) (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    StrictAntiOn (fun x ↦ ((A - f x) / (f x + B)) * ((B - g x) / (g x + A))) (Set.Icc 0 T) := by
  intro x₁ hx₁ x₂ hx₂ hx12; dsimp only
  have hf12 := hf hx₁.1 hx₂.1 hx12
  have hf2T := (hf.monotoneOn hx₂.1 (hx₂.1.trans hx₂.2) hx₂.2).trans hfT
  have hg12 := hg hx₁.1 hx₂.1 hx12
  have hg2T := (hg.monotoneOn hx₂.1 (hx₂.1.trans hx₂.2) hx₂.2).trans hgT
  have ha := div_lt_div_nonneg (sub_nonneg.mpr hf2T) (sub_lt_sub_left hf12 A)
    (add_pos (hf_pos x₁) ((hg_pos T).trans_le hgT)) (add_lt_add_left hf12 B)
  have hb := div_lt_div_nonneg (sub_nonneg.mpr hg2T) (sub_lt_sub_left hg12 B)
    (add_pos (hg_pos x₁) ((hf_pos T).trans_le hfT)) (add_lt_add_left hg12 A)
  exact mul_lt_mul'' ha hb
    (div_nonneg (sub_nonneg.mpr hf2T) (add_pos (hf_pos x₂) ((hg_pos T).trans_le hgT)).le)
    (div_nonneg (sub_nonneg.mpr hg2T) (add_pos (hg_pos x₂) ((hf_pos T).trans_le hfT)).le)

/-- Exact vanishing `\widetilde{\rho}(p, p) = 0` at the diagonal mode `k = p`. -/
@[simp]
theorem twoFractureRho2DOpt_self (L γ₁ γ₂ ν₁ ν₂ p : ℝ) :
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ p p = 0 := by
  simp [twoFractureRho2DOpt_eq_mul]

/-- Strict decrease of `k ↦ \widetilde{\rho}(k, p)` on `[0, p]`. -/
theorem strictAntiOn_twoFractureRho2DOpt_Icc_left {L γ₁ γ₂ ν₁ ν₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    StrictAntiOn (fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) (Set.Icc 0 p) := by
  refine StrictAntiOn.congr
    (strictAntiOn_rev_ratio_prod (strictMonoOn_modeFreqFactor1_Ici hgeom hν₂)
      (strictMonoOn_modeFreqFactor2_Ici hgeom hν₁) le_rfl le_rfl
      (modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂)
      (modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁)) ?_
  intro k _; dsimp only; rw [twoFractureRho2DOpt_eq_mul]; ring

private lemma sub_div_add_lt {x₁ x₂ A B : ℝ}
    (hAB : 0 < A + B) (hx₁ : 0 < x₁ + B) (hx12 : x₁ < x₂) :
    (x₁ - A) / (x₁ + B) < (x₂ - A) / (x₂ + B) := by
  have hx₂ : 0 < x₂ + B := by linarith
  have hnum := div_lt_div_of_pos_left hAB hx₁ (add_lt_add_left hx12 B)
  have h1 : (x₁ - A) / (x₁ + B) = 1 - (A + B) / (x₁ + B) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hx₁.ne']; ring
  have h2 : (x₂ - A) / (x₂ + B) = 1 - (A + B) / (x₂ + B) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hx₂.ne']; ring
  linarith

/-- Strict increase of `k ↦ \widetilde{\rho}(k, p)` on `[p, ∞)` for `0 ≤ p`. -/
theorem strictMonoOn_twoFractureRho2DOpt_Ici_right {L γ₁ γ₂ ν₁ ν₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hp : 0 ≤ p) :
    StrictMonoOn (fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) (Set.Ici p) := by
  intro k₁ hk₁ k₂ hk₂ hk12; dsimp only
  rw [twoFractureRho2DOpt_eq_mul, twoFractureRho2DOpt_eq_mul]
  have hf1_mono := strictMonoOn_modeFreqFactor1_Ici hgeom hν₂
  have hf2_mono := strictMonoOn_modeFreqFactor2_Ici hgeom hν₁
  have hf1_pk1 := hf1_mono.monotoneOn hp (hp.trans hk₁) hk₁
  have hf2_pk1 := hf2_mono.monotoneOn hp (hp.trans hk₁) hk₁
  have hf1_k1_pos := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ k₁
  have hf2_k1_pos := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ k₁
  have hf1_p_pos := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ p
  have hf2_p_pos := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ p
  exact mul_lt_mul''
    (sub_div_add_lt (add_pos hf1_p_pos hf2_p_pos) (add_pos hf1_k1_pos hf2_p_pos)
      (hf1_mono (hp.trans hk₁) (hp.trans hk₂) hk12))
    (sub_div_add_lt (add_pos hf2_p_pos hf1_p_pos) (add_pos hf2_k1_pos hf1_p_pos)
      (hf2_mono (hp.trans hk₁) (hp.trans hk₂) hk12))
    (div_nonneg (sub_nonneg.mpr hf1_pk1) (add_pos hf1_k1_pos hf2_p_pos).le)
    (div_nonneg (sub_nonneg.mpr hf2_pk1) (add_pos hf2_k1_pos hf1_p_pos).le)

/-- Nonnegativity `\widetilde{\rho}(k, p) ≥ 0` for all `0 ≤ k` and `0 ≤ p`. -/
theorem twoFractureRho2DOpt_nonneg {L γ₁ γ₂ ν₁ ν₂ k p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hk : 0 ≤ k) (hp : 0 ≤ p) :
    0 ≤ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p := by
  rcases le_or_gt k p with hkp | hpk
  · by_cases hp0 : p = 0
    · subst hp0; have hk0 : k = 0 := le_antisymm hkp hk; subst hk0; simp
    · rw [← twoFractureRho2DOpt_self L γ₁ γ₂ ν₁ ν₂ p]
      exact (strictAntiOn_twoFractureRho2DOpt_Icc_left hgeom hν₁ hν₂).antitoneOn
        ⟨hk, hkp⟩ ⟨hp, le_rfl⟩ hkp
  · rw [← twoFractureRho2DOpt_self L γ₁ γ₂ ν₁ ν₂ p]
    exact (strictMonoOn_twoFractureRho2DOpt_Ici_right hgeom hν₁ hν₂ hp).monotoneOn
      le_rfl hpk.le hpk.le

private lemma rho2DOpt_le_max_Icc {L γ₁ γ₂ ν₁ ν₂ k p a b : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hk : k ∈ Set.Icc a b) :
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p ≤
      max (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ a p)
        (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ b p) := by
  rcases le_or_gt k p with hkp | hpk
  · apply le_max_of_le_left
    by_cases hp0 : p = 0
    · subst hp0; have hka : k = a := le_antisymm (hkp.trans ha) hk.1; subst hka; exact le_rfl
    · exact (strictAntiOn_twoFractureRho2DOpt_Icc_left hgeom hν₁ hν₂).antitoneOn
        ⟨ha, hk.1.trans hkp⟩ ⟨ha.trans hk.1, hkp⟩ hk.1
  · apply le_max_of_le_right
    exact (strictMonoOn_twoFractureRho2DOpt_Ici_right hgeom hν₁ hν₂ hp).monotoneOn
      hpk.le (hpk.le.trans hk.2) hk.2

private lemma sSup_rho2DOpt_Icc_eq_max {L γ₁ γ₂ ν₁ ν₂ p a b : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc a b) =
      max (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ a p)
        (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ b p) := by
  set S := (fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc a b
  have hne : S.Nonempty := ⟨_, a, ⟨le_rfl, hab⟩, rfl⟩
  have hbdd : BddAbove S :=
    ⟨_, by rintro _ ⟨k, hk, rfl⟩; exact rho2DOpt_le_max_Icc hgeom hν₁ hν₂ hp ha hk⟩
  refine le_antisymm (csSup_le hne ?_) (max_le ?_ ?_)
  · rintro _ ⟨k, hk, rfl⟩; exact rho2DOpt_le_max_Icc hgeom hν₁ hν₂ hp ha hk
  · exact le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  · exact le_csSup hbdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩

/-- On `[0, kMax]`, `\widetilde{\rho}(k, p)` attains its maximum at one of the endpoints `0` or
`kMax`. -/
theorem twoFractureRho2DOpt_le_max_endpoints {L γ₁ γ₂ ν₁ ν₂ k p kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hp : 0 ≤ p)
    (hk : k ∈ Set.Icc 0 kMax) :
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p ≤
      max (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p)
        (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p) :=
  rho2DOpt_le_max_Icc hgeom hν₁ hν₂ hp le_rfl hk

/-- Exact supremum formula `\sup_{k \in [0, kMax]} \widetilde{\rho}(k, p) =
\max\{\widetilde{\rho}(0, p), \widetilde{\rho}(kMax, p)\}` for `0 ≤ p` and `0 ≤ kMax`. -/
theorem sSup_twoFractureRho2DOpt_Icc_eq_max {L γ₁ γ₂ ν₁ ν₂ p kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hp : 0 ≤ p) (hkMax : 0 ≤ kMax) :
    sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc 0 kMax) =
      max (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p)
        (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p) :=
  sSup_rho2DOpt_Icc_eq_max hgeom hν₁ hν₂ hp le_rfl hkMax

/-- On any positive subinterval `[kMin, kMax]` with `0 < kMin ≤ kMax`, the supremum over
`[kMin, kMax]` equals `\max\{\widetilde{\rho}(kMin, p), \widetilde{\rho}(kMax, p)\}`. -/
theorem sSup_twoFractureRho2DOpt_Icc_pos_eq_max {L γ₁ γ₂ ν₁ ν₂ p kMin kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hp : 0 ≤ p) (hkMin : 0 < kMin) (hkMinMax : kMin ≤ kMax) :
    sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax) =
      max (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMin p)
        (twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p) :=
  sSup_rho2DOpt_Icc_eq_max hgeom hν₁ hν₂ hp hkMin.le hkMinMax

/-- When `\widetilde{\rho}(kMin, p) ≤ \widetilde{\rho}(kMax, p)`, the supremum over
`[kMin, kMax]` simplifies to `\widetilde{\rho}(kMax, p)`. -/
theorem sSup_twoFractureRho2DOpt_Icc_pos_eq_right {L γ₁ γ₂ ν₁ ν₂ p kMin kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hp : 0 ≤ p) (hkMin : 0 < kMin) (hkMinMax : kMin ≤ kMax)
    (hend : twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMin p ≤
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p) :
    sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax) =
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p := by
  rw [sSup_twoFractureRho2DOpt_Icc_pos_eq_max hgeom hν₁ hν₂ hp hkMin hkMinMax, max_eq_right hend]

/-- Direct equivalence of the truncated min-max objective `\eqref{eq:minmax2}` (with lower mode
cutoff `kMin > 0`, such as `kMin = \pi / L`) and the extended min-max objective `\eqref{eq:minmax3}`
on `[0, kMax]` for every `p ≥ 0`. -/
theorem max_rho1D_sSup_Icc_eq_sSup_Icc_zero {L γ₁ γ₂ ν₁ ν₂ p kMin kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hp : 0 ≤ p) (hkMin : 0 < kMin) (hkMinMax : kMin ≤ kMax) :
    max (twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
        (modeFreqFactor1 L γ₁ ν₂ p) (modeFreqFactor2 L γ₂ ν₁ p))
      (sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax)) =
    sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc 0 kMax) := by
  rw [← twoFractureRho2DOpt_zero_eq hgeom ν₁ ν₂ p,
    sSup_twoFractureRho2DOpt_Icc_eq_max hgeom hν₁ hν₂ hp (hkMin.le.trans hkMinMax),
    sSup_twoFractureRho2DOpt_Icc_pos_eq_max hgeom hν₁ hν₂ hp hkMin hkMinMax]
  refine le_antisymm
    (max_le (le_max_left _ _) (max_le
      (twoFractureRho2DOpt_le_max_endpoints hgeom hν₁ hν₂ hp ⟨hkMin.le, hkMinMax⟩)
      (le_max_right _ _)))
    (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))

/-- Equivalence of the literal `\coth` min-max objective `\eqref{eq:minmax2}` and the extended
min-max objective `\eqref{eq:minmax3}` for `p > 0`. -/
theorem max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero {L γ₁ γ₂ ν₁ ν₂ p kMin kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hp : 0 < p) (hkMin : 0 < kMin) (hkMinMax : kMin ≤ kMax) :
    max (twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
        (modeFreqFactor1Raw L γ₁ ν₂ p) (modeFreqFactor2Raw L γ₂ ν₁ p))
      (sSup ((fun k ↦ twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax)) =
    sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc 0 kMax) := by
  have himg : (fun k ↦ twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax =
      (fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax :=
    Set.image_congr fun k hk ↦
      twoFractureRho2DRaw_eq_twoFractureRho2DOpt hgeom (hkMin.trans_le hk.1) hp
  rw [modeFreqFactor1Raw_eq hgeom hp.ne', modeFreqFactor2Raw_eq hgeom hp.ne', himg]
  exact max_rho1D_sSup_Icc_eq_sSup_Icc_zero hgeom hν₁ hν₂ hp.le hkMin hkMinMax

/-! ### 4. Equioscillation and Theorem 2: Unique Optimal Robin Parameter -/

private lemma ratio_sub_zero_lt {f g : ℝ → ℝ} {p₁ p₂ : ℝ}
    (hp1 : 0 < p₁) (hp12 : p₁ < p₂) (hf0 : 0 < f 0) (hf01 : f 0 ≤ f p₁) (hg2 : 0 < g p₂)
    (hf_sub : (f p₁ - f 0) / p₁ < (f p₂ - f 0) / p₂) (hg_div : g p₂ / p₂ < g p₁ / p₁) :
    (f p₁ - f 0) / (f 0 + g p₁) < (f p₂ - f 0) / (f 0 + g p₂) := by
  have hp2 : 0 < p₂ := hp1.trans hp12
  have h1 : ∀ q : ℝ, 0 < q → (f q - f 0) / (f 0 + g q) =
      ((f q - f 0) / q) / (f 0 / q + g q / q) := fun q hq ↦ by
    rw [← add_div, div_div_div_cancel_right₀ hq.ne']
  rw [h1 p₁ hp1, h1 p₂ hp2]
  exact div_lt_div_nonneg (div_nonneg (sub_nonneg.mpr hf01) hp1.le) hf_sub
    (add_pos (div_pos hf0 hp2) (div_pos hg2 hp2))
    (add_lt_add (div_lt_div_of_pos_left hf0 hp1 hp12) hg_div)

/-- Strict increase of the zero-mode reflection factor `p ↦ \widetilde{\rho}(0, p)` on `[0, ∞)`. -/
theorem strictMonoOn_twoFractureRho2DOpt_zero_Ici {L γ₁ γ₂ ν₁ ν₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    StrictMonoOn (fun p ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp12; dsimp only
  rw [twoFractureRho2DOpt_eq_mul, twoFractureRho2DOpt_eq_mul]
  have hf1_m := strictMonoOn_modeFreqFactor1_Ici hgeom hν₂
  have hf2_m := strictMonoOn_modeFreqFactor2_Ici hgeom hν₁
  have hf1_01 := hf1_m.monotoneOn le_rfl hp₁ hp₁; have hf1_12 := hf1_m hp₁ hp₂ hp12
  have hf2_01 := hf2_m.monotoneOn le_rfl hp₁ hp₁; have hf2_12 := hf2_m hp₁ hp₂ hp12
  have h10 := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ 0
  have h20 := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ 0
  have h11 := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ p₁
  have h21 := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ p₁
  have h12 := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ p₂
  have h22 := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ p₂
  by_cases hp10 : p₁ = 0
  · subst hp10; simp only [sub_self, zero_div, zero_mul]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (add_pos h10 h22))
      (div_neg_of_neg_of_pos (by linarith) (add_pos h20 h12))
  · have hp1p : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm hp10); have hp2p : 0 < p₂ := hp1p.trans hp12
    have h1s : modeFreqFactor1 L γ₁ ν₂ = symTraceSymbol L γ₁ ν₂ :=
      funext fun k ↦ modeFreqFactor1_def L γ₁ ν₂ k
    have h2s : modeFreqFactor2 L γ₂ ν₁ = symTraceSymbol L γ₂ ν₁ :=
      funext fun k ↦ modeFreqFactor2_def L γ₂ ν₁ k
    simp only [h1s, h2s] at h10 h20 h11 h21 h12 h22 hf1_01 hf2_01 ⊢
    have hmul := mul_lt_mul''
      (ratio_sub_zero_lt hp1p hp12 h10 hf1_01 h22
        (strictMonoOn_symTraceSymbol_sub_zero_div hgeom.L_pos hgeom.γ₁_pos
          hgeom.L_sub_γ₁_pos hν₂ hp1p hp2p hp12)
        (strictAntiOn_symTraceSymbol_div hgeom.L_pos hgeom.γ₂_pos
          hgeom.L_sub_γ₂_pos hν₁ hp1p hp2p hp12))
      (ratio_sub_zero_lt hp1p hp12 h20 hf2_01 h12
        (strictMonoOn_symTraceSymbol_sub_zero_div hgeom.L_pos hgeom.γ₂_pos
          hgeom.L_sub_γ₂_pos hν₁ hp1p hp2p hp12)
        (strictAntiOn_symTraceSymbol_div hgeom.L_pos hgeom.γ₁_pos
          hgeom.L_sub_γ₁_pos hν₂ hp1p hp2p hp12))
      (div_nonneg (sub_nonneg.mpr hf1_01) (add_pos h10 h21).le)
      (div_nonneg (sub_nonneg.mpr hf2_01) (add_pos h20 h11).le)
    convert hmul using 1 <;> ring

/-- Strict decrease of the cutoff-mode reflection factor `p ↦ \widetilde{\rho}(kMax, p)` on
`[0, kMax]`. -/
theorem strictAntiOn_twoFractureRho2DOpt_kMax_Icc {L γ₁ γ₂ ν₁ ν₂ kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    StrictAntiOn (fun p ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p) (Set.Icc 0 kMax) := by
  refine StrictAntiOn.congr
    (strictAntiOn_rev_ratio_prod (strictMonoOn_modeFreqFactor1_Ici hgeom hν₂)
      (strictMonoOn_modeFreqFactor2_Ici hgeom hν₁) le_rfl le_rfl
      (modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂)
      (modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁)) ?_
  intro p _; dsimp only; rw [twoFractureRho2DOpt_eq_mul]; ring

private lemma rho_kMax_zero_pos {L γ₁ γ₂ ν₁ ν₂ kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hkMax : 0 < kMax) :
    0 < twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax 0 := by
  have h := strictMonoOn_twoFractureRho2DOpt_Ici_right hgeom hν₁ hν₂ le_rfl le_rfl hkMax.le hkMax
  dsimp only at h; rwa [twoFractureRho2DOpt_self] at h

private lemma rho_zero_kMax_pos {L γ₁ γ₂ ν₁ ν₂ kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hkMax : 0 < kMax) :
    0 < twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 kMax := by
  have h := strictMonoOn_twoFractureRho2DOpt_zero_Ici hgeom hν₁ hν₂ le_rfl hkMax.le hkMax
  dsimp only at h; rwa [twoFractureRho2DOpt_self] at h

/-- Existence and uniqueness of the positive equioscillation parameter `p^* ∈ (0, kMax)`
satisfying `\widetilde{\rho}(0, p^*) = \widetilde{\rho}(kMax, p^*)`. -/
theorem existsUnique_equioscillation_param {L γ₁ γ₂ ν₁ ν₂ kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hkMax : 0 < kMax) :
    ∃! pStar : ℝ, 0 < pStar ∧ pStar < kMax ∧
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar =
        twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax pStar := by
  let g : ℝ → ℝ := fun p ↦
    twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p - twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p
  have hg_cont : Continuous g :=
    (continuous_twoFractureRho2DOpt_snd hgeom hν₁ hν₂).sub
      (continuous_twoFractureRho2DOpt_snd hgeom hν₁ hν₂)
  have hg0 : g 0 < 0 := by simp [g, rho_kMax_zero_pos hgeom hν₁ hν₂ hkMax]
  have hgk : 0 < g kMax := by simp [g, rho_zero_kMax_pos hgeom hν₁ hν₂ hkMax]
  obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ :=
    intermediate_value_Icc hkMax.le hg_cont.continuousOn ⟨hg0.le, hgk.le⟩
  have hpStar_pos : 0 < pStar := lt_of_le_of_ne hpStar_mem.1 fun h ↦ by
    rw [← h] at hpStar_eq; linarith
  have hpStar_lt : pStar < kMax := lt_of_le_of_ne hpStar_mem.2 fun h ↦ by
    rw [h] at hpStar_eq; linarith
  have hg_mono : StrictMonoOn g (Set.Icc 0 kMax) := fun a ha b hb hab ↦
    sub_lt_sub ((strictMonoOn_twoFractureRho2DOpt_zero_Ici hgeom hν₁ hν₂)
      (Set.Icc_subset_Ici_self ha) (Set.Icc_subset_Ici_self hb) hab)
      ((strictAntiOn_twoFractureRho2DOpt_kMax_Icc hgeom hν₁ hν₂) ha hb hab)
  refine ⟨pStar, ⟨hpStar_pos, hpStar_lt, sub_eq_zero.mp hpStar_eq⟩, ?_⟩
  rintro p ⟨hp_pos, hp_lt, hp_eq⟩
  exact hg_mono.injOn ⟨hp_pos.le, hp_lt.le⟩ hpStar_mem
    ((sub_eq_zero.mpr hp_eq).trans hpStar_eq.symm)

private lemma equioscillation_lt_kMax {L γ₁ γ₂ ν₁ ν₂ kMax p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hkMax : 0 < kMax)
    (hp : 0 < p) (hequi : twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p =
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p) : p < kMax := by
  by_contra hnot; push Not at hnot
  have hk_lt_0 := strictAntiOn_twoFractureRho2DOpt_Icc_left (p := p) hgeom hν₁ hν₂
    ⟨le_rfl, hp.le⟩ ⟨hkMax.le, hnot⟩ hkMax
  dsimp only at hk_lt_0; linarith

/-- Existence and uniqueness of the positive optimal Robin parameter `p^*` solving the two-fracture
2D min-max problem `\min_{p > 0} \max_{k \in [0, kMax]} \widetilde{\rho}(k, p)`, characterized
uniquely by equioscillation `\widetilde{\rho}(0, p^*) = \widetilde{\rho}(kMax, p^*)`. -/
theorem existsUnique_optimal_robin_param {L γ₁ γ₂ ν₁ ν₂ kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hkMax : 0 < kMax) :
    ∃! pStar : ℝ, 0 < pStar ∧
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar =
        twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax pStar ∧
      ∀ p : ℝ, 0 < p → p ≠ pStar →
        sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k pStar) '' Set.Icc 0 kMax) <
          sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc 0 kMax) := by
  obtain ⟨pStar, ⟨hpStar_pos, hpStar_lt, hequi⟩, huniq_equi⟩ :=
    existsUnique_equioscillation_param hgeom hν₁ hν₂ hkMax
  have hMStar :
      sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k pStar) '' Set.Icc 0 kMax) =
        twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar := by
    rw [sSup_twoFractureRho2DOpt_Icc_eq_max hgeom hν₁ hν₂ hpStar_pos.le hkMax.le, ← hequi, max_self]
  refine ⟨pStar, ⟨hpStar_pos, hequi, ?_⟩, ?_⟩
  · intro p hp_pos hp_ne
    rw [hMStar, sSup_twoFractureRho2DOpt_Icc_eq_max hgeom hν₁ hν₂ hp_pos.le hkMax.le]
    rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · rw [hequi]
      exact lt_max_of_lt_right
        (strictAntiOn_twoFractureRho2DOpt_kMax_Icc hgeom hν₁ hν₂
          ⟨hp_pos.le, hp_lt.le.trans hpStar_lt.le⟩ ⟨hpStar_pos.le, hpStar_lt.le⟩ hp_lt)
    · exact lt_max_of_lt_left
        (strictMonoOn_twoFractureRho2DOpt_zero_Ici hgeom hν₁ hν₂ hpStar_pos.le hp_pos.le hp_gt)
  · rintro p ⟨hp_pos, hp_equi, _⟩
    exact huniq_equi p ⟨hp_pos, equioscillation_lt_kMax hgeom hν₁ hν₂ hkMax hp_pos hp_equi, hp_equi⟩

/-- Existence and uniqueness of the positive optimal Robin parameter `p^*` solving the literal
`\coth` min-max problem `\eqref{eq:minmax2}` for any positive lower mode cutoff `0 < kMin ≤ kMax`
(in particular `kMin = \pi / L`), characterized uniquely by equioscillation
`\widetilde{\rho}(0, p^*) = \widetilde{\rho}(kMax, p^*)`. -/
theorem existsUnique_optimal_robin_param_raw {L γ₁ γ₂ ν₁ ν₂ kMin kMax : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hkMin : 0 < kMin) (hkMinMax : kMin ≤ kMax) :
    ∃! pStar : ℝ, 0 < pStar ∧
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar =
        twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax pStar ∧
      ∀ p : ℝ, 0 < p → p ≠ pStar →
        max (twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
            (modeFreqFactor1Raw L γ₁ ν₂ pStar) (modeFreqFactor2Raw L γ₂ ν₁ pStar))
          (sSup ((fun k ↦ twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k pStar) '' Set.Icc kMin kMax)) <
        max (twoFractureRho1D L γ₁ γ₂ ν₁ ν₂
            (modeFreqFactor1Raw L γ₁ ν₂ p) (modeFreqFactor2Raw L γ₂ ν₁ p))
          (sSup ((fun k ↦ twoFractureRho2DRaw L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc kMin kMax)) := by
  obtain ⟨pStar, ⟨hpStar_pos, hequi, hmin⟩, huniq⟩ :=
    existsUnique_optimal_robin_param hgeom hν₁ hν₂ (hkMin.trans_le hkMinMax)
  refine ⟨pStar, ⟨hpStar_pos, hequi, fun p hp hp_ne ↦ ?_⟩, ?_⟩
  · rw [max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero hgeom hν₁ hν₂ hpStar_pos hkMin hkMinMax,
      max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero hgeom hν₁ hν₂ hp hkMin hkMinMax]
    exact hmin p hp hp_ne
  · rintro p ⟨hp_pos, hp_equi, hp_min⟩
    refine huniq p ⟨hp_pos, hp_equi, fun q hq hq_ne ↦ ?_⟩
    rw [← max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero hgeom hν₁ hν₂ hp_pos hkMin hkMinMax,
      ← max_rho1D_sSup_Icc_raw_eq_sSup_Icc_zero hgeom hν₁ hν₂ hq hkMin hkMinMax]
    exact hp_min q hq hq_ne

/-- Equioscillation characterization of global minimizers for Theorem 2 (`\label{theorem1}`). -/
theorem isMinOn_twoFractureRho2DOpt_iff_equioscillation {L γ₁ γ₂ ν₁ ν₂ kMax p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hkMax : 0 < kMax)
    (hp : 0 < p) :
    IsMinOn (fun q ↦ sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k q) '' Set.Icc 0 kMax))
        (Set.Ioi 0) p ↔
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 p = twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax p := by
  obtain ⟨pOpt, ⟨hpOpt_pos, hequiOpt, hminOpt⟩, _⟩ :=
    existsUnique_optimal_robin_param hgeom hν₁ hν₂ hkMax
  obtain ⟨pEq, ⟨_, _, _⟩, huniqEq⟩ := existsUnique_equioscillation_param hgeom hν₁ hν₂ hkMax
  have hOptEq : pOpt = pEq := huniqEq pOpt
    ⟨hpOpt_pos, equioscillation_lt_kMax hgeom hν₁ hν₂ hkMax hpOpt_pos hequiOpt, hequiOpt⟩
  constructor
  · intro hIsMin
    have hp_eq : p = pOpt := by
      by_contra hne; exact absurd (hIsMin hpOpt_pos) (not_le_of_gt (hminOpt p hp hne))
    exact hp_eq ▸ hequiOpt
  · intro hp_equi q hq
    rw [(huniqEq p ⟨hp, equioscillation_lt_kMax hgeom hν₁ hν₂ hkMax hp hp_equi, hp_equi⟩).trans
      hOptEq.symm]
    by_cases hq_eq : q = pOpt
    · rw [hq_eq]; exact le_rfl
    · exact (hminOpt q hq hq_eq).le

/-- For every `pStar > 0`, the zero-mode reflection factor satisfies
`0 < \widetilde{\rho}(0, p^*) < 1`. -/
theorem twoFractureRho2DOpt_equioscillation_lt_one {L γ₁ γ₂ ν₁ ν₂ pStar : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hpStar : 0 < pStar) :
    0 < twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar ∧
      twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar < 1 := by
  have hf1_0 := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ 0
  have hf2_0 := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ 0
  have hf1_p := modeFreqFactor1_pos hgeom.γ₁_pos hgeom.L_sub_γ₁_pos hν₂ pStar
  have hf2_p := modeFreqFactor2_pos hgeom.γ₂_pos hgeom.L_sub_γ₂_pos hν₁ pStar
  have ha1 : 0 < modeFreqFactor1 L γ₁ ν₂ pStar - modeFreqFactor1 L γ₁ ν₂ 0 :=
    sub_pos.mpr (strictMonoOn_modeFreqFactor1_Ici hgeom hν₂ le_rfl hpStar.le hpStar)
  have ha2 : 0 < modeFreqFactor2 L γ₂ ν₁ pStar - modeFreqFactor2 L γ₂ ν₁ 0 :=
    sub_pos.mpr (strictMonoOn_modeFreqFactor2_Ici hgeom hν₁ le_rfl hpStar.le hpStar)
  have h1 : (modeFreqFactor1 L γ₁ ν₂ pStar - modeFreqFactor1 L γ₁ ν₂ 0) /
      (modeFreqFactor2 L γ₂ ν₁ 0 + modeFreqFactor1 L γ₁ ν₂ pStar) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have h2 : (modeFreqFactor2 L γ₂ ν₁ pStar - modeFreqFactor2 L γ₂ ν₁ 0) /
      (modeFreqFactor1 L γ₁ ν₂ 0 + modeFreqFactor2 L γ₂ ν₁ pStar) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have heq : twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar =
      ((modeFreqFactor1 L γ₁ ν₂ pStar - modeFreqFactor1 L γ₁ ν₂ 0) /
        (modeFreqFactor2 L γ₂ ν₁ 0 + modeFreqFactor1 L γ₁ ν₂ pStar)) *
      ((modeFreqFactor2 L γ₂ ν₁ pStar - modeFreqFactor2 L γ₂ ν₁ 0) /
        (modeFreqFactor1 L γ₁ ν₂ 0 + modeFreqFactor2 L γ₂ ν₁ pStar)) := by
    rw [twoFractureRho2DOpt_def, twoFractureRho2D_def]; ring
  rw [heq]
  refine ⟨mul_pos (div_pos ha1 (by positivity)) (div_pos ha2 (by positivity)), ?_⟩
  calc _ < 1 * ((modeFreqFactor2 L γ₂ ν₁ pStar - modeFreqFactor2 L γ₂ ν₁ 0) /
        (modeFreqFactor1 L γ₁ ν₂ 0 + modeFreqFactor2 L γ₂ ν₁ pStar)) :=
      mul_lt_mul_of_pos_right h1 (div_pos ha2 (by positivity))
    _ = (modeFreqFactor2 L γ₂ ν₁ pStar - modeFreqFactor2 L γ₂ ν₁ 0) /
        (modeFreqFactor1 L γ₁ ν₂ 0 + modeFreqFactor2 L γ₂ ν₁ pStar) := one_mul _
    _ < 1 := h2

/-- Unconditional non-vacuity witness for Theorem 2 (`\label{theorem1}`). -/
theorem exists_optimal_robin_param_witness :
    ∃ (L γ₁ γ₂ ν₁ ν₂ kMax pStar : ℝ),
      IsStaircaseGeom L γ₁ γ₂ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ Real.pi / L < kMax ∧
        0 < pStar ∧ pStar < kMax ∧
        twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar =
          twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ kMax pStar ∧
        0 < twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar ∧
        twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ 0 pStar < 1 ∧
        IsMinOn (fun p ↦ sSup ((fun k ↦ twoFractureRho2DOpt L γ₁ γ₂ ν₁ ν₂ k p) '' Set.Icc 0 kMax))
          (Set.Ioi 0) pStar := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (2 / 3) :=
    (isStaircaseGeom_iff 1 (1 / 3) (2 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨pStar, ⟨hpStar_pos, hpStar_lt, hequi⟩, _⟩ :=
    existsUnique_equioscillation_param hgeom zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 4)
  have hlt := twoFractureRho2DOpt_equioscillation_lt_one hgeom zero_lt_one zero_lt_one hpStar_pos
  exact ⟨1, 1 / 3, 2 / 3, 1, 1, 4, pStar, hgeom, zero_lt_one, zero_lt_one,
    by rw [div_one]; exact Real.pi_lt_four, hpStar_pos, hpStar_lt, hequi, hlt.1, hlt.2,
    (isMinOn_twoFractureRho2DOpt_iff_equioscillation hgeom zero_lt_one zero_lt_one
      (by norm_num : (0 : ℝ) < 4) hpStar_pos).mpr hequi⟩

end

end Papers.arxiv_2211_12098
