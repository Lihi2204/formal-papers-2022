module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Bai, Hui-Ming Wang, Peng Liu, "Robust
   IRS-aided Secrecy Transmission with Location Optimization", arXiv:2207.14575 (v1),
   https://arxiv.org/abs/2207.14575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_14575.SystemModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# IRS Location Optimization via SCA and Worst-Case Eavesdropper Box Projection

This module formalizes the IRS deployment location optimization subproblems in Section III.A
(eqs. (14)–(19), Algorithm 1) and Section IV (eqs. (35)–(38)) of Jiale Bai, Hui-Ming Wang, and
Peng Liu, *Robust IRS-aided Secrecy Transmission with Location Optimization* (`arXiv:2207.14575v1`):

* Exact objective ratio `locationRatioObj`, noise-omitted lower bound, and reciprocal epigraph
  reformulation `locationInvObj` (eqs. (14)–(16)).
* First-order convex Taylor surrogate `scaNormTaylorUpper` for $\|\boldsymbol{\omega}_I -
  \boldsymbol{\omega}_E\|^\rho$ ($\rho \ge 1$, eq. (16d)), bilinear difference-of-squares upper
  surrogate `scaQuadUpper` ($b_1$, eq. (17)), and corrected lower surrogate `scaQuadLower`
  ($b_2$, eq. (18), repairing $a_{IB} - a_{IB}^{(l)} \mapsto a_{IE} - a_{IE}^{(l)}$).
* Conservative inner-approximation feasibility and monotone objective descent for the SCA
  subproblem (eq. (19), Algorithm 1).
* Exact closed-form orthogonal projection `boxClosestPoint` onto the rectangular suspicious
  region $\Omega_E = [x_E^{\min}, x_E^{\max}] \times [y_E^{\min}, y_E^{\max}]$, proving that
  the worst-case eavesdropper location in eq. (38) is uniquely attained at the point in $\Omega_E$
  closest to $\boldsymbol{\omega}_I$ whenever $\boldsymbol{\omega}_I \notin \Omega_E$.

## Main declarations

* `Papers.arxiv_2207_14575.locationRatioObj`, `Papers.arxiv_2207_14575.locationInvObj`,
  `Papers.arxiv_2207_14575.locationRatioObj_ge_noise_free`,
  `Papers.arxiv_2207_14575.locationInvObj_eq_inv_noise_free`,
  `Papers.arxiv_2207_14575.locationInvObj_le_aux`.
* `Papers.arxiv_2207_14575.scaNormTaylorUpper`, `Papers.arxiv_2207_14575.scaQuadUpper`,
  `Papers.arxiv_2207_14575.scaQuadLower`,
  `Papers.arxiv_2207_14575.scaNormTaylorUpper_le_rpow`,
  `Papers.arxiv_2207_14575.mul_le_scaQuadUpper`,
  `Papers.arxiv_2207_14575.scaQuadLower_le_mul`,
  `Papers.arxiv_2207_14575.sca_feasible_implies_aux_feasible`,
  `Papers.arxiv_2207_14575.aux_point_sca_feasible`.
* `Papers.arxiv_2207_14575.clampCoord`, `Papers.arxiv_2207_14575.boxClosestPoint`,
  `Papers.arxiv_2207_14575.boxClosestPoint_mem_planarBox`,
  `Papers.arxiv_2207_14575.euclideanDist_sq_boxClosestPoint_le`,
  `Papers.arxiv_2207_14575.locationRatioObj_boxClosestPoint_le`.

## Source correspondence

* `FINAL_VERSION.tex` (`arXiv:2207.14575v1`):
  * Section III.A (`FINAL_VERSION.tex`, lines 384–451, eqs. (14)–(19), Algorithm 1):
    `locationRatioObj`, `locationInvObj`, `scaNormTaylorUpper`, `scaQuadUpper`, `scaQuadLower`,
    `sca_feasible_implies_aux_feasible`, `aux_point_sca_feasible`.
  * Section IV (`FINAL_VERSION.tex`, lines 688–722, eqs. (35)–(38)): `clampCoord`,
    `boxClosestPoint`, `boxClosestPoint_mem_planarBox`, `euclideanDist_sq_boxClosestPoint_le`,
    `locationRatioObj_boxClosestPoint_le`.

## Formalization Notes

* Equation (18) (`FINAL_VERSION.tex`, line 439) writes the second term of $b_2$
  as $+(a_{IE}^{(l)} + a_{BE}^{(l)})(a_{IB} - a_{IB}^{(l)})$ instead of
  $+(a_{IE}^{(l)} + a_{BE}^{(l)})(a_{IE} - a_{IE}^{(l)})$. Although at the exact expansion center
  $(a_{IE}^{(l)}, a_{BE}^{(l)}, a_{IB}^{(l)})$ this still evaluates to $a_{IE}^{(l)} a_{BE}^{(l)}$,
  away from $a_{IB} = a_{IB}^{(l)}$ it erroneously depends on $a_{IB}$, violating both the lower
  bound $b_2 \le a_{IE} a_{BE}$ and inner-approximation soundness $a_{IB} \le b_2 \implies
  a_{IB} \le a_{IE} a_{BE}$ (`erratum_sca_constraint_20_unsound`) and rejecting feasible points
  even at $a_{IE} = a_{IE}^{(l)}, a_{BE} = a_{BE}^{(l)}$
  (`erratum_sca_constraint_21b_linearization`); replacing $a_{IB} - a_{IB}^{(l)}$ with
  $a_{IE} - a_{IE}^{(l)}$ yields
  $a_{IE} a_{BE} - b_2 = \frac{1}{2}((a_{IE} - a_{IE}^{(l)}) + (a_{BE} - a_{BE}^{(l)}))^2 \ge 0$
  (`scaQuadLower` and `scaQuadLower_le_mul`).
* In Section IV (`locationRatioObj_boxClosestPoint_le`), $\boldsymbol{\omega}_I$ is explicitly
  assumed to satisfy `ω_I ≠ boxClosestPoint xMin xMax yMin yMax ω_I` (i.e.,
  $\boldsymbol{\omega}_I \notin \Omega_E$, consistent with the disjoint boxes in Section V) so
  that $d_{IE} > 0$ and the path-loss model $L_{IE} = L_0 d_{IE}^{-\rho}$ avoids its $d_{IE} = 0$
  singularity.
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_14575

/-! ### 1. Location Objective Ratio and Auxiliary Epigraph Reformulation -/

section ObjectiveAndEpigraph

/-- Stage-1 location optimization ratio objective (eq. (14)):
`(\sigma^2 + \alpha_B L_{AI} L_{IB}) / (\sigma^2 + \alpha_E L_{AI} L_{IE})`. -/
noncomputable def locationRatioObj (σ_sq α_B α_E L_0 ρ_AI ρ : ℝ)
    (ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (σ_sq + α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
    pathLoss L_0 (euclideanDist ω_I ω_B) ρ) /
  (σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
    pathLoss L_0 (euclideanDist ω_I ω_E) ρ)

/-- Definitional unfolding of `locationRatioObj`. -/
theorem locationRatioObj_def (σ_sq α_B α_E L_0 ρ_AI ρ : ℝ)
    (ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)) :
    locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I =
      (σ_sq + α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_B) ρ) /
      (σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_E) ρ) := by rfl

/-- Omitting numerator noise `\sigma^2 ≥ 0` yields the lower bound used in eq. (15). -/
theorem locationRatioObj_ge_noise_free {σ_sq α_B α_E L_0 ρ_AI ρ : ℝ}
    {ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)}
    (hσ : 0 ≤ σ_sq) (hden : 0 < σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
      pathLoss L_0 (euclideanDist ω_I ω_E) ρ) :
    (α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
      pathLoss L_0 (euclideanDist ω_I ω_B) ρ) /
    (σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
      pathLoss L_0 (euclideanDist ω_I ω_E) ρ) ≤
      locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I := by
  rw [locationRatioObj_def]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Reciprocal minimization objective `(\sigma^2 + \alpha_E L_{AI} L_{IE}) /
(\alpha_B L_{AI} L_{IB})` in eq. (15). -/
noncomputable def locationInvObj (σ_sq α_B α_E L_0 ρ_AI ρ : ℝ)
    (ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
    pathLoss L_0 (euclideanDist ω_I ω_E) ρ) /
  (α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
    pathLoss L_0 (euclideanDist ω_I ω_B) ρ)

/-- Definitional unfolding of `locationInvObj`. -/
theorem locationInvObj_def (σ_sq α_B α_E L_0 ρ_AI ρ : ℝ)
    (ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)) :
    locationInvObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I =
      (σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_E) ρ) /
      (α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_B) ρ) := by rfl

/-- `locationInvObj` is the exact multiplicative inverse of the noise-free ratio objective. -/
theorem locationInvObj_eq_inv_noise_free (σ_sq α_B α_E L_0 ρ_AI ρ : ℝ)
    (ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)) :
    locationInvObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I =
      ((α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_B) ρ) /
      (σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_E) ρ))⁻¹ := by
  rw [locationInvObj_def, inv_div]

/-- Exact epigraph lower bound for problem (16): any feasible auxiliary tuple
`(a_{AI}, a_{IB}, a_{IE}, a_{AB}, a_{BE})` satisfies
`locationInvObj ≤ (\sigma^2 / \alpha_B) a_{AB} + (\alpha_E / \alpha_B) a_{BE}`, with equality
when all five auxiliary inequalities are active. -/
theorem locationInvObj_le_aux {σ_sq α_B α_E L_0 ρ_AI ρ : ℝ}
    {ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)}
    {a_AI a_IB a_IE a_AB a_BE : ℝ}
    (hσ : 0 ≤ σ_sq) (hαB : 0 < α_B) (hαE : 0 ≤ α_E) (hL0 : 0 < L_0)
    (hdA : ω_I ≠ ω_A) (hdB : ω_I ≠ ω_B) (hdE : ω_I ≠ ω_E)
    (ha_AI : euclideanDist ω_I ω_A ^ ρ_AI / L_0 ≤ a_AI)
    (ha_IB : euclideanDist ω_I ω_B ^ ρ / L_0 ≤ a_IB)
    (ha_IE : a_IE ≤ euclideanDist ω_I ω_E ^ ρ / L_0)
    (ha_IE_pos : 0 < a_IE)
    (ha_AB : a_AI * a_IB ≤ a_AB)
    (ha_BE : a_IB / a_IE ≤ a_BE) :
    locationInvObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I ≤
      (σ_sq / α_B) * a_AB + (α_E / α_B) * a_BE := by
  have hL_AI : 0 < pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI :=
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdA) ρ_AI
  have hL_IB : 0 < pathLoss L_0 (euclideanDist ω_I ω_B) ρ :=
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdB) ρ
  have hL_IE : 0 < pathLoss L_0 (euclideanDist ω_I ω_E) ρ :=
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdE) ρ
  have hinv_AI : (pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI)⁻¹ ≤ a_AI := by
    have heq : (pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI)⁻¹ =
        euclideanDist ω_I ω_A ^ ρ_AI / L_0 := by
      rw [pathLoss_def, mul_inv, Real.rpow_neg (euclideanDist_nonneg _ _), inv_inv, div_eq_mul_inv]
      ring
    rwa [heq]
  have hinv_IB : (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹ ≤ a_IB := by
    have heq : (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹ =
        euclideanDist ω_I ω_B ^ ρ / L_0 := by
      rw [pathLoss_def, mul_inv, Real.rpow_neg (euclideanDist_nonneg _ _), inv_inv, div_eq_mul_inv]
      ring
    rwa [heq]
  have hinv_IE : a_IE ≤ (pathLoss L_0 (euclideanDist ω_I ω_E) ρ)⁻¹ := by
    have heq : (pathLoss L_0 (euclideanDist ω_I ω_E) ρ)⁻¹ =
        euclideanDist ω_I ω_E ^ ρ / L_0 := by
      rw [pathLoss_def, mul_inv, Real.rpow_neg (euclideanDist_nonneg _ _), inv_inv, div_eq_mul_inv]
      ring
    rwa [heq]
  have hprod1 : (pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI)⁻¹ *
      (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹ ≤ a_AB :=
    (mul_le_mul hinv_AI hinv_IB (inv_nonneg.mpr hL_IB.le)
      ((inv_nonneg.mpr hL_AI.le).trans hinv_AI)).trans ha_AB
  have hquot2 : pathLoss L_0 (euclideanDist ω_I ω_E) ρ *
      (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹ ≤ a_BE := by
    have hle1 : (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹ /
        (pathLoss L_0 (euclideanDist ω_I ω_E) ρ)⁻¹ ≤ a_IB / a_IE :=
      div_le_div₀ ((inv_nonneg.mpr hL_IB.le).trans hinv_IB) hinv_IB ha_IE_pos hinv_IE
    rw [div_inv_eq_mul, mul_comm] at hle1
    exact hle1.trans ha_BE
  have hsplit : locationInvObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I =
      (σ_sq / α_B) * ((pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI)⁻¹ *
        (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹) +
      (α_E / α_B) * (pathLoss L_0 (euclideanDist ω_I ω_E) ρ *
        (pathLoss L_0 (euclideanDist ω_I ω_B) ρ)⁻¹) := by
    rw [locationInvObj_def]
    field_simp [hαB.ne', hL_AI.ne', hL_IB.ne']
  rw [hsplit]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hprod1 (div_nonneg hσ hαB.le))
    (mul_le_mul_of_nonneg_left hquot2 (div_nonneg hαE hαB.le))

end ObjectiveAndEpigraph

/-! ### 2. SCA Convexification Surrogates and Monotone Descent (Eqs. (16)–(19)) -/

section ScaSurrogates

/-- Scalar convexity of `t ↦ t ^ ρ` on `[0, ∞)` for `ρ ≥ 1`:
`a ^ ρ + ρ * a ^ (ρ - 1) * (b - a) ≤ b ^ ρ` for `0 < a` and `0 ≤ b`. -/
private lemma rpow_tangent_le {a b ρ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hρ : 1 ≤ ρ) :
    a ^ ρ + ρ * a ^ (ρ - 1) * (b - a) ≤ b ^ ρ := by
  let f : ℝ → ℝ := fun t ↦ t ^ ρ - a ^ ρ - ρ * a ^ (ρ - 1) * (t - a)
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (ρ * t ^ (ρ - 1) - ρ * a ^ (ρ - 1)) t :=
    fun t ht ↦ by
      have ht0 : t ≠ 0 := ne_of_gt ht
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ρ) (ρ * t ^ (ρ - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0)
      have h2 : HasDerivAt (fun _ : ℝ ↦ a ^ ρ) 0 t := hasDerivAt_const t (a ^ ρ)
      have h3 : HasDerivAt (fun s : ℝ ↦ ρ * a ^ (ρ - 1) * (s - a)) (ρ * a ^ (ρ - 1)) t := by
        simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (ρ * a ^ (ρ - 1))
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hcont : ContinuousOn f (Ici 0) := by
    have hpow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Ici 0) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ ρ)).continuousOn
    fun_prop
  have hfa : f a = 0 := by simp [f]
  rcases le_total a b with hab | hba
  · have hmono : MonotoneOn f (Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha.le)))
        (fun t ht ↦ (hf_deriv t (lt_of_lt_of_le ha (interior_subset ht).1)).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_ge : a ≤ t := (interior_subset ht).1
          have hpow_le : a ^ (ρ - 1) ≤ t ^ (ρ - 1) :=
            Real.rpow_le_rpow ha.le ht_ge (by linarith)
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hpow_le (by linarith)))
    have hle := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    rw [hfa] at hle
    dsimp only [f] at hle
    linarith
  · have hanti : AntitoneOn f (Icc b a) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b a)
        (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hb)))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hf_deriv t (lt_of_le_of_lt hb ht.1)).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_pos : 0 < t := lt_of_le_of_lt hb ht.1
          have hpow_le : t ^ (ρ - 1) ≤ a ^ (ρ - 1) :=
            Real.rpow_le_rpow ht_pos.le ht.2.le (by linarith)
          exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hpow_le (by linarith)))
    have hle := hanti (left_mem_Icc.mpr hba) (right_mem_Icc.mpr hba) hba
    rw [hfa] at hle
    dsimp only [f] at hle
    linarith

/-- First-order Taylor lower surrogate for `‖ω_I - ω_E‖ ^ ρ` at `ω_I_prev` in eq. (16d):
`‖ω_I_prev - ω_E‖ ^ ρ + ρ * (‖ω_I_prev - ω_E‖ ^ 2) ^ (ρ / 2 - 1) *
⟪ω_I_prev - ω_E, ω_I - ω_I_prev⟫`. -/
noncomputable def scaNormTaylorUpper (ρ : ℝ)
    (ω_E ω_I_prev ω_I : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖ω_I_prev - ω_E‖ ^ ρ +
    ρ * (‖ω_I_prev - ω_E‖ ^ 2) ^ (ρ / 2 - 1) *
      inner ℝ (ω_I_prev - ω_E) (ω_I - ω_I_prev)

/-- Definitional unfolding of `scaNormTaylorUpper`. -/
theorem scaNormTaylorUpper_def (ρ : ℝ)
    (ω_E ω_I_prev ω_I : EuclideanSpace ℝ (Fin 2)) :
    scaNormTaylorUpper ρ ω_E ω_I_prev ω_I =
      ‖ω_I_prev - ω_E‖ ^ ρ +
        ρ * (‖ω_I_prev - ω_E‖ ^ 2) ^ (ρ / 2 - 1) *
          inner ℝ (ω_I_prev - ω_E) (ω_I - ω_I_prev) := by rfl

/-- `scaNormTaylorUpper` evaluates to `‖ω_I - ω_E‖ ^ ρ` at the expansion center `ω_I = ω_I_prev`. -/
@[simp]
theorem scaNormTaylorUpper_self (ρ : ℝ) (ω_E ω_I : EuclideanSpace ℝ (Fin 2)) :
    scaNormTaylorUpper ρ ω_E ω_I ω_I = ‖ω_I - ω_E‖ ^ ρ := by
  simp [scaNormTaylorUpper_def]

/-- Global underestimator inequality for eq. (16d): for all `ρ ≥ 1` and all `ω_I, ω_I_prev, ω_E`,
`scaNormTaylorUpper ρ ω_E ω_I_prev ω_I ≤ ‖ω_I - ω_E‖ ^ ρ`. -/
theorem scaNormTaylorUpper_le_rpow {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ω_E ω_I_prev ω_I : EuclideanSpace ℝ (Fin 2)) :
    scaNormTaylorUpper ρ ω_E ω_I_prev ω_I ≤ ‖ω_I - ω_E‖ ^ ρ := by
  rw [scaNormTaylorUpper_def]
  set u : EuclideanSpace ℝ (Fin 2) := ω_I_prev - ω_E
  set v : EuclideanSpace ℝ (Fin 2) := ω_I - ω_E
  have hdiff : ω_I - ω_I_prev = v - u := by
    dsimp [u, v]
    abel
  rw [hdiff]
  by_cases hu : u = 0
  · rw [hu]
    simp only [norm_zero, inner_zero_left, mul_zero, add_zero]
    rw [Real.zero_rpow (by linarith)]
    exact Real.rpow_nonneg (norm_nonneg v) ρ
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hcs : inner ℝ u (v - u) ≤ ‖u‖ * (‖v‖ - ‖u‖) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have h1 : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      linarith
    have hpow_eq : (‖u‖ ^ 2) ^ (ρ / 2 - 1) = ‖u‖ ^ (ρ - 2) := by
      rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
      congr 1
      push_cast
      ring
    have hmul_pow : ‖u‖ ^ (ρ - 2) * ‖u‖ = ‖u‖ ^ (ρ - 1) := by
      have h1 : ‖u‖ ^ (ρ - 2) * ‖u‖ ^ (1 : ℝ) = ‖u‖ ^ ((ρ - 2) + 1) :=
        (Real.rpow_add hu_pos (ρ - 2) 1).symm
      rw [Real.rpow_one] at h1
      rw [h1]
      congr 1
      ring
    have hstep1 : ρ * (‖u‖ ^ 2) ^ (ρ / 2 - 1) * inner ℝ u (v - u) ≤
        ρ * ‖u‖ ^ (ρ - 1) * (‖v‖ - ‖u‖) := by
      calc ρ * (‖u‖ ^ 2) ^ (ρ / 2 - 1) * inner ℝ u (v - u)
          ≤ ρ * (‖u‖ ^ 2) ^ (ρ / 2 - 1) * (‖u‖ * (‖v‖ - ‖u‖)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ρ * (‖u‖ ^ (ρ - 2) * ‖u‖) * (‖v‖ - ‖u‖) := by rw [hpow_eq]; ring
        _ = ρ * ‖u‖ ^ (ρ - 1) * (‖v‖ - ‖u‖) := by rw [hmul_pow]
    exact (add_le_add_right hstep1 _).trans (rpow_tangent_le hu_pos (norm_nonneg v) hρ)

/-- Convex upper surrogate `b₁` for `a_{AI} a_{IB}` in eq. (17). -/
noncomputable def scaQuadUpper (a_AI_prev a_IB_prev a_AI a_IB : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((a_AI + a_IB) ^ 2 -
    (a_AI_prev ^ 2 + 2 * a_AI_prev * (a_AI - a_AI_prev)) -
    (a_IB_prev ^ 2 + 2 * a_IB_prev * (a_IB - a_IB_prev)))

/-- Definitional unfolding of `scaQuadUpper`. -/
theorem scaQuadUpper_def (a_AI_prev a_IB_prev a_AI a_IB : ℝ) :
    scaQuadUpper a_AI_prev a_IB_prev a_AI a_IB =
      (1 / 2 : ℝ) * ((a_AI + a_IB) ^ 2 -
        (a_AI_prev ^ 2 + 2 * a_AI_prev * (a_AI - a_AI_prev)) -
        (a_IB_prev ^ 2 + 2 * a_IB_prev * (a_IB - a_IB_prev))) := by rfl

/-- Exact quadratic remainder identity `scaQuadUpper - a_{AI} a_{IB} = ½((a_{AI} - a_{AI}^{(l)})^2 +
(a_{IB} - a_{IB}^{(l)})^2)`. -/
theorem scaQuadUpper_sub_mul_eq (a_AI_prev a_IB_prev a_AI a_IB : ℝ) :
    scaQuadUpper a_AI_prev a_IB_prev a_AI a_IB - a_AI * a_IB =
      (1 / 2 : ℝ) * ((a_AI - a_AI_prev) ^ 2 + (a_IB - a_IB_prev) ^ 2) := by
  rw [scaQuadUpper_def]
  ring

/-- Global upper bound `a_{AI} a_{IB} ≤ scaQuadUpper` for eq. (17), with equality at the
expansion center. -/
theorem mul_le_scaQuadUpper (a_AI_prev a_IB_prev a_AI a_IB : ℝ) :
    a_AI * a_IB ≤ scaQuadUpper a_AI_prev a_IB_prev a_AI a_IB := by
  have h := scaQuadUpper_sub_mul_eq a_AI_prev a_IB_prev a_AI a_IB
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((a_AI - a_AI_prev) ^ 2 + (a_IB - a_IB_prev) ^ 2) := by
    positivity
  linarith

@[simp]
theorem scaQuadUpper_self (a_AI a_IB : ℝ) :
    scaQuadUpper a_AI a_IB a_AI a_IB = a_AI * a_IB := by
  rw [scaQuadUpper_def]
  ring

/-- Corrected concave lower surrogate `b₂` for `a_{IE} a_{BE}` in eq. (18) (`FINAL_VERSION.tex`,
line 439, using `a_{IE} - a_{IE}^{(l)}` in the second term). -/
noncomputable def scaQuadLower (a_IE_prev a_BE_prev a_IE a_BE : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a_IE_prev + a_BE_prev) ^ 2 +
    (a_IE_prev + a_BE_prev) * (a_IE - a_IE_prev) +
    (a_IE_prev + a_BE_prev) * (a_BE - a_BE_prev) -
    (1 / 2 : ℝ) * (a_IE ^ 2 + a_BE ^ 2)

/-- Definitional unfolding of `scaQuadLower`. -/
theorem scaQuadLower_def (a_IE_prev a_BE_prev a_IE a_BE : ℝ) :
    scaQuadLower a_IE_prev a_BE_prev a_IE a_BE =
      (1 / 2 : ℝ) * (a_IE_prev + a_BE_prev) ^ 2 +
        (a_IE_prev + a_BE_prev) * (a_IE - a_IE_prev) +
        (a_IE_prev + a_BE_prev) * (a_BE - a_BE_prev) -
        (1 / 2 : ℝ) * (a_IE ^ 2 + a_BE ^ 2) := by rfl

/-- Exact quadratic remainder identity `a_{IE} a_{BE} - scaQuadLower =
½((a_{IE} - a_{IE}^{(l)}) + (a_{BE} - a_{BE}^{(l)}))^2`. -/
theorem mul_sub_scaQuadLower_eq (a_IE_prev a_BE_prev a_IE a_BE : ℝ) :
    a_IE * a_BE - scaQuadLower a_IE_prev a_BE_prev a_IE a_BE =
      (1 / 2 : ℝ) * ((a_IE - a_IE_prev) + (a_BE - a_BE_prev)) ^ 2 := by
  rw [scaQuadLower_def]
  ring

/-- Global lower bound `scaQuadLower ≤ a_{IE} a_{BE}` for corrected eq. (18), with equality at
the expansion center. -/
theorem scaQuadLower_le_mul (a_IE_prev a_BE_prev a_IE a_BE : ℝ) :
    scaQuadLower a_IE_prev a_BE_prev a_IE a_BE ≤ a_IE * a_BE := by
  have h := mul_sub_scaQuadLower_eq a_IE_prev a_BE_prev a_IE a_BE
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((a_IE - a_IE_prev) + (a_BE - a_BE_prev)) ^ 2 := by
    positivity
  linarith

@[simp]
theorem scaQuadLower_self (a_IE a_BE : ℝ) :
    scaQuadLower a_IE a_BE a_IE a_BE = a_IE * a_BE := by
  rw [scaQuadLower_def]
  ring

/-- **Conservative Inner Approximation (Eq. (19) ⊆ Eq. (16))**: every point satisfying the
linearized SCA constraints (19) around `(ω_I_prev, a_prev)` satisfies
the exact non-convex auxiliary constraints (16). -/
theorem sca_feasible_implies_aux_feasible {L_0 ρ_AI ρ : ℝ}
    {ω_A ω_B ω_E ω_I_prev ω_I : EuclideanSpace ℝ (Fin 2)}
    {a_AI_prev a_IB_prev a_IE_prev a_BE_prev a_AI a_IB a_IE a_AB a_BE : ℝ}
    (hL0 : 0 < L_0) (hρ : 1 ≤ ρ)
    (hc1 : euclideanDist ω_I ω_A ^ ρ_AI / L_0 ≤ a_AI)
    (hc2 : euclideanDist ω_I ω_B ^ ρ / L_0 ≤ a_IB)
    (hc3 : L_0 * a_IE ≤ scaNormTaylorUpper ρ ω_E ω_I_prev ω_I)
    (hc4 : scaQuadUpper a_AI_prev a_IB_prev a_AI a_IB ≤ a_AB)
    (hc5 : a_IB ≤ scaQuadLower a_IE_prev a_BE_prev a_IE a_BE) :
    euclideanDist ω_I ω_A ^ ρ_AI / L_0 ≤ a_AI ∧
      euclideanDist ω_I ω_B ^ ρ / L_0 ≤ a_IB ∧
      a_IE ≤ euclideanDist ω_I ω_E ^ ρ / L_0 ∧
      a_AI * a_IB ≤ a_AB ∧
      a_IB ≤ a_IE * a_BE := by
  refine ⟨hc1, hc2, ?_, (mul_le_scaQuadUpper a_AI_prev a_IB_prev a_AI a_IB).trans hc4,
    hc5.trans (scaQuadLower_le_mul a_IE_prev a_BE_prev a_IE a_BE)⟩
  rw [le_div_iff₀ hL0, mul_comm, euclideanDist_def]
  exact hc3.trans (scaNormTaylorUpper_le_rpow hρ ω_E ω_I_prev ω_I)

/-- **Self-Feasibility of SCA Expansion Center (Algorithm 1)**: any point feasible for the exact
auxiliary problem (16) is feasible for the SCA subproblem (19) linearized at itself, guaranteeing
that the SCA objective sequence is monotonically non-increasing. -/
theorem aux_point_sca_feasible {L_0 ρ_AI ρ : ℝ}
    {ω_A ω_B ω_E ω_I : EuclideanSpace ℝ (Fin 2)}
    {a_AI a_IB a_IE a_AB a_BE : ℝ}
    (hL0 : 0 < L_0)
    (hc1 : euclideanDist ω_I ω_A ^ ρ_AI / L_0 ≤ a_AI)
    (hc2 : euclideanDist ω_I ω_B ^ ρ / L_0 ≤ a_IB)
    (hc3 : a_IE ≤ euclideanDist ω_I ω_E ^ ρ / L_0)
    (hc4 : a_AI * a_IB ≤ a_AB)
    (hc5 : a_IB ≤ a_IE * a_BE) :
    euclideanDist ω_I ω_A ^ ρ_AI / L_0 ≤ a_AI ∧
      euclideanDist ω_I ω_B ^ ρ / L_0 ≤ a_IB ∧
      L_0 * a_IE ≤ scaNormTaylorUpper ρ ω_E ω_I ω_I ∧
      scaQuadUpper a_AI a_IB a_AI a_IB ≤ a_AB ∧
      a_IB ≤ scaQuadLower a_IE a_BE a_IE a_BE := by
  refine ⟨hc1, hc2, ?_, ?_, ?_⟩
  · rw [scaNormTaylorUpper_self, mul_comm, ← euclideanDist_def]
    exact (le_div_iff₀ hL0).mp hc3
  · rwa [scaQuadUpper_self]
  · rwa [scaQuadLower_self]

end ScaSurrogates

/-! ### 3. Worst-Case Eavesdropper Box Projection (Section IV, Eqs. (35)–(38)) -/

section WorstCaseEveBox

/-- One-dimensional orthogonal projection `max a (min x b)` onto a closed interval `[a, b]`. -/
def clampCoord (x a b : ℝ) : ℝ :=
  max a (min x b)

/-- Definitional unfolding of `clampCoord`. -/
theorem clampCoord_def (x a b : ℝ) : clampCoord x a b = max a (min x b) := by rfl

/-- `clampCoord x a b` belongs to `Icc a b` whenever `a ≤ b`. -/
theorem clampCoord_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampCoord x a b ∈ Icc a b := by
  rw [clampCoord_def, mem_Icc]
  exact ⟨le_max_left a _, max_le hab (min_le_right x b)⟩

/-- Variational inequality characterizing orthogonal projection onto `[a, b]`:
`(x - clampCoord x a b) * (y - clampCoord x a b) ≤ 0` for all `y ∈ [a, b]`. -/
theorem clampCoord_variational {a b y : ℝ} (hy : y ∈ Icc a b) (x : ℝ) :
    (x - clampCoord x a b) * (y - clampCoord x a b) ≤ 0 := by
  rw [clampCoord_def]
  rcases le_total x a with hxa | hax
  · have hmin : min x b = x := min_eq_left (hxa.trans (hy.1.trans hy.2))
    rw [hmin, max_eq_left hxa]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa) (sub_nonneg.mpr hy.1)
  · rcases le_total x b with hxb | hbx
    · rw [min_eq_left hxb, max_eq_right hax, sub_self, zero_mul]
    · have hmax : max a (min x b) = b := by
        rw [min_eq_right hbx]
        exact max_eq_right (hy.1.trans hy.2)
      rw [hmax]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbx) (sub_nonpos.mpr hy.2)

/-- Pythagorean distance-minimizing inequality on `Icc a b`:
`(x - clampCoord x a b) ^ 2 + (clampCoord x a b - y) ^ 2 ≤ (x - y) ^ 2`. -/
theorem clampCoord_sq_dist_le {a b y : ℝ} (hy : y ∈ Icc a b) (x : ℝ) :
    (x - clampCoord x a b) ^ 2 + (clampCoord x a b - y) ^ 2 ≤ (x - y) ^ 2 := by
  have hvar := clampCoord_variational hy x
  have hid : (x - y) ^ 2 = (x - clampCoord x a b) ^ 2 + (clampCoord x a b - y) ^ 2 -
      2 * ((x - clampCoord x a b) * (y - clampCoord x a b)) := by ring
  linarith

/-- Closed-form Euclidean projection of `ω_I` onto the rectangular suspicious region
`planarBox xMin xMax yMin yMax`. -/
noncomputable def boxClosestPoint (xMin xMax yMin yMax : ℝ)
    (ω_I : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (clampCoord (ω_I.ofLp 0) xMin xMax) (clampCoord (ω_I.ofLp 1) yMin yMax)

/-- Definitional unfolding of `boxClosestPoint`. -/
theorem boxClosestPoint_def (xMin xMax yMin yMax : ℝ) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    boxClosestPoint xMin xMax yMin yMax ω_I =
      planarPoint (clampCoord (ω_I.ofLp 0) xMin xMax)
        (clampCoord (ω_I.ofLp 1) yMin yMax) := by rfl

/-- `boxClosestPoint` belongs to `planarBox xMin xMax yMin yMax` whenever the box is nonempty. -/
theorem boxClosestPoint_mem_planarBox {xMin xMax yMin yMax : ℝ}
    (hx : xMin ≤ xMax) (hy : yMin ≤ yMax) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    boxClosestPoint xMin xMax yMin yMax ω_I ∈ planarBox xMin xMax yMin yMax := by
  rw [boxClosestPoint_def, mem_planarBox_iff, planarPoint_ofLp_zero, planarPoint_ofLp_one]
  exact ⟨clampCoord_mem_Icc hx _, clampCoord_mem_Icc hy _⟩

/-- **Unique Closest Point in `Ω_E`**: for every `ω_E ∈ planarBox xMin xMax yMin yMax`,
`euclideanDist ω_I (boxClosestPoint ...) ^ 2 + euclideanDist (boxClosestPoint ...) ω_E ^ 2 ≤
euclideanDist ω_I ω_E ^ 2`. In particular, `boxClosestPoint` uniquely minimizes distance to `ω_I`.
-/
theorem euclideanDist_sq_boxClosestPoint_le {xMin xMax yMin yMax : ℝ}
    {ω_E : EuclideanSpace ℝ (Fin 2)} (hωE : ω_E ∈ planarBox xMin xMax yMin yMax)
    (ω_I : EuclideanSpace ℝ (Fin 2)) :
    euclideanDist ω_I (boxClosestPoint xMin xMax yMin yMax ω_I) ^ 2 +
      euclideanDist (boxClosestPoint xMin xMax yMin yMax ω_I) ω_E ^ 2 ≤
        euclideanDist ω_I ω_E ^ 2 := by
  rw [mem_planarBox_iff] at hωE
  rw [euclideanDist_sq_eq, euclideanDist_sq_eq, euclideanDist_sq_eq, boxClosestPoint_def,
    planarPoint_ofLp_zero, planarPoint_ofLp_one]
  linarith [clampCoord_sq_dist_le hωE.1 (ω_I.ofLp 0), clampCoord_sq_dist_le hωE.2 (ω_I.ofLp 1)]

/-- **Exact Worst-Case Eavesdropper Location Theorem (Eq. (38))**:
when `ω_I` lies outside the suspicious box `Ω_E` (or at positive distance from its projection),
`boxClosestPoint` maximizes the IRS-to-Eve path loss `L_{IE}` and therefore **minimizes** the
Stage-1 ratio objective (38) over all `ω_E ∈ Ω_E`. -/
theorem locationRatioObj_boxClosestPoint_le {σ_sq α_B α_E L_0 ρ_AI ρ xMin xMax yMin yMax : ℝ}
    {ω_A ω_B ω_I ω_E : EuclideanSpace ℝ (Fin 2)}
    (hσ : 0 ≤ σ_sq) (hαB : 0 ≤ α_B) (hαE : 0 ≤ α_E) (hL0 : 0 < L_0) (hρ : 0 ≤ ρ)
    (hωE : ω_E ∈ planarBox xMin xMax yMin yMax)
    (hsep : ω_I ≠ boxClosestPoint xMin xMax yMin yMax ω_I) :
    locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B
        (boxClosestPoint xMin xMax yMin yMax ω_I) ω_I ≤
      locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I := by
  set ω_star := boxClosestPoint xMin xMax yMin yMax ω_I
  have hd_star_pos : 0 < euclideanDist ω_I ω_star := euclideanDist_pos_of_ne hsep
  have hd_sq : euclideanDist ω_I ω_star ^ 2 ≤ euclideanDist ω_I ω_E ^ 2 := by
    have h := euclideanDist_sq_boxClosestPoint_le hωE ω_I
    linarith [sq_nonneg (euclideanDist ω_star ω_E)]
  have hd_le : euclideanDist ω_I ω_star ≤ euclideanDist ω_I ω_E := by
    nlinarith [euclideanDist_nonneg ω_I ω_star, euclideanDist_nonneg ω_I ω_E]
  have hd_E_pos : 0 < euclideanDist ω_I ω_E := lt_of_lt_of_le hd_star_pos hd_le
  have hL_le : pathLoss L_0 (euclideanDist ω_I ω_E) ρ ≤
      pathLoss L_0 (euclideanDist ω_I ω_star) ρ := by
    rw [pathLoss_def, pathLoss_def]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    rw [Real.rpow_neg hd_E_pos.le, Real.rpow_neg hd_star_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd_star_pos ρ)
      (Real.rpow_le_rpow hd_star_pos.le hd_le hρ)
  have hL_AI_nonneg : 0 ≤ pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI := by
    rw [pathLoss_def]
    exact mul_nonneg hL0.le (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have hL_IB_nonneg : 0 ≤ pathLoss L_0 (euclideanDist ω_I ω_B) ρ := by
    rw [pathLoss_def]
    exact mul_nonneg hL0.le (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have hL_E_nonneg : 0 ≤ pathLoss L_0 (euclideanDist ω_I ω_E) ρ :=
    (pathLoss_pos hL0 hd_E_pos ρ).le
  have hnum_nonneg : 0 ≤ σ_sq + α_B * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
      pathLoss L_0 (euclideanDist ω_I ω_B) ρ := by positivity
  rw [locationRatioObj_def, locationRatioObj_def]
  by_cases hden_pos : 0 < σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
      pathLoss L_0 (euclideanDist ω_I ω_E) ρ
  · refine div_le_div_of_nonneg_left hnum_nonneg hden_pos ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left hL_le (mul_nonneg hαE hL_AI_nonneg)) σ_sq
  · have hprod_nonneg : 0 ≤ α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_E) ρ := by positivity
    have hden_zero : σ_sq + α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_E) ρ = 0 :=
      le_antisymm (not_lt.mp hden_pos) (add_nonneg hσ hprod_nonneg)
    have hσ0 : σ_sq = 0 := by linarith
    have hprod0 : α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_E) ρ = 0 := by linarith
    have hαL0 : α_E * pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right (pathLoss_pos hL0 hd_E_pos ρ).ne'
    simp [hσ0, hαL0]

/-- Counterexample to the printed linearizer `b_2` in eq. (18), where
`(a_{IB} - a_{IB}^{(l)})` appears in place of `(a_{IE} - a_{IE}^{(l)})`: at
`(a_{IE}^{(0)}, a_{BE}^{(0)}, a_{IB}^{(0)}) = (1, 1, 2)` and `(a_{IE}, a_{BE}, a_{IB}) = (1, 1, 1)`,
the exact inequality `a_{IB} ≤ a_{IE} a_{BE}` holds (`1 ≤ 1`), whereas the printed `b_2` formula
`(1/2)(a_{IE}^{(l)} + a_{BE}^{(l)})^2 + (a_{IE}^{(l)} + a_{BE}^{(l)})(a_{IB} - a_{IB}^{(l)}) +
(a_{IE}^{(l)} + a_{BE}^{(l)})(a_{BE} - a_{BE}^{(l)}) - (1/2)(a_{IE}^2 + a_{BE}^2)` evaluates to
`-1 < 1`. -/
theorem erratum_sca_constraint_21b_linearization :
    ∃ a_IE_prev a_BE_prev a_IB_prev a_IE a_BE a_IB : ℝ,
      0 < a_IE_prev ∧ 0 < a_BE_prev ∧ 0 < a_IB_prev ∧
      0 < a_IE ∧ 0 < a_BE ∧ 0 < a_IB ∧
      a_IB ≤ a_IE * a_BE ∧
      ¬ (a_IB ≤ (1 / 2 : ℝ) * (a_IE_prev + a_BE_prev) ^ 2 +
        (a_IE_prev + a_BE_prev) * (a_IB - a_IB_prev) +
        (a_IE_prev + a_BE_prev) * (a_BE - a_BE_prev) -
        (1 / 2 : ℝ) * (a_IE ^ 2 + a_BE ^ 2)) := by
  refine ⟨1, 1, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Counterexample showing that the printed `b_2` in eq. (18) also violates
both the claimed lower bound `b_2 ≤ a_{IE} a_{BE}` and inner-approximation soundness
`a_{IB} ≤ b_2 → a_{IB} ≤ a_{IE} a_{BE}` starting from a feasible expansion point
`a_{IB}^{(0)} ≤ a_{IE}^{(0)} a_{BE}^{(0)}`: at `(2, 2, 1)` and `(2, 1, 3)`, `b_2 = 19/2`, so
`a_{IB} = 3 ≤ 19/2 = b_2` holds whereas `a_{IE} a_{BE} = 2 < 3` and `2 < 19/2`. -/
theorem erratum_sca_constraint_20_unsound :
    ∃ a_IE_prev a_BE_prev a_IB_prev a_IE a_BE a_IB : ℝ,
      0 < a_IE_prev ∧ 0 < a_BE_prev ∧ 0 < a_IB_prev ∧
      0 < a_IE ∧ 0 < a_BE ∧ 0 < a_IB ∧
      a_IB_prev ≤ a_IE_prev * a_BE_prev ∧
      a_IB ≤ (1 / 2 : ℝ) * (a_IE_prev + a_BE_prev) ^ 2 +
        (a_IE_prev + a_BE_prev) * (a_IB - a_IB_prev) +
        (a_IE_prev + a_BE_prev) * (a_BE - a_BE_prev) -
        (1 / 2 : ℝ) * (a_IE ^ 2 + a_BE ^ 2) ∧
      ¬ (a_IB ≤ a_IE * a_BE) ∧
      ¬ ((1 / 2 : ℝ) * (a_IE_prev + a_BE_prev) ^ 2 +
        (a_IE_prev + a_BE_prev) * (a_IB - a_IB_prev) +
        (a_IE_prev + a_BE_prev) * (a_BE - a_BE_prev) -
        (1 / 2 : ℝ) * (a_IE ^ 2 + a_BE ^ 2) ≤ a_IE * a_BE) := by
  refine ⟨2, 2, 1, 2, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end WorstCaseEveBox

end Papers.arxiv_2207_14575
