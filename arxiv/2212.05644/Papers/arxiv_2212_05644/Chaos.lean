module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2212_05644.InitialData
public import Papers.arxiv_2212_05644.SymplecticFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Maximum Lyapunov Exponent (mLE), SALI, and Regular vs. Chaotic Witnesses

Formalization of the finite-time and asymptotic maximum Lyapunov exponent (mLE), Smaller Alignment
Index (SALI), regular vs. chaotic tangent-dynamics witnesses, and the Euclidean phase-space
initial-energy table bridge from Section 5 (`lines 554–680` and `line 582`) of
Zulkarnain, H. Susanto, and C. G. Antonopoulos, *Energy-recurrence Breakdown and Chaos in
Disordered Fermi-Pasta-Ulam-Tsingou Lattices* (`arXiv:2212.05644v1`).

Figs. 11–14 report long-time numerical integrations (`t = 10^8`, Yoshida 4th-order symplectic
integrator and DOP853) and 30-realization Monte Carlo statistics; the analytical variational
definitions, mLE/SALI criteria, regular/chaotic tangent witnesses, and line-582 energy table are
formalized here.

## Main declarations

* `Papers.arxiv_2212_05644.finiteTimeMLE`,
  `Papers.arxiv_2212_05644.phaseFiniteTimeMLE`,
  `Papers.arxiv_2212_05644.HasAsymptoticMLE`,
  `Papers.arxiv_2212_05644.abs_finiteTimeMLE_le_of_bounds`,
  `Papers.arxiv_2212_05644.abs_finiteTimeMLE_le_of_uniform_bounds`,
  `Papers.arxiv_2212_05644.hasAsymptoticMLE_zero_of_bounded`,
  `Papers.arxiv_2212_05644.hasAsymptoticMLE_of_exp_sandwich`: finite-time and asymptotic mLE,
  `O(1 / t)` decay bounds, regular zero-mLE criterion, and exponential-growth mLE criterion.
* `Papers.arxiv_2212_05644.unitVec`, `Papers.arxiv_2212_05644.sali`,
  `Papers.arxiv_2212_05644.phaseSali`, `Papers.arxiv_2212_05644.sali_le_sqrt_two`,
  `Papers.arxiv_2212_05644.sali_eq_zero_iff`,
  `Papers.arxiv_2212_05644.sali_eq_sqrt_two_iff`,
  `Papers.arxiv_2212_05644.sali_tendsto_zero_of_exp_decay`,
  `Papers.arxiv_2212_05644.sali_tendsto_zero_of_unitVec_sub_exp_decay`: Smaller Alignment Index,
  `[0, √2]` range, collinearity/orthogonality characterizations, and exponential decay criteria.
* `Papers.arxiv_2212_05644.regularFput1Var_regular_witness`,
  `Papers.arxiv_2212_05644.regularFput2Var_regular_witness`,
  `Papers.arxiv_2212_05644.saddleVar_chaotic_witness`,
  `Papers.arxiv_2212_05644.fputPhaseH_sineInit_bounds_table`: regular `N = 1` and `N = 2`
  harmonic variational witnesses, chaotic hyperbolic saddle witness, and phase-space initial-energy
  enclosures for `N = 4, 8, 16, 32, 64`.

## Source correspondence

* `fput_csf_arXiv.tex`, Section 5 (`lines 554–680` and `line 582`):
  * Eq. (27) (`line 568`) and the unnumbered mLE limit equation (`lines 570–574`):
    `finiteTimeMLE`, `phaseFiniteTimeMLE`, `HasAsymptoticMLE`, `abs_finiteTimeMLE_le_of_bounds`,
    `hasAsymptoticMLE_zero_of_bounded`, `hasAsymptoticMLE_of_exp_sandwich`.
  * Unnumbered SALI display equation (`lines 576–581`): `unitVec`, `sali`, `phaseSali`,
    `sali_le_sqrt_two`, `sali_eq_zero_iff`, `sali_eq_sqrt_two_iff`,
    `sali_tendsto_zero_of_exp_decay`.
  * Regular vs. chaotic diagnostics and line-582 initial-energy table:
    `regularFput1Var_regular_witness`, `regularFput2Var_regular_witness`,
    `saddleVar_chaotic_witness`, `fputPhaseH_sineInit_bounds_table`.

## Formalization Notes

None.
-/

public section

open Filter Metric
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2212_05644

/-! ### 1. Maximum Lyapunov Exponent (mLE) -/

section MLE

/-- Finite-time maximum Lyapunov exponent `(1 / t) * log (‖w t‖ / ‖w 0‖)`. -/
noncomputable def finiteTimeMLE {E : Type*} [NormedAddCommGroup E] (w : ℝ → E) (t : ℝ) : ℝ :=
  (1 / t) * Real.log (‖w t‖ / ‖w 0‖)

/-- Definitional unfolding of `finiteTimeMLE`. -/
theorem finiteTimeMLE_def {E : Type*} [NormedAddCommGroup E] (w : ℝ → E) :
    finiteTimeMLE w = fun t ↦ (1 / t) * Real.log (‖w t‖ / ‖w 0‖) := by
  rfl

/-- Evaluation formula for `finiteTimeMLE`. -/
@[simp, grind =]
theorem finiteTimeMLE_apply {E : Type*} [NormedAddCommGroup E] (w : ℝ → E) (t : ℝ) :
    finiteTimeMLE w t = (1 / t) * Real.log (‖w t‖ / ‖w 0‖) := by
  rfl

/-- Finite-time mLE on `V × V` measured in the Euclidean `L²`-product norm `WithLp.toLp 2`. -/
noncomputable def phaseFiniteTimeMLE {V : Type*} [NormedAddCommGroup V]
    (w : ℝ → V × V) (t : ℝ) : ℝ :=
  finiteTimeMLE (fun s ↦ WithLp.toLp 2 (w s)) t

/-- Definitional unfolding of `phaseFiniteTimeMLE`. -/
theorem phaseFiniteTimeMLE_def {V : Type*} [NormedAddCommGroup V] (w : ℝ → V × V) :
    phaseFiniteTimeMLE w = fun t ↦ finiteTimeMLE (fun s ↦ WithLp.toLp 2 (w s)) t := by
  rfl

/-- Evaluation formula for `phaseFiniteTimeMLE`. -/
@[simp, grind =]
theorem phaseFiniteTimeMLE_apply {V : Type*} [NormedAddCommGroup V] (w : ℝ → V × V) (t : ℝ) :
    phaseFiniteTimeMLE w t = finiteTimeMLE (fun s ↦ WithLp.toLp 2 (w s)) t := by
  rfl

/-- Asymptotic mLE convergence predicate: `finiteTimeMLE w t → lam` as `t → ∞`. -/
def HasAsymptoticMLE {E : Type*} [NormedAddCommGroup E] (w : ℝ → E) (lam : ℝ) : Prop :=
  Tendsto (finiteTimeMLE w) atTop (𝓝 lam)

/-- Definitional unfolding of `HasAsymptoticMLE`. -/
theorem hasAsymptoticMLE_def {E : Type*} [NormedAddCommGroup E] (w : ℝ → E) (lam : ℝ) :
    HasAsymptoticMLE w lam = Tendsto (finiteTimeMLE w) atTop (𝓝 lam) := by
  rfl

/-- Equivalence characterization of `HasAsymptoticMLE`. -/
@[simp, grind =]
theorem hasAsymptoticMLE_iff {E : Type*} [NormedAddCommGroup E] (w : ℝ → E) (lam : ℝ) :
    HasAsymptoticMLE w lam ↔ Tendsto (finiteTimeMLE w) atTop (𝓝 lam) := by
  rfl

/-- Exact `O(1/t)` bound on `finiteTimeMLE w t` for `0 < c ≤ ‖w 0‖` and `0 < c' ≤ ‖w t‖ ≤ C`. -/
theorem abs_finiteTimeMLE_le_of_bounds {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t c c' C : ℝ} (ht : 0 < t) (hc : 0 < c) (hw0 : c ≤ ‖w 0‖)
    (hc' : 0 < c') (hlo : c' ≤ ‖w t‖) (hhi : ‖w t‖ ≤ C) :
    |finiteTimeMLE w t| ≤ max |Real.log (c' / ‖w 0‖)| |Real.log (C / c)| / t := by
  have hw0_pos : 0 < ‖w 0‖ := hc.trans_le hw0
  have hwt_pos : 0 < ‖w t‖ := hc'.trans_le hlo
  have hlog_lo := Real.log_le_log (div_pos hc' hw0_pos) (div_le_div_of_nonneg_right hlo hw0_pos.le)
  have hlog_hi := Real.log_le_log (div_pos hwt_pos hw0_pos)
    (div_le_div₀ (hwt_pos.le.trans hhi) hhi hc hw0)
  have habs_log : |Real.log (‖w t‖ / ‖w 0‖)| ≤ max |Real.log (c' / ‖w 0‖)| |Real.log (C / c)| := by
    refine abs_le.mpr ⟨?_, hlog_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    linarith [neg_le_abs (Real.log (c' / ‖w 0‖)),
      le_max_left |Real.log (c' / ‖w 0‖)| |Real.log (C / c)|]
  rw [finiteTimeMLE_apply, abs_mul, abs_of_pos (one_div_pos.mpr ht), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right habs_log ht.le

/-- Symmetric `O(1/t)` bound when both `‖w 0‖` and `‖w t‖` lie in `[c, C]` (`0 < c`). -/
theorem abs_finiteTimeMLE_le_of_uniform_bounds {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t c C : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hw0_lo : c ≤ ‖w 0‖) (hw0_hi : ‖w 0‖ ≤ C) (hlo : c ≤ ‖w t‖) (hhi : ‖w t‖ ≤ C) :
    |finiteTimeMLE w t| ≤ Real.log (C / c) / t := by
  have hw0_pos : 0 < ‖w 0‖ := hc.trans_le hw0_lo
  have hC_pos : 0 < C := hw0_pos.trans_le hw0_hi
  have hlog_lo : -Real.log (C / c) ≤ Real.log (‖w t‖ / ‖w 0‖) := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos hc hC_pos) (div_le_div₀ (hc.le.trans hlo) hlo hw0_pos hw0_hi)
  have hlog_hi := Real.log_le_log (div_pos (hc.trans_le hlo) hw0_pos)
    (div_le_div₀ hC_pos.le hhi hc hw0_lo)
  rw [finiteTimeMLE_apply, abs_mul, abs_of_pos (one_div_pos.mpr ht), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hlog_lo, hlog_hi⟩) ht.le

/-- **Regular zero-mLE criterion**: `w 0 ≠ 0` and `0 < c ≤ ‖w t‖ ≤ C` imply `HasAsymptoticMLE w 0`.
-/
theorem hasAsymptoticMLE_zero_of_bounded {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {c C : ℝ} (hw0 : w 0 ≠ 0) (hc : 0 < c)
    (hb : ∀ᶠ t in atTop, c ≤ ‖w t‖ ∧ ‖w t‖ ≤ C) : HasAsymptoticMLE w 0 := by
  rw [hasAsymptoticMLE_iff]
  have hw0_pos : 0 < ‖w 0‖ := norm_pos_iff.mpr hw0
  have hbound : ∀ᶠ t in atTop,
      ‖finiteTimeMLE w t‖ ≤ max |Real.log (c / ‖w 0‖)| |Real.log (C / ‖w 0‖)| / t := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with t ⟨hlo, hhi⟩ ht
    rw [Real.norm_eq_abs]; exact abs_finiteTimeMLE_le_of_bounds ht hw0_pos le_rfl hc hlo hhi
  exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop tendsto_id)

/-- **Chaotic exponential mLE criterion**: `c₁ * exp (lam * t) ≤ ‖w t‖ ≤ c₂ * exp (lam * t)`
implies `HasAsymptoticMLE w lam`. -/
theorem hasAsymptoticMLE_of_exp_sandwich {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {c₁ c₂ lam : ℝ} (hw0 : w 0 ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hb : ∀ᶠ t in atTop, c₁ * Real.exp (lam * t) ≤ ‖w t‖ ∧ ‖w t‖ ≤ c₂ * Real.exp (lam * t)) :
    HasAsymptoticMLE w lam := by
  rw [hasAsymptoticMLE_iff]
  have hw0_pos : 0 < ‖w 0‖ := norm_pos_iff.mpr hw0
  have hlo : ∀ᶠ t in atTop, lam + Real.log (c₁ / ‖w 0‖) / t ≤ finiteTimeMLE w t := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with t ⟨h1, _⟩ ht
    have hlog : Real.log (c₁ / ‖w 0‖) + lam * t ≤ Real.log (‖w t‖ / ‖w 0‖) := by
      rw [← Real.log_exp (lam * t), ← Real.log_mul (div_pos hc₁ hw0_pos).ne' (Real.exp_ne_zero _)]
      exact Real.log_le_log (mul_pos (div_pos hc₁ hw0_pos) (Real.exp_pos _))
        (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 hw0_pos.le)
    rw [finiteTimeMLE_apply]; convert mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr ht).le
      using 1; field_simp [ht.ne']; ring
  have hhi : ∀ᶠ t in atTop, finiteTimeMLE w t ≤ lam + Real.log (c₂ / ‖w 0‖) / t := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with t ⟨h1, h2⟩ ht
    have hlog : Real.log (‖w t‖ / ‖w 0‖) ≤ Real.log (c₂ / ‖w 0‖) + lam * t := by
      rw [← Real.log_exp (lam * t), ← Real.log_mul (div_pos hc₂ hw0_pos).ne' (Real.exp_ne_zero _)]
      exact Real.log_le_log (div_pos ((mul_pos hc₁ (Real.exp_pos _)).trans_le h1) hw0_pos)
        (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h2 hw0_pos.le)
    rw [finiteTimeMLE_apply]; convert mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr ht).le
      using 1; field_simp [ht.ne']; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo hhi <;>
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := lam)).add (tendsto_const_nhds.div_atTop tendsto_id)

end MLE

/-! ### 2. Smaller Alignment Index (SALI) -/

section SALI

/-- Unit-normalized deviation vector `w / ‖w‖` (`0` if `w = 0`). -/
noncomputable def unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) : E :=
  (‖w‖)⁻¹ • w

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (unitVec : E → E) = fun w ↦ (‖w‖)⁻¹ • w := by
  rfl

/-- Evaluation formula for `unitVec`. -/
@[simp, grind =]
theorem unitVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    unitVec w = (‖w‖)⁻¹ • w := by
  rfl

/-- Unit norm property for nonzero vectors. -/
theorem norm_unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : ‖unitVec w‖ = 1 := by
  rw [unitVec_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- Negation symmetry of `unitVec`. -/
theorem unitVec_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    unitVec (-w) = -unitVec w := by simp [unitVec_apply]

/-- Positive scalar invariance of `unitVec`. -/
theorem unitVec_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (w : E) : unitVec (c • w) = unitVec w := by
  rw [unitVec_apply, unitVec_apply, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1; field_simp [hc.ne']

/-- Negative scalar sign flip of `unitVec`. -/
theorem unitVec_smul_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c < 0) (w : E) : unitVec (c • w) = -unitVec w := by
  rw [show c • w = (-c) • (-w) by rw [smul_neg, neg_smul, neg_neg],
    unitVec_smul_pos (neg_pos.mpr hc), unitVec_neg]

/-- **Smaller Alignment Index (SALI)**:
`min ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖`. -/
noncomputable def sali {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) : ℝ :=
  min ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖

/-- Definitional unfolding of `sali`. -/
theorem sali_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    sali w₁ w₂ = min ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖ := by
  rfl

/-- Evaluation formula for `sali`. -/
@[simp, grind =]
theorem sali_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    sali w₁ w₂ = min ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖ := by
  rfl

/-- Phase-space SALI on `V × V` measured in the Euclidean `L²`-product norm `WithLp.toLp 2`. -/
noncomputable def phaseSali {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w₁ w₂ : V × V) :
    ℝ :=
  sali (WithLp.toLp 2 w₁) (WithLp.toLp 2 w₂)

/-- Definitional unfolding of `phaseSali`. -/
theorem phaseSali_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w₁ w₂ : V × V) :
    phaseSali w₁ w₂ = sali (WithLp.toLp 2 w₁) (WithLp.toLp 2 w₂) := by
  rfl

/-- Evaluation formula for `phaseSali`. -/
@[simp, grind =]
theorem phaseSali_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w₁ w₂ : V × V) :
    phaseSali w₁ w₂ = sali (WithLp.toLp 2 w₁) (WithLp.toLp 2 w₂) := by
  rfl

/-- Nonnegativity of `sali`. -/
theorem sali_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    0 ≤ sali w₁ w₂ := by
  rw [sali_apply]; exact le_min (norm_nonneg _) (norm_nonneg _)

/-- Symmetry of `sali`. -/
theorem sali_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    sali w₁ w₂ = sali w₂ w₁ := by rw [sali_apply, sali_apply, norm_sub_rev, add_comm]

/-- Left negation invariance of `sali`. -/
theorem sali_neg_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    sali (-w₁) w₂ = sali w₁ w₂ := by
  rw [sali_apply, sali_apply, unitVec_neg,
    show -unitVec w₁ - unitVec w₂ = -(unitVec w₁ + unitVec w₂) by abel, norm_neg,
    show -unitVec w₁ + unitVec w₂ = -(unitVec w₁ - unitVec w₂) by abel, norm_neg, min_comm]

/-- Right negation invariance of `sali`. -/
theorem sali_neg_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    sali w₁ (-w₂) = sali w₁ w₂ := by rw [sali_symm, sali_neg_left, sali_symm]

/-- Left nonzero scalar invariance of `sali`. -/
theorem sali_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (w₁ w₂ : E) : sali (c • w₁) w₂ = sali w₁ w₂ := by
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · rw [sali_apply, unitVec_smul_neg hneg, ← unitVec_neg, ← sali_apply, sali_neg_left]
  · exact (hc rfl).elim
  · rw [sali_apply, unitVec_smul_pos hpos, ← sali_apply]

/-- Right nonzero scalar invariance of `sali`. -/
theorem sali_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (w₁ w₂ : E) : sali w₁ (c • w₂) = sali w₁ w₂ := by
  rw [sali_symm, sali_smul_left hc, sali_symm]

/-- **SALI upper bound `√2`** via `parallelogram_law_with_norm`. -/
theorem sali_le_sqrt_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₁ w₂ : E} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) : sali w₁ w₂ ≤ Real.sqrt 2 := by
  have hpar := parallelogram_law_with_norm ℝ (unitVec w₁) (unitVec w₂)
  rw [norm_unitVec h₁, norm_unitVec h₂] at hpar
  have h1 := pow_le_pow_left₀ (sali_nonneg w₁ w₂)
    (min_le_left ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖) 2
  have h2 := pow_le_pow_left₀ (sali_nonneg w₁ w₂)
    (min_le_right ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖) 2
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Zero-SALI characterization**: `sali w₁ w₂ = 0` iff `unitVec w₁ = ±unitVec w₂`. -/
theorem sali_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w₁ w₂ : E) :
    sali w₁ w₂ = 0 ↔ unitVec w₁ = unitVec w₂ ∨ unitVec w₁ = -unitVec w₂ := by
  have hmin : min ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖ = 0 ↔
      ‖unitVec w₁ - unitVec w₂‖ = 0 ∨ ‖unitVec w₁ + unitVec w₂‖ = 0 := by
    rcases le_total ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖ with h | h
    · rw [min_eq_left h]
      exact ⟨Or.inl, fun h0 ↦ h0.elim id fun hb ↦ le_antisymm (h.trans hb.le) (norm_nonneg _)⟩
    · rw [min_eq_right h]
      exact ⟨Or.inr, fun h0 ↦ h0.elim (fun ha ↦ le_antisymm (h.trans ha.le) (norm_nonneg _)) id⟩
  rw [sali_apply, hmin, norm_eq_zero, norm_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma sali_sq_eq_two_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₁ w₂ : E} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    (sali w₁ w₂) ^ 2 = 2 - 2 * |⟪unitVec w₁, unitVec w₂⟫_ℝ| := by
  have hsub : ‖unitVec w₁ - unitVec w₂‖ ^ 2 = 2 - 2 * ⟪unitVec w₁, unitVec w₂⟫_ℝ := by
    rw [norm_sub_sq_real, norm_unitVec h₁, norm_unitVec h₂]; ring
  have hadd : ‖unitVec w₁ + unitVec w₂‖ ^ 2 = 2 + 2 * ⟪unitVec w₁, unitVec w₂⟫_ℝ := by
    rw [norm_add_sq_real, norm_unitVec h₁, norm_unitVec h₂]; ring
  have hminsq : (sali w₁ w₂) ^ 2 =
      min (‖unitVec w₁ - unitVec w₂‖ ^ 2) (‖unitVec w₁ + unitVec w₂‖ ^ 2) := by
    rw [sali_apply]
    rcases le_total ‖unitVec w₁ - unitVec w₂‖ ‖unitVec w₁ + unitVec w₂‖ with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  rw [hminsq, hsub, hadd]
  rcases le_total ⟪unitVec w₁, unitVec w₂⟫_ℝ 0 with h | h
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]

/-- **Maximal-SALI characterization**: for nonzero `w₁, w₂`, `sali w₁ w₂ = √2` iff
`⟪w₁, w₂⟫_ℝ = 0`. -/
theorem sali_eq_sqrt_two_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₁ w₂ : E} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    sali w₁ w₂ = Real.sqrt 2 ↔ ⟪w₁, w₂⟫_ℝ = 0 := by
  have hsq : sali w₁ w₂ = Real.sqrt 2 ↔ (sali w₁ w₂) ^ 2 = 2 :=
    ⟨fun h ↦ by rw [h, Real.sq_sqrt (by norm_num)],
      fun h ↦ by simpa only [Real.sqrt_sq (sali_nonneg w₁ w₂)] using congrArg Real.sqrt h⟩
  rw [hsq, sali_sq_eq_two_sub h₁ h₂]
  have hinner : ⟪unitVec w₁, unitVec w₂⟫_ℝ = (‖w₁‖⁻¹ * ‖w₂‖⁻¹) * ⟪w₁, w₂⟫_ℝ := by
    simp [unitVec_apply, inner_smul_left, inner_smul_right]; ring
  have hc : (‖w₁‖⁻¹ * ‖w₂‖⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr h₁)) (inv_ne_zero (norm_ne_zero_iff.mpr h₂))
  rw [hinner]
  exact ⟨fun h ↦ (mul_eq_zero.mp (abs_eq_zero.mp (by linarith))).resolve_left hc,
    fun h ↦ by rw [h, mul_zero, abs_zero, mul_zero, sub_zero]⟩

/-- Exponential decay of `sali (w₁ t) (w₂ t)` implies convergence to `0`. -/
theorem sali_tendsto_zero_of_exp_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₁ w₂ : ℝ → E} {C lam : ℝ} (hlam : 0 < lam)
    (hb : ∀ᶠ t in atTop, sali (w₁ t) (w₂ t) ≤ C * Real.exp (-lam * t)) :
    Tendsto (fun t ↦ sali (w₁ t) (w₂ t)) atTop (𝓝 0) := by
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-lam * t)) atTop (𝓝 0) := by
    have hneg := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa only [Function.comp_def, id_eq, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun t ↦ sali_nonneg (w₁ t) (w₂ t)) hb

/-- Exponential alignment of normalized deviation vectors implies `sali (w₁ t) (w₂ t) → 0`. -/
theorem sali_tendsto_zero_of_unitVec_sub_exp_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w₁ w₂ : ℝ → E} {C lam : ℝ} (hlam : 0 < lam)
    (hb : ∀ᶠ t in atTop,
      ‖unitVec (w₁ t) - unitVec (w₂ t)‖ ≤ C * Real.exp (-lam * t) ∨
        ‖unitVec (w₁ t) + unitVec (w₂ t)‖ ≤ C * Real.exp (-lam * t)) :
    Tendsto (fun t ↦ sali (w₁ t) (w₂ t)) atTop (𝓝 0) := by
  refine sali_tendsto_zero_of_exp_decay (C := C) hlam ?_
  filter_upwards [hb] with t ht
  exact ht.elim (min_le_left _ _ |>.trans) (min_le_right _ _ |>.trans)

end SALI

/-! ### 3. Regular vs. Chaotic Witnesses and Initial-Energy Table Bridge -/

section Witnesses

private lemma isVariationalSol_harmonicMode {N : ℕ} (k : Fin N) (c : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    IsVariationalSol
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0)) γ
      (fun t ↦ ((EuclideanSpace.equiv (Fin N) ℝ).symm (harmonicModeDisp N k c t),
        (EuclideanSpace.equiv (Fin N) ℝ).symm (harmonicModeMom N k c t))) := by
  rw [isVariationalSol_iff]
  intro t
  rw [show (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
      (fputPhaseH N 0) = fputLinearVFCLM N from
    funext (hamiltonianVectorField_fputPhaseH_zero N), (fputLinearVFCLM N).fderiv,
    ← hamiltonianVectorField_fputPhaseH_zero]
  exact (isIntegralCurve_fputPhaseH_iff.mpr (by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using isFputSol_harmonicMode k c)) t

/-- Regular harmonic variation witness in `N = 1` phase space (`α = 0`, frequency `ω₀ = √2`). -/
noncomputable def regularFput1Var (t : ℝ) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm (harmonicModeDisp 1 0 1 t),
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (harmonicModeMom 1 0 1 t))

/-- Definitional unfolding of `regularFput1Var`. -/
theorem regularFput1Var_def :
    regularFput1Var = fun t ↦
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm (harmonicModeDisp 1 0 1 t),
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (harmonicModeMom 1 0 1 t)) := by rfl

/-- Evaluation formula for `regularFput1Var`. -/
@[simp, grind =]
theorem regularFput1Var_apply (t : ℝ) :
    regularFput1Var t =
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm (harmonicModeDisp 1 0 1 t),
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (harmonicModeMom 1 0 1 t)) := by rfl

private lemma fputFreq_fin_one : fputFreq 1 0 = Real.sqrt 2 := by
  rw [fputFreq_apply, show (((0 : Fin 1).1 + 1 : ℝ) * Real.pi) / (2 * ((1 : ℕ) + 1)) =
    Real.pi / 4 by simp only [Fin.val_zero, Nat.cast_one]; ring, Real.sin_pi_div_four]; ring

private lemma norm_sq_equiv_symm_single {N : ℕ} (k : Fin N) (a : ℝ) :
    ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fromNormalMode (Pi.single k a))‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ∀ j : Fin N,
      ((EuclideanSpace.equiv (Fin N) ℝ).symm (fromNormalMode (Pi.single k a))).ofLp j =
        fromNormalMode (Pi.single k a) j := fun _ ↦ rfl
  simp_rw [h, sum_sq_fromNormalMode]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma norm_sq_harmonicPhase {N : ℕ} (k : Fin N) (c t : ℝ) :
    ‖WithLp.toLp 2
      ((EuclideanSpace.equiv (Fin N) ℝ).symm (harmonicModeDisp N k c t),
        (EuclideanSpace.equiv (Fin N) ℝ).symm (harmonicModeMom N k c t))‖ ^ 2 =
      c ^ 2 * ((Real.cos (fputFreq N k * t)) ^ 2 +
        (fputFreq N k) ^ 2 * (Real.sin (fputFreq N k * t)) ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, harmonicModeDisp_apply,
    harmonicModeMom_apply, norm_sq_equiv_symm_single, norm_sq_equiv_symm_single]; ring

/-- **Regular `N = 1` harmonic witness (`1/t` mLE law)**: `regularFput1Var` solves the variational
ODE for `fputPhaseH 1 0`, stays in `[1, √2]`, satisfies `O(1/t)` mLE decay, and has mLE `0`. -/
theorem regularFput1Var_regular_witness
    (γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    IsVariationalSol
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).hamiltonianVectorField
          (fputPhaseH 1 0)) γ regularFput1Var ∧
      (∀ t, 1 ≤ ‖WithLp.toLp 2 (regularFput1Var t)‖ ∧
        ‖WithLp.toLp 2 (regularFput1Var t)‖ ≤ Real.sqrt 2) ∧
      (∀ {t : ℝ}, 0 < t → |phaseFiniteTimeMLE regularFput1Var t| ≤ (Real.log 2 / 2) / t) ∧
      HasAsymptoticMLE (fun t ↦ WithLp.toLp 2 (regularFput1Var t)) 0 := by
  have hbounds : ∀ t, 1 ≤ ‖WithLp.toLp 2 (regularFput1Var t)‖ ∧
      ‖WithLp.toLp 2 (regularFput1Var t)‖ ≤ Real.sqrt 2 := fun t ↦ by
    have hsq : ‖WithLp.toLp 2 (regularFput1Var t)‖ ^ 2 = 1 + (Real.sin (Real.sqrt 2 * t)) ^ 2 := by
      rw [regularFput1Var_apply, norm_sq_harmonicPhase, fputFreq_fin_one,
        Real.sq_sqrt (by norm_num)]
      linarith [Real.cos_sq_add_sin_sq (Real.sqrt 2 * t)]
    have hlo : 1 ≤ ‖WithLp.toLp 2 (regularFput1Var t)‖ := by
      by_contra hlt; push Not at hlt
      nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (regularFput1Var t)),
        sq_nonneg (Real.sin (Real.sqrt 2 * t))]
    exact ⟨hlo, Real.le_sqrt_of_sq_le (by linarith [Real.sin_sq_le_one (Real.sqrt 2 * t)])⟩
  have h0 : ‖WithLp.toLp 2 (regularFput1Var 0)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (regularFput1Var 0)‖ ^ 2 = 1 := by
      rw [regularFput1Var_apply, norm_sq_harmonicPhase]; simp
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (regularFput1Var 0))]
  have hmle : ∀ {t : ℝ}, 0 < t →
      |phaseFiniteTimeMLE regularFput1Var t| ≤ (Real.log 2 / 2) / t := fun {t} ht ↦ by
    have hb := abs_finiteTimeMLE_le_of_uniform_bounds
      (w := fun s ↦ WithLp.toLp 2 (regularFput1Var s)) (c := 1) (C := Real.sqrt 2) ht one_pos
      (hbounds 0).1 (hbounds 0).2 (hbounds t).1 (hbounds t).2
    rw [div_one, Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)] at hb
    rw [phaseFiniteTimeMLE_apply]; convert hb using 1; ring
  exact ⟨by rw [regularFput1Var_def]; exact isVariationalSol_harmonicMode 0 1 γ, hbounds, hmle,
    hasAsymptoticMLE_zero_of_bounded (w := fun t ↦ WithLp.toLp 2 (regularFput1Var t))
      (norm_ne_zero_iff.mp (by rw [h0]; exact one_ne_zero)) one_pos
      (Filter.Eventually.of_forall hbounds)⟩

private lemma fputFreq_fin_two_zero : fputFreq 2 0 = 1 := by
  rw [fputFreq_apply, show (((0 : Fin 2).1 + 1 : ℝ) * Real.pi) / (2 * ((2 : ℕ) + 1)) =
    Real.pi / 6 by simp only [Fin.val_zero, Nat.cast_ofNat]; ring, Real.sin_pi_div_six]; ring

/-- First orthogonal `N = 2` mode-0 harmonic variation (`ω₀ = 1`). -/
noncomputable def regularFput2Var₁ (t : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeDisp 2 0 1 t),
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeMom 2 0 1 t))

/-- Definitional unfolding of `regularFput2Var₁`. -/
theorem regularFput2Var₁_def :
    regularFput2Var₁ = fun t ↦
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeDisp 2 0 1 t),
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeMom 2 0 1 t)) := by rfl

/-- Evaluation formula for `regularFput2Var₁`. -/
@[simp, grind =]
theorem regularFput2Var₁_apply (t : ℝ) :
    regularFput2Var₁ t =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeDisp 2 0 1 t),
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeMom 2 0 1 t)) := by rfl

/-- Second orthogonal `N = 2` mode-0 harmonic variation (`π/2` phase-shifted). -/
noncomputable def regularFput2Var₂ (t : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeDisp 2 0 1 (t - Real.pi / 2)),
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeMom 2 0 1 (t - Real.pi / 2)))

/-- Definitional unfolding of `regularFput2Var₂`. -/
theorem regularFput2Var₂_def :
    regularFput2Var₂ = fun t ↦
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeDisp 2 0 1 (t - Real.pi / 2)),
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeMom 2 0 1 (t - Real.pi / 2))) := by rfl

/-- Evaluation formula for `regularFput2Var₂`. -/
@[simp, grind =]
theorem regularFput2Var₂_apply (t : ℝ) :
    regularFput2Var₂ t =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeDisp 2 0 1 (t - Real.pi / 2)),
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (harmonicModeMom 2 0 1 (t - Real.pi / 2))) := by rfl

/-- **Regular `N = 2` harmonic witness (constant norm, zero mLE, maximal SALI `√2`)**. -/
theorem regularFput2Var_regular_witness
    (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    IsVariationalSol
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (fputPhaseH 2 0)) γ regularFput2Var₁ ∧
      IsVariationalSol
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (fputPhaseH 2 0)) γ regularFput2Var₂ ∧
      (∀ t, ‖WithLp.toLp 2 (regularFput2Var₁ t)‖ = 1) ∧
      (∀ t, |phaseFiniteTimeMLE regularFput2Var₁ t| = 0) ∧
      HasAsymptoticMLE (fun t ↦ WithLp.toLp 2 (regularFput2Var₁ t)) 0 ∧
      (∀ t, phaseSali (regularFput2Var₁ t) (regularFput2Var₂ t) = Real.sqrt 2) := by
  have hsol₂ : IsVariationalSol
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (fputPhaseH 2 0)) γ regularFput2Var₂ := by
    rw [isVariationalSol_iff]
    intro t
    have h := ((isVariationalSol_iff _ _ _).mp (isVariationalSol_harmonicMode (N := 2) 0 1 γ)
      (t - Real.pi / 2)).scomp t ((hasDerivAt_id' t).sub_const (Real.pi / 2))
    rw [show (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (fputPhaseH 2 0) = fputLinearVFCLM 2 from
      funext (hamiltonianVectorField_fputPhaseH_zero 2), (fputLinearVFCLM 2).fderiv] at h ⊢
    rw [regularFput2Var₂_def]
    simpa only [Function.comp_def, sub_zero, one_smul] using h
  have hnorm₁ : ∀ t, ‖WithLp.toLp 2 (regularFput2Var₁ t)‖ = 1 := fun t ↦ by
    have hsq : ‖WithLp.toLp 2 (regularFput2Var₁ t)‖ ^ 2 = 1 := by
      rw [regularFput2Var₁_apply, norm_sq_harmonicPhase, fputFreq_fin_two_zero]; simp
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (regularFput2Var₁ t))]
  have hnorm₂ : ∀ t, ‖WithLp.toLp 2 (regularFput2Var₂ t)‖ = 1 := fun t ↦ by
    have hsq : ‖WithLp.toLp 2 (regularFput2Var₂ t)‖ ^ 2 = 1 := by
      rw [regularFput2Var₂_apply, norm_sq_harmonicPhase, fputFreq_fin_two_zero]; simp
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (regularFput2Var₂ t))]
  have hmle0 : ∀ t, |phaseFiniteTimeMLE regularFput2Var₁ t| = 0 := fun t ↦ by
    rw [phaseFiniteTimeMLE_apply, finiteTimeMLE_apply, hnorm₁ t, hnorm₁ 0, div_one, Real.log_one,
      mul_zero, abs_zero]
  have hsali : ∀ t, phaseSali (regularFput2Var₁ t) (regularFput2Var₂ t) = Real.sqrt 2 := fun t ↦ by
    rw [phaseSali_apply, sali_eq_sqrt_two_iff
      (norm_ne_zero_iff.mp (by rw [hnorm₁ t]; exact one_ne_zero))
      (norm_ne_zero_iff.mp (by rw [hnorm₂ t]; exact one_ne_zero)), WithLp.prod_inner_apply]
    simp only [regularFput2Var₁_apply, regularFput2Var₂_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, harmonicModeDisp_apply,
      harmonicModeMom_apply]
    change (fromNormalMode (Pi.single 0 (1 * Real.cos (fputFreq 2 0 * (t - Real.pi / 2))))) ⬝ᵥ
        (fromNormalMode (Pi.single 0 (1 * Real.cos (fputFreq 2 0 * t)))) +
      (fromNormalMode
        (Pi.single 0 (-1 * fputFreq 2 0 * Real.sin (fputFreq 2 0 * (t - Real.pi / 2))))) ⬝ᵥ
        (fromNormalMode (Pi.single 0 (-1 * fputFreq 2 0 * Real.sin (fputFreq 2 0 * t)))) = 0
    rw [dotProduct_fromNormalMode, dotProduct_fromNormalMode, fputFreq_fin_two_zero]
    simp only [one_mul, neg_mul, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    simp [dotProduct, Pi.single_apply]; ring
  exact ⟨by rw [regularFput2Var₁_def]; exact isVariationalSol_harmonicMode (N := 2) 0 1 γ, hsol₂,
    hnorm₁, hmle0, by rw [hasAsymptoticMLE_iff]; exact tendsto_const_nhds.congr fun t ↦
      (abs_eq_zero.mp (hmle0 t)).symm, hsali⟩

/-- 2D linear hyperbolic saddle vector field `(q, p) ↦ (lam * q, -lam * p)` on
`WithLp 2 (ℝ × ℝ)`. -/
noncomputable def saddleVFCLM (lam : ℝ) : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
    ((((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-lam) • ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))

/-- Evaluation formula for `saddleVFCLM`. -/
@[simp, grind =]
theorem saddleVFCLM_apply (lam : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    saddleVFCLM lam z = WithLp.toLp 2 (lam * (WithLp.ofLp z).1, -lam * (WithLp.ofLp z).2) := by
  simp [saddleVFCLM]

/-- Unstable saddle tangent variation `w₁(t) = (exp (lam * t), 0)`. -/
noncomputable def saddleVar₁ (lam t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (Real.exp (lam * t), 0)

private lemma saddleVar₁_def (lam : ℝ) :
    saddleVar₁ lam = fun t ↦ WithLp.toLp 2 (Real.exp (lam * t), 0) := rfl

/-- Evaluation formula for `saddleVar₁`. -/
@[simp, grind =]
theorem saddleVar₁_apply (lam t : ℝ) :
    saddleVar₁ lam t = WithLp.toLp 2 (Real.exp (lam * t), 0) := by rfl

/-- Mixed saddle tangent variation `w₂(t) = (exp (lam * t), exp (-lam * t))`. -/
noncomputable def saddleVar₂ (lam t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (Real.exp (lam * t), Real.exp (-lam * t))

private lemma saddleVar₂_def (lam : ℝ) :
    saddleVar₂ lam = fun t ↦ WithLp.toLp 2 (Real.exp (lam * t), Real.exp (-lam * t)) := rfl

/-- Evaluation formula for `saddleVar₂`. -/
@[simp, grind =]
theorem saddleVar₂_apply (lam t : ℝ) :
    saddleVar₂ lam t = WithLp.toLp 2 (Real.exp (lam * t), Real.exp (-lam * t)) := by rfl

private lemma norm_saddleVar₁ (lam t : ℝ) : ‖saddleVar₁ lam t‖ = Real.exp (lam * t) := by
  rw [saddleVar₁_apply, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (Real.exp_pos _).le]

private lemma norm_saddleVar₂_ge (lam t : ℝ) : Real.exp (lam * t) ≤ ‖saddleVar₂ lam t‖ := by
  simpa [saddleVar₂_apply, Real.norm_of_nonneg (Real.exp_pos _).le] using
    WithLp.norm_fst_le ℝ (saddleVar₂ lam t)

/-- **Chaotic hyperbolic saddle witness**: for `lam > 0`, `saddleVar₁ lam` attains mLE `lam > 0`
and `sali (saddleVar₁ lam t) (saddleVar₂ lam t) ≤ √2 * exp (-2 * lam * t) → 0`. -/
theorem saddleVar_chaotic_witness {lam : ℝ} (hlam : 0 < lam) (γ : ℝ → WithLp 2 (ℝ × ℝ)) :
    IsVariationalSol (saddleVFCLM lam) γ (saddleVar₁ lam) ∧
      IsVariationalSol (saddleVFCLM lam) γ (saddleVar₂ lam) ∧
      (∀ {t : ℝ}, t ≠ 0 → finiteTimeMLE (saddleVar₁ lam) t = lam) ∧
      HasAsymptoticMLE (saddleVar₁ lam) lam ∧
      (∀ t : ℝ, sali (saddleVar₁ lam t) (saddleVar₂ lam t) ≤
        Real.sqrt 2 * Real.exp (-2 * lam * t)) ∧
      Tendsto (fun t ↦ sali (saddleVar₁ lam t) (saddleVar₂ lam t)) atTop (𝓝 0) := by
  have hsol₁ : IsVariationalSol (saddleVFCLM lam) γ (saddleVar₁ lam) := by
    rw [isVariationalSol_iff]
    intro t
    rw [(saddleVFCLM lam).fderiv, saddleVFCLM_apply]
    have h1 := ((hasDerivAt_const_mul lam (x := t)).exp).prodMk (hasDerivAt_const t (0 : ℝ))
    convert (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt t h1 using 1
    · funext x; rfl
    · simp only [ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply]
      congr 1; ext <;> simp [saddleVar₁_apply]; ring
  have hsol₂ : IsVariationalSol (saddleVFCLM lam) γ (saddleVar₂ lam) := by
    rw [isVariationalSol_iff]
    intro t
    rw [(saddleVFCLM lam).fderiv, saddleVFCLM_apply]
    have h1 := (hasDerivAt_const_mul lam (x := t)).exp
    have h2 := (hasDerivAt_const_mul (-lam) (x := t)).exp
    convert (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (h1.prodMk h2) using 1
    · funext x; rfl
    · simp only [ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply]
      congr 1; ext <;> simp [saddleVar₂_apply] <;> ring
  have hmle_eq : ∀ {t : ℝ}, t ≠ 0 → finiteTimeMLE (saddleVar₁ lam) t = lam := fun {t} ht ↦ by
    rw [finiteTimeMLE_apply, norm_saddleVar₁, norm_saddleVar₁, mul_zero, Real.exp_zero, div_one,
      Real.log_exp]; field_simp [ht]
  have hasymp : HasAsymptoticMLE (saddleVar₁ lam) lam := by
    rw [hasAsymptoticMLE_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht; exact (hmle_eq ht).symm
  have hsali_le : ∀ t : ℝ, sali (saddleVar₁ lam t) (saddleVar₂ lam t) ≤
      Real.sqrt 2 * Real.exp (-2 * lam * t) := fun t ↦ by
    let n₂ : ℝ := ‖saddleVar₂ lam t‖
    have hn₂_pos : 0 < n₂ := (Real.exp_pos (lam * t)).trans_le (norm_saddleVar₂_ge lam t)
    let a : ℝ := Real.exp (lam * t) / n₂
    let r : ℝ := Real.exp (-lam * t) / n₂
    have ha_pos : 0 < a := div_pos (Real.exp_pos _) hn₂_pos
    have ha_le : a ≤ 1 := (div_le_one hn₂_pos).mpr (norm_saddleVar₂_ge lam t)
    have har : a ^ 2 + r ^ 2 = 1 := by
      have hsq : n₂ ^ 2 = (Real.exp (lam * t)) ^ 2 + (Real.exp (-lam * t)) ^ 2 := by
        dsimp [n₂]; rw [saddleVar₂_apply, WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp [a, r]; rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hn₂_pos.ne')]
    have hdiff_sq : ‖unitVec (saddleVar₁ lam t) - unitVec (saddleVar₂ lam t)‖ ^ 2 =
        2 * (1 - a) := by
      have hu1 : unitVec (saddleVar₁ lam t) = WithLp.toLp 2 (1, 0) := by
        rw [unitVec_apply, norm_saddleVar₁, saddleVar₁_apply, ← WithLp.toLp_smul]
        congr 1; ext <;> simp [(Real.exp_pos _).ne']
      have hn₂_eq : ‖saddleVar₂ lam t‖ = n₂ := rfl
      have hu2 : unitVec (saddleVar₂ lam t) = WithLp.toLp 2 (a, r) := by
        rw [unitVec_apply, hn₂_eq, saddleVar₂_apply, ← WithLp.toLp_smul]
        congr 1; ext <;> simp [a, r, div_eq_inv_mul]
      rw [hu1, hu2, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst_sub, Prod.snd_sub, zero_sub,
        norm_neg, Real.norm_eq_abs, sq_abs]; linarith [har]
    have hdiff_le : ‖unitVec (saddleVar₁ lam t) - unitVec (saddleVar₂ lam t)‖ ≤
        Real.sqrt 2 * r := by
      have hsq_le : ‖unitVec (saddleVar₁ lam t) - unitVec (saddleVar₂ lam t)‖ ^ 2 ≤
          (Real.sqrt 2 * r) ^ 2 := by
        rw [hdiff_sq, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [har, ha_pos, ha_le]
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg 2) (div_nonneg (Real.exp_pos _).le hn₂_pos.le)) hsq_le
    have hr_le : r ≤ Real.exp (-2 * lam * t) := by
      refine (div_le_div_of_nonneg_left (Real.exp_pos (-lam * t)).le (Real.exp_pos (lam * t))
        (norm_saddleVar₂_ge lam t)).trans_eq ?_
      rw [← Real.exp_sub]; congr 1; ring
    exact (min_le_left _ _).trans
      (hdiff_le.trans (mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg 2)))
  exact ⟨hsol₁, hsol₂, hmle_eq, hasymp, hsali_le, sali_tendsto_zero_of_exp_decay
    (mul_pos two_pos hlam)
    (Filter.Eventually.of_forall fun t ↦ by simpa [mul_assoc] using hsali_le t)⟩

/-- **Phase-space initial-energy enclosures** for `N = 4, 8, 16, 32, 64` at `fputSineInit N`. -/
theorem fputPhaseH_sineInit_bounds_table (α : ℝ) :
    let E : ℕ → ℝ := fun N ↦
      fputPhaseH N α ((EuclideanSpace.equiv (Fin N) ℝ).symm (fputSineInit N), 0)
    (0.47745 < E 4 ∧ E 4 < 0.47746) ∧ (0.27138 < E 8 ∧ E 8 < 0.27139) ∧
      (0.14472 < E 16 ∧ E 16 < 0.14473) ∧ (0.07471 < E 32 ∧ E 32 < 0.07472) ∧
      (0.03795 < E 64 ∧ E 64 < 0.03796) ∧
      E 64 < E 32 ∧ E 32 < E 16 ∧ E 16 < E 8 ∧ E 8 < E 4 := by
  intro E
  have hE : ∀ N, E N = fputHamiltonian α (fputSineInit N) 0 := fun N ↦ by
    simp only [E, fputPhaseH_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  simpa only [hE] using fputHamiltonian_fputSineInit_bounds_table α

end Witnesses

end Papers.arxiv_2212_05644
