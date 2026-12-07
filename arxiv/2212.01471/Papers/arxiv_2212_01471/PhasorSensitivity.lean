module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Santiago
   Grijalva, Jorge Fernandez, Daniel K. Molzahn, "Conditions for Estimation of Sensitivities of
   Voltage Magnitudes to Complex Power Injections", arXiv:2212.01471 (v2),
   https://arxiv.org/abs/2212.01471, DOI: https://doi.org/10.1109/TPWRS.2023.3237505. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2212_01471.SensitivityModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.TFAE

/-!
# Voltage Phasor Sensitivities, Magnitude Representation, and Single-Bus Least Squares

Conjugate linear systems for nodal voltage-phasor sensitivities, uniqueness and distinctness of
phasor sensitivities, polar representation of voltage-magnitude sensitivities, sharp conditions and
a passive radial AC network counterexample for distinct active/reactive voltage-magnitude
sensitivities, and single-bus complex power least-squares estimation.

## Main declarations

- `phasorSensRhs`, `hasDerivAt_phasorSens_general`, `hasDerivAt_phasorSens_active`,
  `hasDerivAt_phasorSens_reactive`, `phasorSens_active_ne_reactive`,
  `phasorSens_active_ne_reactive_unique`, `phasorSensRhs_eq_of_ker_zero`,
  `phasorSensRhs_ker_zero_of_isUnit_jacobian`, `existsUnique_phasorSens_active`,
  `existsUnique_phasorSens_reactive`.
- `vmagSensFromPhasor`, `hasDerivAt_polarPhasor_comp`, `vmag_deriv_eq_vmagSensFromPhasor`,
  `vmagSensFromPhasor_rect`, `sensVP_eq_vmagSensFromPhasor`, `sensVQ_eq_vmagSensFromPhasor`.
- `vmagSensFromPhasor_ne_iff_re_sub_ne_zero`, `vmagSensFromPhasor_ne_iff`,
  `lemma2_ac_network_counterexample`.
- `busSensitivityCols`, `ker_busSensitivityCols_eq_zero_iff_linearIndependent`,
  `busSensitivityCols_fullRank_tfae`, `isLeastSquaresSol_busSensitivityCols_iff`,
  `busLeastSquares_min_iff`, `existsUnique_busSensitivityCols_leastSquares`,
  `busLeastSquares_mulVec_self`.

## Source correspondence

Corresponds to `main_final.tex` (`arXiv:2212.01471v2`), Sections
III.A–III.B and Appendices A.1–A.2:
- `\label{eq:vph_sensitivities_definition}`,
  `\label{remark:unique_complex_vph_sens}`: `phasorSensRhs`, `hasDerivAt_phasorSens_general`,
  `hasDerivAt_phasorSens_active`, `hasDerivAt_phasorSens_reactive`,
  `phasorSens_active_ne_reactive`, `phasorSens_active_ne_reactive_unique`,
  `phasorSensRhs_eq_of_ker_zero`, `phasorSensRhs_ker_zero_of_isUnit_jacobian`,
  `existsUnique_phasorSens_active`, `existsUnique_phasorSens_reactive`.
- `\label{lemma:representation}`,
  `\label{apdx:proof_of_vmag_representation}`: `vmagSensFromPhasor`, `hasDerivAt_polarPhasor_comp`,
  `vmag_deriv_eq_vmagSensFromPhasor`, `sensVP_eq_vmagSensFromPhasor`,
  `sensVQ_eq_vmagSensFromPhasor`.
- `\label{lemma:distinct_vmag_sens}`, `\label{step1_reactive}`:
  `vmagSensFromPhasor_rect`, `vmagSensFromPhasor_ne_iff_re_sub_ne_zero`,
  `vmagSensFromPhasor_ne_iff`, `lemma2_ac_network_counterexample`.
- `\label{eq:lsq}`: `busSensitivityCols`, `ker_busSensitivityCols_eq_zero_iff_linearIndependent`,
  `busSensitivityCols_fullRank_tfae`, `isLeastSquaresSol_busSensitivityCols_iff`,
  `busLeastSquares_min_iff`, `existsUnique_busSensitivityCols_leastSquares`,
  `busLeastSquares_mulVec_self`.

## Formalization Notes

1. In Section III.B (`\label{lemma:distinct_vmag_sens}`, lines 447–461, Eqs. (15)–(16)) and
   Appendix A.2 (`\label{apdx:proof_of_distinct_vmag_sens}`, lines 1691–1712, Eqs. (57)–(60)) of
   `arXiv:2212.01471v2`, distinct complex phasor sensitivities `a + j b ≠ c + j d` satisfying
   `\label{zero_con_1}`–`\label{zero_con_2}` do not suffice for `∂v_i/∂q_l ≠ ∂v_i/∂p_l` when
   `(a - c, b - d)` is orthogonal to `(Re(v̄_i), Im(v̄_i))`. `lemma2_ac_network_counterexample`
   exhibits a passive inductive 2-bus radial AC network with positive active/reactive loads, power
   factor in `(0, 1)`, nonsingular Newton-Raphson Jacobian with quadratically positive definite
   `∂p/∂θ` and `-∂q/∂θ`, `∂v̄_1/∂q_1 ≠ ∂v̄_1/∂p_1`, and nonzero individual inner products `= 1 / 5`,
   yet `∂v_1/∂q_1 = ∂v_1/∂p_1 = 1 / 5`. The sharp criterion
   `Re(v̄_i)(a - c) + Im(v̄_i)(b - d) ≠ 0` is proved in `vmagSensFromPhasor_ne_iff` and
   `vmagSensFromPhasor_ne_iff_re_sub_ne_zero`.
2. In Section III.B, Remark 2 (`main_final.tex`, lines 493–508, Eqs. (17)–(18) `\label{eq:lsq}`),
   entrywise distinctness `∂v_i/∂q_l ≠ ∂v_i/∂p_l` across buses `i` does not guarantee that the two
   columns of `S_⊥ = [S^v_p(:, l)  S^v_q(:, l)]` are linearly independent on radial distribution
   networks (`remark2_collinear_cols_ac_counterexample` in `PhaselessObservability.lean`). Making
   column linear independence explicit yields `isLeastSquaresSol_busSensitivityCols_iff`,
   `busLeastSquares_min_iff`, `existsUnique_busSensitivityCols_leastSquares`, and
   `busLeastSquares_mulVec_self`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_01471

open Complex (I)
open scoped Matrix

/-! ### 1. Conjugate Voltage Phasor Sensitivity Equations and Uniqueness -/

section PhasorSens

variable {N S : Type*} [Fintype N] [Fintype S]

/-- Conjugate voltage-phasor sensitivity operator
`w_i* ∑_{k ∈ N ∪ S} Y_{ik} v̄_k + v̄_i* ∑_{k ∈ N} Y_{ik} w_k` at PQ bus `i : N`. -/
def phasorSensRhs (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (w : N → ℂ) (i : N) :
    ℂ :=
  star (w i) * busCurrent Y vBar vSlack i + star (vBar i) * ∑ k : N, Y i (Sum.inl k) * w k

theorem phasorSensRhs_def (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (w : N → ℂ)
    (i : N) :
    phasorSensRhs Y vBar vSlack w i =
      star (w i) * busCurrent Y vBar vSlack i + star (vBar i) * ∑ k : N, Y i (Sum.inl k) * w k :=
  rfl

@[simp]
theorem phasorSensRhs_zero (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (i : N) :
    phasorSensRhs Y vBar vSlack 0 i = 0 := by simp [phasorSensRhs]

theorem phasorSensRhs_sub (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ)
    (w₁ w₂ : N → ℂ) (i : N) :
    phasorSensRhs Y vBar vSlack (w₁ - w₂) i =
      phasorSensRhs Y vBar vSlack w₁ i - phasorSensRhs Y vBar vSlack w₂ i := by
  simp only [phasorSensRhs, Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring

private lemma hasDerivAt_busCurrent_curve (Y : Matrix N (N ⊕ S) ℂ) (vBarParam : ℝ → N → ℂ)
    (vSlack : S → ℂ) {dvBar : N → ℂ} {t₀ : ℝ}
    (hdv : ∀ k : N, HasDerivAt (fun t ↦ vBarParam t k) (dvBar k) t₀) (i : N) :
    HasDerivAt (fun t ↦ busCurrent Y (vBarParam t) vSlack i)
      (∑ k : N, Y i (Sum.inl k) * dvBar k) t₀ := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (N ⊕ S)), HasDerivAt
      (fun t ↦ Y i m * Sum.elim (vBarParam t) vSlack m)
      (Sum.elim (fun k ↦ Y i (Sum.inl k) * dvBar k) (fun _ ↦ 0) m) t₀ := by
    rintro (k | s) _
    · simpa [Sum.elim_inl] using
        hasDerivAt_mul_complex (hasDerivAt_const t₀ (Y i (Sum.inl k))) (hdv k)
    · simpa [Sum.elim_inr] using hasDerivAt_const t₀ (Y i (Sum.inr s) * vSlack s)
  refine ((HasDerivAt.fun_sum hterm).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun t ↦ (busCurrent_def Y (vBarParam t) vSlack i).symm).congr_deriv
    (by simp [Fintype.sum_sum_type])

/-- Differentiating `busComplexPower Y (vBarParam t) vSlack i = p_i(t) + j q_i(t)` along a
differentiable phasor curve yields `dp_i - j dq_i = phasorSensRhs Y (vBarParam t₀) vSlack dvBar i`.
-/
theorem hasDerivAt_phasorSens_general (Y : Matrix N (N ⊕ S) ℂ) (vBarParam : ℝ → N → ℂ)
    (vSlack : S → ℂ) (pParam qParam : ℝ → N → ℝ) {dvBar : N → ℂ} {dp dq t₀ : ℝ} {i : N}
    (hpf : ∀ t, busComplexPower Y (vBarParam t) vSlack i =
      (pParam t i : ℂ) + (qParam t i : ℂ) * I)
    (hdv : ∀ k : N, HasDerivAt (fun t ↦ vBarParam t k) (dvBar k) t₀)
    (hdp : HasDerivAt (fun t ↦ pParam t i) dp t₀) (hdq : HasDerivAt (fun t ↦ qParam t i) dq t₀) :
    (dp : ℂ) - (dq : ℂ) * I = phasorSensRhs Y (vBarParam t₀) vSlack dvBar i := by
  have hpq : HasDerivAt (fun t ↦ (pParam t i : ℂ) + (qParam t i : ℂ) * I)
      ((dp : ℂ) + (dq : ℂ) * I) t₀ := by
    rw [hasDerivAt_complex_iff]; exact ⟨by simpa using hdp, by simpa using hdq⟩
  have hlhs : HasDerivAt (fun t ↦ star (busComplexPower Y (vBarParam t) vSlack i))
      ((dp : ℂ) - (dq : ℂ) * I) t₀ :=
    ((hasDerivAt_star_complex hpq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rw [hpf t])).congr_deriv (by simp [sub_eq_add_neg])
  have hrhs : HasDerivAt (fun t ↦ star (busComplexPower Y (vBarParam t) vSlack i))
      (phasorSensRhs Y (vBarParam t₀) vSlack dvBar i) t₀ :=
    ((hasDerivAt_mul_complex (hasDerivAt_star_complex (hdv i))
      (hasDerivAt_busCurrent_curve Y vBarParam vSlack hdv i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by rw [busComplexPower_def, star_mul', star_star]))
      |>.congr_deriv (phasorSensRhs_def Y (vBarParam t₀) vSlack dvBar i).symm
  exact hlhs.unique hrhs

/-- Active-power conjugate voltage-phasor sensitivity equation (`∂p_i/∂p_l = 𝟙_{i=l}`,
`∂q_i/∂p_l = 0`). -/
theorem hasDerivAt_phasorSens_active [DecidableEq N] (Y : Matrix N (N ⊕ S) ℂ)
    (vBarParam : ℝ → N → ℂ) (vSlack : S → ℂ) (pParam qParam : ℝ → N → ℝ) {dvBar : N → ℂ}
    {t₀ : ℝ} {l i : N}
    (hpf : ∀ t, busComplexPower Y (vBarParam t) vSlack i =
      (pParam t i : ℂ) + (qParam t i : ℂ) * I)
    (hdv : ∀ k : N, HasDerivAt (fun t ↦ vBarParam t k) (dvBar k) t₀)
    (hdp : HasDerivAt (fun t ↦ pParam t i) (if i = l then 1 else 0) t₀)
    (hdq : HasDerivAt (fun t ↦ qParam t i) 0 t₀) :
    (if i = l then (1 : ℂ) else 0) = phasorSensRhs Y (vBarParam t₀) vSlack dvBar i := by
  have h := hasDerivAt_phasorSens_general Y vBarParam vSlack pParam qParam hpf hdv hdp hdq
  by_cases hil : i = l <;> simpa [hil] using h

/-- Reactive-power conjugate voltage-phasor sensitivity equation (`∂p_i/∂q_l = 0`,
`∂q_i/∂q_l = 𝟙_{i=l}`). -/
theorem hasDerivAt_phasorSens_reactive [DecidableEq N] (Y : Matrix N (N ⊕ S) ℂ)
    (vBarParam : ℝ → N → ℂ) (vSlack : S → ℂ) (pParam qParam : ℝ → N → ℝ) {dvBar : N → ℂ}
    {t₀ : ℝ} {l i : N}
    (hpf : ∀ t, busComplexPower Y (vBarParam t) vSlack i =
      (pParam t i : ℂ) + (qParam t i : ℂ) * I)
    (hdv : ∀ k : N, HasDerivAt (fun t ↦ vBarParam t k) (dvBar k) t₀)
    (hdp : HasDerivAt (fun t ↦ pParam t i) 0 t₀)
    (hdq : HasDerivAt (fun t ↦ qParam t i) (if i = l then 1 else 0) t₀) :
    (if i = l then (-I : ℂ) else 0) = phasorSensRhs Y (vBarParam t₀) vSlack dvBar i := by
  have h := hasDerivAt_phasorSens_general Y vBarParam vSlack pParam qParam hpf hdv hdp hdq
  by_cases hil : i = l <;> simpa [hil] using h

/-- Any solutions `wp` and `wq` to the active and reactive voltage-phasor sensitivity systems at
bus `l : N` are distinct complex vectors (`wp ≠ wq`). -/
theorem phasorSens_active_ne_reactive [DecidableEq N] {Y : Matrix N (N ⊕ S) ℂ} {vBar : N → ℂ}
    {vSlack : S → ℂ} {wp wq : N → ℂ} {l : N}
    (hp : ∀ i : N, (if i = l then (1 : ℂ) else 0) = phasorSensRhs Y vBar vSlack wp i)
    (hq : ∀ i : N, (if i = l then (-I : ℂ) else 0) = phasorSensRhs Y vBar vSlack wq i) :
    wp ≠ wq := by
  rintro rfl
  have hpl := hp l; have hql := hq l; simp only [↓reduceIte] at hpl hql
  have hre := congrArg Complex.re (hpl.trans hql.symm); norm_num at hre

/-- On a single-PQ-bus network (`[Unique N]`), active and reactive voltage-phasor sensitivities at
bus `l` are distinct entrywise (`wp l ≠ wq l`). -/
theorem phasorSens_active_ne_reactive_unique [Unique N] [DecidableEq N] {Y : Matrix N (N ⊕ S) ℂ}
    {vBar : N → ℂ} {vSlack : S → ℂ} {wp wq : N → ℂ} {l : N}
    (hp : ∀ i : N, (if i = l then (1 : ℂ) else 0) = phasorSensRhs Y vBar vSlack wp i)
    (hq : ∀ i : N, (if i = l then (-I : ℂ) else 0) = phasorSensRhs Y vBar vSlack wq i) :
    wp l ≠ wq l := fun hval ↦
  phasorSens_active_ne_reactive hp hq (funext fun i ↦ by rw [Subsingleton.elim i l, hval])

/-- If `phasorSensRhs Y vBar vSlack` has trivial `ℝ`-kernel, any right-hand side admits at most one
solution `w : N → ℂ`. -/
theorem phasorSensRhs_eq_of_ker_zero {Y : Matrix N (N ⊕ S) ℂ} {vBar : N → ℂ} {vSlack : S → ℂ}
    (hker : ∀ w : N → ℂ, (∀ i : N, phasorSensRhs Y vBar vSlack w i = 0) → w = 0)
    {w₁ w₂ rhs : N → ℂ} (hw₁ : ∀ i : N, rhs i = phasorSensRhs Y vBar vSlack w₁ i)
    (hw₂ : ∀ i : N, rhs i = phasorSensRhs Y vBar vSlack w₂ i) : w₁ = w₂ :=
  sub_eq_zero.mp <| hker (w₁ - w₂) fun i ↦ by rw [phasorSensRhs_sub, ← hw₁ i, ← hw₂ i, sub_self]

end PhasorSens

/-! ### 2. Polar Jacobian Bridge and Voltage Magnitude Sensitivity Representation -/

/-- Voltage-magnitude sensitivity `(1 / v_i) Re(v̄_i* dv̄_i)` from `v_i`, `v̄_i`, and `dv̄_i`. -/
def vmagSensFromPhasor (v_i : ℝ) (vBar_i dvBar : ℂ) : ℝ := v_i⁻¹ * (star vBar_i * dvBar).re

theorem vmagSensFromPhasor_def (v_i : ℝ) (vBar_i dvBar : ℂ) :
    vmagSensFromPhasor v_i vBar_i dvBar = v_i⁻¹ * (star vBar_i * dvBar).re := rfl

/-- Chain-rule derivative `d(v e^{jθ})/dx = (dv/dx) e^{jθ} + (dθ/dx) (j v e^{jθ})`. -/
theorem hasDerivAt_polarPhasor_comp {v θ : ℝ → ℝ} {dv dθ x₀ : ℝ}
    (hv : HasDerivAt v dv x₀) (hθ : HasDerivAt θ dθ x₀) :
    HasDerivAt (fun x ↦ polarPhasor (v x) (θ x))
      ((dv : ℂ) * Complex.exp ((θ x₀ : ℂ) * I) +
        (dθ : ℂ) * (I * polarPhasor (v x₀) (θ x₀))) x₀ := by
  rw [hasDerivAt_complex_iff]
  refine ⟨((hv.mul ((Real.hasDerivAt_cos (θ x₀)).comp x₀ hθ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ polarPhasor_re (v x) (θ x))).congr_deriv ?_,
    ((hv.mul ((Real.hasDerivAt_sin (θ x₀)).comp x₀ hθ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ polarPhasor_im (v x) (θ x))).congr_deriv ?_⟩
  · simp only [Function.comp_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.I_re, Complex.I_im, polarPhasor_im]
    ring
  · simp only [Function.comp_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im, polarPhasor_re]
    ring

private lemma star_polarPhasor_mul_tangent (v₀ θ₀ dv dθ : ℝ) :
    (star (polarPhasor v₀ θ₀) *
      ((dv : ℂ) * Complex.exp ((θ₀ : ℂ) * I) + (dθ : ℂ) * (I * polarPhasor v₀ θ₀))).re =
      v₀ * dv := by
  have hexp : star (polarPhasor v₀ θ₀) * Complex.exp ((θ₀ : ℂ) * I) = (v₀ : ℂ) := by
    rw [star_polarPhasor, mul_assoc, ← Complex.exp_add]
    have harg : ((-θ₀ : ℝ) : ℂ) * I + (θ₀ : ℂ) * I = 0 := by push_cast; ring
    rw [harg, Complex.exp_zero, mul_one]
  have hnorm : star (polarPhasor v₀ θ₀) * polarPhasor v₀ θ₀ = ((v₀ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, polarPhasor_mul_star_self]
  have hprod : star (polarPhasor v₀ θ₀) *
      ((dv : ℂ) * Complex.exp ((θ₀ : ℂ) * I) + (dθ : ℂ) * (I * polarPhasor v₀ θ₀)) =
      ((v₀ * dv : ℝ) : ℂ) + ((v₀ ^ 2 * dθ : ℝ) : ℂ) * I := by
    calc _ = (dv : ℂ) * (star (polarPhasor v₀ θ₀) * Complex.exp ((θ₀ : ℂ) * I)) +
            (dθ : ℂ) * I * (star (polarPhasor v₀ θ₀) * polarPhasor v₀ θ₀) := by ring
      _ = _ := by rw [hexp, hnorm]; push_cast; ring
  rw [hprod]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- Representation of voltage-magnitude derivatives via complex phasor derivatives when `v x₀ ≠ 0`.
-/
theorem vmag_deriv_eq_vmagSensFromPhasor {v θ : ℝ → ℝ} {dv dθ x₀ : ℝ} {dvBar : ℂ}
    (hv : HasDerivAt v dv x₀) (hθ : HasDerivAt θ dθ x₀) (hv0 : v x₀ ≠ 0)
    (hdvBar : HasDerivAt (fun x ↦ polarPhasor (v x) (θ x)) dvBar x₀) :
    dv = (v x₀)⁻¹ * (star (polarPhasor (v x₀) (θ x₀)) * dvBar).re ∧
      dv = vmagSensFromPhasor (v x₀) (polarPhasor (v x₀) (θ x₀)) dvBar := by
  have hre : (v x₀)⁻¹ * (star (polarPhasor (v x₀) (θ x₀)) * dvBar).re = dv := by
    rw [hdvBar.unique (hasDerivAt_polarPhasor_comp hv hθ), star_polarPhasor_mul_tangent,
      inv_mul_cancel_left₀ hv0]
  exact ⟨hre.symm, hre.symm⟩

/-- Rectangular expansion `vmagSensFromPhasor v_i vBar_i (a + j b) = v_i⁻¹ (Re(v̄_i)a + Im(v̄_i)b)`.
-/
theorem vmagSensFromPhasor_rect (v_i : ℝ) (vBar_i : ℂ) (a b : ℝ) :
    vmagSensFromPhasor v_i vBar_i ((a : ℂ) + (b : ℂ) * I) =
      v_i⁻¹ * (vBar_i.re * a + vBar_i.im * b) := by
  rw [vmagSensFromPhasor_def]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private def polarTangent {N : Type*} (θ v dθ dv : N → ℝ) (k : N) : ℂ :=
  (dv k : ℂ) * Complex.exp ((θ k : ℂ) * I) + (dθ k : ℂ) * (I * polarPhasor (v k) (θ k))

private lemma polarTangent_apply {N : Type*} (θ v dθ dv : N → ℝ) (k : N) :
    polarTangent θ v dθ dv k =
      (dv k : ℂ) * Complex.exp ((θ k : ℂ) * I) + (dθ k : ℂ) * (I * polarPhasor (v k) (θ k)) := rfl

private lemma polarTangent_decomp {N : Type*} (θ v : N → ℝ) (hv : ∀ k : N, v k ≠ 0) (w : N → ℂ) :
    let z : N → ℂ := fun k ↦ Complex.exp (((-θ k : ℝ) : ℂ) * I) * w k
    w = polarTangent θ v (fun k ↦ (z k).im / v k) (fun k ↦ (z k).re) := by
  intro z; ext k
  have hz : ((z k).re : ℂ) + (((z k).im / v k : ℝ) : ℂ) * (I * (v k : ℂ)) = z k := by
    calc _ = ((z k).re : ℂ) + ((v k * ((z k).im / v k) : ℝ) : ℂ) * I := by push_cast; ring
      _ = z k := by rw [mul_div_cancel₀ _ (hv k)]; exact Complex.re_add_im (z k)
  have hexp : Complex.exp ((θ k : ℂ) * I) * Complex.exp (((-θ k : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]
    have harg : (θ k : ℂ) * I + ((-θ k : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [harg, Complex.exp_zero]
  calc w k = Complex.exp ((θ k : ℂ) * I) * z k := by dsimp [z]; rw [← mul_assoc, hexp, one_mul]
    _ = _ := by rw [← hz, polarTangent_apply, polarPhasor_def]; ring

private lemma phasorSensRhs_coord_curve {N S : Type*} [Fintype N] [Fintype S]
    (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θParam vParam : ℝ → N → ℝ) {dw : N → ℂ} {t₀ : ℝ}
    {i : N}
    (hc : ∃ c, HasDerivAt (fun t ↦
      busComplexPower Y (fun j ↦ polarPhasor (vParam t j) (θParam t j)) vSlack i) c t₀)
    (hdv : ∀ m : N, HasDerivAt (fun t ↦ polarPhasor (vParam t m) (θParam t m)) (dw m) t₀) :
    ((deriv (fun t ↦ pqActivePower Y vSlack (θParam t) (vParam t) i) t₀ : ℝ) : ℂ) -
        ((deriv (fun t ↦ pqReactivePower Y vSlack (θParam t) (vParam t) i) t₀ : ℝ) : ℂ) * I =
      phasorSensRhs Y (fun j ↦ polarPhasor (vParam t₀ j) (θParam t₀ j)) vSlack dw i := by
  obtain ⟨c, hc⟩ := hc; obtain ⟨hre, him⟩ := hasDerivAt_complex_iff.mp hc
  exact hasDerivAt_phasorSens_general Y _ vSlack
    (fun t j ↦ pqActivePower Y vSlack (θParam t) (vParam t) j)
    (fun t j ↦ pqReactivePower Y vSlack (θParam t) (vParam t) j)
    (fun _ ↦ (Complex.re_add_im _).symm) hdv
    (hre.congr_deriv hre.deriv.symm) (him.congr_deriv him.deriv.symm)

section PolarJacobianLink

variable {N S : Type*} [Fintype N] [DecidableEq N] [Fintype S]

private lemma phasorSensRhs_polarTangent (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v dθ dv : N → ℝ) (i : N) :
    phasorSensRhs Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack (polarTangent θ v dθ dv) i =
      (((acPowerFlowJacobian Y vSlack θ v *ᵥ Sum.elim dθ dv) (Sum.inl i) : ℝ) : ℂ) -
        (((acPowerFlowJacobian Y vSlack θ v *ᵥ Sum.elim dθ dv) (Sum.inr i) : ℝ) : ℂ) * I := by
  let vBar : N → ℂ := fun j ↦ polarPhasor (v j) (θ j)
  have hθ_col (k : N) : (jacobianPTheta Y vSlack θ v i k : ℂ) -
      (jacobianQTheta Y vSlack θ v i k : ℂ) * I =
      phasorSensRhs Y vBar vSlack (Pi.single k (I * vBar k) : N → ℂ) i := by
    have hc : ∃ c, HasDerivAt (fun t ↦ busComplexPower Y
        (fun j ↦ polarPhasor (v j) (Function.update θ k t j)) vSlack i) c (θ k) := by
      rcases eq_or_ne i k with rfl | hik
      · exact ⟨_, hasDerivAt_busComplexPower_theta_diag Y vSlack θ v i⟩
      · exact ⟨_, hasDerivAt_busComplexPower_theta_offDiag Y vSlack θ v hik⟩
    have hdv (m : N) : HasDerivAt (fun t ↦ polarPhasor (v m) (Function.update θ k t m))
        ((Pi.single k (I * vBar k) : N → ℂ) m) (θ k) := by
      rcases eq_or_ne m k with rfl | hmk
      · exact ((hasDerivAt_polarPhasor_comp (hasDerivAt_const (θ m) (v m))
          (hasDerivAt_id (θ m))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp [vBar])
      · exact ((hasDerivAt_const (θ k) (vBar m)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [Function.update_of_ne hmk, vBar]))
          |>.congr_deriv (by simp [Pi.single_eq_of_ne hmk])
    simpa [jacobianPTheta_apply, jacobianQTheta_apply, Function.update_eq_self, vBar] using
      phasorSensRhs_coord_curve Y vSlack (fun t ↦ Function.update θ k t) (fun _ ↦ v) hc hdv
  have hv_col (k : N) : (jacobianPV Y vSlack θ v i k : ℂ) -
      (jacobianQV Y vSlack θ v i k : ℂ) * I =
      phasorSensRhs Y vBar vSlack (Pi.single k (Complex.exp ((θ k : ℂ) * I)) : N → ℂ) i := by
    have hc : ∃ c, HasDerivAt (fun t ↦ busComplexPower Y
        (fun j ↦ polarPhasor (Function.update v k t j) (θ j)) vSlack i) c (v k) := by
      rcases eq_or_ne i k with rfl | hik
      · exact ⟨_, hasDerivAt_busComplexPower_mag_diag Y vSlack θ v i⟩
      · exact ⟨_, hasDerivAt_busComplexPower_mag_offDiag Y vSlack θ v hik⟩
    have hdv (m : N) : HasDerivAt (fun t ↦ polarPhasor (Function.update v k t m) (θ m))
        ((Pi.single k (Complex.exp ((θ k : ℂ) * I)) : N → ℂ) m) (v k) := by
      rcases eq_or_ne m k with rfl | hmk
      · exact ((hasDerivAt_polarPhasor_comp (hasDerivAt_id (v m))
          (hasDerivAt_const (v m) (θ m))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp)
      · exact ((hasDerivAt_const (v k) (vBar m)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [Function.update_of_ne hmk, vBar]))
          |>.congr_deriv (by simp [Pi.single_eq_of_ne hmk])
    simpa [jacobianPV_apply, jacobianQV_apply, Function.update_eq_self, vBar] using
      phasorSensRhs_coord_curve Y vSlack (fun _ ↦ θ) (fun t ↦ Function.update v k t) hc hdv
  let L : (N → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ phasorSensRhs Y vBar vSlack w i
      map_add' := fun w₁ w₂ ↦ by
        simp only [phasorSensRhs, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r w ↦ by
        simp only [phasorSensRhs, Pi.smul_apply, Complex.real_smul, star_mul', RCLike.star_def,
          Complex.conj_ofReal, RingHom.id_apply, mul_add, Finset.mul_sum]
        exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring) }
  have htan : polarTangent θ v dθ dv = ∑ k : N,
      (dθ k • (Pi.single k (I * vBar k) : N → ℂ) +
        dv k • (Pi.single k (Complex.exp ((θ k : ℂ) * I)) : N → ℂ)) := by
    ext m; simp [polarTangent_apply, vBar, Finset.sum_add_distrib, Complex.real_smul,
      Pi.single_apply, add_comm]
  change L (polarTangent θ v dθ dv) = _
  rw [htan, map_sum, acPowerFlowJacobian_def, powerFlowJacobian_def, Matrix.fromBlocks_mulVec]
  simp only [map_add, map_smul, L, LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul, ← hθ_col,
    ← hv_col, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct,
    Function.comp_apply]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma polar_system_of_phasorSensRhs (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v Δp Δq : N → ℝ) (hv : ∀ k : N, v k ≠ 0) (w : N → ℂ)
    (hw : ∀ i : N, (Δp i : ℂ) - (Δq i : ℂ) * I =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack w i) :
    ∃ dθ dv : N → ℝ, w = polarTangent θ v dθ dv ∧
      acPowerFlowJacobian Y vSlack θ v *ᵥ Sum.elim dθ dv = Sum.elim Δp Δq ∧
      ∀ i : N, vmagSensFromPhasor (v i) (polarPhasor (v i) (θ i)) (w i) = dv i := by
  let z : N → ℂ := fun k ↦ Complex.exp (((-θ k : ℝ) : ℂ) * I) * w k
  let dθ : N → ℝ := fun k ↦ (z k).im / v k
  let dv : N → ℝ := fun k ↦ (z k).re
  have hw_eq : w = polarTangent θ v dθ dv := polarTangent_decomp θ v hv w
  refine ⟨dθ, dv, hw_eq, ?_, fun i ↦ ?_⟩
  · ext (m | m)
    · have hm := phasorSensRhs_polarTangent Y vSlack θ v dθ dv m
      rw [← hw_eq, ← hw m] at hm; simpa using (congrArg Complex.re hm).symm
    · have hm := phasorSensRhs_polarTangent Y vSlack θ v dθ dv m
      rw [← hw_eq, ← hw m] at hm; simpa [sub_eq_add_neg] using (congrArg Complex.im hm).symm
  · rw [vmagSensFromPhasor_def, show w i = polarTangent θ v dθ dv i from congr_fun hw_eq i,
      polarTangent_apply, star_polarPhasor_mul_tangent, inv_mul_cancel_left₀ (hv i)]

/-- Nonsingularity of `acPowerFlowJacobian Y vSlack θ v` with `∀ k, v k ≠ 0` implies that
`phasorSensRhs` has trivial `ℝ`-kernel. -/
theorem phasorSensRhs_ker_zero_of_isUnit_jacobian {Y : Matrix N (N ⊕ S) ℂ} {vSlack : S → ℂ}
    {θ v : N → ℝ} (hJ : IsUnit (acPowerFlowJacobian Y vSlack θ v)) (hv : ∀ k : N, v k ≠ 0)
    (w : N → ℂ) (hw : ∀ i : N, phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack w i = 0) :
    w = 0 := by
  obtain ⟨dθ, dv, hw_eq, hJ_mul, _⟩ :=
    polar_system_of_phasorSensRhs Y vSlack θ v 0 0 hv w fun i ↦ by rw [hw i]; simp
  have hzero : Sum.elim dθ dv = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hJ) (by simpa using hJ_mul)
  rw [hw_eq]; ext k
  rw [polarTangent_apply, show dθ k = 0 from congr_fun hzero (Sum.inl k),
    show dv k = 0 from congr_fun hzero (Sum.inr k)]; simp

/-- When `acPowerFlowJacobian Y vSlack θ v` is nonsingular and `∀ k, v k ≠ 0`, any active-power
phasor sensitivity solution `wp` at bus `l` satisfies `sensVP J i l = vmagSensFromPhasor ...`. -/
theorem sensVP_eq_vmagSensFromPhasor {Y : Matrix N (N ⊕ S) ℂ} {vSlack : S → ℂ} {θ v : N → ℝ}
    (hJ : IsUnit (acPowerFlowJacobian Y vSlack θ v)) (hv : ∀ k : N, v k ≠ 0) {wp : N → ℂ} {l : N}
    (hp : ∀ i : N, (if i = l then (1 : ℂ) else 0) =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack wp i) (i : N) :
    sensVP (acPowerFlowJacobian Y vSlack θ v) i l =
      vmagSensFromPhasor (v i) (polarPhasor (v i) (θ i)) (wp i) := by
  obtain ⟨dθ, dv, _, hJ_mul, hvmag⟩ :=
    polar_system_of_phasorSensRhs Y vSlack θ v (Pi.single l 1) 0 hv wp fun m ↦ by
      rw [← hp m]; by_cases hml : m = l <;> simp [hml]
  have hdv := (powerFlowJacobian_mulVec_iff_inv hJ dθ dv (Pi.single l 1) 0).2 hJ_mul
  rw [wideSensitivity_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
    Matrix.mulVec_single_one] at hdv
  exact (congr_fun hdv i).symm.trans (hvmag i).symm

/-- When `acPowerFlowJacobian Y vSlack θ v` is nonsingular and `∀ k, v k ≠ 0`, any reactive-power
phasor sensitivity solution `wq` at bus `l` satisfies `sensVQ J i l = vmagSensFromPhasor ...`. -/
theorem sensVQ_eq_vmagSensFromPhasor {Y : Matrix N (N ⊕ S) ℂ} {vSlack : S → ℂ} {θ v : N → ℝ}
    (hJ : IsUnit (acPowerFlowJacobian Y vSlack θ v)) (hv : ∀ k : N, v k ≠ 0) {wq : N → ℂ} {l : N}
    (hq : ∀ i : N, (if i = l then (-I : ℂ) else 0) =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack wq i) (i : N) :
    sensVQ (acPowerFlowJacobian Y vSlack θ v) i l =
      vmagSensFromPhasor (v i) (polarPhasor (v i) (θ i)) (wq i) := by
  obtain ⟨dθ, dv, _, hJ_mul, hvmag⟩ :=
    polar_system_of_phasorSensRhs Y vSlack θ v 0 (Pi.single l 1) hv wq fun m ↦ by
      rw [← hq m]; by_cases hml : m = l <;> simp [hml]
  have hdv := (powerFlowJacobian_mulVec_iff_inv hJ dθ dv 0 (Pi.single l 1)).2 hJ_mul
  rw [wideSensitivity_mulVec_sumElim, Matrix.mulVec_zero, zero_add,
    Matrix.mulVec_single_one] at hdv
  exact (congr_fun hdv i).symm.trans (hvmag i).symm

/-- When `acPowerFlowJacobian Y vSlack θ v` is nonsingular and `∀ k, v k ≠ 0`, the active-power
conjugate voltage-phasor sensitivity system admits a unique solution `wp : N → ℂ`. -/
theorem existsUnique_phasorSens_active {Y : Matrix N (N ⊕ S) ℂ} {vSlack : S → ℂ} {θ v : N → ℝ}
    (hJ : IsUnit (acPowerFlowJacobian Y vSlack θ v)) (hv : ∀ k : N, v k ≠ 0) (l : N) :
    ∃! wp : N → ℂ, ∀ i : N, (if i = l then (1 : ℂ) else 0) =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack wp i := by
  let J := acPowerFlowJacobian Y vSlack θ v
  let dθ : N → ℝ := fun i ↦ sensThetaP J i l
  let dv : N → ℝ := fun i ↦ sensVP J i l
  have hmul : J *ᵥ Sum.elim dθ dv = Sum.elim (Pi.single l 1) (0 : N → ℝ) := by
    rw [(powerFlowJacobian_mulVec_iff_inv hJ dθ dv (Pi.single l 1) 0).1, Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [dθ, dv, J, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsol : ∀ i : N, (if i = l then (1 : ℂ) else 0) =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack (polarTangent θ v dθ dv) i := by
    intro i
    rw [phasorSensRhs_polarTangent, show acPowerFlowJacobian Y vSlack θ v = J from rfl, hmul]
    by_cases hil : i = l <;> simp [hil]
  exact ⟨polarTangent θ v dθ dv, hsol, fun w hw ↦
    phasorSensRhs_eq_of_ker_zero (phasorSensRhs_ker_zero_of_isUnit_jacobian hJ hv) hw hsol⟩

/-- When `acPowerFlowJacobian Y vSlack θ v` is nonsingular and `∀ k, v k ≠ 0`, the reactive-power
conjugate voltage-phasor sensitivity system admits a unique solution `wq : N → ℂ`. -/
theorem existsUnique_phasorSens_reactive {Y : Matrix N (N ⊕ S) ℂ} {vSlack : S → ℂ} {θ v : N → ℝ}
    (hJ : IsUnit (acPowerFlowJacobian Y vSlack θ v)) (hv : ∀ k : N, v k ≠ 0) (l : N) :
    ∃! wq : N → ℂ, ∀ i : N, (if i = l then (-I : ℂ) else 0) =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack wq i := by
  let J := acPowerFlowJacobian Y vSlack θ v
  let dθ : N → ℝ := fun i ↦ sensThetaQ J i l
  let dv : N → ℝ := fun i ↦ sensVQ J i l
  have hmul : J *ᵥ Sum.elim dθ dv = Sum.elim (0 : N → ℝ) (Pi.single l 1) := by
    rw [(powerFlowJacobian_mulVec_iff_inv hJ dθ dv 0 (Pi.single l 1)).1, Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [dθ, dv, J, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsol : ∀ i : N, (if i = l then (-I : ℂ) else 0) =
      phasorSensRhs Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack (polarTangent θ v dθ dv) i := by
    intro i
    rw [phasorSensRhs_polarTangent, show acPowerFlowJacobian Y vSlack θ v = J from rfl, hmul]
    by_cases hil : i = l <;> simp [hil]
  exact ⟨polarTangent θ v dθ dv, hsol, fun w hw ↦
    phasorSensRhs_eq_of_ker_zero (phasorSensRhs_ker_zero_of_isUnit_jacobian hJ hv) hw hsol⟩

end PolarJacobianLink

/-! ### 3. Distinct Voltage Magnitude Sensitivities and Passive AC Network Counterexample -/

/-- Coordinate-free condition for `vmagSensFromPhasor v_i vBar_i dvBar_q ≠
vmagSensFromPhasor v_i vBar_i dvBar_p` when `v_i ≠ 0`. -/
theorem vmagSensFromPhasor_ne_iff_re_sub_ne_zero {v_i : ℝ} (hv : v_i ≠ 0)
    (vBar_i dvBar_q dvBar_p : ℂ) :
    vmagSensFromPhasor v_i vBar_i dvBar_q ≠ vmagSensFromPhasor v_i vBar_i dvBar_p ↔
      (star vBar_i * (dvBar_q - dvBar_p)).re ≠ 0 := by
  rw [vmagSensFromPhasor_def, vmagSensFromPhasor_def, mul_sub, Complex.sub_re, ne_eq,
    ← sub_eq_zero, ← mul_sub, mul_eq_zero, inv_eq_zero, or_iff_right hv, ← ne_eq]

/-- Rectangular condition `vBar_i.re * (a - c) + vBar_i.im * (b - d) ≠ 0` for distinct active and
reactive voltage-magnitude sensitivities when `v_i ≠ 0`. -/
theorem vmagSensFromPhasor_ne_iff {v_i : ℝ} (hv : v_i ≠ 0) (vBar_i : ℂ) (a b c d : ℝ) :
    vmagSensFromPhasor v_i vBar_i ((a : ℂ) + (b : ℂ) * I) ≠
        vmagSensFromPhasor v_i vBar_i ((c : ℂ) + (d : ℂ) * I) ↔
      vBar_i.re * (a - c) + vBar_i.im * (b - d) ≠ 0 := by
  rw [vmagSensFromPhasor_rect, vmagSensFromPhasor_rect, ne_eq, ← sub_eq_zero, ← mul_sub,
    mul_eq_zero, inv_eq_zero, or_iff_right hv]
  have hsub : vBar_i.re * a + vBar_i.im * b - (vBar_i.re * c + vBar_i.im * d) =
      vBar_i.re * (a - c) + vBar_i.im * (b - d) := by ring
  rw [hsub, ← ne_eq]

/-- Explicit passive inductive 2-bus radial AC network (`N = Unit`, `S = Unit`) satisfying positive
active/reactive loads with power factor in `(0, 1)`, nonsingular Newton-Raphson Jacobian with
quadratically positive definite `jacobianPTheta` and `-jacobianQTheta`, distinct phasor
sensitivities `wq () ≠ wp ()` with nonzero individual inner products `= 1 / 5`, and yet equal
voltage-magnitude sensitivities `sensVQ = vmagSensFromPhasor (wq) = 1/5 = vmagSensFromPhasor (wp) =
sensVP`. -/
theorem lemma2_ac_network_counterexample :
    let Y : Matrix Unit (Unit ⊕ Unit) ℂ :=
      Matrix.of fun _ k ↦ Sum.elim (fun _ ↦ (2 : ℂ) - 2 * I) (fun _ ↦ (-2 : ℂ) + 2 * I) k
    let vSlack : Unit → ℂ := fun _ ↦ (3 / 4 : ℂ)
    let θ : Unit → ℝ := fun _ ↦ 0
    let v : Unit → ℝ := fun _ ↦ 1
    let vBar : Unit → ℂ := fun i ↦ polarPhasor (v i) (θ i)
    let wp : Unit → ℂ := fun _ ↦ (1 / 5 : ℂ) + (1 / 3 : ℂ) * I
    let wq : Unit → ℂ := fun _ ↦ (1 / 5 : ℂ) - (1 / 3 : ℂ) * I
    (pqActivePower Y vSlack θ v () = 1 / 2 ∧ pqReactivePower Y vSlack θ v () = 1 / 2 ∧
      powerFactor (1 / 2) (1 / 2) ∈ Set.Ioo 0 1) ∧
    (IsUnit (acPowerFlowJacobian Y vSlack θ v) ∧ IsQuadPosDef (jacobianPTheta Y vSlack θ v) ∧
      IsQuadPosDef (-jacobianQTheta Y vSlack θ v)) ∧
    ((∀ i : Unit, (if i = () then (1 : ℂ) else 0) = phasorSensRhs Y vBar vSlack wp i) ∧
      (∀ i : Unit, (if i = () then (-I : ℂ) else 0) = phasorSensRhs Y vBar vSlack wq i) ∧
      wq () ≠ wp () ∧ (vBar ()).re * (1 / 5) + (vBar ()).im * (-1 / 3) = 1 / 5 ∧
      (vBar ()).re * (1 / 5) + (vBar ()).im * (1 / 3) = 1 / 5) ∧
    (vmagSensFromPhasor (v ()) (vBar ()) (wq ()) = 1 / 5 ∧
      sensVQ (acPowerFlowJacobian Y vSlack θ v) () () = 1 / 5 ∧
      vmagSensFromPhasor (v ()) (vBar ()) (wp ()) = 1 / 5 ∧
      sensVP (acPowerFlowJacobian Y vSlack θ v) () () = 1 / 5 ∧
      sensVQ (acPowerFlowJacobian Y vSlack θ v) () () =
        sensVP (acPowerFlowJacobian Y vSlack θ v) () ()) := by
  intro Y vSlack θ v vBar wp wq
  have hvBar : vBar () = 1 := by simp [vBar, v, θ]
  have hcur : busCurrent Y vBar vSlack () = (1 / 2 : ℂ) - (1 / 2 : ℂ) * I := by
    rw [busCurrent_def, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, hvBar, Y,
      vSlack, Matrix.of_apply]; ring
  have hS : busComplexPower Y vBar vSlack () = (1 / 2 : ℂ) + (1 / 2 : ℂ) * I := by
    rw [busComplexPower_def, hvBar, one_mul, hcur]; apply Complex.ext <;> simp
  have hp : pqActivePower Y vSlack θ v () = 1 / 2 := by
    rw [pqActivePower_def]; change (busComplexPower Y vBar vSlack ()).re = 1 / 2; rw [hS]; norm_num
  have hq : pqReactivePower Y vSlack θ v () = 1 / 2 := by
    rw [pqReactivePower_def]
    change (busComplexPower Y vBar vSlack ()).im = 1 / 2; rw [hS]; norm_num
  have hpf : powerFactor (1 / 2) (1 / 2) ∈ Set.Ioo 0 1 :=
    ⟨(powerFactor_mem_Ioc (by norm_num) _).1, by
      rw [powerFactor_def, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hJpθ : jacobianPTheta Y vSlack θ v () () = 3 / 2 := by
    rw [jacobianPTheta_apply_diag, hq]; norm_num [v, Y]
  have hJqθ : jacobianQTheta Y vSlack θ v () () = -(3 / 2) := by
    rw [jacobianQTheta_apply_diag, hp]; norm_num [v, Y]
  have hJpv : jacobianPV Y vSlack θ v () () = 5 / 2 := by
    rw [jacobianPV_apply_diag Y vSlack θ v (by norm_num : v () ≠ 0), hp]; norm_num [v, Y]
  have hJqv : jacobianQV Y vSlack θ v () () = 5 / 2 := by
    rw [jacobianQV_apply_diag Y vSlack θ v (by norm_num : v () ≠ 0), hq]; norm_num [v, Y]
  have hqpd {A : Matrix Unit Unit ℝ} (hA : A () () = 3 / 2) : IsQuadPosDef A := by
    rw [isQuadPosDef_iff]; intro x hx
    have hsq : 0 < x () ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hx (funext fun ⟨⟩ ↦ h0)
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton, hA]; nlinarith
  have hJunit : IsUnit (acPowerFlowJacobian Y vSlack θ v) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
    have hdiff : acPowerFlowJacobian Y vSlack θ v *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have h1 := congr_fun hdiff (Sum.inl ()); have h2 := congr_fun hdiff (Sum.inr ())
    simp only [acPowerFlowJacobian_def, powerFlowJacobian_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Pi.sub_apply, Pi.zero_apply, hJpθ, hJpv, hJqθ, hJqv] at h1 h2
    ext (⟨⟩ | ⟨⟩) <;> linarith
  have hwp_sol : ∀ i : Unit,
      (if i = () then (1 : ℂ) else 0) = phasorSensRhs Y vBar vSlack wp i := by
    intro i; cases i; simp only [↓reduceIte, phasorSensRhs_def, hcur, hvBar, Finset.univ_unique,
      Finset.sum_singleton, Y, wp, Matrix.of_apply, Sum.elim_inl]
    apply Complex.ext <;> simp <;> norm_num
  have hwq_sol : ∀ i : Unit,
      (if i = () then (-I : ℂ) else 0) = phasorSensRhs Y vBar vSlack wq i := by
    intro i; cases i; simp only [↓reduceIte, phasorSensRhs_def, hcur, hvBar, Finset.univ_unique,
      Finset.sum_singleton, Y, wq, Matrix.of_apply, Sum.elim_inl]
    apply Complex.ext <;> simp <;> norm_num
  have hvmag_q : vmagSensFromPhasor (v ()) (vBar ()) (wq ()) = 1 / 5 := by
    simp only [vmagSensFromPhasor_def, hvBar, v, wq]; norm_num
  have hvmag_p : vmagSensFromPhasor (v ()) (vBar ()) (wp ()) = 1 / 5 := by
    simp only [vmagSensFromPhasor_def, hvBar, v, wp]; norm_num
  have hv_ne : ∀ k : Unit, v k ≠ 0 := fun _ ↦ one_ne_zero
  have hsens_vq := (sensVQ_eq_vmagSensFromPhasor hJunit hv_ne hwq_sol ()).trans hvmag_q
  have hsens_vp := (sensVP_eq_vmagSensFromPhasor hJunit hv_ne hwp_sol ()).trans hvmag_p
  refine ⟨⟨hp, hq, hpf⟩, ⟨hJunit, hqpd hJpθ, hqpd (by simp [Matrix.neg_apply, hJqθ])⟩,
    ⟨hwp_sol, hwq_sol, (phasorSens_active_ne_reactive_unique hwp_sol hwq_sol).symm, ?_, ?_⟩,
    ⟨hvmag_q, hsens_vq, hvmag_p, hsens_vp, hsens_vq.trans hsens_vp.symm⟩⟩ <;>
    · rw [hvBar]; norm_num

/-! ### 4. Single-Bus Complex Power Least Squares -/

section SingleBusLeastSquares

variable {N : Type*}

/-- Tall `n × 2` single-bus sensitivity matrix `S_⊥` with columns `[∂v/∂p_l, ∂v/∂q_l]`. -/
def busSensitivityCols (S_vp S_vq : Matrix N N ℝ) (l : N) : Matrix N (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (S_vp i l) (fun _ ↦ S_vq i l) j

theorem busSensitivityCols_def (S_vp S_vq : Matrix N N ℝ) (l : N) :
    busSensitivityCols S_vp S_vq l =
      Matrix.of fun i j ↦ Fin.cases (S_vp i l) (fun _ ↦ S_vq i l) j := rfl

@[simp]
theorem busSensitivityCols_apply_zero (S_vp S_vq : Matrix N N ℝ) (l i : N) :
    busSensitivityCols S_vp S_vq l i 0 = S_vp i l := rfl

@[simp]
theorem busSensitivityCols_apply_one (S_vp S_vq : Matrix N N ℝ) (l i : N) :
    busSensitivityCols S_vp S_vq l i 1 = S_vq i l := rfl

theorem busSensitivityCols_mulVec (S_vp S_vq : Matrix N N ℝ) (l : N) (Δx : Fin 2 → ℝ) :
    busSensitivityCols S_vp S_vq l *ᵥ Δx =
      Δx 0 • (fun i ↦ S_vp i l) + Δx 1 • (fun i ↦ S_vq i l) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Trivial kernel of `busSensitivityCols S_vp S_vq l` is equivalent to linear independence of its
active and reactive sensitivity columns. -/
theorem ker_busSensitivityCols_eq_zero_iff_linearIndependent (S_vp S_vq : Matrix N N ℝ) (l : N) :
    (∀ Δx : Fin 2 → ℝ, busSensitivityCols S_vp S_vq l *ᵥ Δx = 0 ↔ Δx = 0) ↔
      LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l] := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hker g hg j ↦ congr_fun ((hker g).mp ?_) j, fun hli Δx ↦
    ⟨fun hmul ↦ funext fun j ↦ hli Δx ?_ j, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩⟩
  · rw [busSensitivityCols_mulVec]; simpa [Fin.sum_univ_two] using hg
  · rw [Fin.sum_univ_two]; simpa [busSensitivityCols_mulVec] using hmul

end SingleBusLeastSquares

section SingleBusLeastSquaresFintype

variable {N : Type*} [Fintype N]

private lemma ker_zero_imp_posDef_busSensitivityCols {S_vp S_vq : Matrix N N ℝ} {l : N}
    (hker : ∀ Δx : Fin 2 → ℝ, busSensitivityCols S_vp S_vq l *ᵥ Δx = 0 ↔ Δx = 0) :
    ((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l).PosDef := by
  let S := busSensitivityCols S_vp S_vq l
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext a b; simp [Matrix.mul_apply, mul_comm], fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h0 ↦ hx ((hker x).mp h0) : S *ᵥ x ≠ 0)
  have hquad : dotProduct (star x) ((Sᵀ * S) *ᵥ x) = ∑ i : N, (S *ᵥ x) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [hquad]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ((S *ᵥ x) i)) (Finset.mem_univ i₀))

private lemma isUnit_det_gram_busSensitivityCols {S_vp S_vq : Matrix N N ℝ} {l : N}
    (hli : LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l]) :
    IsUnit ((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l).det :=
  Matrix.isUnit_iff_isUnit_det _ |>.mp
    (ker_zero_imp_posDef_busSensitivityCols
      ((ker_busSensitivityCols_eq_zero_iff_linearIndependent S_vp S_vq l).mpr hli)).isUnit

/-- Four-way equivalence (`List.TFAE`) for full column rank of `busSensitivityCols S_vp S_vq l`. -/
theorem busSensitivityCols_fullRank_tfae (S_vp S_vq : Matrix N N ℝ) (l : N) :
    List.TFAE [
      ∀ Δx : Fin 2 → ℝ, busSensitivityCols S_vp S_vq l *ᵥ Δx = 0 ↔ Δx = 0,
      LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l],
      ((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l).PosDef,
      IsUnit ((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l)] := by
  tfae_have 1 ↔ 2 := ker_busSensitivityCols_eq_zero_iff_linearIndependent S_vp S_vq l
  tfae_have 1 → 3 := ker_zero_imp_posDef_busSensitivityCols
  tfae_have 3 → 4 := fun hpos ↦ hpos.isUnit
  tfae_have 4 → 1 := fun hunit Δx ↦
    ⟨fun h0 ↦ (Matrix.mulVec_injective_iff_isUnit.mpr hunit) <| by
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, Matrix.mulVec_zero],
      fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
  tfae_finish

/-- Equivalence with `Matrix.IsLeastSquaresSol`: under column linear independence at bus `l`,
`WithLp.toLp 2 Δx` is a Euclidean least-squares solution if and only if
`Δx = ((S_⊥ᵀ * S_⊥)⁻¹ * S_⊥ᵀ) *ᵥ Δv`. -/
theorem isLeastSquaresSol_busSensitivityCols_iff {S_vp S_vq : Matrix N N ℝ} {l : N}
    (hli : LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l]) (Δv : N → ℝ)
    (Δx : Fin 2 → ℝ) :
    (busSensitivityCols S_vp S_vq l).IsLeastSquaresSol (WithLp.toLp 2 Δv) (WithLp.toLp 2 Δx) ↔
      Δx = (((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l)⁻¹ *
        (busSensitivityCols S_vp S_vq l)ᵀ) *ᵥ Δv := by
  let S := busSensitivityCols S_vp S_vq l
  have hdet := isUnit_det_gram_busSensitivityCols hli
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  change (Sᵀ * S) *ᵥ Δx = Sᵀ *ᵥ Δv ↔ Δx = ((Sᵀ * S)⁻¹ * Sᵀ) *ᵥ Δv
  refine ⟨fun h ↦ by
      rw [← Matrix.one_mulVec Δx, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_mulVec],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]⟩

private lemma norm_sq_busSensitivityCols_sub (S_vp S_vq : Matrix N N ℝ) (l : N) (Δv : N → ℝ)
    (z : Fin 2 → ℝ) :
    ‖(busSensitivityCols S_vp S_vq l).toEuclideanLin (WithLp.toLp 2 z) - WithLp.toLp 2 Δv‖ ^ 2 =
      ∑ i : N, (Δv i - (busSensitivityCols S_vp S_vq l *ᵥ z) i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  change ((busSensitivityCols S_vp S_vq l *ᵥ z) i - Δv i) ^ 2 = _; ring

/-- Under linear independence of the sensitivity columns at bus `l`, `Δx : Fin 2 → ℝ` minimizes
`∑ i, (Δv i - (S_⊥ *ᵥ Δx) i) ^ 2` if and only if `Δx = ((S_⊥ᵀ * S_⊥)⁻¹ * S_⊥ᵀ) *ᵥ Δv`. -/
theorem busLeastSquares_min_iff {S_vp S_vq : Matrix N N ℝ} {l : N}
    (hli : LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l]) (Δv : N → ℝ)
    (Δx : Fin 2 → ℝ) :
    (∀ y : Fin 2 → ℝ,
        ∑ i : N, (Δv i - (busSensitivityCols S_vp S_vq l *ᵥ Δx) i) ^ 2 ≤
          ∑ i : N, (Δv i - (busSensitivityCols S_vp S_vq l *ᵥ y) i) ^ 2) ↔
      Δx = (((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l)⁻¹ *
        (busSensitivityCols S_vp S_vq l)ᵀ) *ᵥ Δv := by
  rw [← isLeastSquaresSol_busSensitivityCols_iff hli Δv Δx, Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_, fun h y ↦ ?_⟩
  · have hy : y = WithLp.toLp 2 y.ofLp := rfl
    rw [hy, norm_sq_busSensitivityCols_sub, norm_sq_busSensitivityCols_sub]; exact h y.ofLp
  · rw [← norm_sq_busSensitivityCols_sub, ← norm_sq_busSensitivityCols_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 y)) 2

/-- Under linear independence of the sensitivity columns at bus `l`, `((S_⊥ᵀ * S_⊥)⁻¹ * S_⊥ᵀ) *ᵥ Δv`
is the unique global minimizer of `Δx ↦ ∑ i, (Δv i - (S_⊥ *ᵥ Δx) i) ^ 2`. -/
theorem existsUnique_busSensitivityCols_leastSquares {S_vp S_vq : Matrix N N ℝ} {l : N}
    (hli : LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l]) (Δv : N → ℝ) :
    ∃! Δx : Fin 2 → ℝ, ∀ y : Fin 2 → ℝ,
      ∑ i : N, (Δv i - (busSensitivityCols S_vp S_vq l *ᵥ Δx) i) ^ 2 ≤
        ∑ i : N, (Δv i - (busSensitivityCols S_vp S_vq l *ᵥ y) i) ^ 2 :=
  ⟨_, (busLeastSquares_min_iff hli Δv _).mpr rfl,
    fun _ h ↦ (busLeastSquares_min_iff hli Δv _).mp h⟩

/-- Exact left-inverse recovery of single-bus active and reactive power perturbations
`![Δp_l, Δq_l]` from noiseless voltage-magnitude perturbations `S_⊥ *ᵥ ![Δp_l, Δq_l]`. -/
theorem busLeastSquares_mulVec_self {S_vp S_vq : Matrix N N ℝ} {l : N}
    (hli : LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l]) (Δp_l Δq_l : ℝ) :
    (((busSensitivityCols S_vp S_vq l)ᵀ * busSensitivityCols S_vp S_vq l)⁻¹ *
        (busSensitivityCols S_vp S_vq l)ᵀ) *ᵥ
      (busSensitivityCols S_vp S_vq l *ᵥ ![Δp_l, Δq_l]) = ![Δp_l, Δq_l] := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_gram_busSensitivityCols hli), Matrix.one_mulVec]

end SingleBusLeastSquaresFintype

end Papers.arxiv_2212_01471
