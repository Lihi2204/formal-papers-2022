module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v1), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.DispersionModes
public import Papers.arxiv_2205_01585.ModeIntervalArithmetic
public import Papers.arxiv_2205_01585.SurfaceBasis
public import Papers.arxiv_2205_01585.SymmetricModes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Mode `{2, 4}` Truncation, Linear Solution, and Equation `(3.3)` Disproof

Two-mode $\{2, 4\}$ spectral truncation equations, harmonic-oscillator energy invariance and
uniqueness of the linear ($\epsilon = 0$) solution, exact analytic evaluation of the $\{2, 4\}$
cubic overlap integrals, sign proofs $\mathcal{A}(4, 2, 2) > 0 > \mathcal{A}(4, 2, 4)$, and the
erratum disproof for Equation `(3.3)` in Panayotaros and Vargas-Magaña, *Water wave problem with
inclined walls* (`arXiv:2205.01585v1`), §3.1, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_01585.twoModeSet`, `Papers.arxiv_2205_01585.twoModeSet_def`:
  the symmetric two-mode index set `{2, 4}`.
- `Papers.arxiv_2205_01585.spectralRhsB_twoMode_2`,
  `Papers.arxiv_2205_01585.spectralRhsB_twoMode_4`,
  `Papers.arxiv_2205_01585.spectralRhsA_twoMode_2`,
  `Papers.arxiv_2205_01585.spectralRhsA_twoMode_4`: explicit two-mode spectral ODE right-hand
  sides.
- `Papers.arxiv_2205_01585.harmonic_oscillator_energy_deriv`,
  `Papers.arxiv_2205_01585.twoMode_linear_ansatz_solves`,
  `Papers.arxiv_2205_01585.twoMode_linear_solution`: closed-form solution and uniqueness for
  the linearized ($\epsilon = 0$) system.
- `Papers.arxiv_2205_01585.tripleIntegralDeriv_1_even_pair`,
  `Papers.arxiv_2205_01585.tripleIntegralSecondDeriv_1_4_2_2_eq_ibp`,
  `Papers.arxiv_2205_01585.tripleIntegralSecondDeriv_1_4_2_4_eq`: exact analytic evaluations of
  the $\{2, 4\}$ triple overlap integrals on the unit domain.
- `Papers.arxiv_2205_01585.interactionA_4_2_2_pos`,
  `Papers.arxiv_2205_01585.interactionA_4_2_4_neg`,
  `Papers.arxiv_2205_01585.eq_3_3_b4_disproof`: strict sign separation of
  $\mathcal{A}(4, 2, 2)$ and $\mathcal{A}(4, 2, 4)$ and disproof of the literal `b_4` equation.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §3.1 (, , ,
  , lines 1510--1600).

## Formalization Notes

- `Beach-Model-1-May19-2022-Text.tex`, Equation  (line 1536, Eq. `(3.3)` of
  `arXiv:2205.01585v1`): the coefficient of $a_4 b_2$ in the $\dot b_4$ equation is printed as
  $\mathcal{A}(4, 2, 2)$ rather than $\mathcal{A}(4, 2, 4)$. Because
  $\mathcal{A}(4, 2, 2) > 0 > \mathcal{A}(4, 2, 4)$ for all $B > 0$ and $g > 0$, the printed
  equation differs from `spectralRhsB B g ε {2, 4} b a 4` whenever $\epsilon a_4 b_2 \ne 0$.
- `Beach-Model-1-May19-2022-Text.tex`, Table  (line 1573, `arXiv:2205.01585v1`):
  prints a positive numerical value (`0.173666012259148` analytic / `0.173673159164457`
  Clenshaw–Curtis) for $\mathcal{A}(4, 2, 4)$ at $B = \pi, g = 1$, whereas
  `interactionA_4_2_4_neg` proves $\mathcal{A}(4, 2, 4) < 0$ for all $B > 0$ and $g > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter MeasureTheory Set
open scoped Real Topology
open Real hiding pi
open intervalIntegral (integral_eq_sub_of_hasDerivAt)

private lemma hd_cos (a s : ℝ) : HasDerivAt (fun τ ↦ cos (a * τ)) (-a * sin (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_cos (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_sin (a s : ℝ) : HasDerivAt (fun τ ↦ sin (a * τ)) (a * cos (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_sin (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_cosh (a s : ℝ) : HasDerivAt (fun τ ↦ cosh (a * τ)) (a * sinh (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_cosh (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_sinh (a s : ℝ) : HasDerivAt (fun τ ↦ sinh (a * τ)) (a * cosh (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_sinh (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma ci_int {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f volume (-1 : ℝ) 1 := hf.intervalIntegrable _ _

private lemma int_add_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (-1 : ℝ)..1, f t + g t) =
      (∫ t in (-1 : ℝ)..1, f t) + ∫ t in (-1 : ℝ)..1, g t :=
  intervalIntegral.integral_add (ci_int hf) (ci_int hg)

private lemma int_sub_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (-1 : ℝ)..1, f t - g t) =
      (∫ t in (-1 : ℝ)..1, f t) - ∫ t in (-1 : ℝ)..1, g t :=
  intervalIntegral.integral_sub (ci_int hf) (ci_int hg)

/-! ### Two-mode `{2, 4}` spectral equations and linear harmonic-oscillator solution -/

/-- The two-mode symmetric truncation set `{2, 4}`. -/
def twoModeSet : Finset ℕ := {2, 4}

/-- Defining equation for `twoModeSet`. -/
theorem twoModeSet_def : twoModeSet = {2, 4} := by rfl

/-- Exact evaluation of `spectralRhsB` on `{2, 4}` for the second-mode displacement rate $\dot b_2$.
-/
theorem spectralRhsB_twoMode_2 (B g ε : ℝ) (b a : ℕ → ℝ) :
    spectralRhsB B g ε {2, 4} b a 2 =
      a 2 + ε * (dispersionFreqSq B g 2)⁻¹ *
        (interactionA B g 2 2 2 * a 2 * b 2 + interactionA B g 2 4 2 * a 2 * b 4 +
          interactionA B g 4 2 2 * a 4 * b 2 + interactionA B g 4 4 2 * a 4 * b 4) := by
  simp only [spectralRhsB_def, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4)]; ring

/-- Exact evaluation of `spectralRhsB` on `{2, 4}` for the fourth-mode displacement rate $\dot b_4$,
with `interactionA B g 4 2 4 * a 4 * b 2` as the coefficient of $a_4 b_2$. -/
theorem spectralRhsB_twoMode_4 (B g ε : ℝ) (b a : ℕ → ℝ) :
    spectralRhsB B g ε {2, 4} b a 4 =
      a 4 + ε * (dispersionFreqSq B g 4)⁻¹ *
        (interactionA B g 2 2 4 * a 2 * b 2 + interactionA B g 2 4 4 * a 2 * b 4 +
          interactionA B g 4 2 4 * a 4 * b 2 + interactionA B g 4 4 4 * a 4 * b 4) := by
  simp only [spectralRhsB_def, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4)]; ring

/-- Exact evaluation of `spectralRhsA` on `{2, 4}` for the second-mode velocity rate $\dot a_2$. -/
theorem spectralRhsA_twoMode_2 (B g ε : ℝ) (b a : ℕ → ℝ) :
    spectralRhsA B g ε {2, 4} b a 2 =
      -dispersionFreqSq B g 2 * b 2 +
        ε * (interactionA B g 2 2 2 * b 2 ^ 2 +
          (interactionA B g 2 4 2 + interactionA B g 4 2 2) * b 2 * b 4 +
          interactionA B g 4 4 2 * b 4 ^ 2) -
        (ε / 2) * (interactionB B g 2 2 2 * a 2 ^ 2 +
          2 * interactionB B g 2 4 2 * a 2 * a 4 +
          interactionB B g 4 4 2 * a 4 ^ 2) := by
  simp only [spectralRhsA_def, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4),
    interactionB_comm B g 2 4 2]; ring

/-- Exact evaluation of `spectralRhsA` on `{2, 4}` for the fourth-mode velocity rate $\dot a_4$. -/
theorem spectralRhsA_twoMode_4 (B g ε : ℝ) (b a : ℕ → ℝ) :
    spectralRhsA B g ε {2, 4} b a 4 =
      -dispersionFreqSq B g 4 * b 4 +
        ε * (interactionA B g 2 2 4 * b 2 ^ 2 +
          (interactionA B g 2 4 4 + interactionA B g 4 2 4) * b 2 * b 4 +
          interactionA B g 4 4 4 * b 4 ^ 2) -
        (ε / 2) * (interactionB B g 2 2 4 * a 2 ^ 2 +
          2 * interactionB B g 2 4 4 * a 2 * a 4 +
          interactionB B g 4 4 4 * a 4 ^ 2) := by
  simp only [spectralRhsA_def, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4),
    interactionB_comm B g 2 4 4]; ring

/-- Standard harmonic-oscillator energy identity: if `b' = a` and `a' = -ω² b` at `t`, then
`a(τ)² + ω² b(τ)²` has zero derivative at `t`. -/
theorem harmonic_oscillator_energy_deriv {ω : ℝ} {b a : ℝ → ℝ} {t : ℝ}
    (hb : HasDerivAt b (a t) t) (ha : HasDerivAt a (-ω ^ 2 * b t) t) :
    deriv (fun τ ↦ a τ ^ 2 + ω ^ 2 * b τ ^ 2) t = 0 := by
  have hd : HasDerivAt (fun τ ↦ a τ ^ 2 + ω ^ 2 * b τ ^ 2)
      (2 * a t * (-ω ^ 2 * b t) + ω ^ 2 * (2 * b t * a t)) t := by
    convert (ha.pow 2).add ((hb.pow 2).const_mul (ω ^ 2)) using 1
    simp only [Nat.add_one_sub_one, pow_one]; ring
  rw [hd.deriv]; ring

/-- Closed-form sinusoidal ansatz solves the linear (`ε = 0`) spectral ODE for any mode set `S`. -/
theorem twoMode_linear_ansatz_solves {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (S : Finset ℕ)
    (b₀ a₀ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    let ω := dispersionFreq B g m
    let b := fun τ ↦ b₀ m * cos (ω * τ) + (a₀ m / ω) * sin (ω * τ)
    let a := fun τ ↦ -ω * b₀ m * sin (ω * τ) + a₀ m * cos (ω * τ)
    HasDerivAt b (spectralRhsB B g 0 S (fun n ↦ if n = m then b t else 0)
      (fun n ↦ if n = m then a t else 0) m) t ∧
    HasDerivAt a (spectralRhsA B g 0 S (fun n ↦ if n = m then b t else 0)
      (fun n ↦ if n = m then a t else 0) m) t := by
  intro ω b a
  have hω_sq : ω ^ 2 = dispersionFreqSq B g m := by
    rw [show ω = dispersionFreq B g m from rfl, dispersionFreq_def,
      sq_sqrt (dispersionFreqSq_pos hB hg hm).le]
  have hω_ne : ω ≠ 0 := (dispersionFreq_pos hB hg hm).ne'
  refine ⟨?_, ?_⟩
  · rw [spectralRhsB_def]; simp only [zero_mul, add_zero, ↓reduceIte]
    refine (((hd_cos ω t).const_mul (b₀ m)).add
      ((hd_sin ω t).const_mul (a₀ m / ω))).congr_deriv ?_
    dsimp [a]; field_simp [hω_ne]
  · rw [spectralRhsA_def]; simp only [zero_mul, zero_div, add_zero, sub_zero, ↓reduceIte]
    refine (((hd_sin ω t).const_mul (-ω * b₀ m)).add
      ((hd_cos ω t).const_mul (a₀ m))).congr_deriv ?_
    dsimp [b]; rw [← hω_sq]; field_simp [hω_ne]; ring

/-- Uniqueness of the linear (`ε = 0`) two-mode `{2, 4}` spectral ODE solution via the
harmonic-oscillator energy invariant. -/
theorem twoMode_linear_solution {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (b a : ℕ → ℝ → ℝ)
    (hode : ∀ m ∈ twoModeSet, ∀ t : ℝ,
      HasDerivAt (b m) (spectralRhsB B g 0 twoModeSet (fun n ↦ b n t) (fun n ↦ a n t) m) t ∧
      HasDerivAt (a m) (spectralRhsA B g 0 twoModeSet (fun n ↦ b n t) (fun n ↦ a n t) m) t)
    {m : ℕ} (hm : m ∈ twoModeSet) (t : ℝ) :
    let ω := dispersionFreq B g m
    b m t = b m 0 * cos (ω * t) + (a m 0 / ω) * sin (ω * t) ∧
      a m t = -ω * b m 0 * sin (ω * t) + a m 0 * cos (ω * t) := by
  intro ω
  have hm1 : 1 ≤ m := by
    rw [twoModeSet_def, Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hω_pos : 0 < ω := dispersionFreq_pos hB hg hm1
  have hω_sq : ω ^ 2 = dispersionFreqSq B g m := by
    rw [show ω = dispersionFreq B g m from rfl, dispersionFreq_def,
      sq_sqrt (dispersionFreqSq_pos hB hg hm1).le]
  let b_sol : ℝ → ℝ := fun τ ↦ b m 0 * cos (ω * τ) + (a m 0 / ω) * sin (ω * τ)
  let a_sol : ℝ → ℝ := fun τ ↦ -ω * b m 0 * sin (ω * τ) + a m 0 * cos (ω * τ)
  let db : ℝ → ℝ := fun τ ↦ b m τ - b_sol τ; let da : ℝ → ℝ := fun τ ↦ a m τ - a_sol τ
  have hsol := fun τ ↦ twoMode_linear_ansatz_solves hB hg twoModeSet (fun n ↦ b n 0) (fun n ↦ a n 0)
    m hm1 τ
  have hd_diff : ∀ τ : ℝ, HasDerivAt (fun s ↦ da s ^ 2 + ω ^ 2 * db s ^ 2) 0 τ := fun τ ↦ by
    have hbm : HasDerivAt (b m) (a m τ) τ := by
      have h := (hode m hm τ).1; simp only [spectralRhsB_def, zero_mul, add_zero] at h; exact h
    have ham : HasDerivAt (a m) (-ω ^ 2 * b m τ) τ := by
      have h := (hode m hm τ).2
      simp only [spectralRhsA_def, zero_mul, zero_div, add_zero, sub_zero] at h
      rw [← hω_sq] at h; exact h
    have hbs : HasDerivAt b_sol (a_sol τ) τ := by
      have h := (hsol τ).1; simpa [spectralRhsB_def, b_sol, a_sol] using h
    have has : HasDerivAt a_sol (-ω ^ 2 * b_sol τ) τ := by
      have h := (hsol τ).2; simpa [spectralRhsA_def, b_sol, a_sol, hω_sq] using h
    convert ((ham.sub has).pow 2).add (((hbm.sub hbs).pow 2).const_mul (ω ^ 2)) using 1
    simp only [Nat.add_one_sub_one, pow_one, Pi.sub_apply]; ring
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hd_diff τ).differentiableAt)
    (fun τ ↦ (hd_diff τ).deriv) t 0
  have h0 : da 0 = 0 ∧ db 0 = 0 := by simp [da, db, a_sol, b_sol]
  rw [h0.1, h0.2] at hconst; simp only [zero_pow two_ne_zero, mul_zero, add_zero] at hconst
  have hda0 : da t = 0 := sq_eq_zero_iff.mp <| by
    linarith [sq_nonneg (da t), mul_nonneg (sq_nonneg ω) (sq_nonneg (db t))]
  have hdb0 : db t = 0 := sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg (da t), sq_pos_of_pos hω_pos]
  exact ⟨by linarith [show b m t - b_sol t = 0 from hdb0],
    by linarith [show a m t - a_sol t = 0 from hda0]⟩

/-! ### Analytic evaluation of the `{2, 4}` triple overlap integrals -/

private lemma integral_cosh_mul (a : ℝ) (ha : a ≠ 0) :
    (∫ t in (-1 : ℝ)..1, cosh (a * t)) = 2 * sinh a / a := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ sinh (a * s) / a) (cosh (a * t)) t :=
    fun t _ ↦ ((hd_sinh a t).div_const a).congr_deriv (by field_simp [ha])
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  simp only [mul_one, mul_neg_one, sinh_neg]; ring

private lemma integral_cos_mul (a : ℝ) (ha : a ≠ 0) :
    (∫ t in (-1 : ℝ)..1, cos (a * t)) = 2 * sin a / a := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ sin (a * s) / a) (cos (a * t)) t :=
    fun t _ ↦ ((hd_sin a t).div_const a).congr_deriv (by field_simp [ha])
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  simp only [mul_one, mul_neg_one, sin_neg]; ring

private lemma integral_cosh_mul_cos (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, cosh (a * t) * cos (b * t)) =
      2 * (a * sinh a * cos b + b * cosh a * sin b) / (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun s ↦ (a * sinh (a * s) * cos (b * s) + b * cosh (a * s) * sin (b * s)) /
    (a ^ 2 + b ^ 2)
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (cosh (a * t) * cos (b * t)) t := fun t _ ↦ by
    have h := ((((hd_sinh a t).const_mul a).mul (hd_cos b t)).add
      (((hd_cosh a t).const_mul b).mul (hd_sin b t))).div_const (a ^ 2 + b ^ 2)
    refine h.congr_deriv ?_; field_simp [hab]; ring
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  dsimp [F]; simp only [mul_one, mul_neg_one, sinh_neg, cos_neg, cosh_neg, sin_neg]; ring

private lemma integral_sinh_mul_sin (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, sinh (a * t) * sin (b * t)) =
      2 * (a * cosh a * sin b - b * sinh a * cos b) / (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun s ↦ (a * cosh (a * s) * sin (b * s) - b * sinh (a * s) * cos (b * s)) /
    (a ^ 2 + b ^ 2)
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (sinh (a * t) * sin (b * t)) t := fun t _ ↦ by
    have h := ((((hd_cosh a t).const_mul a).mul (hd_sin b t)).sub
      (((hd_sinh a t).const_mul b).mul (hd_cos b t))).div_const (a ^ 2 + b ^ 2)
    refine h.congr_deriv ?_; field_simp [hab]; ring
  rw [integral_eq_sub_of_hasDerivAt hd (ci_int (by fun_prop))]
  dsimp [F]; simp only [mul_one, mul_neg_one, sinh_neg, cos_neg, cosh_neg, sin_neg]; ring

private def ePart (u t : ℝ) : ℝ := cos u / cosh u * cosh (u * t)
private def epPart (u t : ℝ) : ℝ := cos u / cosh u * sinh (u * t)
private lemma cont_ePart (u : ℝ) : Continuous (ePart u) := by
  rw [show ePart u = fun t ↦ cos u / cosh u * cosh (u * t) from rfl]; fun_prop
private lemma cont_epPart (u : ℝ) : Continuous (epPart u) := by
  rw [show epPart u = fun t ↦ cos u / cosh u * sinh (u * t) from rfl]; fun_prop

private lemma integral_ePart_mul_cos (u b : ℝ) (h : u ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, ePart u t * cos (b * t)) =
      2 * cos u * (u * tanh u * cos b + b * sin b) / (u ^ 2 + b ^ 2) := by
  rw [show (fun t ↦ ePart u t * cos (b * t)) = fun t ↦ (cos u / cosh u) *
      (cosh (u * t) * cos (b * t)) from funext fun _ ↦ by dsimp [ePart]; ring,
    intervalIntegral.integral_const_mul, integral_cosh_mul_cos u b h, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne', h]

private lemma integral_epPart_mul_sin (u b : ℝ) (h : u ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, epPart u t * sin (b * t)) =
      2 * cos u * (u * sin b - b * tanh u * cos b) / (u ^ 2 + b ^ 2) := by
  rw [show (fun t ↦ epPart u t * sin (b * t)) = fun t ↦ (cos u / cosh u) *
      (sinh (u * t) * sin (b * t)) from funext fun _ ↦ by dsimp [epPart]; ring,
    intervalIntegral.integral_const_mul, integral_sinh_mul_sin u b h, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne', h]

private lemma integral_epPart_mul_epPart_mul_cos (u v b : ℝ)
    (h1 : (u + v) ^ 2 + b ^ 2 ≠ 0) (h2 : (u - v) ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, epPart u t * epPart v t * cos (b * t)) =
      cos u * cos v *
        (((u + v) * (tanh u + tanh v) * cos b + b * (1 + tanh u * tanh v) * sin b) /
            ((u + v) ^ 2 + b ^ 2) -
          ((u - v) * (tanh u - tanh v) * cos b + b * (1 - tanh u * tanh v) * sin b) /
            ((u - v) ^ 2 + b ^ 2)) := by
  have hfun : (fun t ↦ epPart u t * epPart v t * cos (b * t)) =
      fun t ↦ (cos u * cos v / (2 * cosh u * cosh v)) *
        (cosh ((u + v) * t) * cos (b * t) - cosh ((u - v) * t) * cos (b * t)) := funext fun t ↦ by
    dsimp [epPart]; rw [add_mul, sub_mul, cosh_add, cosh_sub]; ring
  rw [hfun, intervalIntegral.integral_const_mul, int_sub_eq (by fun_prop) (by fun_prop),
    integral_cosh_mul_cos (u + v) b h1, integral_cosh_mul_cos (u - v) b h2,
    sinh_add, cosh_add, sinh_sub, cosh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne', (cosh_pos v).ne', h1, h2]

private lemma integral_epPart_mul_ePart_mul_sin (u v b : ℝ)
    (h1 : (u + v) ^ 2 + b ^ 2 ≠ 0) (h2 : (u - v) ^ 2 + b ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, epPart u t * ePart v t * sin (b * t)) =
      cos u * cos v *
        (((u + v) * (1 + tanh u * tanh v) * sin b - b * (tanh u + tanh v) * cos b) /
            ((u + v) ^ 2 + b ^ 2) +
          ((u - v) * (1 - tanh u * tanh v) * sin b - b * (tanh u - tanh v) * cos b) /
            ((u - v) ^ 2 + b ^ 2)) := by
  have hfun : (fun t ↦ epPart u t * ePart v t * sin (b * t)) =
      fun t ↦ (cos u * cos v / (2 * cosh u * cosh v)) *
        (sinh ((u + v) * t) * sin (b * t) + sinh ((u - v) * t) * sin (b * t)) := funext fun t ↦ by
    dsimp [epPart, ePart]; rw [add_mul, sub_mul, sinh_add, sinh_sub]; ring
  rw [hfun, intervalIntegral.integral_const_mul, int_add_eq (by fun_prop) (by fun_prop),
    integral_sinh_mul_sin (u + v) b h1, integral_sinh_mul_sin (u - v) b h2,
    sinh_add, cosh_add, sinh_sub, cosh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne', (cosh_pos v).ne', h1, h2]

private lemma integral_epPart_mul_epPart_mul_ePart (u v : ℝ) (h1 : u + 2 * v ≠ 0)
    (h2 : u - 2 * v ≠ 0) :
    (∫ t in (-1 : ℝ)..1, epPart u t * epPart v t * ePart v t) =
      (1 / 2 : ℝ) * cos u * cos v ^ 2 *
        ((tanh u * (1 + tanh v ^ 2) + 2 * tanh v) / (u + 2 * v) -
          (tanh u * (1 + tanh v ^ 2) - 2 * tanh v) / (u - 2 * v)) := by
  have hfun : (fun t ↦ epPart u t * epPart v t * ePart v t) =
      fun t ↦ (cos u * cos v ^ 2 / (4 * cosh u * cosh v ^ 2)) *
        (cosh ((u + 2 * v) * t) - cosh ((u - 2 * v) * t)) := funext fun t ↦ by
    dsimp [epPart, ePart]
    rw [show (u + 2 * v) * t = u * t + 2 * (v * t) by ring,
      show (u - 2 * v) * t = u * t - 2 * (v * t) by ring, cosh_add, cosh_sub, sinh_two_mul]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, int_sub_eq (by fun_prop) (by fun_prop),
    integral_cosh_mul (u + 2 * v) h1, integral_cosh_mul (u - 2 * v) h2,
    sinh_add, sinh_sub, sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne', (cosh_pos v).ne', h1, h2]
  rw [show cosh v ^ 2 = 1 + sinh v ^ 2 by linarith [cosh_sq_sub_sinh_sq v]]; ring

private lemma integral_epPart_mul_ePart_same_mul_sin (v a : ℝ) (h : 4 * v ^ 2 + a ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, epPart v t * ePart v t * sin (a * t)) =
      cos v ^ 2 * (2 * v * (1 + tanh v ^ 2) * sin a - a * (2 * tanh v) * cos a) /
        (4 * v ^ 2 + a ^ 2) := by
  have hfun : (fun t ↦ epPart v t * ePart v t * sin (a * t)) =
      fun t ↦ (cos v ^ 2 / (2 * cosh v ^ 2)) * (sinh (2 * v * t) * sin (a * t)) := funext fun t ↦ by
    dsimp [epPart, ePart]; rw [show 2 * v * t = 2 * (v * t) by ring, sinh_two_mul]; ring
  have h' : (2 * v) ^ 2 + a ^ 2 ≠ 0 := by rwa [show (2 * v) ^ 2 + a ^ 2 = 4 * v ^ 2 + a ^ 2 by ring]
  rw [hfun, intervalIntegral.integral_const_mul, integral_sinh_mul_sin (2 * v) a h',
    sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh,
    show (2 * v) ^ 2 + a ^ 2 = 4 * v ^ 2 + a ^ 2 by ring]
  field_simp [(cosh_pos v).ne', h]

private lemma integral_sin_mul_epPart_mul_cos (a u b : ℝ)
    (h1 : u ^ 2 + (a + b) ^ 2 ≠ 0) (h2 : u ^ 2 + (a - b) ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, sin (a * t) * epPart u t * cos (b * t)) =
      cos u * ((u * sin (a + b) - (a + b) * tanh u * cos (a + b)) / (u ^ 2 + (a + b) ^ 2) +
        (u * sin (a - b) - (a - b) * tanh u * cos (a - b)) / (u ^ 2 + (a - b) ^ 2)) := by
  have hfun : (fun t ↦ sin (a * t) * epPart u t * cos (b * t)) =
      fun t ↦ (1 / 2 : ℝ) * (epPart u t * sin ((a + b) * t) + epPart u t * sin ((a - b) * t)) :=
    funext fun t ↦ by rw [add_mul, sub_mul, sin_add, sin_sub]; ring
  have hf1 : Continuous (fun t ↦ epPart u t * sin ((a + b) * t)) :=
    (cont_epPart u).mul (by fun_prop)
  have hf2 : Continuous (fun t ↦ epPart u t * sin ((a - b) * t)) :=
    (cont_epPart u).mul (by fun_prop)
  rw [hfun, intervalIntegral.integral_const_mul, int_add_eq hf1 hf2,
    integral_epPart_mul_sin u (a + b) h1, integral_epPart_mul_sin u (a - b) h2]; ring

private lemma integral_sin_mul_sin_mul_ePart (a b u : ℝ)
    (h1 : u ^ 2 + (a - b) ^ 2 ≠ 0) (h2 : u ^ 2 + (a + b) ^ 2 ≠ 0) :
    (∫ t in (-1 : ℝ)..1, sin (a * t) * sin (b * t) * ePart u t) =
      cos u * ((u * tanh u * cos (a - b) + (a - b) * sin (a - b)) / (u ^ 2 + (a - b) ^ 2) -
        (u * tanh u * cos (a + b) + (a + b) * sin (a + b)) / (u ^ 2 + (a + b) ^ 2)) := by
  have hfun : (fun t ↦ sin (a * t) * sin (b * t) * ePart u t) =
      fun t ↦ (1 / 2 : ℝ) * (ePart u t * cos ((a - b) * t) - ePart u t * cos ((a + b) * t)) :=
    funext fun t ↦ by rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  have hf1 : Continuous (fun t ↦ ePart u t * cos ((a - b) * t)) :=
    (cont_ePart u).mul (by fun_prop)
  have hf2 : Continuous (fun t ↦ ePart u t * cos ((a + b) * t)) :=
    (cont_ePart u).mul (by fun_prop)
  rw [hfun, intervalIntegral.integral_const_mul, int_sub_eq hf1 hf2,
    integral_ePart_mul_cos u (a - b) h1, integral_ePart_mul_cos u (a + b) h2]; ring

private lemma integral_eight_sum {f1 f2 f3 f4 f5 f6 f7 f8 : ℝ → ℝ}
    (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4)
    (h5 : Continuous f5) (h6 : Continuous f6) (h7 : Continuous f7) (h8 : Continuous f8) :
    (∫ t in (-1 : ℝ)..1, f1 t + f2 t - f3 t - f4 t - f5 t - f6 t + f7 t + f8 t) =
      (∫ t in (-1 : ℝ)..1, f1 t) + (∫ t in (-1 : ℝ)..1, f2 t) -
        (∫ t in (-1 : ℝ)..1, f3 t) - (∫ t in (-1 : ℝ)..1, f4 t) -
        (∫ t in (-1 : ℝ)..1, f5 t) - (∫ t in (-1 : ℝ)..1, f6 t) +
        (∫ t in (-1 : ℝ)..1, f7 t) + (∫ t in (-1 : ℝ)..1, f8 t) := by
  rw [int_add_eq (by fun_prop) h8, int_add_eq (by fun_prop) h7,
    int_sub_eq (by fun_prop) h6, int_sub_eq (by fun_prop) h5,
    int_sub_eq (by fun_prop) h4, int_sub_eq (by fun_prop) h3, int_add_eq h1 h2]

private lemma integral_five_sum {f1 f2 f3 f4 f5 : ℝ → ℝ}
    (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4)
    (h5 : Continuous f5) :
    (∫ t in (-1 : ℝ)..1, f1 t + f2 t + f3 t - f4 t - f5 t) =
      (∫ t in (-1 : ℝ)..1, f1 t) + (∫ t in (-1 : ℝ)..1, f2 t) +
        (∫ t in (-1 : ℝ)..1, f3 t) - (∫ t in (-1 : ℝ)..1, f4 t) -
        (∫ t in (-1 : ℝ)..1, f5 t) := by
  rw [int_sub_eq (by fun_prop) h5, int_sub_eq (by fun_prop) h4,
    int_add_eq (by fun_prop) h3, int_add_eq h1 h2]

/-- Exact closed-form evaluation of `(tildeC 1 n₁ * tildeC 1 n₂ ^ 2) * tripleIntegralDeriv 1 n₁ n₂
n₂` for even modes `n₁, n₂ ≥ 2` satisfying `u_{n₁} ± 2 u_{n₂} ≠ 0`. -/
theorem tripleIntegralDeriv_1_even_pair {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (he₁ : Even n₁)
    (hn₂ : 2 ≤ n₂) (he₂ : Even n₂) (h1 : scaledWavenumber n₁ + 2 * scaledWavenumber n₂ ≠ 0)
    (h2 : scaledWavenumber n₁ - 2 * scaledWavenumber n₂ ≠ 0) :
    let p := scaledWavenumber n₁; let q := scaledWavenumber n₂
    (tildeC 1 n₁ * tildeC 1 n₂ ^ 2) * tripleIntegralDeriv 1 n₁ n₂ n₂ =
      twoModeIpPair p (cos p) (sin p) (tanh p) q (cos q) (sin q) (tanh q) := by
  intro p q
  have hp_pos : 0 < p := scaledWavenumber_pos hn₁
  have hq_pos : 0 < q := scaledWavenumber_pos hn₂
  have hc1 : tildeC 1 n₁ ≠ 0 := (tildeC_pos one_pos hn₁).ne'
  have hc2 : tildeC 1 n₂ ≠ 0 := (tildeC_pos one_pos hn₂).ne'
  have hfn : (fun t ↦ deriv (surfaceMode 1 n₁) t * deriv (surfaceMode 1 n₂) t *
      surfaceMode 1 n₂ t) =
      fun t ↦ (tildeC 1 n₁ * tildeC 1 n₂ ^ 2)⁻¹ * (p * q) *
        (epPart p t * epPart q t * ePart q t + epPart p t * epPart q t * cos (q * t) -
          epPart p t * ePart q t * sin (q * t) - epPart p t * (sin (q * t) * cos (q * t)) -
          sin (p * t) * (epPart q t * ePart q t) - sin (p * t) * epPart q t * cos (q * t) +
          sin (p * t) * sin (q * t) * ePart q t + sin (p * t) * sin (q * t) * cos (q * t)) :=
    funext fun t ↦ by
      rw [deriv_surfaceMode_even one_ne_zero hn₁ he₁ t,
        deriv_surfaceMode_even one_ne_zero hn₂ he₂ t,
        surfaceMode_of_even one_ne_zero hn₂ he₂ t, tildeXi_def, edgeFun_def,
        modeWavenumber_def, modeWavenumber_def, div_one, div_one]
      dsimp [ePart, epPart]; ring
  have hce := cont_ePart; have hcep := cont_epPart
  rw [tripleIntegralDeriv_def, hfn, intervalIntegral.integral_const_mul, integral_eight_sum
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  have i1 := integral_epPart_mul_epPart_mul_ePart p q h1 h2
  have i2 := integral_epPart_mul_epPart_mul_cos p q q (by positivity) (by positivity)
  have i3 := integral_epPart_mul_ePart_mul_sin p q q (by positivity) (by positivity)
  have i4 : (∫ t in (-1 : ℝ)..1, epPart p t * (sin (q * t) * cos (q * t))) =
      (1 / 2 : ℝ) * (2 * cos p * (p * sin (2 * q) - 2 * q * tanh p * cos (2 * q)) /
        (p ^ 2 + (2 * q) ^ 2)) := by
    rw [show (fun t ↦ epPart p t * (sin (q * t) * cos (q * t))) =
        fun t ↦ (1 / 2 : ℝ) * (epPart p t * sin (2 * q * t)) from funext fun t ↦ by
          rw [show 2 * q * t = 2 * (q * t) by ring, sin_two_mul]; ring,
      intervalIntegral.integral_const_mul, integral_epPart_mul_sin p (2 * q) (by positivity)]
  have i5 : (∫ t in (-1 : ℝ)..1, sin (p * t) * (epPart q t * ePart q t)) =
      cos q ^ 2 * (2 * q * (1 + tanh q ^ 2) * sin p - p * (2 * tanh q) * cos p) /
        (4 * q ^ 2 + p ^ 2) := by
    simpa [mul_comm] using integral_epPart_mul_ePart_same_mul_sin q p (by positivity)
  have i6 := integral_sin_mul_epPart_mul_cos p q q (by positivity) (by positivity)
  have i7 := integral_sin_mul_sin_mul_ePart p q q (by positivity) (by positivity)
  have i8 : (∫ t in (-1 : ℝ)..1, sin (p * t) * sin (q * t) * cos (q * t)) =
      (1 / 2 : ℝ) * (sin (p - 2 * q) / (p - 2 * q) - sin (p + 2 * q) / (p + 2 * q)) := by
    rw [show (fun t ↦ sin (p * t) * sin (q * t) * cos (q * t)) =
        fun t ↦ (1 / 4 : ℝ) * (cos ((p - 2 * q) * t) - cos ((p + 2 * q) * t)) from funext fun t ↦ by
          have h1' : cos ((p - 2 * q) * t) = cos (p * t) * cos (2 * (q * t)) +
              sin (p * t) * sin (2 * (q * t)) := by
            rw [show (p - 2 * q) * t = p * t - 2 * (q * t) by ring, cos_sub]
          have h2' : cos ((p + 2 * q) * t) = cos (p * t) * cos (2 * (q * t)) -
              sin (p * t) * sin (2 * (q * t)) := by
            rw [show (p + 2 * q) * t = p * t + 2 * (q * t) by ring, cos_add]
          rw [sin_two_mul] at h1' h2'; linarith,
      intervalIntegral.integral_const_mul, int_sub_eq (by fun_prop) (by fun_prop),
      integral_cos_mul (p - 2 * q) h2, integral_cos_mul (p + 2 * q) h1]; ring
  rw [i1, i2, i3, i4, i5, i6, i7, i8, twoModeIpPair_def]
  dsimp only
  rw [cos_two_mul, sin_two_mul, cos_add, sin_add, cos_sub, sin_sub,
    show sin (p - 2 * q) = sin p * (2 * cos q ^ 2 - 1) - cos p * (2 * sin q * cos q) by
      rw [sin_sub, cos_two_mul, sin_two_mul],
    show sin (p + 2 * q) = sin p * (2 * cos q ^ 2 - 1) + cos p * (2 * sin q * cos q) by
      rw [sin_add, cos_two_mul, sin_two_mul]]
  field_simp [hc1, hc2, h1, h2]
  rw [show sin q ^ 2 = 1 - cos q ^ 2 by linarith [sin_sq_add_cos_sq q]]; ring

/-- Integration-by-parts relation expressing `tripleIntegralSecondDeriv 1 4 2 2` in terms of
boundary values and `tripleIntegralDeriv 1 4 2 2`. -/
theorem tripleIntegralSecondDeriv_1_4_2_2_eq_ibp :
    tripleIntegralSecondDeriv 1 4 2 2 =
      2 * deriv (surfaceMode 1 4) 1 * surfaceMode 1 2 1 ^ 2 - 2 * tripleIntegralDeriv 1 4 2 2 := by
  have he4 : Even 4 := by decide
  have hfd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ deriv (surfaceMode 1 4) s * surfaceMode 1 2 s ^ 2)
        (deriv (deriv (surfaceMode 1 4)) t * surfaceMode 1 2 t ^ 2 +
          2 * (deriv (surfaceMode 1 4) t * deriv (surfaceMode 1 2) t * surfaceMode 1 2 t)) t :=
    fun t _ ↦ by
      refine ((hasDerivAt_deriv_surfaceMode_even one_ne_zero (by omega) he4 t).mul
        ((hasDerivAt_surfaceMode_even one_ne_zero (by omega) even_two t).pow 2)).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      rw [deriv_deriv_surfaceMode_even one_ne_zero (by omega) he4 t,
        deriv_surfaceMode_even one_ne_zero (by omega) even_two t]
      ring
  have hc4 := cont_deriv2_surfaceMode_even one_ne_zero (m := 4) (by omega) he4
  have hc4' := cont_deriv_surfaceMode_even one_ne_zero (m := 4) (by omega) he4
  have hc2' := cont_deriv_surfaceMode_even one_ne_zero (m := 2) (by omega) even_two
  have hc2 : Continuous (surfaceMode 1 2) := (contDiff_surfaceMode (k := 0) 1 2).continuous
  have hi1 : IntervalIntegrable (fun s ↦ deriv (deriv (surfaceMode 1 4)) s *
      surfaceMode 1 2 s ^ 2) volume (-1) 1 := (hc4.mul (hc2.pow 2)).intervalIntegrable (-1) 1
  have hi2 : IntervalIntegrable (fun s ↦ 2 * (deriv (surfaceMode 1 4) s *
      deriv (surfaceMode 1 2) s * surfaceMode 1 2 s)) volume (-1) 1 :=
    (((hc4'.mul hc2').mul hc2).const_mul 2).intervalIntegrable (-1) 1
  have hftc := integral_eq_sub_of_hasDerivAt hfd (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hneg4 : deriv (surfaceMode 1 4) (-1) = -deriv (surfaceMode 1 4) 1 := by
    rw [deriv_surfaceMode_even one_ne_zero (by omega) he4 (-1),
      deriv_surfaceMode_even one_ne_zero (by omega) he4 1, mul_neg_one, mul_one, sinh_neg,
      sin_neg]
    ring1
  rw [hneg4, surfaceMode_neg_of_even 1 even_two 1] at hftc
  rw [tripleIntegralSecondDeriv_def, tripleIntegralDeriv_def]
  simp only [sq, mul_assoc] at hftc ⊢; linarith

/-- Exact closed-form evaluation of `(tildeC 1 4 ^ 2 * tildeC 1 2) * tripleIntegralSecondDeriv 1 4 2
4` in terms of `twoModeIpp424`. -/
theorem tripleIntegralSecondDeriv_1_4_2_4_eq :
    let q := scaledWavenumber 2; let p := scaledWavenumber 4
    (tildeC 1 4 ^ 2 * tildeC 1 2) * tripleIntegralSecondDeriv 1 4 2 4 =
      twoModeIpp424 q (cos q) (sin q) (tanh q) p (cos p) (sin p) (tanh p) := by
  intro q p
  have hqb := scaledWavenumber_two_bounds; have hpb := scaledWavenumber_four_bounds
  have hq_pos : 0 < q := by linarith [hqb.1, pi_pos]
  have hp_pos : 0 < p := by linarith [hpb.1, pi_pos]
  have hpq1 : 2 * p + q ≠ 0 := by linarith
  have hpq2 : 2 * p - q ≠ 0 := by linarith [hqb.2, hpb.1, pi_gt_three]
  have hc4 : tildeC 1 4 ≠ 0 := (tildeC_pos one_pos (by omega)).ne'
  have hc2 : tildeC 1 2 ≠ 0 := (tildeC_pos one_pos (by omega)).ne'
  have hcp : cosh p ≠ 0 := (cosh_pos p).ne'
  have hcq : cosh q ≠ 0 := (cosh_pos q).ne'
  have hc1 : ∀ t, ePart p t ^ 2 - cos (p * t) ^ 2 = ((cos p ^ 2 * (1 - tanh p ^ 2) - 1) / 2) +
      (cos p ^ 2 / (2 * cosh p ^ 2)) * cosh (2 * p * t) - (1 / 2 : ℝ) * cos (2 * p * t) :=
    fun t ↦ by
      dsimp [ePart]; rw [show 2 * p * t = 2 * (p * t) by ring, cosh_two_mul, cos_two_mul,
        tanh_eq_sinh_div_cosh]
      field_simp [hcp]
      rw [show cosh p ^ 2 = 1 + sinh p ^ 2 by linarith [cosh_sq_sub_sinh_sq p],
        show cosh (p * t) ^ 2 = 1 + sinh (p * t) ^ 2 by linarith [cosh_sq_sub_sinh_sq (p * t)]]
      ring
  have hfn : (fun t ↦ deriv (deriv (surfaceMode 1 4)) t * surfaceMode 1 2 t * surfaceMode 1 4 t) =
      fun t ↦ (tildeC 1 4 ^ 2 * tildeC 1 2)⁻¹ * p ^ 2 *
        (((cos p ^ 2 * (1 - tanh p ^ 2) - 1) / 2) * (ePart q t + cos (q * t)) +
          (cos p ^ 2 / (2 * cosh p ^ 2)) * (cosh (2 * p * t) * ePart q t) +
          (cos p ^ 2 / (2 * cosh p ^ 2)) * (cosh (2 * p * t) * cos (q * t)) -
          (1 / 2 : ℝ) * (ePart q t * cos (2 * p * t)) -
          (1 / 2 : ℝ) * (cos (2 * p * t) * cos (q * t))) := funext fun t ↦ by
    rw [deriv_deriv_surfaceMode_even one_ne_zero (by omega) (by decide) t,
      surfaceMode_of_even one_ne_zero (by omega) (by decide) t,
      surfaceMode_of_even one_ne_zero (by omega) (by decide) t,
      tildeXi_def, tildeXi_def, edgeFun_def, edgeFun_def, modeWavenumber_def, modeWavenumber_def,
      div_one, div_one]
    have h := hc1 t; dsimp [ePart] at h ⊢
    linear_combination (tildeC 1 4 ^ 2 * tildeC 1 2)⁻¹ * p ^ 2 *
      (cos q / cosh q * cosh (q * t) + cos (q * t)) * h
  have hce := cont_ePart q
  rw [tripleIntegralSecondDeriv_def, hfn, intervalIntegral.integral_const_mul, integral_five_sum
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  have i1 : (∫ t in (-1 : ℝ)..1, ((cos p ^ 2 * (1 - tanh p ^ 2) - 1) / 2) *
      (ePart q t + cos (q * t))) = 0 := by
    suffices hI : (∫ t in (-1 : ℝ)..1, ePart q t + cos (q * t)) = 0 by
      rw [intervalIntegral.integral_const_mul, hI, mul_zero]
    rw [int_add_eq hce (by fun_prop),
      show (fun t ↦ ePart q t) = fun t ↦ (cos q / cosh q) * cosh (q * t) from rfl,
      intervalIntegral.integral_const_mul, integral_cosh_mul q hq_pos.ne',
      integral_cos_mul q hq_pos.ne']
    have hzero : cos q * sinh q + sin q * cosh q = 0 := by
      have hz : cos q * tanh q + sin q = 0 := by
        dsimp [q]; rw [tanh_scaledWavenumber_even 0]
        field_simp [cos_scaledWavenumber_ne_zero (n := 2) (by omega)]; ring
      rw [tanh_eq_sinh_div_cosh] at hz
      field_simp [hcq] at hz; linarith
    field_simp [hcq, hq_pos.ne']; linarith
  have i2 : (∫ t in (-1 : ℝ)..1, (cos p ^ 2 / (2 * cosh p ^ 2)) * (cosh (2 * p * t) * ePart q t)) =
      (1 / 2 : ℝ) * cos p ^ 2 * cos q *
        ((2 * tanh p + tanh q * (1 + tanh p ^ 2)) / (2 * p + q) +
          (2 * tanh p - tanh q * (1 + tanh p ^ 2)) / (2 * p - q)) := by
    rw [show (fun t ↦ (cos p ^ 2 / (2 * cosh p ^ 2)) * (cosh (2 * p * t) * ePart q t)) =
        fun t ↦ (cos p ^ 2 * cos q / (4 * cosh p ^ 2 * cosh q)) *
          (cosh ((2 * p + q) * t) + cosh ((2 * p - q) * t)) from funext fun t ↦ by
        dsimp [ePart]; rw [add_mul, sub_mul, cosh_add, cosh_sub]; ring,
      intervalIntegral.integral_const_mul, int_add_eq (by fun_prop) (by fun_prop),
      integral_cosh_mul (2 * p + q) hpq1, integral_cosh_mul (2 * p - q) hpq2,
      sinh_add, sinh_sub, sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp [hcp, hcq, hpq1, hpq2]
    rw [show cosh p ^ 2 = 1 + sinh p ^ 2 by linarith [cosh_sq_sub_sinh_sq p]]; ring
  have i3 :
      (∫ t in (-1 : ℝ)..1, (cos p ^ 2 / (2 * cosh p ^ 2)) * (cosh (2 * p * t) * cos (q * t))) =
      cos p ^ 2 * (2 * p * (2 * tanh p) * cos q + q * (1 + tanh p ^ 2) * sin q) /
        (4 * p ^ 2 + q ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_cosh_mul_cos (2 * p) q (by positivity),
      sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh]
    field_simp [hcp, (by positivity : 4 * p ^ 2 + q ^ 2 ≠ 0)]
    rw [show cosh p ^ 2 = 1 + sinh p ^ 2 by linarith [cosh_sq_sub_sinh_sq p]]; ring
  have i4 : (∫ t in (-1 : ℝ)..1, (1 / 2 : ℝ) * (ePart q t * cos (2 * p * t))) =
      cos q * (q * tanh q * cos (2 * p) + 2 * p * sin (2 * p)) / (q ^ 2 + 4 * p ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_ePart_mul_cos q (2 * p) (by positivity)]; ring
  have i5 : (∫ t in (-1 : ℝ)..1, (1 / 2 : ℝ) * (cos (2 * p * t) * cos (q * t))) =
      (1 / 2 : ℝ) * (sin (2 * p + q) / (2 * p + q) + sin (2 * p - q) / (2 * p - q)) := by
    rw [show (fun t ↦ (1 / 2 : ℝ) * (cos (2 * p * t) * cos (q * t))) =
        fun t ↦ (1 / 4 : ℝ) * (cos ((2 * p + q) * t) + cos ((2 * p - q) * t)) from funext fun t ↦ by
        rw [add_mul, sub_mul, cos_add, cos_sub]; ring,
      intervalIntegral.integral_const_mul, int_add_eq (by fun_prop) (by fun_prop),
      integral_cos_mul (2 * p + q) hpq1, integral_cos_mul (2 * p - q) hpq2]; ring
  rw [i1, i2, i3, i4, i5, twoModeIpp424_def]
  dsimp only
  rw [cos_two_mul, sin_two_mul,
    show sin (2 * p - q) = (2 * sin p * cos p) * cos q - (2 * cos p ^ 2 - 1) * sin q by
      rw [sin_sub, sin_two_mul, cos_two_mul],
    show sin (2 * p + q) = (2 * sin p * cos p) * cos q + (2 * cos p ^ 2 - 1) * sin q by
      rw [sin_add, sin_two_mul, cos_two_mul]]
  field_simp [hc4, hc2, hpq1, hpq2]
  rw [show sin p ^ 2 = 1 - cos p ^ 2 by linarith [sin_sq_add_cos_sq p]]; ring

/-! ### Sign separation of $\mathcal{A}(4, 2, 2)$ and $\mathcal{A}(4, 2, 4)$ and erratum disproof -/

private lemma interactionA_1_1_4_2_2_pos : 0 < interactionA 1 1 4 2 2 := by
  have hc4 : 0 < tildeC 1 4 := tildeC_pos one_pos (by omega)
  have hc2 : 0 < tildeC 1 2 := tildeC_pos one_pos (by omega)
  have hqb := scaledWavenumber_two_bounds; have hpb := scaledWavenumber_four_bounds
  set q := scaledWavenumber 2; set p := scaledWavenumber 4
  have hA_eq : (tildeC 1 4 * tildeC 1 2 ^ 2) * interactionA 1 1 4 2 2 =
      (p * tanh p + 2 * (q * tanh q)) *
          twoModeIpPair p (cos p) (sin p) (tanh p) q (cos q) (sin q) (tanh q) -
        2 * ((q * tanh q) * ((-2 * (p * sin p)) * (4 * cos q ^ 2))) := by
    have hd41 : deriv (surfaceMode 1 4) 1 = (tildeC 1 4)⁻¹ * (-2 * p * sin p) := by
      have hcp : cos p ≠ 0 := cos_scaledWavenumber_ne_zero (n := 4) (by omega)
      rw [deriv_surfaceMode_even one_ne_zero (by omega) (by decide) 1, modeWavenumber_def,
        div_one, mul_one, ← tanh_eq_sinh_div_cosh]
      change (tildeC 1 4)⁻¹ * p * (cos p * tanh p - sin p) = _
      rw [show tanh p = -(sin p / cos p) from tanh_scaledWavenumber_even 1]
      field_simp [hcp]; ring
    have hs21 : surfaceMode 1 2 1 = (tildeC 1 2)⁻¹ * (2 * cos q) := by
      rw [surfaceMode_of_even one_ne_zero (by omega) (by decide) 1, tildeXi_def, edgeFun_def,
        modeWavenumber_def, div_one, mul_one, div_self (cosh_pos _).ne', mul_one, ← two_mul]
    have h1 := tripleIntegralDeriv_1_even_pair (n₁ := 4) (n₂ := 2) (by omega) (by decide) (by omega)
      (by decide) (by linarith [hqb.1, hpb.1, pi_pos]) (by linarith [hqb.2, hpb.1, pi_gt_three])
    dsimp only at h1
    rw [interactionA_def, tripleIntegralSecondDeriv_1_4_2_2_eq_ibp, hd41, hs21,
      show dispersionFreqSq 1 1 4 = p * tanh p by
        simp [dispersionFreqSq_def, modeWavenumber_def, (by decide : Even 4), p],
      show dispersionFreqSq 1 1 2 = q * tanh q by
        simp [dispersionFreqSq_def, modeWavenumber_def, even_two, q]]
    rw [← h1]; field_simp [hc4.ne', hc2.ne']; ring
  have hbr := twoModeA422_bracket_pos
  dsimp only at hbr
  nlinarith [show 0 < tildeC 1 4 * tildeC 1 2 ^ 2 by positivity]

private lemma interactionA_1_1_4_2_4_neg : interactionA 1 1 4 2 4 < 0 := by
  have hc4 : 0 < tildeC 1 4 := tildeC_pos one_pos (by omega)
  have hc2 : 0 < tildeC 1 2 := tildeC_pos one_pos (by omega)
  have hqb := scaledWavenumber_two_bounds; have hpb := scaledWavenumber_four_bounds
  set q := scaledWavenumber 2; set p := scaledWavenumber 4
  have hA_eq : (tildeC 1 4 ^ 2 * tildeC 1 2) * interactionA 1 1 4 2 4 =
      (p * tanh p) *
          twoModeIpPair q (cos q) (sin q) (tanh q) p (cos p) (sin p) (tanh p) -
        (q * tanh q) *
          twoModeIpp424 q (cos q) (sin q) (tanh q) p (cos p) (sin p) (tanh p) := by
    have h1 := tripleIntegralDeriv_1_even_pair (n₁ := 2) (n₂ := 4) (by omega) (by decide) (by omega)
      (by decide) (by linarith [hqb.1, hpb.1, pi_pos]) (by linarith [hqb.2, hpb.1, pi_gt_three])
    dsimp only at h1
    rw [tripleIntegralDeriv_comm, mul_comm (tildeC 1 2)] at h1
    have h2 := tripleIntegralSecondDeriv_1_4_2_4_eq
    dsimp only at h2
    calc (tildeC 1 4 ^ 2 * tildeC 1 2) * interactionA 1 1 4 2 4
        = dispersionFreqSq 1 1 4 * ((tildeC 1 4 ^ 2 * tildeC 1 2) * tripleIntegralDeriv 1 4 2 4) -
            dispersionFreqSq 1 1 2 *
              ((tildeC 1 4 ^ 2 * tildeC 1 2) * tripleIntegralSecondDeriv 1 4 2 4) := by
          rw [interactionA_def]; ring
      _ = _ := by
          rw [h1, h2,
            show dispersionFreqSq 1 1 4 = p * tanh p by
              simp [dispersionFreqSq_def, modeWavenumber_def, (by decide : Even 4), p],
            show dispersionFreqSq 1 1 2 = q * tanh q by
              simp [dispersionFreqSq_def, modeWavenumber_def, even_two, q]]
  have hbr := twoModeA424_bracket_neg
  dsimp only at hbr
  nlinarith [show 0 < tildeC 1 4 ^ 2 * tildeC 1 2 by positivity]

/-- Positivity of `interactionA B g 4 2 2` for all `0 < B` and `0 < g`. -/
theorem interactionA_4_2_2_pos {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    0 < interactionA B g 4 2 2 := by
  rw [interactionA_even_scaling g hB (by omega) (by decide) (by omega) (by decide) (by omega)
    (by decide)]
  exact mul_pos (div_pos hg (mul_pos (pow_pos hB 3) (sqrt_pos.mpr hB))) interactionA_1_1_4_2_2_pos

/-- Negativity of `interactionA B g 4 2 4` for all `0 < B` and `0 < g`. -/
theorem interactionA_4_2_4_neg {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    interactionA B g 4 2 4 < 0 := by
  rw [interactionA_even_scaling g hB (by omega) (by decide) (by omega) (by decide) (by omega)
    (by decide)]
  exact mul_neg_of_pos_of_neg (div_pos hg (mul_pos (pow_pos hB 3) (sqrt_pos.mpr hB)))
    interactionA_1_1_4_2_4_neg

/-- Disproof of the spectral equation for the fourth-mode displacement rate $\dot b_4$ with
$\mathcal{A}(4, 2, 2)$ in place of $\mathcal{A}(4, 2, 4)$: for all `B > 0` and `g > 0`,
`interactionA B g 4 2 2 ≠ interactionA B g 4 2 4`, so the misprinted right-hand side differs from
`spectralRhsB B g ε {2, 4} b a 4` whenever `ε ≠ 0`, `a 4 ≠ 0`, and `b 2 ≠ 0`. -/
theorem eq_3_3_b4_disproof {B g ε : ℝ} (hB : 0 < B) (hg : 0 < g) (b a : ℕ → ℝ) :
    interactionA B g 4 2 2 ≠ interactionA B g 4 2 4 ∧
      (ε ≠ 0 → a 4 ≠ 0 → b 2 ≠ 0 →
        spectralRhsB B g ε {2, 4} b a 4 ≠
          a 4 + ε * (dispersionFreqSq B g 4)⁻¹ *
            (interactionA B g 2 2 4 * a 2 * b 2 + interactionA B g 2 4 4 * a 2 * b 4 +
              interactionA B g 4 2 2 * a 4 * b 2 + interactionA B g 4 4 4 * a 4 * b 4)) := by
  have hne : interactionA B g 4 2 2 ≠ interactionA B g 4 2 4 :=
    ne_of_gt (lt_trans (interactionA_4_2_4_neg hB hg) (interactionA_4_2_2_pos hB hg))
  refine ⟨hne, fun hε ha4 hb2 heq ↦ ?_⟩
  rw [spectralRhsB_twoMode_4] at heq
  have hω4 : (dispersionFreqSq B g 4)⁻¹ ≠ 0 :=
    inv_ne_zero (dispersionFreqSq_pos hB hg (by omega)).ne'
  have hdiff : ε * (dispersionFreqSq B g 4)⁻¹ *
      ((interactionA B g 4 2 4 - interactionA B g 4 2 2) * a 4 * b 2) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact (mul_eq_zero.mp h1).elim hε hω4
  · rcases mul_eq_zero.mp h2 with h3 | hb0
    · exact (mul_eq_zero.mp h3).elim (fun hd ↦ hne (sub_eq_zero.mp hd).symm) ha4
    · exact hb2 hb0

end Papers.arxiv_2205_01585
