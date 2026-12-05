module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A short note on the
   appearance of the simplest antilinear ODE in several physical contexts", arXiv:2203.07277
   (v1), https://arxiv.org/abs/2203.07277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07277.GeneralSystems

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homogeneous Transformation from Antidiagonal Systems to Antilinear ODEs

Formalizes Section 2.1 (`subsec:transform_hom`, `eq:v_ODE`--`eq:Z_min_ODE`) of Dmitry Ponomarev,
"A short note on the appearance of the simplest antilinear ODE in several physical contexts"
(`arXiv:2203.07277v1`), plus the shared `iterConjIntegral` API for Section 2.2, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2203_07277.iterIntegral`, `tsum_iterIntegral_eq_exp`,
  `tsum_iterIntegral_odd_eq_sinh`, `tsum_iterIntegral_even_eq_cosh`: warmup linear ODE and
  Picard series identities (`eq:v_ODE`--`eq:cosh_id`).
* `Papers.arxiv_2203_07277.iterConjIntegral`, `Sf`, `Cf`, `homFundamentalMatrix`,
  `tendsto_picardAntidiagHom`: alternating conjugate iterated series and Picard convergence
  (`eq:Sf_def`--`eq:U_sol`).
* `Papers.arxiv_2203_07277.hasDerivAt_Cf`, `hasDerivAt_Sf`, `ZPlusHom`, `ZMinusHom`,
  `hom_antidiag_from_ZPlus_ZMinus`: intertwining ODEs (`eq:Sf_Cf_coupl`) and scalar antilinear
  decoupling (`eq:Z_pl_ODE`--`eq:Z_min_ODE`).

## Source correspondence

* Section 2.1 (`subsec:transform_hom`, equations `eq:v_ODE`--`eq:Z_min_ODE`) in
  `main.tex` (`arXiv:2203.07277v1`).

## Formalization Notes

None in Section 2.1.
-/

public section

namespace Papers.arxiv_2203_07277

open Complex Matrix MeasureTheory Set intervalIntegral
open scoped Topology

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private theorem conj_comp_conj (f : ℝ → ℂ) : starRingEnd ℂ ∘ (starRingEnd ℂ ∘ f) = f :=
  funext fun _ ↦ Complex.conj_conj _
private theorem two_mul_inj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
  fun _ _ h ↦ by dsimp only at h; omega
private theorem two_mul_succ_inj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
  fun _ _ h ↦ by dsimp only at h; omega
private theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 x₀) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((by rwa [uIcc_of_le hx₀] : ContinuousOn g (uIcc 0 x₀)).intervalIntegrable (μ := volume))
    left_mem_uIcc
  rwa [uIcc_of_le hx₀] at hc
private theorem intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E]
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Icc 0 x₀) : IntervalIntegrable g volume 0 x :=
  (hg.mono (uIcc_subset_Icc ⟨le_rfl, hx₀⟩ hx)).intervalIntegrable

/-! ### Warmup linear ODE `v' = f * v` and Picard series -/

/-- Iterated integrals `I_n(f)(x)` for the linear warmup ODE `v' = f * v` (`eq:v_Pic_sol`). -/
noncomputable def iterIntegral (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, _ => 1
  | n + 1, x => ∫ τ in (0 : ℝ)..x, f τ * iterIntegral f n τ

/-- Base case `iterIntegral f 0 x = 1`. -/
@[simp] theorem iterIntegral_zero_arg (f : ℝ → ℂ) (x : ℝ) : iterIntegral f 0 x = 1 := by rfl
/-- Inductive step `iterIntegral f (n + 1) x = ∫ τ in 0..x, f τ * iterIntegral f n τ`. -/
theorem iterIntegral_succ (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    iterIntegral f (n + 1) x = ∫ τ in (0 : ℝ)..x, f τ * iterIntegral f n τ := by rfl
/-- Evaluation at `x = 0`: `iterIntegral f n 0` equals `1` for `n = 0` and `0` for `n > 0`. -/
@[simp] theorem iterIntegral_zero_x (f : ℝ → ℂ) (n : ℕ) :
    iterIntegral f n 0 = if n = 0 then 1 else 0 := by cases n <;> simp [iterIntegral]

/-- Closed-form evaluation of `iterIntegral f n x` as `(∫₀ˣ f) ^ n / n!` (`eq:v_Pic_sol`). -/
theorem iterIntegral_eq_pow_div_factorial {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    iterIntegral f n x = (∫ τ in (0 : ℝ)..x, f τ) ^ n / (n.factorial : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp
    · have hf_x := hf.mono (Icc_subset_Icc_right hx.2)
      let F : ℝ → ℂ := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
      have hF_c := continuousOn_primitive_Icc hx_pos.le hf_x
      have hu_d : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s ↦ F s ^ (n + 1) / ((n + 1).factorial : ℂ))
          (f t * (F t ^ n / (n.factorial : ℂ))) t := fun t ht ↦
        (((hasDerivAt_pow (n + 1) (F t)).comp t
          (hasDerivAt_integral_Ioo hf_x ht)).div_const _).congr_deriv (by
            simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
            field_simp [Nat.cast_add_one_ne_zero n, Nat.factorial_ne_zero n])
      have hftc := integral_eq_sub_of_continuousOn_hasDerivAt_Ioo hx_pos
        ((hF_c.pow (n + 1)).div_const ((n + 1).factorial : ℂ))
        (hf_x.mul ((hF_c.pow n).div_const (n.factorial : ℂ))) hu_d ⟨hx_pos.le, le_rfl⟩
      simp only [Pi.pow_apply, Pi.mul_apply, integral_same,
        zero_pow (Nat.succ_ne_zero n), zero_div, zero_add] at hftc
      rw [iterIntegral_succ, hftc]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hx_pos.le] at hτ; rw [ih ⟨hτ.1, hτ.2.trans hx.2⟩]

/-- Picard series identity `∑' n, iterIntegral f n x = exp (∫₀ˣ f)` (`eq:v_exp_sol`). -/
theorem tsum_iterIntegral_eq_exp {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    ∑' n : ℕ, iterIntegral f n x = Complex.exp (∫ τ in (0 : ℝ)..x, f τ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ iterIntegral_eq_pow_div_factorial hf n hx
/-- Odd Picard series identity `∑' k, iterIntegral f (2k+1) x = sinh (∫₀ˣ f)` (`eq:sinh_id`). -/
theorem tsum_iterIntegral_odd_eq_sinh {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    ∑' k : ℕ, iterIntegral f (2 * k + 1) x = Complex.sinh (∫ τ in (0 : ℝ)..x, f τ) := by
  rw [Complex.sinh_eq_tsum]; exact tsum_congr fun k ↦ iterIntegral_eq_pow_div_factorial hf _ hx
/-- Even Picard series identity `∑' k, iterIntegral f (2k) x = cosh (∫₀ˣ f)` (`eq:cosh_id`). -/
theorem tsum_iterIntegral_even_eq_cosh {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    ∑' k : ℕ, iterIntegral f (2 * k) x = Complex.cosh (∫ τ in (0 : ℝ)..x, f τ) := by
  rw [Complex.cosh_eq_tsum]; exact tsum_congr fun k ↦ iterIntegral_eq_pow_div_factorial hf _ hx

/-- `v(x) = exp (∫₀ˣ f)` satisfies `v'(x) = f(x) * v(x)` on `(0, x₀)` (`eq:v_ODE`). -/
theorem hasDerivAt_exp_integral {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (fun t ↦ Complex.exp (∫ τ in (0 : ℝ)..t, f τ))
      (f x * Complex.exp (∫ τ in (0 : ℝ)..x, f τ)) x := by
  simpa only [Function.comp_def, mul_comm (f x)] using
    (Complex.hasDerivAt_exp _).comp x (hasDerivAt_integral_Ioo hf hx)

/-- Integral equation `exp (∫₀ˣ f) = 1 + ∫₀ˣ f(τ) exp (∫₀^τ f) dτ` (`eq:v_ODE`). -/
theorem exp_integral_eq_one_add_integral {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    Complex.exp (∫ τ in (0 : ℝ)..x, f τ) =
      1 + ∫ τ in (0 : ℝ)..x, f τ * Complex.exp (∫ s in (0 : ℝ)..τ, f s) := by
  have hv_c := Complex.continuous_exp.comp_continuousOn (continuousOn_primitive_Icc hx₀.le hf)
  simpa using integral_eq_sub_of_continuousOn_hasDerivAt_Ioo hx₀ hv_c (hf.mul hv_c)
    (fun t ht ↦ hasDerivAt_exp_integral hf ht) hx

/-- Uniqueness on `[0, x₀]` for `v'(x) = f(x) * v(x)` with `v(0) = 1` (`eq:v_ODE`). -/
theorem eqOn_exp_integral_of_linear_ode {x₀ : ℝ} (hx₀ : 0 < x₀) {f v : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hv_cont : ContinuousOn v (Icc 0 x₀))
    (hv_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt v (f x * v x) x) (hv0 : v 0 = 1) :
    EqOn v (fun x ↦ Complex.exp (∫ τ in (0 : ℝ)..x, f τ)) (Icc 0 x₀) := by
  have he_c := Complex.continuous_exp.comp_continuousOn (continuousOn_primitive_Icc hx₀.le hf).neg
  have hw_d : ∀ x ∈ Ioo 0 x₀,
      HasDerivAt (fun t ↦ v t * Complex.exp (-∫ τ in (0 : ℝ)..t, f τ)) 0 x := fun x hx ↦
    ((hv_deriv x hx).mul (by
      simpa only [Function.comp_def, Pi.neg_apply, smul_eq_mul, mul_comm (-f x), neg_mul] using
        (Complex.hasDerivAt_exp _).comp x (hasDerivAt_integral_Ioo hf hx).neg)).congr_deriv
      (by ring)
  intro x hx
  have hw_eq : v x * Complex.exp (-∫ τ in (0 : ℝ)..x, f τ) = 1 := by
    simpa [hv0] using integral_eq_sub_of_continuousOn_hasDerivAt_Ioo hx₀ (hv_cont.mul he_c)
      continuousOn_const hw_d hx
  dsimp only; rw [← one_mul (Complex.exp (∫ τ in (0 : ℝ)..x, f τ)), ← hw_eq, mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### Shared alternating conjugate iterated integrals -/

/-- Alternating conjugate iterated integral `J_n(f, h)(x)` with `J_0 = h` and
`J_{n+1}(f, h)(x) = ∫₀ˣ f(τ) J_n(conj ∘ f, h)(τ) dτ` (`eq:Sf_def`--`eq:Cfh_def`). -/
noncomputable def iterConjIntegral (f h : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => h x
  | n + 1, x => ∫ τ in (0 : ℝ)..x, f τ * iterConjIntegral (starRingEnd ℂ ∘ f) h n τ

/-- Base case `iterConjIntegral f h 0 x = h x`. -/
@[simp] theorem iterConjIntegral_zero (f h : ℝ → ℂ) (x : ℝ) :
    iterConjIntegral f h 0 x = h x := by rfl
/-- Inductive step `iterConjIntegral f h (n + 1) x`. -/
theorem iterConjIntegral_succ (f h : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    iterConjIntegral f h (n + 1) x =
      ∫ τ in (0 : ℝ)..x, f τ * iterConjIntegral (starRingEnd ℂ ∘ f) h n τ := by rfl
/-- At `x = 0`, every positive-order alternating integral vanishes. -/
@[simp] theorem iterConjIntegral_at_zero_succ (f h : ℝ → ℂ) (n : ℕ) :
    iterConjIntegral f h (n + 1) 0 = 0 := by simp [iterConjIntegral_succ]

/-- Complex conjugation commutes with `iterConjIntegral`. -/
theorem conj_iterConjIntegral (f h : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    starRingEnd ℂ (iterConjIntegral f h n x) =
      iterConjIntegral (starRingEnd ℂ ∘ f) (starRingEnd ℂ ∘ h) n x := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [iterConjIntegral_succ, iterConjIntegral_succ, ← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp [map_mul, ih]

/-- Scaling `h` by a constant `c` pulls out of `iterConjIntegral`. -/
theorem iterConjIntegral_const_mul (f h : ℝ → ℂ) (c : ℂ) (n : ℕ) (x : ℝ) :
    iterConjIntegral f (fun t ↦ c * h t) n x = c * iterConjIntegral f h n x := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [iterConjIntegral_succ, iterConjIntegral_succ,
      show (fun τ ↦ f τ * iterConjIntegral (starRingEnd ℂ ∘ f) (fun t ↦ c * h t) n τ) =
        fun τ ↦ c * (f τ * iterConjIntegral (starRingEnd ℂ ∘ f) h n τ) from
          funext fun τ ↦ by rw [ih]; ring, intervalIntegral.integral_const_mul]

/-- Continuity of `iterConjIntegral f h n` on `[0, x₀]`. -/
theorem continuousOn_iterConjIntegral {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀)) (n : ℕ) :
    ContinuousOn (iterConjIntegral f h n) (Icc 0 x₀) := by
  by_cases hx₀ : 0 ≤ x₀
  · induction n generalizing f with
    | zero => exact hh
    | succ n ih =>
      exact continuousOn_primitive_Icc hx₀ (hf.mul (ih (continuous_conj.comp_continuousOn hf)))
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hx₀)]

/-- Factorial norm bound `‖iterConjIntegral f h n x‖ ≤ H * (M * x) ^ n / n!` on `[0, x₀]`. -/
theorem norm_iterConjIntegral_le {x₀ M H : ℝ} {f h : ℝ → ℂ}
    (hfM : ∀ t ∈ Icc 0 x₀, ‖f t‖ ≤ M) (hhH : ∀ t ∈ Icc 0 x₀, ‖h t‖ ≤ H)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    ‖iterConjIntegral f h n x‖ ≤ H * (M * x) ^ n / (n.factorial : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hfM 0 ⟨le_rfl, hx.1.trans hx.2⟩)
  induction n generalizing f x with
  | zero => simpa using hhH x hx
  | succ n ih =>
    let g : ℝ → ℝ := fun τ ↦ H * M ^ (n + 1) / (n.factorial : ℝ) * τ ^ n
    have hle : ∀ τ ∈ Ioc 0 x, ‖f τ * iterConjIntegral (starRingEnd ℂ ∘ f) h n τ‖ ≤ g τ := by
      intro τ hτ; have hτIcc : τ ∈ Icc 0 x₀ := ⟨hτ.1.le, hτ.2.trans hx.2⟩; rw [norm_mul]
      calc ‖f τ‖ * ‖iterConjIntegral (starRingEnd ℂ ∘ f) h n τ‖
          ≤ M * (H * (M * τ) ^ n / (n.factorial : ℝ)) := mul_le_mul (hfM τ hτIcc)
            (ih (fun t ht ↦ by simpa using hfM t ht) hτIcc) (norm_nonneg _) hM0
        _ = g τ := by dsimp [g]; rw [mul_pow, pow_succ]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hx.1
      (Filter.Eventually.of_forall hle)
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 x (μ := volume))
    have hpow : ∫ τ in (0 : ℝ)..x, τ ^ n = x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦
        ((hasDerivAt_pow (n + 1) τ).div_const ((n + 1 : ℕ) : ℝ)).congr_deriv (by
          rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.succ_ne_zero)]))
        ((continuous_pow n).intervalIntegrable 0 x (μ := volume))
    exact hnorm.trans_eq (by
      dsimp [g]; rw [intervalIntegral.integral_const_mul, hpow, Nat.factorial_succ, Nat.cast_mul,
        mul_pow]; ring)

private theorem norm_iterConjIntegral_le_Icc {x₀ M H : ℝ} {f h : ℝ → ℂ}
    (hM0 : 0 ≤ M) (hH0 : 0 ≤ H) (hfM : ∀ t ∈ Icc 0 x₀, ‖f t‖ ≤ M)
    (hhH : ∀ t ∈ Icc 0 x₀, ‖h t‖ ≤ H) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    ‖iterConjIntegral f h n x‖ ≤ H * (M * x₀) ^ n / (n.factorial : ℝ) :=
  (norm_iterConjIntegral_le hfM hhH n hx).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM0 hx.1)
      (mul_le_mul_of_nonneg_left hx.2 hM0) n) hH0) (by positivity))

/-- Summability of `n ↦ iterConjIntegral f h n x` at any `x ∈ [0, x₀]`. -/
theorem summable_iterConjIntegral {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Icc 0 x₀) : Summable fun n : ℕ ↦ iterConjIntegral f h n x := by
  obtain ⟨M, hfM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨H, hhH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine .of_norm_bounded ((Real.summable_pow_div_factorial (M * x)).mul_left H) fun n ↦ ?_
  simpa only [mul_div_assoc] using norm_iterConjIntegral_le hfM hhH n hx
/-- Summability of the even-order alternating integrals on `[0, x₀]`. -/
theorem summable_iterConjIntegral_even {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Icc 0 x₀) : Summable fun k : ℕ ↦ iterConjIntegral f h (2 * k) x :=
  (summable_iterConjIntegral hf hh hx).comp_injective two_mul_inj
/-- Summability of the odd-order alternating integrals on `[0, x₀]`. -/
theorem summable_iterConjIntegral_odd {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Icc 0 x₀) : Summable fun k : ℕ ↦ iterConjIntegral f h (2 * k + 1) x :=
  (summable_iterConjIntegral hf hh hx).comp_injective two_mul_succ_inj

/-- Derivative of `iterConjIntegral f h (n + 1)` on `(0, x₀)`. -/
theorem hasDerivAt_iterConjIntegral_succ {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (iterConjIntegral f h (n + 1))
      (f x * iterConjIntegral (starRingEnd ℂ ∘ f) h n x) x :=
  hasDerivAt_integral_Ioo
    (hf.mul (continuousOn_iterConjIntegral (continuous_conj.comp_continuousOn hf) hh n)) hx

private theorem continuousOn_tsum_iterConjIntegral_subseq {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    (a : ℕ → ℕ) (ha : Function.Injective a) :
    ContinuousOn (fun x ↦ ∑' k : ℕ, iterConjIntegral f h (a k) x) (Icc 0 x₀) := by
  by_cases hx₀ : 0 ≤ x₀
  · obtain ⟨M, hfM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    obtain ⟨H, hhH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have hu : Summable fun k : ℕ ↦ H * (M * x₀) ^ (a k) / ((a k).factorial : ℝ) :=
      (((Real.summable_pow_div_factorial (M * x₀)).mul_left H).comp_injective ha).congr
        fun _ ↦ (mul_div_assoc _ _ _).symm
    exact continuousOn_tsum (fun k ↦ continuousOn_iterConjIntegral hf hh (a k)) hu
      fun k _ hx ↦ norm_iterConjIntegral_le_Icc ((norm_nonneg (f 0)).trans (hfM 0 ⟨le_rfl, hx₀⟩))
        ((norm_nonneg (h 0)).trans (hhH 0 ⟨le_rfl, hx₀⟩)) hfM hhH (a k) hx
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hx₀)]

/-- Continuity on `[0, x₀]` of the even alternating series `∑' k, iterConjIntegral f h (2k) x`. -/
theorem continuousOn_tsum_iterConjIntegral_even {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀)) :
    ContinuousOn (fun x ↦ ∑' k : ℕ, iterConjIntegral f h (2 * k) x) (Icc 0 x₀) :=
  continuousOn_tsum_iterConjIntegral_subseq hf hh (fun k ↦ 2 * k) two_mul_inj
/-- Continuity on `[0, x₀]` of the odd alternating series. -/
theorem continuousOn_tsum_iterConjIntegral_odd {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀)) :
    ContinuousOn (fun x ↦ ∑' k : ℕ, iterConjIntegral f h (2 * k + 1) x) (Icc 0 x₀) :=
  continuousOn_tsum_iterConjIntegral_subseq hf hh (fun k ↦ 2 * k + 1) two_mul_succ_inj

private theorem hasDerivAt_tsum_iterConjIntegral_shift {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    (a : ℕ → ℕ) (ha : Function.Injective a) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (fun t ↦ ∑' k : ℕ, iterConjIntegral f h (a k + 1) t)
      (f x * ∑' k : ℕ, iterConjIntegral (starRingEnd ℂ ∘ f) h (a k) x) x := by
  have hx₀ : 0 ≤ x₀ := (hx.1.trans hx.2).le
  obtain ⟨M, hfM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨H, hhH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hfM 0 ⟨le_rfl, hx₀⟩)
  have hu : Summable fun k : ℕ ↦ M * (H * (M * x₀) ^ (a k) / ((a k).factorial : ℝ)) :=
    ((((Real.summable_pow_div_factorial (M * x₀)).mul_left H).comp_injective ha).congr
      fun _ ↦ (mul_div_assoc _ _ _).symm).mul_left M
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k _ hy ↦ hasDerivAt_iterConjIntegral_succ hf hh (a k) hy) (fun k y hy ↦ by
      have hyIcc : y ∈ Icc 0 x₀ := Ioo_subset_Icc_self hy; rw [norm_mul]
      exact mul_le_mul (hfM y hyIcc) (norm_iterConjIntegral_le_Icc hM0
        ((norm_nonneg (h 0)).trans (hhH 0 ⟨le_rfl, hx₀⟩)) (fun t ht ↦ by simpa using hfM t ht)
        hhH (a k) hyIcc) (norm_nonneg _) hM0)
    hx ((summable_iterConjIntegral hf hh (Ioo_subset_Icc_self hx)).comp_injective
      fun _ _ h ↦ ha (Nat.succ.inj h)) hx
  exact hderiv.congr_deriv (((summable_iterConjIntegral (continuous_conj.comp_continuousOn hf) hh
    (Ioo_subset_Icc_self hx)).comp_injective ha).tsum_mul_left (f x))

/-- Termwise differentiation of the odd alternating series on `(0, x₀)` (`eq:Sf_Cf_coupl`). -/
theorem hasDerivAt_tsum_iterConjIntegral_odd {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (fun t ↦ ∑' k : ℕ, iterConjIntegral f h (2 * k + 1) t)
      (f x * ∑' k : ℕ, iterConjIntegral (starRingEnd ℂ ∘ f) h (2 * k) x) x :=
  hasDerivAt_tsum_iterConjIntegral_shift hf hh (fun k ↦ 2 * k) two_mul_inj hx

/-- Termwise differentiation of the even alternating series on `(0, x₀)` (`eq:Sf_Cf_coupl`). -/
theorem hasDerivAt_tsum_iterConjIntegral_even {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) {h' : ℂ} (hhd : HasDerivAt h h' x) :
    HasDerivAt (fun t ↦ ∑' k : ℕ, iterConjIntegral f h (2 * k) t)
      (h' + f x * ∑' k : ℕ, iterConjIntegral (starRingEnd ℂ ∘ f) h (2 * k + 1) x) x := by
  have hevq : (fun t ↦ h t + ∑' k : ℕ, iterConjIntegral f h (2 * k + 2) t) =ᶠ[𝓝 x]
      (fun t ↦ ∑' k : ℕ, iterConjIntegral f h (2 * k) t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    simpa [iterConjIntegral_zero, mul_add] using
      (summable_iterConjIntegral_even hf hh (Ioo_subset_Icc_self ht)).tsum_eq_zero_add.symm
  exact (hhd.add (hasDerivAt_tsum_iterConjIntegral_shift hf hh (fun k ↦ 2 * k + 1)
    two_mul_succ_inj hx)).congr_of_eventuallyEq hevq.symm

/-! ### `Sf`, `Cf`, fundamental matrix, alternating products, and Picard iteration -/

/-- Odd-order alternating series `S_f(x)` (`eq:Sf_def`). -/
noncomputable def Sf (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, iterConjIntegral f (fun _ ↦ 1) (2 * k + 1) x
/-- Definitional equation for `Sf`. -/
theorem Sf_def (f : ℝ → ℂ) (x : ℝ) :
    Sf f x = ∑' k : ℕ, iterConjIntegral f (fun _ ↦ 1) (2 * k + 1) x := by rfl
/-- Even-order alternating series `C_f(x)` (`eq:Cf_def`). -/
noncomputable def Cf (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, iterConjIntegral f (fun _ ↦ 1) (2 * k) x
/-- Definitional equation for `Cf`. -/
theorem Cf_def (f : ℝ → ℂ) (x : ℝ) :
    Cf f x = ∑' k : ℕ, iterConjIntegral f (fun _ ↦ 1) (2 * k) x := by rfl

/-- Initial value `S_f(0) = 0`. -/
@[simp] theorem Sf_at_zero (f : ℝ → ℂ) : Sf f 0 = 0 := by simp [Sf_def]
/-- Initial value `C_f(0) = 1`. -/
@[simp] theorem Cf_at_zero (f : ℝ → ℂ) : Cf f 0 = 1 := by
  rw [Cf_def, tsum_eq_single 0 fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.mul_succ]; exact iterConjIntegral_at_zero_succ f (fun _ ↦ 1) (2 * m + 1)]
  simp
/-- Conjugation identity `conj (S_f x) = S_{conj ∘ f} x`. -/
theorem Sf_conj (f : ℝ → ℂ) (x : ℝ) : starRingEnd ℂ (Sf f x) = Sf (starRingEnd ℂ ∘ f) x := by
  rw [Sf_def, Sf_def]; change star (∑' k : ℕ, _) = _; rw [tsum_star]
  exact tsum_congr fun k ↦ by
    simpa [Function.comp_def] using conj_iterConjIntegral f (fun _ ↦ 1) (2 * k + 1) x
/-- Conjugation identity `conj (C_f x) = C_{conj ∘ f} x`. -/
theorem Cf_conj (f : ℝ → ℂ) (x : ℝ) : starRingEnd ℂ (Cf f x) = Cf (starRingEnd ℂ ∘ f) x := by
  rw [Cf_def, Cf_def]; change star (∑' k : ℕ, _) = _; rw [tsum_star]
  exact tsum_congr fun k ↦ by
    simpa [Function.comp_def] using conj_iterConjIntegral f (fun _ ↦ 1) (2 * k) x
/-- Continuity of `Sf f` on `[0, x₀]`. -/
theorem continuousOn_Sf {x₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀)) :
    ContinuousOn (Sf f) (Icc 0 x₀) :=
  continuousOn_tsum_iterConjIntegral_odd hf continuousOn_const
/-- Continuity of `Cf f` on `[0, x₀]`. -/
theorem continuousOn_Cf {x₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀)) :
    ContinuousOn (Cf f) (Icc 0 x₀) :=
  continuousOn_tsum_iterConjIntegral_even hf continuousOn_const

/-- Fundamental matrix `[[Cf f x, Sf f x], [Sf (conj ∘ f) x, Cf (conj ∘ f) x]]` (`eq:U_sol`). -/
noncomputable def homFundamentalMatrix (f : ℝ → ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Cf f x | 0, 1 => Sf f x
    | 1, 0 => Sf (starRingEnd ℂ ∘ f) x | 1, 1 => Cf (starRingEnd ℂ ∘ f) x
/-- Definitional equation for `homFundamentalMatrix`. -/
theorem homFundamentalMatrix_def (f : ℝ → ℂ) (x : ℝ) :
    homFundamentalMatrix f x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Cf f x | 0, 1 => Sf f x
      | 1, 0 => Sf (starRingEnd ℂ ∘ f) x | 1, 1 => Cf (starRingEnd ℂ ∘ f) x := by rfl
/-- `(0, 0)` entry of `homFundamentalMatrix`. -/
@[simp] theorem homFundamentalMatrix_apply_00 (f : ℝ → ℂ) (x : ℝ) :
    homFundamentalMatrix f x 0 0 = Cf f x := by rfl
/-- `(0, 1)` entry of `homFundamentalMatrix`. -/
@[simp] theorem homFundamentalMatrix_apply_01 (f : ℝ → ℂ) (x : ℝ) :
    homFundamentalMatrix f x 0 1 = Sf f x := by rfl
/-- `(1, 0)` entry of `homFundamentalMatrix`. -/
@[simp] theorem homFundamentalMatrix_apply_10 (f : ℝ → ℂ) (x : ℝ) :
    homFundamentalMatrix f x 1 0 = Sf (starRingEnd ℂ ∘ f) x := by rfl
/-- `(1, 1)` entry of `homFundamentalMatrix`. -/
@[simp] theorem homFundamentalMatrix_apply_11 (f : ℝ → ℂ) (x : ℝ) :
    homFundamentalMatrix f x 1 1 = Cf (starRingEnd ℂ ∘ f) x := by rfl
/-- First coordinate of `homFundamentalMatrix f x *ᵥ v`. -/
@[simp] theorem homFundamentalMatrix_mulVec_0 (f : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (homFundamentalMatrix f x *ᵥ v) 0 = Cf f x * v 0 + Sf f x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Second coordinate of `homFundamentalMatrix f x *ᵥ v`. -/
@[simp] theorem homFundamentalMatrix_mulVec_1 (f : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (homFundamentalMatrix f x *ᵥ v) 1 =
      Sf (starRingEnd ℂ ∘ f) x * v 0 + Cf (starRingEnd ℂ ∘ f) x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Conjugate symmetry of `homFundamentalMatrix` (`eq:U_sol`). -/
theorem homFundamentalMatrix_eq_conj (f : ℝ → ℂ) (x : ℝ) :
    homFundamentalMatrix f x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Cf f x | 0, 1 => Sf f x
      | 1, 0 => starRingEnd ℂ (Sf f x) | 1, 1 => starRingEnd ℂ (Cf f x) := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Sf_conj, Cf_conj]
/-- Initial value `homFundamentalMatrix f 0 = 1`. -/
@[simp] theorem homFundamentalMatrix_zero (f : ℝ → ℂ) : homFundamentalMatrix f 0 = 1 := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp

/-- Scalar alternating product `f(τ_{n-1}) conj(f(τ_{n-2})) ...` (`main.tex:251-263`). -/
def altScalProd (f : ℝ → ℂ) (τ : ℕ → ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => f (τ n) * altScalProd (starRingEnd ℂ ∘ f) τ n
/-- Iterated matrix product `A(τ_{n-1}) ... A(τ_0)` (`main.tex:251-263`). -/
def altAntidiagProd (f : ℝ → ℂ) (τ : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => antidiagMatrix f (τ n) * altAntidiagProd f τ n

private theorem altAntidiagProd_parity (f : ℝ → ℂ) (τ : ℕ → ℝ) (n : ℕ) :
    (Even n → altAntidiagProd f τ n =
      Matrix.diagonal ![altScalProd f τ n, altScalProd (starRingEnd ℂ ∘ f) τ n]) ∧
    (Odd n → altAntidiagProd f τ n = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => altScalProd f τ n | 1, 0 => altScalProd (starRingEnd ℂ ∘ f) τ n | _, _ => 0) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ by cases (Nat.not_odd_zero h)⟩
    ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp [altAntidiagProd, altScalProd]
  | succ n ih =>
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · rw [altAntidiagProd, ih.2 (by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hn)]
      ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, altScalProd, conj_comp_conj]
    · rw [altAntidiagProd, ih.1 (by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at hn)]
      ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, altScalProd, conj_comp_conj]

/-- Even-length product `A(τ_{2k-1}) ... A(τ_0)` is diagonal (`main.tex:251-263`). -/
theorem altAntidiagProd_even (f : ℝ → ℂ) (τ : ℕ → ℝ) (k : ℕ) :
    altAntidiagProd f τ (2 * k) =
      Matrix.diagonal ![altScalProd f τ (2 * k), altScalProd (starRingEnd ℂ ∘ f) τ (2 * k)] :=
  (altAntidiagProd_parity f τ (2 * k)).1 (even_two_mul k)
/-- Odd-length product `A(τ_{2k}) ... A(τ_0)` is antidiagonal (`main.tex:251-263`). -/
theorem altAntidiagProd_odd (f : ℝ → ℂ) (τ : ℕ → ℝ) (k : ℕ) :
    altAntidiagProd f τ (2 * k + 1) = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => altScalProd f τ (2 * k + 1)
      | 1, 0 => altScalProd (starRingEnd ℂ ∘ f) τ (2 * k + 1) | _, _ => 0 :=
  (altAntidiagProd_parity f τ (2 * k + 1)).2 (odd_two_mul_add_one k)

/-- Explicit 2-fold product `A(τ₂) A(τ₁)` (`main.tex:251-253`). -/
theorem antidiagMatrix_mul_two (f : ℝ → ℂ) (τ₂ τ₁ : ℝ) :
    antidiagMatrix f τ₂ * antidiagMatrix f τ₁ =
      Matrix.diagonal ![f τ₂ * starRingEnd ℂ (f τ₁), starRingEnd ℂ (f τ₂) * f τ₁] := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Explicit 3-fold product `A(τ₃) A(τ₂) A(τ₁)` (`main.tex:254-257`). -/
theorem antidiagMatrix_mul_three (f : ℝ → ℂ) (τ₃ τ₂ τ₁ : ℝ) :
    antidiagMatrix f τ₃ * antidiagMatrix f τ₂ * antidiagMatrix f τ₁ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => f τ₃ * starRingEnd ℂ (f τ₂) * f τ₁
        | 1, 0 => starRingEnd ℂ (f τ₃) * f τ₂ * starRingEnd ℂ (f τ₁) | _, _ => 0 := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
/-- Explicit 4-fold product `A(τ₄) A(τ₃) A(τ₂) A(τ₁)` (`main.tex:260-263`). -/
theorem antidiagMatrix_mul_four (f : ℝ → ℂ) (τ₄ τ₃ τ₂ τ₁ : ℝ) :
    antidiagMatrix f τ₄ * antidiagMatrix f τ₃ * antidiagMatrix f τ₂ * antidiagMatrix f τ₁ =
      Matrix.diagonal ![f τ₄ * starRingEnd ℂ (f τ₃) * f τ₂ * starRingEnd ℂ (f τ₁),
        starRingEnd ℂ (f τ₄) * f τ₃ * starRingEnd ℂ (f τ₂) * f τ₁] := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

/-- Picard iterates `U^{(N)}` for the integral equation `eq:U_int_form`. -/
noncomputable def picardAntidiagHom (f : ℝ → ℂ) (U₀ : Fin 2 → ℂ) : ℕ → ℝ → Fin 2 → ℂ
  | 0, _ => U₀
  | N + 1, x => U₀ + ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagHom f U₀ N τ
/-- Base case `picardAntidiagHom f U₀ 0 x = U₀`. -/
@[simp] theorem picardAntidiagHom_zero (f : ℝ → ℂ) (U₀ : Fin 2 → ℂ) (x : ℝ) :
    picardAntidiagHom f U₀ 0 x = U₀ := by rfl
/-- Inductive step for `picardAntidiagHom`. -/
theorem picardAntidiagHom_succ (f : ℝ → ℂ) (U₀ : Fin 2 → ℂ) (N : ℕ) (x : ℝ) :
    picardAntidiagHom f U₀ (N + 1) x =
      U₀ + ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagHom f U₀ N τ := by rfl

/-- `N`-th partial-sum matrix approximating `homFundamentalMatrix` (`eq:U_sol`). -/
noncomputable def homPartialMatrix (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral f (fun _ ↦ 1) (2 * k) x
    | 0, 1 => ∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral f (fun _ ↦ 1) (2 * k + 1) x
    | 1, 0 => ∑ k ∈ Finset.range ((N + 1) / 2),
        iterConjIntegral (starRingEnd ℂ ∘ f) (fun _ ↦ 1) (2 * k + 1) x
    | 1, 1 => ∑ k ∈ Finset.range (N / 2 + 1),
        iterConjIntegral (starRingEnd ℂ ∘ f) (fun _ ↦ 1) (2 * k) x

private theorem continuousOn_antidiagMatrix_mulVec {x₀ : ℝ} {f : ℝ → ℂ} {U : ℝ → Fin 2 → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hU : ContinuousOn U (Icc 0 x₀)) :
    ContinuousOn (fun τ ↦ antidiagMatrix f τ *ᵥ U τ) (Icc 0 x₀) := by
  rw [continuousOn_pi, Fin.forall_fin_two]
  exact ⟨by simp only [antidiagMatrix_mulVec_0]; exact hf.mul ((continuousOn_pi.mp hU) 1),
    by simp only [antidiagMatrix_mulVec_1]
       exact (continuous_conj.comp_continuousOn hf).mul ((continuousOn_pi.mp hU) 0)⟩

private theorem continuousOn_picardAntidiagHom {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) (N : ℕ) :
    ContinuousOn (picardAntidiagHom f U₀ N) (Icc 0 x₀) := by
  induction N with
  | zero => exact continuousOn_const
  | succ N ih =>
    exact continuousOn_const.add (continuousOn_primitive_Icc hx₀
      (continuousOn_antidiagMatrix_mulVec hf ih))

private theorem homPartialMatrix_mulVec_0 (f : ℝ → ℂ) (N : ℕ) (x : ℝ) (v : Fin 2 → ℂ) :
    (homPartialMatrix f N x *ᵥ v) 0 =
      (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral f (fun _ ↦ 1) (2 * k) x) * v 0 +
      (∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral f (fun _ ↦ 1) (2 * k + 1) x) * v 1 := by
  simp [homPartialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem homPartialMatrix_mulVec_1 (f : ℝ → ℂ) (N : ℕ) (x : ℝ) (v : Fin 2 → ℂ) :
    (homPartialMatrix f N x *ᵥ v) 1 = (∑ k ∈ Finset.range ((N + 1) / 2),
        iterConjIntegral (starRingEnd ℂ ∘ f) (fun _ ↦ 1) (2 * k + 1) x) * v 0 +
      (∑ k ∈ Finset.range (N / 2 + 1),
        iterConjIntegral (starRingEnd ℂ ∘ f) (fun _ ↦ 1) (2 * k) x) * v 1 := by
  simp [homPartialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem picardAntidiagHom_step_sum {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 x₀)) (N : ℕ) (a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    a + ∫ τ in (0 : ℝ)..x, g τ *
      ((∑ k ∈ Finset.range ((N + 1) / 2),
        iterConjIntegral (starRingEnd ℂ ∘ g) (fun _ ↦ 1) (2 * k + 1) τ) * a +
       (∑ k ∈ Finset.range (N / 2 + 1),
         iterConjIntegral (starRingEnd ℂ ∘ g) (fun _ ↦ 1) (2 * k) τ) * b) =
      (∑ k ∈ Finset.range ((N + 1) / 2 + 1), iterConjIntegral g (fun _ ↦ 1) (2 * k) x) * a +
      (∑ k ∈ Finset.range ((N + 1 + 1) / 2), iterConjIntegral g (fun _ ↦ 1) (2 * k + 1) x) * b := by
  have hint (m : ℕ) : IntervalIntegrable
      (fun τ ↦ g τ * iterConjIntegral (starRingEnd ℂ ∘ g) (fun _ ↦ 1) m τ) volume 0 x :=
    intervalIntegrable_Icc hx₀ (hg.mul (continuousOn_iterConjIntegral
      (continuous_conj.comp_continuousOn hg) continuousOn_const m)) hx
  have hs (s : Finset ℕ) (m : ℕ → ℕ) (c : ℂ) : IntervalIntegrable
      (fun τ ↦ (∑ k ∈ s, g τ * iterConjIntegral (starRingEnd ℂ ∘ g) (fun _ ↦ 1) (m k) τ) * c)
      volume 0 x := by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum s fun k _ ↦ hint (m k)).mul_const c
  simp_rw [mul_add, ← mul_assoc, Finset.mul_sum]
  rw [intervalIntegral.integral_add (hs _ _ a) (hs _ _ b), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_finsetSum (fun k _ ↦ hint (2 * k + 1)),
    intervalIntegral.integral_finsetSum (fun k _ ↦ hint (2 * k))]
  simp only [← iterConjIntegral_succ]
  rw [show (N + 1 + 1) / 2 = N / 2 + 1 by omega, ← add_assoc,
    show a + (∑ k ∈ Finset.range ((N + 1) / 2),
      iterConjIntegral g (fun _ ↦ 1) (2 * k + 1 + 1) x) * a =
      (∑ k ∈ Finset.range ((N + 1) / 2 + 1), iterConjIntegral g (fun _ ↦ 1) (2 * k) x) * a by
        rw [Finset.sum_range_succ', mul_zero, iterConjIntegral_zero, add_comm, add_mul, one_mul]
        simp only [show ∀ k : ℕ, 2 * k + 1 + 1 = 2 * (k + 1) from fun k ↦ by omega]]

/-- The `N`-th Picard iterate equals the partial-sum matrix applied to `U₀` (`eq:U_sol`). -/
theorem picardAntidiagHom_eq_homPartialMatrix {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) (N : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    picardAntidiagHom f U₀ N x = homPartialMatrix f N x *ᵥ U₀ := by
  have hx₀ : 0 ≤ x₀ := hx.1.trans hx.2
  have hcf := continuous_conj.comp_continuousOn hf
  induction N generalizing x with
  | zero =>
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp [homPartialMatrix_mulVec_0, homPartialMatrix_mulVec_1]
  | succ N ih =>
    have hint : IntervalIntegrable
        (fun τ ↦ antidiagMatrix f τ *ᵥ picardAntidiagHom f U₀ N τ) volume 0 x :=
      intervalIntegrable_Icc hx₀
        (continuousOn_antidiagMatrix_mulVec hf (continuousOn_picardAntidiagHom hx₀ hf U₀ N)) hx
    have hproj (i : Fin 2) :
        (∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagHom f U₀ N τ) i =
          ∫ τ in (0 : ℝ)..x, (antidiagMatrix f τ *ᵥ picardAntidiagHom f U₀ N τ) i :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℂ)
        i).intervalIntegral_comp_comm hint).symm
    ext i; rw [picardAntidiagHom_succ, Pi.add_apply, hproj i]
    rcases fin2_eq i with rfl | rfl
    · rw [homPartialMatrix_mulVec_0, ← picardAntidiagHom_step_sum hx₀ hf N (U₀ 0) (U₀ 1) hx]
      congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [antidiagMatrix_mulVec_0, ih ((uIcc_subset_Icc ⟨le_rfl, hx₀⟩ hx) hτ),
          homPartialMatrix_mulVec_1]
    · rw [homPartialMatrix_mulVec_1]; conv_rhs => rw [add_comm]
      rw [← picardAntidiagHom_step_sum hx₀ hcf N (U₀ 1) (U₀ 0) hx]
      congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [antidiagMatrix_mulVec_1, ih ((uIcc_subset_Icc ⟨le_rfl, hx₀⟩ hx) hτ),
          homPartialMatrix_mulVec_0, conj_comp_conj, add_comm]; rfl

/-- Convergence of the Picard iterates `picardAntidiagHom f U₀ N x` to
`homFundamentalMatrix f x *ᵥ U₀` (`eq:U_sol`). -/
theorem tendsto_picardAntidiagHom {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    Filter.Tendsto (fun N ↦ picardAntidiagHom f U₀ N x) Filter.atTop
      (𝓝 (homFundamentalMatrix f x *ᵥ U₀)) := by
  have hcf := continuous_conj.comp_continuousOn hf
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ N / 2 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ (N + 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  rw [show (fun N ↦ picardAntidiagHom f U₀ N x) = (fun N ↦ homPartialMatrix f N x *ᵥ U₀) from
    funext fun N ↦ picardAntidiagHom_eq_homPartialMatrix hf U₀ N hx, tendsto_pi_nhds]
  intro i; rcases fin2_eq i with rfl | rfl
  · simp only [homPartialMatrix_mulVec_0, homFundamentalMatrix_mulVec_0, Cf_def, Sf_def]
    exact (((summable_iterConjIntegral_even hf continuousOn_const hx).hasSum.tendsto_sum_nat.comp
      ht1).mul_const (U₀ 0)).add (((summable_iterConjIntegral_odd hf continuousOn_const
      hx).hasSum.tendsto_sum_nat.comp ht2).mul_const (U₀ 1))
  · simp only [homPartialMatrix_mulVec_1, homFundamentalMatrix_mulVec_1, Cf_def, Sf_def]
    exact (((summable_iterConjIntegral_odd hcf continuousOn_const hx).hasSum.tendsto_sum_nat.comp
      ht2).mul_const (U₀ 0)).add (((summable_iterConjIntegral_even hcf continuousOn_const
      hx).hasSum.tendsto_sum_nat.comp ht1).mul_const (U₀ 1))

/-! ### Intertwining ODEs, uniqueness, and decoupling to scalar antilinear ODEs -/

/-- Intertwining derivative `C_f'(x) = f(x) * conj (S_f x)` on `(0, x₀)` (`eq:Sf_Cf_coupl`). -/
theorem hasDerivAt_Cf {x₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) : HasDerivAt (Cf f) (f x * starRingEnd ℂ (Sf f x)) x := by
  have h := hasDerivAt_tsum_iterConjIntegral_even hf
    (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℂ)) (Icc 0 x₀)) hx (hasDerivAt_const x 1)
  rw [show Cf f = _ from funext (Cf_def f), Sf_conj, Sf_def]; simpa only [zero_add] using h
/-- Intertwining derivative `S_f'(x) = f(x) * conj (C_f x)` on `(0, x₀)` (`eq:Sf_Cf_coupl`). -/
theorem hasDerivAt_Sf {x₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) : HasDerivAt (Sf f) (f x * starRingEnd ℂ (Cf f x)) x := by
  have h := hasDerivAt_tsum_iterConjIntegral_odd hf
    (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℂ)) (Icc 0 x₀)) hx
  rw [show Sf f = _ from funext (Sf_def f), Cf_conj, Cf_def]; exact h

/-- Continuity of `t ↦ homFundamentalMatrix f t *ᵥ U₀` on `[0, x₀]`. -/
theorem continuousOn_homFundamentalMatrix_mulVec {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) :
    ContinuousOn (fun t ↦ homFundamentalMatrix f t *ᵥ U₀) (Icc 0 x₀) := by
  have hcf := continuous_conj.comp_continuousOn hf
  rw [continuousOn_pi, Fin.forall_fin_two]
  exact ⟨by simp only [homFundamentalMatrix_mulVec_0]
            exact ((continuousOn_Cf hf).mul_const _).add ((continuousOn_Sf hf).mul_const _),
    by simp only [homFundamentalMatrix_mulVec_1]
       exact ((continuousOn_Sf hcf).mul_const _).add ((continuousOn_Cf hcf).mul_const _)⟩

/-- `t ↦ homFundamentalMatrix f t *ᵥ U₀` solves `eq:U_gen_antidiag` on `(0, x₀)`. -/
theorem hasDerivAt_homFundamentalMatrix_mulVec {x₀ : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (fun t ↦ homFundamentalMatrix f t *ᵥ U₀)
      (antidiagMatrix f x *ᵥ (homFundamentalMatrix f x *ᵥ U₀)) x := by
  have hcf := continuous_conj.comp_continuousOn hf
  rw [hasDerivAt_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · refine ((((hasDerivAt_Cf hf hx).mul_const (U₀ 0)).add
      ((hasDerivAt_Sf hf hx).mul_const (U₀ 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    simp only [antidiagMatrix_mulVec_0, homFundamentalMatrix_mulVec_1, Sf_conj, Cf_conj]; ring
  · refine ((((hasDerivAt_Sf hcf hx).mul_const (U₀ 0)).add
      ((hasDerivAt_Cf hcf hx).mul_const (U₀ 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    simp only [antidiagMatrix_mulVec_1, homFundamentalMatrix_mulVec_0, Sf_conj, Cf_conj,
      conj_comp_conj, Function.comp_apply]; ring

/-- Integral form `U(x) = U₀ + ∫₀ˣ A(τ) U(τ) dτ` for `homFundamentalMatrix` (`eq:U_int_form`). -/
theorem homFundamentalMatrix_mulVec_eq_add_integral {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    homFundamentalMatrix f x *ᵥ U₀ =
      U₀ + ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ (homFundamentalMatrix f τ *ᵥ U₀) := by
  have hU := continuousOn_homFundamentalMatrix_mulVec hf U₀
  simpa using integral_eq_sub_of_continuousOn_hasDerivAt_Ioo hx₀ hU
    (continuousOn_antidiagMatrix_mulVec hf hU)
    (fun t ht ↦ hasDerivAt_homFundamentalMatrix_mulVec hf U₀ ht) hx

/-- Any solution of `U'(x) = antidiagMatrix f x *ᵥ U x` on `(0, x₀)` equals
`homFundamentalMatrix f x *ᵥ U 0` on `[0, x₀]` (`eq:U_sol`). -/
theorem eqOn_homFundamentalMatrix_of_antidiag_hom {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) {U : ℝ → Fin 2 → ℂ} (hUc : ContinuousOn U (Icc 0 x₀))
    (hUd : ∀ x ∈ Ioo 0 x₀, HasDerivAt U (antidiagMatrix f x *ᵥ U x) x) :
    EqOn U (fun x ↦ homFundamentalMatrix f x *ᵥ U 0) (Icc 0 x₀) :=
  antidiag_hom_solution_unique hx₀ hf hUc (continuousOn_homFundamentalMatrix_mulVec hf (U 0))
    hUd (fun x hx ↦ hasDerivAt_homFundamentalMatrix_mulVec hf (U 0) hx) (by simp)

/-- Decoupled antilinear variable `Z_+(x) := C_f(x) + S_f(x)` (`sec:transform`, line 285). -/
noncomputable def ZPlusHom (f : ℝ → ℂ) (x : ℝ) : ℂ := Cf f x + Sf f x
/-- Definitional equation for `ZPlusHom`. -/
theorem ZPlusHom_def (f : ℝ → ℂ) (x : ℝ) : ZPlusHom f x = Cf f x + Sf f x := by rfl
/-- Decoupled antilinear variable `Z_-(x) := C_f(x) - S_f(x)` (`sec:transform`, line 285). -/
noncomputable def ZMinusHom (f : ℝ → ℂ) (x : ℝ) : ℂ := Cf f x - Sf f x
/-- Definitional equation for `ZMinusHom`. -/
theorem ZMinusHom_def (f : ℝ → ℂ) (x : ℝ) : ZMinusHom f x = Cf f x - Sf f x := by rfl
/-- Initial value `ZPlusHom f 0 = 1` (`eq:Z_pl_ODE`). -/
@[simp] theorem ZPlusHom_at_zero (f : ℝ → ℂ) : ZPlusHom f 0 = 1 := by simp [ZPlusHom_def]
/-- Initial value `ZMinusHom f 0 = 1` (`eq:Z_min_ODE`). -/
@[simp] theorem ZMinusHom_at_zero (f : ℝ → ℂ) : ZMinusHom f 0 = 1 := by simp [ZMinusHom_def]

/-- `ZPlusHom f` solves `Z_+' = f * conj Z_+` on `(0, x₀)` (`eq:Z_pl_ODE`). -/
theorem hasDerivAt_ZPlusHom {x₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (ZPlusHom f) (f x * starRingEnd ℂ (ZPlusHom f x)) x := by
  refine (((hasDerivAt_Cf hf hx).add (hasDerivAt_Sf hf hx)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [ZPlusHom_def, map_add, mul_add]; ring
/-- `ZMinusHom f` solves `Z_-' = -f * conj Z_-` on `(0, x₀)` (`eq:Z_min_ODE`). -/
theorem hasDerivAt_ZMinusHom {x₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (ZMinusHom f) (-f x * starRingEnd ℂ (ZMinusHom f x)) x := by
  refine (((hasDerivAt_Cf hf hx).sub (hasDerivAt_Sf hf hx)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [ZMinusHom_def, map_sub, mul_sub]; ring

private theorem eqOn_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f zp zm : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hzpc : ContinuousOn zp (Icc 0 x₀))
    (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x)) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x)) x)
    (hzp0 : zp 0 = 1) (hzm0 : zm 0 = 1) :
    EqOn zp (ZPlusHom f) (Icc 0 x₀) ∧ EqOn zm (ZMinusHom f) (Icc 0 x₀) :=
  ⟨antilinear_hom_solution_unique hx₀ 1 hf hzpc ((continuousOn_Cf hf).add (continuousOn_Sf hf))
    (fun x hx ↦ by simpa using hzpd x hx) (fun x hx ↦ by simpa using hasDerivAt_ZPlusHom hf hx)
    (by simp [hzp0]),
   antilinear_hom_solution_unique hx₀ (-1) hf hzmc ((continuousOn_Cf hf).sub (continuousOn_Sf hf))
    (fun x hx ↦ by simpa using hzmd x hx) (fun x hx ↦ by simpa using hasDerivAt_ZMinusHom hf hx)
    (by simp [hzm0])⟩

/-- Recover `Cf f` from solutions `z₊, z₋` of `eq:Z_pl_ODE`--`eq:Z_min_ODE`. -/
theorem Cf_eq_of_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f zp zm : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hzpc : ContinuousOn zp (Icc 0 x₀))
    (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x)) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x)) x)
    (hzp0 : zp 0 = 1) (hzm0 : zm 0 = 1) :
    EqOn (Cf f) (fun x ↦ (zp x + zm x) / 2) (Icc 0 x₀) := by
  obtain ⟨hp, hm⟩ := eqOn_ZPlus_ZMinus hx₀ hf hzpc hzmc hzpd hzmd hzp0 hzm0
  intro x hx; dsimp only; rw [hp hx, hm hx, ZPlusHom_def, ZMinusHom_def]; ring

/-- Recover `Sf f` from solutions `z₊, z₋` of `eq:Z_pl_ODE`--`eq:Z_min_ODE`. -/
theorem Sf_eq_of_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f zp zm : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hzpc : ContinuousOn zp (Icc 0 x₀))
    (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x)) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x)) x)
    (hzp0 : zp 0 = 1) (hzm0 : zm 0 = 1) :
    EqOn (Sf f) (fun x ↦ (zp x - zm x) / 2) (Icc 0 x₀) := by
  obtain ⟨hp, hm⟩ := eqOn_ZPlus_ZMinus hx₀ hf hzpc hzmc hzpd hzmd hzp0 hzm0
  intro x hx; dsimp only; rw [hp hx, hm hx, ZPlusHom_def, ZMinusHom_def]; ring

/-- Converse reconstruction (lines 294--300): from any solutions `z₊, z₋` of
`eq:Z_pl_ODE`--`eq:Z_min_ODE`, recover `Cf f`, `Sf f`, and the unique solution of
`eq:U_gen_antidiag` with `U(0) = U₀`. -/
theorem hom_antidiag_from_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f zp zm : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hzpc : ContinuousOn zp (Icc 0 x₀))
    (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x)) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x)) x)
    (hzp0 : zp 0 = 1) (hzm0 : zm 0 = 1) (U₀ : Fin 2 → ℂ) :
    (∀ x ∈ Icc 0 x₀, Cf f x = (zp x + zm x) / 2) ∧
    (∀ x ∈ Icc 0 x₀, Sf f x = (zp x - zm x) / 2) ∧
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (zp x + zm x) / 2 | 0, 1 => (zp x - zm x) / 2
      | 1, 0 => starRingEnd ℂ ((zp x - zm x) / 2) | 1, 1 => starRingEnd ℂ ((zp x + zm x) / 2)
    ContinuousOn (fun x ↦ M x *ᵥ U₀) (Icc 0 x₀) ∧ M 0 *ᵥ U₀ = U₀ ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ M t *ᵥ U₀) (antidiagMatrix f x *ᵥ (M x *ᵥ U₀)) x) ∧
    (∀ U : ℝ → Fin 2 → ℂ, ContinuousOn U (Icc 0 x₀) →
      (∀ x ∈ Ioo 0 x₀, HasDerivAt U (antidiagMatrix f x *ᵥ U x) x) →
      U 0 = U₀ → EqOn U (fun x ↦ M x *ᵥ U₀) (Icc 0 x₀)) := by
  have hCf := Cf_eq_of_ZPlus_ZMinus hx₀ hf hzpc hzmc hzpd hzmd hzp0 hzm0
  have hSf := Sf_eq_of_ZPlus_ZMinus hx₀ hf hzpc hzmc hzpd hzmd hzp0 hzm0
  refine ⟨hCf, hSf, ?_⟩
  intro M
  have hM_eq : ∀ x ∈ Icc 0 x₀, M x *ᵥ U₀ = homFundamentalMatrix f x *ᵥ U₀ := fun x hx ↦ by
    dsimp only [M]; rw [homFundamentalMatrix_eq_conj, hCf hx, hSf hx]
  refine ⟨(continuousOn_homFundamentalMatrix_mulVec hf U₀).congr hM_eq,
    by rw [hM_eq 0 ⟨le_rfl, hx₀.le⟩, homFundamentalMatrix_zero, one_mulVec],
    fun x hx ↦ ((hasDerivAt_homFundamentalMatrix_mulVec hf U₀ hx).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
        hM_eq _ (Ioo_subset_Icc_self ht))).congr_deriv (by rw [hM_eq x (Ioo_subset_Icc_self hx)]),
    fun U hUc hUd hU0 x hx ↦ ?_⟩
  have hUeq := eqOn_homFundamentalMatrix_of_antidiag_hom hx₀ hf hUc hUd hx
  rw [hU0] at hUeq; exact hUeq.trans (hM_eq x hx).symm

end Papers.arxiv_2203_07277
