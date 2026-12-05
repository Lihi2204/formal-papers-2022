module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Bo Li, Kun Xu, Ze-Chun Hu, "A study on
   the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture",
   arXiv:2210.16515, https://arxiv.org/abs/2210.16515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16515.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Endpoint Sequences for the Pascal Distribution with `r = 2` and `r = 3` (`arXiv:2210.16515`)

Formalization of Subsections 4.1 (`r = 2`) and 4.2 (`r = 3`) of Li, Xu, and Hu, *A study on the
Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture*
(`arXiv:2210.16515`), proving under standard Lean axioms that the endpoint sequence `a_r(n)` attains
its minimum over `n ≥ r` at `n = r` for `r = 2` (`min_{n ≥ 2} a_2(n) = a_2(2) = 4 / 9`) and for
`r = 3` (`min_{n ≥ 3} a_3(n) = a_3(3) = 27 / 64`).

## Main declarations

- `Papers.«arxiv-2210.16515».pascalEndpointSeq_two_two` and
  `Papers.«arxiv-2210.16515».pascalEndpointSeq_two_eq_of_three_le`:
  closed-form evaluation of `a_2(n)` for `n = 2` and `n ≥ 3` (`\label{r=2-a}`).
- `Papers.«arxiv-2210.16515».pascalBTwo`, `Papers.«arxiv-2210.16515».pascalGTwo`,
  `Papers.«arxiv-2210.16515».pascalHTwo`, `Papers.«arxiv-2210.16515».hasDerivAt_pascalGTwo`,
  `Papers.«arxiv-2210.16515».hasDerivAt_pascalHTwo`,
  `Papers.«arxiv-2210.16515».strictAntiOn_pascalGTwo`,
  `Papers.«arxiv-2210.16515».pascalBTwo_le_three`, and `Papers.«arxiv-2210.16515».proposition_4_1`:
  derivative and monotonicity analysis proving Proposition 4.1 (`\label{pro-4.1}`,
  `\label{pro-4.1-a}`).
- `Papers.«arxiv-2210.16515».pascalEndpointSeq_three_three` and
  `Papers.«arxiv-2210.16515».pascalEndpointSeq_three_eq_of_four_le`:
  closed-form evaluation of `a_3(n)` for `n = 3` and `n ≥ 4` (`\label{r=3-a}`).
- `Papers.«arxiv-2210.16515».pascalBThree`, `Papers.«arxiv-2210.16515».pascalGThree`,
  `Papers.«arxiv-2210.16515».pascalHThree`, `Papers.«arxiv-2210.16515».hasDerivAt_pascalGThree`,
  `Papers.«arxiv-2210.16515».hasDerivAt_pascalHThree`,
  `Papers.«arxiv-2210.16515».strictAntiOn_pascalGThree`,
  `Papers.«arxiv-2210.16515».pascalBThree_le_four`, and
  `Papers.«arxiv-2210.16515».proposition_4_2`:
  derivative and monotonicity analysis proving Proposition 4.2 (`\label{pro-4.2}`,
  `\label{pro-4.2-a}`).

## Source correspondence

- `main.tex:300-358` (`\label{r=2-a}`..`\label{r=2-e}`, `\label{pro-4.1}`, `\label{pro-4.1-a}`)
- `main.tex:360-433` (`\label{r=3-a}`..`\label{r=3-f}`, `\label{pro-4.2}`, `\label{pro-4.2-a}`)

## Formalization notes

- On `main.tex:391`, the value `a_3(4)` is written as `1 - 328 / 390625` (from `625^2` instead of
  `50 * 25 = 1250`), whereas the exact value is `a_3(4) = 1 - 328 / 625 = 297 / 625 > 27 / 64`
  (recorded in `pascalEndpointSeq_three_four_eq` and `pascalEndpointSeq_three_four_ne_source_typo`).
-/

public section

namespace Papers.arxiv_2210_16515

open Filter Set Topology

/-! ### Shared Algebraic & Calculus Helpers -/

private lemma sum_range_linear_geom (q : ℝ) (m : ℕ) :
    (1 - q) ^ 2 * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * q ^ j =
      1 - (1 + (m : ℝ) * (1 - q)) * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_quad_geom (q : ℝ) (m : ℕ) :
    (1 - q) ^ 3 * ∑ j ∈ Finset.range m, (((j + 2).choose 2 : ℕ) : ℝ) * q ^ j =
      1 - (1 + (m : ℝ) * (1 - q) + ((m : ℝ) * ((m : ℝ) + 1) / 2) * (1 - q) ^ 2) * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hchoose : (((m + 2).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
      rw [Nat.choose_two_right]
      have hsub : m + 2 - 1 = m + 1 := by omega
      have hdvd : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      rw [hsub, Nat.cast_div hdvd (by norm_num)]
      push_cast
      ring
    rw [hchoose]
    push_cast
    ring

private lemma hasDerivAt_mul_rpow {u v w : ℝ → ℝ} {u' v' w' x : ℝ}
    (hu : ∀ᶠ y in 𝓝 x, 0 < u y) (hv : ∀ᶠ y in 𝓝 x, 0 < v y)
    (du : HasDerivAt u u' x) (dv : HasDerivAt v v' x) (dw : HasDerivAt w w' x) :
    HasDerivAt (fun y ↦ u y * (v y) ^ (w y))
      ((u x * (v x) ^ (w x)) *
        (u' / u x + (w' * Real.log (v x) + w x * (v' / v x)))) x := by
  have hux : 0 < u x := hu.self_of_nhds
  have hvx : 0 < v x := hv.self_of_nhds
  have heq : (fun y ↦ u y * (v y) ^ (w y)) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (Real.log (u y) + w y * Real.log (v y)) := by
    filter_upwards [hu, hv] with y huy hvy
    rw [Real.exp_add, Real.exp_log huy, Real.rpow_def_of_pos hvy, mul_comm (w y)]
  have hderiv : HasDerivAt (fun y ↦ Real.exp (Real.log (u y) + w y * Real.log (v y)))
      (Real.exp (Real.log (u x) + w x * Real.log (v x)) *
        (u' / u x + (w' * Real.log (v x) + w x * (v' / v x)))) x :=
    ((du.log hux.ne').add (dw.mul (dv.log hvx.ne'))).exp
  rw [Real.exp_add, Real.exp_log hux, mul_comm (w x), ← Real.rpow_def_of_pos hvx] at hderiv
  exact hderiv.congr_of_eventuallyEq heq

private lemma tendsto_const_div_linear_atTop {a b c : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ a / (b * x + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_id.const_mul_atTop hb).atTop_add tendsto_const_nhds)

private lemma neg_of_strictMonoOn_Ici_tendsto_zero {f : ℝ → ℝ} {a x : ℝ}
    (hmono : StrictMonoOn f (Ici a)) (htend : Tendsto f atTop (𝓝 0)) (hx : a ≤ x) :
    f x < 0 := by
  have hx1 : a ≤ x + 1 := by linarith
  have hlt : f x < f (x + 1) := hmono hx hx1 (by linarith)
  have hle : f (x + 1) ≤ 0 := by
    by_contra! hpos
    have hev : ∀ᶠ z in atTop, f (x + 1) ≤ f z := by
      filter_upwards [eventually_ge_atTop (x + 1)] with z hz
      exact hmono.monotoneOn hx1 (by linarith : a ≤ z) hz
    have hlt1 : ∀ᶠ z in atTop, f (x + 1) / 2 < f z := by
      filter_upwards [hev] with z hz
      linarith
    have hlt2 : ∀ᶠ z in atTop, f z < f (x + 1) / 2 :=
      htend (Iio_mem_nhds (by linarith))
    rcases (hlt1.and hlt2).exists with ⟨z, hz1, hz2⟩
    linarith
  linarith

private lemma hasDerivAt_sub_div_add_one (c : ℝ) {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y - c) / (y + 1))
      ((1 * (x + 1) - (x - c) * 1) / (x + 1) ^ 2) x :=
  ((hasDerivAt_id x).sub_const c).div ((hasDerivAt_id x).add_const 1) hx

private lemma tendsto_one_div_add_one_atTop :
    Tendsto (fun x : ℝ ↦ 1 / (x + 1)) atTop (𝓝 0) := by
  simpa using tendsto_const_div_linear_atTop (a := 1) (b := 1) (c := 1) (by norm_num)

private lemma sum_Icc_shift_eq_range {r n : ℕ} (hr : r ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc r n, f (k - r) = ∑ j ∈ Finset.range (n - r + 1), f j := by
  have hIcc : Finset.Icc r n = Finset.image (· + r) (Finset.range (n - r + 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨k - r, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
  rw [hIcc, Finset.sum_image (add_left_injective r).injOn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma tendsto_log_sub_div_add_one_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.log ((x - c) / (x + 1))) atTop (𝓝 0) := by
  have hratio : Tendsto (fun x : ℝ ↦ (x - c) / (x + 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - (c + 1) / (x + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (by simpa using tendsto_const_div_linear_atTop (a := c + 1) (b := 1) (c := 1) (by norm_num))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  simpa [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hratio

/-! ### Subsection 4.1: Case `r = 2` -/

/-- Closed-form evaluation `a_2(2) = 4 / 9` (`main.tex:307`, `\label{r=2-a}`). -/
theorem pascalEndpointSeq_two_two : pascalEndpointSeq 2 2 = 4 / 9 := by
  simp [pascalEndpointSeq_apply]
  norm_num

/-- Closed-form formula for `a_2(n)` when `n ≥ 3` (`main.tex:308`, `\label{r=2-a}`):
`a_2(n) = 1 - ((3 n - 1) / (n + 1)) ((n - 1) / (n + 1))^{n - 1}`. -/
theorem pascalEndpointSeq_two_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    pascalEndpointSeq 2 n =
      1 - ((3 * (n : ℝ) - 1) / ((n : ℝ) + 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (n - 1) := by
  rw [pascalEndpointSeq_apply]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  set q : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  have h1q : 1 - (2 : ℝ) / ((n : ℝ) + 1) = q := by dsimp [q]; field_simp; ring
  have h2n : (2 : ℝ) / ((n : ℝ) + 1) = 1 - q := by dsimp [q]; field_simp; ring
  have hsum :
      ∑ k ∈ Finset.Icc 2 n, ((k - 1).choose 1 : ℝ) * (1 - (2 : ℝ) / ((n : ℝ) + 1)) ^ (k - 2) =
        ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℕ) : ℝ) * q ^ j := by
    have hshift := sum_Icc_shift_eq_range (r := 2) (by omega : 2 ≤ n)
      (fun j ↦ ((j + 1).choose 1 : ℝ) * (1 - (2 : ℝ) / ((n : ℝ) + 1)) ^ j)
    have hidx : n - 2 + 1 = n - 1 := by omega
    rw [hidx] at hshift
    convert hshift using 2
    · rename_i k hk; have hsub : k - 2 + 1 = k - 1 := by
        simp only [Finset.mem_Icc] at hk; omega
      rw [hsub]
    · simp [h1q]
  rw [Nat.cast_ofNat, hsum, h2n, sum_range_linear_geom]
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hm]
  dsimp [q]
  field_simp
  ring

/-- Auxiliary sequence `b_2(n) := ((3 n - 1) / (n + 1)) ((n - 1) / (n + 1))^{n - 1}` for `n ≥ 3`
(`main.tex:321`, `\label{r=2-b}`). -/
noncomputable def pascalBTwo (n : ℕ) : ℝ :=
  ((3 * (n : ℝ) - 1) / ((n : ℝ) + 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (n - 1)

lemma pascalBTwo_def (n : ℕ) :
    pascalBTwo n =
      ((3 * (n : ℝ) - 1) / ((n : ℝ) + 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (n - 1) := by
  rfl

@[simp]
lemma pascalBTwo_apply (n : ℕ) :
    pascalBTwo n =
      ((3 * (n : ℝ) - 1) / ((n : ℝ) + 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (n - 1) := by
  rfl

/-- Evaluation `b_2(3) = 1 / 2` (`main.tex:351`). -/
theorem pascalBTwo_three : pascalBTwo 3 = 1 / 2 := by
  simp [pascalBTwo_apply]
  norm_num

/-- Continuous extension `g_2(x) := ((3 x - 1) / (x + 1)) ((x - 1) / (x + 1))^{x - 1}`
(`main.tex:325`, `\label{r=2-c}`). -/
noncomputable def pascalGTwo (x : ℝ) : ℝ :=
  ((3 * x - 1) / (x + 1)) * Real.rpow ((x - 1) / (x + 1)) (x - 1)

lemma pascalGTwo_def (x : ℝ) :
    pascalGTwo x = ((3 * x - 1) / (x + 1)) * Real.rpow ((x - 1) / (x + 1)) (x - 1) := by
  rfl

@[simp]
lemma pascalGTwo_apply (x : ℝ) :
    pascalGTwo x = ((3 * x - 1) / (x + 1)) * Real.rpow ((x - 1) / (x + 1)) (x - 1) := by
  rfl

private lemma pascalGTwo_natCast {n : ℕ} (hn : 1 ≤ n) : pascalGTwo (n : ℝ) = pascalBTwo n := by
  simp only [pascalGTwo_apply, pascalBTwo_apply]
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    rfl
  change ((3 * (n : ℝ) - 1) / ((n : ℝ) + 1)) *
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((n : ℝ) - 1) = _
  rw [← hm, ← Real.rpow_natCast]

/-- Logarithmic-derivative factor `h_2(x) := 3 / (3 x - 1) + 1 / (x + 1) + ln ((x - 1) / (x + 1))`
(`main.tex:334`, `\label{r=2-e}`). -/
noncomputable def pascalHTwo (x : ℝ) : ℝ :=
  3 / (3 * x - 1) + 1 / (x + 1) + Real.log ((x - 1) / (x + 1))

lemma pascalHTwo_def (x : ℝ) :
    pascalHTwo x = 3 / (3 * x - 1) + 1 / (x + 1) + Real.log ((x - 1) / (x + 1)) := by
  rfl

@[simp]
lemma pascalHTwo_apply (x : ℝ) :
    pascalHTwo x = 3 / (3 * x - 1) + 1 / (x + 1) + Real.log ((x - 1) / (x + 1)) := by
  rfl

/-- Derivative formula for `g_2(x)` (`main.tex:329`, `\label{r=2-d}`). -/
theorem hasDerivAt_pascalGTwo {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt pascalGTwo
      (((3 * x - 1) / (x + 1)) * Real.rpow ((x - 1) / (x + 1)) (x - 1) *
        (3 / (3 * x - 1) + 1 / (x + 1) + Real.log ((x - 1) / (x + 1)))) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hxm1 : x - 1 ≠ 0 := by linarith
  have h3x : 3 * x - 1 ≠ 0 := by linarith
  have hu : ∀ᶠ y in 𝓝 x, 0 < (3 * y - 1) / (y + 1) := by
    filter_upwards [eventually_gt_nhds (by linarith : (2 : ℝ) < x)] with y hy
    have : 0 < 3 * y - 1 := by linarith
    have : 0 < y + 1 := by linarith
    positivity
  have hv : ∀ᶠ y in 𝓝 x, 0 < (y - 1) / (y + 1) := by
    filter_upwards [eventually_gt_nhds (by linarith : (2 : ℝ) < x)] with y hy
    have : 0 < y - 1 := by linarith
    have : 0 < y + 1 := by linarith
    positivity
  have du : HasDerivAt (fun y : ℝ ↦ (3 * y - 1) / (y + 1))
      ((3 * 1 * (x + 1) - (3 * x - 1) * 1) / (x + 1) ^ 2) x :=
    (((hasDerivAt_id x).const_mul 3).sub_const 1).div ((hasDerivAt_id x).add_const 1) hx1
  have dv := hasDerivAt_sub_div_add_one 1 hx1
  have dw : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  refine (hasDerivAt_mul_rpow hu hv du dv dw).congr_deriv ?_
  congr 1
  field_simp
  ring

/-- Derivative formula for `h_2(x)` (`main.tex:338`). -/
theorem hasDerivAt_pascalHTwo {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt pascalHTwo
      (4 * (3 * x ^ 2 - 2 * x + 3) / ((x + 1) ^ 2 * (x - 1) * (3 * x - 1) ^ 2)) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hxm1 : x - 1 ≠ 0 := by linarith
  have h3x : 3 * x - 1 ≠ 0 := by linarith
  have hv0 : (x - 1) / (x + 1) ≠ 0 := div_ne_zero hxm1 hx1
  have d1 : HasDerivAt (fun y : ℝ ↦ 3 / (3 * y - 1))
      ((0 * (3 * x - 1) - 3 * (3 * 1)) / (3 * x - 1) ^ 2) x :=
    (hasDerivAt_const x (3 : ℝ)).div (((hasDerivAt_id x).const_mul 3).sub_const 1) h3x
  have d2 : HasDerivAt (fun y : ℝ ↦ 1 / (y + 1))
      ((0 * (x + 1) - 1 * 1) / (x + 1) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).add_const 1) hx1
  have d3 := (hasDerivAt_sub_div_add_one 1 hx1).log hv0
  refine ((d1.add d2).add d3).congr_deriv ?_
  field_simp
  ring

/-- `h_2` is strictly increasing on `[3, ∞)` (`main.tex:344`). -/
theorem strictMonoOn_pascalHTwo : StrictMonoOn pascalHTwo (Ici (3 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3) ?_ ?_
  · intro x hx
    exact (hasDerivAt_pascalHTwo hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : 3 ≤ x := le_of_lt hx
    rw [(hasDerivAt_pascalHTwo hx3).deriv]
    have hnum : 0 < 4 * (3 * x ^ 2 - 2 * x + 3) := by nlinarith
    have h1 : 0 < x + 1 := by linarith
    have h2 : 0 < x - 1 := by linarith
    have h3 : 0 < 3 * x - 1 := by linarith
    have hden : 0 < (x + 1) ^ 2 * (x - 1) * (3 * x - 1) ^ 2 := by positivity
    exact div_pos hnum hden

/-- `lim_{x → ∞} h_2(x) = 0` (`main.tex:346-348`). -/
theorem tendsto_pascalHTwo_atTop : Tendsto pascalHTwo atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 3 / (3 * x - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using tendsto_const_div_linear_atTop (a := 3) (c := -1) (by norm_num)
  have hsum := (h1.add tendsto_one_div_add_one_atTop).add (tendsto_log_sub_div_add_one_atTop 1)
  norm_num at hsum
  simp only [← one_div] at hsum
  exact hsum

/-- `h_2(x) < 0` for all `x ≥ 3` (`main.tex:349`). -/
theorem pascalHTwo_neg {x : ℝ} (hx : 3 ≤ x) : pascalHTwo x < 0 :=
  neg_of_strictMonoOn_Ici_tendsto_zero strictMonoOn_pascalHTwo tendsto_pascalHTwo_atTop hx

/-- `g_2` is strictly decreasing on `[3, ∞)` (`main.tex:349`). -/
theorem strictAntiOn_pascalGTwo : StrictAntiOn pascalGTwo (Ici (3 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 3) ?_ ?_
  · intro x hx
    exact (hasDerivAt_pascalGTwo hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : 3 ≤ x := le_of_lt hx
    rw [(hasDerivAt_pascalGTwo hx3).deriv]
    have h3x : 0 < 3 * x - 1 := by linarith
    have hxm1 : 0 < x - 1 := by linarith
    have hx1 : 0 < x + 1 := by linarith
    have hg : 0 < ((3 * x - 1) / (x + 1)) * Real.rpow ((x - 1) / (x + 1)) (x - 1) :=
      mul_pos (div_pos h3x hx1) (Real.rpow_pos_of_pos (div_pos hxm1 hx1) _)
    exact mul_neg_of_pos_of_neg hg (pascalHTwo_neg hx3)

/-- `b_2(n) ≤ b_2(3) = 1 / 2` for all `n ≥ 3` (`main.tex:351`). -/
theorem pascalBTwo_le_three {n : ℕ} (hn : 3 ≤ n) : pascalBTwo n ≤ pascalBTwo 3 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_rfl
  · have h3 : ((3 : ℕ) : ℝ) ∈ Ici (3 : ℝ) := by norm_num
    have hn' : (n : ℝ) ∈ Ici (3 : ℝ) := Nat.cast_le.mpr hn
    have hanti := strictAntiOn_pascalGTwo h3 hn' (Nat.cast_lt.mpr hlt)
    rw [pascalGTwo_natCast (by omega), pascalGTwo_natCast (by omega)] at hanti
    exact le_of_lt hanti

/-- Proposition 4.1 (`main.tex:314-318`, `\label{pro-4.1}`, `\label{pro-4.1-a}`):
`a_2(2) = 4 / 9` and `a_2(2) ≤ a_2(n)` for all `n ≥ 2`. -/
theorem proposition_4_1 :
    pascalEndpointSeq 2 2 = 4 / 9 ∧ ∀ n ≥ 2, pascalEndpointSeq 2 2 ≤ pascalEndpointSeq 2 n := by
  refine ⟨pascalEndpointSeq_two_two, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_rfl
  · rw [pascalEndpointSeq_two_two, pascalEndpointSeq_two_eq_of_three_le (by omega)]
    have hb : pascalBTwo n ≤ 1 / 2 := pascalBTwo_three ▸ pascalBTwo_le_three (by omega)
    rw [pascalBTwo_apply] at hb
    linarith

/-! ### Subsection 4.2: Case `r = 3` -/

/-- Closed-form evaluation `a_3(3) = 27 / 64` (`main.tex:368`, `\label{r=3-a}`). -/
theorem pascalEndpointSeq_three_three : pascalEndpointSeq 3 3 = 27 / 64 := by
  simp [pascalEndpointSeq_apply]
  norm_num

/-- Closed-form formula for `a_3(n)` when `n ≥ 4` (`main.tex:369`, `\label{r=3-a}`):
`a_3(n) = 1 - ((17 n^2 - 29 n + 8) / (2 (n + 1)^2)) ((n - 2) / (n + 1))^{n - 2}`. -/
theorem pascalEndpointSeq_three_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    pascalEndpointSeq 3 n =
      1 - ((17 * (n : ℝ) ^ 2 - 29 * (n : ℝ) + 8) / (2 * ((n : ℝ) + 1) ^ 2)) *
        (((n : ℝ) - 2) / ((n : ℝ) + 1)) ^ (n - 2) := by
  rw [pascalEndpointSeq_apply]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  set q : ℝ := ((n : ℝ) - 2) / ((n : ℝ) + 1)
  have h1q : 1 - (3 : ℝ) / ((n : ℝ) + 1) = q := by dsimp [q]; field_simp; ring
  have h3n : (3 : ℝ) / ((n : ℝ) + 1) = 1 - q := by dsimp [q]; field_simp; ring
  have hsum :
      ∑ k ∈ Finset.Icc 3 n, ((k - 1).choose 2 : ℝ) * (1 - (3 : ℝ) / ((n : ℝ) + 1)) ^ (k - 3) =
        ∑ j ∈ Finset.range (n - 2), (((j + 2).choose 2 : ℕ) : ℝ) * q ^ j := by
    have hshift := sum_Icc_shift_eq_range (r := 3) (by omega : 3 ≤ n)
      (fun j ↦ ((j + 2).choose 2 : ℝ) * (1 - (3 : ℝ) / ((n : ℝ) + 1)) ^ j)
    have hidx : n - 3 + 1 = n - 2 := by omega
    rw [hidx] at hshift
    convert hshift using 2
    · rename_i k hk; have hsub : k - 3 + 2 = k - 1 := by
        simp only [Finset.mem_Icc] at hk; omega
      rw [hsub]
    · simp [h1q]
  rw [Nat.cast_ofNat, hsum, h3n, sum_range_quad_geom]
  have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hm]
  dsimp [q]
  field_simp
  ring

/-- Auxiliary sequence `b_3(n) := ((17 n^2 - 29 n + 8) / (2 (n + 1)^2)) ((n - 2) / (n + 1))^{n - 2}`
for `n ≥ 4` (`main.tex:382`, `\label{r=3-b}`). -/
noncomputable def pascalBThree (n : ℕ) : ℝ :=
  ((17 * (n : ℝ) ^ 2 - 29 * (n : ℝ) + 8) / (2 * ((n : ℝ) + 1) ^ 2)) *
    (((n : ℝ) - 2) / ((n : ℝ) + 1)) ^ (n - 2)

lemma pascalBThree_def (n : ℕ) :
    pascalBThree n =
      ((17 * (n : ℝ) ^ 2 - 29 * (n : ℝ) + 8) / (2 * ((n : ℝ) + 1) ^ 2)) *
        (((n : ℝ) - 2) / ((n : ℝ) + 1)) ^ (n - 2) := by
  rfl

@[simp]
lemma pascalBThree_apply (n : ℕ) :
    pascalBThree n =
      ((17 * (n : ℝ) ^ 2 - 29 * (n : ℝ) + 8) / (2 * ((n : ℝ) + 1) ^ 2)) *
        (((n : ℝ) - 2) / ((n : ℝ) + 1)) ^ (n - 2) := by
  rfl

/-- Exact evaluation `b_3(4) = 328 / 625`. -/
theorem pascalBThree_four : pascalBThree 4 = 328 / 625 := by
  simp [pascalBThree_apply]
  norm_num

/-- Continuous extension
`g_3(x) := ((17 x^2 - 29 x + 8) / (2 (x + 1)^2)) ((x - 2) / (x + 1))^{x - 2}`
(`main.tex:401`, `\label{r=3-d}`). -/
noncomputable def pascalGThree (x : ℝ) : ℝ :=
  ((17 * x ^ 2 - 29 * x + 8) / (2 * (x + 1) ^ 2)) * Real.rpow ((x - 2) / (x + 1)) (x - 2)

lemma pascalGThree_def (x : ℝ) :
    pascalGThree x =
      ((17 * x ^ 2 - 29 * x + 8) / (2 * (x + 1) ^ 2)) * Real.rpow ((x - 2) / (x + 1)) (x - 2) := by
  rfl

@[simp]
lemma pascalGThree_apply (x : ℝ) :
    pascalGThree x =
      ((17 * x ^ 2 - 29 * x + 8) / (2 * (x + 1) ^ 2)) * Real.rpow ((x - 2) / (x + 1)) (x - 2) := by
  rfl

private lemma pascalGThree_natCast {n : ℕ} (hn : 2 ≤ n) :
    pascalGThree (n : ℝ) = pascalBThree n := by
  simp only [pascalGThree_apply, pascalBThree_apply]
  have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    push_cast
    rfl
  rw [← hm]
  exact congrArg _ (Real.rpow_natCast _ (n - 2))

/-- Logarithmic-derivative factor
`h_3(x) := (34 x - 29) / (17 x^2 - 29 x + 8) + 1 / (x + 1) + ln ((x - 2) / (x + 1))`
(`main.tex:414`, `\label{r=3-f}`). -/
noncomputable def pascalHThree (x : ℝ) : ℝ :=
  (34 * x - 29) / (17 * x ^ 2 - 29 * x + 8) + 1 / (x + 1) + Real.log ((x - 2) / (x + 1))

lemma pascalHThree_def (x : ℝ) :
    pascalHThree x =
      (34 * x - 29) / (17 * x ^ 2 - 29 * x + 8) + 1 / (x + 1) + Real.log ((x - 2) / (x + 1)) := by
  rfl

@[simp]
lemma pascalHThree_apply (x : ℝ) :
    pascalHThree x =
      (34 * x - 29) / (17 * x ^ 2 - 29 * x + 8) + 1 / (x + 1) + Real.log ((x - 2) / (x + 1)) := by
  rfl

private lemma poly_three_num_pos {x : ℝ} (hx : 3 ≤ x) : 0 < 17 * x ^ 2 - 29 * x + 8 := by
  have h1 : 0 < x * (17 * x - 29) := by
    have : 0 < 17 * x - 29 := by linarith
    positivity
  linarith

/-- Derivative formula for `g_3(x)` (`main.tex:407-409`, `\label{r=3-e}`). -/
theorem hasDerivAt_pascalGThree {x : ℝ} (hx : 4 ≤ x) :
    HasDerivAt pascalGThree
      (((17 * x ^ 2 - 29 * x + 8) / (2 * (x + 1) ^ 2)) * Real.rpow ((x - 2) / (x + 1)) (x - 2) *
        ((34 * x - 29) / (17 * x ^ 2 - 29 * x + 8) + 1 / (x + 1) +
          Real.log ((x - 2) / (x + 1)))) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hxm2 : x - 2 ≠ 0 := by linarith
  have hpoly : 17 * x ^ 2 - 29 * x + 8 ≠ 0 := (poly_three_num_pos (by linarith)).ne'
  have hu : ∀ᶠ y in 𝓝 x, 0 < (17 * y ^ 2 - 29 * y + 8) / (2 * (y + 1) ^ 2) := by
    filter_upwards [eventually_gt_nhds (by linarith : (3 : ℝ) < x)] with y hy
    have hp : 0 < 17 * y ^ 2 - 29 * y + 8 := poly_three_num_pos hy.le
    have hd : 0 < 2 * (y + 1) ^ 2 := by
      have : 0 < y + 1 := by linarith
      positivity
    positivity
  have hv : ∀ᶠ y in 𝓝 x, 0 < (y - 2) / (y + 1) := by
    filter_upwards [eventually_gt_nhds (by linarith : (3 : ℝ) < x)] with y hy
    have : 0 < y - 2 := by linarith
    have : 0 < y + 1 := by linarith
    positivity
  have du_num : HasDerivAt (fun y : ℝ ↦ 17 * y ^ 2 - 29 * y + 8)
      (17 * ((2 : ℕ) * x ^ (2 - 1)) - 29 * 1) x :=
    (((hasDerivAt_pow 2 x).const_mul 17).sub ((hasDerivAt_id x).const_mul 29)).add_const 8
  have du_den : HasDerivAt (fun y : ℝ ↦ 2 * (y + 1) ^ 2)
      (2 * ((2 : ℕ) * (x + 1) ^ (2 - 1) * 1)) x :=
    (((hasDerivAt_id x).add_const 1).pow 2).const_mul 2
  have du : HasDerivAt (fun y : ℝ ↦ (17 * y ^ 2 - 29 * y + 8) / (2 * (y + 1) ^ 2))
      (((17 * ((2 : ℕ) * x ^ (2 - 1)) - 29 * 1) * (2 * (x + 1) ^ 2) -
        (17 * x ^ 2 - 29 * x + 8) * (2 * ((2 : ℕ) * (x + 1) ^ (2 - 1) * 1))) /
        (2 * (x + 1) ^ 2) ^ 2) x :=
    du_num.div du_den (by positivity)
  have dv := hasDerivAt_sub_div_add_one 2 hx1
  have dw : HasDerivAt (fun y : ℝ ↦ y - 2) 1 x := (hasDerivAt_id x).sub_const 2
  refine (hasDerivAt_mul_rpow hu hv du dv dw).congr_deriv ?_
  congr 1
  have hu_ratio :
      (((17 * ((2 : ℕ) * x ^ (2 - 1)) - 29 * 1) * (2 * (x + 1) ^ 2) -
        (17 * x ^ 2 - 29 * x + 8) * (2 * ((2 : ℕ) * (x + 1) ^ (2 - 1) * 1))) /
        (2 * (x + 1) ^ 2) ^ 2) /
      ((17 * x ^ 2 - 29 * x + 8) / (2 * (x + 1) ^ 2)) =
      (34 * x - 29) / (17 * x ^ 2 - 29 * x + 8) - 2 / (x + 1) := by
    rw [div_div_div_eq, div_sub_div _ _ hpoly hx1,
      div_eq_div_iff (by positivity) (by positivity)]
    norm_num
    ring
  have hv_ratio :
      (x - 2) * (((1 * (x + 1) - (x - 2) * 1) / (x + 1) ^ 2) / ((x - 2) / (x + 1))) =
      3 / (x + 1) := by
    field_simp
    ring
  rw [hu_ratio, hv_ratio]
  ring

/-- Derivative formula for `h_3(x)` (`main.tex:419-422`). -/
theorem hasDerivAt_pascalHThree {x : ℝ} (hx : 4 ≤ x) :
    HasDerivAt pascalHThree
      (27 * (17 * x ^ 4 - 57 * x ^ 3 + 105 * x ^ 2 - 91 * x + 54) /
        ((x + 1) ^ 2 * (x - 2) * (17 * x ^ 2 - 29 * x + 8) ^ 2)) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hxm2 : x - 2 ≠ 0 := by linarith
  have hpoly : 17 * x ^ 2 - 29 * x + 8 ≠ 0 := (poly_three_num_pos (by linarith)).ne'
  have hv0 : (x - 2) / (x + 1) ≠ 0 := div_ne_zero hxm2 hx1
  have d1_num : HasDerivAt (fun y : ℝ ↦ 34 * y - 29) (34 * 1) x :=
    ((hasDerivAt_id x).const_mul 34).sub_const 29
  have d1_den : HasDerivAt (fun y : ℝ ↦ 17 * y ^ 2 - 29 * y + 8)
      (17 * ((2 : ℕ) * x ^ (2 - 1)) - 29 * 1) x :=
    (((hasDerivAt_pow 2 x).const_mul 17).sub ((hasDerivAt_id x).const_mul 29)).add_const 8
  have d1 : HasDerivAt (fun y : ℝ ↦ (34 * y - 29) / (17 * y ^ 2 - 29 * y + 8))
      (((34 * 1) * (17 * x ^ 2 - 29 * x + 8) -
        (34 * x - 29) * (17 * ((2 : ℕ) * x ^ (2 - 1)) - 29 * 1)) /
        (17 * x ^ 2 - 29 * x + 8) ^ 2) x :=
    d1_num.div d1_den hpoly
  have d2 : HasDerivAt (fun y : ℝ ↦ 1 / (y + 1))
      ((0 * (x + 1) - 1 * 1) / (x + 1) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).add_const 1) hx1
  have d3 := (hasDerivAt_sub_div_add_one 2 hx1).log hv0
  refine ((d1.add d2).add d3).congr_deriv ?_
  have h1' : ((34 * 1) * (17 * x ^ 2 - 29 * x + 8) -
      (34 * x - 29) * (17 * ((2 : ℕ) * x ^ (2 - 1)) - 29 * 1)) /
      (17 * x ^ 2 - 29 * x + 8) ^ 2 =
    (-578 * x ^ 2 + 986 * x - 569) / (17 * x ^ 2 - 29 * x + 8) ^ 2 := by
    norm_num
    ring
  have h23' : (0 * (x + 1) - 1 * 1) / (x + 1) ^ 2 +
      ((1 * (x + 1) - (x - 2) * 1) / (x + 1) ^ 2) / ((x - 2) / (x + 1)) =
    (2 * x + 5) / ((x + 1) ^ 2 * (x - 2)) := by
    field_simp
    ring
  rw [add_assoc, h1', h23', div_add_div _ _ (pow_ne_zero 2 hpoly) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- `h_3` is strictly increasing on `[4, ∞)` (`main.tex:424`). -/
theorem strictMonoOn_pascalHThree : StrictMonoOn pascalHThree (Ici (4 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 4) ?_ ?_
  · intro x hx
    exact (hasDerivAt_pascalHThree hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx4 : 4 ≤ x := le_of_lt hx
    rw [(hasDerivAt_pascalHThree hx4).deriv]
    have h4 : 0 < x ^ 3 * (17 * x - 57) := by
      have : 0 < 17 * x - 57 := by linarith
      positivity
    have h2 : 0 < x * (105 * x - 91) := by
      have : 0 < 105 * x - 91 := by linarith
      positivity
    have hnum : 0 < 27 * (17 * x ^ 4 - 57 * x ^ 3 + 105 * x ^ 2 - 91 * x + 54) := by
      have hdecomp : 17 * x ^ 4 - 57 * x ^ 3 + 105 * x ^ 2 - 91 * x + 54 =
          x ^ 3 * (17 * x - 57) + x * (105 * x - 91) + 54 := by ring
      rw [hdecomp]
      linarith
    have h1 : 0 < x + 1 := by linarith
    have hxm2 : 0 < x - 2 := by linarith
    have hpoly : 0 < 17 * x ^ 2 - 29 * x + 8 := poly_three_num_pos (by linarith)
    have hden : 0 < (x + 1) ^ 2 * (x - 2) * (17 * x ^ 2 - 29 * x + 8) ^ 2 := by positivity
    exact div_pos hnum hden

/-- `lim_{x → ∞} h_3(x) = 0` (`main.tex:426`). -/
theorem tendsto_pascalHThree_atTop : Tendsto pascalHThree atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun x : ℝ ↦ (34 * x - 29) / (17 * x ^ 2 - 29 * x + 8)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ (34 * x⁻¹ - 29 * (x⁻¹) ^ 2) /
        (17 - 29 * x⁻¹ + 8 * (x⁻¹) ^ 2)) atTop (𝓝 ((34 * 0 - 29 * 0 ^ 2) /
          (17 - 29 * 0 + 8 * 0 ^ 2))) :=
      (((hinv.const_mul 34).sub ((hinv.pow 2).const_mul 29)).div
        (((tendsto_const_nhds.sub (hinv.const_mul 29)).add ((hinv.pow 2).const_mul 8)))
        (by norm_num))
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hp : 17 * x ^ 2 - 29 * x + 8 ≠ 0 := (poly_three_num_pos (by linarith)).ne'
    have hden : 17 - 29 * x⁻¹ + 8 * (x⁻¹) ^ 2 ≠ 0 := by
      have : 17 - 29 * x⁻¹ + 8 * (x⁻¹) ^ 2 = (17 * x ^ 2 - 29 * x + 8) / x ^ 2 := by field_simp
      rw [this]
      exact div_ne_zero hp (pow_ne_zero 2 hx0)
    field_simp
  have hsum := (h1.add tendsto_one_div_add_one_atTop).add (tendsto_log_sub_div_add_one_atTop 2)
  norm_num at hsum
  simp only [← one_div] at hsum
  exact hsum

/-- `h_3(x) < 0` for all `x ≥ 4` (`main.tex:428`). -/
theorem pascalHThree_neg {x : ℝ} (hx : 4 ≤ x) : pascalHThree x < 0 :=
  neg_of_strictMonoOn_Ici_tendsto_zero strictMonoOn_pascalHThree tendsto_pascalHThree_atTop hx

/-- `g_3` is strictly decreasing on `[4, ∞)` (`main.tex:430-432`). -/
theorem strictAntiOn_pascalGThree : StrictAntiOn pascalGThree (Ici (4 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 4) ?_ ?_
  · intro x hx
    exact (hasDerivAt_pascalGThree hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx4 : 4 ≤ x := le_of_lt hx
    rw [(hasDerivAt_pascalGThree hx4).deriv]
    have hp : 0 < 17 * x ^ 2 - 29 * x + 8 := poly_three_num_pos (by linarith)
    have hxm2 : 0 < x - 2 := by linarith
    have hx1 : 0 < x + 1 := by linarith
    have hg : 0 < ((17 * x ^ 2 - 29 * x + 8) / (2 * (x + 1) ^ 2)) *
        Real.rpow ((x - 2) / (x + 1)) (x - 2) :=
      mul_pos (div_pos hp (by positivity)) (Real.rpow_pos_of_pos (div_pos hxm2 hx1) _)
    exact mul_neg_of_pos_of_neg hg (pascalHThree_neg hx4)

/-- `b_3(n) ≤ b_3(4) = 328 / 625` for all `n ≥ 4` (`main.tex:387`, `\label{r=3-c}`). -/
theorem pascalBThree_le_four {n : ℕ} (hn : 4 ≤ n) : pascalBThree n ≤ pascalBThree 4 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_rfl
  · have h4 : ((4 : ℕ) : ℝ) ∈ Ici (4 : ℝ) := by norm_num
    have hn' : (n : ℝ) ∈ Ici (4 : ℝ) := Nat.cast_le.mpr hn
    have hanti := strictAntiOn_pascalGThree h4 hn' (Nat.cast_lt.mpr hlt)
    rw [pascalGThree_natCast (by omega), pascalGThree_natCast (by omega)] at hanti
    exact le_of_lt hanti

/-- Exact value `a_3(4) = 1 - 328 / 625 = 297 / 625` (`main.tex:391`). -/
theorem pascalEndpointSeq_three_four_eq : pascalEndpointSeq 3 4 = 1 - 328 / 625 := by
  rw [pascalEndpointSeq_three_eq_of_four_le le_rfl, ← pascalBThree_apply, pascalBThree_four]

/-- Arithmetic erratum check for `main.tex:391`: `a_3(4) = 1 - 328 / 625 ≠ 1 - 328 / 390625`. -/
theorem pascalEndpointSeq_three_four_ne_source_typo :
    pascalEndpointSeq 3 4 ≠ 1 - 328 / 390625 := by
  rw [pascalEndpointSeq_three_four_eq]; norm_num

/-- Strict inequality `a_3(3) < a_3(4)` (`main.tex:391`). -/
theorem pascalEndpointSeq_three_three_lt_four :
    pascalEndpointSeq 3 3 < pascalEndpointSeq 3 4 := by
  rw [pascalEndpointSeq_three_three, pascalEndpointSeq_three_four_eq]; norm_num

/-- Proposition 4.2 (`main.tex:375-379`, `\label{pro-4.2}`, `\label{pro-4.2-a}`):
`a_3(3) = 27 / 64` and `a_3(3) ≤ a_3(n)` for all `n ≥ 3`. -/
theorem proposition_4_2 :
    pascalEndpointSeq 3 3 = 27 / 64 ∧ ∀ n ≥ 3, pascalEndpointSeq 3 3 ≤ pascalEndpointSeq 3 n := by
  refine ⟨pascalEndpointSeq_three_three, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_rfl
  · rw [pascalEndpointSeq_three_three, pascalEndpointSeq_three_eq_of_four_le (by omega)]
    have hb : pascalBThree n ≤ 328 / 625 := pascalBThree_four ▸ pascalBThree_le_four (by omega)
    rw [pascalBThree_apply] at hb; linarith

end Papers.arxiv_2210_16515
