module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Kamali, Shayan Shabihi, Mohammad Taha
   Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, Behnam Bahrak, "RPoA:
   Redefined Proof of Activity", arXiv:2210.08923 (v1), https://arxiv.org/abs/2210.08923.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# RPoA Activity System

Formalization of the activity subsystem of Redefined Proof of Activity (RPoA) from Section III.B
of Kamali, Shabihi, Fakharian, Arbabi, Tajmehrabi, Saadati, and Bahrak,
*RPoA: Redefined Proof of Activity*, `arXiv:2210.08923v1`.

## Main declarations

* `Papers.arxiv_2210_08923.timeFactor`: elapsed-time decay factor `(T / (p + T)) ^ r`, together
  with `timeFactor_zero`, `timeFactor_pos`, `timeFactor_le_one`, `timeFactor_lt_one`,
  `timeFactor_strictAntiOn`, `tendsto_timeFactor_atTop`, and `convexOn_timeFactor`.
* `Papers.arxiv_2210_08923.worthFactor`: saturating service-worth factor `-L / (w + L / χ) + χ`,
  together with `worthFactor_eq_mul_div`, `worthFactor_zero`, `worthFactor_nonneg`,
  `worthFactor_pos`, `worthFactor_lt`, `worthFactor_strictMonoOn`, `tendsto_worthFactor_atTop`,
  `strictConcaveOn_worthFactor`, and `concaveOn_worthFactor`.
* `Papers.arxiv_2210_08923.txActivity`: single service-transaction activity
  `α * timeFactor T r p * worthFactor χ L w`, with monotonicity, asymptotic limits, and upper bound
  `α * χ`.
* `Papers.arxiv_2210_08923.userActivity`: total user activity `1 + ∑ i ∈ S, txActivity ...`
  over a finite set `S` of service transactions, with base lower bound `1`, cardinal upper bounds,
  and subset monotonicity.

## Source correspondence

Formalizes the definitions and analytic properties of the time factor, worth factor, service
transaction activity, and cumulative user activity in Section III.B and Figure 1 of
`arXiv:2210.08923v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_08923

/-- Elapsed-time decay factor `(T / (p + T)) ^ r` of a service transaction at elapsed period `p`,
with positive time-scale and decay parameters `T` and `r`. -/
noncomputable def timeFactor (T r p : ℝ) : ℝ :=
  (T / (p + T)) ^ r

/-- Definitional unfolding of `timeFactor`. -/
theorem timeFactor_def (T r p : ℝ) : timeFactor T r p = (T / (p + T)) ^ r := rfl

/-- At zero elapsed period `p = 0`, `timeFactor T r 0` equals `1` whenever `T ≠ 0`. -/
@[simp]
theorem timeFactor_zero {T : ℝ} (hT : T ≠ 0) (r : ℝ) : timeFactor T r 0 = 1 := by
  simp [timeFactor, hT]

/-- For `0 < T` and `0 ≤ p`, `timeFactor T r p` is strictly positive. -/
theorem timeFactor_pos {T r p : ℝ} (hT : 0 < T) (hp : 0 ≤ p) : 0 < timeFactor T r p :=
  Real.rpow_pos_of_pos (by positivity) r

/-- For `0 < T`, `0 ≤ r`, and `0 ≤ p`, `timeFactor T r p` is at most `1`. -/
theorem timeFactor_le_one {T r p : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    timeFactor T r p ≤ 1 :=
  Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (le_add_of_nonneg_left hp) (by positivity)) hr

/-- For `0 < T`, `0 < r`, and `0 < p`, `timeFactor T r p` is strictly less than `1`. -/
theorem timeFactor_lt_one {T r p : ℝ} (hT : 0 < T) (hr : 0 < r) (hp : 0 < p) :
    timeFactor T r p < 1 :=
  Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (lt_add_of_pos_left T hp)) hr

/-- For `0 < T` and `0 < r`, `timeFactor T r` is strictly antitone on `[0, +∞)`. -/
theorem timeFactor_strictAntiOn {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    StrictAntiOn (timeFactor T r) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  simp only [Set.mem_Ici] at hp₁ hp₂
  exact Real.rpow_lt_rpow (by positivity)
    (div_lt_div_of_pos_left hT (by positivity) (by linarith)) hr

/-- For `0 < T` and `0 < r`, `timeFactor T r p` tends to `0` as `p → +∞`. -/
theorem tendsto_timeFactor_atTop {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    Filter.Tendsto (timeFactor T r) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun p : ℝ ↦ (p + T) / T) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop T Filter.tendsto_id).atTop_div_const hT
  have h2 : Filter.Tendsto (fun p : ℝ ↦ ((p + T) / T) ^ (-r)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hr).comp h1
  refine h2.congr fun p ↦ ?_
  rw [timeFactor, Real.rpow_neg_eq_inv_rpow, inv_div]

private lemma timeFactor_eq_exp {T r p : ℝ} (hT : 0 < T) (hp : 0 ≤ p) :
    timeFactor T r p = Real.exp (-r * Real.log ((p + T) / T)) := by
  rw [timeFactor, Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_div hT.ne' (by positivity), Real.log_div (by positivity) hT.ne']
  ring

/-- For `0 < T` and `0 < r`, `timeFactor T r` is convex on `[0, +∞)`. -/
theorem convexOn_timeFactor {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    ConvexOn ℝ (Set.Ici 0) (timeFactor T r) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hxy0 : 0 ≤ a * x + b * y := by positivity
  simp only [smul_eq_mul]
  rw [timeFactor_eq_exp hT hxy0, timeFactor_eq_exp hT hx0, timeFactor_eq_exp hT hy0]
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (0 : ℝ) < (x + T) / T by positivity)
    (show (0 : ℝ) < (y + T) / T by positivity) ha hb hab
  simp only [smul_eq_mul] at hconc
  have harg : a * ((x + T) / T) + b * ((y + T) / T) = (a * x + b * y + T) / T := by
    calc
      a * ((x + T) / T) + b * ((y + T) / T) = (a * x + b * y + (a + b) * T) / T := by ring
      _ = (a * x + b * y + T) / T := by rw [hab, one_mul]
  have hlog :
      a * Real.log ((x + T) / T) + b * Real.log ((y + T) / T) ≤
        Real.log ((a * x + b * y + T) / T) := by
    simpa only [harg] using hconc
  have hexp :
      -r * Real.log ((a * x + b * y + T) / T) ≤
        a * (-r * Real.log ((x + T) / T)) + b * (-r * Real.log ((y + T) / T)) := by
    linarith [mul_le_mul_of_nonneg_left hlog hr.le]
  exact (Real.exp_le_exp.mpr hexp).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

/-- Saturating service-worth factor `-L / (w + L / χ) + χ` of a service transaction with worth
`w`, asymptotic ceiling `χ`, and scale parameter `L`. -/
noncomputable def worthFactor (χ L w : ℝ) : ℝ :=
  -L / (w + L / χ) + χ

/-- Definitional unfolding of `worthFactor`. -/
theorem worthFactor_def (χ L w : ℝ) : worthFactor χ L w = -L / (w + L / χ) + χ := rfl

/-- Alternative rational form `χ * w / (w + L / χ)` of `worthFactor χ L w` when `χ ≠ 0` and
`w + L / χ ≠ 0`. -/
theorem worthFactor_eq_mul_div {χ L w : ℝ} (hχ : χ ≠ 0) (hw : w + L / χ ≠ 0) :
    worthFactor χ L w = χ * w / (w + L / χ) := by
  rw [worthFactor, eq_div_iff hw, add_mul, div_mul_cancel₀ _ hw, mul_add, mul_div_cancel₀ _ hχ]
  ring

/-- At zero transaction worth `w = 0`, `worthFactor χ L 0` equals `0` whenever `χ ≠ 0` and
`L ≠ 0`. -/
@[simp]
theorem worthFactor_zero {χ L : ℝ} (hχ : χ ≠ 0) (hL : L ≠ 0) : worthFactor χ L 0 = 0 := by
  rw [worthFactor_eq_mul_div hχ (by simp [hL, hχ]), mul_zero, zero_div]

/-- For `0 < χ`, `0 < L`, and `0 ≤ w`, `worthFactor χ L w` is nonnegative. -/
theorem worthFactor_nonneg {χ L w : ℝ} (hχ : 0 < χ) (hL : 0 < L) (hw : 0 ≤ w) :
    0 ≤ worthFactor χ L w := by
  rw [worthFactor_eq_mul_div hχ.ne' (by positivity)]
  positivity

/-- For `0 < χ`, `0 < L`, and `0 < w`, `worthFactor χ L w` is strictly positive. -/
theorem worthFactor_pos {χ L w : ℝ} (hχ : 0 < χ) (hL : 0 < L) (hw : 0 < w) :
    0 < worthFactor χ L w := by
  rw [worthFactor_eq_mul_div hχ.ne' (by positivity)]
  positivity

/-- For `0 < χ`, `0 < L`, and `0 ≤ w`, `worthFactor χ L w` is strictly below its ceiling `χ`. -/
theorem worthFactor_lt {χ L w : ℝ} (hχ : 0 < χ) (hL : 0 < L) (hw : 0 ≤ w) :
    worthFactor χ L w < χ := by
  have hneg : -L / (w + L / χ) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hL) (by positivity)
  rw [worthFactor]
  linarith

/-- For `0 < χ` and `0 < L`, `worthFactor χ L` is strictly monotone on `[0, +∞)`. -/
theorem worthFactor_strictMonoOn {χ L : ℝ} (hχ : 0 < χ) (hL : 0 < L) :
    StrictMonoOn (worthFactor χ L) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ hw₂ hw
  have hw1_nonneg : 0 ≤ w₁ := hw₁
  simp only [worthFactor, neg_div]
  gcongr

/-- For any `χ, L : ℝ`, `worthFactor χ L w` converges to `χ` as `w → +∞`. -/
theorem tendsto_worthFactor_atTop (χ L : ℝ) :
    Filter.Tendsto (worthFactor χ L) Filter.atTop (nhds χ) := by
  have h1 : Filter.Tendsto (fun w : ℝ ↦ (w + L / χ)⁻¹) Filter.atTop (nhds 0) :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (L / χ) Filter.tendsto_id).inv_tendsto_atTop
  have h2 := ((tendsto_const_nhds (x := -L)).mul h1).add (tendsto_const_nhds (x := χ))
  rw [mul_zero, zero_add] at h2
  refine h2.congr fun w ↦ ?_
  rw [worthFactor, div_eq_mul_inv (-L)]

/-- For `0 < χ` and `0 < L`, `worthFactor χ L` is strictly concave on `[0, +∞)`. -/
theorem strictConcaveOn_worthFactor {χ L : ℝ} (hχ : 0 < χ) (hL : 0 < L) :
    StrictConcaveOn ℝ (Set.Ici 0) (worthFactor χ L) := by
  refine ⟨convex_Ici 0, fun w₁ hw₁ w₂ hw₂ hne a b ha hb hab ↦ ?_⟩
  have hw1_nonneg : 0 ≤ w₁ := hw₁
  have hw2_nonneg : 0 ≤ w₂ := hw₂
  have hb_pos : 0 < b := hb
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have hsub_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff :
      worthFactor χ L (a * w₁ + (1 - a) * w₂) -
          (a * worthFactor χ L w₁ + (1 - a) * worthFactor χ L w₂) =
        a * (1 - a) * L * (w₁ - w₂) ^ 2 /
          ((a * w₁ + (1 - a) * w₂ + L / χ) * (w₁ + L / χ) * (w₂ + L / χ)) := by
    simp only [worthFactor]
    field_simp
    ring
  simp only [smul_eq_mul]
  rw [← sub_pos, hdiff]
  positivity

/-- For `0 < χ` and `0 < L`, `worthFactor χ L` is concave on `[0, +∞)`. -/
theorem concaveOn_worthFactor {χ L : ℝ} (hχ : 0 < χ) (hL : 0 < L) :
    ConcaveOn ℝ (Set.Ici 0) (worthFactor χ L) :=
  (strictConcaveOn_worthFactor hχ hL).concaveOn

/-- Activity `α * timeFactor T r p * worthFactor χ L w` assigned to a service transaction with
elapsed period `p` and worth `w`. -/
noncomputable def txActivity (α T r χ L p w : ℝ) : ℝ :=
  α * timeFactor T r p * worthFactor χ L w

/-- Definitional unfolding of `txActivity`. -/
theorem txActivity_def (α T r χ L p w : ℝ) :
    txActivity α T r χ L p w = α * timeFactor T r p * worthFactor χ L w := rfl

/-- A service transaction with zero worth `w = 0` contributes `0` activity whenever `χ ≠ 0` and
`L ≠ 0`. -/
@[simp]
theorem txActivity_worth_zero {α T r χ L p : ℝ} (hχ : χ ≠ 0) (hL : L ≠ 0) :
    txActivity α T r χ L p 0 = 0 := by
  simp [txActivity, worthFactor_zero hχ hL]

/-- At zero elapsed period `p = 0`, `txActivity α T r χ L 0 w` equals `α * worthFactor χ L w`
whenever `T ≠ 0`. -/
@[simp]
theorem txActivity_elapsed_zero {α T r χ L w : ℝ} (hT : T ≠ 0) :
    txActivity α T r χ L 0 w = α * worthFactor χ L w := by
  simp [txActivity, timeFactor_zero hT]

/-- For `0 ≤ α`, `0 < T`, `0 < χ`, `0 < L`, `0 ≤ p`, and `0 ≤ w`, `txActivity α T r χ L p w` is
nonnegative. -/
theorem txActivity_nonneg {α T r χ L p w : ℝ} (hα : 0 ≤ α) (hT : 0 < T) (hχ : 0 < χ)
    (hL : 0 < L) (hp : 0 ≤ p) (hw : 0 ≤ w) : 0 ≤ txActivity α T r χ L p w :=
  mul_nonneg (mul_nonneg hα (timeFactor_pos hT hp).le) (worthFactor_nonneg hχ hL hw)

/-- For `0 < α`, `0 < T`, `0 ≤ r`, `0 < χ`, `0 < L`, `0 ≤ p`, and `0 ≤ w`,
`txActivity α T r χ L p w` is strictly less than the maximum per-transaction cap `α * χ`. -/
theorem txActivity_lt_max {α T r χ L p w : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : 0 ≤ r)
    (hχ : 0 < χ) (hL : 0 < L) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    txActivity α T r χ L p w < α * χ :=
  calc
    txActivity α T r χ L p w = α * timeFactor T r p * worthFactor χ L w := rfl
    _ ≤ α * 1 * worthFactor χ L w := by
      gcongr
      · exact worthFactor_nonneg hχ hL hw
      · exact timeFactor_le_one hT hr hp
    _ = α * worthFactor χ L w := by rw [mul_one]
    _ < α * χ := mul_lt_mul_of_pos_left (worthFactor_lt hχ hL hw) hα

/-- For `0 ≤ α`, `0 < T`, `0 ≤ r`, `0 < χ`, `0 < L`, `0 ≤ p`, and `0 ≤ w`,
`txActivity α T r χ L p w` is bounded above by `α * χ`. -/
theorem txActivity_le_max {α T r χ L p w : ℝ} (hα : 0 ≤ α) (hT : 0 < T) (hr : 0 ≤ r)
    (hχ : 0 < χ) (hL : 0 < L) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    txActivity α T r χ L p w ≤ α * χ :=
  calc
    txActivity α T r χ L p w = α * timeFactor T r p * worthFactor χ L w := rfl
    _ ≤ α * 1 * χ := by
      gcongr
      · exact worthFactor_nonneg hχ hL hw
      · exact timeFactor_le_one hT hr hp
      · exact (worthFactor_lt hχ hL hw).le
    _ = α * χ := by rw [mul_one]

/-- For fixed `0 < α`, `0 < T`, `0 ≤ p`, `0 < χ`, and `0 < L`, `txActivity α T r χ L p` is
strictly monotone in transaction worth on `[0, +∞)`. -/
theorem txActivity_strictMonoOn_worth {α T r χ L p : ℝ} (hα : 0 < α) (hT : 0 < T) (hp : 0 ≤ p)
    (hχ : 0 < χ) (hL : 0 < L) : StrictMonoOn (txActivity α T r χ L p) (Set.Ici 0) :=
  fun _ hw₁ _ hw₂ hw ↦ mul_lt_mul_of_pos_left (worthFactor_strictMonoOn hχ hL hw₁ hw₂ hw)
    (mul_pos hα (timeFactor_pos hT hp))

/-- For fixed `0 < α`, `0 < T`, `0 < r`, `0 < χ`, `0 < L`, and `0 < w`, `txActivity` is strictly
antitone in elapsed period `p` on `[0, +∞)`. -/
theorem txActivity_strictAntiOn_elapsed {α T r χ L w : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : 0 < r)
    (hχ : 0 < χ) (hL : 0 < L) (hw : 0 < w) :
    StrictAntiOn (fun p ↦ txActivity α T r χ L p w) (Set.Ici 0) :=
  fun _ hp₁ _ hp₂ hp ↦ mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (timeFactor_strictAntiOn hT hr hp₁ hp₂ hp) hα)
    (worthFactor_pos hχ hL hw)

/-- For `0 < T` and any `α, r, χ, L : ℝ`, the activity `txActivity α T r χ L 0 w` at zero
elapsed time converges to `α * χ` as `w → +∞`. -/
theorem tendsto_txActivity_zero_atTop {α T r χ L : ℝ} (hT : 0 < T) :
    Filter.Tendsto (fun w ↦ txActivity α T r χ L 0 w) Filter.atTop (nhds (α * χ)) := by
  simp_rw [txActivity_elapsed_zero hT.ne']
  exact tendsto_const_nhds.mul (tendsto_worthFactor_atTop χ L)

/-- For `0 < T`, `0 < r`, and any `α, χ, L, w : ℝ`, `txActivity α T r χ L p w` decays to `0` as
`p → +∞`. -/
theorem tendsto_txActivity_atTop_const {α T r χ L w : ℝ} (hT : 0 < T) (hr : 0 < r) :
    Filter.Tendsto (fun p ↦ txActivity α T r χ L p w) Filter.atTop (nhds 0) := by
  simpa [txActivity] using
    (tendsto_const_nhds.mul (tendsto_timeFactor_atTop hT hr)).mul tendsto_const_nhds

/-- Total activity `1 + ∑ i ∈ S, txActivity α T r χ L (p i) (w i)` of a user with service
transaction set `S`, elapsed periods `p`, and transaction worths `w`. -/
noncomputable def userActivity {ι : Type*} (α T r χ L : ℝ) (S : Finset ι) (p w : ι → ℝ) : ℝ :=
  1 + ∑ i ∈ S, txActivity α T r χ L (p i) (w i)

/-- Definitional unfolding of `userActivity`. -/
theorem userActivity_def {ι : Type*} (α T r χ L : ℝ) (S : Finset ι) (p w : ι → ℝ) :
    userActivity α T r χ L S p w = 1 + ∑ i ∈ S, txActivity α T r χ L (p i) (w i) := rfl

/-- A user with an empty service-transaction history `∅` has base activity `1`. -/
@[simp]
theorem userActivity_empty {ι : Type*} (α T r χ L : ℝ) (p w : ι → ℝ) :
    userActivity α T r χ L ∅ p w = 1 := by
  simp [userActivity]

/-- Under nonnegative parameters `0 ≤ α`, `0 < T`, `0 < χ`, `0 < L` and nonnegative `p`, `w` on
`S`, `userActivity α T r χ L S p w` is at least the base value `1`. -/
theorem one_le_userActivity {ι : Type*} {α T r χ L : ℝ} {S : Finset ι} {p w : ι → ℝ}
    (hα : 0 ≤ α) (hT : 0 < T) (hχ : 0 < χ) (hL : 0 < L)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hw : ∀ i ∈ S, 0 ≤ w i) :
    1 ≤ userActivity α T r χ L S p w :=
  le_add_of_nonneg_right
    (Finset.sum_nonneg fun i hi ↦ txActivity_nonneg hα hT hχ hL (hp i hi) (hw i hi))

/-- Under `0 ≤ α`, `0 < T`, `0 ≤ r`, `0 < χ`, `0 < L` and nonnegative `p`, `w` on `S`,
`userActivity α T r χ L S p w` is bounded above by `1 + S.card * (α * χ)`. -/
theorem userActivity_le_bound {ι : Type*} {α T r χ L : ℝ} {S : Finset ι} {p w : ι → ℝ}
    (hα : 0 ≤ α) (hT : 0 < T) (hr : 0 ≤ r) (hχ : 0 < χ) (hL : 0 < L)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hw : ∀ i ∈ S, 0 ≤ w i) :
    userActivity α T r χ L S p w ≤ 1 + (S.card : ℝ) * (α * χ) := by
  rw [userActivity]
  gcongr
  calc
    ∑ i ∈ S, txActivity α T r χ L (p i) (w i) ≤ ∑ _i ∈ S, α * χ :=
      Finset.sum_le_sum fun i hi ↦ txActivity_le_max hα hT hr hχ hL (hp i hi) (hw i hi)
    _ = (S.card : ℝ) * (α * χ) := by simp [nsmul_eq_mul]

/-- When `S` is nonempty and `0 < α`, `0 < T`, `0 ≤ r`, `0 < χ`, `0 < L` with nonnegative `p`, `w`
on `S`, `userActivity α T r χ L S p w` is strictly below `1 + S.card * (α * χ)`. -/
theorem userActivity_lt_bound {ι : Type*} {α T r χ L : ℝ} {S : Finset ι} {p w : ι → ℝ}
    (hS : S.Nonempty) (hα : 0 < α) (hT : 0 < T) (hr : 0 ≤ r) (hχ : 0 < χ) (hL : 0 < L)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hw : ∀ i ∈ S, 0 ≤ w i) :
    userActivity α T r χ L S p w < 1 + (S.card : ℝ) * (α * χ) := by
  rw [userActivity]
  gcongr
  calc
    ∑ i ∈ S, txActivity α T r χ L (p i) (w i) < ∑ _i ∈ S, α * χ :=
      Finset.sum_lt_sum_of_nonempty hS
        fun i hi ↦ txActivity_lt_max hα hT hr hχ hL (hp i hi) (hw i hi)
    _ = (S.card : ℝ) * (α * χ) := by simp [nsmul_eq_mul]

/-- For `S₁ ⊆ S₂` and nonnegative `p`, `w` on `S₂` (with `0 ≤ α`, `0 < T`, `0 < χ`, `0 < L`),
user activity is monotone in the service-transaction set: `userActivity ... S₁ ≤ ... S₂`. -/
theorem userActivity_mono_subset {ι : Type*} {α T r χ L : ℝ}
    {S₁ S₂ : Finset ι} {p w : ι → ℝ} (hsub : S₁ ⊆ S₂) (hα : 0 ≤ α) (hT : 0 < T)
    (hχ : 0 < χ) (hL : 0 < L) (hp : ∀ i ∈ S₂, 0 ≤ p i) (hw : ∀ i ∈ S₂, 0 ≤ w i) :
    userActivity α T r χ L S₁ p w ≤ userActivity α T r χ L S₂ p w := by
  simp only [userActivity]
  gcongr
  exact fun i hi _ ↦ txActivity_nonneg hα hT hχ hL (hp i hi) (hw i hi)

end Papers.arxiv_2210_08923
