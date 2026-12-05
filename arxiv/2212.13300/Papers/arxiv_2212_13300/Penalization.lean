module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Hypotheses

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Truncated Nonlinearity Penalization and Primitives

This module develops the one-sided and odd penalizations of the nonlinearity `f` outside `B_R(0)`
with parameter `k = 2 θ / (θ - 2)` from `arXiv:2212.13300v2`, together with their primitives `G`
and `\hat{G}`, `(g_1)`/`(g_2)` verification, Carathéodory regularity, differentiability, and the
penalized Ambrosetti--Rabinowitz lower bound.

## Main declarations

* `Papers.arxiv_2212_13300.penK`, `Papers.arxiv_2212_13300.penK_pos`,
  `Papers.arxiv_2212_13300.two_lt_penK`, `Papers.arxiv_2212_13300.one_lt_penK`,
  `Papers.arxiv_2212_13300.penK_ar_coeff_eq`.
* `Papers.arxiv_2212_13300.fPos`, `Papers.arxiv_2212_13300.fTilde`.
* `Papers.arxiv_2212_13300.penG`, `Papers.arxiv_2212_13300.penGPrim`,
  `Papers.arxiv_2212_13300.isCaratheodory_penG`, `Papers.arxiv_2212_13300.satisfiesG1_penG`,
  `Papers.arxiv_2212_13300.satisfiesG2_penG`, `Papers.arxiv_2212_13300.hasDerivAt_penGPrim`,
  `Papers.arxiv_2212_13300.penG_eq_f_of_nonneg_of_bound`.
* `Papers.arxiv_2212_13300.penGOdd`, `Papers.arxiv_2212_13300.penGOddPrim`,
  `Papers.arxiv_2212_13300.penGOdd_neg`, `Papers.arxiv_2212_13300.penGOdd_eq_penG_of_nonneg`,
  `Papers.arxiv_2212_13300.penGOddPrim_even`, `Papers.arxiv_2212_13300.isCaratheodory_penGOdd`,
  `Papers.arxiv_2212_13300.satisfiesG1_penGOdd`, `Papers.arxiv_2212_13300.satisfiesG2_penGOdd`,
  `Papers.arxiv_2212_13300.hasDerivAt_penGOddPrim`,
  `Papers.arxiv_2212_13300.penGOdd_eq_f_of_bound`.
* `Papers.arxiv_2212_13300.ar_penalized_lower_bound`,
  `Papers.arxiv_2212_13300.ar_penG_lower_bound`,
  `Papers.arxiv_2212_13300.ar_penGOdd_lower_bound`,
  `Papers.arxiv_2212_13300.ar_penalized_coercive_step`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  `k = 2θ/(θ-2)`, `(2.5)` `\label{1}`, `(2.6)` `\label{2}`,
  `(2.14)` `\label{9}`, lines 512--516, `(5.1)`, and `(5.2)`.
-/

public section

noncomputable section

open MeasureTheory Real Set Topology

namespace Papers.arxiv_2212_13300

/-! ### 1. Penalization parameter `k = 2 θ / (θ - 2)` and symmetric clamping helpers -/

/-- Penalization constant `k = 2 θ / (θ - 2)` associated with the Ambrosetti--Rabinowitz
exponent `θ > 2`. -/
@[expose] def penK (θ : ℝ) : ℝ := 2 * θ / (θ - 2)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penK`. -/
theorem penK_def (θ : ℝ) : penK θ = 2 * θ / (θ - 2) := by rfl

/-- Positivity of `penK θ` for `θ > 2`. -/
theorem penK_pos {θ : ℝ} (hθ : 2 < θ) : 0 < penK θ := by
  rw [penK_def]
  exact div_pos (by linarith) (sub_pos.mpr hθ)

/-- `2 < penK θ` whenever `2 < θ`. -/
theorem two_lt_penK {θ : ℝ} (hθ : 2 < θ) : 2 < penK θ := by
  rw [penK_def, lt_div_iff₀ (sub_pos.mpr hθ)]
  linarith

/-- `1 < penK θ` whenever `2 < θ`. -/
theorem one_lt_penK {θ : ℝ} (hθ : 2 < θ) : 1 < penK θ :=
  lt_trans one_lt_two (two_lt_penK hθ)

/-- Reciprocal identity `1 / penK θ = (θ - 2) / (2 * θ)`. -/
theorem one_div_penK (θ : ℝ) : 1 / penK θ = (θ - 2) / (2 * θ) := by
  rw [penK_def, one_div_div]

/-- Algebraic identity `(θ - 2) / (2 θ) - (θ + 2) / (2 θ k) = (θ - 2)^2 / (4 θ^2)` used in the
Palais--Smale coercivity estimate. -/
theorem penK_ar_coeff_eq {θ : ℝ} (hθ : 2 < θ) :
    (θ - 2) / (2 * θ) - (θ + 2) / (2 * θ * penK θ) = (θ - 2) ^ 2 / (4 * θ ^ 2) := by
  have hθ0 : θ ≠ 0 := by linarith
  have hθ2 : θ - 2 ≠ 0 := (sub_pos.mpr hθ).ne'
  rw [penK_def]
  field_simp
  ring

/-- Positivity of `(k - 1) / (2 * k)` when `1 < k`. -/
theorem penK_sub_one_div_pos {k : ℝ} (hk : 1 < k) : 0 < (k - 1) / (2 * k) :=
  div_pos (sub_pos.mpr hk) (by linarith)

private theorem abs_clamp_symm_le {m y : ℝ} (hm : 0 ≤ m) :
    |max (-m) (min y m)| ≤ m :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem abs_clamp_symm_le_abs {m y : ℝ} (hm : 0 ≤ m) :
    |max (-m) (min y m)| ≤ |y| := by
  rcases le_total y (-m) with hy1 | hy1
  · have hmin : min y m = y := min_eq_left (hy1.trans (by linarith))
    have hmax : max (-m) y = -m := max_eq_left hy1
    rw [hmin, hmax, abs_neg, abs_of_nonneg hm, abs_of_nonpos (hy1.trans (by linarith))]
    linarith
  · rcases le_total y m with hy2 | hy2
    · rw [min_eq_left hy2, max_eq_right hy1]
    · rw [min_eq_right hy2, max_eq_right (by linarith), abs_of_nonneg hm,
        abs_of_nonneg (hm.trans hy2)]
      exact hy2

private theorem clamp_symm_neg {m y : ℝ} (hm : 0 ≤ m) :
    max (-m) (min (-y) m) = -max (-m) (min y m) := by
  rcases le_total y (-m) with hy1 | hy1
  · rw [min_eq_right (by linarith : m ≤ -y), max_eq_right (by linarith : -m ≤ m),
      min_eq_left (hy1.trans (by linarith)), max_eq_left hy1, neg_neg]
  · rcases le_total y m with hy2 | hy2
    · rw [min_eq_left (by linarith : -y ≤ m), max_eq_right (by linarith : -m ≤ -y),
        min_eq_left hy2, max_eq_right hy1]
    · rw [min_eq_left (by linarith : -y ≤ m), max_eq_left (by linarith : -y ≤ -m),
        min_eq_right hy2, max_eq_right (by linarith : -m ≤ m)]

private theorem clamp_symm_eq_self {m y : ℝ} (hy : |y| ≤ m) :
    max (-m) (min y m) = y := by
  rcases abs_le.mp hy with ⟨hlo, hhi⟩
  rw [min_eq_left hhi, max_eq_right hlo]

private theorem intervalIntegral_zero_neg_pen (g : ℝ → ℝ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, g t = -∫ t in (0 : ℝ)..(-s), g (-t) := by
  have hc := intervalIntegral.integral_comp_neg (a := 0) (b := -s) g
  rw [neg_zero, neg_neg] at hc
  have hsym := intervalIntegral.integral_symm (μ := volume) 0 s (f := g)
  linarith

private theorem ae_norm_ne {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x : RN N, ‖x‖ ≠ R := by
  rw [ae_iff]
  have hset : {x : RN N | ¬‖x‖ ≠ R} = Metric.sphere (0 : RN N) R :=
    Set.ext fun x ↦ by rw [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]; exact not_not
  rw [hset]
  exact Measure.addHaar_sphere_of_ne_zero volume 0 hR.ne'

/-! ### 2. Positive-part truncation `fPos` and penalized truncation `fTilde` -/

/-- Positive-argument restriction `f^+(x, s) = f(x, s)` for `s > 0` and `0` for `s ≤ 0`. -/
def fPos {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) (s : ℝ) : ℝ :=
  if 0 < s then f x s else 0

/-- Unfolding lemma for `Papers.arxiv_2212_13300.fPos`. -/
theorem fPos_def {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) (s : ℝ) :
    fPos f x s = if 0 < s then f x s else 0 := by rfl

@[simp, grind =]
theorem fPos_of_pos {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) {s : ℝ} (hs : 0 < s) :
    fPos f x s = f x s := by rw [fPos_def]; split_ifs; rfl

@[simp, grind =]
theorem fPos_of_nonpos {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) {s : ℝ} (hs : s ≤ 0) :
    fPos f x s = 0 := by
  have hnot : ¬0 < s := not_lt.mpr hs
  rw [fPos_def]; split_ifs; rfl

/-- Pointwise bound `|fPos f x s| ≤ |f x s|`. -/
theorem abs_fPos_le {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) (s : ℝ) :
    |fPos f x s| ≤ |f x s| := by
  by_cases hs : 0 < s
  · rw [fPos_of_pos f x hs]
  · rw [fPos_of_nonpos f x (not_lt.mp hs), abs_zero]; exact abs_nonneg _

/-- Continuity of `s ↦ fPos f x s` when `f x` is continuous and `f x 0 = 0`. -/
theorem continuous_fPos_snd {N : ℕ} {f : RN N → ℝ → ℝ} {x : RN N}
    (hf : Continuous (f x)) (hf0 : f x 0 = 0) : Continuous (fPos f x) := by
  have heq : fPos f x = fun s ↦ if 0 ≤ s then f x s else 0 := by
    ext s
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · rw [fPos_of_pos f x hs]; split_ifs with h <;> [rfl; exact (h hs.le).elim]
    · rw [fPos_of_nonpos f x le_rfl]; split_ifs with h <;> [exact hf0.symm; exact (h le_rfl).elim]
    · rw [fPos_of_nonpos f x hs.le]; split_ifs with h <;> [exact (not_le.mpr hs h).elim; rfl]
  rw [heq]
  exact hf.if_le continuous_const continuous_const continuous_id (fun s hs ↦ by rw [← hs, hf0])

/-- Joint continuity of `fPos f` when `f` is jointly continuous and vanishes at `s = 0`. -/
theorem continuous_fPos {N : ℕ} {f : RN N → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hf0 : ∀ x, f x 0 = 0) :
    Continuous (Function.uncurry (fPos f)) := by
  have heq : Function.uncurry (fPos f) = fun p : RN N × ℝ ↦ if 0 ≤ p.2 then f p.1 p.2 else 0 := by
    ext ⟨x, s⟩
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · rw [Function.uncurry_apply_pair, fPos_of_pos f x hs]
      split_ifs with h <;> [rfl; exact (h hs.le).elim]
    · rw [Function.uncurry_apply_pair, fPos_of_nonpos f x le_rfl]
      split_ifs with h <;> [exact (hf0 x).symm; exact (h le_rfl).elim]
    · rw [Function.uncurry_apply_pair, fPos_of_nonpos f x hs.le]
      split_ifs with h <;> [exact (not_le.mpr hs h).elim; rfl]
  rw [heq]
  exact hf.if_le continuous_const continuous_const continuous_snd
    fun ⟨x, s⟩ hs ↦ by dsimp at hs ⊢; rw [← hs, hf0 x]

/-- On `[0, ∞)`, `primitive (fPos f)` agrees with `primitive f`. -/
theorem primitive_fPos_eq_of_nonneg {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N)
    {s : ℝ} (hs : 0 ≤ s) : primitive (fPos f) x s = primitive f x s := by
  rw [primitive_def, primitive_def]
  exact intervalIntegral.integral_congr_Ioo_of_le hs fun t ht ↦ fPos_of_pos f x ht.1

/-- On `(-∞, 0]`, `primitive (fPos f)` vanishes identically. -/
theorem primitive_fPos_eq_zero_of_nonpos {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N)
    {s : ℝ} (hs : s ≤ 0) : primitive (fPos f) x s = 0 := by
  rw [primitive_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge hs] at ht
  exact fPos_of_nonpos f x ht.2

/-- Penalized nonlinearity `\tilde{f}(x, s)` clamping `f(x, s)` to `[-(1/k) V(x) s, (1/k) V(x) s]`
for `s > 0`, and `0` for `s ≤ 0`. -/
def fTilde {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (k : ℝ) (x : RN N) (s : ℝ) : ℝ :=
  if 0 < s then max (-(1 / k) * V x * s) (min (f x s) ((1 / k) * V x * s)) else 0

/-- Unfolding lemma for `Papers.arxiv_2212_13300.fTilde`. -/
theorem fTilde_def {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (k : ℝ) (x : RN N) (s : ℝ) :
    fTilde V f k x s =
      if 0 < s then max (-(1 / k) * V x * s) (min (f x s) ((1 / k) * V x * s)) else 0 := by rfl

@[simp, grind =]
theorem fTilde_of_nonpos {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (k : ℝ)
    (x : RN N) {s : ℝ} (hs : s ≤ 0) : fTilde V f k x s = 0 := by
  have hnot : ¬0 < s := not_lt.mpr hs
  rw [fTilde_def]; split_ifs; rfl

/-- Evaluation of `fTilde` for `s > 0`. -/
theorem fTilde_of_pos {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (k : ℝ)
    (x : RN N) {s : ℝ} (hs : 0 < s) :
    fTilde V f k x s = max (-(1 / k) * V x * s) (min (f x s) ((1 / k) * V x * s)) := by
  rw [fTilde_def]; split_ifs; rfl

/-- Pointwise bound `|fTilde V f k x s| ≤ |f x s|` when `0 < k` and `0 ≤ V x`. -/
theorem abs_fTilde_le_abs_f {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (s : ℝ) :
    |fTilde V f k x s| ≤ |f x s| := by
  by_cases hs : 0 < s
  · rw [fTilde_of_pos V f k x hs]
    have hm : 0 ≤ (1 / k) * V x * s := by positivity
    simpa only [neg_mul] using abs_clamp_symm_le_abs hm
  · rw [fTilde_of_nonpos V f k x (not_lt.mp hs), abs_zero]; exact abs_nonneg _

/-- Potential bound `|fTilde V f k x s| ≤ (1 / k) * V x * |s|` when `0 < k` and `0 ≤ V x`. -/
theorem abs_fTilde_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (s : ℝ) :
    |fTilde V f k x s| ≤ (1 / k) * V x * |s| := by
  by_cases hs : 0 < s
  · rw [fTilde_of_pos V f k x hs, abs_of_pos hs]
    have hm : 0 ≤ (1 / k) * V x * s := by positivity
    simpa only [neg_mul] using abs_clamp_symm_le hm
  · rw [fTilde_of_nonpos V f k x (not_lt.mp hs), abs_zero]
    positivity

/-- Continuity of `s ↦ fTilde V f k x s` when `f x` is continuous and `f x 0 = 0`. -/
theorem continuous_fTilde_snd {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} (k : ℝ)
    {x : RN N} (hf : Continuous (f x)) (hf0 : f x 0 = 0) : Continuous (fTilde V f k x) := by
  have heq : fTilde V f k x = fun s ↦
      if 0 ≤ s then max (-(1 / k) * V x * s) (min (f x s) ((1 / k) * V x * s)) else 0 := by
    ext s
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · rw [fTilde_of_pos V f k x hs]; split_ifs with h <;> [rfl; exact (h hs.le).elim]
    · rw [fTilde_of_nonpos V f k x le_rfl]
      split_ifs with h <;> [simp [hf0]; exact (h le_rfl).elim]
    · rw [fTilde_of_nonpos V f k x hs.le]
      split_ifs with h <;> [exact (not_le.mpr hs h).elim; rfl]
  rw [heq]
  have hclamp : Continuous fun s ↦
      max (-(1 / k) * V x * s) (min (f x s) ((1 / k) * V x * s)) :=
    (continuous_const.mul continuous_id).max (hf.min (continuous_const.mul continuous_id))
  exact hclamp.if_le continuous_const continuous_const continuous_id
    (fun s hs ↦ by simp [← hs, hf0])

/-! ### 3. One-sided penalized nonlinearity `penG` and its primitive `penGPrim` -/

/-- One-sided penalized nonlinearity `g(x, s)`: `fPos f x s` for `‖x‖ ≤ R` and
`fTilde V f k x s` for `‖x‖ > R`. -/
def penG {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) : ℝ :=
  if ‖x‖ ≤ R then fPos f x s else fTilde V f k x s

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penG`. -/
theorem penG_def {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) :
    penG V f R k x s = if ‖x‖ ≤ R then fPos f x s else fTilde V f k x s := by rfl

/-- Primitive $G(x, s) = \int_0^s g(x, t)\,dt$ of the one-sided penalized nonlinearity `penG`. -/
def penGPrim {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, penG V f R k x t

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penGPrim`. -/
theorem penGPrim_def {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) :
    penGPrim V f R k x s = ∫ t in (0 : ℝ)..s, penG V f R k x t := by rfl

@[simp, grind =]
theorem penGPrim_zero {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) :
    penGPrim V f R k x 0 = 0 := by
  rw [penGPrim_def, intervalIntegral.integral_same]

/-- `penG V f R k x s = 0` for all `s ≤ 0` (`(2.5)`, first line). -/
@[simp, grind =]
theorem penG_eq_zero_of_nonpos {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ)
    (x : RN N) {s : ℝ} (hs : s ≤ 0) : penG V f R k x s = 0 := by
  rw [penG_def]
  split_ifs
  · exact fPos_of_nonpos f x hs
  · exact fTilde_of_nonpos V f k x hs

/-- For `‖x‖ ≤ R`, `penG V f R k x s = fPos f x s` (`(2.5)`, second line on `s > 0`). -/
theorem penG_eq_fPos_of_le {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : ‖x‖ ≤ R) (s : ℝ) : penG V f R k x s = fPos f x s := by
  rw [penG_def]; split_ifs; rfl

/-- For `‖x‖ ≤ R` and `0 < s`, `penG V f R k x s = f x s`. -/
theorem penG_eq_f_of_le_of_pos {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) : penG V f R k x s = f x s := by
  rw [penG_eq_fPos_of_le V f k hx s, fPos_of_pos f x hs]

/-- For `R < ‖x‖`, `penG V f R k x s = fTilde V f k x s`. -/
theorem penG_eq_fTilde_of_lt {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : R < ‖x‖) (s : ℝ) : penG V f R k x s = fTilde V f k x s := by
  have hnot : ¬‖x‖ ≤ R := not_le.mpr hx
  rw [penG_def]; split_ifs; rfl

/-- Global pointwise domination `|g(x, s)| ≤ |f(x, s)|` (`(2.5)`, third line). -/
theorem abs_penG_le_abs_f {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : R < ‖x‖ → 0 ≤ V x) (s : ℝ) :
    |penG V f R k x s| ≤ |f x s| := by
  by_cases hx : ‖x‖ ≤ R
  · rw [penG_eq_fPos_of_le V f k hx s]; exact abs_fPos_le f x s
  · have hx' : R < ‖x‖ := not_le.mp hx
    rw [penG_eq_fTilde_of_lt V f k hx' s]
    exact abs_fTilde_le_abs_f hk (hV hx') s

/-- Exterior potential bound `|g(x, s)| ≤ (1 / k) V(x) |s|` for `R < ‖x‖` (`(2.5)`, fourth line). -/
theorem abs_penG_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    |penG V f R k x s| ≤ (1 / k) * V x * |s| := by
  rw [penG_eq_fTilde_of_lt V f k hx s]
  exact abs_fTilde_le_pot hk hV s

/-- On `(-∞, 0]`, `penGPrim V f R k x s = 0`. -/
theorem penGPrim_eq_zero_of_nonpos {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ)
    (x : RN N) {s : ℝ} (hs : s ≤ 0) : penGPrim V f R k x s = 0 := by
  rw [penGPrim_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge hs] at ht
  exact penG_eq_zero_of_nonpos V f R k x ht.2

/-- For `‖x‖ ≤ R` and `0 ≤ s`, `G(x, s) = F(x, s)` (`(2.6)`, first line on `s ≥ 0`). -/
theorem penGPrim_eq_primitive_of_le {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : ‖x‖ ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    penGPrim V f R k x s = primitive f x s := by
  rw [penGPrim_def, primitive_def]
  exact intervalIntegral.integral_congr_Ioo_of_le hs fun t ht ↦ penG_eq_f_of_le_of_pos V f k hx ht.1

/-- Exterior primitive bound `|G(x, s)| ≤ (1 / (2 k)) V(x) s^2` for `R < ‖x‖`. -/
theorem abs_penGPrim_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    |penGPrim V f R k x s| ≤ (1 / (2 * k)) * V x * s ^ 2 := by
  by_cases hs : s ≤ 0
  · rw [penGPrim_eq_zero_of_nonpos V f R k x hs, abs_zero]
    positivity
  · have hs0 : 0 ≤ s := (not_le.mp hs).le
    rw [penGPrim_def]
    have hcont : Continuous (fun t : ℝ ↦ (1 / k) * V x * t) :=
      continuous_const.mul continuous_id
    have hnorm_raw := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := s)
      (f := penG V f R k x) (g := fun t ↦ (1 / k) * V x * t) hs0
      (ae_of_all _ fun t ht ↦ by
        have h1 := abs_penG_le_pot (f := f) hk hV hx t
        rw [abs_of_pos ht.1] at h1
        simpa only [Real.norm_eq_abs] using h1)
      (hcont.intervalIntegrable 0 s)
    have hnorm : |∫ t in (0 : ℝ)..s, penG V f R k x t| ≤ ∫ t in (0 : ℝ)..s, (1 / k) * V x * t := by
      simpa only [Real.norm_eq_abs] using hnorm_raw
    have hint : ∫ t in (0 : ℝ)..s, (1 / k) * V x * t = (1 / (2 * k)) * V x * s ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rwa [hint] at hnorm

/-- Exterior upper bound `G(x, s) ≤ (1 / (2 k)) V(x) s^2` for `R < ‖x‖` (`(2.6)`, second line). -/
theorem penGPrim_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    penGPrim V f R k x s ≤ (1 / (2 * k)) * V x * s ^ 2 :=
  (le_abs_self _).trans (abs_penGPrim_le_pot hk hV hx s)

/-- `penG` is a Carathéodory function whenever `V` and `f` are continuous and `f x 0 = 0`. -/
theorem isCaratheodory_penG {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} (R k : ℝ)
    (hV : Continuous V) (hf : Continuous (Function.uncurry f)) (hf0 : ∀ x, f x 0 = 0) :
    IsCaratheodory N (penG V f R k) := by
  refine ⟨fun s ↦ ?_, fun x ↦ ?_⟩
  · have hm_ball : MeasurableSet {x : RN N | ‖x‖ ≤ R} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hm_f : Measurable (fun x : RN N ↦ f x s) :=
      (hf.comp (continuous_id.prodMk continuous_const)).measurable
    have hm_pos : Measurable (fun x : RN N ↦ fPos f x s) := by
      by_cases hs : 0 < s
      · simpa only [fPos_of_pos f _ hs] using hm_f
      · simp only [fPos_of_nonpos f _ (not_lt.mp hs)]; exact measurable_const
    have hm_tilde : Measurable (fun x : RN N ↦ fTilde V f k x s) := by
      by_cases hs : 0 < s
      · simp_rw [fTilde_of_pos V f k _ hs]
        have hmV : Measurable V := hV.measurable
        have hm_hi : Measurable (fun x ↦ (1 / k) * V x * s) :=
          (measurable_const.mul hmV).mul measurable_const
        have hm_lo : Measurable (fun x ↦ -(1 / k) * V x * s) :=
          (measurable_const.mul hmV).mul measurable_const
        exact hm_lo.max (hm_f.min hm_hi)
      · simp only [fTilde_of_nonpos V f k _ (not_lt.mp hs)]; exact measurable_const
    have heq : (fun x : RN N ↦ penG V f R k x s) =
        fun x ↦ if x ∈ {y : RN N | ‖y‖ ≤ R} then fPos f x s else fTilde V f k x s := by
      ext x; simp [penG_def]
    rw [heq]
    exact Measurable.ite hm_ball hm_pos hm_tilde
  · have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    by_cases hx : ‖x‖ ≤ R
    · rw [show penG V f R k x = fPos f x from funext (penG_eq_fPos_of_le V f k hx)]
      exact continuous_fPos_snd hfx (hf0 x)
    · rw [show penG V f R k x = fTilde V f k x from
          funext (penG_eq_fTilde_of_lt V f k (not_le.mp hx))]
      exact continuous_fTilde_snd k hfx (hf0 x)

/-- `penG` satisfies `(g_1)` when `R > 0`, `k > 1`, and `V ≥ 0` on `R < ‖x‖`. -/
theorem satisfiesG1_penG {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hR : 0 < R) (hk : 1 < k) (hV : ∀ x, R < ‖x‖ → 0 ≤ V x) :
    SatisfiesG1 N V (penG V f R k) R k := by
  refine ⟨hR, hk, ?_⟩
  filter_upwards [ae_norm_ne hR] with x hne_x hx_ge s
  have hx_gt : R < ‖x‖ := lt_of_le_of_ne hx_ge hne_x.symm
  exact abs_penG_le_pot (lt_trans zero_lt_one hk) (hV x hx_gt) hx_gt s

/-- `penG` satisfies `(g_2)` whenever `f` satisfies `(f_2)`, `0 < k`, and `V ≥ 0` on `R < ‖x‖`. -/
theorem satisfiesG2_penG {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ}
    (hk : 0 < k) (hV : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    SatisfiesG2 N (penG V f R k) a₁ a₂ p := by
  rcases hf2 with ⟨ha₁, ha₂, hp2, hpN, hbd⟩
  refine ⟨ha₁, ha₂.le, hp2, hpN, ae_of_all _ fun x s ↦ ?_⟩
  exact (abs_penG_le_abs_f hk (hV x) s).trans (hbd x s)

/-- Derivative of `s ↦ penGPrim V f R k x s` when `f x` is continuous and `f x 0 = 0`. -/
theorem hasDerivAt_penGPrim {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} (R k : ℝ)
    {x : RN N} (hf : Continuous (f x)) (hf0 : f x 0 = 0) (s : ℝ) :
    HasDerivAt (penGPrim V f R k x) (penG V f R k x s) s := by
  have hgcont : Continuous (penG V f R k x) := by
    by_cases hx : ‖x‖ ≤ R
    · rw [show penG V f R k x = fPos f x from funext (penG_eq_fPos_of_le V f k hx)]
      exact continuous_fPos_snd hf hf0
    · rw [show penG V f R k x = fTilde V f k x from
          funext (penG_eq_fTilde_of_lt V f k (not_le.mp hx))]
      exact continuous_fTilde_snd k hf hf0
  have heq : penGPrim V f R k x = fun u ↦ ∫ t in (0 : ℝ)..u, penG V f R k x t :=
    funext (penGPrim_def V f R k x)
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (hgcont.intervalIntegrable 0 s) (hgcont.stronglyMeasurableAtFilter volume (𝓝 s))
    hgcont.continuousAt

/-- Recovery of `f`: if `0 ≤ s`, `f x 0 = 0`, and `R < ‖x‖ → |f x s| ≤ (1 / k) V x s`, then
`penG V f R k x s = f x s`. -/
theorem penG_eq_f_of_nonneg_of_bound {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    {x : RN N} {s : ℝ} (hs : 0 ≤ s) (hf0 : f x 0 = 0)
    (hbd : R < ‖x‖ → |f x s| ≤ (1 / k) * V x * s) :
    penG V f R k x s = f x s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [penG_eq_zero_of_nonpos V f R k x le_rfl, hf0]
  · by_cases hx : ‖x‖ ≤ R
    · exact penG_eq_f_of_le_of_pos V f k hx hs_pos
    · have hx' : R < ‖x‖ := not_le.mp hx
      rw [penG_eq_fTilde_of_lt V f k hx' s, fTilde_of_pos V f k x hs_pos]
      simpa only [neg_mul] using clamp_symm_eq_self (hbd hx')

/-! ### 4. Odd penalized nonlinearity `penGOdd` and primitive `penGOddPrim` -/

/-- Odd penalized nonlinearity `\hat{g}(x, s)`: `f(x, s)` for `‖x‖ ≤ R`, and `f(x, s)` clamped to
`[-(1/k) V(x) |s|, (1/k) V(x) |s|]` for `‖x‖ > R`. -/
def penGOdd {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) : ℝ :=
  if ‖x‖ ≤ R then f x s else max (-(1 / k) * V x * |s|) (min (f x s) ((1 / k) * V x * |s|))

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penGOdd`. -/
theorem penGOdd_def {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) :
    penGOdd V f R k x s =
      if ‖x‖ ≤ R then f x s
      else max (-(1 / k) * V x * |s|) (min (f x s) ((1 / k) * V x * |s|)) := by rfl

/-- Primitive $\hat{G}(x, s) = \int_0^s \hat{g}(x, t)\,dt$ of the odd penalized nonlinearity
`penGOdd`. -/
def penGOddPrim {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, penGOdd V f R k x t

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penGOddPrim`. -/
theorem penGOddPrim_def {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N)
    (s : ℝ) : penGOddPrim V f R k x s = ∫ t in (0 : ℝ)..s, penGOdd V f R k x t := by rfl

@[simp, grind =]
theorem penGOddPrim_zero {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) (x : RN N) :
    penGOddPrim V f R k x 0 = 0 := by
  rw [penGOddPrim_def, intervalIntegral.integral_same]

/-- For `‖x‖ ≤ R`, `penGOdd V f R k x s = f x s` (`(5.1)`, first line). -/
theorem penGOdd_eq_f_of_le {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : ‖x‖ ≤ R) (s : ℝ) : penGOdd V f R k x s = f x s := by
  rw [penGOdd_def]; split_ifs; rfl

/-- For `R < ‖x‖`, `penGOdd` equals the symmetric clamp of `f(x, s)` by `(1/k) V(x) |s|`. -/
theorem penGOdd_eq_clamp_of_lt {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : R < ‖x‖) (s : ℝ) :
    penGOdd V f R k x s = max (-(1 / k) * V x * |s|) (min (f x s) ((1 / k) * V x * |s|)) := by
  have hnot : ¬‖x‖ ≤ R := not_le.mpr hx
  rw [penGOdd_def]; split_ifs; rfl

/-- Global pointwise domination `|\hat{g}(x, s)| ≤ |f(x, s)|` (`(5.1)`, second line). -/
theorem abs_penGOdd_le_abs_f {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : R < ‖x‖ → 0 ≤ V x) (s : ℝ) :
    |penGOdd V f R k x s| ≤ |f x s| := by
  by_cases hx : ‖x‖ ≤ R
  · rw [penGOdd_eq_f_of_le V f k hx s]
  · have hx' : R < ‖x‖ := not_le.mp hx
    rw [penGOdd_eq_clamp_of_lt V f k hx' s]
    have hm : 0 ≤ (1 / k) * V x * |s| :=
      mul_nonneg (mul_nonneg (one_div_pos.mpr hk).le (hV hx')) (abs_nonneg s)
    simpa only [neg_mul] using abs_clamp_symm_le_abs hm

/-- Exterior bound `|\hat{g}(x, s)| ≤ (1 / k) V(x) |s|` for `R < ‖x‖` (`(5.1)`, third line). -/
theorem abs_penGOdd_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    |penGOdd V f R k x s| ≤ (1 / k) * V x * |s| := by
  rw [penGOdd_eq_clamp_of_lt V f k hx s]
  have hm : 0 ≤ (1 / k) * V x * |s| := by positivity
  simpa only [neg_mul] using abs_clamp_symm_le hm

/-- For `‖x‖ ≤ R`, `\hat{G}(x, s) = F(x, s)` (`(5.2)`, first line). -/
theorem penGOddPrim_eq_primitive_of_le {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) {R : ℝ} (k : ℝ)
    {x : RN N} (hx : ‖x‖ ≤ R) (s : ℝ) :
    penGOddPrim V f R k x s = primitive f x s := by
  rw [penGOddPrim_def, primitive_def]
  exact intervalIntegral.integral_congr fun t _ ↦ penGOdd_eq_f_of_le V f k hx t

/-- Exterior bound `|\hat{G}(x, s)| ≤ (1 / (2 k)) V(x) s^2` for `R < ‖x‖`. -/
theorem abs_penGOddPrim_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    |penGOddPrim V f R k x s| ≤ (1 / (2 * k)) * V x * s ^ 2 := by
  have hint_bound : ∀ g : ℝ → ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ →
      (∀ t ∈ Ioc 0 t₀, |g t| ≤ (1 / k) * V x * t) →
      |∫ t in (0 : ℝ)..t₀, g t| ≤ (1 / (2 * k)) * V x * t₀ ^ 2 := by
    intro g t₀ ht₀ hgt
    have hcont : Continuous (fun t : ℝ ↦ (1 / k) * V x * t) :=
      continuous_const.mul continuous_id
    have hnorm_raw := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := t₀)
      (f := g) (g := fun t ↦ (1 / k) * V x * t) ht₀
      (ae_of_all _ fun t ht ↦ by simpa only [Real.norm_eq_abs] using hgt t ht)
      (hcont.intervalIntegrable 0 t₀)
    have hnorm : |∫ t in (0 : ℝ)..t₀, g t| ≤ ∫ t in (0 : ℝ)..t₀, (1 / k) * V x * t := by
      simpa only [Real.norm_eq_abs] using hnorm_raw
    have hint : ∫ t in (0 : ℝ)..t₀, (1 / k) * V x * t = (1 / (2 * k)) * V x * t₀ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rwa [hint] at hnorm
  by_cases hs : 0 ≤ s
  · rw [penGOddPrim_def]
    exact hint_bound (penGOdd V f R k x) s hs fun t ht ↦ by
      simpa only [abs_of_pos ht.1] using abs_penGOdd_le_pot (f := f) hk hV hx t
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (lt_of_not_ge hs).le
    rw [penGOddPrim_def, intervalIntegral_zero_neg_pen (penGOdd V f R k x) s, abs_neg]
    have hbd := hint_bound (fun t ↦ penGOdd V f R k x (-t)) (-s) hs' fun t ht ↦ by
      simpa only [abs_neg, abs_of_pos ht.1] using abs_penGOdd_le_pot (f := f) hk hV hx (-t)
    simpa only [neg_sq] using hbd

/-- Exterior upper bound `\hat{G}(x, s) ≤ (1 / (2 k)) V(x) s^2` for `R < ‖x‖`
(`(5.2)`, second line). -/
theorem penGOddPrim_le_pot {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    penGOddPrim V f R k x s ≤ (1 / (2 * k)) * V x * s ^ 2 :=
  (le_abs_self _).trans (abs_penGOddPrim_le_pot hk hV hx s)

/-- Oddness of `penGOdd` in `s` when `f` satisfies `(f_4)`, `k > 0`, and `V ≥ 0` on `R < ‖x‖`. -/
theorem penGOdd_neg {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hf4 : SatisfiesF4 N f) (hk : 0 < k) {x : RN N} (hV : R < ‖x‖ → 0 ≤ V x) (s : ℝ) :
    penGOdd V f R k x (-s) = -penGOdd V f R k x s := by
  by_cases hx : ‖x‖ ≤ R
  · rw [penGOdd_eq_f_of_le V f k hx (-s), penGOdd_eq_f_of_le V f k hx s, hf4 x s]
  · have hx' : R < ‖x‖ := not_le.mp hx
    rw [penGOdd_eq_clamp_of_lt V f k hx' (-s), penGOdd_eq_clamp_of_lt V f k hx' s,
       abs_neg, hf4 x s]
    have hm : 0 ≤ (1 / k) * V x * |s| :=
      mul_nonneg (mul_nonneg (one_div_pos.mpr hk).le (hV hx')) (abs_nonneg s)
    simpa only [neg_mul] using clamp_symm_neg hm

/-- On `[0, ∞)`, `penGOdd` agrees with `penG` when `f` satisfies `(f_4)`. -/
theorem penGOdd_eq_penG_of_nonneg {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} (R k : ℝ)
    (hf4 : SatisfiesF4 N f) (x : RN N) {s : ℝ} (hs : 0 ≤ s) :
    penGOdd V f R k x s = penG V f R k x s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [penG_eq_zero_of_nonpos V f R k x le_rfl]
    by_cases hx : ‖x‖ ≤ R
    · rw [penGOdd_eq_f_of_le V f k hx 0, hf4.map_zero x]
    · rw [penGOdd_eq_clamp_of_lt V f k (not_le.mp hx) 0]
      simp [hf4.map_zero x]
  · by_cases hx : ‖x‖ ≤ R
    · rw [penGOdd_eq_f_of_le V f k hx s, penG_eq_f_of_le_of_pos V f k hx hs_pos]
    · have hx' : R < ‖x‖ := not_le.mp hx
      rw [penGOdd_eq_clamp_of_lt V f k hx' s, penG_eq_fTilde_of_lt V f k hx' s,
        fTilde_of_pos V f k x hs_pos, abs_of_pos hs_pos]

/-- Evenness of `penGOddPrim` in `s` when `f` satisfies `(f_4)`, `k > 0`, and `V ≥ 0` on
`R < ‖x‖`. -/
theorem penGOddPrim_even {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hf4 : SatisfiesF4 N f) (hk : 0 < k) {x : RN N} (hV : R < ‖x‖ → 0 ≤ V x) (s : ℝ) :
    penGOddPrim V f R k x (-s) = penGOddPrim V f R k x s := by
  rw [penGOddPrim_def, penGOddPrim_def]
  have hc := intervalIntegral.integral_comp_neg (a := 0) (b := s) (penGOdd V f R k x)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at hc
  have hneg : ∫ t in (0 : ℝ)..s, penGOdd V f R k x (-t) =
      -∫ t in (0 : ℝ)..s, penGOdd V f R k x t := by
    simp_rw [penGOdd_neg hf4 hk hV, intervalIntegral.integral_neg]
  linarith

/-- `penGOdd` is a Carathéodory function whenever `V` and `f` are continuous. -/
theorem isCaratheodory_penGOdd {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} (R k : ℝ)
    (hV : Continuous V) (hf : Continuous (Function.uncurry f)) :
    IsCaratheodory N (penGOdd V f R k) := by
  refine ⟨fun s ↦ ?_, fun x ↦ ?_⟩
  · have hm_ball : MeasurableSet {x : RN N | ‖x‖ ≤ R} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hm_f : Measurable (fun x : RN N ↦ f x s) :=
      (hf.comp (continuous_id.prodMk continuous_const)).measurable
    have hmV : Measurable V := hV.measurable
    have hm_hi : Measurable (fun x ↦ (1 / k) * V x * |s|) :=
      (measurable_const.mul hmV).mul measurable_const
    have hm_lo : Measurable (fun x ↦ -(1 / k) * V x * |s|) :=
      (measurable_const.mul hmV).mul measurable_const
    have heq : (fun x : RN N ↦ penGOdd V f R k x s) =
        fun x ↦ if x ∈ {y : RN N | ‖y‖ ≤ R} then f x s
          else max (-(1 / k) * V x * |s|) (min (f x s) ((1 / k) * V x * |s|)) := by
      ext x; simp [penGOdd_def]
    rw [heq]
    exact Measurable.ite hm_ball hm_f (hm_lo.max (hm_f.min hm_hi))
  · have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    by_cases hx : ‖x‖ ≤ R
    · rwa [show penGOdd V f R k x = f x from funext (penGOdd_eq_f_of_le V f k hx)]
    · have heq : penGOdd V f R k x = fun s ↦
          max (-(1 / k) * V x * |s|) (min (f x s) ((1 / k) * V x * |s|)) :=
        funext (penGOdd_eq_clamp_of_lt V f k (not_le.mp hx))
      rw [heq]
      exact (continuous_const.mul continuous_abs).max
        (hfx.min (continuous_const.mul continuous_abs))

/-- `penGOdd` satisfies `(g_1)` when `R > 0`, `k > 1`, and `V ≥ 0` on `R < ‖x‖`. -/
theorem satisfiesG1_penGOdd {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    (hR : 0 < R) (hk : 1 < k) (hV : ∀ x, R < ‖x‖ → 0 ≤ V x) :
    SatisfiesG1 N V (penGOdd V f R k) R k := by
  refine ⟨hR, hk, ?_⟩
  filter_upwards [ae_norm_ne hR] with x hne_x hx_ge s
  have hx_gt : R < ‖x‖ := lt_of_le_of_ne hx_ge hne_x.symm
  exact abs_penGOdd_le_pot (lt_trans zero_lt_one hk) (hV x hx_gt) hx_gt s

/-- `penGOdd` satisfies `(g_2)` whenever `f` satisfies `(f_2)`, `0 < k`, and `V ≥ 0` on
`R < ‖x‖`. -/
theorem satisfiesG2_penGOdd {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ}
    (hk : 0 < k) (hV : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    SatisfiesG2 N (penGOdd V f R k) a₁ a₂ p := by
  rcases hf2 with ⟨ha₁, ha₂, hp2, hpN, hbd⟩
  refine ⟨ha₁, ha₂.le, hp2, hpN, ae_of_all _ fun x s ↦ ?_⟩
  exact (abs_penGOdd_le_abs_f hk (hV x) s).trans (hbd x s)

/-- Derivative of `s ↦ penGOddPrim V f R k x s` when `f x` is continuous. -/
theorem hasDerivAt_penGOddPrim {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} (R k : ℝ)
    {x : RN N} (hf : Continuous (f x)) (s : ℝ) :
    HasDerivAt (penGOddPrim V f R k x) (penGOdd V f R k x s) s := by
  have hgcont : Continuous (penGOdd V f R k x) := by
    by_cases hx : ‖x‖ ≤ R
    · rwa [show penGOdd V f R k x = f x from funext (penGOdd_eq_f_of_le V f k hx)]
    · have heq : penGOdd V f R k x = fun t ↦
          max (-(1 / k) * V x * |t|) (min (f x t) ((1 / k) * V x * |t|)) :=
        funext (penGOdd_eq_clamp_of_lt V f k (not_le.mp hx))
      rw [heq]
      exact (continuous_const.mul continuous_abs).max (hf.min (continuous_const.mul continuous_abs))
  have heq : penGOddPrim V f R k x = fun u ↦ ∫ t in (0 : ℝ)..u, penGOdd V f R k x t :=
    funext (penGOddPrim_def V f R k x)
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (hgcont.intervalIntegrable 0 s) (hgcont.stronglyMeasurableAtFilter volume (𝓝 s))
    hgcont.continuousAt

/-- Recovery of `f` for `penGOdd`: if `R < ‖x‖ → |f x s| ≤ (1 / k) V x |s|`, then
`penGOdd V f R k x s = f x s`. -/
theorem penGOdd_eq_f_of_bound {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R k : ℝ}
    {x : RN N} {s : ℝ} (hbd : R < ‖x‖ → |f x s| ≤ (1 / k) * V x * |s|) :
    penGOdd V f R k x s = f x s := by
  by_cases hx : ‖x‖ ≤ R
  · exact penGOdd_eq_f_of_le V f k hx s
  · have hx' : R < ‖x‖ := not_le.mp hx
    rw [penGOdd_eq_clamp_of_lt V f k hx' s]
    simpa only [neg_mul] using clamp_symm_eq_self (hbd hx')

/-! ### 5. Unified penalized Ambrosetti--Rabinowitz lower bound -/

/-- Unified exterior Ambrosetti--Rabinowitz lower bound:
from `|g(x, s)| ≤ (1/k) V(x) |s|` and `G(x, s) ≤ (1/(2k)) V(x) s^2`,
`(1 / θ) g(x, s) s - G(x, s) ≥ -((θ + 2) / (2 θ k)) V(x) s^2`. -/
theorem ar_penalized_lower_bound {N : ℕ} {V : RN N → ℝ} {g G : RN N → ℝ → ℝ} {θ k : ℝ}
    (hθ : 0 < θ) (hk : 0 < k) {x : RN N} (s : ℝ)
    (hg : |g x s| ≤ (1 / k) * V x * |s|) (hG : G x s ≤ (1 / (2 * k)) * V x * s ^ 2) :
    -((θ + 2) / (2 * θ * k)) * V x * s ^ 2 ≤ (1 / θ) * g x s * s - G x s := by
  have h1 : -((1 / (θ * k)) * V x * s ^ 2) ≤ (1 / θ) * g x s * s := by
    have hgs : -(1 / k * V x * s ^ 2) ≤ g x s * s := by
      have h_abs : |g x s * s| ≤ (1 / k) * V x * s ^ 2 := by
        rw [abs_mul]
        calc
          |g x s| * |s| ≤ ((1 / k) * V x * |s|) * |s| :=
            mul_le_mul_of_nonneg_right hg (abs_nonneg s)
          _ = (1 / k) * V x * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      exact neg_le_of_abs_le h_abs
    have hmul := mul_le_mul_of_nonneg_left hgs (one_div_pos.mpr hθ).le
    have hlhs : (1 / θ) * -(1 / k * V x * s ^ 2) = -((1 / (θ * k)) * V x * s ^ 2) := by ring
    have hrhs : (1 / θ) * (g x s * s) = (1 / θ) * g x s * s := by ring
    rwa [hlhs, hrhs] at hmul
  have hcomb : -((1 / (θ * k)) * V x * s ^ 2) - (1 / (2 * k)) * V x * s ^ 2 ≤
      (1 / θ) * g x s * s - G x s := sub_le_sub h1 hG
  have hcoeff : -((θ + 2) / (2 * θ * k)) * V x * s ^ 2 =
      -((1 / (θ * k)) * V x * s ^ 2) - (1 / (2 * k)) * V x * s ^ 2 := by
    field_simp [hθ.ne', hk.ne']
    ring
  linarith

/-- Exterior penalized lower bound specialized to `penG` and `penGPrim` (`‖x‖ > R`). -/
theorem ar_penG_lower_bound {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R θ k : ℝ}
    (hθ : 0 < θ) (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    -((θ + 2) / (2 * θ * k)) * V x * s ^ 2 ≤
      (1 / θ) * penG V f R k x s * s - penGPrim V f R k x s :=
  ar_penalized_lower_bound hθ hk s
    (abs_penG_le_pot hk hV hx s) (penGPrim_le_pot hk hV hx s)

/-- Exterior penalized lower bound specialized to `penGOdd` and `penGOddPrim` (`‖x‖ > R`). -/
theorem ar_penGOdd_lower_bound {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R θ k : ℝ}
    (hθ : 0 < θ) (hk : 0 < k) {x : RN N} (hV : 0 ≤ V x) (hx : R < ‖x‖) (s : ℝ) :
    -((θ + 2) / (2 * θ * k)) * V x * s ^ 2 ≤
      (1 / θ) * penGOdd V f R k x s * s - penGOddPrim V f R k x s :=
  ar_penalized_lower_bound hθ hk s
    (abs_penGOdd_le_pot hk hV hx s) (penGOddPrim_le_pot hk hV hx s)

/-- Coercivity combination for `k = penK θ` (`2 < θ`):
`((θ - 2) / (2 θ)) V(x) s^2 + ((1 / θ) g(x, s) s - G(x, s)) ≥ ((θ - 2)^2 / (4 θ^2)) V(x) s^2`. -/
theorem ar_penalized_coercive_step {N : ℕ} {V : RN N → ℝ} {g G : RN N → ℝ → ℝ} {θ : ℝ}
    (hθ : 2 < θ) {x : RN N} (s : ℝ)
    (hg : |g x s| ≤ (1 / penK θ) * V x * |s|)
    (hG : G x s ≤ (1 / (2 * penK θ)) * V x * s ^ 2) :
    ((θ - 2) ^ 2 / (4 * θ ^ 2)) * V x * s ^ 2 ≤
      ((θ - 2) / (2 * θ)) * V x * s ^ 2 + ((1 / θ) * g x s * s - G x s) := by
  have hθ0 : 0 < θ := lt_trans (by norm_num) hθ
  have hlb := ar_penalized_lower_bound hθ0 (penK_pos hθ) s hg hG
  have hcoeff := penK_ar_coeff_eq hθ
  have heq : ((θ - 2) ^ 2 / (4 * θ ^ 2)) * V x * s ^ 2 =
      ((θ - 2) / (2 * θ)) * V x * s ^ 2 - ((θ + 2) / (2 * θ * penK θ)) * V x * s ^ 2 := by
    rw [← hcoeff]; ring
  linarith

end Papers.arxiv_2212_13300

end
