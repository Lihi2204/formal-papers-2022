module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Log-Convexity and Higher-Order Logarithmic Remainder Ratios

This module develops the real-analytic log-convexity and higher-order logarithmic Taylor remainder
machinery underlying universal-gambling confidence sequences in `arXiv:2207.12382`, proved under
standard Lean axioms:

1. **Positive real log-convexity (`IsLogConvexOn`)**: defines log-convexity of strictly positive
   real-valued functions on convex subsets of a real module, proves convexity and quasiconvexity
   (hence convexity of strict and non-strict sublevel sets), closure under positive scalar
   multiplication, pointwise products, binary sums via weighted AM-GM / Hölder's inequality, and
   finite positively weighted sums, together with log-convexity of
   `m ↦ m ^ (-x) * (1 - m) ^ (-(t - x))` on `(0, 1)`.
2. **Higher-order logarithmic remainder ratio (`logRemainderRatio`)**: defines the continuous
   extension `f_ℓ(t)` of the order-`ℓ` Taylor remainder ratio of `log(1 + t)` on `(-1, ∞)`,
   derives its exact integral representation `-ℓ * ∫ u in 0..1, u ^ (ℓ - 1) / (1 + t * u)`,
   establishes continuity, strict monotonicity, the `ℓ = 2` specialization, the punctured
   derivative formula for `t ≠ 0`, the derivative `ℓ / (ℓ + 1)` at `t = 0`, and the disproof of
   the unpunctured derivative formula at `t = 0`.

## Main declarations

* `Papers.arxiv_2207_12382.IsLogConvexOn`,
  `Papers.arxiv_2207_12382.IsLogConvexOn.convexOn`,
  `Papers.arxiv_2207_12382.IsLogConvexOn.quasiconvexOn`,
  `Papers.arxiv_2207_12382.IsLogConvexOn.add`,
  `Papers.arxiv_2207_12382.IsLogConvexOn.sum`,
  `Papers.arxiv_2207_12382.isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg`
* `Papers.arxiv_2207_12382.logRemainderRatio`,
  `Papers.arxiv_2207_12382.logRemainderRatio_eq_integral`,
  `Papers.arxiv_2207_12382.continuousOn_logRemainderRatio`,
  `Papers.arxiv_2207_12382.strictMonoOn_logRemainderRatio`,
  `Papers.arxiv_2207_12382.fan_grama_liu_log_ratio_continuousOn_and_strictMonoOn`,
  `Papers.arxiv_2207_12382.hasDerivAt_logRemainderRatio`,
  `Papers.arxiv_2207_12382.hasDerivAt_logRemainderRatio_zero`,
  `Papers.arxiv_2207_12382.deriv_logRemainderRatio_zero_ne_formula`

## Source correspondence (`arXiv:2207.12382`)

* `main_text.tex` line 474 — `IsLogConvexOn`, `IsLogConvexOn.quasiconvexOn`,
  `IsLogConvexOn.convex_lt`
* `\label{lem:log_convexity}` (`appendix.tex:4–9`) —
  `isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg`
* `\label{lem:sum_preserves_log_convexity}` (`appendix.tex:11–24`) —
  `IsLogConvexOn.add`, `IsLogConvexOn.sum`
* Fan–Grama–Liu eq. 4.10 (`appendix.tex:30–32`) —
  `fan_grama_liu_log_ratio_continuousOn_and_strictMonoOn`
* `\label{lem:monotone}` (`appendix.tex:34–44`) — `logRemainderRatio`,
  `continuousOn_logRemainderRatio`, `strictMonoOn_logRemainderRatio`
* `\label{lem:derivative}` (`appendix.tex:47–53`) — `hasDerivAt_logRemainderRatio`,
  `deriv_logRemainderRatio`, `hasDerivAt_logRemainderRatio_zero`

## Formalization Notes (`arXiv:2207.12382`)

* **`\label{lem:derivative}` (`appendix.tex:49–52`)**: the derivative formula
  `f_ℓ'(t) = -(ℓ / t) * (f_ℓ(t) + 1 / (1 + t))` holds on `(-1, ∞) \ {0}`, whereas at `t = 0`
  both `t = 0` and `f_ℓ(0) + 1 / (1 + 0) = 0` vanish while `f_ℓ'(0) = ℓ / (ℓ + 1) > 0`
  (`hasDerivAt_logRemainderRatio_zero`, `deriv_logRemainderRatio_zero_ne_formula`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_12382

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Section 1: Positive Real Log-Convexity -/

section LogConvexity

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `f` on a subset `s` of a real module `E` is log-convex on `s` if `s` is
convex, `f` is strictly positive on `s`, and `x ↦ Real.log (f x)` is convex on `s`. -/
def IsLogConvexOn (s : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ (∀ x ∈ s, 0 < f x) ∧ ConvexOn ℝ s (fun x ↦ Real.log (f x))

/-- Unfolded characterization of `IsLogConvexOn`. -/
theorem isLogConvexOn_def (s : Set E) (f : E → ℝ) :
    IsLogConvexOn s f ↔
      Convex ℝ s ∧ (∀ x ∈ s, 0 < f x) ∧ ConvexOn ℝ s (fun x ↦ Real.log (f x)) :=
  Iff.rfl

@[simp, grind =]
theorem isLogConvexOn_iff {s : Set E} {f : E → ℝ} :
    IsLogConvexOn s f ↔
      Convex ℝ s ∧ (∀ x ∈ s, 0 < f x) ∧ ConvexOn ℝ s (fun x ↦ Real.log (f x)) :=
  Iff.rfl

namespace IsLogConvexOn

variable {s t : Set E} {f g : E → ℝ}

/-- The domain of a log-convex function is convex. -/
theorem convex (hf : IsLogConvexOn s f) : Convex ℝ s := hf.1

/-- A function that is log-convex on `s` is strictly positive at every point of `s`. -/
theorem pos (hf : IsLogConvexOn s f) {x : E} (hx : x ∈ s) : 0 < f x := hf.2.1 x hx

/-- A function that is log-convex on `s` is nonnegative at every point of `s`. -/
theorem nonneg (hf : IsLogConvexOn s f) {x : E} (hx : x ∈ s) : 0 ≤ f x := (hf.pos hx).le

/-- The logarithm of a log-convex function on `s` is convex on `s`. -/
theorem convexOn_log (hf : IsLogConvexOn s f) : ConvexOn ℝ s (fun x ↦ Real.log (f x)) := hf.2.2

/-- Restriction of a log-convex function to a convex subset remains log-convex. -/
theorem subset (hf : IsLogConvexOn s f) (hts : t ⊆ s) (ht : Convex ℝ t) : IsLogConvexOn t f :=
  ⟨ht, fun x hx ↦ hf.2.1 x (hts hx), hf.convexOn_log.subset hts ht⟩

/-- Congruence of `IsLogConvexOn` under pointwise equality on `s`. -/
theorem congr (hf : IsLogConvexOn s f) (hfg : EqOn f g s) : IsLogConvexOn s g :=
  ⟨hf.convex, fun x hx ↦ hfg hx ▸ hf.2.1 x hx,
    hf.convexOn_log.congr (fun x hx ↦ by simp only [hfg hx])⟩

/-- Multiplicative Jensen inequality for a log-convex function: for `x, y ∈ s` and `0 ≤ a, b` with
`a + b = 1`, `f (a • x + b • y) ≤ f x ^ a * f y ^ b`. -/
theorem apply_le_rpow_mul_rpow (hf : IsLogConvexOn s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ f x ^ a * f y ^ b := by
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hlog := hf.convexOn_log.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hlog
  calc f (a • x + b • y)
      = Real.exp (Real.log (f (a • x + b • y))) := (Real.exp_log (hf.pos hxy)).symm
    _ ≤ Real.exp (a * Real.log (f x) + b * Real.log (f y)) := Real.exp_le_exp.mpr hlog
    _ = f x ^ a * f y ^ b := by
      rw [Real.exp_add, mul_comm a, mul_comm b, ← Real.rpow_def_of_pos (hf.pos hx),
        ← Real.rpow_def_of_pos (hf.pos hy)]

/-- Every log-convex function on `s` is convex on `s`. -/
theorem convexOn (hf : IsLogConvexOn s f) : ConvexOn ℝ s f :=
  ⟨hf.convex, fun _ hx _ hy _ _ ha hb hab ↦ (hf.apply_le_rpow_mul_rpow hx hy ha hb hab).trans
    (Real.geom_mean_le_arith_mean2_weighted ha hb (hf.nonneg hx) (hf.nonneg hy) hab)⟩

/-- Every log-convex function on `s` is quasiconvex on `s`. -/
theorem quasiconvexOn (hf : IsLogConvexOn s f) : QuasiconvexOn ℝ s f := hf.convexOn.quasiconvexOn

/-- Every strict sublevel set `{x ∈ s | f x < c}` of a log-convex function on `s` is convex. -/
theorem convex_lt (hf : IsLogConvexOn s f) (c : ℝ) : Convex ℝ {x ∈ s | f x < c} :=
  hf.quasiconvexOn.convex_lt c

/-- Every non-strict sublevel set `{x ∈ s | f x ≤ c}` of a log-convex function on `s` is convex. -/
theorem convex_le (hf : IsLogConvexOn s f) (c : ℝ) : Convex ℝ {x ∈ s | f x ≤ c} :=
  hf.quasiconvexOn c

/-- Scaling a log-convex function by a strictly positive constant preserves log-convexity. -/
theorem const_mul (hf : IsLogConvexOn s f) {c : ℝ} (hc : 0 < c) :
    IsLogConvexOn s (fun x ↦ c * f x) :=
  ⟨hf.convex, fun x hx ↦ mul_pos hc (hf.2.1 x hx),
    ((convexOn_const (Real.log c) hf.convex).add hf.convexOn_log).congr fun x hx ↦
      (Real.log_mul hc.ne' (hf.2.1 x hx).ne').symm⟩

/-- Pointwise product of two log-convex functions on `s` is log-convex on `s`. -/
theorem mul (hf : IsLogConvexOn s f) (hg : IsLogConvexOn s g) :
    IsLogConvexOn s (fun x ↦ f x * g x) :=
  ⟨hf.convex, fun x hx ↦ mul_pos (hf.2.1 x hx) (hg.2.1 x hx),
    (hf.convexOn_log.add hg.convexOn_log).congr fun x hx ↦
      (Real.log_mul (hf.2.1 x hx).ne' (hg.2.1 x hx).ne').symm⟩

end IsLogConvexOn

/-- Characterization of `IsLogConvexOn` via the multiplicative geometric-mean inequality
`f (a • x + b • y) ≤ f x ^ a * f y ^ b`. -/
theorem isLogConvexOn_iff_le_rpow_mul_rpow {s : Set E} {f : E → ℝ} :
    IsLogConvexOn s f ↔ Convex ℝ s ∧ (∀ x ∈ s, 0 < f x) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ f x ^ a * f y ^ b := by
  refine ⟨fun hf ↦ ⟨hf.convex, hf.2.1, fun x hx y hy a b ha hb hab ↦
    hf.apply_le_rpow_mul_rpow hx hy ha hb hab⟩, fun ⟨hs, hpos, hle⟩ ↦ ⟨hs, hpos, hs, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  have hlog := Real.log_le_log (hpos _ (hs hx hy ha hb hab)) (hle x hx y hy a b ha hb hab)
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x hx) a).ne'
      (Real.rpow_pos_of_pos (hpos y hy) b).ne',
    Real.log_rpow (hpos x hx), Real.log_rpow (hpos y hy)] at hlog
  simpa only [smul_eq_mul] using hlog

/-- A strictly positive constant function on a convex set is log-convex. -/
theorem isLogConvexOn_const {s : Set E} (hs : Convex ℝ s) {c : ℝ} (hc : 0 < c) :
    IsLogConvexOn s (fun _ ↦ c) :=
  ⟨hs, fun _ _ ↦ hc, convexOn_const (Real.log c) hs⟩

/-- Pointwise sum of two log-convex functions on `s` is log-convex on `s`, proved via the two-term
Hölder / weighted AM-GM inequality
`f(x)^a f(y)^b + g(x)^a g(y)^b ≤ (f(x) + g(x))^a (f(y) + g(y))^b`. -/
theorem IsLogConvexOn.add {s : Set E} {f g : E → ℝ} (hf : IsLogConvexOn s f)
    (hg : IsLogConvexOn s g) : IsLogConvexOn s (fun x ↦ f x + g x) := by
  refine isLogConvexOn_iff_le_rpow_mul_rpow.mpr
    ⟨hf.convex, fun x hx ↦ add_pos (hf.2.1 x hx) (hg.2.1 x hx), ?_⟩
  intro x hx y hy a b ha hb hab
  have hfx := hf.pos hx; have hfy := hf.pos hy
  have hgx := hg.pos hx; have hgy := hg.pos hy
  have hAx : 0 < f x + g x := add_pos hfx hgx
  have hAy : 0 < f y + g y := add_pos hfy hgy
  have hAB : 0 < (f x + g x) ^ a * (f y + g y) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hAx a) (Real.rpow_pos_of_pos hAy b)
  have h₁ := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg hfx.le hAx.le) (div_nonneg hfy.le hAy.le) hab
  have h₂ := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg hgx.le hAx.le) (div_nonneg hgy.le hAy.le) hab
  have hsum := add_le_add h₁ h₂
  rw [Real.div_rpow hfx.le hAx.le, Real.div_rpow hfy.le hAy.le, Real.div_rpow hgx.le hAx.le,
    Real.div_rpow hgy.le hAy.le, div_mul_div_comm, div_mul_div_comm, ← add_div] at hsum
  have hrhs : a * (f x / (f x + g x)) + b * (f y / (f y + g y)) +
      (a * (g x / (f x + g x)) + b * (g y / (f y + g y))) = 1 := by
    calc a * (f x / (f x + g x)) + b * (f y / (f y + g y)) +
          (a * (g x / (f x + g x)) + b * (g y / (f y + g y)))
        = a * ((f x + g x) / (f x + g x)) + b * ((f y + g y) / (f y + g y)) := by ring
      _ = a * 1 + b * 1 := by rw [div_self hAx.ne', div_self hAy.ne']
      _ = 1 := by linarith
  rw [hrhs, div_le_iff₀ hAB, one_mul] at hsum
  exact (add_le_add (hf.apply_le_rpow_mul_rpow hx hy ha hb hab)
    (hg.apply_le_rpow_mul_rpow hx hy ha hb hab)).trans hsum

/-- A nonempty finite sum of log-convex functions on `s` is log-convex on `s`. -/
theorem IsLogConvexOn.sum_nonempty {ι : Type*} {I : Finset ι} {f : ι → E → ℝ}
    {s : Set E} (hI : I.Nonempty) (hf : ∀ i ∈ I, IsLogConvexOn s (f i)) :
    IsLogConvexOn s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sum_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i J hiJ _ ih =>
    refine ((hf i (Finset.mem_cons_self i J)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun x _ ↦ ?_
    exact (Finset.sum_cons (f := fun j ↦ f j x) hiJ).symm

/-- A finite weighted sum of log-convex functions on `s` with nonnegative weights, at least one of
which is strictly positive, is log-convex on `s`. -/
theorem IsLogConvexOn.sum {ι : Type*} {I : Finset ι} {w : ι → ℝ} {f : ι → E → ℝ}
    {s : Set E} (hw : ∀ i ∈ I, 0 ≤ w i) (hw_pos : ∃ i ∈ I, 0 < w i)
    (hf : ∀ i ∈ I, IsLogConvexOn s (f i)) :
    IsLogConvexOn s (fun x ↦ ∑ i ∈ I, w i * f i x) := by
  classical
  let J := I.filter (fun i ↦ 0 < w i)
  have hJ : J.Nonempty := by
    rcases hw_pos with ⟨i, hi, hwi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  refine (IsLogConvexOn.sum_nonempty (f := fun i x ↦ w i * f i x) hJ fun i hi ↦ ?_).congr
    fun x _ ↦ ?_
  · rcases Finset.mem_filter.mp hi with ⟨hiI, hwi⟩
    exact (hf i hiI).const_mul hwi
  · refine Finset.sum_subset (Finset.filter_subset _ I) fun i hiI hiJ ↦ ?_
    have hnot : ¬ 0 < w i := fun hpos ↦ hiJ (Finset.mem_filter.mpr ⟨hiI, hpos⟩)
    have hwi0 : w i = 0 := le_antisymm (not_lt.mp hnot) (hw i hiI)
    rw [hwi0, zero_mul]

end Module

/-- For `0 ≤ a` and `0 ≤ b`, `m ↦ m ^ (-a) * (1 - m) ^ (-b)` is log-convex on `(0, 1)`. -/
theorem isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLogConvexOn (Set.Ioo (0 : ℝ) 1) (fun m ↦ m ^ (-a) * (1 - m) ^ (-b)) := by
  have h_conv : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have h_neg_log : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ -Real.log m) :=
    (strictConcaveOn_log_Ioi.concaveOn.subset Ioo_subset_Ioi_self h_conv).neg
  let φ : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (1 : ℝ) (0 : ℝ)
  have hφ : ∀ m : ℝ, φ m = 1 - m := fun m ↦ by
    simp [φ, AffineMap.lineMap_apply, sub_eq_add_neg, add_comm]
  have h_neg_log_sub : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ -Real.log (1 - m)) := by
    refine ((strictConcaveOn_log_Ioi.concaveOn.neg.comp_affineMap φ).subset ?_ h_conv).congr
      fun m _ ↦ by simp [hφ]
    intro m hm
    rw [Set.mem_preimage, hφ, Set.mem_Ioi]
    linarith [hm.2]
  refine ⟨h_conv, fun m hm ↦ mul_pos (Real.rpow_pos_of_pos hm.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hm.2) _),
    ((h_neg_log.smul ha).add (h_neg_log_sub.smul hb)).congr fun m hm ↦ ?_⟩
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  simp only [Pi.add_apply, smul_eq_mul]
  rw [Real.log_mul (Real.rpow_pos_of_pos hm.1 _).ne' (Real.rpow_pos_of_pos hm1 _).ne',
    Real.log_rpow hm.1, Real.log_rpow hm1]
  ring

/-- For any `t : ℝ` and `x ∈ [0, t]`, the function `m ↦ m ^ (-x) * (1 - m) ^ (-(t - x))` is
log-convex on `(0, 1)`. -/
theorem isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg {t x : ℝ} (hx : x ∈ Set.Icc 0 t) :
    IsLogConvexOn (Set.Ioo (0 : ℝ) 1) (fun m ↦ m ^ (-x) * (1 - m) ^ (-(t - x))) :=
  isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg' hx.1 (sub_nonneg.mpr hx.2)

/-- Specialization of `isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg` to `t = 1`: for `x ∈ [0, 1]`,
`m ↦ m ^ (-x) * (1 - m) ^ (-(1 - x))` is log-convex on `(0, 1)`. -/
theorem isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg_one {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    IsLogConvexOn (Set.Ioo (0 : ℝ) 1) (fun m ↦ m ^ (-x) * (1 - m) ^ (-(1 - x))) :=
  isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg hx

end LogConvexity

/-! ### Section 2: Higher-Order Logarithmic Remainder Ratio -/

/-- Higher-order logarithmic Taylor remainder ratio on `(-1, ∞)`:
`f_ℓ(t) = (log(1 + t) - ∑_{k=1}^{ℓ-1} (-1)^{k+1} t^k / k) / ((-1)^ℓ t^ℓ / ℓ)` for `t ≠ 0`,
extended continuously by `-1` at `t = 0`. -/
def logRemainderRatio (ℓ : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then -1
  else
    (Real.log (1 + t) - ∑ k ∈ Finset.Ico 1 ℓ, (-1 : ℝ) ^ (k + 1) * t ^ k / (k : ℝ)) /
      ((-1 : ℝ) ^ ℓ * t ^ ℓ / (ℓ : ℝ))

/-- Unfolded definition of `logRemainderRatio`. -/
theorem logRemainderRatio_def (ℓ : ℕ) (t : ℝ) :
    logRemainderRatio ℓ t =
      if t = 0 then -1
      else
        (Real.log (1 + t) - ∑ k ∈ Finset.Ico 1 ℓ, (-1 : ℝ) ^ (k + 1) * t ^ k / (k : ℝ)) /
          ((-1 : ℝ) ^ ℓ * t ^ ℓ / (ℓ : ℝ)) := by
  rfl

@[simp, grind =]
theorem logRemainderRatio_zero (ℓ : ℕ) : logRemainderRatio ℓ 0 = -1 := by
  simp [logRemainderRatio]

/-- Evaluation of `logRemainderRatio` away from `t = 0`. -/
@[simp, grind =]
theorem logRemainderRatio_of_ne_zero (ℓ : ℕ) {t : ℝ} (ht : t ≠ 0) :
    logRemainderRatio ℓ t =
      (Real.log (1 + t) - ∑ k ∈ Finset.Ico 1 ℓ, (-1 : ℝ) ^ (k + 1) * t ^ k / (k : ℝ)) /
        ((-1 : ℝ) ^ ℓ * t ^ ℓ / (ℓ : ℝ)) := by
  simp [logRemainderRatio, ht]

/-- Numerator `log(1 + s) - ∑_{k=1}^{ℓ-1} (-1)^{k+1} s^k / k` of `logRemainderRatio`. -/
private def logTaylorRemainder (ℓ : ℕ) (s : ℝ) : ℝ :=
  Real.log (1 + s) - ∑ k ∈ Finset.Ico 1 ℓ, (-1 : ℝ) ^ (k + 1) * s ^ k / (k : ℝ)

private lemma logTaylorRemainder_zero (ℓ : ℕ) : logTaylorRemainder ℓ 0 = 0 := by
  unfold logTaylorRemainder
  have hsum : ∑ k ∈ Finset.Ico 1 ℓ, (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ k / (k : ℝ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [zero_pow hk0]
  simp [hsum]

private lemma hasDerivAt_logTaylorRemainder (ℓ : ℕ) {s : ℝ} (hs : -1 < s) :
    HasDerivAt (logTaylorRemainder ℓ) ((-1 : ℝ) ^ (ℓ - 1) * s ^ (ℓ - 1) / (1 + s)) s := by
  have hs1 : 0 < 1 + s := by linarith
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
    simpa using ((hasDerivAt_id s).const_add 1).log hs1.ne'
  have hterm : ∀ k ∈ Finset.Ico 1 ℓ,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ (k + 1) * x ^ k / (k : ℝ))
        ((-1 : ℝ) ^ (k + 1) * s ^ (k - 1)) s := fun k hk ↦ by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
    exact (((hasDerivAt_pow k s).const_mul ((-1 : ℝ) ^ (k + 1))).div_const (k : ℝ)).congr_deriv
      (by field_simp [hk_ne])
  have hpoly := HasDerivAt.fun_sum hterm
  unfold logTaylorRemainder
  refine (hlog.sub hpoly).congr_deriv ?_
  have hgeom_reindex :
      ∑ k ∈ Finset.Ico 1 ℓ, (-1 : ℝ) ^ (k + 1) * s ^ (k - 1) =
        ∑ j ∈ Finset.range (ℓ - 1), (-s) ^ j := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : 1 + j - 1 = j := by omega
    rw [hj]
    calc (-1 : ℝ) ^ (1 + j + 1) * s ^ j
        = (-1 : ℝ) ^ 2 * ((-1 : ℝ) ^ j * s ^ j) := by ring
      _ = (-s) ^ j := by rw [even_two.neg_one_pow, one_mul, ← mul_pow, neg_one_mul]
  rw [hgeom_reindex, eq_div_iff hs1.ne']
  have hgeom : (1 + s) * ∑ j ∈ Finset.range (ℓ - 1), (-s) ^ j = 1 - (-s) ^ (ℓ - 1) := by
    linarith [mul_neg_geom_sum (-s) (ℓ - 1)]
  calc (1 / (1 + s) - ∑ j ∈ Finset.range (ℓ - 1), (-s) ^ j) * (1 + s)
      = 1 - (1 + s) * ∑ j ∈ Finset.range (ℓ - 1), (-s) ^ j := by field_simp [hs1.ne']
    _ = (-s) ^ (ℓ - 1) := by linarith [hgeom]
    _ = (-1 : ℝ) ^ (ℓ - 1) * s ^ (ℓ - 1) := by rw [← neg_one_mul s, mul_pow]

private lemma one_add_mul_pos_of_mem_Icc {t u : ℝ} (ht : -1 < t) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + t * u := by
  have hcomb : 1 + t * u = (1 - u) + u * (1 + t) := by ring
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · linarith
  · linarith [sub_pos.mpr hu1, mul_nonneg hu.1 (by linarith : 0 ≤ 1 + t)]

/-- Exact integral representation of `logRemainderRatio` on `(-1, ∞)`: for `1 ≤ ℓ` and `-1 < t`,
`logRemainderRatio ℓ t = -ℓ * ∫ u in 0..1, u ^ (ℓ - 1) / (1 + t * u)`. -/
theorem logRemainderRatio_eq_integral {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : -1 < t) :
    logRemainderRatio ℓ t = -(ℓ : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t * u) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_sub : ℓ - 1 + 1 = ℓ := by omega
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [logRemainderRatio_zero, zero_mul, add_zero, div_one]
    rw [integral_pow, hℓ_sub, one_pow, zero_pow (by omega : ℓ ≠ 0), sub_zero]
    have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast hℓ_sub
    rw [hcast]
    field_simp [hℓ_pos.ne']
  · have huIcc_gt : ∀ s ∈ Set.uIcc 0 t, -1 < s := fun s hs ↦ by
      have hmin : min (0 : ℝ) t ≤ s := hs.1
      rcases min_cases (0 : ℝ) t with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hcont : ContinuousOn (fun s : ℝ ↦ (-1 : ℝ) ^ (ℓ - 1) * s ^ (ℓ - 1) / (1 + s))
        (Set.uIcc 0 t) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ by linarith [huIcc_gt s hs]
    have hftc : ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (ℓ - 1) * s ^ (ℓ - 1) / (1 + s) =
        logTaylorRemainder ℓ t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hasDerivAt_logTaylorRemainder ℓ (huIcc_gt s hs)) hcont.intervalIntegrable,
        logTaylorRemainder_zero, sub_zero]
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ (-1 : ℝ) ^ (ℓ - 1) * s ^ (ℓ - 1) / (1 + s)) t
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hpull : (fun u : ℝ ↦ (-1 : ℝ) ^ (ℓ - 1) * (t * u) ^ (ℓ - 1) / (1 + t * u)) =
        fun u : ℝ ↦ ((-1 : ℝ) ^ (ℓ - 1) * t ^ (ℓ - 1)) * (u ^ (ℓ - 1) / (1 + t * u)) := by
      ext u; rw [mul_pow]; ring
    have htpow : t * t ^ (ℓ - 1) = t ^ ℓ := by conv_rhs => rw [← hℓ_sub, pow_succ']
    have hsub : ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (ℓ - 1) * s ^ (ℓ - 1) / (1 + s) =
        (-1 : ℝ) ^ (ℓ - 1) * t ^ ℓ * ∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t * u) := by
      rw [← hcomp, hpull, intervalIntegral.integral_const_mul]
      calc t * ((-1 : ℝ) ^ (ℓ - 1) * t ^ (ℓ - 1) * ∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t * u))
          = (-1 : ℝ) ^ (ℓ - 1) * (t * t ^ (ℓ - 1)) *
              ∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t * u) := by ring
        _ = (-1 : ℝ) ^ (ℓ - 1) * t ^ ℓ * ∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t * u) := by
          rw [htpow]
    rw [logRemainderRatio_of_ne_zero ℓ ht0]
    change logTaylorRemainder ℓ t / ((-1 : ℝ) ^ ℓ * t ^ ℓ / (ℓ : ℝ)) = _
    rw [← hftc, hsub]
    have hsign : (-1 : ℝ) ^ ℓ = -((-1 : ℝ) ^ (ℓ - 1)) := by
      conv_lhs => rw [← hℓ_sub, pow_succ]
      ring
    have ht_ne : t ^ ℓ ≠ 0 := pow_ne_zero ℓ ht0
    have hs_ne : (-1 : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsign]
    field_simp [ht_ne, hs_ne, hℓ_pos.ne']

/-- Exact difference identity for `logRemainderRatio` on `(-1, ∞)`. -/
private lemma logRemainderRatio_sub_eq_integral {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t₁ t₂ : ℝ}
    (ht₁ : -1 < t₁) (ht₂ : -1 < t₂) :
    logRemainderRatio ℓ t₂ - logRemainderRatio ℓ t₁ =
      (ℓ : ℝ) * (t₂ - t₁) * ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₁ * u) * (1 + t₂ * u)) := by
  rw [logRemainderRatio_eq_integral hℓ ht₂, logRemainderRatio_eq_integral hℓ ht₁]
  have hcont₁ : ContinuousOn (fun u : ℝ ↦ u ^ (ℓ - 1) / (1 + t₁ * u)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u hu ↦ (one_add_mul_pos_of_mem_Icc ht₁ hu).ne'
  have hcont₂ : ContinuousOn (fun u : ℝ ↦ u ^ (ℓ - 1) / (1 + t₂ * u)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u hu ↦ (one_add_mul_pos_of_mem_Icc ht₂ hu).ne'
  have hsub_int : (∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t₁ * u)) -
      (∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t₂ * u)) =
      (t₂ - t₁) * ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₁ * u) * (1 + t₂ * u)) := by
    rw [← intervalIntegral.integral_sub hcont₁.intervalIntegrable hcont₂.intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : 1 + t₁ * u ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₁ hu).ne'
    have h2 : 1 + t₂ * u ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₂ hu).ne'
    have hu_pow : u ^ (ℓ - 1) * u = u ^ ℓ := by conv_rhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
    rw [div_sub_div _ _ h1 h2, ← hu_pow]
    ring
  calc -(ℓ : ℝ) * (∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t₂ * u)) -
        -(ℓ : ℝ) * (∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t₁ * u))
      = (ℓ : ℝ) * ((∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t₁ * u)) -
          (∫ u in (0 : ℝ)..1, u ^ (ℓ - 1) / (1 + t₂ * u))) := by ring
    _ = (ℓ : ℝ) * (t₂ - t₁) * ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₁ * u) * (1 + t₂ * u)) := by
        rw [hsub_int, mul_assoc]

/-- For `1 ≤ ℓ`, `logRemainderRatio ℓ` is continuous on `(-1, ∞)`. -/
theorem continuousOn_logRemainderRatio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ContinuousOn (logRemainderRatio ℓ) (Set.Ioi (-1)) := by
  intro t₀ ht₀
  rw [Set.mem_Ioi] at ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ₀ : ℝ := (1 + t₀) / 2
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  let m : ℝ := min 1 δ₀
  have hm : 0 < m := lt_min zero_lt_one hδ₀
  let C : ℝ := (ℓ : ℝ) / (m * m) + 1
  have hC : 0 < C := by positivity
  refine ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC), fun t ht_dist ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist ⊢
  have ht_δ₀ : |t - t₀| < δ₀ := lt_of_lt_of_le ht_dist (min_le_left _ _)
  have ht_ε : |t - t₀| < ε / C := lt_of_lt_of_le ht_dist (min_le_right _ _)
  have ht_gt : -1 < t := by have := (abs_lt.mp ht_δ₀).1; dsimp [δ₀] at this; linarith
  have h1t₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, m ≤ 1 + t₀ * u := fun u hu ↦ by
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ 1 + t₀ := (min_le_right _ _).trans (by dsimp [δ₀]; linarith)
    nlinarith [hu.1, hu.2]
  have h1t : ∀ u ∈ Set.Icc (0 : ℝ) 1, m ≤ 1 + t * u := fun u hu ↦ by
    have hm1 : m ≤ 1 := min_le_left _ _
    have hlb : δ₀ ≤ 1 + t := by have := (abs_lt.mp ht_δ₀).1; dsimp [δ₀] at this ⊢; linarith
    have hm2 : m ≤ 1 + t := (min_le_right _ _).trans hlb
    nlinarith [hu.1, hu.2]
  rw [logRemainderRatio_sub_eq_integral hℓ ht₀ ht_gt]
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₀ * u) * (1 + t * u)) :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ div_nonneg (pow_nonneg hu.1 ℓ)
      (mul_nonneg (one_add_mul_pos_of_mem_Icc ht₀ hu).le (one_add_mul_pos_of_mem_Icc ht_gt hu).le)
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ ℓ / ((1 + t₀ * u) * (1 + t * u))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦
      (mul_pos (one_add_mul_pos_of_mem_Icc ht₀ hu) (one_add_mul_pos_of_mem_Icc ht_gt hu)).ne'
  have hint_le : ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₀ * u) * (1 + t * u)) ≤ 1 / (m * m) := by
    calc ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₀ * u) * (1 + t * u))
        ≤ ∫ _u in (0 : ℝ)..1, (1 / (m * m) : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable
            intervalIntegrable_const fun u hu ↦ div_le_div₀ zero_le_one (pow_le_one₀ hu.1 hu.2)
              (mul_pos hm hm) (mul_le_mul (h1t₀ u hu) (h1t u hu) hm.le (hm.le.trans (h1t₀ u hu)))
      _ = 1 / (m * m) := by simp
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ), abs_of_nonneg hint_nonneg]
  calc (ℓ : ℝ) * |t - t₀| * ∫ u in (0 : ℝ)..1, u ^ ℓ / ((1 + t₀ * u) * (1 + t * u))
      ≤ (ℓ : ℝ) * |t - t₀| * (1 / (m * m)) := by gcongr
    _ = |t - t₀| * ((ℓ : ℝ) / (m * m)) := by ring
    _ ≤ |t - t₀| * C := by gcongr; dsimp [C]; linarith
    _ < (ε / C) * C := by gcongr
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- For `1 ≤ ℓ`, `logRemainderRatio ℓ` is strictly increasing on `(-1, ∞)`. -/
theorem strictMonoOn_logRemainderRatio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    StrictMonoOn (logRemainderRatio ℓ) (Set.Ioi (-1)) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [Set.mem_Ioi] at ht₁ ht₂
  rw [← sub_pos, logRemainderRatio_sub_eq_integral hℓ ht₁ ht₂]
  refine mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (sub_pos.mpr ht₁₂)) ?_
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦
      (mul_pos (one_add_mul_pos_of_mem_Icc ht₁ hu) (one_add_mul_pos_of_mem_Icc ht₂ hu)).ne'
  · intro u hu
    exact div_nonneg (pow_nonneg hu.1.le ℓ)
      (mul_nonneg (one_add_mul_pos_of_mem_Icc ht₁ ⟨hu.1.le, hu.2⟩).le
        (one_add_mul_pos_of_mem_Icc ht₂ ⟨hu.1.le, hu.2⟩).le)
  · have h1 := one_add_mul_pos_of_mem_Icc ht₁ (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := one_add_mul_pos_of_mem_Icc ht₂ (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    positivity

/-- Explicit evaluation of `logRemainderRatio 2` as `(log(1 + t) - t) / (t ^ 2 / 2)` away from
`t = 0` and `-1` at `t = 0`. -/
theorem logRemainderRatio_two (t : ℝ) :
    logRemainderRatio 2 t =
      if t = 0 then -1 else (Real.log (1 + t) - t) / (t ^ 2 / 2) := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [logRemainderRatio_of_ne_zero 2 ht]
    have hIco : Finset.Ico (1 : ℕ) 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton]
    simp only [ht, ↓reduceIte, Nat.reduceAdd, even_two, Even.neg_one_pow, one_mul, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one]

/-- Specialization to `ℓ = 2`: the ratio `(log(1 + t) - t) / (t ^ 2 / 2)` (extended by `-1` at
`t = 0`) is continuous and strictly increasing on `(-1, ∞)`. -/
theorem fan_grama_liu_log_ratio_continuousOn_and_strictMonoOn :
    ContinuousOn (fun t : ℝ ↦ if t = 0 then -1 else (Real.log (1 + t) - t) / (t ^ 2 / 2))
        (Set.Ioi (-1)) ∧
      StrictMonoOn (fun t : ℝ ↦ if t = 0 then -1 else (Real.log (1 + t) - t) / (t ^ 2 / 2))
        (Set.Ioi (-1)) := by
  have heq : (fun t : ℝ ↦ if t = 0 then (-1 : ℝ) else (Real.log (1 + t) - t) / (t ^ 2 / 2)) =
      logRemainderRatio 2 := funext fun t ↦ (logRemainderRatio_two t).symm
  rw [heq]
  exact ⟨continuousOn_logRemainderRatio (by omega), strictMonoOn_logRemainderRatio (by omega)⟩

/-- For `1 ≤ ℓ` and `t ∈ (-1, ∞) \ {0}`, `logRemainderRatio ℓ` has derivative
`-(ℓ / t) * (logRemainderRatio ℓ t + 1 / (1 + t))` at `t`. -/
theorem hasDerivAt_logRemainderRatio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : -1 < t)
    (ht0 : t ≠ 0) :
    HasDerivAt (logRemainderRatio ℓ)
      (-((ℓ : ℝ) / t) * (logRemainderRatio ℓ t + 1 / (1 + t))) t := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 0 < 1 + t := by linarith
  have hN := hasDerivAt_logTaylorRemainder ℓ ht
  have hD : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ ℓ * s ^ ℓ / (ℓ : ℝ))
      ((-1 : ℝ) ^ ℓ * t ^ (ℓ - 1)) t :=
    (((hasDerivAt_pow ℓ t).const_mul ((-1 : ℝ) ^ ℓ)).div_const (ℓ : ℝ)).congr_deriv
      (by field_simp [hℓ_pos.ne'])
  have hD_ne : (-1 : ℝ) ^ ℓ * t ^ ℓ / (ℓ : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero ℓ (by norm_num)) (pow_ne_zero ℓ ht0)) hℓ_pos.ne'
  have hev : (fun s : ℝ ↦ logTaylorRemainder ℓ s / ((-1 : ℝ) ^ ℓ * s ^ ℓ / (ℓ : ℝ))) =ᶠ[𝓝 t]
      logRemainderRatio ℓ := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    exact (logRemainderRatio_of_ne_zero ℓ hs).symm
  refine ((hN.div hD hD_ne).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [logRemainderRatio_of_ne_zero ℓ ht0]
  change _ =
    -((ℓ : ℝ) / t) * (logTaylorRemainder ℓ t / ((-1 : ℝ) ^ ℓ * t ^ ℓ / (ℓ : ℝ)) + 1 / (1 + t))
  have hℓ_sub : ℓ - 1 + 1 = ℓ := by omega
  have hsign : (-1 : ℝ) ^ ℓ = -((-1 : ℝ) ^ (ℓ - 1)) := by
    conv_lhs => rw [← hℓ_sub, pow_succ]
    ring
  have ht_pow : t ^ ℓ = t * t ^ (ℓ - 1) := by conv_lhs => rw [← hℓ_sub, pow_succ']
  have hs_ne : (-1 : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht_ne1 : t ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ ht0
  rw [hsign, ht_pow] at hD_ne ⊢
  field_simp [ht0, ht1.ne', hℓ_pos.ne', hs_ne, ht_ne1]
  ring

/-- Derivative formula for `logRemainderRatio ℓ` on `(-1, ∞) \ {0}`. -/
theorem deriv_logRemainderRatio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : -1 < t) (ht0 : t ≠ 0) :
    deriv (logRemainderRatio ℓ) t =
      -((ℓ : ℝ) / t) * (logRemainderRatio ℓ t + 1 / (1 + t)) :=
  (hasDerivAt_logRemainderRatio hℓ ht ht0).deriv

/-- At `t = 0`, for `1 ≤ ℓ`, `logRemainderRatio ℓ` is differentiable with derivative
`ℓ / (ℓ + 1)`. -/
theorem hasDerivAt_logRemainderRatio_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasDerivAt (logRemainderRatio ℓ) ((ℓ : ℝ) / (ℓ + 1)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let C : ℝ := 2 * (ℓ : ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨min (1 / 2) (ε / C), lt_min (by norm_num) (div_pos hε hC), fun t ht_ne ht_dist ↦ ?_⟩
  rw [Set.mem_compl_singleton_iff] at ht_ne
  rw [Real.dist_eq, sub_zero] at ht_dist
  have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht_dist (min_le_left _ _)
  have ht_ε : |t| < ε / C := lt_of_lt_of_le ht_dist (min_le_right _ _)
  have ht_gt : -1 < t := by linarith [(abs_lt.mp ht_half).1]
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ ℓ / (1 + t * u)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦
      (one_add_mul_pos_of_mem_Icc ht_gt hu).ne'
  have hslope : t⁻¹ • (logRemainderRatio ℓ (0 + t) - logRemainderRatio ℓ 0) - (ℓ : ℝ) / (ℓ + 1) =
      -(ℓ : ℝ) * t * ∫ u in (0 : ℝ)..1, u ^ (ℓ + 1) / (1 + t * u) := by
    rw [zero_add, smul_eq_mul, logRemainderRatio_sub_eq_integral hℓ (by norm_num) ht_gt]
    simp only [sub_zero, zero_mul, add_zero, one_mul]
    have hpow_int : ∫ u in (0 : ℝ)..1, u ^ ℓ = 1 / ((ℓ : ℝ) + 1) := by
      rw [integral_pow, one_pow, zero_pow (by omega : ℓ + 1 ≠ 0), sub_zero]
    have hmul_cancel : t⁻¹ * ((ℓ : ℝ) * t * ∫ u in (0 : ℝ)..1, u ^ ℓ / (1 + t * u)) =
        (ℓ : ℝ) * ∫ u in (0 : ℝ)..1, u ^ ℓ / (1 + t * u) := by field_simp [ht_ne]
    rw [hmul_cancel, show (ℓ : ℝ) / ((ℓ : ℝ) + 1) = (ℓ : ℝ) * ∫ u in (0 : ℝ)..1, u ^ ℓ by
        rw [hpow_int, mul_one_div], ← mul_sub,
      ← intervalIntegral.integral_sub hcont.intervalIntegrable
        ((continuous_pow ℓ).intervalIntegrable 0 1)]
    have hcongr : (∫ u in (0 : ℝ)..1, (u ^ ℓ / (1 + t * u) - u ^ ℓ)) =
        -t * ∫ u in (0 : ℝ)..1, u ^ (ℓ + 1) / (1 + t * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hden : 1 + t * u ≠ 0 := (one_add_mul_pos_of_mem_Icc ht_gt hu).ne'
      field_simp [hden]; ring
    rw [hcongr]; ring
  rw [Real.dist_eq, hslope]
  have hden_lb : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ 1 + t * u := fun u hu ↦ by
    nlinarith [hu.1, hu.2, (abs_lt.mp ht_half).1, (abs_lt.mp ht_half).2]
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, u ^ (ℓ + 1) / (1 + t * u) :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
      div_nonneg (pow_nonneg hu.1 _) (by linarith [hden_lb u hu])
  have hcont' : ContinuousOn (fun u : ℝ ↦ u ^ (ℓ + 1) / (1 + t * u)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦
      (one_add_mul_pos_of_mem_Icc ht_gt hu).ne'
  have hint_le : ∫ u in (0 : ℝ)..1, u ^ (ℓ + 1) / (1 + t * u) ≤ 2 := by
    calc ∫ u in (0 : ℝ)..1, u ^ (ℓ + 1) / (1 + t * u)
        ≤ ∫ _u in (0 : ℝ)..1, (2 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hcont'.intervalIntegrable
            intervalIntegrable_const fun u hu ↦ by
              rw [div_le_iff₀ (by linarith [hden_lb u hu])]
              linarith [pow_le_one₀ (n := ℓ + 1) hu.1 hu.2, hden_lb u hu]
      _ = 2 := by simp
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg ℓ), abs_of_nonneg hint_nonneg]
  calc (ℓ : ℝ) * |t| * ∫ u in (0 : ℝ)..1, u ^ (ℓ + 1) / (1 + t * u)
      ≤ (ℓ : ℝ) * |t| * 2 := by gcongr
    _ = |t| * (2 * (ℓ : ℝ)) := by ring
    _ ≤ |t| * C := by gcongr; dsimp [C]; linarith
    _ < (ε / C) * C := by gcongr
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- At `t = 0`, for `1 ≤ ℓ`, `deriv (logRemainderRatio ℓ) 0 = ℓ / (ℓ + 1)`. -/
theorem deriv_logRemainderRatio_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    deriv (logRemainderRatio ℓ) 0 = (ℓ : ℝ) / (ℓ + 1) :=
  (hasDerivAt_logRemainderRatio_zero hℓ).deriv

/-- At `t = 0 ∈ Set.Ioi (-1)`, for every `1 ≤ ℓ` and every real value `q : ℝ`, the factor
`logRemainderRatio ℓ 0 + 1 / (1 + 0)` vanishes identically while the true derivative
`deriv (logRemainderRatio ℓ) 0 = ℓ / (ℓ + 1) > 0` never equals `-q * (logRemainderRatio ℓ 0 +
1 / (1 + 0))`. -/
theorem deriv_logRemainderRatio_zero_ne_formula {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (q : ℝ) :
    logRemainderRatio ℓ 0 + 1 / (1 + 0) = 0 ∧
      deriv (logRemainderRatio ℓ) 0 ≠ -q * (logRemainderRatio ℓ 0 + 1 / (1 + 0)) := by
  have hzero : logRemainderRatio ℓ 0 + 1 / (1 + 0) = 0 := by simp
  refine ⟨hzero, ?_⟩
  rw [hzero, mul_zero, deriv_logRemainderRatio_zero hℓ]
  exact (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)).ne'

end Papers.arxiv_2207_12382

end
