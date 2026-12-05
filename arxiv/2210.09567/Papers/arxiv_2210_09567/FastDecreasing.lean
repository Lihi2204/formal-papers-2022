module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shirokov Fast-Decreasing Polynomials on Squares

This module formalizes Shirokov's fast-decreasing polynomials $R_n(z) = 1 + z p(z)$ of degree $3n$
on squares $S_l$ in the left half-plane, their uniform $O(1)$ stability on $O(1 / n)$-fattened
squares, and their exponential decay strictly inside $S_l$.

## Main declarations

* `Papers.«arxiv-2210.09567».shirokovSquare`, `Papers.«arxiv-2210.09567».shirokovFattenedSquare`,
  `Papers.«arxiv-2210.09567».zero_mem_frontier_shirokovSquare`,
  `Papers.«arxiv-2210.09567».re_le_neg_infDist_frontier_shirokovSquare`.
* `Papers.«arxiv-2210.09567».shirokovBase`, `Papers.«arxiv-2210.09567».shirokovPoly`,
  `Papers.«arxiv-2210.09567».norm_eval_shirokovPoly_le_one`,
  `Papers.«arxiv-2210.09567».norm_eval_shirokovPoly_fattened_le`,
  `Papers.«arxiv-2210.09567».norm_eval_shirokovPoly_le_exp_of_re_le`,
  `Papers.«arxiv-2210.09567».exists_shirokovImprovingPoly`.
* `Papers.«arxiv-2210.09567».shirokovTranslatedPoly`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 2, Lemma 1 (`\label{improving}`, equations `\label{ineq}` and `\label{pol}`,
  lines 171--215): `shirokovSquare`, `shirokovBase`, `shirokovPoly`,
  `norm_eval_shirokovPoly_le_one`, `norm_eval_shirokovPoly_fattened_le`,
  `norm_eval_shirokovPoly_le_exp_of_re_le`, `exists_shirokovImprovingPoly`.
* Section 2, equation `\label{fastPol}` (lines 216--226): `shirokovTranslatedPoly`.

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Metric Set
open scoped Polynomial

/-! ### 1. Shirokov Squares and Frontier Distance -/

/-- Axis-aligned square $\{z \in \mathbb{C} \mid -2l \le \mathrm{Re}\,z \le 0,\; |\mathrm{Im}\,z|
\le l\}$ in the left half-plane. -/
def shirokovSquare (l : ℝ) : Set ℂ := {z : ℂ | -2 * l ≤ z.re ∧ z.re ≤ 0 ∧ |z.im| ≤ l}

/-- Definitional formula for `shirokovSquare`. -/
theorem shirokovSquare_def (l : ℝ) :
    shirokovSquare l = {z : ℂ | -2 * l ≤ z.re ∧ z.re ≤ 0 ∧ |z.im| ≤ l} := by rfl

@[simp, grind =]
theorem mem_shirokovSquare_iff {l : ℝ} {z : ℂ} :
    z ∈ shirokovSquare l ↔ -2 * l ≤ z.re ∧ z.re ≤ 0 ∧ |z.im| ≤ l := by rfl

/-- Asymmetric $\delta$-fattening $\{z \in \mathbb{C} \mid -2l - 2\delta \le \mathrm{Re}\,z \le
\delta,\; |\mathrm{Im}\,z| \le l + \delta\}$. -/
def shirokovFattenedSquare (l δ : ℝ) : Set ℂ :=
  {z : ℂ | -2 * l - 2 * δ ≤ z.re ∧ z.re ≤ δ ∧ |z.im| ≤ l + δ}

/-- Definitional formula for `shirokovFattenedSquare`. -/
theorem shirokovFattenedSquare_def (l δ : ℝ) :
    shirokovFattenedSquare l δ =
      {z : ℂ | -2 * l - 2 * δ ≤ z.re ∧ z.re ≤ δ ∧ |z.im| ≤ l + δ} := by rfl

@[simp, grind =]
theorem mem_shirokovFattenedSquare_iff {l δ : ℝ} {z : ℂ} :
    z ∈ shirokovFattenedSquare l δ ↔ -2 * l - 2 * δ ≤ z.re ∧ z.re ≤ δ ∧ |z.im| ≤ l + δ := by rfl

/-- For $0 \le \delta$, `shirokovSquare (l + δ)` is contained in `shirokovFattenedSquare l δ`. -/
theorem shirokovSquare_subset_fattened {l δ : ℝ} (hδ : 0 ≤ δ) :
    shirokovSquare (l + δ) ⊆ shirokovFattenedSquare l δ := fun _ hz ↦
  ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2⟩

/-- Monotonicity of `shirokovFattenedSquare l` in the fattening parameter $\delta$. -/
theorem shirokovFattenedSquare_mono {l δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    shirokovFattenedSquare l δ₁ ⊆ shirokovFattenedSquare l δ₂ := fun _ hz ↦
  ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩

private lemma ofReal_mul_I_mem_frontier_shirokovSquare {l y : ℝ} (hl : 0 < l) (hy : |y| ≤ l) :
    (y : ℂ) * I ∈ frontier (shirokovSquare l) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ?_, Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  · rw [mem_shirokovSquare_iff, show ((y : ℂ) * I).re = 0 by simp,
      show ((y : ℂ) * I).im = y by simp]
    exact ⟨by linarith, le_rfl, hy⟩
  · refine ⟨((ε / 2 : ℝ) : ℂ) + (y : ℂ) * I, ?_, ?_⟩
    · rw [Set.mem_compl_iff, mem_shirokovSquare_iff,
        show (((ε / 2 : ℝ) : ℂ) + (y : ℂ) * I).re = ε / 2 by simp]
      exact fun h ↦ by linarith [h.2.1]
    · have hsub : (y : ℂ) * I - (((ε / 2 : ℝ) : ℂ) + (y : ℂ) * I) = -((ε / 2 : ℝ) : ℂ) := by ring
      rw [dist_eq_norm, hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith

/-- For $0 < l$, the origin lies on the topological boundary of `shirokovSquare l`. -/
theorem zero_mem_frontier_shirokovSquare {l : ℝ} (hl : 0 < l) :
    (0 : ℂ) ∈ frontier (shirokovSquare l) := by
  simpa using ofReal_mul_I_mem_frontier_shirokovSquare hl (y := 0) (by simpa using hl.le)

/-- Every point $z \in \mathrm{shirokovSquare}(l)$ ($0 < l$) satisfies
$\mathrm{Re}\,z \le -\mathrm{dist}(z, \partial S_l)$. -/
theorem re_le_neg_infDist_frontier_shirokovSquare {l : ℝ} (hl : 0 < l) {z : ℂ}
    (hz : z ∈ shirokovSquare l) :
    z.re ≤ -Metric.infDist z (frontier (shirokovSquare l)) := by
  have hdist : Metric.infDist z (frontier (shirokovSquare l)) ≤ dist z ((z.im : ℂ) * I) :=
    Metric.infDist_le_dist_of_mem (ofReal_mul_I_mem_frontier_shirokovSquare hl hz.2.2)
  have hsub : z - (z.im : ℂ) * I = (z.re : ℂ) :=
    (congrArg (· - (z.im : ℂ) * I) (re_add_im z).symm).trans (by ring)
  rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hz.2.1] at hdist
  linarith

/-! ### 2. Shirokov Base Polynomial and Scaled Powers -/

/-- Shirokov's cubic base polynomial $r(X) = (1 + X)(1 + X^2)$. -/
noncomputable def shirokovBase : ℂ[X] := (1 + Polynomial.X) * (1 + Polynomial.X ^ 2)

/-- Definitional formula for `shirokovBase`. -/
theorem shirokovBase_def : shirokovBase = (1 + Polynomial.X) * (1 + Polynomial.X ^ 2) := by rfl

@[simp, grind =]
theorem eval_shirokovBase (z : ℂ) : shirokovBase.eval z = (1 + z) * (1 + z ^ 2) := by
  simp [shirokovBase]

/-- Evaluating `shirokovBase` at $0$ gives $1$. -/
theorem eval_zero_shirokovBase : shirokovBase.eval 0 = 1 := by simp

/-- The cubic base polynomial `shirokovBase` has degree $3$. -/
theorem natDegree_shirokovBase : shirokovBase.natDegree = 3 := by
  have hexp : shirokovBase = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [shirokovBase_def]; ring
  have hd32 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 : ℂ[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hd321 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X : ℂ[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [hd32]
  rw [hexp, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [hd321]

/-- Exact real polynomial expression for `‖shirokovBase.eval z‖ ^ 2` in terms of `u = -z.re` and
`t = z.im ^ 2`. -/
theorem norm_eval_shirokovBase_sq_eq (z : ℂ) :
    ‖shirokovBase.eval z‖ ^ 2 =
      ((1 - (-z.re)) ^ 2 + z.im ^ 2) * ((1 + (-z.re) ^ 2 + z.im ^ 2) ^ 2 - 4 * z.im ^ 2) := by
  rw [eval_shirokovBase, Complex.norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq z, add_re, one_re, mul_re, add_im, one_im, mul_im, zero_add]
  ring

/-- Fundamental algebraic inequality for Shirokov's cubic polynomial on `shirokovSquare (1 / 3)`. -/
theorem shirokovBase_norm_sq_bound {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2 / 3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 9) :
    ((1 - u) ^ 2 + t) * ((1 + u ^ 2 + t) ^ 2 - 4 * t) ≤ 1 - u / 2 := by
  have hfac2 : (1 + u ^ 2 + t) ^ 2 - 4 * t ≤ 1 + 22 / 9 * u ^ 2 - t := by
    have hdiff : ((1 + u ^ 2 + t) ^ 2 - 4 * t) - (1 + 22 / 9 * u ^ 2 - t) =
        u ^ 2 * (u ^ 2 - 4 / 9) + t * (2 * u ^ 2 + t - 1) := by ring
    have hu_sq : u ^ 2 ≤ 4 / 9 := by nlinarith
    nlinarith [sq_nonneg u]
  have hprod := mul_le_mul_of_nonneg_left hfac2 (by positivity : 0 ≤ (1 - u) ^ 2 + t)
  have hid : (1 - u / 2) - ((1 - u) ^ 2 + t) * (1 + 22 / 9 * u ^ 2 - t) =
      (1 / 9 - t) * (2 * u + 13 / 9 * u ^ 2) + t ^ 2 + 22 / 9 * u ^ 3 * (2 / 3 - u) +
        u * (88 / 27 * (u - 73 / 132) ^ 2 + 751 / 2673) := by ring
  linarith [sq_nonneg t, mul_nonneg (sub_nonneg.2 ht1) (by positivity : 0 ≤ 2 * u + 13 / 9 * u ^ 2),
    mul_nonneg (by positivity : 0 ≤ 22 / 9 * u ^ 3) (sub_nonneg.2 hu1),
    mul_nonneg hu0 (by positivity : 0 ≤ 88 / 27 * (u - 73 / 132) ^ 2 + 751 / 2673)]

private lemma norm_eval_shirokovBase_sq_le_on_third {w : ℂ} (hw : w ∈ shirokovSquare (1 / 3)) :
    ‖shirokovBase.eval w‖ ^ 2 ≤ 1 - (-w.re) / 2 := by
  rcases hw with ⟨hw1, hw2, hw3⟩
  rw [norm_eval_shirokovBase_sq_eq]
  have h1 := abs_le.1 hw3
  exact shirokovBase_norm_sq_bound (by linarith) (by linarith) (sq_nonneg _) (by nlinarith)

/-- Shirokov's fast-decreasing polynomial `(shirokovBase.comp (C (3 * l)⁻¹ * X)) ^ n` associated to
`shirokovSquare l` and exponent `n`. -/
noncomputable def shirokovPoly (l : ℝ) (n : ℕ) : ℂ[X] :=
  (shirokovBase.comp (Polynomial.C (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * Polynomial.X)) ^ n

/-- Definitional formula for `shirokovPoly`. -/
theorem shirokovPoly_def (l : ℝ) (n : ℕ) :
    shirokovPoly l n =
      (shirokovBase.comp (Polynomial.C (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * Polynomial.X)) ^ n := by rfl

/-- Evaluation formula for `shirokovPoly l n` at `z : ℂ`. -/
theorem eval_shirokovPoly (l : ℝ) (n : ℕ) (z : ℂ) :
    (shirokovPoly l n).eval z = (shirokovBase.eval ((((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z)) ^ n := by
  simp [shirokovPoly, Polynomial.eval_pow, Polynomial.eval_comp]

@[simp, grind =]
theorem eval_zero_shirokovPoly (l : ℝ) (n : ℕ) : (shirokovPoly l n).eval 0 = 1 := by
  simp [eval_shirokovPoly]

private lemma natDegree_C_mul_X_le_one (c : ℂ) :
    (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le c Polynomial.X).trans Polynomial.natDegree_X_le

private lemma natDegree_C_mul_sub_le_one (u ζ : ℂ) :
    (Polynomial.C u * (Polynomial.X - Polynomial.C ζ)).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))

/-- Degree upper bound `(shirokovPoly l n).natDegree ≤ 3 * n` for every $l \in \mathbb{R}$. -/
theorem natDegree_shirokovPoly_le (l : ℝ) (n : ℕ) :
    (shirokovPoly l n).natDegree ≤ 3 * n := by
  rw [shirokovPoly_def]
  refine Polynomial.natDegree_pow_le.trans ?_
  have hc : (shirokovBase.comp
      (Polynomial.C (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * Polynomial.X)).natDegree ≤ 3 := by
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [natDegree_shirokovBase]
    exact (Nat.mul_le_mul_left 3 (natDegree_C_mul_X_le_one _)).trans_eq (mul_one 3)
  linarith [Nat.mul_le_mul_left n hc]

/-- For $0 < l$, `shirokovPoly l n` has exact degree $3n$. -/
theorem natDegree_shirokovPoly {l : ℝ} (hl : 0 < l) (n : ℕ) :
    (shirokovPoly l n).natDegree = 3 * n := by
  have hc : (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (by positivity : (3 * l : ℝ) ≠ 0)
  rw [shirokovPoly_def, Polynomial.natDegree_pow, Polynomial.natDegree_comp,
    natDegree_shirokovBase, Polynomial.natDegree_C_mul_X _ hc, mul_one, mul_comm]

/-- For every $l \in \mathbb{R}$ and $n \in \mathbb{N}$, `shirokovPoly l n` has the form
$1 + X p(X)$ with $\deg p \le 3n - 1$ whenever $1 \le n$. -/
theorem exists_eq_one_add_X_mul_shirokovPoly (l : ℝ) (n : ℕ) :
    ∃ p : ℂ[X], shirokovPoly l n = 1 + Polynomial.X * p ∧ (1 ≤ n → p.natDegree ≤ 3 * n - 1) := by
  let q : ℂ[X] := shirokovPoly l n - 1
  refine ⟨q.divX, ?_, fun hn ↦ ?_⟩
  · have hq0 : q.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [q]
    have hdiv := Polynomial.X_mul_divX_add q
    rw [hq0, map_zero, add_zero] at hdiv
    exact (by simp [q] : shirokovPoly l n = 1 + q).trans (congrArg (1 + ·) hdiv.symm)
  · have hq_deg : q.natDegree ≤ 3 * n :=
      (Polynomial.natDegree_sub_le _ _).trans (by simpa using natDegree_shirokovPoly_le l n)
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega

/-- Scaling $z \in \mathrm{shirokovSquare}(l)$ by $(3l)^{-1}$ maps into
`shirokovSquare (1 / 3)`. -/
theorem scale_mem_shirokovSquare_third {l : ℝ} (hl : 0 < l) {z : ℂ}
    (hz : z ∈ shirokovSquare l) :
    (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z ∈ shirokovSquare (1 / 3) := by
  rcases hz with ⟨hz1, hz2, hz3⟩
  have hinv_pos : 0 < (3 * l)⁻¹ := inv_pos.2 (by positivity)
  rw [mem_shirokovSquare_iff, re_ofReal_mul, im_ofReal_mul]
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hz2, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hz1 hinv_pos.le
    have hleft : (3 * l)⁻¹ * (-2 * l) = -2 * (1 / 3) := by field_simp [hl.ne']
    linarith
  · rw [abs_mul, abs_of_pos hinv_pos]
    exact (mul_le_mul_of_nonneg_left hz3 hinv_pos.le).trans_eq (by field_simp [hl.ne'])

/-- On `shirokovSquare l` ($0 < l$), `shirokovPoly l n` is uniformly bounded in modulus by $1$. -/
theorem norm_eval_shirokovPoly_le_one {l : ℝ} (hl : 0 < l) (n : ℕ) {z : ℂ}
    (hz : z ∈ shirokovSquare l) :
    ‖(shirokovPoly l n).eval z‖ ≤ 1 := by
  rw [eval_shirokovPoly, Complex.norm_pow]
  have hw := scale_mem_shirokovSquare_third hl hz
  have hsq := norm_eval_shirokovBase_sq_le_on_third hw
  have hle1 : ‖shirokovBase.eval ((((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z)‖ ^ 2 ≤ 1 ^ 2 := by
    linarith [hw.2.1]
  exact pow_le_one₀ (norm_nonneg _)
    (by nlinarith [norm_nonneg (shirokovBase.eval ((((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z))])

private lemma abs_sub_clamp_le {a b d x : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hx1 : a - d ≤ x) (hx2 : x ≤ b + d) : |x - max a (min b x)| ≤ d := by
  rcases le_total x b with hxb | hbx
  · rw [min_eq_right hxb]
    rcases le_total a x with hax | hxa
    · rw [max_eq_right hax, sub_self, abs_zero]; exact hd
    · rw [max_eq_left hxa, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left hbx, max_eq_right hab, abs_of_nonneg (by linarith)]; linarith

/-- Uniform $O(1)$ bound for `shirokovPoly l n` on `shirokovFattenedSquare l (B / n)`. -/
theorem norm_eval_shirokovPoly_fattened_le {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ z ∈ shirokovFattenedSquare l (B / n),
      ‖(shirokovPoly l n).eval z‖ ≤ C := by
  let R : ℝ := 1 + B / l
  let M : ℝ := (1 + 2 * R + 3 * R ^ 2) * (B / l)
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hB hl.le]
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (div_nonneg hB hl.le)
  refine ⟨Real.exp M, Real.one_le_exp hM0, fun n hn z ⟨hz1, hz2, hz3⟩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let w : ℂ := (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z
  let δ : ℝ := B / (3 * l * n)
  have hδ0 : 0 ≤ δ := by positivity
  have hinv_pos : 0 < (3 * l)⁻¹ := inv_pos.2 (by positivity)
  have hw_re1 : -2 / 3 - 2 * δ ≤ w.re := by
    rw [show w.re = (3 * l)⁻¹ * z.re from re_ofReal_mul _ _]
    exact (by dsimp [δ]; field_simp [hl.ne', hn_pos.ne'] :
      -2 / 3 - 2 * δ = (3 * l)⁻¹ * (-2 * l - 2 * (B / n))).trans_le
      (mul_le_mul_of_nonneg_left hz1 hinv_pos.le)
  have hw_re2 : w.re ≤ δ := by
    rw [show w.re = (3 * l)⁻¹ * z.re from re_ofReal_mul _ _]
    exact (mul_le_mul_of_nonneg_left hz2 hinv_pos.le).trans_eq
      (by dsimp [δ]; field_simp [hl.ne', hn_pos.ne'])
  have hw_im : |w.im| ≤ 1 / 3 + δ := by
    rw [show w.im = (3 * l)⁻¹ * z.im from im_ofReal_mul _ _, abs_mul, abs_of_pos hinv_pos]
    exact (mul_le_mul_of_nonneg_left hz3 hinv_pos.le).trans_eq
      (by dsimp [δ]; field_simp [hl.ne', hn_pos.ne'])
  let x₀ : ℝ := max (-2 / 3) (min 0 w.re)
  let y₀ : ℝ := max (-(1 / 3)) (min (1 / 3) w.im)
  let w₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  have hx₀_b : -2 / 3 ≤ x₀ ∧ x₀ ≤ 0 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hy₀_b : |y₀| ≤ 1 / 3 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hw₀_mem : w₀ ∈ shirokovSquare (1 / 3) := by
    rw [mem_shirokovSquare_iff, show w₀.re = x₀ by simp [w₀], show w₀.im = y₀ by simp [w₀]]
    exact ⟨by linarith [hx₀_b.1], hx₀_b.2, hy₀_b⟩
  have hw₀_val : ‖shirokovBase.eval w₀‖ ≤ 1 := by
    have hsq := norm_eval_shirokovBase_sq_le_on_third hw₀_mem
    have hle1 : ‖shirokovBase.eval w₀‖ ^ 2 ≤ 1 ^ 2 := by linarith [hw₀_mem.2.1]
    nlinarith [norm_nonneg (shirokovBase.eval w₀)]
  have hdx : |w.re - x₀| ≤ 2 * δ :=
    abs_sub_clamp_le (by norm_num) (by positivity) hw_re1 (by linarith)
  have hdy : |w.im - y₀| ≤ δ :=
    abs_sub_clamp_le (by norm_num) hδ0 (by linarith [(abs_le.1 hw_im).1]) (abs_le.1 hw_im).2
  have hdiff_norm : ‖w - w₀‖ ≤ B / (l * n) := by
    have hdecomp : w - w₀ = ((w.re - x₀ : ℝ) : ℂ) + ((w.im - y₀ : ℝ) : ℂ) * I := by
      calc w - w₀ = ((w.re : ℂ) + (w.im : ℂ) * I) - w₀ := by rw [re_add_im w]
        _ = ((w.re - x₀ : ℝ) : ℂ) + ((w.im - y₀ : ℝ) : ℂ) * I := by dsimp [w₀]; push_cast; ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add hdx hdy).trans_eq (by dsimp [δ]; field_simp [hl.ne', hn_pos.ne']; ring)
  have hw₀_norm : ‖w₀‖ ≤ 1 := by
    have hx₀_abs : |x₀| ≤ 2 / 3 := by rw [abs_of_nonpos hx₀_b.2]; linarith
    refine (norm_add_le _ _).trans ?_
    simpa [w₀] using (add_le_add hx₀_abs hy₀_b).trans_eq (by norm_num)
  have hdiff_coarse : B / (l * n) ≤ B / l := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hn))
  have hw_norm : ‖w‖ ≤ R := by
    rw [show w = w₀ + (w - w₀) by ring]
    exact (norm_add_le _ _).trans (add_le_add hw₀_norm (hdiff_norm.trans hdiff_coarse))
  have hw₀_norm_R : ‖w₀‖ ≤ R := hw₀_norm.trans hR1
  have hlip : ‖shirokovBase.eval w - shirokovBase.eval w₀‖ ≤ M / n := by
    rw [show shirokovBase.eval w - shirokovBase.eval w₀ =
        (w - w₀) * (1 + w + w₀ + w ^ 2 + w * w₀ + w₀ ^ 2) by simp only [eval_shirokovBase]; ring,
      Complex.norm_mul]
    have hsum_norm : ‖1 + w + w₀ + w ^ 2 + w * w₀ + w₀ ^ 2‖ ≤ 1 + 2 * R + 3 * R ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
      have h2 := mul_le_mul hw_norm hw₀_norm_R (norm_nonneg _) (by positivity)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hw₀_norm_R 2
      have ht1 := norm_add_le (1 + w + w₀ + w ^ 2 + w * w₀) (w₀ ^ 2)
      have ht2 := norm_add_le (1 + w + w₀ + w ^ 2) (w * w₀)
      have ht3 := norm_add_le (1 + w + w₀) (w ^ 2)
      have ht4 := norm_add_le (1 + w) w₀
      have ht5 := norm_add_le (1 : ℂ) w
      simp only [Complex.norm_pow, Complex.norm_mul, norm_one] at ht1 ht2 ht3 ht4 ht5
      linarith
    exact (mul_le_mul hdiff_norm hsum_norm (norm_nonneg _)
      (div_nonneg hB (by positivity))).trans_eq (by dsimp [M]; field_simp [hl.ne', hn_pos.ne'])
  have hstep : ‖shirokovBase.eval w‖ ≤ Real.exp (M / n) := by
    rw [show shirokovBase.eval w =
      shirokovBase.eval w₀ + (shirokovBase.eval w - shirokovBase.eval w₀) by ring]
    exact ((norm_add_le _ _).trans (add_le_add hw₀_val hlip)).trans
      (by linarith [Real.add_one_le_exp (M / n)])
  rw [eval_shirokovPoly, Complex.norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hstep n).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']

/-- Exponential interior decay of `shirokovPoly l n` on $\{z \in S_l \mid \mathrm{Re}\,z \le
-\varepsilon l\}$ for $0 < l$ and $0 < \varepsilon < 1$. -/
theorem norm_eval_shirokovPoly_le_exp_of_re_le {l ε : ℝ} (hl : 0 < l) (hε0 : 0 < ε)
    (hε1 : ε < 1) (n : ℕ) {z : ℂ} (hz : z ∈ shirokovSquare l) (hre : z.re ≤ -ε * l) :
    ‖(shirokovPoly l n).eval z‖ ≤ Real.exp (-(ε / 12) * n) := by
  let w : ℂ := (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z
  have hw : w ∈ shirokovSquare (1 / 3) := scale_mem_shirokovSquare_third hl hz
  have hinv_pos : 0 < (3 * l)⁻¹ := inv_pos.2 (by positivity)
  have hw_re : w.re ≤ -ε / 3 := by
    rw [show w.re = (3 * l)⁻¹ * z.re from re_ofReal_mul _ _]
    exact (mul_le_mul_of_nonneg_left hre hinv_pos.le).trans_eq (by field_simp [hl.ne'])
  have hsq : ‖shirokovBase.eval w‖ ^ 2 ≤ (1 - ε / 12) ^ 2 := by
    have h1 := norm_eval_shirokovBase_sq_le_on_third hw
    have h3 : 1 - ε / 6 < (1 - ε / 12) ^ 2 := by nlinarith [sq_pos_of_pos hε0]
    linarith
  have hpos_rhs : 0 < 1 - ε / 12 := by linarith [hε1]
  have hbase : ‖shirokovBase.eval w‖ ≤ 1 - ε / 12 := by
    nlinarith [norm_nonneg (shirokovBase.eval w)]
  have hexp : 1 - ε / 12 ≤ Real.exp (-(ε / 12)) := by linarith [Real.add_one_le_exp (-(ε / 12))]
  rw [eval_shirokovPoly, Complex.norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hbase.trans hexp) n).trans_eq ?_
  rw [← Real.exp_nat_mul]; ring_nf

/-- **Shirokov's fast-decreasing polynomial lemma** on `shirokovSquare l` ($0 < l$): uniform bounds
on $S_l$ and $S_{l + c/n}$ together with exponential decay strictly inside $S_l$. -/
theorem exists_shirokovImprovingPoly {l : ℝ} (hl : 0 < l) :
    ∃ (C c : ℝ) (c_eps : ℝ → ℝ),
      0 < C ∧ 0 < c ∧ (∀ ε, 0 < ε → ε < 1 → 0 < c_eps ε) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ (R_n p : ℂ[X]),
        R_n.natDegree = 3 * n ∧ R_n = 1 + Polynomial.X * p ∧
        (∀ z ∈ shirokovSquare l, ‖R_n.eval z‖ ≤ 1) ∧
        (∀ z ∈ shirokovSquare (l + c / n), ‖R_n.eval z‖ ≤ C) ∧
        ∀ ε, 0 < ε → ε < 1 → ∀ z ∈ shirokovSquare l,
          ε * l ≤ Metric.infDist z (frontier (shirokovSquare l)) →
          ‖R_n.eval z‖ ≤ C * Real.exp (-c_eps ε * n) := by
  obtain ⟨C, hC1, hC_fat⟩ := norm_eval_shirokovPoly_fattened_le hl zero_le_one
  refine ⟨C, 1, fun ε ↦ ε / 12, by linarith, zero_lt_one, fun ε hε0 _ ↦ by linarith, fun n hn ↦ ?_⟩
  obtain ⟨p, hp_eq, _⟩ := exists_eq_one_add_X_mul_shirokovPoly l n
  refine ⟨shirokovPoly l n, p, natDegree_shirokovPoly hl n, hp_eq,
    fun z hz ↦ norm_eval_shirokovPoly_le_one hl n hz,
    fun z hz ↦ hC_fat n hn z (shirokovSquare_subset_fattened (by positivity) hz),
    fun ε hε0 hε1 z hz hdist ↦ ?_⟩
  have hre_dist := re_le_neg_infDist_frontier_shirokovSquare hl hz
  exact (norm_eval_shirokovPoly_le_exp_of_re_le hl hε0 hε1 n hz (by linarith)).trans
    ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le))

/-- Rotated and translated Shirokov polynomial `(shirokovPoly l m).comp (C u * (X - C ζ))`
evaluating to `(shirokovPoly l m).eval (u * (z - ζ))` at $z$. -/
noncomputable def shirokovTranslatedPoly (l : ℝ) (m : ℕ) (u ζ : ℂ) : ℂ[X] :=
  (shirokovPoly l m).comp (Polynomial.C u * (Polynomial.X - Polynomial.C ζ))

/-- Definitional formula for `shirokovTranslatedPoly`. -/
theorem shirokovTranslatedPoly_def (l : ℝ) (m : ℕ) (u ζ : ℂ) :
    shirokovTranslatedPoly l m u ζ =
      (shirokovPoly l m).comp (Polynomial.C u * (Polynomial.X - Polynomial.C ζ)) := by rfl

@[simp, grind =]
theorem eval_shirokovTranslatedPoly (l : ℝ) (m : ℕ) (u ζ z : ℂ) :
    (shirokovTranslatedPoly l m u ζ).eval z = (shirokovPoly l m).eval (u * (z - ζ)) := by
  simp [shirokovTranslatedPoly]

/-- Degree bound `(shirokovTranslatedPoly l m u ζ).natDegree ≤ 3 * m` for $0 < l$. -/
theorem natDegree_shirokovTranslatedPoly_le {l : ℝ} (hl : 0 < l) (m : ℕ) (u ζ : ℂ) :
    (shirokovTranslatedPoly l m u ζ).natDegree ≤ 3 * m := by
  rw [shirokovTranslatedPoly_def]
  refine Polynomial.natDegree_comp_le.trans ?_
  rw [natDegree_shirokovPoly hl m]
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_sub_le_one u ζ)).trans_eq (mul_one _)

end Papers.arxiv_2210_09567
