module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, Nicolae R.
   Pascu, "Convex ordering of P\'{o}lya random variables and monotonicity of the error estimate
   of Bernstein-Stancu operators", arXiv:2201.05870, https://arxiv.org/abs/2201.05870. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, and
Nicolae R. Pascu, "Convex ordering of Pólya random variables and monotonicity of the error
estimate of Bernstein-Stancu operators", arXiv:2201.05870 (v1),
https://arxiv.org/abs/2201.05870. Original paper copyright (c) 2022 Diana Meleşteu,
Mihai N. Pascu, and Nicolae R. Pascu, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05870.BernsteinStancu

import Papers.arxiv_2201_05870.PolyaConvexOrder

/-!
# Error Monotonicity of Bernstein–Stancu Operators and Optimality of Bernstein and Pascu Operators

This module formalizes the main approximation-theoretic theorem of Section 4 and the optimality
consequences for the Bernstein operator $B_n$ and Pascu operator $R_n$ from Section 1 of Diana
Meleşteu, Mihai N. Pascu, and Nicolae R. Pascu, *Convex ordering of Pólya random variables and
monotonicity of the error estimate of Bernstein-Stancu operators*
(`main.tex`, `arXiv:2201.05870v1`), proved in Lean with standard
axioms:

1. **Monotonicity of Bernstein–Stancu values and error estimates**: for any $f : \mathbb{R} \to
   \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and $x \in [0, 1]$, both $c \mapsto P_n^c(f; x)$ and
   $c \mapsto |P_n^c(f; x) - f(x)|$ are non-decreasing on the admissible parameter ray
   $[-\min(x, 1 - x) / (n - 1), \infty)$ (together with general $n \ge 1$ endpoint-admissibility
   forms).
2. **Strict error monotonicity and exact characterization under $B_n f(x) \ne B_1 f(x)$**: if
   moreover $B_n(f)(x) \ne B_1(f)(x)$ (equivalently $P_n^0(f; x) \ne P_1^0(f; x)$), then both
   $c \mapsto P_n^c(f; x)$ and $c \mapsto |P_n^c(f; x) - f(x)|$ are strictly increasing on
   $[-\min(x, 1 - x) / (n - 1), \infty)$, including subtype-domain formulations for functions
   $g : [0, 1] \to \mathbb{R}$ via `Set.IccExtend`. Conversely, when $B_n(f)(x) = B_1(f)(x)$,
   $P_n^c(f; x) = B_1(f)(x)$ across all admissible $c$, making $B_n(f)(x) \ne B_1(f)(x)$ both
   necessary and sufficient for strict error monotonicity on $[-\min(x, 1 - x) / (n - 1), \infty)$.
3. **Optimality of the Bernstein ($B_n$) and Pascu ($R_n$) operators**: among Stancu's
   non-negative replacement parameters $c \ge 0$, the Bernstein operator $B_n = P_n^0$ achieves
   the minimal pointwise approximation error for convex functions (strictly for $c > 0$ when
   $B_n(f)(x) \ne B_1(f)(x)$); among all admissible replacement parameters
   $c \ge -\min(x, 1 - x) / (n - 1)$, the Pascu operator $R_n$ achieves the global minimum error
   and strictly improves upon $B_n$ whenever $n \ge 2$ and $B_n(f)(x) \ne B_1(f)(x)$ (deducing
   $x \in (0, 1)$ directly from $B_n(f)(x) \ne B_1(f)(x)$).
4. **Intended-domain non-vacuity and sharpness witnesses**: joint witnesses for $f(t) = t^2$ at
   $n = 3$, $x = 1 / 2$, a discontinuous-at-endpoints convex witness $f = \mathbf{1}_{\{0, 1\}}$
   confirming that endpoint continuity is unnecessary, and affine sharpness witnesses refuting
   strict monotonicity when $B_n(f)(x) = B_1(f)(x)$.

## Main declarations

- `Papers.arxiv_2201_05870.bernsteinStancuOperator_le_of_convexOn_admissible`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_le_of_convexOn`,
  `Papers.arxiv_2201_05870.monotoneOn_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le_admissible`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le_of_lt`,
  `Papers.arxiv_2201_05870.monotoneOn_abs_bernsteinStancuOperator_sub`: monotonicity in $c$ of
  $P_n^c(f; x)$ and $|P_n^c(f; x) - f(x)|$ for functions convex on $[0, 1]$.
- `Papers.arxiv_2201_05870.bernsteinStancuOperator_lt_of_convexOn`,
  `Papers.arxiv_2201_05870.strictMonoOn_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_lt`,
  `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_sub`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_lt_of_zero_ne`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_eq_eval_bernsteinOperator_one_of_eq`,
  `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_sub_iff`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_iccExtend_sub_le`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_iccExtend_sub_lt`: strict monotonicity
  under $B_n(f)(x) \ne B_1(f)(x)$, exact necessary-and-sufficient characterization, and
  $[0, 1]$-subtype formulations.
- `Papers.arxiv_2201_05870.eval_bernsteinOperator_le_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.eval_bernsteinOperator_lt_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.abs_eval_bernsteinOperator_sub_le`,
  `Papers.arxiv_2201_05870.abs_eval_bernsteinOperator_sub_lt`: optimality of the Bernstein
  operator $B_n$ among non-negative replacement parameters $c \ge 0$.
- `Papers.arxiv_2201_05870.pascuOperator_le_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.pascuOperator_lt_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_le`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_lt`,
  `Papers.arxiv_2201_05870.mem_Ioo_of_eval_bernsteinOperator_ne_one`,
  `Papers.arxiv_2201_05870.pascuOperator_le_eval_bernsteinOperator`,
  `Papers.arxiv_2201_05870.pascuOperator_lt_eval_bernsteinOperator`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_le_eval_bernsteinOperator`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_lt_eval_bernsteinOperator`: global optimality of
  the Pascu operator $R_n$ across all admissible replacement parameters and strict improvement
  over $B_n$.
- `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_three_sq_half`,
  `Papers.arxiv_2201_05870.exists_strictMonoOn_abs_bernsteinStancuOperator_sub_witness`,
  `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_ite_endpoint_three_half`,
  `Papers.arxiv_2201_05870.exists_not_continuousOn_strictMonoOn_abs_bernsteinStancuOperator_sub`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_affine_sub_eq_zero`,
  `Papers.arxiv_2201_05870.not_strictMonoOn_abs_bernsteinStancuOperator_affine_sub`,
  `Papers.arxiv_2201_05870.not_strictMonoOn_abs_bernsteinStancuOperator_two_mul_add_one`:
  concrete quadratic, discontinuous-endpoint convex, and affine hypothesis-sharpness witnesses.

## Source correspondence

- `main.tex` (,
  , lines 604–616 and 630–640): formalized as
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_le_of_convexOn_admissible`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_le_of_convexOn`,
  `Papers.arxiv_2201_05870.monotoneOn_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le_admissible`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le_of_lt`, and
  `Papers.arxiv_2201_05870.monotoneOn_abs_bernsteinStancuOperator_sub`.
- `main.tex` (,
  –, lines 617–628 and 641–706): formalized as
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_lt_of_convexOn`,
  `Papers.arxiv_2201_05870.strictMonoOn_bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_lt`,
  `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_sub`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_lt_of_zero_ne`,
  `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_sub_iff`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_iccExtend_sub_le`, and
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_iccExtend_sub_lt`.
- `main.tex` (Section 1 lines 106–112 and Section 2
  –): formalized as
  `Papers.arxiv_2201_05870.abs_eval_bernsteinOperator_sub_le`,
  `Papers.arxiv_2201_05870.abs_eval_bernsteinOperator_sub_lt`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_le`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_lt`,
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_le_eval_bernsteinOperator`, and
  `Papers.arxiv_2201_05870.abs_pascuOperator_sub_lt_eval_bernsteinOperator`.

## Formalization Notes

None.
-/

@[expose] public section

open ProbabilityTheory PaperLib PaperLib.ProbabilityTheory
open scoped BigOperators Polynomial

namespace Papers.arxiv_2201_05870

/-! ### Monotonicity of Bernstein–Stancu values and error estimates -/

section ErrorMonotonicity

private lemma endpoint_nonneg_of_le {n : ℕ} {x c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₁ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₁)
    (hc : c₁ ≤ c₂) :
    0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₂ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₂ := by
  have hmul : ((n - 1 : ℕ) : ℝ) * c₁ ≤ ((n - 1 : ℕ) : ℝ) * c₂ :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  exact ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩

private lemma endpoint_nonneg_of_ge_neg_min_div {n : ℕ} (hn : 2 ≤ n) {x c : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) :
    0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c :=
  (isPolyaStepAdmissible_unit_iff hx).mp
    ((isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr hc)

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 1$, $x \in [0, 1]$,
and admissible replacement parameters $c_1 \le c_2$ satisfying $0 \le x + (n - 1) c_1$ and
$0 \le 1 - x + (n - 1) c_1$, the Bernstein–Stancu value satisfies
$P_n^{c_1}(f; x) \le P_n^{c_2}(f; x)$. -/
theorem bernsteinStancuOperator_le_of_convexOn_admissible {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₁ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₁)
    (hc : c₁ ≤ c₂) :
    bernsteinStancuOperator n c₁ f x ≤ bernsteinStancuOperator n c₂ f x := by
  rw [bernsteinStancuOperator_apply, bernsteinStancuOperator_apply,
    polyaApproxOperator_apply, polyaApproxOperator_apply]
  exact sum_polyaStepProb_mul_le_of_convexOn_Icc hf hx hn hc₁ hc

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$,
and replacement parameters $-\min(x, 1 - x) / (n - 1) \le c_1 \le c_2$, the Bernstein–Stancu value
satisfies $P_n^{c_1}(f; x) \le P_n^{c_2}(f; x)$. -/
theorem bernsteinStancuOperator_le_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ ≤ c₂) :
    bernsteinStancuOperator n c₁ f x ≤ bernsteinStancuOperator n c₂ f x := by
  rw [bernsteinStancuOperator_apply, bernsteinStancuOperator_apply,
    polyaApproxOperator_apply, polyaApproxOperator_apply]
  exact sum_polyaStepProb_mul_le_of_convexOn_Icc_of_ge_neg_min_div hf hx hn hc₁ hc

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and
$x \in [0, 1]$, $c \mapsto P_n^c(f; x)$ is monotone on $[-\min(x, 1 - x) / (n - 1), \infty)$. -/
theorem monotoneOn_bernsteinStancuOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun c ↦ bernsteinStancuOperator n c f x)
      (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) :=
  fun _ hc₁ _ _ hc ↦ bernsteinStancuOperator_le_of_convexOn hf hn hx hc₁ hc

/-- Endpoint-admissibility form of Bernstein–Stancu error monotonicity: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 1$, $x \in [0, 1]$, and admissible
parameters $c_1 \le c_2$ satisfying $0 \le x + (n - 1) c_1$ and $0 \le 1 - x + (n - 1) c_1$,
$|P_n^{c_1}(f; x) - f(x)| \le |P_n^{c_2}(f; x) - f(x)|$. -/
theorem abs_bernsteinStancuOperator_sub_le_admissible {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₁ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₁)
    (hc : c₁ ≤ c₂) :
    |bernsteinStancuOperator n c₁ f x - f x| ≤
      |bernsteinStancuOperator n c₂ f x - f x| := by
  have hc₂ := endpoint_nonneg_of_le hc₁ hc
  rw [abs_bernsteinStancuOperator_sub_eq hf hn hx hc₁,
    abs_bernsteinStancuOperator_sub_eq hf hn hx hc₂]
  exact sub_le_sub_right (bernsteinStancuOperator_le_of_convexOn_admissible hf hn hx hc₁ hc) (f x)

/-- **Monotonicity of the Bernstein–Stancu error estimate**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$, and replacement
parameters $-\min(x, 1 - x) / (n - 1) \le c_1 \le c_2$,
$|P_n^{c_1}(f; x) - f(x)| \le |P_n^{c_2}(f; x) - f(x)|$. -/
theorem abs_bernsteinStancuOperator_sub_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ ≤ c₂) :
    |bernsteinStancuOperator n c₁ f x - f x| ≤
      |bernsteinStancuOperator n c₂ f x - f x| :=
  abs_bernsteinStancuOperator_sub_le_admissible hf (by omega) hx
    (endpoint_nonneg_of_ge_neg_min_div hn hx hc₁) hc

/-- Strict-parameter-inequality form of `abs_bernsteinStancuOperator_sub_le`: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$, and
$-\min(x, 1 - x) / (n - 1) \le c_1 < c_2$,
$|P_n^{c_1}(f; x) - f(x)| \le |P_n^{c_2}(f; x) - f(x)|$. -/
theorem abs_bernsteinStancuOperator_sub_le_of_lt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂) :
    |bernsteinStancuOperator n c₁ f x - f x| ≤
      |bernsteinStancuOperator n c₂ f x - f x| :=
  abs_bernsteinStancuOperator_sub_le hf hn hx hc₁ hc.le

/-- **Monotonicity of the Bernstein–Stancu error function**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and $x \in [0, 1]$, the absolute
approximation error $c \mapsto |P_n^c(f; x) - f(x)|$ is monotone on
$[-\min(x, 1 - x) / (n - 1), \infty)$. -/
theorem monotoneOn_abs_bernsteinStancuOperator_sub {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun c ↦ |bernsteinStancuOperator n c f x - f x|)
      (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) :=
  fun _ hc₁ _ _ hc ↦ abs_bernsteinStancuOperator_sub_le hf hn hx hc₁ hc

end ErrorMonotonicity

/-! ### Strict monotonicity under $B_n f(x) \ne B_1 f(x)$ and exact characterization -/

section StrictErrorMonotonicity

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$
satisfying $B_n(f)(x) \ne B_1(f)(x)$, and replacement parameters
$-\min(x, 1 - x) / (n - 1) \le c_1 < c_2$, the Bernstein–Stancu value satisfies the strict
inequality $P_n^{c_1}(f; x) < P_n^{c_2}(f; x)$. -/
theorem bernsteinStancuOperator_lt_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c₁ c₂ : ℝ} (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂) :
    bernsteinStancuOperator n c₁ f x < bernsteinStancuOperator n c₂ f x := by
  refine lt_of_le_of_ne (bernsteinStancuOperator_le_of_convexOn hf hn hx hc₁ hc.le) fun heq ↦ hne ?_
  refine eval_bernsteinOperator_eq_one_of_bernsteinStancuOperator_const f hn hx hc₁ hc
    (C := bernsteinStancuOperator n c₁ f x) fun c hc_mem ↦ le_antisymm ?_ ?_
  · rw [heq]
    exact bernsteinStancuOperator_le_of_convexOn hf hn hx (hc₁.trans hc_mem.1) hc_mem.2
  · exact bernsteinStancuOperator_le_of_convexOn hf hn hx hc₁ hc_mem.1

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and
$x \in [0, 1]$ with $B_n(f)(x) \ne B_1(f)(x)$, $c \mapsto P_n^c(f; x)$ is strictly increasing on
$[-\min(x, 1 - x) / (n - 1), \infty)$. -/
theorem strictMonoOn_bernsteinStancuOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x) :
    StrictMonoOn (fun c ↦ bernsteinStancuOperator n c f x)
      (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) :=
  fun _ hc₁ _ _ hc ↦ bernsteinStancuOperator_lt_of_convexOn hf hn hx hne hc₁ hc

/-- **Strict monotonicity of the Bernstein–Stancu error estimate**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$ satisfying
$B_n(f)(x) \ne B_1(f)(x)$, and replacement parameters $-\min(x, 1 - x) / (n - 1) \le c_1 < c_2$,
$|P_n^{c_1}(f; x) - f(x)| < |P_n^{c_2}(f; x) - f(x)|$. -/
theorem abs_bernsteinStancuOperator_sub_lt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c₁ c₂ : ℝ} (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂) :
    |bernsteinStancuOperator n c₁ f x - f x| <
      |bernsteinStancuOperator n c₂ f x - f x| := by
  have hadm₁ := endpoint_nonneg_of_ge_neg_min_div hn hx hc₁
  have hadm₂ := endpoint_nonneg_of_ge_neg_min_div hn hx (hc₁.trans hc.le)
  rw [abs_bernsteinStancuOperator_sub_eq hf (by omega) hx hadm₁,
    abs_bernsteinStancuOperator_sub_eq hf (by omega) hx hadm₂]
  exact sub_lt_sub_right (bernsteinStancuOperator_lt_of_convexOn hf hn hx hne hc₁ hc) (f x)

/-- **Strict monotonicity of the Bernstein–Stancu error function**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and $x \in [0, 1]$ satisfying
$B_n(f)(x) \ne B_1(f)(x)$, the absolute approximation error $c \mapsto |P_n^c(f; x) - f(x)|$ is
strictly increasing on $[-\min(x, 1 - x) / (n - 1), \infty)$. -/
theorem strictMonoOn_abs_bernsteinStancuOperator_sub {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x) :
    StrictMonoOn (fun c ↦ |bernsteinStancuOperator n c f x - f x|)
      (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) :=
  fun _ hc₁ _ _ hc ↦ abs_bernsteinStancuOperator_sub_lt hf hn hx hne hc₁ hc

/-- Equivalent zero-step formulation of `abs_bernsteinStancuOperator_sub_lt` using the identity
$B_m(f)(x) = P_m^0(f; x)$ directly: if $f$ is convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$,
$P_n^0(f; x) \ne P_1^0(f; x)$, and $-\min(x, 1 - x) / (n - 1) \le c_1 < c_2$, then
$|P_n^{c_1}(f; x) - f(x)| < |P_n^{c_2}(f; x) - f(x)|$. -/
theorem abs_bernsteinStancuOperator_sub_lt_of_zero_ne {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : bernsteinStancuOperator n 0 f x ≠ bernsteinStancuOperator 1 0 f x)
    {c₁ c₂ : ℝ} (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂) :
    |bernsteinStancuOperator n c₁ f x - f x| <
      |bernsteinStancuOperator n c₂ f x - f x| := by
  rw [bernsteinStancuOperator_zero_eq_eval_bernsteinOperator,
    bernsteinStancuOperator_zero_eq_eval_bernsteinOperator] at hne
  exact abs_bernsteinStancuOperator_sub_lt hf hn hx hne hc₁ hc

/-- Converse constancy when $B_n(f)(x) = B_1(f)(x)$: if $f : \mathbb{R} \to \mathbb{R}$ is convex
on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$, and $B_n(f)(x) = B_1(f)(x)$, then
$P_n^c(f; x) = B_1(f)(x)$ for every admissible replacement parameter
$c \ge -\min(x, 1 - x) / (n - 1)$. -/
theorem bernsteinStancuOperator_eq_eval_bernsteinOperator_one_of_eq {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (heq : (Polynomial.bernsteinOperator n f).eval x =
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c : ℝ} (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) :
    bernsteinStancuOperator n c f x = (Polynomial.bernsteinOperator 1 f).eval x := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hc0 : 0 ≤ c := by simpa using hc
    have hpos : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c := by linarith [mul_nonneg hn1_pos.le hc0]
    rw [bernsteinStancuOperator_eval_zero n hpos f, Polynomial.eval_zero_bernsteinOperator]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hc0 : 0 ≤ c := by simpa using hc
      have hpos : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c := by linarith [mul_nonneg hn1_pos.le hc0]
      rw [bernsteinStancuOperator_eval_one (by omega) hpos f,
        Polynomial.eval_one_bernsteinOperator one_ne_zero]
    · let L : ℝ → ℝ := fun t ↦ (f 1 - f 0) * t + f 0
      have hLx : L x = (Polynomial.bernsteinOperator 1 f).eval x := by
        rw [eval_bernsteinOperator_one]
        dsimp only [L]
        ring
      have hnode_le : ∀ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) ≤ L ((k : ℝ) / n) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have ht0 : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn_pos.le
        have ht1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)
        have hconv := hf.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 ((k : ℝ) / n))
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
        refine hconv.trans_eq ?_
        dsimp only [L]
        ring
      have hp_pos : ∀ k ∈ Finset.range (n + 1), 0 < polyaStepProb n x (1 - x) 0 k := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [polyaStepProb_def, add_sub_cancel, Polynomial.ascStepFactorial_zero_right,
          Polynomial.ascStepFactorial_zero_right, Polynomial.ascStepFactorial_zero_right,
          one_pow, div_one]
        have hchoose : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
        have hx1' : 0 < 1 - x := sub_pos.mpr hx1
        positivity
      have hadm0 : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * 0 ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * 0 :=
        ⟨by simp [hx0.le], by simp [sub_nonneg.mpr hx1.le]⟩
      have hsum_eq : ∑ k ∈ Finset.range (n + 1),
          (L ((k : ℝ) / n) - f ((k : ℝ) / n)) * polyaStepProb n x (1 - x) 0 k = 0 := by
        have hL0 : bernsteinStancuOperator n 0 L x = L x :=
          bernsteinStancuOperator_affine (by omega) hx hadm0 (f 1 - f 0) (f 0)
        have hf0 : bernsteinStancuOperator n 0 f x = L x := by
          rw [bernsteinStancuOperator_zero_eq_eval_bernsteinOperator, heq, hLx]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← polyaApproxOperator_apply, ← bernsteinStancuOperator_apply,
          ← polyaApproxOperator_apply, ← bernsteinStancuOperator_apply, hL0, hf0, sub_self]
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
        mul_nonneg (sub_nonneg.mpr (hnode_le k hk)) (hp_pos k hk).le).mp hsum_eq
      have hagree : bernsteinStancuOperator n c f x = bernsteinStancuOperator n c L x := by
        rw [bernsteinStancuOperator_apply, bernsteinStancuOperator_apply,
          polyaApproxOperator_apply, polyaApproxOperator_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsub0 : L ((k : ℝ) / n) - f ((k : ℝ) / n) = 0 :=
          (mul_eq_zero.mp (hterm_zero k hk)).resolve_right (hp_pos k hk).ne'
        rw [sub_eq_zero.mp hsub0]
      rw [hagree, bernsteinStancuOperator_affine (by omega) hx
        (endpoint_nonneg_of_ge_neg_min_div hn hx hc) (f 1 - f 0) (f 0), ← hLx]

/-- **Necessary and sufficient criterion for strict error monotonicity**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and $x \in [0, 1]$, the absolute
approximation error $c \mapsto |P_n^c(f; x) - f(x)|$ is strictly increasing on
$[-\min(x, 1 - x) / (n - 1), \infty)$ if and only if $B_n(f)(x) \ne B_1(f)(x)$. -/
theorem strictMonoOn_abs_bernsteinStancuOperator_sub_iff {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    StrictMonoOn (fun c ↦ |bernsteinStancuOperator n c f x - f x|)
        (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) ↔
      (Polynomial.bernsteinOperator n f).eval x ≠
        (Polynomial.bernsteinOperator 1 f).eval x := by
  refine ⟨fun hstrict heq ↦ ?_, strictMonoOn_abs_bernsteinStancuOperator_sub hf hn hx⟩
  let c₀ : ℝ := -min x (1 - x) / ((n : ℝ) - 1)
  have hc₀ : c₀ ∈ Set.Ici c₀ := Set.mem_Ici.mpr le_rfl
  have hc₁ : c₀ + 1 ∈ Set.Ici c₀ := Set.mem_Ici.mpr (by linarith)
  have hlt := hstrict hc₀ hc₁ (by linarith)
  dsimp only [c₀] at hlt
  rw [bernsteinStancuOperator_eq_eval_bernsteinOperator_one_of_eq hf hn hx heq le_rfl,
    bernsteinStancuOperator_eq_eval_bernsteinOperator_one_of_eq hf hn hx heq (by linarith)] at hlt
  exact lt_irrefl _ hlt

/-- Subtype-domain formulation of Bernstein–Stancu error monotonicity for functions
$g : [0, 1] \to \mathbb{R}$ extended via `Set.IccExtend`: if `Set.IccExtend zero_le_one g` is
convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$, and
$-\min(x, 1 - x) / (n - 1) \le c_1 \le c_2$, then
$|P_n^{c_1}(\widetilde{g}; x) - g(x)| \le |P_n^{c_2}(\widetilde{g}; x) - g(x)|$. -/
theorem abs_bernsteinStancuOperator_iccExtend_sub_le {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : ConvexOn ℝ (Set.Icc 0 1) (Set.IccExtend zero_le_one g))
    {n : ℕ} (hn : 2 ≤ n) (x : Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ}
    (hc₁ : -min (x : ℝ) (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ ≤ c₂) :
    |bernsteinStancuOperator n c₁ (Set.IccExtend zero_le_one g) x - g x| ≤
      |bernsteinStancuOperator n c₂ (Set.IccExtend zero_le_one g) x - g x| := by
  simpa only [Set.IccExtend_of_mem zero_le_one g x.2] using
    abs_bernsteinStancuOperator_sub_le hg hn x.2 hc₁ hc

/-- Subtype-domain formulation of strict Bernstein–Stancu error monotonicity for functions
$g : [0, 1] \to \mathbb{R}$ extended via `Set.IccExtend`: if `Set.IccExtend zero_le_one g` is
convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$,
$B_n(\widetilde{g})(x) \ne B_1(\widetilde{g})(x)$, and
$-\min(x, 1 - x) / (n - 1) \le c_1 < c_2$, then
$|P_n^{c_1}(\widetilde{g}; x) - g(x)| < |P_n^{c_2}(\widetilde{g}; x) - g(x)|$. -/
theorem abs_bernsteinStancuOperator_iccExtend_sub_lt {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : ConvexOn ℝ (Set.Icc 0 1) (Set.IccExtend zero_le_one g))
    {n : ℕ} (hn : 2 ≤ n) (x : Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n (Set.IccExtend zero_le_one g)).eval (x : ℝ) ≠
      (Polynomial.bernsteinOperator 1 (Set.IccExtend zero_le_one g)).eval (x : ℝ))
    {c₁ c₂ : ℝ} (hc₁ : -min (x : ℝ) (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂) :
    |bernsteinStancuOperator n c₁ (Set.IccExtend zero_le_one g) x - g x| <
      |bernsteinStancuOperator n c₂ (Set.IccExtend zero_le_one g) x - g x| := by
  simpa only [Set.IccExtend_of_mem zero_le_one g x.2] using
    abs_bernsteinStancuOperator_sub_lt hg hn x.2 hne hc₁ hc

end StrictErrorMonotonicity

/-! ### Optimality corollaries for the Bernstein ($B_n$) and Pascu ($R_n$) operators -/

section BernsteinAndPascuOptimality

private lemma neg_min_div_nonpos {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -min x (1 - x) / ((n : ℝ) - 1) ≤ 0 := by
  have hmin : 0 ≤ min x (1 - x) := le_min hx.1 (sub_nonneg.mpr hx.2)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmin) (by linarith)

/-- Among non-negative replacement parameters $c \ge 0$, the Bernstein polynomial value lies below
every Bernstein–Stancu value for functions convex on $[0, 1]$: for $n \ge 1$, $x \in [0, 1]$, and
$0 \le c$, $B_n(f)(x) \le P_n^c(f; x)$. -/
theorem eval_bernsteinOperator_le_bernsteinStancuOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    (Polynomial.bernsteinOperator n f).eval x ≤ bernsteinStancuOperator n c f x := by
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
  exact bernsteinStancuOperator_le_of_convexOn_admissible hf hn hx
    ⟨by simp [hx.1], by simp [sub_nonneg.mpr hx.2]⟩ hc

/-- Strict comparison between Bernstein and positive-parameter Stancu operators: for $f$ convex on
$[0, 1]$, $n \ge 1$, $x \in [0, 1]$, $B_n(f)(x) \ne B_1(f)(x)$, and $0 < c$,
$B_n(f)(x) < P_n^c(f; x)$. -/
theorem eval_bernsteinOperator_lt_bernsteinStancuOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c : ℝ} (hc : 0 < c) :
    (Polynomial.bernsteinOperator n f).eval x < bernsteinStancuOperator n c f x := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact (hne rfl).elim
  · rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
    exact bernsteinStancuOperator_lt_of_convexOn hf hn2 hx hne (neg_min_div_nonpos hn2 hx) hc

/-- **Bernstein optimality among non-negative Stancu parameters**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 1$, $x \in [0, 1]$, and $c \ge 0$,
$|B_n(f)(x) - f(x)| \le |P_n^c(f; x) - f(x)|$. -/
theorem abs_eval_bernsteinOperator_sub_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    |(Polynomial.bernsteinOperator n f).eval x - f x| ≤
      |bernsteinStancuOperator n c f x - f x| := by
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
  exact abs_bernsteinStancuOperator_sub_le_admissible hf hn hx
    ⟨by simp [hx.1], by simp [sub_nonneg.mpr hx.2]⟩ hc

/-- **Strict Bernstein optimality among positive Stancu parameters**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 1$, $x \in [0, 1]$ satisfying
$B_n(f)(x) \ne B_1(f)(x)$, and $c > 0$,
$|B_n(f)(x) - f(x)| < |P_n^c(f; x) - f(x)|$. -/
theorem abs_eval_bernsteinOperator_sub_lt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c : ℝ} (hc : 0 < c) :
    |(Polynomial.bernsteinOperator n f).eval x - f x| <
      |bernsteinStancuOperator n c f x - f x| := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact (hne rfl).elim
  · rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
    exact abs_bernsteinStancuOperator_sub_lt hf hn2 hx hne (neg_min_div_nonpos hn2 hx) hc

/-- Global lower-bound property of the Pascu operator among all admissible replacement parameters:
for $f$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$, and $c \ge -\min(x, 1 - x) / (n - 1)$,
$R_n(f; x) \le P_n^c(f; x)$. -/
theorem pascuOperator_le_bernsteinStancuOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) :
    pascuOperator n f x ≤ bernsteinStancuOperator n c f x := by
  rw [pascuOperator_apply, pascuStep_apply]
  exact bernsteinStancuOperator_le_of_convexOn hf hn hx le_rfl hc

/-- Strict lower-bound property of the Pascu operator: for $f$ convex on $[0, 1]$, $n \ge 2$,
$x \in [0, 1]$ with $B_n(f)(x) \ne B_1(f)(x)$, and $c > -\min(x, 1 - x) / (n - 1)$,
$R_n(f; x) < P_n^c(f; x)$. -/
theorem pascuOperator_lt_bernsteinStancuOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c : ℝ} (hc : -min x (1 - x) / ((n : ℝ) - 1) < c) :
    pascuOperator n f x < bernsteinStancuOperator n c f x := by
  rw [pascuOperator_apply, pascuStep_apply]
  exact bernsteinStancuOperator_lt_of_convexOn hf hn hx hne le_rfl hc

/-- **Global optimality of the Pascu operator among all admissible Bernstein–Stancu operators**:
for any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$,
and any admissible replacement parameter $c \ge -\min(x, 1 - x) / (n - 1)$,
$|R_n(f; x) - f(x)| \le |P_n^c(f; x) - f(x)|$. -/
theorem abs_pascuOperator_sub_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) :
    |pascuOperator n f x - f x| ≤ |bernsteinStancuOperator n c f x - f x| := by
  rw [pascuOperator_apply, pascuStep_apply]
  exact abs_bernsteinStancuOperator_sub_le hf hn hx le_rfl hc

/-- **Strict global optimality of the Pascu operator**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, $x \in [0, 1]$ satisfying
$B_n(f)(x) \ne B_1(f)(x)$, and any parameter $c > -\min(x, 1 - x) / (n - 1)$,
$|R_n(f; x) - f(x)| < |P_n^c(f; x) - f(x)|$. -/
theorem abs_pascuOperator_sub_lt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x)
    {c : ℝ} (hc : -min x (1 - x) / ((n : ℝ) - 1) < c) :
    |pascuOperator n f x - f x| < |bernsteinStancuOperator n c f x - f x| := by
  rw [pascuOperator_apply, pascuStep_apply]
  exact abs_bernsteinStancuOperator_sub_lt hf hn hx hne le_rfl hc

/-- Whenever $n \ge 1$, $x \in [0, 1]$, and $B_n(f)(x) \ne B_1(f)(x)$, the evaluation point $x$
must lie strictly inside the open unit interval $(0, 1)$, since both $B_n(f)$ and $B_1(f)$
interpolate $f$ at the endpoints $0$ and $1$. -/
theorem mem_Ioo_of_eval_bernsteinOperator_ne_one {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x) :
    x ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · rintro rfl
    apply hne
    rw [Polynomial.eval_zero_bernsteinOperator, Polynomial.eval_zero_bernsteinOperator]
  · rintro rfl
    apply hne
    rw [Polynomial.eval_one_bernsteinOperator (by omega),
      Polynomial.eval_one_bernsteinOperator one_ne_zero]

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and
$x \in [0, 1]$, $R_n(f; x) \le B_n(f)(x)$. -/
theorem pascuOperator_le_eval_bernsteinOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pascuOperator n f x ≤ (Polynomial.bernsteinOperator n f).eval x := by
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
  exact pascuOperator_le_bernsteinStancuOperator hf hn hx (neg_min_div_nonpos hn hx)

/-- For any function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and
$x \in [0, 1]$ with $B_n(f)(x) \ne B_1(f)(x)$, $R_n(f; x) < B_n(f)(x)$. -/
theorem pascuOperator_lt_eval_bernsteinOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x) :
    pascuOperator n f x < (Polynomial.bernsteinOperator n f).eval x := by
  obtain ⟨hx0, hx1⟩ := mem_Ioo_of_eval_bernsteinOperator_ne_one (by omega) hx hne
  have hlt : -min x (1 - x) / ((n : ℝ) - 1) < 0 := by
    rw [← pascuStep_apply]
    exact pascuStep_lt_zero hn hx0 hx1
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
  exact pascuOperator_lt_bernsteinStancuOperator hf hn hx hne hlt

/-- **Pointwise error dominance of the Pascu operator over the Bernstein operator**: for any
function $f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and $x \in [0, 1]$,
$|R_n(f; x) - f(x)| \le |B_n(f)(x) - f(x)|$. -/
theorem abs_pascuOperator_sub_le_eval_bernsteinOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |pascuOperator n f x - f x| ≤ |(Polynomial.bernsteinOperator n f).eval x - f x| := by
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
  exact abs_pascuOperator_sub_le hf hn hx (neg_min_div_nonpos hn hx)

/-- **Strict error dominance of the Pascu operator over the Bernstein operator**: for any function
$f : \mathbb{R} \to \mathbb{R}$ convex on $[0, 1]$, $n \ge 2$, and $x \in [0, 1]$ satisfying
$B_n(f)(x) \ne B_1(f)(x)$, $|R_n(f; x) - f(x)| < |B_n(f)(x) - f(x)|$ (with $x \in (0, 1)$ forced
automatically by $B_n(f)(x) \ne B_1(f)(x)$). -/
theorem abs_pascuOperator_sub_lt_eval_bernsteinOperator {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : (Polynomial.bernsteinOperator n f).eval x ≠
      (Polynomial.bernsteinOperator 1 f).eval x) :
    |pascuOperator n f x - f x| < |(Polynomial.bernsteinOperator n f).eval x - f x| := by
  obtain ⟨hx0, hx1⟩ := mem_Ioo_of_eval_bernsteinOperator_ne_one (by omega) hx hne
  have hlt : -min x (1 - x) / ((n : ℝ) - 1) < 0 := by
    rw [← pascuStep_apply]
    exact pascuStep_lt_zero hn hx0 hx1
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator]
  exact abs_pascuOperator_sub_lt hf hn hx hne hlt

end BernsteinAndPascuOptimality

/-! ### Concrete intended-domain non-vacuity and hypothesis-sharpness witnesses -/

section NonVacuityAndSharpness

/-- Concrete strict monotonicity witness on $[-1 / 4, \infty)$ for the quadratic function
$f(t) = t^2$ at $n = 3$ and $x = 1 / 2$. -/
theorem strictMonoOn_abs_bernsteinStancuOperator_three_sq_half :
    StrictMonoOn
      (fun c ↦ |bernsteinStancuOperator 3 c (fun t : ℝ ↦ t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2|)
      (Set.Ici (-1 / 4)) := by
  have hbound : -min (1 / 2 : ℝ) (1 - 1 / 2) / (((3 : ℕ) : ℝ) - 1) = -1 / 4 := by
    rw [← pascuStep_apply]
    exact pascuStep_three_half
  rw [← hbound]
  exact strictMonoOn_abs_bernsteinStancuOperator_sub convexOn_Icc_sq (by decide)
    ⟨by norm_num, by norm_num⟩ eval_bernsteinOperator_three_sq_half_ne_one

/-- Joint intended-domain non-vacuity witness for strict Bernstein–Stancu error monotonicity and
the Pascu–Bernstein–Stancu strict error hierarchy, witnessed by $f(t) = t^2$, $n = 3$, and
$x = 1 / 2$. -/
theorem exists_strictMonoOn_abs_bernsteinStancuOperator_sub_witness :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      ConvexOn ℝ (Set.Icc 0 1) f ∧
      2 ≤ n ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧
      (Polynomial.bernsteinOperator n f).eval x ≠
        (Polynomial.bernsteinOperator 1 f).eval x ∧
      StrictMonoOn (fun c ↦ |bernsteinStancuOperator n c f x - f x|)
        (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) ∧
      |pascuOperator n f x - f x| <
        |(Polynomial.bernsteinOperator n f).eval x - f x| ∧
      |(Polynomial.bernsteinOperator n f).eval x - f x| <
        |bernsteinStancuOperator n 1 f x - f x| := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun t : ℝ ↦ t ^ 2, 3, 1 / 2, convexOn_Icc_sq, by decide, hx,
    eval_bernsteinOperator_three_sq_half_ne_one,
    strictMonoOn_abs_bernsteinStancuOperator_sub convexOn_Icc_sq (by decide) hx
      eval_bernsteinOperator_three_sq_half_ne_one,
    abs_pascuOperator_sub_lt_eval_bernsteinOperator convexOn_Icc_sq (by decide) hx
      eval_bernsteinOperator_three_sq_half_ne_one,
    abs_eval_bernsteinOperator_sub_lt convexOn_Icc_sq (by decide) hx
      eval_bernsteinOperator_three_sq_half_ne_one zero_lt_one⟩

private noncomputable def endpointIndicator (t : ℝ) : ℝ :=
  if t = 0 ∨ t = 1 then 1 else 0

private lemma convexOn_Icc_endpointIndicator :
    ConvexOn ℝ (Set.Icc 0 1) endpointIndicator := by
  refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [endpointIndicator, smul_eq_mul]
  have hfu : 0 ≤ (if u = 0 ∨ u = 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hfv : 0 ≤ (if v = 0 ∨ v = 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases hcomb : a * u + b * v = 0 ∨ a * u + b * v = 1
  · rw [ite_eq_left hcomb]
    rcases hcomb with h0 | h1
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        have hv0 : v = 0 := by simpa [hb1] using h0
        rw [zero_mul, zero_add, hb1, one_mul, ite_eq_left (Or.inl hv0)]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          have hu0 : u = 0 := by simpa [ha1] using h0
          rw [zero_mul, add_zero, ha1, one_mul, ite_eq_left (Or.inl hu0)]
        · have hau : 0 ≤ a * u := mul_nonneg ha_pos.le hu.1
          have hbv : 0 ≤ b * v := mul_nonneg hb_pos.le hv.1
          have hu0 : u = 0 :=
            (mul_eq_zero.mp (by linarith : a * u = 0)).resolve_left ha_pos.ne'
          have hv0 : v = 0 :=
            (mul_eq_zero.mp (by linarith : b * v = 0)).resolve_left hb_pos.ne'
          rw [ite_eq_left (Or.inl hu0), ite_eq_left (Or.inl hv0), mul_one, mul_one, hab]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        have hv1 : v = 1 := by simpa [hb1] using h1
        rw [zero_mul, zero_add, hb1, one_mul, ite_eq_left (Or.inr hv1)]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          have hu1 : u = 1 := by simpa [ha1] using h1
          rw [zero_mul, add_zero, ha1, one_mul, ite_eq_left (Or.inr hu1)]
        · have hau : 0 ≤ a * (1 - u) := mul_nonneg ha_pos.le (sub_nonneg.mpr hu.2)
          have hbv : 0 ≤ b * (1 - v) := mul_nonneg hb_pos.le (sub_nonneg.mpr hv.2)
          have hu1 : u = 1 := by
            have h1u : 1 - u = 0 :=
              (mul_eq_zero.mp (by linarith : a * (1 - u) = 0)).resolve_left ha_pos.ne'
            linarith
          have hv1 : v = 1 := by
            have h1v : 1 - v = 0 :=
              (mul_eq_zero.mp (by linarith : b * (1 - v) = 0)).resolve_left hb_pos.ne'
            linarith
          rw [ite_eq_left (Or.inr hu1), ite_eq_left (Or.inr hv1), mul_one, mul_one, hab]
  · rw [ite_eq_right hcomb]
    exact add_nonneg (mul_nonneg ha hfu) (mul_nonneg hb hfv)

private lemma not_continuousOn_Icc_endpointIndicator :
    ¬ ContinuousOn endpointIndicator (Set.Icc 0 1) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hcont 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) (by norm_num)
  let y : ℝ := min (δ / 2) (1 / 2)
  have hy_pos : 0 < y := lt_min (half_pos hδ_pos) (by norm_num)
  have hy_le : y ≤ 1 / 2 := min_le_right _ _
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy_pos.le, by linarith⟩
  have hdist_y : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hlt := hδ y hy_mem hdist_y
  have hy_ne0 : y ≠ 0 := hy_pos.ne'
  have hy_ne1 : y ≠ 1 := by linarith
  simp only [endpointIndicator, hy_ne0, hy_ne1, or_self, ite_false, true_or, ite_true,
    Real.dist_eq] at hlt
  norm_num at hlt

private lemma eval_bernsteinOperator_three_endpointIndicator_half :
    (Polynomial.bernsteinOperator 3 endpointIndicator).eval (1 / 2) = 1 / 4 := by
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator, bernsteinStancuOperator_apply,
    polyaApproxOperator_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only [endpointIndicator]
  norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]

private lemma eval_bernsteinOperator_three_endpointIndicator_half_ne_one :
    (Polynomial.bernsteinOperator 3 endpointIndicator).eval (1 / 2) ≠
      (Polynomial.bernsteinOperator 1 endpointIndicator).eval (1 / 2) := by
  rw [eval_bernsteinOperator_three_endpointIndicator_half, eval_bernsteinOperator_one]
  dsimp only [endpointIndicator]
  norm_num

private lemma pascuOperator_three_endpointIndicator_half :
    pascuOperator 3 endpointIndicator (1 / 2) = 0 := by
  rw [pascuOperator_apply, pascuStep_three_half, bernsteinStancuOperator_apply,
    polyaApproxOperator_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only [endpointIndicator]
  norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]

/-- Discontinuous-at-endpoints convex witness: the endpoint indicator
$f(t) = \mathbf{1}_{\{0, 1\}}(t)$ on $[0, 1]$ is convex on $[0, 1]$ yet discontinuous on $[0, 1]$,
and at $n = 3$, $x = 1 / 2$ satisfies $B_3(f)(1 / 2) \ne B_1(f)(1 / 2)$, strict error monotonicity
on $[-1 / 4, \infty)$, and exact zero Pascu error $|R_3(f; 1 / 2) - f(1 / 2)| = 0 < 1 / 4 =
|B_3(f)(1 / 2) - f(1 / 2)|$. -/
theorem strictMonoOn_abs_bernsteinStancuOperator_ite_endpoint_three_half :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ if t = 0 ∨ t = 1 then (1 : ℝ) else 0) ∧
    ¬ ContinuousOn (fun t : ℝ ↦ if t = 0 ∨ t = 1 then (1 : ℝ) else 0) (Set.Icc 0 1) ∧
    StrictMonoOn
      (fun c ↦
        |bernsteinStancuOperator 3 c (fun t : ℝ ↦ if t = 0 ∨ t = 1 then (1 : ℝ) else 0) (1 / 2) -
          (if (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 then (1 : ℝ) else 0)|)
      (Set.Ici (-1 / 4)) ∧
    |pascuOperator 3 (fun t : ℝ ↦ if t = 0 ∨ t = 1 then (1 : ℝ) else 0) (1 / 2) - 0| = 0 ∧
    |(Polynomial.bernsteinOperator 3
        (fun t : ℝ ↦ if t = 0 ∨ t = 1 then (1 : ℝ) else 0)).eval (1 / 2) - 0| = 1 / 4 := by
  change ConvexOn ℝ (Set.Icc 0 1) endpointIndicator ∧
    ¬ ContinuousOn endpointIndicator (Set.Icc 0 1) ∧
    StrictMonoOn (fun c ↦
      |bernsteinStancuOperator 3 c endpointIndicator (1 / 2) - endpointIndicator (1 / 2)|)
      (Set.Ici (-1 / 4)) ∧
    |pascuOperator 3 endpointIndicator (1 / 2) - 0| = 0 ∧
    |(Polynomial.bernsteinOperator 3 endpointIndicator).eval (1 / 2) - 0| = 1 / 4
  have hbound : -min (1 / 2 : ℝ) (1 - 1 / 2) / (((3 : ℕ) : ℝ) - 1) = -1 / 4 := by
    rw [← pascuStep_apply]
    exact pascuStep_three_half
  refine ⟨convexOn_Icc_endpointIndicator, not_continuousOn_Icc_endpointIndicator, ?_, ?_, ?_⟩
  · rw [← hbound]
    exact strictMonoOn_abs_bernsteinStancuOperator_sub convexOn_Icc_endpointIndicator (by decide)
      ⟨by norm_num, by norm_num⟩ eval_bernsteinOperator_three_endpointIndicator_half_ne_one
  · rw [pascuOperator_three_endpointIndicator_half]
    norm_num
  · rw [eval_bernsteinOperator_three_endpointIndicator_half]
    norm_num

/-- Existential witness confirming that `strictMonoOn_abs_bernsteinStancuOperator_sub` applies to
convex functions on $[0, 1]$ that fail to be continuous on $[0, 1]$. -/
theorem exists_not_continuousOn_strictMonoOn_abs_bernsteinStancuOperator_sub :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      ConvexOn ℝ (Set.Icc 0 1) f ∧
      ¬ ContinuousOn f (Set.Icc 0 1) ∧
      2 ≤ n ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧
      (Polynomial.bernsteinOperator n f).eval x ≠
        (Polynomial.bernsteinOperator 1 f).eval x ∧
      StrictMonoOn (fun c ↦ |bernsteinStancuOperator n c f x - f x|)
        (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨endpointIndicator, 3, 1 / 2, convexOn_Icc_endpointIndicator,
    not_continuousOn_Icc_endpointIndicator, by decide, hx,
    eval_bernsteinOperator_three_endpointIndicator_half_ne_one,
    strictMonoOn_abs_bernsteinStancuOperator_sub convexOn_Icc_endpointIndicator (by decide) hx
      eval_bernsteinOperator_three_endpointIndicator_half_ne_one⟩

private lemma convexOn_Icc_affine (α β : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ α * t + β) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have heq : α * (a * x + b * y) + β = a * (α * x + β) + b * (α * y + β) := by
    calc α * (a * x + b * y) + β
        = α * (a * x + b * y) + 1 * β := by ring
      _ = α * (a * x + b * y) + (a + b) * β := by rw [hab]
      _ = a * (α * x + β) + b * (α * y + β) := by ring
  exact heq.le

/-- Every affine function $t \mapsto \alpha t + \beta$ has identically zero Bernstein–Stancu
approximation error across all admissible replacement parameters $c \ge -\min(x, 1 - x) / (n - 1)$
for $n \ge 2$ and $x \in [0, 1]$. -/
theorem abs_bernsteinStancuOperator_affine_sub_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) (α β : ℝ) :
    |bernsteinStancuOperator n c (fun t ↦ α * t + β) x - (α * x + β)| = 0 := by
  rw [bernsteinStancuOperator_affine (by omega) hx (endpoint_nonneg_of_ge_neg_min_div hn hx hc)
    α β, sub_self, abs_zero]

/-- Sharpness of the hypothesis $B_n(f)(x) \ne B_1(f)(x)$ in
`strictMonoOn_abs_bernsteinStancuOperator_sub`: every affine function $f(t) = \alpha t + \beta$ is
convex on $[0, 1]$ and satisfies $B_n(f)(x) = B_1(f)(x)$, while
$c \mapsto |P_n^c(f; x) - f(x)|$ vanishes identically on $[-\min(x, 1 - x) / (n - 1), \infty)$ and
hence fails to be strictly increasing for every $n \ge 2$ and $x \in [0, 1]$. -/
theorem not_strictMonoOn_abs_bernsteinStancuOperator_affine_sub {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (α β : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ α * t + β) ∧
      (Polynomial.bernsteinOperator n (fun t ↦ α * t + β)).eval x =
        (Polynomial.bernsteinOperator 1 (fun t ↦ α * t + β)).eval x ∧
      ¬ StrictMonoOn
        (fun c ↦ |bernsteinStancuOperator n c (fun t ↦ α * t + β) x - (α * x + β)|)
        (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) := by
  have heq : (Polynomial.bernsteinOperator n (fun t ↦ α * t + β)).eval x =
      (Polynomial.bernsteinOperator 1 (fun t ↦ α * t + β)).eval x := by
    rw [Polynomial.bernsteinOperator_affine (by omega),
      Polynomial.bernsteinOperator_affine one_ne_zero]
  refine ⟨convexOn_Icc_affine α β, heq, fun hstrict ↦ ?_⟩
  exact (strictMonoOn_abs_bernsteinStancuOperator_sub_iff (convexOn_Icc_affine α β) hn hx).mp
    hstrict heq

/-- Concrete affine sharpness witness $f(t) = 2 t + 1$ at $n = 3$, $x = 1 / 2$: $f$ is convex on
$[0, 1]$ and satisfies $B_3(f)(1 / 2) = B_1(f)(1 / 2)$, while
$c \mapsto |P_3^c(f; 1 / 2) - f(1 / 2)|$ fails to be strictly increasing on $[-1 / 4, \infty)$. -/
theorem not_strictMonoOn_abs_bernsteinStancuOperator_two_mul_add_one :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ 2 * t + 1) ∧
      (Polynomial.bernsteinOperator 3 (fun t : ℝ ↦ 2 * t + 1)).eval (1 / 2) =
        (Polynomial.bernsteinOperator 1 (fun t : ℝ ↦ 2 * t + 1)).eval (1 / 2) ∧
      ¬ StrictMonoOn
        (fun c ↦ |bernsteinStancuOperator 3 c (fun t : ℝ ↦ 2 * t + 1) (1 / 2) - 2|)
        (Set.Ici (-1 / 4)) := by
  have h := not_strictMonoOn_abs_bernsteinStancuOperator_affine_sub (n := 3) (by decide)
    (x := 1 / 2) ⟨by norm_num, by norm_num⟩ 2 1
  have hbound : -min (1 / 2 : ℝ) (1 - 1 / 2) / (((3 : ℕ) : ℝ) - 1) = -1 / 4 := by
    rw [← pascuStep_apply]
    exact pascuStep_three_half
  have hval : (2 : ℝ) * (1 / 2) + 1 = 2 := by norm_num
  rwa [hbound, hval] at h

end NonVacuityAndSharpness

end Papers.arxiv_2201_05870
