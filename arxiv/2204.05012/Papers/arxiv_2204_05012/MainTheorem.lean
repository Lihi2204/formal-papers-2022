module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Patrik Lundström, "Primitives of continuous functions via
polynomials", arXiv:2204.05012 (v1, 2022-04-11), https://arxiv.org/abs/2204.05012.
Original paper copyright (c) 2022 Patrik Lundström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2204_05012.BernsteinPrimitives
public import Papers.arxiv_2204_05012.UniformLimits

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Primitives of Continuous Functions via Bernstein Polynomials (`arXiv:2204.05012v1`)

Formalizes the main Theorem and its proof from Patrik Lundström, *Primitives of continuous
functions via polynomials* (`arXiv:2204.05012v1`), constructing a primitive $F$ on $(0, 1)$ of any
continuous function $f : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ as the uniform limit on $[0, 1]$ of
the explicit Bernstein primitive polynomials $F_n$, without integration theory.

## Main declarations

- `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_def`: pointwise limit
  $F(x) = \lim_{n \to \infty} F_n(x)$ of
  `Papers.arxiv_2204_05012.bernsteinPrimitivePoly f n`.
- `Papers.arxiv_2204_05012.bernsteinQuotientPoly`,
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly_def`,
  `Papers.arxiv_2204_05012.X_sub_C_mul_bernsteinQuotientPoly`,
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly_eval_eq_div`,
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly_eval_self`: polynomial division quotient
  $Q_n(X) = (F_n(X) - F_n(c)) / (X - c)$, exact factorization, difference-quotient formula for
  $x \ne c$, and diagonal evaluation $Q_n(c) = B_n(f)(c)$.
- `Papers.arxiv_2204_05012.unitIntervalSupNorm_bernsteinPrimitivePoly_sub_le`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_bernsteinQuotientPoly_sub_le`: mean-value-theorem
  supremum-norm bounds $\|F_m - F_n\| \le \|f_m - f_n\|$ and $\|Q_m - Q_n\| \le \|f_m - f_n\|$ on
  $[0, 1]$.
- `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_tendstoUniformlyOn`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_continuousOn`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_eval_zero`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_hasDerivAt`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_deriv`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_spec`,
  `Papers.arxiv_2204_05012.exists_tendstoUniformlyOn_bernsteinPrimitivePoly`: uniform
  convergence $F_n \to F$ on $[0, 1]$, continuity of $F$ on $[0, 1]$, normalization $F(0) = 0$,
  differentiability of $F$ on $(0, 1)$ with $F'(c) = f(c)$, and combined specification and
  existential forms of the main theorem.
- `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_sq_eq`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_sq_hasDerivAt_half`: concrete evaluation of
  the limiting primitive on $f(t) = t^2$, giving $F(x) = x^3 / 3$ for $x \in [0, 1]$ and
  $F'(1 / 2) = 1 / 4$.

## Source correspondence

From `main.tex` (`arXiv:2204.05012v1`):
- Lines 201–207 (Theorem): `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_def`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_tendstoUniformlyOn`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_continuousOn`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_eval_zero`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_hasDerivAt`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_deriv`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_spec`,
  `Papers.arxiv_2204_05012.exists_tendstoUniformlyOn_bernsteinPrimitivePoly`, with concrete
  quadratic instances `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_sq_eq` and
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_sq_hasDerivAt_half`.
- Lines 356–366 (first mean-value-theorem bound and uniform convergence of $\{F_n\}$):
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_bernsteinPrimitivePoly_sub_le`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_tendstoUniformlyOn`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_continuousOn`.
- Lines 367–393 (polynomial quotient $Q_n$, second mean-value-theorem bound, and derivative limit):
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly`,
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly_def`,
  `Papers.arxiv_2204_05012.X_sub_C_mul_bernsteinQuotientPoly`,
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly_eval_eq_div`,
  `Papers.arxiv_2204_05012.bernsteinQuotientPoly_eval_self`,
  `Papers.arxiv_2204_05012.unitIntervalSupNorm_bernsteinQuotientPoly_sub_le`,
  `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_hasDerivAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05012

open scoped Topology
open Polynomial

section QuotientAndBounds

/-- Pointwise limit $F(x) = \lim_{n \to \infty} F_n(x)$ of the candidate Bernstein primitive
polynomials `Papers.arxiv_2204_05012.bernsteinPrimitivePoly f n` associated to
$f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def bernsteinPrimitiveLimit (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ (bernsteinPrimitivePoly f n).eval x)

/-- Definitional unfolding of `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit`. -/
lemma bernsteinPrimitiveLimit_def (f : ℝ → ℝ) (x : ℝ) :
    bernsteinPrimitiveLimit f x =
      Filter.limUnder Filter.atTop (fun n ↦ (bernsteinPrimitivePoly f n).eval x) := by
  unfold bernsteinPrimitiveLimit
  rfl

/-- Polynomial division quotient $Q_n(X) = (F_n(X) - F_n(c)) / (X - c)$ in $\mathbb{R}[X]$ obtained
by dividing $F_n(X) - F_n(c)$ by the monic linear factor $X - c$. -/
noncomputable def bernsteinQuotientPoly (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ[X] :=
  (bernsteinPrimitivePoly f n - Polynomial.C ((bernsteinPrimitivePoly f n).eval c)) /ₘ
    (Polynomial.X - Polynomial.C c)

/-- Definitional unfolding of `Papers.arxiv_2204_05012.bernsteinQuotientPoly`. -/
lemma bernsteinQuotientPoly_def (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    bernsteinQuotientPoly f n c =
      (bernsteinPrimitivePoly f n - Polynomial.C ((bernsteinPrimitivePoly f n).eval c)) /ₘ
        (Polynomial.X - Polynomial.C c) := by
  unfold bernsteinQuotientPoly
  rfl

/-- Exact polynomial factorization $(X - c) Q_n(X) = F_n(X) - F_n(c)$ in $\mathbb{R}[X]$. -/
theorem X_sub_C_mul_bernsteinQuotientPoly (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    (Polynomial.X - Polynomial.C c) * bernsteinQuotientPoly f n c =
      bernsteinPrimitivePoly f n - Polynomial.C ((bernsteinPrimitivePoly f n).eval c) := by
  rw [bernsteinQuotientPoly_def, mul_divByMonic_eq_iff_isRoot, IsRoot.def, eval_sub, eval_C,
    sub_self]

/-- Away from $c$, evaluating `Papers.arxiv_2204_05012.bernsteinQuotientPoly f n c` agrees with
the difference quotient $(F_n(x) - F_n(c)) / (x - c)$. -/
theorem bernsteinQuotientPoly_eval_eq_div (f : ℝ → ℝ) (n : ℕ) {c x : ℝ} (hxc : x ≠ c) :
    (bernsteinQuotientPoly f n c).eval x =
      ((bernsteinPrimitivePoly f n).eval x - (bernsteinPrimitivePoly f n).eval c) / (x - c) := by
  have hmul := congrArg (eval x) (X_sub_C_mul_bernsteinQuotientPoly f n c)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hmul
  rw [eq_div_iff (sub_ne_zero.mpr hxc), mul_comm]
  exact hmul

/-- Evaluating the quotient polynomial $Q_n$ at $c$ yields $Q_n(c) = F_n'(c) = B_n(f)(c)$. -/
@[simp]
theorem bernsteinQuotientPoly_eval_self (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    (bernsteinQuotientPoly f n c).eval c =
      (PaperLib.Polynomial.bernsteinOperator n f).eval c := by
  have hderiv :=
    congrArg (eval c)
      (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative
        (bernsteinPrimitivePoly f n - Polynomial.C ((bernsteinPrimitivePoly f n).eval c)) c)
  rw [← bernsteinQuotientPoly_def, derivative_sub, derivative_C, sub_zero,
    derivative_bernsteinPrimitivePoly] at hderiv
  simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] using
    hderiv

private lemma exists_Ioo_bernsteinOperator_sub_eq_div (f : ℝ → ℝ) (m n : ℕ) {a b : ℝ}
    (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b,
      (PaperLib.Polynomial.bernsteinOperator m f).eval ξ -
          (PaperLib.Polynomial.bernsteinOperator n f).eval ξ =
        (((bernsteinPrimitivePoly f m).eval b - (bernsteinPrimitivePoly f n).eval b) -
          ((bernsteinPrimitivePoly f m).eval a - (bernsteinPrimitivePoly f n).eval a)) /
        (b - a) := by
  refine exists_hasDerivAt_eq_slope
    (fun t ↦ (bernsteinPrimitivePoly f m).eval t - (bernsteinPrimitivePoly f n).eval t)
    (fun t ↦ (PaperLib.Polynomial.bernsteinOperator m f).eval t -
      (PaperLib.Polynomial.bernsteinOperator n f).eval t)
    hab
    (((bernsteinPrimitivePoly f m).continuous.sub
      (bernsteinPrimitivePoly f n).continuous).continuousOn)
    fun t _ ↦ ?_
  have hm := (bernsteinPrimitivePoly f m).hasDerivAt t
  have hn := (bernsteinPrimitivePoly f n).hasDerivAt t
  rw [derivative_bernsteinPrimitivePoly] at hm hn
  exact hm.sub hn

private lemma exists_Icc_bernsteinOperator_sub_eq_div (f : ℝ → ℝ) (m n : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≠ b) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      (PaperLib.Polynomial.bernsteinOperator m f).eval ξ -
          (PaperLib.Polynomial.bernsteinOperator n f).eval ξ =
        (((bernsteinPrimitivePoly f m).eval b - (bernsteinPrimitivePoly f n).eval b) -
          ((bernsteinPrimitivePoly f m).eval a - (bernsteinPrimitivePoly f n).eval a)) /
        (b - a) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rcases exists_Ioo_bernsteinOperator_sub_eq_div f m n hlt with ⟨ξ, hξ, h_eq⟩
    exact ⟨ξ, ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩, h_eq⟩
  · rcases exists_Ioo_bernsteinOperator_sub_eq_div f m n hgt with ⟨ξ, hξ, h_eq⟩
    refine ⟨ξ, ⟨hb.1.trans hξ.1.le, hξ.2.le.trans ha.2⟩, ?_⟩
    rw [h_eq, ← neg_sub ((bernsteinPrimitivePoly f m).eval a - (bernsteinPrimitivePoly f n).eval a),
      ← neg_sub a b, neg_div_neg_eq]

private lemma bddAbove_bernsteinOperator_sub (f : ℝ → ℝ) (m n : ℕ) :
    BddAbove
      ((fun x ↦ |(PaperLib.Polynomial.bernsteinOperator m f).eval x -
        (PaperLib.Polynomial.bernsteinOperator n f).eval x|) '' Set.Icc (0 : ℝ) 1) :=
  bddAbove_abs_image_unitInterval_of_continuousOn
    (((PaperLib.Polynomial.bernsteinOperator m f).continuous.sub
      (PaperLib.Polynomial.bernsteinOperator n f).continuous).continuousOn)

/-- Mean-value-theorem contraction estimate $\|F_m - F_n\| \le \|f_m - f_n\|$ in the supremum norm
on $[0, 1]$. -/
theorem unitIntervalSupNorm_bernsteinPrimitivePoly_sub_le (f : ℝ → ℝ) (m n : ℕ) :
    unitIntervalSupNorm
        (fun x ↦ (bernsteinPrimitivePoly f m).eval x - (bernsteinPrimitivePoly f n).eval x) ≤
      unitIntervalSupNorm
        (fun x ↦ (PaperLib.Polynomial.bernsteinOperator m f).eval x -
          (PaperLib.Polynomial.bernsteinOperator n f).eval x) := by
  have hbdd := bddAbove_bernsteinOperator_sub f m n
  refine unitIntervalSupNorm_le fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    rw [bernsteinPrimitivePoly_eval_zero, bernsteinPrimitivePoly_eval_zero, sub_self, abs_zero]
    exact unitIntervalSupNorm_nonneg hbdd
  · rcases exists_Icc_bernsteinOperator_sub_eq_div f m n
        (Set.left_mem_Icc.mpr zero_le_one) hx (Ne.symm hx0) with ⟨ξ, hξ, h_eq⟩
    rw [bernsteinPrimitivePoly_eval_zero, bernsteinPrimitivePoly_eval_zero, sub_self, sub_zero,
      sub_zero, eq_div_iff hx0] at h_eq
    rw [← h_eq, mul_comm, abs_mul, abs_of_nonneg hx.1]
    calc
      x * |(PaperLib.Polynomial.bernsteinOperator m f).eval ξ -
          (PaperLib.Polynomial.bernsteinOperator n f).eval ξ|
        ≤ 1 * |(PaperLib.Polynomial.bernsteinOperator m f).eval ξ -
            (PaperLib.Polynomial.bernsteinOperator n f).eval ξ| :=
          mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
      _ = |(PaperLib.Polynomial.bernsteinOperator m f).eval ξ -
            (PaperLib.Polynomial.bernsteinOperator n f).eval ξ| := one_mul _
      _ ≤ unitIntervalSupNorm
            (fun y ↦ (PaperLib.Polynomial.bernsteinOperator m f).eval y -
              (PaperLib.Polynomial.bernsteinOperator n f).eval y) :=
          abs_le_unitIntervalSupNorm hbdd hξ

/-- Mean-value-theorem estimate $\|Q_m - Q_n\| \le \|f_m - f_n\|$ in the supremum norm on $[0, 1]$
for any basepoint $c \in [0, 1]$. -/
theorem unitIntervalSupNorm_bernsteinQuotientPoly_sub_le (f : ℝ → ℝ) (m n : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalSupNorm
        (fun x ↦ (bernsteinQuotientPoly f m c).eval x - (bernsteinQuotientPoly f n c).eval x) ≤
      unitIntervalSupNorm
        (fun x ↦ (PaperLib.Polynomial.bernsteinOperator m f).eval x -
          (PaperLib.Polynomial.bernsteinOperator n f).eval x) := by
  have hbdd := bddAbove_bernsteinOperator_sub f m n
  refine unitIntervalSupNorm_le fun x hx ↦ ?_
  by_cases hxc : x = c
  · subst hxc
    rw [bernsteinQuotientPoly_eval_self, bernsteinQuotientPoly_eval_self]
    exact abs_le_unitIntervalSupNorm hbdd hc
  · rcases exists_Icc_bernsteinOperator_sub_eq_div f m n hc hx (Ne.symm hxc) with ⟨ξ, hξ, h_eq⟩
    rw [bernsteinQuotientPoly_eval_eq_div f m hxc, bernsteinQuotientPoly_eval_eq_div f n hxc,
      ← sub_div, sub_sub_sub_comm, ← h_eq]
    exact abs_le_unitIntervalSupNorm hbdd hξ

end QuotientAndBounds

section MainTheorem

private lemma tendsto_unitIntervalSupNorm_of_le_bernsteinOperator {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {g : ℕ → ℝ[X]}
    (hle : ∀ m n,
      unitIntervalSupNorm (fun x ↦ (g m).eval x - (g n).eval x) ≤
        unitIntervalSupNorm
          (fun x ↦ (PaperLib.Polynomial.bernsteinOperator m f).eval x -
            (PaperLib.Polynomial.bernsteinOperator n f).eval x)) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ unitIntervalSupNorm (fun x ↦ (g p.1).eval x - (g p.2).eval x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ hle p.1 p.2)
    (tendsto_unitIntervalSupNorm_sub_of_tendstoUniformlyOn
      (tendstoUniformlyOn_bernsteinOperator hf))
  exact unitIntervalSupNorm_nonneg
    (bddAbove_abs_image_unitInterval_of_continuousOn
      (((g p.1).continuous.sub (g p.2).continuous).continuousOn))

/-- If $f$ is continuous on $[0, 1]$, then the candidate Bernstein primitive polynomials $F_n$
converge uniformly on $[0, 1]$ to `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit f`. -/
theorem bernsteinPrimitiveLimit_tendstoUniformlyOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun n x ↦ (bernsteinPrimitivePoly f n).eval x)
      (bernsteinPrimitiveLimit f) Filter.atTop (Set.Icc (0 : ℝ) 1) := by
  have h :=
    (tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm
      (g := fun n x ↦ (bernsteinPrimitivePoly f n).eval x)
      (fun n _ ↦ (bernsteinPrimitivePoly f n).continuousOn)
      (tendsto_unitIntervalSupNorm_of_le_bernsteinOperator hf
        (unitIntervalSupNorm_bernsteinPrimitivePoly_sub_le f))).2.1
  simpa only [← bernsteinPrimitiveLimit_def] using h

/-- If $f$ is continuous on $[0, 1]$, then `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit f`
is continuous on $[0, 1]$. -/
theorem bernsteinPrimitiveLimit_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (bernsteinPrimitiveLimit f) (Set.Icc (0 : ℝ) 1) := by
  have h :=
    continuousOn_limUnder_of_tendsto_unitIntervalSupNorm
      (g := fun n x ↦ (bernsteinPrimitivePoly f n).eval x)
      (fun n _ ↦ (bernsteinPrimitivePoly f n).continuousOn)
      (tendsto_unitIntervalSupNorm_of_le_bernsteinOperator hf
        (unitIntervalSupNorm_bernsteinPrimitivePoly_sub_le f))
  simpa only [← bernsteinPrimitiveLimit_def] using h

/-- For $f$ continuous on $[0, 1]$, the limiting primitive
`Papers.arxiv_2204_05012.bernsteinPrimitiveLimit f` vanishes at $0$. -/
theorem bernsteinPrimitiveLimit_eval_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    bernsteinPrimitiveLimit f 0 = 0 := by
  have hlim : Filter.Tendsto (fun n ↦ (bernsteinPrimitivePoly f n).eval 0) Filter.atTop
      (𝓝 (bernsteinPrimitiveLimit f 0)) :=
    (bernsteinPrimitiveLimit_tendstoUniformlyOn hf).tendsto_at (Set.left_mem_Icc.mpr zero_le_one)
  simp only [bernsteinPrimitivePoly_eval_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- At every interior point $c \in (0, 1)$, the limiting function
`Papers.arxiv_2204_05012.bernsteinPrimitiveLimit f` of a continuous function $f$ on $[0, 1]$ has
derivative $f(c)$. -/
theorem bernsteinPrimitiveLimit_hasDerivAt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bernsteinPrimitiveLimit f) (f c) c := by
  have hcI : c ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc
  let Q : ℝ → ℝ :=
    fun x ↦ Filter.limUnder Filter.atTop (fun n ↦ (bernsteinQuotientPoly f n c).eval x)
  rcases tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm
      (g := fun n x ↦ (bernsteinQuotientPoly f n c).eval x)
      (fun n _ ↦ (bernsteinQuotientPoly f n c).continuousOn)
      (tendsto_unitIntervalSupNorm_of_le_bernsteinOperator hf
        (fun m n ↦ unitIntervalSupNorm_bernsteinQuotientPoly_sub_le f m n hcI)) with
    ⟨hQ_pt, _, hQ_cont⟩
  have hF_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ (bernsteinPrimitivePoly f n).eval x) Filter.atTop
        (𝓝 (bernsteinPrimitiveLimit f x)) :=
    fun x hx ↦ (bernsteinPrimitiveLimit_tendstoUniformlyOn hf).tendsto_at hx
  have hF_sub : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinPrimitiveLimit f x - bernsteinPrimitiveLimit f c = Q x * (x - c) := by
    intro x hx
    have h_lhs := (hF_pt x hx).sub (hF_pt c hcI)
    have h_rhs := (hQ_pt x hx).mul (tendsto_const_nhds (x := x - c))
    have h_eq :
        (fun n ↦ (bernsteinPrimitivePoly f n).eval x - (bernsteinPrimitivePoly f n).eval c) =
          fun n ↦ (bernsteinQuotientPoly f n c).eval x * (x - c) := by
      ext n
      have hmul := congrArg (eval x) (X_sub_C_mul_bernsteinQuotientPoly f n c)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hmul
      linarith
    rw [h_eq] at h_lhs
    exact tendsto_nhds_unique h_lhs h_rhs
  have hQc : Q c = f c :=
    tendsto_nhds_unique
      ((hQ_pt c hcI).congr (fun n ↦ bernsteinQuotientPoly_eval_self f n c))
      ((tendstoUniformlyOn_bernsteinOperator hf).tendsto_at hcI)
  rw [hasDerivAt_iff_tendsto_slope]
  have hQ_lim : Filter.Tendsto Q (𝓝[≠] c) (𝓝 (f c)) := by
    rw [← hQc]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hQ_cont.continuousAt (Icc_mem_nhds hc.1 hc.2))
  refine hQ_lim.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2), self_mem_nhdsWithin] with
    x hx hxc
  rw [slope_def_field, hF_sub x hx, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxc)]

/-- At every interior point $c \in (0, 1)$, the derivative `deriv (bernsteinPrimitiveLimit f) c`
equals $f(c)$ whenever $f$ is continuous on $[0, 1]$. -/
theorem bernsteinPrimitiveLimit_deriv {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (bernsteinPrimitiveLimit f) c = f c :=
  (bernsteinPrimitiveLimit_hasDerivAt hf hc).deriv

/-- Combined specification of `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit` for a continuous
function $f$ on $[0, 1]$: $F_n \to F$ uniformly on $[0, 1]$, $F$ is continuous on $[0, 1]$, and $F$
is differentiable on $(0, 1)$ with derivative $F'(c) = f(c)$ at every $c \in (0, 1)$. -/
theorem bernsteinPrimitiveLimit_spec {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun n x ↦ (bernsteinPrimitivePoly f n).eval x)
        (bernsteinPrimitiveLimit f) Filter.atTop (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (bernsteinPrimitiveLimit f) (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (bernsteinPrimitiveLimit f) (Set.Ioo (0 : ℝ) 1) ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (bernsteinPrimitiveLimit f) (f c) c :=
  ⟨bernsteinPrimitiveLimit_tendstoUniformlyOn hf, bernsteinPrimitiveLimit_continuousOn hf,
    fun _ hc ↦ (bernsteinPrimitiveLimit_hasDerivAt hf hc).differentiableAt.differentiableWithinAt,
    fun _ hc ↦ bernsteinPrimitiveLimit_hasDerivAt hf hc⟩

/-- For any $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$, the sequence of Bernstein
primitive polynomials $F_n$ converges uniformly on $[0, 1]$ to a function $F$ continuous on $[0, 1]$
and differentiable on $(0, 1)$ with derivative $F'(c) = f(c)$ for all $c \in (0, 1)$. -/
theorem exists_tendstoUniformlyOn_bernsteinPrimitivePoly {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ F : ℝ → ℝ,
      TendstoUniformlyOn (fun n x ↦ (bernsteinPrimitivePoly f n).eval x) F Filter.atTop
        (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn F (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ F (Set.Ioo (0 : ℝ) 1) ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f c) c :=
  ⟨bernsteinPrimitiveLimit f, bernsteinPrimitiveLimit_spec hf⟩

end MainTheorem

section ConcreteWitness

/-- For $f(t) = t^2$, the Bernstein primitive limit on $[0, 1]$ equals the exact cubic primitive
$x^3 / 3$. -/
theorem bernsteinPrimitiveLimit_sq_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinPrimitiveLimit (fun t ↦ t ^ 2) x = x ^ 3 / 3 := by
  have hf : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc (0 : ℝ) 1) := (continuous_pow 2).continuousOn
  let g : ℝ → ℝ := fun t ↦ bernsteinPrimitiveLimit (fun u ↦ u ^ 2) t - t ^ 3 / 3
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (bernsteinPrimitiveLimit_continuousOn hf).sub (((continuous_pow 3).div_const 3).continuousOn)
  have hg0 : g 0 = 0 := by
    simp only [g, bernsteinPrimitiveLimit_eval_zero hf]
    norm_num
  suffices hg_zero : g x = 0 from sub_eq_zero.mp hg_zero
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact hg0
  · rcases exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hx_pos
        (hg_cont.mono (Set.Icc_subset_Icc_right hx.2))
        (fun t ht ↦ by
          have h1 := bernsteinPrimitiveLimit_hasDerivAt hf ⟨ht.1, ht.2.trans_le hx.2⟩
          have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
            simpa [show ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 = t ^ 2 by ring] using
              (hasDerivAt_pow 3 t).div_const (3 : ℝ)
          rw [show (0 : ℝ) = t ^ 2 - t ^ 2 from (sub_self _).symm]
          exact h1.fun_sub h2) with ⟨_, _, hslope⟩
    rw [hg0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hx_pos.ne'

/-- At the interior point $c = 1 / 2 \in (0, 1)$, the Bernstein primitive limit of $f(t) = t^2$ has
derivative $1 / 4$. -/
theorem bernsteinPrimitiveLimit_sq_hasDerivAt_half :
    HasDerivAt (bernsteinPrimitiveLimit (fun t ↦ t ^ 2)) (1 / 4) (1 / 2) := by
  have hval : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [← hval]
  exact bernsteinPrimitiveLimit_hasDerivAt (continuous_pow 2).continuousOn
    ⟨by norm_num, by norm_num⟩

end ConcreteWitness

end Papers.arxiv_2204_05012
