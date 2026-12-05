module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.WeylDifferintegral
public import Papers.arxiv_2204_08028.FractionalOperators

/-!
# Directional Fractional Operators and $(2 + 1)$-Dimensional Heat PDE Predicates

Formalizes the directional partial Riemann–Liouville, Caputo, and whole-line Weyl fractional
operators on $\mathbb{R}^3$, the $(2 + 1)$-dimensional fractional convection-diffusion / heat
conduction equation solution predicates, and the homogeneous boundary-condition equivalence between
Caputo and Riemann–Liouville formulations (`arXiv:2204.08028`, Sections 1 and 5).

## Main declarations

- `Papers.arxiv_2204_08028.rlPartialT`, `Papers.arxiv_2204_08028.rlPartialX`,
  `Papers.arxiv_2204_08028.rlPartialY`, `Papers.arxiv_2204_08028.caputoPartialT`,
  `Papers.arxiv_2204_08028.caputoPartialX`, `Papers.arxiv_2204_08028.caputoPartialY`,
  `Papers.arxiv_2204_08028.weylPartialT`, `Papers.arxiv_2204_08028.weylPartialX`,
  `Papers.arxiv_2204_08028.weylPartialY`
- `Papers.arxiv_2204_08028.IsFracHeatSolution`,
  `Papers.arxiv_2204_08028.IsHomogFracHeatSolution`,
  `Papers.arxiv_2204_08028.IsCaputoHeatSolution`,
  `Papers.arxiv_2204_08028.IsWeylFracHeatSolution`,
  `Papers.arxiv_2204_08028.isWeylFracHeatSolution_comp_sub`,
  `Papers.arxiv_2204_08028.isCaputoHeatSolution_iff_isFracHeatSolution`,
  `Papers.arxiv_2204_08028.isCaputoHeatSolution_iff_isFracHeatSolution_of_le_one`,
  `Papers.arxiv_2204_08028.isCaputoHeatSolution_iff_isFracHeatSolution_of_le_one_le_two`

## Source correspondence

- Section 1, Eq. `(heateq)` (`RevisedNew.tex`, lines 78–81): `IsFracHeatSolution`,
  `IsHomogFracHeatSolution`, `rlPartialT`, `rlPartialX`, `rlPartialY`, and whole-line counterparts
  `weylPartialT`, `weylPartialX`, `weylPartialY`, `IsWeylFracHeatSolution`.
- Section 5, Eqs. (27)–(28) (`RevisedNew.tex`, lines 482–494): `IsCaputoHeatSolution`,
  `isCaputoHeatSolution_iff_isFracHeatSolution`,
  `isCaputoHeatSolution_iff_isFracHeatSolution_of_le_one`, and
  `isCaputoHeatSolution_iff_isFracHeatSolution_of_le_one_le_two`.

## Formalization Notes

- Section 1 (`RevisedNew.tex`, lines 79–81) writes $f(x, y, t)$ in Eq. `(heateq)` (whereas Section
  5, line 493 writes $f(t, x, y)$), repeats $D_x^\beta$ twice in prose instead of $D_x^\beta$ and
  $D_y^\beta$, and states $0 < \beta < 1$ whereas Section 5 (Example 1, line 538) applies the same
  equation for $1 < \beta \le 2$. Coordinates are standardized uniformly on $p = (t, x, y)$.
- Section 5 (`RevisedNew.tex`, line 483) writes $u(x, 0, y) = 0$ by a typographical slip for the
  homogeneous $x = 0$ boundary condition $u(t, 0, y) = 0$ (paired with
  $\frac{\partial u}{\partial x}(t, 0, y) = 0$ on line 484).
- Section 2 (`RevisedNew.tex`, line 116) lists space-time translations $\partial_t, \partial_x,
  \partial_y$ as symmetries, whereas left-sided Riemann–Liouville derivatives anchored at $0$ have
  a fixed lower integration limit; we provide the whole-line ($c = -\infty$) Weyl partial
  fractional operators `weylPartialT`, `weylPartialX`, `weylPartialY` and
  `IsWeylFracHeatSolution`, which satisfy exact space-time translation invariance.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_08028

/-! ### Directional Partial Fractional Derivatives on $\mathbb{R}^3$ -/

/-- Partial left-sided Riemann–Liouville fractional derivative $D_t^\alpha u(t, x, y)$ of order
$\alpha$ anchored at $t = 0$. -/
noncomputable def rlPartialT (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  rlDeriv0 α (fun s ↦ u (s, p.2.1, p.2.2)) p.1

/-- Definitional unfolding of `rlPartialT`. -/
lemma rlPartialT_def (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialT α u p = rlDeriv0 α (fun s ↦ u (s, p.2.1, p.2.2)) p.1 := rfl

/-- Partial left-sided Riemann–Liouville fractional derivative $D_x^\beta u(t, x, y)$ of order
$\beta$ anchored at $x = 0$. -/
noncomputable def rlPartialX (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  rlDeriv0 β (fun s ↦ u (p.1, s, p.2.2)) p.2.1

/-- Definitional unfolding of `rlPartialX`. -/
lemma rlPartialX_def (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialX β u p = rlDeriv0 β (fun s ↦ u (p.1, s, p.2.2)) p.2.1 := rfl

/-- Partial left-sided Riemann–Liouville fractional derivative $D_y^\beta u(t, x, y)$ of order
$\beta$ anchored at $y = 0$. -/
noncomputable def rlPartialY (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  rlDeriv0 β (fun s ↦ u (p.1, p.2.1, s)) p.2.2

/-- Definitional unfolding of `rlPartialY`. -/
lemma rlPartialY_def (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialY β u p = rlDeriv0 β (fun s ↦ u (p.1, p.2.1, s)) p.2.2 := rfl

/-- Partial left-sided Caputo fractional derivative ${}^C_0 D_t^\alpha u(t, x, y)$ of order
$\alpha$ anchored at $t = 0$. -/
noncomputable def caputoPartialT (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  caputoDeriv0 α (fun s ↦ u (s, p.2.1, p.2.2)) p.1

/-- Definitional unfolding of `caputoPartialT`. -/
lemma caputoPartialT_def (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialT α u p = caputoDeriv0 α (fun s ↦ u (s, p.2.1, p.2.2)) p.1 := rfl

/-- Partial left-sided Caputo fractional derivative ${}^C_0 D_x^\beta u(t, x, y)$ of order
$\beta$ anchored at $x = 0$. -/
noncomputable def caputoPartialX (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  caputoDeriv0 β (fun s ↦ u (p.1, s, p.2.2)) p.2.1

/-- Definitional unfolding of `caputoPartialX`. -/
lemma caputoPartialX_def (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialX β u p = caputoDeriv0 β (fun s ↦ u (p.1, s, p.2.2)) p.2.1 := rfl

/-- Partial left-sided Caputo fractional derivative ${}^C_0 D_y^\beta u(t, x, y)$ of order
$\beta$ anchored at $y = 0$. -/
noncomputable def caputoPartialY (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  caputoDeriv0 β (fun s ↦ u (p.1, p.2.1, s)) p.2.2

/-- Definitional unfolding of `caputoPartialY`. -/
lemma caputoPartialY_def (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialY β u p = caputoDeriv0 β (fun s ↦ u (p.1, p.2.1, s)) p.2.2 := rfl

/-- Whole-line ($c = -\infty$) Weyl–Riemann–Liouville partial fractional differintegral in $t$ of
real order $\alpha$, defined via the real part of `MeasureTheory.weylComplexDifferintegral`. -/
noncomputable def weylPartialT (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (MeasureTheory.weylComplexDifferintegral (α : ℂ) (fun s ↦ (u (s, p.2.1, p.2.2) : ℂ)) p.1).re

/-- Definitional unfolding of `weylPartialT`. -/
lemma weylPartialT_def (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    weylPartialT α u p =
      (weylComplexDifferintegral (α : ℂ) (fun s ↦ (u (s, p.2.1, p.2.2) : ℂ)) p.1).re := rfl

/-- Whole-line ($c = -\infty$) Weyl–Riemann–Liouville partial fractional differintegral in $x$ of
real order $\beta$, defined via the real part of `MeasureTheory.weylComplexDifferintegral`. -/
noncomputable def weylPartialX (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (MeasureTheory.weylComplexDifferintegral (β : ℂ) (fun s ↦ (u (p.1, s, p.2.2) : ℂ)) p.2.1).re

/-- Definitional unfolding of `weylPartialX`. -/
lemma weylPartialX_def (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    weylPartialX β u p =
      (weylComplexDifferintegral (β : ℂ) (fun s ↦ (u (p.1, s, p.2.2) : ℂ)) p.2.1).re := rfl

/-- Whole-line ($c = -\infty$) Weyl–Riemann–Liouville partial fractional differintegral in $y$ of
real order $\beta$, defined via the real part of `MeasureTheory.weylComplexDifferintegral`. -/
noncomputable def weylPartialY (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (MeasureTheory.weylComplexDifferintegral (β : ℂ) (fun s ↦ (u (p.1, p.2.1, s) : ℂ)) p.2.2).re

/-- Definitional unfolding of `weylPartialY`. -/
lemma weylPartialY_def (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    weylPartialY β u p =
      (weylComplexDifferintegral (β : ℂ) (fun s ↦ (u (p.1, p.2.1, s) : ℂ)) p.2.2).re := rfl

@[simp, grind =] theorem rlPartialT_zero (α : ℝ) (p : ℝ × ℝ × ℝ) : rlPartialT α 0 p = 0 :=
  rlDeriv0_zero α p.1

@[simp, grind =] theorem rlPartialX_zero (β : ℝ) (p : ℝ × ℝ × ℝ) : rlPartialX β 0 p = 0 :=
  rlDeriv0_zero β p.2.1

@[simp, grind =] theorem rlPartialY_zero (β : ℝ) (p : ℝ × ℝ × ℝ) : rlPartialY β 0 p = 0 :=
  rlDeriv0_zero β p.2.2

@[simp, grind =] theorem rlPartialT_const_smul (α c : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialT α (c • u) p = c * rlPartialT α u p :=
  rlDeriv0_const_smul α c (fun s ↦ u (s, p.2.1, p.2.2)) p.1

@[simp, grind =] theorem rlPartialX_const_smul (β c : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialX β (c • u) p = c * rlPartialX β u p :=
  rlDeriv0_const_smul β c (fun s ↦ u (p.1, s, p.2.2)) p.2.1

@[simp, grind =] theorem rlPartialY_const_smul (β c : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialY β (c • u) p = c * rlPartialY β u p :=
  rlDeriv0_const_smul β c (fun s ↦ u (p.1, p.2.1, s)) p.2.2

@[simp, grind =] theorem caputoPartialT_zero (α : ℝ) (p : ℝ × ℝ × ℝ) : caputoPartialT α 0 p = 0 :=
  caputoDeriv0_zero α p.1

@[simp, grind =] theorem caputoPartialX_zero (β : ℝ) (p : ℝ × ℝ × ℝ) : caputoPartialX β 0 p = 0 :=
  caputoDeriv0_zero β p.2.1

@[simp, grind =] theorem caputoPartialY_zero (β : ℝ) (p : ℝ × ℝ × ℝ) : caputoPartialY β 0 p = 0 :=
  caputoDeriv0_zero β p.2.2

@[simp, grind =] theorem caputoPartialT_const_smul (α c : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialT α (c • u) p = c * caputoPartialT α u p :=
  caputoDeriv0_const_smul α c (fun s ↦ u (s, p.2.1, p.2.2)) p.1

@[simp, grind =] theorem caputoPartialX_const_smul (β c : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialX β (c • u) p = c * caputoPartialX β u p :=
  caputoDeriv0_const_smul β c (fun s ↦ u (p.1, s, p.2.2)) p.2.1

@[simp, grind =] theorem caputoPartialY_const_smul (β c : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialY β (c • u) p = c * caputoPartialY β u p :=
  caputoDeriv0_const_smul β c (fun s ↦ u (p.1, p.2.1, s)) p.2.2

/-- Space-time translation invariance of `weylPartialT`. -/
@[simp] theorem weylPartialT_comp_sub (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (a p : ℝ × ℝ × ℝ) :
    weylPartialT α (fun q ↦ u (q - a)) p = weylPartialT α u (p - a) :=
  congrArg Complex.re (weylComplexDifferintegral_comp_sub (α : ℂ)
    (fun s ↦ (u (s, (p - a).2.1, (p - a).2.2) : ℂ)) a.1 p.1)

/-- Space-time translation invariance of `weylPartialX`. -/
@[simp] theorem weylPartialX_comp_sub (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (a p : ℝ × ℝ × ℝ) :
    weylPartialX β (fun q ↦ u (q - a)) p = weylPartialX β u (p - a) :=
  congrArg Complex.re (weylComplexDifferintegral_comp_sub (β : ℂ)
    (fun s ↦ (u ((p - a).1, s, (p - a).2.2) : ℂ)) a.2.1 p.2.1)

/-- Space-time translation invariance of `weylPartialY`. -/
@[simp] theorem weylPartialY_comp_sub (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (a p : ℝ × ℝ × ℝ) :
    weylPartialY β (fun q ↦ u (q - a)) p = weylPartialY β u (p - a) :=
  congrArg Complex.re (weylComplexDifferintegral_comp_sub (β : ℂ)
    (fun s ↦ (u ((p - a).1, (p - a).2.1, s) : ℂ)) a.2.2 p.2.2)

/-- Evaluation of `rlPartialT` on a separable three-factor product
$u(t, x, y) = f_t(t) f_x(x) f_y(y)$. -/
theorem rlPartialT_mul (α : ℝ) (ft fx fy : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialT α (fun q ↦ ft q.1 * fx q.2.1 * fy q.2.2) p =
      rlDeriv0 α ft p.1 * fx p.2.1 * fy p.2.2 := by
  rw [rlPartialT_def,
    show (fun s ↦ ft s * fx p.2.1 * fy p.2.2) = fun s ↦ ft s * (fx p.2.1 * fy p.2.2) from
      funext fun _ ↦ mul_assoc ..,
    rlDeriv0_mul_const, mul_assoc]

/-- Evaluation of `rlPartialX` on a separable three-factor product
$u(t, x, y) = f_t(t) f_x(x) f_y(y)$. -/
theorem rlPartialX_mul (β : ℝ) (ft fx fy : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialX β (fun q ↦ ft q.1 * fx q.2.1 * fy q.2.2) p =
      ft p.1 * rlDeriv0 β fx p.2.1 * fy p.2.2 := by
  rw [rlPartialX_def,
    show (fun s ↦ ft p.1 * fx s * fy p.2.2) = fun s ↦ (ft p.1 * fy p.2.2) * fx s from
      funext fun _ ↦ by ring,
    rlDeriv0_const_mul]; ring

/-- Evaluation of `rlPartialY` on a separable three-factor product
$u(t, x, y) = f_t(t) f_x(x) f_y(y)$. -/
theorem rlPartialY_mul (β : ℝ) (ft fx fy : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rlPartialY β (fun q ↦ ft q.1 * fx q.2.1 * fy q.2.2) p =
      ft p.1 * fx p.2.1 * rlDeriv0 β fy p.2.2 := by
  rw [rlPartialY_def]; dsimp only; rw [rlDeriv0_const_mul]

/-- Evaluation of `caputoPartialT` on a separable three-factor product
$u(t, x, y) = f_t(t) f_x(x) f_y(y)$. -/
theorem caputoPartialT_mul (α : ℝ) (ft fx fy : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialT α (fun q ↦ ft q.1 * fx q.2.1 * fy q.2.2) p =
      caputoDeriv0 α ft p.1 * fx p.2.1 * fy p.2.2 := by
  rw [caputoPartialT_def,
    show (fun s ↦ ft s * fx p.2.1 * fy p.2.2) = fun s ↦ ft s * (fx p.2.1 * fy p.2.2) from
      funext fun _ ↦ mul_assoc ..,
    caputoDeriv0_mul_const, mul_assoc]

/-- Evaluation of `caputoPartialX` on a separable three-factor product
$u(t, x, y) = f_t(t) f_x(x) f_y(y)$. -/
theorem caputoPartialX_mul (β : ℝ) (ft fx fy : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialX β (fun q ↦ ft q.1 * fx q.2.1 * fy q.2.2) p =
      ft p.1 * caputoDeriv0 β fx p.2.1 * fy p.2.2 := by
  rw [caputoPartialX_def,
    show (fun s ↦ ft p.1 * fx s * fy p.2.2) = fun s ↦ (ft p.1 * fy p.2.2) * fx s from
      funext fun _ ↦ by ring,
    caputoDeriv0_const_mul]; ring

/-- Evaluation of `caputoPartialY` on a separable three-factor product
$u(t, x, y) = f_t(t) f_x(x) f_y(y)$. -/
theorem caputoPartialY_mul (β : ℝ) (ft fx fy : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    caputoPartialY β (fun q ↦ ft q.1 * fx q.2.1 * fy q.2.2) p =
      ft p.1 * fx p.2.1 * caputoDeriv0 β fy p.2.2 := by
  rw [caputoPartialY_def]; dsimp only; rw [caputoDeriv0_const_mul]

/-! ### Fractional Heat PDE Solution Predicates and Boundary Coincidence -/

/-- Pointwise solution predicate on $\Omega \subseteq \mathbb{R}^3$ for the inhomogeneous
$(2 + 1)$-dimensional Riemann–Liouville fractional heat equation
$D_t^\alpha u = D_x^\beta u + D_y^\beta u + f$. -/
def IsFracHeatSolution (α β : ℝ) (f u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, rlPartialT α u p = rlPartialX β u p + rlPartialY β u p + f p

/-- Definitional unfolding of `IsFracHeatSolution`. -/
lemma isFracHeatSolution_def (α β : ℝ) (f u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsFracHeatSolution α β f u Ω =
      ∀ p ∈ Ω, rlPartialT α u p = rlPartialX β u p + rlPartialY β u p + f p := rfl

@[simp, grind =] theorem isFracHeatSolution_iff {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} :
    IsFracHeatSolution α β f u Ω ↔
      ∀ p ∈ Ω, rlPartialT α u p = rlPartialX β u p + rlPartialY β u p + f p := Iff.rfl

/-- Pointwise solution predicate on $\Omega \subseteq \mathbb{R}^3$ for the homogeneous
$(2 + 1)$-dimensional Riemann–Liouville fractional heat equation
$D_t^\alpha u = D_x^\beta u + D_y^\beta u$. -/
def IsHomogFracHeatSolution (α β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  IsFracHeatSolution α β 0 u Ω

/-- Definitional unfolding of `IsHomogFracHeatSolution`. -/
lemma isHomogFracHeatSolution_def (α β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsHomogFracHeatSolution α β u Ω = IsFracHeatSolution α β 0 u Ω := rfl

@[simp, grind =] theorem isHomogFracHeatSolution_iff {α β : ℝ} {u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} :
    IsHomogFracHeatSolution α β u Ω ↔
      ∀ p ∈ Ω, rlPartialT α u p = rlPartialX β u p + rlPartialY β u p := by
  simp [isHomogFracHeatSolution_def]

/-- Pointwise solution predicate on $\Omega \subseteq \mathbb{R}^3$ for the inhomogeneous
$(2 + 1)$-dimensional Caputo fractional heat equation
${}^C_0 D_t^\alpha u = {}^C_0 D_x^\beta u + {}^C_0 D_y^\beta u + f$. -/
def IsCaputoHeatSolution (α β : ℝ) (f u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, caputoPartialT α u p = caputoPartialX β u p + caputoPartialY β u p + f p

/-- Definitional unfolding of `IsCaputoHeatSolution`. -/
lemma isCaputoHeatSolution_def (α β : ℝ) (f u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsCaputoHeatSolution α β f u Ω =
      ∀ p ∈ Ω, caputoPartialT α u p = caputoPartialX β u p + caputoPartialY β u p + f p := rfl

@[simp, grind =] theorem isCaputoHeatSolution_iff {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} :
    IsCaputoHeatSolution α β f u Ω ↔
      ∀ p ∈ Ω, caputoPartialT α u p = caputoPartialX β u p + caputoPartialY β u p + f p := Iff.rfl

/-- Pointwise solution predicate on $\Omega \subseteq \mathbb{R}^3$ for the whole-line
($c = -\infty$) Weyl–Riemann–Liouville fractional heat equation
$D_{+, t}^\alpha u = D_{+, x}^\beta u + D_{+, y}^\beta u + f$. -/
def IsWeylFracHeatSolution (α β : ℝ) (f u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, weylPartialT α u p = weylPartialX β u p + weylPartialY β u p + f p

/-- Definitional unfolding of `IsWeylFracHeatSolution`. -/
lemma isWeylFracHeatSolution_def (α β : ℝ) (f u : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsWeylFracHeatSolution α β f u Ω =
      ∀ p ∈ Ω, weylPartialT α u p = weylPartialX β u p + weylPartialY β u p + f p := rfl

@[simp, grind =] theorem isWeylFracHeatSolution_iff {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} :
    IsWeylFracHeatSolution α β f u Ω ↔
      ∀ p ∈ Ω, weylPartialT α u p = weylPartialX β u p + weylPartialY β u p + f p := Iff.rfl

/-- Space-time translation invariance of `IsWeylFracHeatSolution`: translating $u$ and $f$ by
$a \in \mathbb{R}^3$ maps solutions on $\Omega$ to solutions on $\{p \mid p - a \in \Omega\}$. -/
theorem isWeylFracHeatSolution_comp_sub {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (a : ℝ × ℝ × ℝ) :
    IsWeylFracHeatSolution α β (fun q ↦ f (q - a)) (fun q ↦ u (q - a)) {p | p - a ∈ Ω} ↔
      IsWeylFracHeatSolution α β f u Ω := by
  simp only [isWeylFracHeatSolution_iff, weylPartialT_comp_sub, weylPartialX_comp_sub,
    weylPartialY_comp_sub]
  exact ⟨fun h q hq ↦ by simpa [add_sub_cancel_right] using h (q + a) (by simpa using hq),
    fun h p hp ↦ h (p - a) hp⟩

/-- **Equivalence of the Caputo and Riemann–Liouville fractional heat equations under homogeneous
boundary conditions**: for arbitrary positive orders $\alpha > 0$ and $\beta > 0$ on
$\Omega \subseteq (0, \infty)^3$, if each coordinate slice through $p \in \Omega$ is smooth up to
the ceiling order and has vanishing boundary derivatives up to order $\lceil \alpha \rceil_+ - 1$ at
$t = 0$ and $\lceil \beta \rceil_+ - 1$ at $x = 0$ and $y = 0$, then
`IsCaputoHeatSolution α β f u Ω` and `IsFracHeatSolution α β f u Ω` are equivalent. -/
theorem isCaputoHeatSolution_iff_isFracHeatSolution
    {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hα : 0 < α) (hβ : 0 < β) (hΩ : Ω ⊆ posOctant)
    (hut : ∀ p ∈ Ω, ContDiff ℝ ⌈α⌉₊ (fun s ↦ u (s, p.2.1, p.2.2)))
    (hux : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, s, p.2.2)))
    (huy : ∀ p ∈ Ω, ContDiff ℝ ⌈β⌉₊ (fun s ↦ u (p.1, p.2.1, s)))
    (hzt : ∀ p ∈ Ω, ∀ k < ⌈α⌉₊, iteratedDeriv k (fun s ↦ u (s, p.2.1, p.2.2)) 0 = 0)
    (hzx : ∀ p ∈ Ω, ∀ k < ⌈β⌉₊, iteratedDeriv k (fun s ↦ u (p.1, s, p.2.2)) 0 = 0)
    (hzy : ∀ p ∈ Ω, ∀ k < ⌈β⌉₊, iteratedDeriv k (fun s ↦ u (p.1, p.2.1, s)) 0 = 0) :
    IsCaputoHeatSolution α β f u Ω ↔ IsFracHeatSolution α β f u Ω := by
  simp only [isCaputoHeatSolution_iff, isFracHeatSolution_iff]
  refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨ht, hx, hy⟩ := hΩ hp
  rw [caputoPartialT_def, rlPartialT_def,
    caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero hα ht (hut p hp) (hzt p hp),
    caputoPartialX_def, rlPartialX_def,
    caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero hβ hx (hux p hp) (hzx p hp),
    caputoPartialY_def, rlPartialY_def,
    caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero hβ hy (huy p hp) (hzy p hp)]

/-- Specialization of `isCaputoHeatSolution_iff_isFracHeatSolution` to the regime
$0 < \alpha \le 1$, $0 < \beta \le 1$, where only the zeroth-order boundary values
$u(0, x, y) = u(t, 0, y) = u(t, x, 0) = 0$ are required. -/
theorem isCaputoHeatSolution_iff_isFracHeatSolution_of_le_one
    {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hΩ : Ω ⊆ posOctant)
    (hut : ∀ p ∈ Ω, ContDiff ℝ 1 (fun s ↦ u (s, p.2.1, p.2.2)))
    (hux : ∀ p ∈ Ω, ContDiff ℝ 1 (fun s ↦ u (p.1, s, p.2.2)))
    (huy : ∀ p ∈ Ω, ContDiff ℝ 1 (fun s ↦ u (p.1, p.2.1, s)))
    (hzt : ∀ p ∈ Ω, u (0, p.2.1, p.2.2) = 0)
    (hzx : ∀ p ∈ Ω, u (p.1, 0, p.2.2) = 0)
    (hzy : ∀ p ∈ Ω, u (p.1, p.2.1, 0) = 0) :
    IsCaputoHeatSolution α β f u Ω ↔ IsFracHeatSolution α β f u Ω := by
  have hcα : ⌈α⌉₊ = 1 := ceil_eq_of_mem_Ioc (by norm_num; exact hα0) (by norm_num; exact hα1)
  have hcβ : ⌈β⌉₊ = 1 := ceil_eq_of_mem_Ioc (by norm_num; exact hβ0) (by norm_num; exact hβ1)
  refine isCaputoHeatSolution_iff_isFracHeatSolution hα0 hβ0 hΩ
    (hcα ▸ hut) (hcβ ▸ hux) (hcβ ▸ huy) ?_ ?_ ?_
  · intro p hp k hk; rw [hcα] at hk; obtain rfl : k = 0 := (by omega); simpa using hzt p hp
  · intro p hp k hk; rw [hcβ] at hk; obtain rfl : k = 0 := (by omega); simpa using hzx p hp
  · intro p hp k hk; rw [hcβ] at hk; obtain rfl : k = 0 := (by omega); simpa using hzy p hp

/-- Specialization of `isCaputoHeatSolution_iff_isFracHeatSolution` to the regime
$0 < \alpha \le 1$, $1 < \beta \le 2$, under the five homogeneous boundary conditions
$u(0, x, y) = u(t, 0, y) = u(t, x, 0) = 0$ and
$\partial_x u(t, 0, y) = \partial_y u(t, x, 0) = 0$. -/
theorem isCaputoHeatSolution_iff_isFracHeatSolution_of_le_one_le_two
    {α β : ℝ} {f u : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 < β) (hβ2 : β ≤ 2) (hΩ : Ω ⊆ posOctant)
    (hut : ∀ p ∈ Ω, ContDiff ℝ 1 (fun s ↦ u (s, p.2.1, p.2.2)))
    (hux : ∀ p ∈ Ω, ContDiff ℝ 2 (fun s ↦ u (p.1, s, p.2.2)))
    (huy : ∀ p ∈ Ω, ContDiff ℝ 2 (fun s ↦ u (p.1, p.2.1, s)))
    (hzt : ∀ p ∈ Ω, u (0, p.2.1, p.2.2) = 0)
    (hzx0 : ∀ p ∈ Ω, u (p.1, 0, p.2.2) = 0)
    (hzx1 : ∀ p ∈ Ω, deriv (fun s ↦ u (p.1, s, p.2.2)) 0 = 0)
    (hzy0 : ∀ p ∈ Ω, u (p.1, p.2.1, 0) = 0)
    (hzy1 : ∀ p ∈ Ω, deriv (fun s ↦ u (p.1, p.2.1, s)) 0 = 0) :
    IsCaputoHeatSolution α β f u Ω ↔ IsFracHeatSolution α β f u Ω := by
  have hcα : ⌈α⌉₊ = 1 := ceil_eq_of_mem_Ioc (by norm_num; exact hα0) (by norm_num; exact hα1)
  have hcβ : ⌈β⌉₊ = 2 := ceil_eq_of_mem_Ioc (by norm_num; exact hβ1) (by norm_num; exact hβ2)
  refine isCaputoHeatSolution_iff_isFracHeatSolution hα0 (by linarith) hΩ
    (hcα ▸ hut) (hcβ ▸ hux) (hcβ ▸ huy) ?_ ?_ ?_
  · intro p hp k hk; rw [hcα] at hk; obtain rfl : k = 0 := (by omega); simpa using hzt p hp
  · intro p hp k hk; rw [hcβ] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using hzx0 p hp
    · simpa using hzx1 p hp
  · intro p hp k hk; rw [hcβ] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using hzy0 p hp
    · simpa using hzy1 p hp

end Papers.arxiv_2204_08028
