/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geanina Maria Lachescu, Ionel Roventa, "The
   Hardy-Littlewood-Polya inequality of majorization in the context of w-m-star-convex
   functions", arXiv:2207.08058, https://arxiv.org/abs/2207.08058. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_08058.HLPMajorization

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Perturbed Majorization, Approximate Star-Convexity, and $M_p$-Star-Convexity

This module formalizes Section 5 (lines 581–721) of Lăchescu–Rovența (`arXiv:2207.08058v1`):

1. **Bounded-perturbation Hardy–Littlewood–Pólya inequalities** (lines 586–597):
   repaired bounds for `Ψ = Φ + P` with `|P| ≤ δ` under both `MLeftMaj` and `WeakMLeftMaj`,
   correcting both the target-function typo (`Φ` → `Ψ`) and the omitted factor `m` on `ω`.
2. **Approximately $\omega$-$m$-star-convex functions and the Hyers–Ulam stability problem**
   (lines 600–628): `ApproxOmegaMStarConvexOn` ($\delta$-$\omega$-$m$-star-convexity),
   stability under bounded perturbations, and the open problem predicate
   `HyersUlamOmegaMStarConvexProblem` on `EuclideanSpace ℝ (Fin N)`.
3. **Locally approximately $m$-star-convex functions** (lines 630–644):
   `LocallyApproxMStarConvexOn` (repairing the free-variable typo `t(1-t)` → `λ(1-λ)`).
4. **Weighted power means $M_p$ and $\omega$-$m$-$M_p$-star-convex/concave functions**
   (lines 646–720):
   - `weightedMpMean` (and `weightedMpMeanTop`, `weightedMpMeanBot` for $p = \pm\infty$),
     `OmegaMMpStarConvexOn`, `OmegaMMpStarConcaveOn` (with `+ m * t * (1 - t) * ω ‖x - y‖` so
     `p = 1, m = 1` agrees with `OmegaMStarConcaveOn` / `UniformConcaveOn`), `MpConvexOn`,
     `MpConcaveOn`.
   - Exact characterizations of $M_p$-convexity / $M_p$-concavity:
     - $p > 0$: `MpConvexOn C p Φ ↔ ConvexOn ℝ C (fun x ↦ Φ x ^ p)` (and dual for concave);
     - $p < 0$: `MpConvexOn C p Φ ↔ ConcaveOn ℝ C (fun x ↦ Φ x ^ p)` together with the explicit
       counterexample `exists_mpConvexOn_not_convexOn_rpow_of_neg` disproving lines 684–686;
     - $p = 0$: equivalence with log-convexity / log-concavity (`mpConvexOn_zero_iff_convexOn_log`,
       `mpConcaveOn_zero_iff_concaveOn_log`);
     - $p = \infty$ / $p = -\infty$: equivalence with `QuasiconvexOn` / `QuasiconcaveOn`.
   - Vacuity diagnosis for `\eqref{whm}` when $p > 0$, $0 < m < 1$, and $\omega(0) \ge 0$:
     no strictly positive function satisfies `\eqref{whm}` on any nonempty set
     (`not_exists_pos_omegaMMpStarConvexOn_of_lt_one`).
   - Repaired Lemma `\ref{lem4}` (`OmegaMMpStarConvexOn.gateauxDeriv_le_of_pos`,
     `OmegaMMpStarConvexOn.gateauxDeriv_le_of_one_le`,
     `OmegaMMpStarConvexOn.gateauxDeriv_ge_of_neg`, and dual concave variants
     `OmegaMMpStarConcaveOn.gateauxDeriv_ge_of_pos`,
     `OmegaMMpStarConcaveOn.gateauxDeriv_le_of_neg`), explicit counterexamples to the literal
     Lemma `\ref{lem4}` inequality for $p = 2, m = 1$ (`not_lem4_literal_pos`), $p = -1, m = 1$
     (`not_lem4_literal_neg`), and the concave sign claim (`not_lem4_concave_plus_omega`), plus the
     $p = 0, \omega = 0$ log-convex and log-concave gradient inequalities.

## Main declarations

* `Papers.arxiv_2207_08058.hlp_mLeftMaj_bounded_perturb`,
  `Papers.arxiv_2207_08058.hlp_weakMLeftMaj_bounded_perturb`: bounded-perturbation HLP bounds.
* `Papers.arxiv_2207_08058.ApproxOmegaMStarConvexOn`,
  `Papers.arxiv_2207_08058.OmegaMStarConvexOn.add_bounded_approx`,
  `Papers.arxiv_2207_08058.HyersUlamOmegaMStarConvexProblem`: $\delta$-$\omega$-$m$-star-convexity
  and the Hyers–Ulam open problem on `EuclideanSpace ℝ (Fin N)`.
* `Papers.arxiv_2207_08058.LocallyApproxMStarConvexOn`,
  `Papers.arxiv_2207_08058.MStarConvexOn.locallyApproxMStarConvexOn`: local approximate
  $m$-star-convexity.
* `Papers.arxiv_2207_08058.weightedMpMean`, `Papers.arxiv_2207_08058.OmegaMMpStarConvexOn`,
  `Papers.arxiv_2207_08058.OmegaMMpStarConcaveOn`,
  `Papers.arxiv_2207_08058.omegaMMpStarConcaveOn_one_one_iff`,
  `Papers.arxiv_2207_08058.MpConvexOn`, `Papers.arxiv_2207_08058.MpConcaveOn`: weighted
  $M_p$-means and star-convexity/concavity.
* `Papers.arxiv_2207_08058.mpConvexOn_iff_convexOn_rpow_of_pos`,
  `Papers.arxiv_2207_08058.mpConvexOn_iff_concaveOn_rpow_of_neg`,
  `Papers.arxiv_2207_08058.exists_mpConvexOn_not_convexOn_rpow_of_neg`,
  `Papers.arxiv_2207_08058.mpConvexOn_zero_iff_convexOn_log`,
  `Papers.arxiv_2207_08058.mpConvexOnTop_iff_quasiconvexOn`: $M_p$-convexity characterizations.
* `Papers.arxiv_2207_08058.not_exists_pos_omegaMMpStarConvexOn_of_lt_one`: vacuity theorem for
  `\eqref{whm}` when $p > 0, m < 1, \omega(0) \ge 0$.
* `Papers.arxiv_2207_08058.OmegaMMpStarConvexOn.gateauxDeriv_le_of_pos`,
  `Papers.arxiv_2207_08058.OmegaMMpStarConvexOn.gateauxDeriv_le_of_one_le`,
  `Papers.arxiv_2207_08058.OmegaMMpStarConvexOn.gateauxDeriv_ge_of_neg`,
  `Papers.arxiv_2207_08058.OmegaMMpStarConcaveOn.gateauxDeriv_ge_of_pos`,
  `Papers.arxiv_2207_08058.OmegaMMpStarConcaveOn.gateauxDeriv_le_of_neg`,
  `Papers.arxiv_2207_08058.not_lem4_literal_pos`,
  `Papers.arxiv_2207_08058.not_lem4_literal_neg`,
  `Papers.arxiv_2207_08058.not_lem4_concave_plus_omega`,
  `Papers.arxiv_2207_08058.mpConvexOn_zero_gateauxDeriv_le`,
  `Papers.arxiv_2207_08058.mpConcaveOn_zero_le_gateauxDeriv`: repaired Lemma `\ref{lem4}`,
  counterexamples to its literal statement, and the $p = 0$ gradient inequalities.

## Source correspondence

Read against `main.tex` (`arXiv:2207.08058v1`):

* Lines 586–597 (bounded perturbation): `hlp_mLeftMaj_bounded_perturb`,
  `hlp_weakMLeftMaj_bounded_perturb`.
* Lines 603–613 (Definition of $\delta$-$\omega$-$m$-star-convexity): `ApproxOmegaMStarConvexOn`,
  `approxOmegaMStarConvexOn_zero_iff`, `OmegaMStarConvexOn.add_bounded_approx`.
* Lines 621–628 (Hyers–Ulam Problem): `HyersUlamOmegaMStarConvexProblem`.
* Lines 634–644 (Definition of local approximate $m$-star-convexity):
  `LocallyApproxMStarConvexOn`, `MStarConvexOn.locallyApproxMStarConvexOn`.
* Lines 649–690 (weighted $M_p$-means and ): `weightedMpMean`, `weightedMpMeanTop`,
  `weightedMpMeanBot`, `OmegaMMpStarConvexOn`, `OmegaMMpStarConcaveOn`,
  `omegaMMpStarConcaveOn_one_one_iff`, `MpConvexOn`, `MpConcaveOn`,
  `mpConvexOn_iff_convexOn_rpow_of_pos`, `mpConcaveOn_iff_concaveOn_rpow_of_pos`,
  `mpConvexOn_iff_concaveOn_rpow_of_neg`, `mpConcaveOn_iff_convexOn_rpow_of_neg`,
  `exists_mpConvexOn_not_convexOn_rpow_of_neg`, `mpConvexOn_zero_iff_convexOn_log`,
  `mpConcaveOn_zero_iff_concaveOn_log`, `mpConvexOnTop_iff_quasiconvexOn`,
  `mpConcaveOnBot_iff_quasiconcaveOn`, `not_exists_pos_omegaMMpStarConvexOn_of_lt_one`.
*  and lines 694–715: `OmegaMMpStarConvexOn.gateauxDeriv_le_of_pos`,
  `OmegaMMpStarConvexOn.gateauxDeriv_le_of_one_le`, `OmegaMMpStarConvexOn.gateauxDeriv_ge_of_neg`,
  `OmegaMMpStarConcaveOn.gateauxDeriv_ge_of_pos`, `OmegaMMpStarConcaveOn.gateauxDeriv_le_of_neg`,
  `not_lem4_literal_pos`, `not_lem4_literal_neg`, `not_lem4_concave_plus_omega`,
  `mpConvexOn_zero_gateauxDeriv_le`, `mpConcaveOn_zero_le_gateauxDeriv`.

## Formalization Notes

* Lines 591–597: the displayed perturbation inequality writes `Φ` instead of `Ψ = Φ + Π` and
  repeats the missing factor `m` on `∑ λ_k ω(‖x_k - y_k‖)`.
* Lines 639–642: the error term in local approximate $m$-star-convexity writes `ε t (1 - t)` with
  unbound `t` instead of `ε λ (1 - λ)`.
* Lines 670–674: because the LHS evaluates `Φ((1 - λ)x + λy)` (without `m` on `y`)
  while the RHS multiplies `Φ(y)^p` by `m`, taking `x = y` shows that for `p > 0`, `0 < m < 1`,
  and `ω(0) ≥ 0`, no strictly positive function satisfies `\eqref{whm}` on any nonempty set
  (`not_exists_pos_omegaMMpStarConvexOn_of_lt_one`).
* Lines 684–686: for `p < 0`, `u ↦ u^(1/p)` is strictly decreasing on `(0, ∞)`, so `M_p`-convexity
  is equivalent to concavity (not convexity) of `Φ^p` (`mpConvexOn_iff_concaveOn_rpow_of_neg`,
  with counterexample `exists_mpConvexOn_not_convexOn_rpow_of_neg`).
* Lemma `\ref{lem4}` (lines 694–714): differentiating `\eqref{whm}` at `λ = 0+` yields
  `dΦ(x)(y - x) ≤ (1/p) Φ(x)^(1-p) (m Φ(y)^p - Φ(x)^p) - m ω(‖x - y‖)`, so multiplying by
  `p Φ(x)^(p-1)` gives `m Φ(y)^p ≥ Φ(x)^p + p Φ(x)^(p-1) dΦ(x)(y - x) + p m Φ(x)^(p-1) ω(‖x - y‖)`
  when `p > 0`, and the REVERSED inequality when `p < 0` (while for `1 ≤ p`, `0 ≤ m`, the bound
  extends to `Φ x = 0`; for `p < 1`, `Φ x > 0` is required because `p - 1 < 0`). In the concave
  case (with `+ m t (1 - t) ω`), the modulus term carries `- p m Φ(x)^(p-1) ω(‖x - y‖)` rather than
  `+ m ω` (`not_lem4_literal_pos`, `not_lem4_literal_neg`, `not_lem4_concave_plus_omega`; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_08058

open Filter Finset Metric Real Set Topology

/-! ### Bounded Perturbation of the Hardy–Littlewood–Pólya Inequality -/

section BoundedPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E]

/-- Bounded-perturbation Hardy–Littlewood–Pólya inequality under strong `mL↓`-majorization:
if `Φ : E → ℝ` satisfies the hypotheses of `hlp_mLeftMaj`, `0 ≤ m`, and `|P z| ≤ δ` on `C`,
then `Ψ = Φ + P` satisfies
`∑ k, w k * Ψ (x k) + m * ∑ k, w k * ω ‖x k - y k‖ - (1 + m) * δ ≤ m * ∑ k, w k * Ψ (y k)`. -/
theorem hlp_mLeftMaj_bounded_perturb {C : Set E} {m δ : ℝ} {ω : ℝ → ℝ}
    {Φ P : E → ℝ} {Φ' : E → E →L[ℝ] ℝ}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hm : 0 ≤ m)
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hmaj : MLeftMaj m w x y)
    (hP : ∀ z ∈ C, |P z| ≤ δ) :
    (∑ k : Fin (N + 1), w k * (Φ (x k) + P (x k))) +
        m * (∑ k : Fin (N + 1), w k * ω ‖x k - y k‖) - (1 + m) * δ ≤
      m * ∑ k : Fin (N + 1), w k * (Φ (y k) + P (y k)) := by
  have hbase := hlp_mLeftMaj hΦ hxC hyC hdiff hiso' hmaj
  simp only [smul_eq_mul] at hbase
  have hw := (isProbWeight_iff w).mp
    (((weakMLeftMaj_iff m w x y).mp ((mLeftMaj_iff m w x y).mp hmaj).1).1)
  have hPx : ∑ k : Fin (N + 1), w k * P (x k) ≤ δ := by
    calc ∑ k : Fin (N + 1), w k * P (x k)
        ≤ ∑ k : Fin (N + 1), w k * δ :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hP _ (hxC k))) (hw.1 k).le
      _ = (∑ k : Fin (N + 1), w k) * δ := (sum_mul _ _ _).symm
      _ = δ := by rw [hw.2, one_mul]
  have hPy : -δ ≤ ∑ k : Fin (N + 1), w k * P (y k) := by
    calc -δ = (∑ k : Fin (N + 1), w k) * (-δ) := by rw [hw.2, one_mul]
      _ = ∑ k : Fin (N + 1), w k * (-δ) := sum_mul _ _ _
      _ ≤ ∑ k : Fin (N + 1), w k * P (y k) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hP _ (hyC k))) (hw.1 k).le
  have hmPy : -m * δ ≤ m * ∑ k : Fin (N + 1), w k * P (y k) := by
    have h := mul_le_mul_of_nonneg_left hPy hm
    linarith
  have hsplit_x : ∑ k : Fin (N + 1), w k * (Φ (x k) + P (x k)) =
      (∑ k : Fin (N + 1), w k * Φ (x k)) + ∑ k : Fin (N + 1), w k * P (x k) := by
    simp only [mul_add, sum_add_distrib]
  have hsplit_y : ∑ k : Fin (N + 1), w k * (Φ (y k) + P (y k)) =
      (∑ k : Fin (N + 1), w k * Φ (y k)) + ∑ k : Fin (N + 1), w k * P (y k) := by
    simp only [mul_add, sum_add_distrib]
  rw [hsplit_x, hsplit_y]
  linarith

/-- Bounded-perturbation Hardy–Littlewood–Pólya inequality under weak `wmL↓`-majorization when `C`
is open and `Φ` is isotone on `C`. -/
theorem hlp_weakMLeftMaj_bounded_perturb [PosSMulMono ℝ E] {C : Set E} {m δ : ℝ} {ω : ℝ → ℝ}
    {Φ P : E → ℝ} {Φ' : E → E →L[ℝ] ℝ}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hm : 0 ≤ m)
    (hC_open : IsOpen C)
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hmono : MonotoneOn Φ C)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hwm : WeakMLeftMaj m w x y)
    (hP : ∀ z ∈ C, |P z| ≤ δ) :
    (∑ k : Fin (N + 1), w k * (Φ (x k) + P (x k))) +
        m * (∑ k : Fin (N + 1), w k * ω ‖x k - y k‖) - (1 + m) * δ ≤
      m * ∑ k : Fin (N + 1), w k * (Φ (y k) + P (y k)) := by
  have hbase := hlp_weakMLeftMaj hC_open hΦ hmono hxC hyC hdiff hiso' hwm
  simp only [smul_eq_mul] at hbase
  have hw := (isProbWeight_iff w).mp (((weakMLeftMaj_iff m w x y).mp hwm).1)
  have hPx : ∑ k : Fin (N + 1), w k * P (x k) ≤ δ := by
    calc ∑ k : Fin (N + 1), w k * P (x k)
        ≤ ∑ k : Fin (N + 1), w k * δ :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hP _ (hxC k))) (hw.1 k).le
      _ = (∑ k : Fin (N + 1), w k) * δ := (sum_mul _ _ _).symm
      _ = δ := by rw [hw.2, one_mul]
  have hPy : -δ ≤ ∑ k : Fin (N + 1), w k * P (y k) := by
    calc -δ = (∑ k : Fin (N + 1), w k) * (-δ) := by rw [hw.2, one_mul]
      _ = ∑ k : Fin (N + 1), w k * (-δ) := sum_mul _ _ _
      _ ≤ ∑ k : Fin (N + 1), w k * P (y k) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hP _ (hyC k))) (hw.1 k).le
  have hmPy : -m * δ ≤ m * ∑ k : Fin (N + 1), w k * P (y k) := by
    have h := mul_le_mul_of_nonneg_left hPy hm
    linarith
  have hsplit_x : ∑ k : Fin (N + 1), w k * (Φ (x k) + P (x k)) =
      (∑ k : Fin (N + 1), w k * Φ (x k)) + ∑ k : Fin (N + 1), w k * P (x k) := by
    simp only [mul_add, sum_add_distrib]
  have hsplit_y : ∑ k : Fin (N + 1), w k * (Φ (y k) + P (y k)) =
      (∑ k : Fin (N + 1), w k * Φ (y k)) + ∑ k : Fin (N + 1), w k * P (y k) := by
    simp only [mul_add, sum_add_distrib]
  rw [hsplit_x, hsplit_y]
  linarith

end BoundedPerturbation

/-! ### Approximately $\omega$-$m$-Star-Convex Functions and Hyers–Ulam Stability -/

section ApproximateStarConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `Φ : E → ℝ` is `δ`-`ω`-`m`-star-convex on `C` (`0 ≤ δ`) if `C` is
`m`-star-closed and
`Φ ((1 - t) • x + (t * m) • y) ≤ (1 - t) * Φ x + (t * m) * Φ y - t * (1 - t) * m * ω ‖x - y‖ + δ`
for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
def ApproxOmegaMStarConvexOn (C : Set E) (δ m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) : Prop :=
  0 ≤ δ ∧ MStarClosed m C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      Φ ((1 - t) • x + (t * m) • y) ≤
        (1 - t) * Φ x + (t * m) * Φ y - t * (1 - t) * m * ω ‖x - y‖ + δ

@[simp]
theorem approxOmegaMStarConvexOn_iff (C : Set E) (δ m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) :
    ApproxOmegaMStarConvexOn C δ m ω Φ ↔
      0 ≤ δ ∧ MStarClosed m C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          Φ ((1 - t) • x + (t * m) • y) ≤
            (1 - t) * Φ x + (t * m) * Φ y - t * (1 - t) * m * ω ‖x - y‖ + δ :=
  Iff.rfl

/-- `0`-`ω`-`m`-star-convexity coincides with exact `OmegaMStarConvexOn`. -/
theorem approxOmegaMStarConvexOn_zero_iff (C : Set E) (m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) :
    ApproxOmegaMStarConvexOn C 0 m ω Φ ↔ OmegaMStarConvexOn C m ω Φ := by
  rw [approxOmegaMStarConvexOn_iff, omegaMStarConvexOn_iff]
  simp [smul_eq_mul]

/-- Perturbing an `ω`-`m`-star-convex function (`0 ≤ m ≤ 1`) by a function `P` bounded by
`|P| ≤ δ` on `C` yields a `(2 * δ)`-`ω`-`m`-star-convex function. -/
theorem OmegaMStarConvexOn.add_bounded_approx {C : Set E} {m δ : ℝ} {ω : ℝ → ℝ} {Φ P : E → ℝ}
    (hΦ : OmegaMStarConvexOn C m ω Φ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ)
    (hP : ∀ z ∈ C, |P z| ≤ δ) :
    ApproxOmegaMStarConvexOn C (2 * δ) m ω (Φ + P) := by
  rw [omegaMStarConvexOn_iff] at hΦ
  rw [approxOmegaMStarConvexOn_iff]
  refine ⟨by linarith, hΦ.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have hmem : (1 - t) • x + (t * m) • y ∈ C :=
    ((mStarClosed_iff (m := m) (C := C)).mp hΦ.1) hx hy ht0 ht1
  have hineq := hΦ.2 hx hy ht0 ht1
  simp only [smul_eq_mul] at hineq
  have h1 : P ((1 - t) • x + (t * m) • y) ≤ δ := (le_abs_self _).trans (hP _ hmem)
  have h2 : -δ ≤ P x := neg_le_of_abs_le (hP x hx)
  have h3 : -δ ≤ P y := neg_le_of_abs_le (hP y hy)
  have hcoeff : (1 - t) + t * m ≤ 1 := by nlinarith
  have hcomb : -(1 - t) * δ - t * m * δ ≤ (1 - t) * P x + t * m * P y := by
    have ha : (1 - t) * (-δ) ≤ (1 - t) * P x :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1.le)
    have hb : (t * m) * (-δ) ≤ (t * m) * P y :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg ht0.le hm0)
    linarith
  simp only [Pi.add_apply]
  nlinarith

/-- Open Hyers–Ulam stability problem for `δ`-`ω`-`m`-star-convex functions on convex subsets of
`EuclideanSpace ℝ (Fin N)` (with fixed modulus `ω` and parameter `m ∈ (0, 1]`): whether there
exists a dimension-dependent constant `k > 0` such that every `δ`-`ω`-`m`-star-convex function
`Φ : C → ℝ` decomposes as `Φ = Ψ + P` with `Ψ` `ω`-`m`-star-convex on `C` and `|P z| ≤ k * δ`
on `C`. -/
def HyersUlamOmegaMStarConvexProblem (N : ℕ) (m : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧
    ∀ ⦃C : Set (EuclideanSpace ℝ (Fin N))⦄, Convex ℝ C →
      ∀ ⦃δ : ℝ⦄ ⦃Φ : EuclideanSpace ℝ (Fin N) → ℝ⦄, ApproxOmegaMStarConvexOn C δ m ω Φ →
        ∃ (Ψ P : EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ z ∈ C, Φ z = Ψ z + P z) ∧
          OmegaMStarConvexOn C m ω Ψ ∧
          ∀ z ∈ C, |P z| ≤ k * δ

@[simp]
theorem hyersUlamOmegaMStarConvexProblem_iff (N : ℕ) (m : ℝ) (ω : ℝ → ℝ) :
    HyersUlamOmegaMStarConvexProblem N m ω ↔
      ∃ k : ℝ, 0 < k ∧
        ∀ ⦃C : Set (EuclideanSpace ℝ (Fin N))⦄, Convex ℝ C →
          ∀ ⦃δ : ℝ⦄ ⦃Φ : EuclideanSpace ℝ (Fin N) → ℝ⦄, ApproxOmegaMStarConvexOn C δ m ω Φ →
            ∃ (Ψ P : EuclideanSpace ℝ (Fin N) → ℝ),
              (∀ z ∈ C, Φ z = Ψ z + P z) ∧
              OmegaMStarConvexOn C m ω Ψ ∧
              ∀ z ∈ C, |P z| ≤ k * δ :=
  Iff.rfl

/-- Locally approximately `m`-star-convex function on `C`: for every `x₀ ∈ C` and `ε > 0`, there
exists `δ > 0` such that for all `x, y ∈ ball x₀ δ ∩ C` and `t ∈ (0, 1)`,
`Φ ((1 - t) • x + (t * m) • y) ≤ (1 - t) * Φ x + (t * m) * Φ y + ε * t * (1 - t) * ‖x - y‖`. -/
def LocallyApproxMStarConvexOn (C : Set E) (m : ℝ) (Φ : E → ℝ) : Prop :=
  MStarClosed m C ∧
    ∀ ⦃x₀⦄, x₀ ∈ C → ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃x⦄, x ∈ ball x₀ δ → x ∈ C → ∀ ⦃y⦄, y ∈ ball x₀ δ → y ∈ C →
          ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
            Φ ((1 - t) • x + (t * m) • y) ≤
              (1 - t) * Φ x + (t * m) * Φ y + ε * t * (1 - t) * ‖x - y‖

@[simp]
theorem locallyApproxMStarConvexOn_iff (C : Set E) (m : ℝ) (Φ : E → ℝ) :
    LocallyApproxMStarConvexOn C m Φ ↔
      MStarClosed m C ∧
        ∀ ⦃x₀⦄, x₀ ∈ C → ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ ⦃x⦄, x ∈ ball x₀ δ → x ∈ C → ∀ ⦃y⦄, y ∈ ball x₀ δ → y ∈ C →
              ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
                Φ ((1 - t) • x + (t * m) • y) ≤
                  (1 - t) * Φ x + (t * m) * Φ y + ε * t * (1 - t) * ‖x - y‖ :=
  Iff.rfl

/-- Every `m`-star-convex real function is locally approximately `m`-star-convex. -/
theorem MStarConvexOn.locallyApproxMStarConvexOn {C : Set E} {m : ℝ} {Φ : E → ℝ}
    (hΦ : MStarConvexOn C m Φ) : LocallyApproxMStarConvexOn C m Φ := by
  rw [mStarConvexOn_iff] at hΦ
  rw [locallyApproxMStarConvexOn_iff]
  refine ⟨hΦ.1, fun _ _ ε hε ↦ ⟨1, zero_lt_one, fun x _ hx y _ hy t ht0 ht1 ↦ ?_⟩⟩
  have hbase := hΦ.2 hx hy ht0 ht1
  simp only [smul_eq_mul] at hbase
  have herr : 0 ≤ ε * t * (1 - t) * ‖x - y‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hε.le ht0.le) (sub_nonneg.mpr ht1.le)) (norm_nonneg _)
  linarith

end ApproximateStarConvexity

/-! ### Weighted Power Means $M_p$ and $\omega$-$m$-$M_p$-Star-Convexity -/

section WeightedPowerMeans

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted power mean $M_p(a, b; 1 - t, t)$ for real $p$:
`((1 - t) * a ^ p + t * b ^ p) ^ (1 / p)` when `p ≠ 0`, and `a ^ (1 - t) * b ^ t` when `p = 0`. -/
noncomputable def weightedMpMean (p a b t : ℝ) : ℝ :=
  if p = 0 then a ^ (1 - t) * b ^ t else ((1 - t) * a ^ p + t * b ^ p) ^ (1 / p)

@[simp]
theorem weightedMpMean_zero (a b t : ℝ) :
    weightedMpMean 0 a b t = a ^ (1 - t) * b ^ t := by
  simp [weightedMpMean]

theorem weightedMpMean_of_ne_zero {p : ℝ} (hp : p ≠ 0) (a b t : ℝ) :
    weightedMpMean p a b t = ((1 - t) * a ^ p + t * b ^ p) ^ (1 / p) := by
  simp [weightedMpMean, hp]

/-- Endpoint $M_\infty$ weighted mean: $\max(a, b)$. -/
def weightedMpMeanTop (a b : ℝ) : ℝ := max a b

/-- Endpoint $M_{-\infty}$ weighted mean: $\min(a, b)$. -/
def weightedMpMeanBot (a b : ℝ) : ℝ := min a b

/-- `ω`-`m`-`M_p`-star-convexity on a convex set `C` (exact formula from the source):
`Φ ((1 - t) • x + t • y) ≤ ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) -
m * t * (1 - t) * ω ‖x - y‖` for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
def OmegaMMpStarConvexOn (C : Set E) (p m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) : Prop :=
  Convex ℝ C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      Φ ((1 - t) • x + t • y) ≤
        ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) - m * t * (1 - t) * ω ‖x - y‖

@[simp]
theorem omegaMMpStarConvexOn_iff (C : Set E) (p m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) :
    OmegaMMpStarConvexOn C p m ω Φ ↔
      Convex ℝ C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          Φ ((1 - t) • x + t • y) ≤
            ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) - m * t * (1 - t) * ω ‖x - y‖ :=
  Iff.rfl

/-- `ω`-`m`-`M_p`-star-concavity on a convex set `C`: reverses the inequality of
`OmegaMMpStarConvexOn` and flips the modulus sign from `-` to `+` so that `p = 1, m = 1`
coincides with `OmegaMStarConcaveOn` (`UniformConcaveOn`):
`((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) + m * t * (1 - t) * ω ‖x - y‖ ≤
Φ ((1 - t) • x + t • y)`. -/
def OmegaMMpStarConcaveOn (C : Set E) (p m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) : Prop :=
  Convex ℝ C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) + m * t * (1 - t) * ω ‖x - y‖ ≤
        Φ ((1 - t) • x + t • y)

@[simp]
theorem omegaMMpStarConcaveOn_iff (C : Set E) (p m : ℝ) (ω : ℝ → ℝ) (Φ : E → ℝ) :
    OmegaMMpStarConcaveOn C p m ω Φ ↔
      Convex ℝ C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) + m * t * (1 - t) * ω ‖x - y‖ ≤
            Φ ((1 - t) • x + t • y) :=
  Iff.rfl

/-- At `p = 1, m = 1`, `OmegaMMpStarConcaveOn` coincides with `OmegaMStarConcaveOn` (and hence
with `UniformConcaveOn`). -/
theorem omegaMMpStarConcaveOn_one_one_iff (C : Set E) (ω : ℝ → ℝ) (Φ : E → ℝ) :
    OmegaMMpStarConcaveOn C 1 1 ω Φ ↔ OmegaMStarConcaveOn C 1 ω Φ := by
  rw [omegaMMpStarConcaveOn_iff, omegaMStarConcaveOn_iff, mStarClosed_one_iff_convex]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h x hx y hy t ht0 ht1 <;>
    simpa [one_div, rpow_one, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      h hx hy ht0 ht1

/-- Standard $M_p$-convexity (`m = 1`, `ω = 0`, using `weightedMpMean p`):
`Φ ((1 - t) • x + t • y) ≤ weightedMpMean p (Φ x) (Φ y) t` for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
def MpConvexOn (C : Set E) (p : ℝ) (Φ : E → ℝ) : Prop :=
  Convex ℝ C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      Φ ((1 - t) • x + t • y) ≤ weightedMpMean p (Φ x) (Φ y) t

@[simp]
theorem mpConvexOn_iff (C : Set E) (p : ℝ) (Φ : E → ℝ) :
    MpConvexOn C p Φ ↔
      Convex ℝ C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          Φ ((1 - t) • x + t • y) ≤ weightedMpMean p (Φ x) (Φ y) t :=
  Iff.rfl

/-- Standard $M_p$-concavity (`m = 1`, `ω = 0`, using `weightedMpMean p`):
`weightedMpMean p (Φ x) (Φ y) t ≤ Φ ((1 - t) • x + t • y)` for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
def MpConcaveOn (C : Set E) (p : ℝ) (Φ : E → ℝ) : Prop :=
  Convex ℝ C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      weightedMpMean p (Φ x) (Φ y) t ≤ Φ ((1 - t) • x + t • y)

@[simp]
theorem mpConcaveOn_iff (C : Set E) (p : ℝ) (Φ : E → ℝ) :
    MpConcaveOn C p Φ ↔
      Convex ℝ C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          weightedMpMean p (Φ x) (Φ y) t ≤ Φ ((1 - t) • x + t • y) :=
  Iff.rfl

/-- For `p ≠ 0`, `MpConvexOn C p Φ` coincides with `OmegaMMpStarConvexOn C p 1 0 Φ`. -/
theorem mpConvexOn_iff_omegaMMpStarConvexOn {p : ℝ} (hp : p ≠ 0) (C : Set E) (Φ : E → ℝ) :
    MpConvexOn C p Φ ↔ OmegaMMpStarConvexOn C p 1 0 Φ := by
  simp [mpConvexOn_iff, omegaMMpStarConvexOn_iff, weightedMpMean_of_ne_zero hp]

/-- For `p ≠ 0`, `MpConcaveOn C p Φ` coincides with `OmegaMMpStarConcaveOn C p 1 0 Φ`. -/
theorem mpConcaveOn_iff_omegaMMpStarConcaveOn {p : ℝ} (hp : p ≠ 0) (C : Set E) (Φ : E → ℝ) :
    MpConcaveOn C p Φ ↔ OmegaMMpStarConcaveOn C p 1 0 Φ := by
  simp [mpConcaveOn_iff, omegaMMpStarConcaveOn_iff, weightedMpMean_of_ne_zero hp]

private lemma convexOn_iff_open_unit {C : Set E} {g : E → ℝ} :
    ConvexOn ℝ C g ↔ Convex ℝ C ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        g ((1 - t) • x + t • y) ≤ (1 - t) * g x + t * g y := by
  constructor
  · intro hg
    refine ⟨hg.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
    simpa [smul_eq_mul] using hg.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · obtain rfl : a = 1 - b := by linarith
        simpa [smul_eq_mul] using h hx hy hb0 (by linarith)

private lemma concaveOn_iff_open_unit {C : Set E} {g : E → ℝ} :
    ConcaveOn ℝ C g ↔ Convex ℝ C ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        (1 - t) * g x + t * g y ≤ g ((1 - t) • x + t • y) := by
  constructor
  · intro hg
    refine ⟨hg.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
    simpa [smul_eq_mul] using hg.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · obtain rfl : a = 1 - b := by linarith
        simpa [smul_eq_mul] using h hx hy hb0 (by linarith)

/-- For `p > 0` and nonnegative `Φ` on `C`, `Φ` is `M_p`-convex on `C` if and only if `Φ ^ p` is
convex on `C`. -/
theorem mpConvexOn_iff_convexOn_rpow_of_pos {C : Set E} {p : ℝ} (hp : 0 < p) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ C, 0 ≤ Φ x) :
    MpConvexOn C p Φ ↔ ConvexOn ℝ C (fun x ↦ Φ x ^ p) := by
  rw [mpConvexOn_iff, convexOn_iff_open_unit]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne'] at hineq
    have hnn_comb : 0 ≤ (1 - t) * Φ x ^ p + t * Φ y ^ p :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) (rpow_nonneg (hΦ x hx) p))
        (mul_nonneg ht0.le (rpow_nonneg (hΦ y hy) p))
    have hpow := rpow_le_rpow (hΦ _ hmem) hineq hp.le
    rwa [← rpow_mul hnn_comb, one_div_mul_cancel hp.ne', rpow_one] at hpow
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne']
    have hpow := rpow_le_rpow (rpow_nonneg (hΦ _ hmem) p) hineq (one_div_nonneg.mpr hp.le)
    rwa [← rpow_mul (hΦ _ hmem), mul_one_div_cancel hp.ne', rpow_one] at hpow

/-- For `p > 0` and nonnegative `Φ` on `C`, `Φ` is `M_p`-concave on `C` if and only if `Φ ^ p` is
concave on `C`. -/
theorem mpConcaveOn_iff_concaveOn_rpow_of_pos {C : Set E} {p : ℝ} (hp : 0 < p) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ C, 0 ≤ Φ x) :
    MpConcaveOn C p Φ ↔ ConcaveOn ℝ C (fun x ↦ Φ x ^ p) := by
  rw [mpConcaveOn_iff, concaveOn_iff_open_unit]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne'] at hineq
    have hnn_comb : 0 ≤ (1 - t) * Φ x ^ p + t * Φ y ^ p :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) (rpow_nonneg (hΦ x hx) p))
        (mul_nonneg ht0.le (rpow_nonneg (hΦ y hy) p))
    have hpow := rpow_le_rpow (rpow_nonneg hnn_comb (1 / p)) hineq hp.le
    rwa [← rpow_mul hnn_comb, one_div_mul_cancel hp.ne', rpow_one] at hpow
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne']
    have hnn_comb : 0 ≤ (1 - t) * Φ x ^ p + t * Φ y ^ p :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) (rpow_nonneg (hΦ x hx) p))
        (mul_nonneg ht0.le (rpow_nonneg (hΦ y hy) p))
    have hpow := rpow_le_rpow hnn_comb hineq (one_div_nonneg.mpr hp.le)
    rwa [← rpow_mul (hΦ _ hmem), mul_one_div_cancel hp.ne', rpow_one] at hpow

/-- For `p < 0` and strictly positive `Φ` on `C`, `Φ` is `M_p`-convex on `C` if and only if
`Φ ^ p` is **concave** on `C` (reversing the `p > 0` characterization because `u ↦ u ^ (1 / p)` is
strictly decreasing on `(0, ∞)`). -/
theorem mpConvexOn_iff_concaveOn_rpow_of_neg {C : Set E} {p : ℝ} (hp : p < 0) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ C, 0 < Φ x) :
    MpConvexOn C p Φ ↔ ConcaveOn ℝ C (fun x ↦ Φ x ^ p) := by
  rw [mpConvexOn_iff, concaveOn_iff_open_unit]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne] at hineq
    have hpos_comb : 0 < (1 - t) * Φ x ^ p + t * Φ y ^ p :=
      add_pos (mul_pos (sub_pos.mpr ht1) (rpow_pos_of_pos (hΦ x hx) p))
        (mul_pos ht0 (rpow_pos_of_pos (hΦ y hy) p))
    have hpow := rpow_le_rpow_of_nonpos (hΦ _ hmem) hineq hp.le
    rwa [← rpow_mul hpos_comb.le, one_div_mul_cancel hp.ne, rpow_one] at hpow
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne]
    have hpos_comb : 0 < (1 - t) * Φ x ^ p + t * Φ y ^ p :=
      add_pos (mul_pos (sub_pos.mpr ht1) (rpow_pos_of_pos (hΦ x hx) p))
        (mul_pos ht0 (rpow_pos_of_pos (hΦ y hy) p))
    have hpow := rpow_le_rpow_of_nonpos hpos_comb hineq (one_div_nonpos.mpr hp.le)
    rwa [← rpow_mul (hΦ _ hmem).le, mul_one_div_cancel hp.ne, rpow_one] at hpow

/-- For `p < 0` and strictly positive `Φ` on `C`, `Φ` is `M_p`-concave on `C` if and only if
`Φ ^ p` is **convex** on `C`. -/
theorem mpConcaveOn_iff_convexOn_rpow_of_neg {C : Set E} {p : ℝ} (hp : p < 0) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ C, 0 < Φ x) :
    MpConcaveOn C p Φ ↔ ConvexOn ℝ C (fun x ↦ Φ x ^ p) := by
  rw [mpConcaveOn_iff, convexOn_iff_open_unit]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne] at hineq
    have hpos_comb : 0 < (1 - t) * Φ x ^ p + t * Φ y ^ p :=
      add_pos (mul_pos (sub_pos.mpr ht1) (rpow_pos_of_pos (hΦ x hx) p))
        (mul_pos ht0 (rpow_pos_of_pos (hΦ y hy) p))
    have hpow := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hpos_comb (1 / p)) hineq hp.le
    rwa [← rpow_mul hpos_comb.le, one_div_mul_cancel hp.ne, rpow_one] at hpow
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_of_ne_zero hp.ne]
    have hpow := rpow_le_rpow_of_nonpos (rpow_pos_of_pos (hΦ _ hmem) p) hineq
      (one_div_nonpos.mpr hp.le)
    rwa [← rpow_mul (hΦ _ hmem).le, mul_one_div_cancel hp.ne, rpow_one] at hpow

/-- Explicit counterexample disproving the blanket claim (`main.tex`, lines 684–686) that for all
`p ≠ 0`, `M_p`-convexity is equivalent to convexity of `Φ ^ p`: for `p = -1` on `C = Ioi 0`,
`Φ(z) = z ^ (-1/2)` is strictly positive and `M_{-1}`-convex (since `Φ(z)^(-1) = z ^ (1/2)` is
concave), yet `Φ ^ (-1)` is not convex on `Ioi 0` (witnessed at `u = 1, v = 9, a = b = 1/2`, where
`√5 > 2`). -/
theorem exists_mpConvexOn_not_convexOn_rpow_of_neg :
    let Φ : ℝ → ℝ := fun z ↦ z ^ (-(1 / 2 : ℝ))
    (∀ z ∈ Ioi (0 : ℝ), 0 < Φ z) ∧
      MpConvexOn (Ioi (0 : ℝ)) (-1) Φ ∧
      ¬ ConvexOn ℝ (Ioi (0 : ℝ)) (fun z ↦ Φ z ^ (-1 : ℝ)) := by
  dsimp only
  have hpos : ∀ z ∈ Ioi (0 : ℝ), 0 < z ^ (-(1 / 2 : ℝ)) := fun z hz ↦ rpow_pos_of_pos hz _
  have hsim : ∀ z ∈ Ioi (0 : ℝ), (z ^ (-(1 / 2 : ℝ))) ^ (-1 : ℝ) = z ^ (1 / 2 : ℝ) :=
    fun z hz ↦ by rw [← rpow_mul hz.le]; norm_num
  refine ⟨hpos, ?_, ?_⟩
  · rw [mpConvexOn_iff_concaveOn_rpow_of_neg (by norm_num : (-1 : ℝ) < 0) hpos]
    have hsqrt_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) :=
      (Real.strictConcaveOn_rpow (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).concaveOn.subset
        Ioi_subset_Ici_self (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hmem : a • u + b • v ∈ Ioi (0 : ℝ) := convex_Ioi 0 hu hv ha hb hab
    dsimp only
    rw [hsim u hu, hsim v hv, hsim _ hmem]
    exact hsqrt_conc.2 hu hv ha hb hab
  · intro hconv
    have h := hconv.2 (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
      (show (9 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    have h5_mem : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9 = 5 := by norm_num
    rw [h5_mem, hsim 5 (by norm_num), hsim 1 (by norm_num), hsim 9 (by norm_num)] at h
    have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      have h9sq : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h9sq, ← rpow_two, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := one_rpow _
    rw [h9, h1] at h
    have h5_le : (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by linarith
    have h5_sq : ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ 2 ^ (2 : ℕ) :=
      pow_le_pow_left₀ (rpow_nonneg (by norm_num) _) h5_le 2
    have h5_val : ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 5 := by
      rw [← rpow_two, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    linarith

/-- For strictly positive `Φ` on `C`, `M_0`-convexity is equivalent to log-convexity
(`ConvexOn ℝ C (fun x ↦ Real.log (Φ x))`). -/
theorem mpConvexOn_zero_iff_convexOn_log {C : Set E} {Φ : E → ℝ} (hΦ : ∀ x ∈ C, 0 < Φ x) :
    MpConvexOn C 0 Φ ↔ ConvexOn ℝ C (fun x ↦ Real.log (Φ x)) := by
  rw [mpConvexOn_iff, convexOn_iff_open_unit]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_zero] at hineq
    have hlog := Real.log_le_log (hΦ _ hmem) hineq
    rw [Real.log_mul (rpow_pos_of_pos (hΦ x hx) _).ne' (rpow_pos_of_pos (hΦ y hy) _).ne',
      Real.log_rpow (hΦ x hx), Real.log_rpow (hΦ y hy)] at hlog
    exact hlog
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_zero]
    have hexp := Real.exp_le_exp.mpr hineq
    rw [Real.exp_log (hΦ _ hmem), Real.exp_add] at hexp
    have hx_eq : Real.exp ((1 - t) * Real.log (Φ x)) = Φ x ^ (1 - t) := by
      rw [Real.rpow_def_of_pos (hΦ x hx), mul_comm]
    have hy_eq : Real.exp (t * Real.log (Φ y)) = Φ y ^ t := by
      rw [Real.rpow_def_of_pos (hΦ y hy), mul_comm]
    rwa [hx_eq, hy_eq] at hexp

/-- For strictly positive `Φ` on `C`, `M_0`-concavity is equivalent to log-concavity
(`ConcaveOn ℝ C (fun x ↦ Real.log (Φ x))`). -/
theorem mpConcaveOn_zero_iff_concaveOn_log {C : Set E} {Φ : E → ℝ} (hΦ : ∀ x ∈ C, 0 < Φ x) :
    MpConcaveOn C 0 Φ ↔ ConcaveOn ℝ C (fun x ↦ Real.log (Φ x)) := by
  rw [mpConcaveOn_iff, concaveOn_iff_open_unit]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_zero] at hineq
    have hpos_prod : 0 < Φ x ^ (1 - t) * Φ y ^ t :=
      mul_pos (rpow_pos_of_pos (hΦ x hx) _) (rpow_pos_of_pos (hΦ y hy) _)
    have hlog := Real.log_le_log hpos_prod hineq
    rw [Real.log_mul (rpow_pos_of_pos (hΦ x hx) _).ne' (rpow_pos_of_pos (hΦ y hy) _).ne',
      Real.log_rpow (hΦ x hx), Real.log_rpow (hΦ y hy)] at hlog
    exact hlog
  · intro h x hx y hy t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hineq := h hx hy ht0 ht1
    rw [weightedMpMean_zero]
    have hexp := Real.exp_le_exp.mpr hineq
    rw [Real.exp_log (hΦ _ hmem), Real.exp_add] at hexp
    have hx_eq : Real.exp ((1 - t) * Real.log (Φ x)) = Φ x ^ (1 - t) := by
      rw [Real.rpow_def_of_pos (hΦ x hx), mul_comm]
    have hy_eq : Real.exp (t * Real.log (Φ y)) = Φ y ^ t := by
      rw [Real.rpow_def_of_pos (hΦ y hy), mul_comm]
    rwa [hx_eq, hy_eq] at hexp

/-- `M_∞`-convexity (`Φ ((1 - t) • x + t • y) ≤ max (Φ x) (Φ y)`) is equivalent to
`QuasiconvexOn ℝ C Φ`. -/
theorem mpConvexOnTop_iff_quasiconvexOn (C : Set E) (Φ : E → ℝ) :
    (Convex ℝ C ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        Φ ((1 - t) • x + t • y) ≤ weightedMpMeanTop (Φ x) (Φ y)) ↔
      QuasiconvexOn ℝ C Φ := by
  rw [quasiconvexOn_iff_le_max]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · obtain rfl : a = 1 - b := by linarith
        exact h hx hy hb0 (by linarith)
  · intro h x hx y hy t ht0 ht1
    exact h hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)

/-- `M_{-∞}`-concavity (`min (Φ x) (Φ y) ≤ Φ ((1 - t) • x + t • y)`) is equivalent to
`QuasiconcaveOn ℝ C Φ`. -/
theorem mpConcaveOnBot_iff_quasiconcaveOn (C : Set E) (Φ : E → ℝ) :
    (Convex ℝ C ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        weightedMpMeanBot (Φ x) (Φ y) ≤ Φ ((1 - t) • x + t • y)) ↔
      QuasiconcaveOn ℝ C Φ := by
  rw [quasiconcaveOn_iff_min_le]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · obtain rfl : a = 1 - b := by linarith
        exact h hx hy hb0 (by linarith)
  · intro h x hx y hy t ht0 ht1
    exact h hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)

/-- Vacuity diagnosis for `OmegaMMpStarConvexOn` when `p > 0`, `0 < m < 1`, and `0 ≤ ω 0`:
evaluating the defining inequality at `x = y` forces `Φ x ≤ (1 - t + m * t)^(1/p) * Φ x < Φ x`,
so no strictly positive function satisfies `OmegaMMpStarConvexOn` on any nonempty set. -/
theorem not_exists_pos_omegaMMpStarConvexOn_of_lt_one {C : Set E} (hne : C.Nonempty)
    {p m : ℝ} (hp : 0 < p) (hm0 : 0 < m) (hm1 : m < 1) {ω : ℝ → ℝ} (hω0 : 0 ≤ ω 0)
    {Φ : E → ℝ} (hΦpos : ∀ x ∈ C, 0 < Φ x) :
    ¬ OmegaMMpStarConvexOn C p m ω Φ := by
  intro hstar
  obtain ⟨x, hx⟩ := hne
  have hineq := hstar.2 hx hx (t := 1 / 2) (by norm_num) (by norm_num)
  have hcomb : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • x = x := by module
  rw [hcomb, sub_self, norm_zero] at hineq
  have hfactor : (1 - (1 / 2 : ℝ)) * Φ x ^ p + m * (1 / 2 : ℝ) * Φ x ^ p =
      ((1 + m) / 2) * Φ x ^ p := by ring
  rw [hfactor] at hineq
  have hpos_m : 0 < (1 + m) / 2 := by linarith
  have hlt1_m : (1 + m) / 2 < 1 := by linarith
  have hmul_rpow : (((1 + m) / 2) * Φ x ^ p) ^ (1 / p) =
      ((1 + m) / 2) ^ (1 / p) * Φ x := by
    rw [mul_rpow hpos_m.le (rpow_nonneg (hΦpos x hx).le p),
      ← rpow_mul (hΦpos x hx).le, mul_one_div_cancel hp.ne', rpow_one]
  rw [hmul_rpow] at hineq
  have hpow_lt : ((1 + m) / 2) ^ (1 / p) < 1 :=
    rpow_lt_one hpos_m.le hlt1_m (one_div_pos.mpr hp)
  have hstrict : ((1 + m) / 2) ^ (1 / p) * Φ x < Φ x := by
    nlinarith [hΦpos x hx]
  have hmod_nn : 0 ≤ m * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ω 0 := by nlinarith
  linarith

end WeightedPowerMeans

/-! ### Repaired Lemma `\ref{lem4}` and $p = 0$ Gradient Inequalities -/

section PowerMeanGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_one_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).neg.const_add (1 : ℝ)
  have hfun : (fun x : ℝ ↦ (1 : ℝ) + (-id) x) = (fun t : ℝ ↦ 1 - t) := by
    funext t; simp [sub_eq_add_neg]
  rwa [hfun] at h

/-- Derivative of `g(t) = ((1 - t) * a^p + m * t * b^p)^(1/p) - m * t * (1 - t) * c`
at `t = 0` for `a > 0` and `p ≠ 0`. -/
private lemma hasDerivAt_mp_rhs {p m a b c : ℝ} (hp : p ≠ 0) (ha : 0 < a) :
    HasDerivAt
      (fun t : ℝ ↦ ((1 - t) * a ^ p + m * t * b ^ p) ^ (1 / p) - m * t * (1 - t) * c)
      ((1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p) - m * c) 0 := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (1 - t) * a ^ p + m * t * b ^ p)
      (m * b ^ p - a ^ p) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * a ^ p) (-a ^ p) 0 := by
      simpa using hasDerivAt_one_sub.mul_const (a ^ p)
    have h2 : HasDerivAt (fun t : ℝ ↦ m * t * b ^ p) (m * b ^ p) 0 := by
      have hm : HasDerivAt (fun t : ℝ ↦ m * t) m 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul m
      simpa [mul_assoc] using hm.mul_const (b ^ p)
    have hadd : HasDerivAt (fun t : ℝ ↦ (1 - t) * a ^ p + m * t * b ^ p)
        (-a ^ p + m * b ^ p) 0 := h1.add h2
    convert hadd using 1
    ring
  have hinner_val : ((1 - (0 : ℝ)) * a ^ p + m * 0 * b ^ p) = a ^ p := by ring
  have hinner_ne : ((1 - (0 : ℝ)) * a ^ p + m * 0 * b ^ p) ≠ 0 := by
    rw [hinner_val]; exact (rpow_pos_of_pos ha p).ne'
  have hpow := hinner.rpow_const (p := 1 / p) (Or.inl hinner_ne)
  have hpow_deriv :
      (m * b ^ p - a ^ p) * (1 / p) * ((1 - (0 : ℝ)) * a ^ p + m * 0 * b ^ p) ^ (1 / p - 1) =
        (1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p) := by
    rw [hinner_val, ← rpow_mul ha.le]
    have hexp : p * (1 / p - 1) = 1 - p := by field_simp [hp]
    rw [hexp]
    ring
  rw [hpow_deriv] at hpow
  have hmod : HasDerivAt (fun t : ℝ ↦ m * t * (1 - t) * c) (m * c) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ m * t) m 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul m
    have hmul : HasDerivAt (fun t : ℝ ↦ m * t * (1 - t) * c)
        ((m * (1 - 0) + (m * 0) * (-1)) * c) 0 := (h1.mul hasDerivAt_one_sub).mul_const c
    convert hmul using 1
    ring
  exact hpow.sub hmod

/-- Derivative of `g(t) = ((1 - t) * a^p + m * t * b^p)^(1/p) + m * t * (1 - t) * c`
at `t = 0` for `a > 0` and `p ≠ 0`. -/
private lemma hasDerivAt_mp_concave_rhs {p m a b c : ℝ} (hp : p ≠ 0) (ha : 0 < a) :
    HasDerivAt
      (fun t : ℝ ↦ ((1 - t) * a ^ p + m * t * b ^ p) ^ (1 / p) + m * t * (1 - t) * c)
      ((1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p) + m * c) 0 := by
  have h := hasDerivAt_mp_rhs (p := p) (m := m) (a := a) (b := b) (c := -c) hp ha
  have hfun : (fun t : ℝ ↦ ((1 - t) * a ^ p + m * t * b ^ p) ^ (1 / p) -
      m * t * (1 - t) * (-c)) =
      (fun t : ℝ ↦ ((1 - t) * a ^ p + m * t * b ^ p) ^ (1 / p) + m * t * (1 - t) * c) := by
    funext t; ring
  rw [hfun] at h
  convert h using 1
  ring

private lemma tendsto_gateaux_segment_slope {Φ : E → ℝ} {f' : E →L[ℝ] ℝ} {x y : E}
    (hf' : HasGateauxDerivAt Φ f' x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (Φ ((1 - t) • x + t • y) - Φ x)) (𝓝[>] 0) (𝓝 (f' (y - x))) := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp (hf' (y - x))).2
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
  simp [slope_def_field, sub_zero, hcomb, div_eq_inv_mul]

/-- First-order directional bound from `OmegaMMpStarConvexOn` at `t → 0+` (for any `p ≠ 0` and
`Φ x > 0`): `f' (y - x) ≤ (1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) - m * ω ‖x - y‖`. -/
private lemma omegaMMpStarConvexOn_deriv_le {C : Set E} {p m : ℝ} (hp : p ≠ 0)
    {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConvexOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_pos : 0 < Φ x)
    (hf' : HasGateauxDerivAt Φ f' x) :
    f' (y - x) ≤ (1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) - m * ω ‖x - y‖ := by
  let g : ℝ → ℝ := fun t ↦
    ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) - m * t * (1 - t) * ω ‖x - y‖
  have hg0 : g 0 = Φ x := by
    simp only [g, sub_zero, one_mul, mul_zero, add_zero, zero_mul]
    rw [← rpow_mul hx_pos.le, mul_one_div_cancel hp, rpow_one]
  have htend_L := tendsto_gateaux_segment_slope (y := y) hf'
  have hg_deriv : HasDerivAt g
      ((1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) - m * ω ‖x - y‖) 0 :=
    hasDerivAt_mp_rhs hp hx_pos
  have htend_R : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - Φ x)) (𝓝[>] 0)
      (𝓝 ((1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) - m * ω ‖x - y‖)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg_deriv).2
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, sub_zero, hg0, div_eq_inv_mul]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (Φ ((1 - t) • x + t • y) - Φ x) ≤ t⁻¹ * (g t - Φ x) := by
    have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht0 ht1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hΦ.2 hx hy ht0 ht1) (Φ x))
      (inv_nonneg.mpr ht0.le)
  exact le_of_tendsto_of_tendsto htend_L htend_R hev

/-- First-order directional bound from `OmegaMMpStarConcaveOn` at `t → 0+` (for any `p ≠ 0` and
`Φ x > 0`): `(1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) + m * ω ‖x - y‖ ≤ f' (y - x)`. -/
private lemma omegaMMpStarConcaveOn_le_deriv {C : Set E} {p m : ℝ} (hp : p ≠ 0)
    {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConcaveOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_pos : 0 < Φ x)
    (hf' : HasGateauxDerivAt Φ f' x) :
    (1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) + m * ω ‖x - y‖ ≤ f' (y - x) := by
  let g : ℝ → ℝ := fun t ↦
    ((1 - t) * Φ x ^ p + m * t * Φ y ^ p) ^ (1 / p) + m * t * (1 - t) * ω ‖x - y‖
  have hg0 : g 0 = Φ x := by
    simp only [g, sub_zero, one_mul, mul_zero, add_zero, zero_mul]
    rw [← rpow_mul hx_pos.le, mul_one_div_cancel hp, rpow_one]
  have htend_R := tendsto_gateaux_segment_slope (y := y) hf'
  have hg_deriv : HasDerivAt g
      ((1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) + m * ω ‖x - y‖) 0 :=
    hasDerivAt_mp_concave_rhs hp hx_pos
  have htend_L : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - Φ x)) (𝓝[>] 0)
      (𝓝 ((1 / p) * Φ x ^ (1 - p) * (m * Φ y ^ p - Φ x ^ p) + m * ω ‖x - y‖)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg_deriv).2
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, sub_zero, hg0, div_eq_inv_mul]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (g t - Φ x) ≤ t⁻¹ * (Φ ((1 - t) • x + t • y) - Φ x) := by
    have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht0 ht1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hΦ.2 hx hy ht0 ht1) (Φ x))
      (inv_nonneg.mpr ht0.le)
  exact le_of_tendsto_of_tendsto htend_L htend_R hev

private lemma mp_deriv_scale_eq {p m a b w : ℝ} (hp : p ≠ 0) (ha : 0 < a) :
    p * a ^ (p - 1) * ((1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p) - m * w) =
      m * b ^ p - a ^ p - p * m * a ^ (p - 1) * w := by
  have hpow : a ^ (p - 1) * a ^ (1 - p) = 1 := by
    rw [← rpow_add ha]; ring_nf; simp
  have hcancel : p * a ^ (p - 1) * ((1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p)) =
      m * b ^ p - a ^ p := by
    calc p * a ^ (p - 1) * ((1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p))
        = (p * (1 / p)) * (a ^ (p - 1) * a ^ (1 - p)) * (m * b ^ p - a ^ p) := by ring
      _ = m * b ^ p - a ^ p := by rw [mul_one_div_cancel hp, hpow, one_mul, one_mul]
  rw [mul_sub, hcancel]; ring

private lemma mp_deriv_scale_add_eq {p m a b w : ℝ} (hp : p ≠ 0) (ha : 0 < a) :
    p * a ^ (p - 1) * ((1 / p) * a ^ (1 - p) * (m * b ^ p - a ^ p) + m * w) =
      m * b ^ p - a ^ p + p * m * a ^ (p - 1) * w := by
  have h := mp_deriv_scale_eq (p := p) (m := m) (a := a) (b := b) (w := -w) hp ha
  linarith

/-- Repaired first-order gradient inequality for `ω`-`m`-`M_p`-star-convex functions when `p > 0`
(with `0 < Φ x` and `0 ≤ Φ y`):
`Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + p * m * Φ x ^ (p - 1) * ω ‖x - y‖ ≤ m * Φ y ^ p`. -/
theorem OmegaMMpStarConvexOn.gateauxDeriv_le_of_pos {C : Set E} {p m : ℝ} (hp : 0 < p)
    {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConvexOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_pos : 0 < Φ x) (_hy_nn : 0 ≤ Φ y)
    (hf' : HasGateauxDerivAt Φ f' x) :
    Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + p * m * Φ x ^ (p - 1) * ω ‖x - y‖ ≤
      m * Φ y ^ p := by
  have hbase := omegaMMpStarConvexOn_deriv_le hp.ne' hΦ hx hy hx_pos hf'
  have hfac_pos : 0 < p * Φ x ^ (p - 1) := mul_pos hp (rpow_pos_of_pos hx_pos (p - 1))
  have hmul := mul_le_mul_of_nonneg_left hbase hfac_pos.le
  rw [mp_deriv_scale_eq hp.ne' hx_pos] at hmul
  linarith

/-- Nonnegative-codomain (`Φ : C → [0, ∞)`) first-order gradient inequality for
`ω`-`m`-`M_p`-star-convex functions when `1 ≤ p` and `0 ≤ m`, covering zeros `Φ x = 0`:
`Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + p * m * Φ x ^ (p - 1) * ω ‖x - y‖ ≤ m * Φ y ^ p`. -/
theorem OmegaMMpStarConvexOn.gateauxDeriv_le_of_one_le {C : Set E} {p m : ℝ}
    (hp : 1 ≤ p) (hm : 0 ≤ m) {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConvexOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_nn : 0 ≤ Φ x) (hy_nn : 0 ≤ Φ y)
    (hf' : HasGateauxDerivAt Φ f' x) :
    Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + p * m * Φ x ^ (p - 1) * ω ‖x - y‖ ≤
      m * Φ y ^ p := by
  rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
  · have hx_eq : Φ x = 0 := hx0.symm
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · have htend_L := tendsto_gateaux_segment_slope (y := y) hf'
      have htend_R : Tendsto (fun t : ℝ ↦ m * Φ y - m * (1 - t) * ω ‖x - y‖) (𝓝[>] 0)
          (𝓝 (m * Φ y - m * ω ‖x - y‖)) := by
        have hcont : Continuous (fun t : ℝ ↦ m * Φ y - m * (1 - t) * ω ‖x - y‖) :=
          continuous_const.sub
            ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)
        have hc := hcont.tendsto (0 : ℝ)
        simp only [sub_zero, mul_one] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t⁻¹ * (Φ ((1 - t) • x + t • y) - Φ x) ≤ m * Φ y - m * (1 - t) * ω ‖x - y‖ := by
        have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
          nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
        filter_upwards [self_mem_nhdsWithin, hlt1] with t ht0 ht1
        have hineq := hΦ.2 hx hy ht0 ht1
        rw [hx_eq, rpow_one, rpow_one, one_div_one, rpow_one, mul_zero, zero_add] at hineq
        have hmul := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr ht0.le)
        rw [hx_eq, sub_zero]
        have hR : t⁻¹ * (m * t * Φ y - m * t * (1 - t) * ω ‖x - y‖) =
            m * Φ y - m * (1 - t) * ω ‖x - y‖ := by
          field_simp [ht0.ne']
        rwa [hR] at hmul
      have hlim := le_of_tendsto_of_tendsto htend_L htend_R hev
      rw [hx_eq]
      simp only [rpow_one, sub_self, rpow_zero, mul_one, one_mul, zero_add]
      linarith
    · rw [hx_eq, zero_rpow (zero_lt_one.trans hp_gt).ne', zero_rpow (sub_pos.mpr hp_gt).ne']
      simp only [mul_zero, zero_mul, add_zero]
      exact mul_nonneg hm (rpow_nonneg hy_nn p)
  · exact hΦ.gateauxDeriv_le_of_pos (zero_lt_one.trans_le hp) hx hy hx_pos hy_nn hf'

/-- Repaired first-order gradient inequality for `ω`-`m`-`M_p`-star-convex functions when `p < 0`
(with `0 < Φ x` and `0 < Φ y`): multiplying by `p * Φ x ^ (p - 1) < 0` reverses the inequality,
yielding
`m * Φ y ^ p ≤ Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + p * m * Φ x ^ (p - 1) * ω ‖x - y‖`. -/
theorem OmegaMMpStarConvexOn.gateauxDeriv_ge_of_neg {C : Set E} {p m : ℝ} (hp : p < 0)
    {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConvexOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_pos : 0 < Φ x) (_hy_pos : 0 < Φ y)
    (hf' : HasGateauxDerivAt Φ f' x) :
    m * Φ y ^ p ≤
      Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + p * m * Φ x ^ (p - 1) * ω ‖x - y‖ := by
  have hbase := omegaMMpStarConvexOn_deriv_le hp.ne hΦ hx hy hx_pos hf'
  have hfac_neg : p * Φ x ^ (p - 1) < 0 :=
    mul_neg_of_neg_of_pos hp (rpow_pos_of_pos hx_pos (p - 1))
  have hmul := mul_le_mul_of_nonpos_left hbase hfac_neg.le
  rw [mp_deriv_scale_eq hp.ne hx_pos] at hmul
  linarith

/-- Repaired dual first-order gradient inequality for `ω`-`m`-`M_p`-star-concave functions when
`p > 0` (with `0 < Φ x` and `0 ≤ Φ y`):
`m * Φ y ^ p ≤ Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) - p * m * Φ x ^ (p - 1) * ω ‖x - y‖`. -/
theorem OmegaMMpStarConcaveOn.gateauxDeriv_ge_of_pos {C : Set E} {p m : ℝ} (hp : 0 < p)
    {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConcaveOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_pos : 0 < Φ x) (_hy_nn : 0 ≤ Φ y)
    (hf' : HasGateauxDerivAt Φ f' x) :
    m * Φ y ^ p ≤
      Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) - p * m * Φ x ^ (p - 1) * ω ‖x - y‖ := by
  have hbase := omegaMMpStarConcaveOn_le_deriv hp.ne' hΦ hx hy hx_pos hf'
  have hfac_pos : 0 < p * Φ x ^ (p - 1) := mul_pos hp (rpow_pos_of_pos hx_pos (p - 1))
  have hmul := mul_le_mul_of_nonneg_left hbase hfac_pos.le
  rw [mp_deriv_scale_add_eq hp.ne' hx_pos] at hmul
  linarith

/-- Repaired dual first-order gradient inequality for `ω`-`m`-`M_p`-star-concave functions when
`p < 0` (with `0 < Φ x` and `0 < Φ y`):
`Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) - p * m * Φ x ^ (p - 1) * ω ‖x - y‖ ≤ m * Φ y ^ p`. -/
theorem OmegaMMpStarConcaveOn.gateauxDeriv_le_of_neg {C : Set E} {p m : ℝ} (hp : p < 0)
    {ω : ℝ → ℝ} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : OmegaMMpStarConcaveOn C p m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx_pos : 0 < Φ x) (_hy_pos : 0 < Φ y)
    (hf' : HasGateauxDerivAt Φ f' x) :
    Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) - p * m * Φ x ^ (p - 1) * ω ‖x - y‖ ≤
      m * Φ y ^ p := by
  have hbase := omegaMMpStarConcaveOn_le_deriv hp.ne hΦ hx hy hx_pos hf'
  have hfac_neg : p * Φ x ^ (p - 1) < 0 :=
    mul_neg_of_neg_of_pos hp (rpow_pos_of_pos hx_pos (p - 1))
  have hmul := mul_le_mul_of_nonpos_left hbase hfac_neg.le
  rw [mp_deriv_scale_add_eq hp.ne hx_pos] at hmul
  linarith

/-- Counterexample showing the concave modulus sign in Lemma 4 flips from `+` to `-` (and cannot
simply reverse the `≥` sign while keeping `+ m * ω`): for `p = 1`, `m = 1`, `ω(r) = -r ^ 2`, and
`Φ(z) = z ^ 2 + 1` on `C = Ioi 0`, `Φ` satisfies `OmegaMMpStarConcaveOn C 1 1 ω Φ` (with exact
equality), yet at `x = 1, y = 2` we have
`Φ(1) + Φ'(1)(2 - 1) + ω(|1 - 2|) = 2 + 2 - 1 = 3 < 5 = Φ(2)` (refuting the literal reversed
inequality with `+ m * ω`), while the repaired `- p * m * Φ(x)^(p-1) * ω` bound gives `5 ≤ 5`. -/
theorem not_lem4_concave_plus_omega :
    let C : Set ℝ := Ioi 0
    let ω : ℝ → ℝ := fun r ↦ -(r ^ 2)
    let Φ : ℝ → ℝ := fun z ↦ z ^ 2 + 1
    let f' : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let x : ℝ := 1
    let y : ℝ := 2
    IsOpen C ∧ Convex ℝ C ∧ (∀ z ∈ C, 0 < Φ z) ∧
      x ∈ C ∧ y ∈ C ∧
      OmegaMMpStarConcaveOn C 1 1 ω Φ ∧
      HasGateauxDerivAt Φ f' x ∧
      Φ x ^ (1 : ℝ) + 1 * Φ x ^ ((1 : ℝ) - 1) * f' (y - x) + 1 * ω ‖x - y‖ < Φ y ^ (1 : ℝ) := by
  dsimp only
  refine ⟨isOpen_Ioi, convex_Ioi 0, fun z _ ↦ by positivity, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [omegaMMpStarConcaveOn_iff]
    refine ⟨convex_Ioi 0, fun u _ v _ t _ _ ↦ ?_⟩
    simp only [one_div_one, rpow_one, one_mul, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hid : ((1 - t) * u + t * v) ^ 2 + 1 =
        (1 - t) * (u ^ 2 + 1) + t * (v ^ 2 + 1) + t * (1 - t) * (-(u - v) ^ 2) := by ring
    linarith
  · intro v
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (1 : ℝ)
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 : ℝ)) ((1 : ℝ) + (0 : ℝ) * v) := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hsq := (hpow.comp (0 : ℝ) hlin).add_const (1 : ℝ)
    simpa [HasLineDerivAt, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_assoc]
      using hsq
  · simp only [rpow_one, sub_self, rpow_zero, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Counterexample to the unscaled `m * ω ‖x - y‖` term (missing factor `p * Φ(x)^(p-1)`) for
`p > 0`: on `C = Ioo 0 (1 / 4)` with `p = 2`, `m = 1`, `ω(r) = 2 * r ^ 2`, and `Φ = id`, `Φ` is
`ω`-`1`-`M_2`-star-convex on `C`, yet at `x = 1/8, y = 3/16` we have
`Φ y ^ 2 = 9/256 < 10/256 = Φ x ^ 2 + 2 * Φ x * (y - x) + ω |x - y|`. -/
theorem not_lem4_literal_pos :
    let C : Set ℝ := Ioo 0 (1 / 4)
    let p : ℝ := 2
    let m : ℝ := 1
    let ω : ℝ → ℝ := fun r ↦ 2 * r ^ 2
    let Φ : ℝ → ℝ := id
    let f' : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let x : ℝ := 1 / 8
    let y : ℝ := 3 / 16
    IsOpen C ∧ Convex ℝ C ∧ (∀ z ∈ C, 0 < Φ z) ∧
      x ∈ C ∧ y ∈ C ∧
      OmegaMMpStarConvexOn C p m ω Φ ∧
      HasGateauxDerivAt Φ f' x ∧
      Φ y ^ p < Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + m * ω ‖x - y‖ := by
  dsimp only
  refine ⟨isOpen_Ioo, convex_Ioo 0 (1 / 4), fun z hz ↦ hz.1, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [omegaMMpStarConvexOn_iff]
    refine ⟨convex_Ioo 0 (1 / 4), fun u hu v hv t ht0 ht1 ↦ ?_⟩
    simp only [id_eq, smul_eq_mul, one_mul, Real.norm_eq_abs, sq_abs]
    have hcomb_pos : 0 < (1 - t) * u + t * v :=
      add_pos (mul_pos (sub_pos.mpr ht1) hu.1) (mul_pos ht0 hv.1)
    have hcomb_lt : (1 - t) * u + t * v < 1 / 4 := by nlinarith [hu.2, hv.2]
    have hsq_pos : 0 < (1 - t) * u ^ 2 + t * v ^ 2 :=
      add_pos (mul_pos (sub_pos.mpr ht1) (sq_pos_of_pos hu.1)) (mul_pos ht0 (sq_pos_of_pos hv.1))
    have hsq_lt : (1 - t) * u ^ 2 + t * v ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have hu2 : u ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
      have hv2 : v ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2]
      nlinarith
    set R : ℝ := ((1 - t) * u ^ (2 : ℝ) + t * v ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) with hR_def
    have hR_sq : R ^ 2 = (1 - t) * u ^ 2 + t * v ^ 2 := by
      have h2 : ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z ↦ rpow_two z
      rw [hR_def]
      simp_rw [h2]
      rw [← rpow_two, ← rpow_mul hsq_pos.le]
      norm_num
    have hR_pos : 0 < R := by
      rw [hR_def]
      have h2 : ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z ↦ rpow_two z
      simp_rw [h2]
      exact rpow_pos_of_pos hsq_pos _
    have hR_lt : R < 1 / 4 := by nlinarith [hR_sq, hsq_lt, hR_pos]
    have hdiff_sq : R ^ 2 - ((1 - t) * u + t * v) ^ 2 = t * (1 - t) * (u - v) ^ 2 := by
      rw [hR_sq]; ring
    have hdenom_pos : 0 < R + ((1 - t) * u + t * v) := add_pos hR_pos hcomb_pos
    have hdenom_lt : R + ((1 - t) * u + t * v) < 1 / 2 := by linarith
    have hfactor : (R - ((1 - t) * u + t * v)) * (R + ((1 - t) * u + t * v)) =
        t * (1 - t) * (u - v) ^ 2 := by
      nlinarith [hdiff_sq]
    have hnum_nn : 0 ≤ t * (1 - t) * (u - v) ^ 2 :=
      mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)) (sq_nonneg _)
    nlinarith [hfactor, hdenom_pos, hdenom_lt, hnum_nn]
  · intro v
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 8 : ℝ) + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (1 / 8 : ℝ)
    simpa [HasLineDerivAt, id_eq, smul_eq_mul] using hlin
  · simp only [id_eq, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    have h2 : ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z ↦ rpow_two z
    rw [h2, h2]
    norm_num

/-- Counterexample to the inequality direction for `p < 0` (even for `m = 1, ω = 0`): on
`C = Ioi 0` with `p = -1`, `m = 1`, `ω = 0`, and `Φ(z) = z ^ (-1/2)`, `Φ(z)^(-1) = z^(1/2)` is
concave on `Ioi 0`, so `Φ` is `0`-`1`-`M_{-1}`-star-convex, yet at `x = 1, y = 4` we have
`Φ(4)^(-1) = 2 < 5/2 = Φ(1)^(-1) + (-1) * Φ(1)^(-2) * Φ'(1)(4 - 1)`. -/
theorem not_lem4_literal_neg :
    let C : Set ℝ := Ioi 0
    let p : ℝ := -1
    let m : ℝ := 1
    let ω : ℝ → ℝ := 0
    let Φ : ℝ → ℝ := fun z ↦ z ^ (-(1 / 2 : ℝ))
    let f' : ℝ →L[ℝ] ℝ := (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
    let x : ℝ := 1
    let y : ℝ := 4
    IsOpen C ∧ Convex ℝ C ∧ (∀ z ∈ C, 0 < Φ z) ∧
      x ∈ C ∧ y ∈ C ∧
      OmegaMMpStarConvexOn C p m ω Φ ∧
      HasGateauxDerivAt Φ f' x ∧
      Φ y ^ p < Φ x ^ p + p * Φ x ^ (p - 1) * f' (y - x) + m * ω ‖x - y‖ := by
  dsimp only
  refine ⟨isOpen_Ioi, convex_Ioi 0, fun z hz ↦ rpow_pos_of_pos hz _, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [← mpConvexOn_iff_omegaMMpStarConvexOn (by norm_num : (-1 : ℝ) ≠ 0),
      mpConvexOn_iff_concaveOn_rpow_of_neg (by norm_num : (-1 : ℝ) < 0)
        (fun z hz ↦ rpow_pos_of_pos hz _)]
    have hsqrt_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) := by
      have h := Real.strictConcaveOn_rpow (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact h.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hmem : a • u + b • v ∈ Ioi (0 : ℝ) := convex_Ioi 0 hu hv ha hb hab
    have hsim : ∀ z ∈ Ioi (0 : ℝ), (z ^ (-(1 / 2 : ℝ))) ^ (-1 : ℝ) = z ^ (1 / 2 : ℝ) :=
      fun z hz ↦ by rw [← rpow_mul hz.le]; norm_num
    dsimp only
    rw [hsim _ hu, hsim _ hv, hsim _ hmem]
    exact hsqrt_conc.2 hu hv ha hb hab
  · intro v
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (1 : ℝ)
    have hrpow := hlin.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    simpa [HasLineDerivAt, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
      using hrpow
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      add_zero]
    have h4 : ((4 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-1 : ℝ) = 2 := by
      rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4sq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hhalf : -(1 / 2 : ℝ) * -1 = (1 / 2 : ℝ) := by norm_num
      rw [hhalf, h4sq, ← rpow_two, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h4]
    norm_num

/-- Gradient inequality for `M_0`-convex (log-convex) strictly positive Gâteaux differentiable
functions: `f' (y - x) / Φ x ≤ Real.log (Φ y) - Real.log (Φ x)`. -/
theorem mpConvexOn_zero_gateauxDeriv_le {C : Set E} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : MpConvexOn C 0 Φ) (hΦpos : ∀ z ∈ C, 0 < Φ z)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hf' : HasGateauxDerivAt Φ f' x) :
    f' (y - x) / Φ x ≤ Real.log (Φ y) - Real.log (Φ x) := by
  have hlog_conv : ConvexOn ℝ C (fun z ↦ Real.log (Φ z)) :=
    (mpConvexOn_zero_iff_convexOn_log hΦpos).mp hΦ
  have hstar : OmegaMStarConvexOn C 1 (0 : ℝ → ℝ) (fun z ↦ Real.log (Φ z)) := by
    have hm := (mStarConvexOn_iff (C := C) (m := 1) (Φ := fun z ↦ Real.log (Φ z))).mp
      ((mStarConvexOn_one_iff_convexOn (C := C) (Φ := fun z ↦ Real.log (Φ z))).mpr hlog_conv)
    exact (omegaMStarConvexOn_iff (C := C) (m := 1) (ω := 0) (Φ := fun z ↦ Real.log (Φ z))).mpr
      ⟨hm.1, fun u hu v hv t ht0 ht1 ↦ by simpa using hm.2 hu hv ht0 ht1⟩
  have hlog_gat : HasGateauxDerivAt (fun z ↦ Real.log (Φ z)) ((Φ x)⁻¹ • f') x := fun v ↦ by
    have hline : HasLineDerivAt ℝ Φ (f' v) x v := hf' v
    have hlog_d := hline.log (by simpa using (hΦpos x hx).ne')
    simpa [HasLineDerivAt, smul_apply, smul_eq_mul, div_eq_inv_mul] using hlog_d
  have hineq := hstar.gateauxDeriv_le_sub hx hy hlog_gat
  simp only [one_smul, Pi.zero_apply, smul_apply, smul_eq_mul] at hineq
  rw [div_eq_inv_mul]
  linarith

/-- Dual gradient inequality for `M_0`-concave (log-concave) strictly positive Gâteaux
differentiable functions: `Real.log (Φ y) - Real.log (Φ x) ≤ f' (y - x) / Φ x`. -/
theorem mpConcaveOn_zero_le_gateauxDeriv {C : Set E} {Φ : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΦ : MpConcaveOn C 0 Φ) (hΦpos : ∀ z ∈ C, 0 < Φ z)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hf' : HasGateauxDerivAt Φ f' x) :
    Real.log (Φ y) - Real.log (Φ x) ≤ f' (y - x) / Φ x := by
  have hlog_conc : ConcaveOn ℝ C (fun z ↦ Real.log (Φ z)) :=
    (mpConcaveOn_zero_iff_concaveOn_log hΦpos).mp hΦ
  have hneg_conv : ConvexOn ℝ C (fun z ↦ -Real.log (Φ z)) := hlog_conc.neg
  have hstar : OmegaMStarConvexOn C 1 (0 : ℝ → ℝ) (fun z ↦ -Real.log (Φ z)) := by
    have hm := (mStarConvexOn_iff (C := C) (m := 1) (Φ := fun z ↦ -Real.log (Φ z))).mp
      ((mStarConvexOn_one_iff_convexOn (C := C) (Φ := fun z ↦ -Real.log (Φ z))).mpr hneg_conv)
    exact (omegaMStarConvexOn_iff (C := C) (m := 1) (ω := 0) (Φ := fun z ↦ -Real.log (Φ z))).mpr
      ⟨hm.1, fun u hu v hv t ht0 ht1 ↦ by simpa using hm.2 hu hv ht0 ht1⟩
  have hlog_gat : HasGateauxDerivAt (fun z ↦ -Real.log (Φ z)) (-((Φ x)⁻¹ • f')) x := fun v ↦ by
    have hline : HasLineDerivAt ℝ Φ (f' v) x v := hf' v
    have h1 := (hline.log (by simpa using (hΦpos x hx).ne')).neg
    change HasDerivAt (fun t : ℝ ↦ -Real.log (Φ (x + t • v))) _ 0
    have hfun : (-fun y : ℝ ↦ Real.log (Φ (x + y • v))) =
        (fun t : ℝ ↦ -Real.log (Φ (x + t • v))) := rfl
    rw [hfun] at h1
    simpa [neg_apply, smul_apply, smul_eq_mul, div_eq_inv_mul] using h1
  have hineq := hstar.gateauxDeriv_le_sub hx hy hlog_gat
  simp only [one_smul, Pi.zero_apply, neg_apply, smul_apply, smul_eq_mul] at hineq
  rw [div_eq_inv_mul]
  linarith

end PowerMeanGradient

end Papers.arxiv_2207_08058
