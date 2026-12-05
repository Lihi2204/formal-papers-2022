/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v1),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.Construction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-standard Null Lagrangians and Their First Harmonics

This module formalizes the rational generating-function construction of non-standard null
Lagrangians and their first harmonics:

1. **Rational generating function and non-standard null Lagrangian**:
   the fractional generating function `nsNullGen` (`f₁ t / (f₂ t * x + f₃ t * t + f₄ t)`),
   repaired time-coefficient combinations (`nsNullH₂`, `nsNullH₃`, `nsNullH₄`), velocity-independent
   logarithmic-rational term `nsNull1Q`, reduced coefficient `nsNull1C`, and non-standard null
   Lagrangian `nsNull1Lagrangian`, together with `genNullLagrangian` equivalence away from `x = 0`
   (`nsNull1Lagrangian_eq_genNullLagrangian`), partial-derivative closedness
   (`partialSnd_nsNullGen`, `partialFst_nsNull1Q`, `partialFst_nsNull1Q_eq_partialSnd_nsNullGen`),
   minimal-regularity nullity (`eulerLagrangeOp_nsNull1Lagrangian_eq_zero`,
   `isNullLagrangianOn_nsNull1Lagrangian`), and rectangular `C²` gauge-potential existence
   (`exists_gauge_potential_of_nsNull1Lagrangian`).
2. **First harmonic of the non-standard null Lagrangian**:
   the first harmonic `nsNull1Harmonic1Lagrangian`, pointwise identification with
   `harmonicAffineLagrangian 1 (nsNullGen ...) (nsNull1Q ... 0) f` on the nonvanishing locus
   (`nsNull1Harmonic1Lagrangian_eq_harmonicAffineLagrangian`), minimal-regularity nullity
   (`eulerLagrangeOp_nsNull1Harmonic1Lagrangian_eq_zero`,
   `isNullLagrangianOn_nsNull1Harmonic1Lagrangian`), and the smooth `ContDiffOn` bridge to
   `isNullLagrangianOn_harmonicAffineLagrangian`
   (`isNullLagrangianOn_nsNull1Harmonic1Lagrangian_of_contDiffOn`).
3. **Printed formulas, counterexamples, and non-vacuity witnesses**:
   explicit definitions of the as-printed auxiliary terms (`printedNsNullH₃`, `printedNsNullH₄`)
   and printed Lagrangians (`printedNsNull1Lagrangian`, `printedNsNull1Harmonic1Lagrangian`),
   smooth nonvanishing counterexamples isolating both printed discrepancies
   (`printedNsNull1Lagrangian_not_null_denom_witness`,
   `printedNsNull1Lagrangian_not_null_h3_witness`,
   `printedNsNull1Harmonic1Lagrangian_not_null_denom_witness`,
   `printedNsNull1Harmonic1Lagrangian_not_null_h3_witness`), and non-vacuity witnesses for the
   repaired Lagrangians (`nsNull1Lagrangian_witness`, `nsNull1Harmonic1Lagrangian_witness`).

## Main declarations

* `nsNullGen`, `nsNullH₂`, `nsNullH₂_def`, `nsNullH₃`, `nsNullH₃_def`, `nsNullH₄`, `nsNullH₄_def`,
  `nsNull1Q`, `nsNull1C`, `nsNull1Lagrangian`:
  repaired rational generating function, auxiliary Wronskian-type coefficients, and non-standard
  null Lagrangian.
* `nsNull1Lagrangian_eq_genNullLagrangian`, `partialFst_nsNullGen`, `partialSnd_nsNullGen`,
  `partialFst_nsNull1Q`, `partialFst_nsNull1Q_eq_partialSnd_nsNullGen`: closedness and
  `genNullLagrangian` identities.
* `eulerLagrangeOp_nsNull1Lagrangian_eq_zero`, `isNullLagrangianOn_nsNull1Lagrangian`,
  `contDiffOn_nsNullGen`, `contDiffOn_nsNull1Q`, `exists_gauge_potential_of_nsNull1Lagrangian`:
  minimal-regularity nullity and rectangular gauge potential for `nsNull1Lagrangian`.
* `nsNull1Harmonic1Lagrangian`, `nsNull1Harmonic1Lagrangian_eq_harmonicAffineLagrangian`,
  `eulerLagrangeOp_nsNull1Harmonic1Lagrangian_eq_zero`,
  `isNullLagrangianOn_nsNull1Harmonic1Lagrangian`,
  `isNullLagrangianOn_nsNull1Harmonic1Lagrangian_of_contDiffOn`: first harmonic and its nullity.
* `printedNsNullH₃`, `printedNsNullH₃_def`, `printedNsNullH₄`, `printedNsNullH₄_def`,
  `printedNsNull1Lagrangian`, `printedNsNull1Harmonic1Lagrangian`,
  `printedNsNull1Lagrangian_not_null_denom_witness`,
  `printedNsNull1Lagrangian_not_null_h3_witness`,
  `printedNsNull1Harmonic1Lagrangian_not_null_denom_witness`,
  `printedNsNull1Harmonic1Lagrangian_not_null_h3_witness`: printed formulas and counterexamples.
* `nsNull1Lagrangian_witness`, `nsNull1Harmonic1Lagrangian_witness`: non-vacuity witnesses for the
  repaired non-standard null Lagrangian and its first harmonic.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v1`,
Section 3.2, lines 488–550):

*  (lines 496–501): `nsNullGen`, `partialFst_nsNullGen`,
  `partialSnd_nsNullGen`, `contDiffOn_nsNullGen`.
*  (lines 505–522): `nsNullH₂`, `nsNullH₃`, `nsNullH₄`, `nsNull1Q`,
  `nsNull1C`, `nsNull1Lagrangian`, `nsNull1Lagrangian_eq_genNullLagrangian`,
  `partialFst_nsNull1Q`, `partialFst_nsNull1Q_eq_partialSnd_nsNullGen`,
  `eulerLagrangeOp_nsNull1Lagrangian_eq_zero`, `isNullLagrangianOn_nsNull1Lagrangian`,
  `contDiffOn_nsNull1Q`, `exists_gauge_potential_of_nsNull1Lagrangian`,
  `printedNsNullH₃`, `printedNsNullH₄`, `printedNsNull1Lagrangian`,
  `printedNsNull1Lagrangian_not_null_denom_witness`,
  `printedNsNull1Lagrangian_not_null_h3_witness`, `nsNull1Lagrangian_witness`.
*  (lines 527–544): `nsNull1Harmonic1Lagrangian`,
  `nsNull1Harmonic1Lagrangian_eq_harmonicAffineLagrangian`,
  `eulerLagrangeOp_nsNull1Harmonic1Lagrangian_eq_zero`,
  `isNullLagrangianOn_nsNull1Harmonic1Lagrangian`,
  `isNullLagrangianOn_nsNull1Harmonic1Lagrangian_of_contDiffOn`,
  `printedNsNull1Harmonic1Lagrangian`,
  `printedNsNull1Harmonic1Lagrangian_not_null_denom_witness`,
  `printedNsNull1Harmonic1Lagrangian_not_null_h3_witness`,
  `nsNull1Harmonic1Lagrangian_witness`.

## Formalization Notes

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v1`, lines
505–544):

1. In  (lines 519–522), the term `- f₁(t) f₃(t)` arising from
   differentiating `f₃(t) t` in `∂_t (f₂(t) x + f₃(t) t + f₄(t))` is placed inside `h₃(t)`
   (`printedNsNullH₃`) instead of inside the `t⁰`-coefficient `h₄(t)` (`nsNullH₄`), causing
   an unwanted extra factor of `t` in both  and
   . Witnessed by
   `printedNsNull1Lagrangian_not_null_h3_witness` and
   `printedNsNull1Harmonic1Lagrangian_not_null_h3_witness`.
2. In the second bracketed fraction of both  (line 510) and
    (line 538), the denominator is printed as
   `f₃(t) x + f₃(t) t + f₄(t)` rather than `f₂(t) x + f₃(t) t + f₄(t)`. Witnessed by
   `printedNsNull1Lagrangian_not_null_denom_witness` and
   `printedNsNull1Harmonic1Lagrangian_not_null_denom_witness`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Definitions and Evaluation API -/

section NonstandardDefs

/-- Rational generating function `B (x, t) = f₁ t / (f₂ t * x + f₃ t * t + f₄ t)`. -/
noncomputable def nsNullGen (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ p.2 / (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2)

/-- Definitional unfolding of `nsNullGen`. -/
theorem nsNullGen_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ) :
    nsNullGen f₁ f₂ f₃ f₄ p = f₁ p.2 / (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2) := (rfl)

@[simp, grind =]
theorem nsNullGen_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (x t : ℝ) :
    nsNullGen f₁ f₂ f₃ f₄ (x, t) = f₁ t / (f₂ t * x + f₃ t * t + f₄ t) := (rfl)

/-- Auxiliary time coefficient `h₂(t) = f₁'(t) f₂(t) - f₁(t) f₂'(t)`. -/
noncomputable def nsNullH₂ (f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f₁ t * f₂ t - f₁ t * deriv f₂ t

/-- Definitional unfolding of `nsNullH₂`. -/
theorem nsNullH₂_def (f₁ f₂ : ℝ → ℝ) :
    nsNullH₂ f₁ f₂ = fun t ↦ deriv f₁ t * f₂ t - f₁ t * deriv f₂ t := (rfl)

@[simp, grind =]
theorem nsNullH₂_apply (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    nsNullH₂ f₁ f₂ t = deriv f₁ t * f₂ t - f₁ t * deriv f₂ t := (rfl)

/-- Repaired auxiliary time coefficient `h₃(t) = f₁'(t) f₃(t) - f₁(t) f₃'(t)`. -/
noncomputable def nsNullH₃ (f₁ f₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f₁ t * f₃ t - f₁ t * deriv f₃ t

/-- Definitional unfolding of `nsNullH₃`. -/
theorem nsNullH₃_def (f₁ f₃ : ℝ → ℝ) :
    nsNullH₃ f₁ f₃ = fun t ↦ deriv f₁ t * f₃ t - f₁ t * deriv f₃ t := (rfl)

@[simp, grind =]
theorem nsNullH₃_apply (f₁ f₃ : ℝ → ℝ) (t : ℝ) :
    nsNullH₃ f₁ f₃ t = deriv f₁ t * f₃ t - f₁ t * deriv f₃ t := (rfl)

/-- Repaired auxiliary time coefficient `h₄(t) = f₁'(t) f₄(t) - f₁(t) f₄'(t) - f₁(t) f₃(t)`. -/
noncomputable def nsNullH₄ (f₁ f₃ f₄ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f₁ t * f₄ t - f₁ t * deriv f₄ t - f₁ t * f₃ t

/-- Definitional unfolding of `nsNullH₄`. -/
theorem nsNullH₄_def (f₁ f₃ f₄ : ℝ → ℝ) :
    nsNullH₄ f₁ f₃ f₄ = fun t ↦ deriv f₁ t * f₄ t - f₁ t * deriv f₄ t - f₁ t * f₃ t := (rfl)

@[simp, grind =]
theorem nsNullH₄_apply (f₁ f₃ f₄ : ℝ → ℝ) (t : ℝ) :
    nsNullH₄ f₁ f₃ f₄ t = deriv f₁ t * f₄ t - f₁ t * deriv f₄ t - f₁ t * f₃ t := (rfl)

/-- Repaired velocity-independent planar term `Q (x, t)` for the rational non-standard null
Lagrangian generated by `nsNullGen f₁ f₂ f₃ f₄` with pure-time gauge term `f`. -/
noncomputable def nsNull1Q (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  nsNullH₂ f₁ f₂ p.2 / f₂ p.2 ^ 2 *
      (Real.log |f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2| +
        (f₃ p.2 * p.2 + f₄ p.2) / (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2)) -
    (nsNullH₃ f₁ f₃ p.2 * p.2 + nsNullH₄ f₁ f₃ f₄ p.2) /
      (f₂ p.2 * (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2)) +
    f p.2

/-- Definitional unfolding of `nsNull1Q`. -/
theorem nsNull1Q_def (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (p : ℝ × ℝ) :
    nsNull1Q f₁ f₂ f₃ f₄ f p =
      nsNullH₂ f₁ f₂ p.2 / f₂ p.2 ^ 2 *
          (Real.log |f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2| +
            (f₃ p.2 * p.2 + f₄ p.2) / (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2)) -
        (nsNullH₃ f₁ f₃ p.2 * p.2 + nsNullH₄ f₁ f₃ f₄ p.2) /
          (f₂ p.2 * (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2)) +
        f p.2 := (rfl)

@[simp, grind =]
theorem nsNull1Q_apply (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (x t : ℝ) :
    nsNull1Q f₁ f₂ f₃ f₄ f (x, t) =
      nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₂ t * x + f₃ t * t + f₄ t)) -
        (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) +
        f t := (rfl)

/-- Reduced coefficient `C (x, t) = nsNull1Q f₁ f₂ f₃ f₄ 0 (x, t) / x` representing
`nsNull1Lagrangian` in `genNullLagrangian` form away from `x = 0`. -/
noncomputable def nsNull1C (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0) p / p.1

/-- Definitional unfolding of `nsNull1C`. -/
theorem nsNull1C_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ) :
    nsNull1C f₁ f₂ f₃ f₄ p = nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0) p / p.1 := (rfl)

@[simp, grind =]
theorem nsNull1C_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (x t : ℝ) :
    nsNull1C f₁ f₂ f₃ f₄ (x, t) =
      (nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₂ t * x + f₃ t * t + f₄ t)) -
        (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t))) / x := by
  simp [nsNull1C_def]

/-- Repaired non-standard null Lagrangian `affineVelLagrangian (nsNullGen f₁ f₂ f₃ f₄)
(nsNull1Q f₁ f₂ f₃ f₄ f)` generated by the rational generating function. -/
noncomputable def nsNull1Lagrangian (f₁ f₂ f₃ f₄ f : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  affineVelLagrangian (nsNullGen f₁ f₂ f₃ f₄) (nsNull1Q f₁ f₂ f₃ f₄ f)

/-- Definitional unfolding of `nsNull1Lagrangian`. -/
theorem nsNull1Lagrangian_def (f₁ f₂ f₃ f₄ f : ℝ → ℝ) :
    nsNull1Lagrangian f₁ f₂ f₃ f₄ f =
      affineVelLagrangian (nsNullGen f₁ f₂ f₃ f₄) (nsNull1Q f₁ f₂ f₃ f₄ f) := (rfl)

@[simp, grind =]
theorem nsNull1Lagrangian_apply (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (t x v : ℝ) :
    nsNull1Lagrangian f₁ f₂ f₃ f₄ f (t, x, v) =
      f₁ t / (f₂ t * x + f₃ t * t + f₄ t) * v +
        (nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
            (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
              (f₃ t * t + f₄ t) / (f₂ t * x + f₃ t * t + f₄ t)) -
          (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
            (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) +
          f t) := by
  rw [nsNull1Lagrangian_def, affineVelLagrangian_apply, nsNullGen_apply, nsNull1Q_apply]

/-- Away from `x = 0`, `nsNull1Lagrangian f₁ f₂ f₃ f₄ f` agrees pointwise with
`genNullLagrangian (nsNullGen f₁ f₂ f₃ f₄) (nsNull1C f₁ f₂ f₃ f₄) f`. -/
theorem nsNull1Lagrangian_eq_genNullLagrangian (f₁ f₂ f₃ f₄ f : ℝ → ℝ) {t x v : ℝ}
    (hx : x ≠ 0) :
    nsNull1Lagrangian f₁ f₂ f₃ f₄ f (t, x, v) =
      genNullLagrangian (nsNullGen f₁ f₂ f₃ f₄) (nsNull1C f₁ f₂ f₃ f₄) f (t, x, v) := by
  rw [nsNull1Lagrangian_def, affineVelLagrangian_apply, genNullLagrangian_apply, nsNull1C_def,
    nsNull1Q_apply, nsNull1Q_apply]
  have hdiv :
      (nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₂ t * x + f₃ t * t + f₄ t)) -
        (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) + 0) / x * x =
      nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₂ t * x + f₃ t * t + f₄ t)) -
        (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) := by
    field_simp [hx]
    ring
  rw [hdiv]
  ring

/-- Repaired first harmonic `L^{(1)}_{nsn}` of the rational non-standard null Lagrangian. -/
noncomputable def nsNull1Harmonic1Lagrangian (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (f₁ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) -
      f₁ z.1 * f₂ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2) * z.2.2 +
    nsNullH₂ f₁ f₂ z.1 / f₂ z.1 ^ 2 *
      (Real.log |f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1| +
        (f₃ z.1 * z.1 + f₄ z.1) / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) -
    (nsNullH₃ f₁ f₃ z.1 * z.1 + nsNullH₄ f₁ f₃ f₄ z.1) /
      (f₂ z.1 * (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) +
    (nsNullH₂ f₁ f₂ z.1 * z.2.1 + nsNullH₃ f₁ f₃ z.1 * z.1 + nsNullH₄ f₁ f₃ f₄ z.1) /
      (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2 +
    f z.1

/-- Definitional unfolding of `nsNull1Harmonic1Lagrangian`. -/
theorem nsNull1Harmonic1Lagrangian_def (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f z =
      (f₁ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) -
          f₁ z.1 * f₂ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2) * z.2.2 +
        nsNullH₂ f₁ f₂ z.1 / f₂ z.1 ^ 2 *
          (Real.log |f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1| +
            (f₃ z.1 * z.1 + f₄ z.1) / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) -
        (nsNullH₃ f₁ f₃ z.1 * z.1 + nsNullH₄ f₁ f₃ f₄ z.1) /
          (f₂ z.1 * (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) +
        (nsNullH₂ f₁ f₂ z.1 * z.2.1 + nsNullH₃ f₁ f₃ z.1 * z.1 + nsNullH₄ f₁ f₃ f₄ z.1) /
          (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2 +
        f z.1 := (rfl)

@[simp, grind =]
theorem nsNull1Harmonic1Lagrangian_apply (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (t x v : ℝ) :
    nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f (t, x, v) =
      (f₁ t / (f₂ t * x + f₃ t * t + f₄ t) -
          f₁ t * f₂ t / (f₂ t * x + f₃ t * t + f₄ t) ^ 2) * v +
        nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₂ t * x + f₃ t * t + f₄ t)) -
        (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) +
        (nsNullH₂ f₁ f₂ t * x + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          (f₂ t * x + f₃ t * t + f₄ t) ^ 2 +
        f t := (rfl)

/-- As-printed auxiliary time coefficient `h₃(t) = f₁'(t) f₃(t) - f₁(t) f₃'(t) - f₁(t) f₃(t)`
with the subtracted `f₁(t) f₃(t)` term placed inside `h₃`. -/
noncomputable def printedNsNullH₃ (f₁ f₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f₁ t * f₃ t - f₁ t * deriv f₃ t - f₁ t * f₃ t

/-- Definitional unfolding of `printedNsNullH₃`. -/
theorem printedNsNullH₃_def (f₁ f₃ : ℝ → ℝ) :
    printedNsNullH₃ f₁ f₃ = fun t ↦ deriv f₁ t * f₃ t - f₁ t * deriv f₃ t - f₁ t * f₃ t := (rfl)

@[simp, grind =]
theorem printedNsNullH₃_apply (f₁ f₃ : ℝ → ℝ) (t : ℝ) :
    printedNsNullH₃ f₁ f₃ t = deriv f₁ t * f₃ t - f₁ t * deriv f₃ t - f₁ t * f₃ t := (rfl)

/-- As-printed auxiliary time coefficient `h₄(t) = f₁'(t) f₄(t) - f₁(t) f₄'(t)` omitting
`- f₁(t) f₃(t)`. -/
noncomputable def printedNsNullH₄ (f₁ f₄ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f₁ t * f₄ t - f₁ t * deriv f₄ t

/-- Definitional unfolding of `printedNsNullH₄`. -/
theorem printedNsNullH₄_def (f₁ f₄ : ℝ → ℝ) :
    printedNsNullH₄ f₁ f₄ = fun t ↦ deriv f₁ t * f₄ t - f₁ t * deriv f₄ t := (rfl)

@[simp, grind =]
theorem printedNsNullH₄_apply (f₁ f₄ : ℝ → ℝ) (t : ℝ) :
    printedNsNullH₄ f₁ f₄ t = deriv f₁ t * f₄ t - f₁ t * deriv f₄ t := (rfl)

/-- As-printed rational non-standard Lagrangian using the `f₃(t) x + f₃(t) t + f₄(t)` denominator
and `printedNsNullH₃`, `printedNsNullH₄`. -/
noncomputable def printedNsNull1Lagrangian (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  f₁ z.1 * z.2.2 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) +
    nsNullH₂ f₁ f₂ z.1 / f₂ z.1 ^ 2 *
      (Real.log |f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1| +
        (f₃ z.1 * z.1 + f₄ z.1) / (f₃ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) -
    (printedNsNullH₃ f₁ f₃ z.1 * z.1 + printedNsNullH₄ f₁ f₄ z.1) /
      (f₂ z.1 * (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) +
    f z.1

/-- Definitional unfolding of `printedNsNull1Lagrangian`. -/
theorem printedNsNull1Lagrangian_def (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    printedNsNull1Lagrangian f₁ f₂ f₃ f₄ f z =
      f₁ z.1 * z.2.2 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) +
        nsNullH₂ f₁ f₂ z.1 / f₂ z.1 ^ 2 *
          (Real.log |f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1| +
            (f₃ z.1 * z.1 + f₄ z.1) / (f₃ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) -
        (printedNsNullH₃ f₁ f₃ z.1 * z.1 + printedNsNullH₄ f₁ f₄ z.1) /
          (f₂ z.1 * (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) +
        f z.1 := (rfl)

@[simp, grind =]
theorem printedNsNull1Lagrangian_apply (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (t x v : ℝ) :
    printedNsNull1Lagrangian f₁ f₂ f₃ f₄ f (t, x, v) =
      f₁ t * v / (f₂ t * x + f₃ t * t + f₄ t) +
        nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₃ t * x + f₃ t * t + f₄ t)) -
        (printedNsNullH₃ f₁ f₃ t * t + printedNsNullH₄ f₁ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) +
        f t := (rfl)

/-- As-printed first harmonic of the rational non-standard Lagrangian using the
`f₃(t) x + f₃(t) t + f₄(t)` denominator and `printedNsNullH₃`, `printedNsNullH₄`. -/
noncomputable def printedNsNull1Harmonic1Lagrangian
    (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (f₁ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) -
      f₁ z.1 * f₂ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2) * z.2.2 +
    nsNullH₂ f₁ f₂ z.1 / f₂ z.1 ^ 2 *
      (Real.log |f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1| +
        (f₃ z.1 * z.1 + f₄ z.1) / (f₃ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) -
    (printedNsNullH₃ f₁ f₃ z.1 * z.1 + printedNsNullH₄ f₁ f₄ z.1) /
      (f₂ z.1 * (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) +
    (nsNullH₂ f₁ f₂ z.1 * z.2.1 + printedNsNullH₃ f₁ f₃ z.1 * z.1 +
      printedNsNullH₄ f₁ f₄ z.1) /
      (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2 +
    f z.1

/-- Definitional unfolding of `printedNsNull1Harmonic1Lagrangian`. -/
theorem printedNsNull1Harmonic1Lagrangian_def (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    printedNsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f z =
      (f₁ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) -
          f₁ z.1 * f₂ z.1 / (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2) * z.2.2 +
        nsNullH₂ f₁ f₂ z.1 / f₂ z.1 ^ 2 *
          (Real.log |f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1| +
            (f₃ z.1 * z.1 + f₄ z.1) / (f₃ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) -
        (printedNsNullH₃ f₁ f₃ z.1 * z.1 + printedNsNullH₄ f₁ f₄ z.1) /
          (f₂ z.1 * (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1)) +
        (nsNullH₂ f₁ f₂ z.1 * z.2.1 + printedNsNullH₃ f₁ f₃ z.1 * z.1 +
          printedNsNullH₄ f₁ f₄ z.1) /
          (f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1) ^ 2 +
        f z.1 := (rfl)

@[simp, grind =]
theorem printedNsNull1Harmonic1Lagrangian_apply (f₁ f₂ f₃ f₄ f : ℝ → ℝ) (t x v : ℝ) :
    printedNsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f (t, x, v) =
      (f₁ t / (f₂ t * x + f₃ t * t + f₄ t) -
          f₁ t * f₂ t / (f₂ t * x + f₃ t * t + f₄ t) ^ 2) * v +
        nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
          (Real.log |f₂ t * x + f₃ t * t + f₄ t| +
            (f₃ t * t + f₄ t) / (f₃ t * x + f₃ t * t + f₄ t)) -
        (printedNsNullH₃ f₁ f₃ t * t + printedNsNullH₄ f₁ f₄ t) /
          (f₂ t * (f₂ t * x + f₃ t * t + f₄ t)) +
        (nsNullH₂ f₁ f₂ t * x + printedNsNullH₃ f₁ f₃ t * t + printedNsNullH₄ f₁ f₄ t) /
          (f₂ t * x + f₃ t * t + f₄ t) ^ 2 +
        f t := (rfl)

end NonstandardDefs

/-! ### 2. Partial Derivatives, Closedness, Regularity, and Nullity of `nsNull1Lagrangian` -/

section NonstandardCalculus

private lemma hasDerivAt_nsNullGen_fst (f₁ f₂ f₃ f₄ : ℝ → ℝ) {x t : ℝ}
    (hden : f₂ t * x + f₃ t * t + f₄ t ≠ 0) :
    HasDerivAt (fun y ↦ nsNullGen f₁ f₂ f₃ f₄ (y, t))
      (-(f₁ t * f₂ t) / (f₂ t * x + f₃ t * t + f₄ t) ^ 2) x := by
  have hd : HasDerivAt (fun y ↦ f₂ t * y + f₃ t * t + f₄ t) (f₂ t) x := by
    simpa using (((hasDerivAt_id x).const_mul (f₂ t)).add_const (f₃ t * t)).add_const (f₄ t)
  have hq := (hasDerivAt_const x (f₁ t)).fun_div hd hden
  refine hq.congr_deriv ?_
  ring

/-- First partial derivative of `nsNullGen f₁ f₂ f₃ f₄` at `(x, t)` away from the vanishing
denominator locus. -/
theorem partialFst_nsNullGen {f₁ f₂ f₃ f₄ : ℝ → ℝ} {x t : ℝ}
    (hden : f₂ t * x + f₃ t * t + f₄ t ≠ 0) :
    partialFst (nsNullGen f₁ f₂ f₃ f₄) (x, t) =
      -(f₁ t * f₂ t) / (f₂ t * x + f₃ t * t + f₄ t) ^ 2 := by
  rw [partialFst_def]
  exact (hasDerivAt_nsNullGen_fst f₁ f₂ f₃ f₄ hden).deriv

/-- Second partial derivative of `nsNullGen f₁ f₂ f₃ f₄` at `(x, t)` when `f₁, f₂, f₃, f₄` are
differentiable at `t` and the denominator `f₂ t * x + f₃ t * t + f₄ t` is nonzero. -/
theorem partialSnd_nsNullGen {f₁ f₂ f₃ f₄ : ℝ → ℝ} {x t : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hf₄ : DifferentiableAt ℝ f₄ t)
    (hden : f₂ t * x + f₃ t * t + f₄ t ≠ 0) :
    partialSnd (nsNullGen f₁ f₂ f₃ f₄) (x, t) =
      (nsNullH₂ f₁ f₂ t * x + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
        (f₂ t * x + f₃ t * t + f₄ t) ^ 2 := by
  rw [partialSnd_def]
  have hd_den : HasDerivAt (fun s ↦ f₂ s * x + f₃ s * s + f₄ s)
      (deriv f₂ t * x + (deriv f₃ t * t + f₃ t) + deriv f₄ t) t := by
    have h2 := hf₂.hasDerivAt.mul_const x
    have h3 : HasDerivAt (fun s ↦ f₃ s * s) (deriv f₃ t * t + f₃ t * 1) t :=
      hf₃.hasDerivAt.fun_mul (hasDerivAt_id t)
    simpa [mul_one] using (h2.fun_add h3).fun_add hf₄.hasDerivAt
  have hq := hf₁.hasDerivAt.fun_div hd_den hden
  refine hq.deriv.trans ?_
  simp only [nsNullH₂_apply, nsNullH₃_apply, nsNullH₄_apply]
  ring

private lemma hasDerivAt_nsNull1Q_fst (f₁ f₂ f₃ f₄ f : ℝ → ℝ) {x t : ℝ}
    (hf₂₀ : f₂ t ≠ 0) (hden : f₂ t * x + f₃ t * t + f₄ t ≠ 0) :
    HasDerivAt (fun y ↦ nsNull1Q f₁ f₂ f₃ f₄ f (y, t))
      ((nsNullH₂ f₁ f₂ t * x + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
        (f₂ t * x + f₃ t * t + f₄ t) ^ 2) x := by
  let D : ℝ → ℝ := fun y ↦ f₂ t * y + f₃ t * t + f₄ t
  have hD : HasDerivAt D (f₂ t) x := by
    simpa [D] using (((hasDerivAt_id x).const_mul (f₂ t)).add_const (f₃ t * t)).add_const (f₄ t)
  have hlog : HasDerivAt (fun y ↦ Real.log |D y|) (f₂ t / D x) x := by
    have heq : (fun y ↦ Real.log |D y|) = fun y ↦ Real.log (D y) := by
      ext y; exact Real.log_abs (D y)
    rw [heq]
    exact hD.log hden
  have hrat : HasDerivAt (fun y ↦ (f₃ t * t + f₄ t) / D y)
      ((0 * D x - (f₃ t * t + f₄ t) * f₂ t) / D x ^ 2) x :=
    (hasDerivAt_const x (f₃ t * t + f₄ t)).fun_div hD hden
  have ht1 : HasDerivAt
      (fun y ↦ nsNullH₂ f₁ f₂ t / f₂ t ^ 2 * (Real.log |D y| + (f₃ t * t + f₄ t) / D y))
      (nsNullH₂ f₁ f₂ t / f₂ t ^ 2 *
        (f₂ t / D x + (0 * D x - (f₃ t * t + f₄ t) * f₂ t) / D x ^ 2)) x :=
    (hlog.fun_add hrat).const_mul (nsNullH₂ f₁ f₂ t / f₂ t ^ 2)
  have ht2_den : HasDerivAt (fun y ↦ f₂ t * D y) (f₂ t * f₂ t) x := hD.const_mul (f₂ t)
  have ht2 : HasDerivAt
      (fun y ↦ (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) / (f₂ t * D y))
      ((0 * (f₂ t * D x) - (nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) * (f₂ t * f₂ t)) /
        (f₂ t * D x) ^ 2) x :=
    (hasDerivAt_const x _).fun_div ht2_den (mul_ne_zero hf₂₀ hden)
  have htot := (ht1.fun_sub ht2).fun_add (hasDerivAt_const x (f t))
  refine htot.congr_deriv ?_
  dsimp only [D]
  field_simp [hf₂₀, hden]
  ring

/-- Horizontal partial derivative of `nsNull1Q f₁ f₂ f₃ f₄ f` at `(x, t)` under `f₂ t ≠ 0` and
`f₂ t * x + f₃ t * t + f₄ t ≠ 0` (requiring no differentiability of `f₁, f₂, f₃, f₄, f`). -/
theorem partialFst_nsNull1Q {f₁ f₂ f₃ f₄ f : ℝ → ℝ} {x t : ℝ}
    (hf₂₀ : f₂ t ≠ 0) (hden : f₂ t * x + f₃ t * t + f₄ t ≠ 0) :
    partialFst (nsNull1Q f₁ f₂ f₃ f₄ f) (x, t) =
      (nsNullH₂ f₁ f₂ t * x + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
        (f₂ t * x + f₃ t * t + f₄ t) ^ 2 := by
  rw [partialFst_def]
  exact (hasDerivAt_nsNull1Q_fst f₁ f₂ f₃ f₄ f hf₂₀ hden).deriv

/-- **Generating compatibility for the rational non-standard null Lagrangian**: on
`{p | f₂ p.2 ≠ 0 ∧ f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2 ≠ 0}` when `f₁, f₂, f₃, f₄` are
differentiable at `p.2`, `partialSnd (nsNullGen ...) p = partialFst (nsNull1Q ... f) p` holds
for any `f : ℝ → ℝ`. -/
theorem partialFst_nsNull1Q_eq_partialSnd_nsNullGen {f₁ f₂ f₃ f₄ : ℝ → ℝ} (f : ℝ → ℝ)
    {p : ℝ × ℝ} (hf₁ : DifferentiableAt ℝ f₁ p.2) (hf₂ : DifferentiableAt ℝ f₂ p.2)
    (hf₃ : DifferentiableAt ℝ f₃ p.2) (hf₄ : DifferentiableAt ℝ f₄ p.2)
    (hp : p ∈ {p : ℝ × ℝ | f₂ p.2 ≠ 0 ∧ f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2 ≠ 0}) :
    partialSnd (nsNullGen f₁ f₂ f₃ f₄) p = partialFst (nsNull1Q f₁ f₂ f₃ f₄ f) p := by
  rcases p with ⟨x, t⟩
  rcases hp with ⟨hf₂₀, hden⟩
  rw [partialSnd_nsNullGen hf₁ hf₂ hf₃ hf₄ hden, partialFst_nsNull1Q hf₂₀ hden]

private lemma hasDerivAt_nsNullGen_along_curve {f₁ f₂ f₃ f₄ q : ℝ → ℝ} {t : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hf₄ : DifferentiableAt ℝ f₄ t)
    (hq : DifferentiableAt ℝ q t) (hden : f₂ t * q t + f₃ t * t + f₄ t ≠ 0) :
    HasDerivAt (fun s ↦ nsNullGen f₁ f₂ f₃ f₄ (q s, s))
      ((-(f₁ t * f₂ t) * deriv q t +
          (nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t)) /
        (f₂ t * q t + f₃ t * t + f₄ t) ^ 2) t := by
  have hd_den : HasDerivAt (fun s ↦ f₂ s * q s + f₃ s * s + f₄ s)
      ((deriv f₂ t * q t + f₂ t * deriv q t) +
        (deriv f₃ t * t + f₃ t * 1) + deriv f₄ t) t :=
    ((hf₂.hasDerivAt.fun_mul hq.hasDerivAt).fun_add
      (hf₃.hasDerivAt.fun_mul (hasDerivAt_id t))).fun_add hf₄.hasDerivAt
  have hq_div := hf₁.hasDerivAt.fun_div hd_den hden
  refine hq_div.congr_deriv ?_
  simp only [nsNullH₂_apply, nsNullH₃_apply, nsNullH₄_apply]
  ring

/-- Vanishing of `eulerLagrangeOp` on `nsNull1Lagrangian f₁ f₂ f₃ f₄ f` along any differentiable
curve `q` at `t` where `f₁, f₂, f₃, f₄` are differentiable, `f₂ t ≠ 0`, and the denominator
`f₂ t * q t + f₃ t * t + f₄ t ≠ 0` (for arbitrary `f : ℝ → ℝ`). -/
theorem eulerLagrangeOp_nsNull1Lagrangian_eq_zero {f₁ f₂ f₃ f₄ : ℝ → ℝ} (f : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hf₄ : DifferentiableAt ℝ f₄ t)
    (hq : DifferentiableAt ℝ q t) (hf₂₀ : f₂ t ≠ 0)
    (hden : f₂ t * q t + f₃ t * t + f₄ t ≠ 0) :
    eulerLagrangeOp (nsNull1Lagrangian f₁ f₂ f₃ f₄ f) q t = 0 := by
  have hm : HasDerivAt
      (fun s ↦ lagMom (nsNull1Lagrangian f₁ f₂ f₃ f₄ f) s (q s) (deriv q s))
      ((-(f₁ t * f₂ t) * deriv q t +
          (nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t)) /
        (f₂ t * q t + f₃ t * t + f₄ t) ^ 2) t := by
    simpa only [nsNull1Lagrangian_def, lagMom_affineVelLagrangian] using
      hasDerivAt_nsNullGen_along_curve hf₁ hf₂ hf₃ hf₄ hq hden
  have hp : lagPosDeriv (nsNull1Lagrangian f₁ f₂ f₃ f₄ f) t (q t) (deriv q t) =
      (-(f₁ t * f₂ t) * deriv q t +
          (nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t)) /
        (f₂ t * q t + f₃ t * t + f₄ t) ^ 2 := by
    rw [lagPosDeriv_def]
    have h1 := (hasDerivAt_nsNullGen_fst f₁ f₂ f₃ f₄ hden).mul_const (deriv q t)
    have h2 := hasDerivAt_nsNull1Q_fst f₁ f₂ f₃ f₄ f hf₂₀ hden
    have heq : (fun y ↦ nsNull1Lagrangian f₁ f₂ f₃ f₄ f (t, y, deriv q t)) =
        fun y ↦ nsNullGen f₁ f₂ f₃ f₄ (y, t) * deriv q t + nsNull1Q f₁ f₂ f₃ f₄ f (y, t) := by
      ext y; rw [nsNull1Lagrangian_def, affineVelLagrangian_apply]
    rw [heq, (h1.fun_add h2).deriv]
    ring
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp, sub_self]

/-- On any time set `J` where `f₁, f₂, f₃, f₄` are differentiable and `f₂` never vanishes,
`nsNull1Lagrangian f₁ f₂ f₃ f₄ f` is a null Lagrangian on the nonvanishing-denominator locus
`{z | z.1 ∈ J ∧ f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1 ≠ 0}` (for arbitrary `f`). -/
theorem isNullLagrangianOn_nsNull1Lagrangian {J : Set ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ} (f : ℝ → ℝ)
    (hf₁ : ∀ t ∈ J, DifferentiableAt ℝ f₁ t) (hf₂ : ∀ t ∈ J, DifferentiableAt ℝ f₂ t)
    (hf₃ : ∀ t ∈ J, DifferentiableAt ℝ f₃ t) (hf₄ : ∀ t ∈ J, DifferentiableAt ℝ f₄ t)
    (hf₂₀ : ∀ t ∈ J, f₂ t ≠ 0) :
    IsNullLagrangianOn (nsNull1Lagrangian f₁ f₂ f₃ f₄ f)
      {z | z.1 ∈ J ∧ f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1 ≠ 0} :=
  fun _ t hq ⟨htJ, hden⟩ ↦ eulerLagrangeOp_nsNull1Lagrangian_eq_zero f
    (hf₁ t htJ) (hf₂ t htJ) (hf₃ t htJ) (hf₄ t htJ)
    (hq.differentiableAt two_ne_zero) (hf₂₀ t htJ) hden

/-- Regularity of `nsNullGen f₁ f₂ f₃ f₄` on a planar domain `U` whose second projections lie in
`J` where `f₁, f₂, f₃, f₄` are `C^n` and the denominator does not vanish. -/
theorem contDiffOn_nsNullGen {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} {J : Set ℝ}
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} (hUJ : ∀ p ∈ U, p.2 ∈ J)
    (hf₁ : ContDiffOn ℝ n f₁ J) (hf₂ : ContDiffOn ℝ n f₂ J)
    (hf₃ : ContDiffOn ℝ n f₃ J) (hf₄ : ContDiffOn ℝ n f₄ J)
    (hden : ∀ p ∈ U, f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2 ≠ 0) :
    ContDiffOn ℝ n (nsNullGen f₁ f₂ f₃ f₄) U := by
  have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₁ p.2) U := hf₁.comp contDiffOn_snd hUJ
  have h2 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₂ p.2) U := hf₂.comp contDiffOn_snd hUJ
  have h3 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₃ p.2) U := hf₃.comp contDiffOn_snd hUJ
  have h4 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₄ p.2) U := hf₄.comp contDiffOn_snd hUJ
  have hD : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2) U :=
    ((h2.mul contDiffOn_fst).add (h3.mul contDiffOn_snd)).add h4
  exact h1.div hD hden

/-- Regularity of `nsNull1Q f₁ f₂ f₃ f₄ f` on a planar domain `U` whose second projections lie in
an open set `J` where `f₁, f₂, f₃, f₄` are `C^(n + 1)`, `f₂` never vanishes, `f` is `C^n`, and
the denominator `f₂ t * x + f₃ t * t + f₄ t` never vanishes on `U`. -/
theorem contDiffOn_nsNull1Q {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} {J : Set ℝ} (hJ : IsOpen J)
    {f₁ f₂ f₃ f₄ f : ℝ → ℝ} (hUJ : ∀ p ∈ U, p.2 ∈ J)
    (hf₁ : ContDiffOn ℝ (n + 1) f₁ J) (hf₂ : ContDiffOn ℝ (n + 1) f₂ J)
    (hf₃ : ContDiffOn ℝ (n + 1) f₃ J) (hf₄ : ContDiffOn ℝ (n + 1) f₄ J)
    (hf : ContDiffOn ℝ n f J) (hf₂₀ : ∀ t ∈ J, f₂ t ≠ 0)
    (hden : ∀ p ∈ U, f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2 ≠ 0) :
    ContDiffOn ℝ n (nsNull1Q f₁ f₂ f₃ f₄ f) U := by
  have hle : n ≤ n + 1 := le_self_add
  have hf1_n : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₁ p.2) U :=
    (hf₁.of_le hle).comp contDiffOn_snd hUJ
  have hf2_n : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₂ p.2) U :=
    (hf₂.of_le hle).comp contDiffOn_snd hUJ
  have hf3_n : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₃ p.2) U :=
    (hf₃.of_le hle).comp contDiffOn_snd hUJ
  have hf4_n : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₄ p.2) U :=
    (hf₄.of_le hle).comp contDiffOn_snd hUJ
  have hd1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv f₁ p.2) U :=
    (hf₁.deriv_of_isOpen hJ le_rfl).comp contDiffOn_snd hUJ
  have hd2 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv f₂ p.2) U :=
    (hf₂.deriv_of_isOpen hJ le_rfl).comp contDiffOn_snd hUJ
  have hd3 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv f₃ p.2) U :=
    (hf₃.deriv_of_isOpen hJ le_rfl).comp contDiffOn_snd hUJ
  have hd4 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv f₄ p.2) U :=
    (hf₄.deriv_of_isOpen hJ le_rfl).comp contDiffOn_snd hUJ
  have hH2 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ nsNullH₂ f₁ f₂ p.2) U :=
    (hd1.mul hf2_n).sub (hf1_n.mul hd2)
  have hH3 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ nsNullH₃ f₁ f₃ p.2) U :=
    (hd1.mul hf3_n).sub (hf1_n.mul hd3)
  have hH4 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ nsNullH₄ f₁ f₃ f₄ p.2) U :=
    ((hd1.mul hf4_n).sub (hf1_n.mul hd4)).sub (hf1_n.mul hf3_n)
  have hD : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2) U :=
    ((hf2_n.mul contDiffOn_fst).add (hf3_n.mul contDiffOn_snd)).add hf4_n
  have hlog : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦
      Real.log |f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2|) U := by
    have heq : (fun p : ℝ × ℝ ↦ Real.log |f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2|) =
        fun p : ℝ × ℝ ↦ Real.log (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2) := by
      ext p; exact Real.log_abs _
    rw [heq]
    exact hD.log hden
  have hnum_rat : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₃ p.2 * p.2 + f₄ p.2) U :=
    (hf3_n.mul contDiffOn_snd).add hf4_n
  have hf2_sq : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f₂ p.2 ^ 2) U := hf2_n.pow 2
  have hf2_sq_ne : ∀ p ∈ U, f₂ p.2 ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hf₂₀ p.2 (hUJ p hp))
  have hterm1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦
      nsNullH₂ f₁ f₂ p.2 / f₂ p.2 ^ 2 *
        (Real.log |f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2| +
          (f₃ p.2 * p.2 + f₄ p.2) / (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2))) U :=
    (hH2.div hf2_sq hf2_sq_ne).mul (hlog.add (hnum_rat.div hD hden))
  have hterm2 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦
      (nsNullH₃ f₁ f₃ p.2 * p.2 + nsNullH₄ f₁ f₃ f₄ p.2) /
        (f₂ p.2 * (f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2))) U :=
    ((hH3.mul contDiffOn_snd).add hH4).div (hf2_n.mul hD)
      fun p hp ↦ mul_ne_zero (hf₂₀ p.2 (hUJ p hp)) (hden p hp)
  have hf_n : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f p.2) U := hf.comp contDiffOn_snd hUJ
  exact (hterm1.sub hterm2).add hf_n

/-- **Gauge potential for `nsNull1Lagrangian` on an open convex rectangle**: if `f₁, f₂, f₃, f₄`
are `C²` on `J`, `f` is `C¹` on `J`, `f₂` never vanishes on `J`, and
`f₂ t * x + f₃ t * t + f₄ t ≠ 0` on `I ×ˢ J`, then there exists a `C²` gauge potential `Φ` on
`I ×ˢ J` whose `gaugeLagrangian Φ` coincides with `nsNull1Lagrangian f₁ f₂ f₃ f₄ f` on
`J ×ˢ I ×ˢ univ`. -/
theorem exists_gauge_potential_of_nsNull1Lagrangian {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {f₁ f₂ f₃ f₄ f : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 2 f₁ J) (hf₂ : ContDiffOn ℝ 2 f₂ J) (hf₃ : ContDiffOn ℝ 2 f₃ J)
    (hf₄ : ContDiffOn ℝ 2 f₄ J) (hf : ContDiffOn ℝ 1 f J) (hf₂₀ : ∀ t ∈ J, f₂ t ≠ 0)
    (hden : ∀ t ∈ J, ∀ x ∈ I, f₂ t * x + f₃ t * t + f₄ t ≠ 0) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ (I ×ˢ J) ∧
      ∀ t ∈ J, ∀ x ∈ I, ∀ v : ℝ,
        nsNull1Lagrangian f₁ f₂ f₃ f₄ f (t, x, v) = gaugeLagrangian Φ (t, x, v) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, contDiffOn_const, fun _ _ _ hx ↦ False.elim hx⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, contDiffOn_const, fun _ ht _ _ ↦ False.elim ht⟩
  have hB : ContDiffOn ℝ 1 (nsNullGen f₁ f₂ f₃ f₄) (I ×ˢ J) :=
    contDiffOn_nsNullGen (fun _ hp ↦ hp.2) (hf₁.of_le one_le_two) (hf₂.of_le one_le_two)
      (hf₃.of_le one_le_two) (hf₄.of_le one_le_two) fun p hp ↦ hden p.2 hp.2 p.1 hp.1
  have hQ : ContDiffOn ℝ 1 (nsNull1Q f₁ f₂ f₃ f₄ f) (I ×ˢ J) := by
    have hf1' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f₁ J := by norm_num; exact hf₁
    have hf2' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f₂ J := by norm_num; exact hf₂
    have hf3' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f₃ J := by norm_num; exact hf₃
    have hf4' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f₄ J := by norm_num; exact hf₄
    exact contDiffOn_nsNull1Q hJ (fun _ hp ↦ hp.2) hf1' hf2' hf3' hf4' hf hf₂₀
      fun p hp ↦ hden p.2 hp.2 p.1 hp.1
  have hclosed : ∀ p ∈ I ×ˢ J,
      partialSnd (nsNullGen f₁ f₂ f₃ f₄) p = partialFst (nsNull1Q f₁ f₂ f₃ f₄ f) p := by
    intro p hp
    exact partialFst_nsNull1Q_eq_partialSnd_nsNullGen f
      ((hf₁.contDiffAt (hJ.mem_nhds hp.2)).differentiableAt two_ne_zero)
      ((hf₂.contDiffAt (hJ.mem_nhds hp.2)).differentiableAt two_ne_zero)
      ((hf₃.contDiffAt (hJ.mem_nhds hp.2)).differentiableAt two_ne_zero)
      ((hf₄.contDiffAt (hJ.mem_nhds hp.2)).differentiableAt two_ne_zero)
      ⟨hf₂₀ p.2 hp.2, hden p.2 hp.2 p.1 hp.1⟩
  obtain ⟨Φ, hΦ_cd, _, hΦ_fst, hΦ_snd⟩ :=
    exists_potential_of_closed_rect (n := (1 : ℕ∞)) le_rfl hI hIc hJ hJc hx₀ ht₀ (c₀ := 0)
      hB hQ hclosed
  refine ⟨Φ, (by norm_num : ((1 + 1 : ℕ∞) : WithTop ℕ∞) = 2) ▸ hΦ_cd, fun t ht x hx v ↦ ?_⟩
  rw [nsNull1Lagrangian_def, affineVelLagrangian_apply, gaugeLagrangian_apply,
    hΦ_fst (x, t) ⟨hx, ht⟩, hΦ_snd (x, t) ⟨hx, ht⟩]

end NonstandardCalculus

/-! ### 3. First Harmonic `nsNull1Harmonic1Lagrangian` and Nullity -/

section NonstandardHarmonic

/-- On `{z | f₂ z.1 ≠ 0 ∧ f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1 ≠ 0}`,
`nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f` agrees pointwise with
`harmonicAffineLagrangian 1 (nsNullGen f₁ f₂ f₃ f₄) (nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0)) f`. -/
theorem nsNull1Harmonic1Lagrangian_eq_harmonicAffineLagrangian
    (f₁ f₂ f₃ f₄ f : ℝ → ℝ) {z : ℝ × ℝ × ℝ} (hf₂₀ : f₂ z.1 ≠ 0)
    (hden : f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1 ≠ 0) :
    nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f z =
      harmonicAffineLagrangian 1 (nsNullGen f₁ f₂ f₃ f₄)
        (nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0)) f z := by
  rcases z with ⟨t, x, v⟩
  rw [nsNull1Harmonic1Lagrangian_apply, harmonicAffineLagrangian_apply, harmonicOp_one,
    harmonicOp_one, partialFst_nsNullGen hden, partialFst_nsNull1Q hf₂₀ hden, nsNullGen_apply,
    nsNull1Q_apply]
  ring

/-- Vanishing of `eulerLagrangeOp` on `nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f` along any
differentiable curve `q` at `t` where `f₁, f₂, f₃, f₄` are differentiable, `f₂ t ≠ 0`, and
`f₂ t * q t + f₃ t * t + f₄ t ≠ 0` (for arbitrary `f : ℝ → ℝ`). -/
theorem eulerLagrangeOp_nsNull1Harmonic1Lagrangian_eq_zero {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (f : ℝ → ℝ) {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t)
    (hf₂ : DifferentiableAt ℝ f₂ t) (hf₃ : DifferentiableAt ℝ f₃ t)
    (hf₄ : DifferentiableAt ℝ f₄ t) (hq : DifferentiableAt ℝ q t)
    (hf₂₀ : f₂ t ≠ 0) (hden : f₂ t * q t + f₃ t * t + f₄ t ≠ 0) :
    eulerLagrangeOp (nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f) q t = 0 := by
  let L := nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f
  have hmom : ∀ s x v, lagMom L s x v =
      f₁ s / (f₂ s * x + f₃ s * s + f₄ s) -
        f₁ s * f₂ s / (f₂ s * x + f₃ s * s + f₄ s) ^ 2 := fun s x v ↦ by
    rw [lagMom_def]
    have hd := ((hasDerivAt_id v).const_mul
      (f₁ s / (f₂ s * x + f₃ s * s + f₄ s) -
        f₁ s * f₂ s / (f₂ s * x + f₃ s * s + f₄ s) ^ 2)).add_const
      (nsNullH₂ f₁ f₂ s / f₂ s ^ 2 *
          (Real.log |f₂ s * x + f₃ s * s + f₄ s| +
            (f₃ s * s + f₄ s) / (f₂ s * x + f₃ s * s + f₄ s)) -
        (nsNullH₃ f₁ f₃ s * s + nsNullH₄ f₁ f₃ f₄ s) /
          (f₂ s * (f₂ s * x + f₃ s * s + f₄ s)) +
        (nsNullH₂ f₁ f₂ s * x + nsNullH₃ f₁ f₃ s * s + nsNullH₄ f₁ f₃ f₄ s) /
          (f₂ s * x + f₃ s * s + f₄ s) ^ 2 +
        f s)
    simp [L, nsNull1Harmonic1Lagrangian_apply]
  let D : ℝ → ℝ := fun s ↦ f₂ s * q s + f₃ s * s + f₄ s
  let D' : ℝ := (deriv f₂ t * q t + f₂ t * deriv q t) +
    (deriv f₃ t * t + f₃ t * 1) + deriv f₄ t
  have hD : HasDerivAt D D' t :=
    ((hf₂.hasDerivAt.fun_mul hq.hasDerivAt).fun_add
      (hf₃.hasDerivAt.fun_mul (hasDerivAt_id t))).fun_add hf₄.hasDerivAt
  have hB1 : HasDerivAt (fun s ↦ f₁ s / D s)
      ((deriv f₁ t * D t - f₁ t * D') / D t ^ 2) t :=
    hf₁.hasDerivAt.fun_div hD hden
  have hB2 : HasDerivAt (fun s ↦ f₁ s * f₂ s / D s ^ 2)
      (((deriv f₁ t * f₂ t + f₁ t * deriv f₂ t) * D t ^ 2 -
          f₁ t * f₂ t * (2 * D t ^ 1 * D')) / (D t ^ 2) ^ 2) t := by
    have hnum := hf₁.hasDerivAt.fun_mul hf₂.hasDerivAt
    have hpow := hD.fun_pow 2
    simpa using hnum.fun_div hpow (pow_ne_zero 2 hden)
  have hm : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s))
      ((deriv f₁ t * D t - f₁ t * D') / D t ^ 2 -
        ((deriv f₁ t * f₂ t + f₁ t * deriv f₂ t) * D t ^ 2 -
          f₁ t * f₂ t * (2 * D t ^ 1 * D')) / (D t ^ 2) ^ 2) t := by
    refine (hB1.fun_sub hB2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [D]
    exact hmom s (q s) (deriv q s)
  have hpos : HasDerivAt (fun y ↦ L (t, y, deriv q t))
      ((-(f₁ t * f₂ t) / D t ^ 2 +
          (2 * (f₁ t * f₂ t) * f₂ t) / D t ^ 3) * deriv q t +
        (nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) / D t ^ 2 +
        (nsNullH₂ f₁ f₂ t * D t ^ 2 -
          (nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) *
            (2 * D t ^ 1 * f₂ t)) / (D t ^ 2) ^ 2) (q t) := by
    let Dy : ℝ → ℝ := fun y ↦ f₂ t * y + f₃ t * t + f₄ t
    have hDy : HasDerivAt Dy (f₂ t) (q t) := by
      simpa [Dy] using (((hasDerivAt_id (q t)).const_mul (f₂ t)).add_const (f₃ t * t)).add_const
        (f₄ t)
    have h1 : HasDerivAt (fun y ↦ (f₁ t / Dy y - f₁ t * f₂ t / Dy y ^ 2) * deriv q t)
        ((-(f₁ t * f₂ t) / D t ^ 2 + (2 * (f₁ t * f₂ t) * f₂ t) / D t ^ 3) * deriv q t)
        (q t) := by
      have ha := (hasDerivAt_const (q t) (f₁ t)).fun_div hDy hden
      have hb := (hasDerivAt_const (q t) (f₁ t * f₂ t)).fun_div (hDy.fun_pow 2)
        (pow_ne_zero 2 hden)
      refine ((ha.fun_sub hb).mul_const (deriv q t)).congr_deriv ?_
      refine congrArg (· * deriv q t) ?_
      dsimp only [D, Dy]
      norm_num
      field_simp [hden]
      ring
    have h2 : HasDerivAt (fun y ↦ nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0) (y, t))
        ((nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          D t ^ 2) (q t) :=
      hasDerivAt_nsNull1Q_fst f₁ f₂ f₃ f₄ (fun _ ↦ 0) hf₂₀ hden
    have h3 : HasDerivAt
        (fun y ↦ (nsNullH₂ f₁ f₂ t * y + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) /
          Dy y ^ 2 + f t)
        ((nsNullH₂ f₁ f₂ t * D t ^ 2 -
          (nsNullH₂ f₁ f₂ t * q t + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t) *
            (2 * D t ^ 1 * f₂ t)) / (D t ^ 2) ^ 2) (q t) := by
      have hnum : HasDerivAt
          (fun y ↦ nsNullH₂ f₁ f₂ t * y + nsNullH₃ f₁ f₃ t * t + nsNullH₄ f₁ f₃ f₄ t)
          (nsNullH₂ f₁ f₂ t) (q t) := by
        simpa using (((hasDerivAt_id (q t)).const_mul (nsNullH₂ f₁ f₂ t)).add_const
          (nsNullH₃ f₁ f₃ t * t)).add_const (nsNullH₄ f₁ f₃ f₄ t)
      have hdiv := hnum.fun_div (hDy.fun_pow 2) (pow_ne_zero 2 hden)
      simpa [D, Dy] using hdiv.add_const (f t)
    have hsum := (h1.fun_add h2).fun_add h3
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [L, nsNull1Harmonic1Lagrangian_apply, nsNull1Q_apply, add_zero, Dy]
    ring
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, lagPosDeriv_def, hpos.deriv]
  dsimp only [D, D']
  simp only [nsNullH₂_apply, nsNullH₃_apply, nsNullH₄_apply]
  field_simp [hden]
  ring

/-- On any time set `J` where `f₁, f₂, f₃, f₄` are differentiable and `f₂` never vanishes,
`nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f` is a null Lagrangian on
`{z | z.1 ∈ J ∧ f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1 ≠ 0}` (for arbitrary `f`). -/
theorem isNullLagrangianOn_nsNull1Harmonic1Lagrangian {J : Set ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (f : ℝ → ℝ) (hf₁ : ∀ t ∈ J, DifferentiableAt ℝ f₁ t)
    (hf₂ : ∀ t ∈ J, DifferentiableAt ℝ f₂ t) (hf₃ : ∀ t ∈ J, DifferentiableAt ℝ f₃ t)
    (hf₄ : ∀ t ∈ J, DifferentiableAt ℝ f₄ t) (hf₂₀ : ∀ t ∈ J, f₂ t ≠ 0) :
    IsNullLagrangianOn (nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f)
      {z | z.1 ∈ J ∧ f₂ z.1 * z.2.1 + f₃ z.1 * z.1 + f₄ z.1 ≠ 0} :=
  fun _ t hq ⟨htJ, hden⟩ ↦ eulerLagrangeOp_nsNull1Harmonic1Lagrangian_eq_zero f
    (hf₁ t htJ) (hf₂ t htJ) (hf₃ t htJ) (hf₄ t htJ)
    (hq.differentiableAt two_ne_zero) (hf₂₀ t htJ) hden

/-- Smooth (`ContDiffOn ℝ 3`) bridge proving nullity of `nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f`
on `{z | (z.2.1, z.1) ∈ U}` directly from `isNullLagrangianOn_harmonicAffineLagrangian`. -/
theorem isNullLagrangianOn_nsNull1Harmonic1Lagrangian_of_contDiffOn {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J) {f₁ f₂ f₃ f₄ : ℝ → ℝ} (f : ℝ → ℝ)
    (hUJ : ∀ p ∈ U, p.2 ∈ J) (hf₁ : ContDiffOn ℝ 3 f₁ J) (hf₂ : ContDiffOn ℝ 3 f₂ J)
    (hf₃ : ContDiffOn ℝ 3 f₃ J) (hf₄ : ContDiffOn ℝ 3 f₄ J) (hf₂₀ : ∀ t ∈ J, f₂ t ≠ 0)
    (hden : ∀ p ∈ U, f₂ p.2 * p.1 + f₃ p.2 * p.2 + f₄ p.2 ≠ 0) :
    IsNullLagrangianOn (nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f)
      {z | (z.2.1, z.1) ∈ U} := by
  have h23 : ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by norm_num
  have h3_cast : ((1 + 1 : ℕ) : WithTop ℕ∞) + 1 = 3 := by norm_num
  have hB : ContDiffOn ℝ (1 + 1 : ℕ) (nsNullGen f₁ f₂ f₃ f₄) U :=
    contDiffOn_nsNullGen hUJ (hf₁.of_le h23) (hf₂.of_le h23) (hf₃.of_le h23)
      (hf₄.of_le h23) hden
  have hQ : ContDiffOn ℝ (1 + 1 : ℕ) (nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0)) U :=
    contDiffOn_nsNull1Q hJ hUJ (h3_cast ▸ hf₁) (h3_cast ▸ hf₂) (h3_cast ▸ hf₃)
      (h3_cast ▸ hf₄) contDiffOn_const hf₂₀ hden
  have hbc : ∀ p ∈ U, partialSnd (nsNullGen f₁ f₂ f₃ f₄) p =
      partialFst (nsNull1Q f₁ f₂ f₃ f₄ (fun _ ↦ 0)) p := by
    intro p hp
    exact partialFst_nsNull1Q_eq_partialSnd_nsNullGen (fun _ ↦ 0)
      ((hf₁.contDiffAt (hJ.mem_nhds (hUJ p hp))).differentiableAt (by norm_num))
      ((hf₂.contDiffAt (hJ.mem_nhds (hUJ p hp))).differentiableAt (by norm_num))
      ((hf₃.contDiffAt (hJ.mem_nhds (hUJ p hp))).differentiableAt (by norm_num))
      ((hf₄.contDiffAt (hJ.mem_nhds (hUJ p hp))).differentiableAt (by norm_num))
      ⟨hf₂₀ p.2 (hUJ p hp), hden p hp⟩
  have hnull := isNullLagrangianOn_harmonicAffineLagrangian hU f hB hQ hbc
  have hΩ : IsOpen {z : ℝ × ℝ × ℝ | (z.2.1, z.1) ∈ U} :=
    ((continuous_fst.comp continuous_snd).prodMk continuous_fst).isOpen_preimage U hU
  refine (isNullLagrangianOn_congrOn hΩ ?_).mpr hnull
  intro z hz
  exact nsNull1Harmonic1Lagrangian_eq_harmonicAffineLagrangian f₁ f₂ f₃ f₄ f
    (hf₂₀ z.1 (hUJ (z.2.1, z.1) hz)) (hden (z.2.1, z.1) hz)

end NonstandardHarmonic

/-! ### 4. Printed Counterexamples and Non-Vacuity Witnesses -/

section PrintedCounterexamplesAndWitnesses

/-- Counterexample isolating the `f₃(t) x` denominator discrepancy in `printedNsNull1Lagrangian`:
with `C^∞` inputs `f₁ = id`, `f₂ = 1`, `f₃ = 0`, `f₄ = 1`, `f = 0`, and `q = 1` at `t = 0`,
all denominators are nonzero (`f₂ 0 = 1`, `f₂ 0 * 1 + f₃ 0 * 0 + f₄ 0 = 2`,
`f₃ 0 * 1 + f₃ 0 * 0 + f₄ 0 = 1`), yet `eulerLagrangeOp` evaluates to `-1 / 4 ≠ 0`. -/
theorem printedNsNull1Lagrangian_not_null_denom_witness :
    let f₁ : ℝ → ℝ := id
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    let f₃ : ℝ → ℝ := fun _ ↦ 0
    let f₄ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1
    (f₂ 0 ≠ 0 ∧ f₂ 0 * q 0 + f₃ 0 * 0 + f₄ 0 ≠ 0 ∧ f₃ 0 * q 0 + f₃ 0 * 0 + f₄ 0 ≠ 0) ∧
      eulerLagrangeOp (printedNsNull1Lagrangian f₁ f₂ f₃ f₄ f) q 0 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hL : printedNsNull1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) =
      fun z : ℝ × ℝ × ℝ ↦
        z.1 * z.2.2 / (z.2.1 + 1) + (Real.log (z.2.1 + 1) + 1) - 1 / (z.2.1 + 1) := by
    ext ⟨s, x, v⟩
    simp [printedNsNull1Lagrangian_apply, Real.log_abs]
  have hm : HasDerivAt
      (fun s ↦ lagMom
        (printedNsNull1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))
        s ((fun _ : ℝ ↦ (1 : ℝ)) s) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s))
      (1 / 2) 0 := by
    have heq : (fun s ↦ lagMom
        (printedNsNull1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))
        s 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) = fun s ↦ s / 2 := by
      ext s
      rw [lagMom_def, hL]
      have hd : HasDerivAt (fun w ↦ s * w / (1 + 1) + (Real.log (1 + 1) + 1) - 1 / (1 + 1))
          (s / 2) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s) := by
        have hw : HasDerivAt (fun w ↦ s * w / (1 + 1)) (s / 2) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s) := by
          simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
            ((hasDerivAt_id (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)).const_mul s).div_const 2
        exact (hw.add_const (Real.log (1 + 1) + 1)).sub_const (1 / (1 + 1))
      exact hd.deriv
    rw [heq]
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  have hp : lagPosDeriv
      (printedNsNull1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))
      0 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) 0) = 3 / 4 := by
    rw [lagPosDeriv_def, hL]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + 1) + 1) (1 / 2) 1 := by
      have hl := ((hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)).log (by norm_num)
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hl.add_const (1 : ℝ)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 / (y + 1)) (-1 / 4) 1 := by
      have hd := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div
        ((hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)) (by norm_num)
      exact hd.congr_deriv (by norm_num)
    have hd : HasDerivAt
        (fun y : ℝ ↦ 0 * 0 / (y + 1) + (Real.log (y + 1) + 1) - 1 / (y + 1)) (3 / 4) 1 := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (0 : ℝ) * 0 / (y + 1)) 0 1 := by
        simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
      exact ((h0.fun_add hd1).fun_sub hd2).congr_deriv (by norm_num)
    simpa using hd.deriv
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp]
  norm_num

/-- Counterexample isolating the misplaced `- f₁(t) f₃(t)` term in `printedNsNullH₃` of
`printedNsNull1Lagrangian`: with `C^∞` constants `f₁ = 1`, `f₂ = 1`, `f₃ = 1`, `f₄ = 0`,
`f = 0`, and `q = 1` at `t = 2`, both denominators equal `3 ≠ 0`, `f₂ 2 = 1 ≠ 0`, yet
`eulerLagrangeOp` evaluates to `1 / 9 ≠ 0`. -/
theorem printedNsNull1Lagrangian_not_null_h3_witness :
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    let f₃ : ℝ → ℝ := fun _ ↦ 1
    let f₄ : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1
    (f₂ 2 ≠ 0 ∧ f₂ 2 * q 2 + f₃ 2 * 2 + f₄ 2 ≠ 0 ∧ f₃ 2 * q 2 + f₃ 2 * 2 + f₄ 2 ≠ 0) ∧
      eulerLagrangeOp (printedNsNull1Lagrangian f₁ f₂ f₃ f₄ f) q 2 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hL : printedNsNull1Lagrangian
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) =
      fun z : ℝ × ℝ × ℝ ↦ z.2.2 / (z.2.1 + z.1) + z.1 / (z.2.1 + z.1) := by
    ext ⟨s, x, v⟩
    simp [printedNsNull1Lagrangian_apply]
    ring
  have hm : HasDerivAt
      (fun s ↦ lagMom
        (printedNsNull1Lagrangian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0))
        s ((fun _ : ℝ ↦ (1 : ℝ)) s) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s))
      (-1 / 9) 2 := by
    have heq : (fun s ↦ lagMom
        (printedNsNull1Lagrangian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0))
        s 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) = fun s ↦ 1 / (1 + s) := by
      ext s
      rw [lagMom_def, hL]
      have hd : HasDerivAt (fun w ↦ w / (1 + s) + s / (1 + s)) (1 / (1 + s))
          (deriv (fun _ : ℝ ↦ (1 : ℝ)) s) := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)).div_const (1 + s)).add_const
            (s / (1 + s))
      exact hd.deriv
    rw [heq]
    have hd := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_div
      ((hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (2 : ℝ))) (by norm_num)
    exact hd.congr_deriv (by norm_num)
  have hp : lagPosDeriv
      (printedNsNull1Lagrangian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0))
      2 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) 2) = -2 / 9 := by
    rw [lagPosDeriv_def, hL]
    have hd := (hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_div
      ((hasDerivAt_id (1 : ℝ)).add_const (2 : ℝ)) (by norm_num)
    simpa using hd.deriv.trans (by norm_num)
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp]
  norm_num

/-- Counterexample isolating the `f₃(t) x` denominator discrepancy in
`printedNsNull1Harmonic1Lagrangian`: with `C^∞` inputs `f₁ = id`, `f₂ = 1`, `f₃ = 0`, `f₄ = 1`,
`f = 0`, and `q = 1` at `t = 0`, all denominators are nonzero (`1, 2, 1`), yet `eulerLagrangeOp`
evaluates to `-1 / 4 ≠ 0`. -/
theorem printedNsNull1Harmonic1Lagrangian_not_null_denom_witness :
    let f₁ : ℝ → ℝ := id
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    let f₃ : ℝ → ℝ := fun _ ↦ 0
    let f₄ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1
    (f₂ 0 ≠ 0 ∧ f₂ 0 * q 0 + f₃ 0 * 0 + f₄ 0 ≠ 0 ∧ f₃ 0 * q 0 + f₃ 0 * 0 + f₄ 0 ≠ 0) ∧
      eulerLagrangeOp (printedNsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f) q 0 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hL : printedNsNull1Harmonic1Lagrangian
      id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) =
      fun z : ℝ × ℝ × ℝ ↦
        (z.1 / (z.2.1 + 1) - z.1 / (z.2.1 + 1) ^ 2) * z.2.2 +
          (Real.log (z.2.1 + 1) + 1) - 1 / (z.2.1 + 1) + (z.2.1 + 1) / (z.2.1 + 1) ^ 2 := by
    ext ⟨s, x, v⟩
    simp [printedNsNull1Harmonic1Lagrangian_apply, Real.log_abs]
  have hm : HasDerivAt
      (fun s ↦ lagMom
        (printedNsNull1Harmonic1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))
        s ((fun _ : ℝ ↦ (1 : ℝ)) s) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s))
      (1 / 4) 0 := by
    have heq : (fun s ↦ lagMom
        (printedNsNull1Harmonic1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))
        s 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) = fun s ↦ s / 4 := by
      ext s
      rw [lagMom_def, hL]
      have hw : HasDerivAt (fun w ↦ (s / (1 + 1) - s / (1 + 1) ^ 2) * w) (s / 4)
          (deriv (fun _ : ℝ ↦ (1 : ℝ)) s) :=
        ((hasDerivAt_id (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)).const_mul
          (s / (1 + 1) - s / (1 + 1) ^ 2)).congr_deriv (by ring)
      have hd := ((hw.add_const (Real.log (1 + 1) + 1)).sub_const (1 / (1 + 1))).add_const
        ((1 + 1) / (1 + 1) ^ 2)
      exact hd.deriv
    rw [heq]
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 4
  have hp : lagPosDeriv
      (printedNsNull1Harmonic1Lagrangian id (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))
      0 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) 0) = 1 / 2 := by
    rw [lagPosDeriv_def, hL]
    have hev : (fun y : ℝ ↦ (0 / (y + 1) - 0 / (y + 1) ^ 2) * deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 +
        (Real.log (y + 1) + 1) - 1 / (y + 1) + (y + 1) / (y + 1) ^ 2) =ᶠ[𝓝 (1 : ℝ)]
        fun y : ℝ ↦ Real.log (y + 1) + 1 := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
      have hy1 : y + 1 ≠ 0 := by linarith
      field_simp [hy1]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log (y + 1) + 1) (1 / 2) 1 := by
      have hl := ((hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)).log (by norm_num)
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hl.add_const (1 : ℝ)
    exact hev.deriv_eq.trans hd.deriv
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp]
  norm_num

/-- Counterexample isolating the misplaced `- f₁(t) f₃(t)` term in `printedNsNullH₃` of
`printedNsNull1Harmonic1Lagrangian`: with `C^∞` constants `f₁ = 1`, `f₂ = 1`, `f₃ = 1`,
`f₄ = 0`, `f = 0`, and `q = 1` at `t = 2`, both denominators equal `3 ≠ 0`, `f₂ 2 = 1 ≠ 0`, yet
`eulerLagrangeOp` evaluates to `1 / 27 ≠ 0`. -/
theorem printedNsNull1Harmonic1Lagrangian_not_null_h3_witness :
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    let f₃ : ℝ → ℝ := fun _ ↦ 1
    let f₄ : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1
    (f₂ 2 ≠ 0 ∧ f₂ 2 * q 2 + f₃ 2 * 2 + f₄ 2 ≠ 0 ∧ f₃ 2 * q 2 + f₃ 2 * 2 + f₄ 2 ≠ 0) ∧
      eulerLagrangeOp (printedNsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f) q 2 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hL : printedNsNull1Harmonic1Lagrangian
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) =
      fun z : ℝ × ℝ × ℝ ↦
        (1 / (z.2.1 + z.1) - 1 / (z.2.1 + z.1) ^ 2) * z.2.2 +
          z.1 / (z.2.1 + z.1) - z.1 / (z.2.1 + z.1) ^ 2 := by
    ext ⟨s, x, v⟩
    simp [printedNsNull1Harmonic1Lagrangian_apply]
    ring
  have hm : HasDerivAt
      (fun s ↦ lagMom
        (printedNsNull1Harmonic1Lagrangian
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0))
        s ((fun _ : ℝ ↦ (1 : ℝ)) s) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s))
      (-1 / 27) 2 := by
    have heq : (fun s ↦ lagMom
        (printedNsNull1Harmonic1Lagrangian
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0))
        s 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) =
        fun s ↦ 1 / (1 + s) - 1 / (1 + s) ^ 2 := by
      ext s
      rw [lagMom_def, hL]
      have hw : HasDerivAt (fun w ↦ (1 / (1 + s) - 1 / (1 + s) ^ 2) * w)
          (1 / (1 + s) - 1 / (1 + s) ^ 2) (deriv (fun _ : ℝ ↦ (1 : ℝ)) s) :=
        ((hasDerivAt_id (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)).const_mul
          (1 / (1 + s) - 1 / (1 + s) ^ 2)).congr_deriv (by ring)
      exact ((hw.add_const (s / (1 + s))).sub_const (s / (1 + s) ^ 2)).deriv
    rw [heq]
    have h1 := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_div
      ((hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (2 : ℝ))) (by norm_num)
    have h2 := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_div
      (((hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (2 : ℝ))).fun_pow 2)
      (by norm_num)
    exact (h1.fun_sub h2).congr_deriv (by norm_num)
  have hp : lagPosDeriv
      (printedNsNull1Harmonic1Lagrangian
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0))
      2 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) 2) = -2 / 27 := by
    rw [lagPosDeriv_def, hL]
    have h1 := (hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_div
      ((hasDerivAt_id (1 : ℝ)).add_const (2 : ℝ)) (by norm_num)
    have h2 := (hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_div
      (((hasDerivAt_id (1 : ℝ)).add_const (2 : ℝ)).fun_pow 2) (by norm_num)
    have h0 : HasDerivAt
        (fun y : ℝ ↦ (1 / (y + 2) - 1 / (y + 2) ^ 2) * deriv (fun _ : ℝ ↦ (1 : ℝ)) 2) 0 1 := by
      simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
    have hd : HasDerivAt
        (fun y : ℝ ↦ (1 / (y + 2) - 1 / (y + 2) ^ 2) * deriv (fun _ : ℝ ↦ (1 : ℝ)) 2 +
          2 / (y + 2) - 2 / (y + 2) ^ 2) (-2 / 27) 1 :=
      ((h0.fun_add h1).fun_sub h2).congr_deriv (by norm_num)
    exact hd.deriv
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp]
  norm_num

/-- Non-vacuity witness for the repaired `nsNull1Lagrangian`: for `f₁ = Real.exp`,
`f₂ = f₃ = f₄ = 1`, `f = 0`, and `q = 1` on `t > 0` (`Ioi 0`, where `x + t + 1 > 0`), the
Lagrangian is strictly positive (hence nonzero) at `(1, q 1, deriv q 1)` while `eulerLagrangeOp`
vanishes for every `t > 0`. -/
theorem nsNull1Lagrangian_witness :
    let f₁ : ℝ → ℝ := Real.exp
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    let f₃ : ℝ → ℝ := fun _ ↦ 1
    let f₄ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1
    nsNull1Lagrangian f₁ f₂ f₃ f₄ f (1, q 1, deriv q 1) ≠ 0 ∧
      ∀ t ∈ Ioi (0 : ℝ), eulerLagrangeOp (nsNull1Lagrangian f₁ f₂ f₃ f₄ f) q t = 0 := by
  dsimp only
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hpos : 0 < Real.exp 1 * (Real.log 3 + 1 / 3) :=
      mul_pos (Real.exp_pos 1) (add_pos (Real.log_pos (by norm_num)) (by norm_num))
    simp only [nsNull1Lagrangian_apply, nsNullH₂_apply, nsNullH₃_apply, nsNullH₄_apply,
      Real.deriv_exp, deriv_const', Real.log_abs]
    have hval : Real.exp 1 / (1 * 1 + 1 * 1 + 1) * 0 +
        ((Real.exp 1 * 1 - Real.exp 1 * 0) / 1 ^ 2 *
            (Real.log (1 * 1 + 1 * 1 + 1) + (1 * 1 + 1) / (1 * 1 + 1 * 1 + 1)) -
          ((Real.exp 1 * 1 - Real.exp 1 * 0) * 1 +
            (Real.exp 1 * 1 - Real.exp 1 * 0 - Real.exp 1 * 1)) /
            (1 * (1 * 1 + 1 * 1 + 1)) +
          0) = Real.exp 1 * (Real.log 3 + 1 / 3) := by
      norm_num
      ring
    rw [hval]
    exact hpos.ne'
  · have hden : (1 : ℝ) * 1 + 1 * t + 1 ≠ 0 := by
      have ht0 : 0 < t := ht
      linarith
    exact isNullLagrangianOn_nsNull1Lagrangian (J := Ioi (0 : ℝ)) (fun _ ↦ 0)
      (fun s _ ↦ Real.differentiableAt_exp) (fun _ _ ↦ differentiableAt_const 1)
      (fun _ _ ↦ differentiableAt_const 1) (fun _ _ ↦ differentiableAt_const 1)
      (fun _ _ ↦ one_ne_zero) (fun _ ↦ 1) t contDiffAt_const ⟨ht, hden⟩

/-- Non-vacuity witness for the repaired `nsNull1Harmonic1Lagrangian`: for `f₁ = Real.exp`,
`f₂ = f₃ = f₄ = 1`, `f = 0`, and `q = 1` on `t > 0`, the first harmonic is strictly positive
(hence nonzero) at `(1, q 1, deriv q 1)` while `eulerLagrangeOp` vanishes for every `t > 0`. -/
theorem nsNull1Harmonic1Lagrangian_witness :
    let f₁ : ℝ → ℝ := Real.exp
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    let f₃ : ℝ → ℝ := fun _ ↦ 1
    let f₄ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1
    nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f (1, q 1, deriv q 1) ≠ 0 ∧
      ∀ t ∈ Ioi (0 : ℝ), eulerLagrangeOp (nsNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ f) q t = 0 := by
  dsimp only
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hpos : 0 < Real.exp 1 * (Real.log 3 + 5 / 9) :=
      mul_pos (Real.exp_pos 1) (add_pos (Real.log_pos (by norm_num)) (by norm_num))
    simp only [nsNull1Harmonic1Lagrangian_apply, nsNullH₂_apply, nsNullH₃_apply, nsNullH₄_apply,
      Real.deriv_exp, deriv_const', Real.log_abs]
    have hval : (Real.exp 1 / (1 * 1 + 1 * 1 + 1) -
          Real.exp 1 * 1 / (1 * 1 + 1 * 1 + 1) ^ 2) * 0 +
        (Real.exp 1 * 1 - Real.exp 1 * 0) / 1 ^ 2 *
          (Real.log (1 * 1 + 1 * 1 + 1) + (1 * 1 + 1) / (1 * 1 + 1 * 1 + 1)) -
        ((Real.exp 1 * 1 - Real.exp 1 * 0) * 1 +
          (Real.exp 1 * 1 - Real.exp 1 * 0 - Real.exp 1 * 1)) /
          (1 * (1 * 1 + 1 * 1 + 1)) +
        ((Real.exp 1 * 1 - Real.exp 1 * 0) * 1 + (Real.exp 1 * 1 - Real.exp 1 * 0) * 1 +
          (Real.exp 1 * 1 - Real.exp 1 * 0 - Real.exp 1 * 1)) /
          (1 * 1 + 1 * 1 + 1) ^ 2 +
        0 = Real.exp 1 * (Real.log 3 + 5 / 9) := by
      norm_num
      ring
    rw [hval]
    exact hpos.ne'
  · have hden : (1 : ℝ) * 1 + 1 * t + 1 ≠ 0 := by
      have ht0 : 0 < t := ht
      linarith
    exact isNullLagrangianOn_nsNull1Harmonic1Lagrangian (J := Ioi (0 : ℝ)) (fun _ ↦ 0)
      (fun s _ ↦ Real.differentiableAt_exp) (fun _ _ ↦ differentiableAt_const 1)
      (fun _ _ ↦ differentiableAt_const 1) (fun _ _ ↦ differentiableAt_const 1)
      (fun _ _ ↦ one_ne_zero) (fun _ ↦ 1) t contDiffAt_const ⟨ht, hden⟩

end PrintedCounterexamplesAndWitnesses

end Papers.arxiv_2203_04470

end
