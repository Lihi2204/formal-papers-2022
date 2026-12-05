/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10245.OuterBoundaryBounds
public import Papers.arxiv_2210_10245.OpialMonotonicity
public import Papers.arxiv_2210_10245.UrabeIsochronicity

/-!
# Preliminary Lemmas

Thin umbrella module re-exporting the Section 2 background lemmas from
`main.tex` (`arXiv:2210.10245v2`, lines 191–214) of Jihua Wang,
*"A potential system with infinitely many critical periods"*.

## Main declarations

* `OuterBoundaryBounds` — Outer-boundary semilinear bounds:
  `semilinear_period_liminf_pos_limsup_lt_top`,
  `semilinear_potentialSystemPeriod_bounds`.
* `Papers.arxiv_2210_10245.OpialMonotonicity` — Opial's monotonicity theorem via Abel
  inversion: `turningPoint_sq_div_eq_abel_integral`,
  `opial_monotone_potential_div_sq`.
* `Papers.arxiv_2210_10245.UrabeIsochronicity` — Urabe's isochronicity theorem for odd
  restoring forces: `urabe_linear_of_isochronous_odd`,
  `urabe_linear_of_isochronous_odd_nhd`, `urabe_linear_of_isochronous_odd_global`,
  `urabe_harmonicOscillator_witness`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{LEMOB}` (lines 191–200): outer-boundary semilinear period bounds.
  - `\label{URABE}` (lines 203–207): Urabe's isochronicity theorem for odd restoring forces.
  - `\label{OLEMA}` (lines 210–214): Opial's monotonicity theorem.

All re-exported results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
