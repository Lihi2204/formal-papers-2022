module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.KasnerInvariant.Basic
public import Papers.arxiv_2206_09499.KasnerInvariant.ConformalLaws
public import Papers.arxiv_2206_09499.KasnerInvariant.Witnesses

/-!
# Kasner's Conformal Invariant of Horn Angles

Umbrella module re-exporting Section 3 (, line 224) of Sergiy Koshkin's
*Bisecting horn angles* (`arXiv:2206.09499`) on Kasner's conformal invariant:

1. `Papers.arxiv_2206_09499.KasnerInvariant.Basic`: arclength derivative of planar signed
   curvature (`arclengthDerivCurvature`), Kasner's conformal invariant
   (`kasnerConformalInvariant`), orientation-preserving and orientation-reversing `C²`
   reparametrization invariance, similarity invariance, failure of curvature difference alone
   (`curvature_diff_not_conformal_invariant`), and the complex plane isometry bridge
   (`planeToComplex`).
2. `Papers.arxiv_2206_09499.KasnerInvariant.ConformalLaws`: holomorphic and anti-holomorphic
   curvature and arclength-derivative transformation laws, generalized-circle curvature-difference
   scaling, rectilinear angle preservation (`conformalAt_preserves_angle`), circle inversion
   conformality and orientation reversal (`conformalAt_inversion`), local holomorphic vs.
   anti-holomorphic dichotomy (`analyticAt_or_analyticAt_comp_star_of_conformalAt`), and full
   signed and unsigned `ConformalAt` invariance of `kasnerConformalInvariant`.
3. `Papers.arxiv_2206_09499.KasnerInvariant.Witnesses`: non-degenerate concrete witnesses
   (`kasnerConformalInvariant_nonvacuous_witness`,
   `kasnerConformalInvariant_nonvacuous_shift_witness`, and
   `kasnerConformalInvariant_conformalAt_nonvacuous_witness`).

## Main declarations

- `Papers.arxiv_2206_09499.arclengthDerivCurvature`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant`,
  `Papers.arxiv_2206_09499.curvature_diff_not_conformal_invariant`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_const_add_smul_planarRot`.
- `Papers.arxiv_2206_09499.kasnerConformalInvariant_holomorphic_comp`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_antiholomorphic_comp`,
  `Papers.arxiv_2206_09499.conformalAt_preserves_angle`,
  `Papers.arxiv_2206_09499.conformalAt_inversion`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_conformalAt_of_orientPres`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_conformalAt_of_orientRev`,
  `Papers.arxiv_2206_09499.abs_kasnerConformalInvariant_conformalAt_comp`.
- `Papers.arxiv_2206_09499.kasnerConformalInvariant_nonvacuous_witness`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_nonvacuous_shift_witness`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_conformalAt_nonvacuous_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3 (,
  line 224). All declarations are proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

end Papers.arxiv_2206_09499
