module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import «Papers».arxiv_2201_05553.ArithmeticEll1
public import «Papers».arxiv_2201_05553.Basic
public import «Papers».arxiv_2201_05553.CategoryFlex
public import «Papers».arxiv_2201_05553.Congruences
public import «Papers».arxiv_2201_05553.CoproductsAut
public import «Papers».arxiv_2201_05553.EllipticCurves
public import «Papers».arxiv_2201_05553.EllipticRings
public import «Papers».arxiv_2201_05553.FreeElliptic
public import «Papers».arxiv_2201_05553.Indecomposable
public import «Papers».arxiv_2201_05553.TensorProduct

/-!
# Elliptic Groups and Rings (`arXiv:2201.05553`)

Umbrella module exporting the Lean 4 formalization of Ilia Pirashvili, *Elliptic groups and rings*,
`arXiv:2201.05553` (source dated 2022-01-14), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems. All
declarations reside inside `namespace Papers.«arxiv-2201.05553»`.

## Scope and Repaired Statements

Every section (Sections 2–13) of the compiled source is formalized, with six minor statement or
formula discrepancies documented with concrete counterexamples in
`README.md#formalization-notes`:

1. **Section 6, Lemma `\label{mor1b}` (ii)**: repaired from `_b B` to
   `_{b - 3 f₀} Ann_{3^{k+1}}(B)` (`EllipticGroup.Shift.homShiftOneZModPowEquiv`), with
   counterexample `EllipticGroup.Shift.not_nonempty_equiv_homShiftOneZMod_three_int`.
2. **Section 8.3 (partition of `_0 ℤ`)**: repaired sign `f(x) = 3x + 1` to `f(x) = 1 - 3x`
   (`EllipticGroup.mod3OneEquiv`), with counterexample `EllipticGroup.not_isHom_three_mul_add_one`.
3. **Section 9, Theorem `\label{55}` & Corollary**: explicit `[Nonempty S]` hypothesis excluding
   the empty elliptic group (`EllipticGroup.exists_pi_indecomposable_of_fg`,
   `EllipticGroup.exists_normal_form_of_fg`), with witnesses `EllipticGroup.fg_empty`,
   `EllipticGroup.isEmpty_equiv_empty_pi_of_nonempty`, and `EllipticGroup.empty_not_normal_form`.
4. **Section 10, Proposition 3**: restored omitted `b ∈ B` coordinate and `⊕ B` summand in the
   displayed inclusion `i` and universal map `h` (`EllipticGroup.Shift.coprodZModPowZeroInl`,
   `EllipticGroup.Shift.existsUnique_coprodZModPowZero`), with counterexample
   `EllipticGroup.Shift.coprodZModPowZero_literal_no_factor`.
5. **Section 12, Lemma (ii)**: repaired by omitting the extra `ℤ/3ℤ` summand to obtain
   `_0 A ⊛ _0 B ≃ₑ _0 (A/3A × B/3B × (A ⊗[ℤ] B))` (`EllipticGroup.tensorShiftZeroEquiv`), with
   counterexamples `EllipticGroup.isEmpty_tensor_shiftZero_punit_equiv_zmod3` and
   `EllipticGroup.isEmpty_tensor_shiftZero_punit_equiv_literal`.
6. **Section 13.1 (`Aff_n(ℤ)` & `Ell.Mat_n(ℤ)`)**: repaired affine composition `(v + Aw, AB)` and
   pointwise `⋆` `(u, A) ⋆ (v, B) = (e₁ - u - v, -A - B)` (`EllipticGroup.EllMatrix`,
   `EllipticGroup.ellMatrixEquivEnd`), with `n = 2` counterexamples
   `EllipticGroup.AffMatrix.literalComp_ne_self_one`,
   `EllipticGroup.AffMatrix.literalComp_not_assoc`,
   `EllipticGroup.AffMatrix.literalOp_one_one_not_isEllMatrix`, and
   `EllipticGroup.AffMatrix.literalOp_not_right_distrib`.

## Module Overview

- `Papers.«arxiv-2201.05553».Basic`: Sections 2–4 (elliptic group axioms, quasigroup structure,
  morphisms, associated abelian groups `(S, +_c)`, abelian shifts `_a A`, Theorem `\label{2.3}`,
  affine characterizations `\label{mor_el}`, `\label{homiso}`, `\label{3invertible}`).
- `Papers.«arxiv-2201.05553».EllipticCurves`: Sections 2 & 5 geometric motivation (chord-tangent
  law and projective collinearity on `WeierstrassCurve.Projective.Point`, curves `E₁` and `E₂`
  over `𝔽₇` in Examples `\label{exa}` and `\label{85}`).
- `Papers.«arxiv-2201.05553».CategoryFlex`: Sections 3.1 (limits), 5, and 6 (`EllGrpCat`, flex
  points and torsors `\label{62}`, `AddCommGrpCat ≌ EllFlexGrpCat`, injective flex embedding,
  pointwise `Hom` elliptic group, `\label{mor0b}` and `\label{mor1b}`).
- `Papers.«arxiv-2201.05553».Congruences`: Section 7 (congruences, quotients, congruence closure,
  order isomorphism `Congruence S ≃o AddSubgroup (AssocAdd S o)` in `\label{cong_sub}`).
- `Papers.«arxiv-2201.05553».FreeElliptic`: Sections 3.1 (colimits & adjunction) and 8 (general
  and finitely generated free elliptic groups, `EllipticGroup.FG`, `_0 ℤ` subgroup partitions).
- `Papers.«arxiv-2201.05553».Indecomposable`: Section 9 (`\label{51}`, cyclic classifications,
  indecomposable structure theorem `\label{55}`, non-uniqueness `\label{66}`, normal-form
  corollary, and finitely generated flex embedding).
- `Papers.«arxiv-2201.05553».CoproductsAut`: Sections 10 and 11 (explicit coproduct Propositions
  1–4 in `EllGrpCat`, automorphism exact sequence `0 → Ann₃(A) → AutE(_c A) → Aut(A) → A/3A`,
  semidirect product for `_0 A`, and congruence subgroup of `GL_n(ℤ)` for `_{e₁} ℤ^n`).
- `Papers.«arxiv-2201.05553».EllipticRings`: Section 13 intro & 13.1 (`EllipticRing`,
  `IsCommEllipticRing`, `End(S)`, `Ell₁(R)`, `Ell₀(R)`, initiality of `Ell₁(ℤ)`, and `EllMatrix`).
- `Papers.«arxiv-2201.05553».TensorProduct`: Section 12 & monoid-object bridge (`Bimor`,
  `EllipticTensor` `R ⊛ S`, tensor-hom adjunction and colimit preservation, equivalence with
  `EllipticRing`, `_1 ℤ ⊛ S ≃ₑ S`, and `_0 A ⊛ _0 B`).
- `Papers.«arxiv-2201.05553».ArithmeticEll1`: Section 13.2 (`∘`-divisibility and `∘`-primes in
  `Ell₁(ℤ)`, `\label{le133_20}`, unique factorization `\label{th1_20}`, `\label{2le_18}`, and
  Euclid-style infinitude of primes of the form `6t - 1`).
-/

public section

namespace Papers.arxiv_2201_05553

end Papers.arxiv_2201_05553
