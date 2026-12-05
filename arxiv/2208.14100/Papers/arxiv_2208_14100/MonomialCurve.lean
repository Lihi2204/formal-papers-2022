module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.AlmostGorensteinCurve
public import PaperLib.AlgebraicGeometry.Singularity.MonomialCurveType
public import Papers.arxiv_2208_14100.AlmostSymmetricType
public import Papers.arxiv_2208_14100.Examples
public import Papers.arxiv_2208_14100.LargeTypeFamily

import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import Mathlib.Data.Rat.Init

/-!
# Boundedness of the Cohen–Macaulay Type of Almost Gorenstein Monomial Curves in $\mathbb{A}^5$

This module assembles the scheme-level and semigroup-level main theorems and corollaries from
Alessio Moscariello, *"On the boundedness of the type of an almost Gorenstein monomial curve in
$\mathbb{A}^5$"* (`arXiv:2208.14100`):

1. **Main theorem (`Theorem `)**: for any field `k` and any almost Gorenstein
   monomial curve in $\mathbb{A}^5$ (both as an affine toric curve
   `Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))` at `toricCurveOrigin k g` and
   as `monomialCurveScheme k S` at `monomialCurveOrigin k S` with `S.embeddingDimension ≤ 5`),
   the Cohen–Macaulay type of the origin stalk is bounded by `473` (`thm_main`,
   `thm_main_explicit_bound`, `thm_main_monomialCurve`, `thm_main_monomialCurve_explicit_bound`,
   `thm_main_semigroup`, `numericalType_le_of_isAlmostSymmetric_le_five`).
2. **Low embedding dimensions and unboundedness without almost Gorensteinness**: semigroups and
   monomial/toric curves of embedding dimension `e ≤ 3` have type `1` or `2` (`remark_largetype_e3`,
   `monomialCurve_e3_type_bounds`, `toricCurve_e3_type_bounds`), whereas in embedding dimension `4`
   general monomial/toric curves achieve arbitrarily large Cohen–Macaulay type
   (`exists_monomialCurve_embeddingDimension_four_large_type`).
3. **Affine curve realizations of Examples 2 and 3 and non-vacuity**: over any field `k`,
   `ex2Gen = ![64, 67, 91, 138, 150]` yields a non-Gorenstein almost Gorenstein curve in
   $\mathbb{A}^5$ of type `4` (`ex2_toricCurve_almostGorenstein_type`, `nonVacuity_thm_main`), and
   `ex3Gen = ![455, 497, 574, 589, 631, 708]` yields an almost Gorenstein curve in $\mathbb{A}^6$
   of type `14 > 2 * 6` (`ex3_toricCurve_almostGorenstein_type`).

## Source correspondence

- `main.tex` (`arXiv:2208.14100`):
  - Lines 81, 103–105 ( item 1): `remark_largetype_e3`,
    `monomialCurve_e3_type_bounds`, `toricCurve_e3_type_bounds`.
  - Lines 81, 106–107 ( item 2):
    `exists_monomialCurve_embeddingDimension_four_large_type`.
  - Lines 90–92, 94, 240–248:
    `numericalType_le_of_isAlmostSymmetric_le_five`, `thm_main_semigroup`,
    `thm_main_monomialCurve_explicit_bound`, `thm_main_monomialCurve`, `thm_main_explicit_bound`,
    `thm_main`, `nonVacuity_thm_main`.
  - Lines 172–181: `ex2_toricCurve_almostGorenstein_type`.
  - Lines 94, 258–282: `ex3_toricCurve_almostGorenstein_type`.

## Formalization Notes

None in this module (source discrepancies on `main.tex:139`, `main.tex:176`, and `main.tex:280`
are formalized with disproofs and sharp repairs in `RFMatrix.lean` and `Examples.lean`, and
recorded in `README.md#formalization-notes`).
-/

public section

universe u

open AlgebraicGeometry IsLocalRing

namespace Papers.arxiv_2208_14100

section Helpers

private lemma ex2Semigroup_eq_closure_range :
    ex2Semigroup = AddSubmonoid.closure (Set.range ex2Gen) := by
  rw [ex2Semigroup_def, ex2Gen_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private lemma ex3Semigroup_eq_closure_range :
    ex3Semigroup = AddSubmonoid.closure (Set.range ex3Gen) := by
  rw [ex3Semigroup_def, ex3Gen_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private def fghGen (n r : ℕ) : Fin 4 → ℕ :=
  ![fghBase n r, fghBase n r + 3, fghBase n r + 3 * n + 1, fghBase n r + 3 * n + 2]

private lemma fghSemigroup_eq_closure_range (n r : ℕ) :
    fghSemigroup n r = AddSubmonoid.closure (Set.range (fghGen n r)) := by
  rw [fghSemigroup_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.isValue, fghGen, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private lemma embeddingDimension_closure_range_le {e : ℕ} (g : Fin e → ℕ) :
    (AddSubmonoid.closure (Set.range g)).embeddingDimension ≤ e := by
  rw [AddSubmonoid.embeddingDimension_def]
  have hsub : (AddSubmonoid.closure (Set.range g)).minimalGenerators ⊆ Set.range g :=
    AddSubmonoid.minimalGenerators_subset_of_closure_eq rfl
  have hle :
      (AddSubmonoid.closure (Set.range g)).minimalGenerators.ncard ≤ (Set.range g).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_range g)
  have hcard : (Set.range g).ncard ≤ e := by
    calc (Set.range g).ncard
        = ((Finset.univ.image g : Finset ℕ) : Set ℕ).ncard := by
            rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      _ = (Finset.univ.image g).card := Set.ncard_coe_finset _
      _ ≤ (Finset.univ : Finset (Fin e)).card := Finset.card_image_le
      _ = e := Finset.card_fin e
  exact hle.trans hcard

end Helpers

section SmallAndUnboundedDimensions

/-- Every numerical semigroup of embedding dimension at most `3` has type at most `2`. -/
theorem remark_largetype_e3 {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (he : S.embeddingDimension ≤ 3) :
    S.numericalType ≤ 2 :=
  AddSubmonoid.numericalType_le_two_of_embeddingDimension_le_three hS he

/-- Over any field `k`, the origin stalk of a monomial curve `monomialCurveScheme k S` with
`S.embeddingDimension ≤ 3` has Cohen–Macaulay type `1` or `2`. -/
theorem monomialCurve_e3_type_bounds (k : Type u) [Field k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension ≤ 3) :
    1 ≤ moduleType
        (ModuleCat.of ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
          (AddSubmonoid.monomialCurveOrigin k S))
          ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin k S))) ∧
      moduleType
        (ModuleCat.of ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
          (AddSubmonoid.monomialCurveOrigin k S))
          ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin k S))) ≤ 2 := by
  rw [AddSubmonoid.moduleType_monomialCurveOrigin_eq k hS]
  exact ⟨AddSubmonoid.numericalType_pos hS, remark_largetype_e3 hS he⟩

/-- Over any field `k`, the origin stalk of an affine toric curve generated by `g : Fin e → ℕ`
with `(closure (Set.range g)).embeddingDimension ≤ 3` has Cohen–Macaulay type `1` or `2`. -/
theorem toricCurve_e3_type_bounds (k : Type u) [Field k] {e : ℕ} {g : Fin e → ℕ}
    (hS : (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup)
    (he : (AddSubmonoid.closure (Set.range g)).embeddingDimension ≤ 3) :
    1 ≤ moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin e) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))
          ((Spec (.of (MvPolynomial (Fin e) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))) ∧
      moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin e) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))
          ((Spec (.of (MvPolynomial (Fin e) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))) ≤ 2 := by
  rw [AddSubmonoid.moduleType_toricCurveOrigin_eq k hS]
  exact ⟨AddSubmonoid.numericalType_pos hS, remark_largetype_e3 hS he⟩

/-- Without the almost Gorenstein assumption, over any field `k`, monomial and affine toric curves
in $\mathbb{A}^4$ (`e = 4`) attain arbitrarily large Cohen–Macaulay type. -/
theorem exists_monomialCurve_embeddingDimension_four_large_type (k : Type u) [Field k]
    (N : ℕ) :
    ∃ (g : Fin 4 → ℕ) (S : AddSubmonoid ℕ),
      S = AddSubmonoid.closure (Set.range g) ∧
      (∀ i : Fin 4, 0 < g i) ∧
      S.IsNumericalSemigroup ∧
      S.embeddingDimension = 4 ∧
      N ≤ moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin 4) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))
          ((Spec (.of (MvPolynomial (Fin 4) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))) ∧
      N ≤ moduleType
        (ModuleCat.of ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
          (AddSubmonoid.monomialCurveOrigin k S))
          ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin k S))) := by
  let n : ℕ := N + 2
  let r : ℕ := 3 * n + 2
  have hn : 2 ≤ n := by omega
  have hr : 3 * n + 2 ≤ r := le_rfl
  obtain ⟨hS, he4, htype⟩ := remark_largetype_fgh_family hn hr
  let g := fghGen n r
  have hgS : fghSemigroup n r = AddSubmonoid.closure (Set.range g) :=
    fghSemigroup_eq_closure_range n r
  have hg_pos : ∀ i : Fin 4, 0 < g i := fun i ↦ by
    fin_cases i <;>
      simp only [g, fghGen, fghBase_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      omega
  have hS' : (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup := hgS ▸ hS
  refine ⟨g, AddSubmonoid.closure (Set.range g), rfl, hg_pos, hS', hgS ▸ he4, ?_, ?_⟩
  · rw [AddSubmonoid.moduleType_toricCurveOrigin_eq k hS', ← hgS, htype]
    omega
  · rw [AddSubmonoid.moduleType_monomialCurveOrigin_eq k hS', ← hgS, htype]
    omega

end SmallAndUnboundedDimensions

section MainTheorem

/-- Every almost symmetric numerical semigroup of embedding dimension at most `5` has type at
most `473`. -/
theorem numericalType_le_of_isAlmostSymmetric_le_five {S : AddSubmonoid ℕ}
    (hS : S.IsAlmostSymmetricNumerical) (he : S.embeddingDimension ≤ 5) :
    S.numericalType ≤ 473 := by
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  rcases Nat.lt_or_eq_of_le he with hlt4 | he5
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt4) with hlt3 | he4
    · exact (remark_largetype_e3 hS_ns (Nat.lt_succ_iff.mp hlt3)).trans (by decide)
    · exact (remark_e4_type_bounded hS he4).trans (by decide)
  · exact remark_bound hS he5

/-- There exists an absolute bound `B : ℕ` on the type of every almost symmetric numerical
semigroup of embedding dimension at most `5`. -/
theorem thm_main_semigroup :
    ∃ B : ℕ, ∀ S : AddSubmonoid ℕ,
      S.IsAlmostSymmetricNumerical → S.embeddingDimension ≤ 5 → S.numericalType ≤ B :=
  ⟨473, fun _ hS he ↦ numericalType_le_of_isAlmostSymmetric_le_five hS he⟩

/-- Over any field `k`, any almost Gorenstein monomial curve `monomialCurveScheme k S` with
`S.embeddingDimension ≤ 5` has Cohen–Macaulay type at most `473` at its origin. -/
theorem thm_main_monomialCurve_explicit_bound (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension ≤ 5)
    (hAG : IsAlmostGorenstein
      ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
        (AddSubmonoid.monomialCurveOrigin k S))) :
    moduleType
        (ModuleCat.of ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
          (AddSubmonoid.monomialCurveOrigin k S))
          ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin k S))) ≤ 473 := by
  rw [AddSubmonoid.moduleType_monomialCurveOrigin_eq k hS]
  have hAS : S.IsAlmostSymmetricNumerical :=
    (PaperLib.AddSubmonoid.isAlmostGorenstein_monomialCurveOrigin_iff k hS).mp hAG
  exact numericalType_le_of_isAlmostSymmetric_le_five hAS he

/-- Boundedness of the Cohen–Macaulay type of an almost Gorenstein monomial curve
`monomialCurveScheme k S` of embedding dimension at most `5`, uniformly over all fields `k`. -/
theorem thm_main_monomialCurve :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (S : AddSubmonoid ℕ),
      S.IsNumericalSemigroup → S.embeddingDimension ≤ 5 →
        IsAlmostGorenstein
          ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin k S)) →
        moduleType
          (ModuleCat.of ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin k S))
            ((AddSubmonoid.monomialCurveScheme k S).presheaf.stalk
              (AddSubmonoid.monomialCurveOrigin k S))) ≤ B :=
  ⟨473, fun k _ S hS he hAG ↦ thm_main_monomialCurve_explicit_bound k S hS he hAG⟩

/-- Explicit type bound: for any field `k` and any almost Gorenstein affine monomial curve in
$\mathbb{A}^5$ defined by a generator tuple `g : Fin 5 → ℕ` of a numerical semigroup, the
Cohen–Macaulay type at `toricCurveOrigin k g` is at most `473`. -/
theorem thm_main_explicit_bound (k : Type u) [Field k] (g : Fin 5 → ℕ)
    (hS : (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup)
    (hAG : IsAlmostGorenstein
      ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
        (AddSubmonoid.toricCurveOrigin k g))) :
    moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))
          ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g))) ≤ 473 := by
  rw [AddSubmonoid.moduleType_toricCurveOrigin_eq k hS]
  have hAS : (AddSubmonoid.closure (Set.range g)).IsAlmostSymmetricNumerical :=
    (PaperLib.AddSubmonoid.isAlmostGorenstein_toricCurveOrigin_iff k hS).mp hAG
  exact numericalType_le_of_isAlmostSymmetric_le_five hAS (embeddingDimension_closure_range_le g)

/-- **Main Theorem**: the Cohen–Macaulay type of an almost Gorenstein monomial curve
$\mathcal{C} \subseteq \mathbb{A}^5$ at the origin is bounded by an absolute constant
independent of the ground field `k` and the defining numerical semigroup. -/
theorem thm_main :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (g : Fin 5 → ℕ),
      (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup →
        IsAlmostGorenstein
          ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k g)) →
        moduleType
          (ModuleCat.of
            ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
              (AddSubmonoid.toricCurveOrigin k g))
            ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
              (AddSubmonoid.toricCurveOrigin k g))) ≤ B :=
  ⟨473, fun k _ g hS hAG ↦ thm_main_explicit_bound k g hS hAG⟩

end MainTheorem

section AffineRealizationsAndNonVacuity

/-- Over any field `k`, the affine toric curve in $\mathbb{A}^5$ defined by
`ex2Gen = ![64, 67, 91, 138, 150]` is almost Gorenstein at the origin, has embedding dimension `5`,
and has Cohen–Macaulay type `4`. -/
theorem ex2_toricCurve_almostGorenstein_type (k : Type u) [Field k] :
    (∀ i : Fin 5, 0 < ex2Gen i) ∧
      (AddSubmonoid.closure (Set.range ex2Gen)).IsNumericalSemigroup ∧
      (AddSubmonoid.closure (Set.range ex2Gen)).embeddingDimension = 5 ∧
      IsAlmostGorenstein
        ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin k ex2Gen)) ∧
      moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k ex2Gen))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k ex2Gen))
          ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k ex2Gen))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k ex2Gen))) = 4 := by
  have hg_pos : ∀ i : Fin 5, 0 < ex2Gen i := fun i ↦ by
    rw [ex2Gen_def]
    fin_cases i <;> decide
  have hS : (AddSubmonoid.closure (Set.range ex2Gen)).IsNumericalSemigroup :=
    ex2Semigroup_eq_closure_range ▸ isNumericalSemigroup_ex2
  have he : (AddSubmonoid.closure (Set.range ex2Gen)).embeddingDimension = 5 :=
    ex2Semigroup_eq_closure_range ▸ embeddingDimension_ex2
  have hAG : IsAlmostGorenstein
      ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k ex2Gen))).presheaf.stalk
        (AddSubmonoid.toricCurveOrigin k ex2Gen)) :=
    (PaperLib.AddSubmonoid.isAlmostGorenstein_toricCurveOrigin_iff k hS).mpr
      (ex2Semigroup_eq_closure_range ▸ isAlmostSymmetricNumerical_ex2)
  have htype : moduleType
      (ModuleCat.of
        ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin k ex2Gen))
        ((Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin k ex2Gen))) = 4 := by
    rw [AddSubmonoid.moduleType_toricCurveOrigin_eq k hS, ← ex2Semigroup_eq_closure_range,
      numericalType_ex2]
  exact ⟨hg_pos, hS, he, hAG, htype⟩

/-- Over any field `k`, the affine toric curve in $\mathbb{A}^6$ defined by
`ex3Gen = ![455, 497, 574, 589, 631, 708]` is almost Gorenstein at the origin with embedding
dimension `6` and Cohen–Macaulay type `14 > 2 * 6`. -/
theorem ex3_toricCurve_almostGorenstein_type (k : Type u) [Field k] :
    (∀ i : Fin 6, 0 < ex3Gen i) ∧
      (AddSubmonoid.closure (Set.range ex3Gen)).IsNumericalSemigroup ∧
      (AddSubmonoid.closure (Set.range ex3Gen)).embeddingDimension = 6 ∧
      IsAlmostGorenstein
        ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin k ex3Gen)) ∧
      moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k ex3Gen))
          ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin k ex3Gen))) = 14 ∧
      2 * (AddSubmonoid.closure (Set.range ex3Gen)).embeddingDimension <
        moduleType
          (ModuleCat.of
            ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
              (AddSubmonoid.toricCurveOrigin k ex3Gen))
            ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
              (AddSubmonoid.toricCurveOrigin k ex3Gen))) := by
  have hg_pos : ∀ i : Fin 6, 0 < ex3Gen i := fun i ↦ by
    rw [ex3Gen_def]
    fin_cases i <;> decide
  have hS : (AddSubmonoid.closure (Set.range ex3Gen)).IsNumericalSemigroup :=
    ex3Semigroup_eq_closure_range ▸ isNumericalSemigroup_ex3
  have he : (AddSubmonoid.closure (Set.range ex3Gen)).embeddingDimension = 6 :=
    ex3Semigroup_eq_closure_range ▸ embeddingDimension_ex3
  have hAG : IsAlmostGorenstein
      ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
        (AddSubmonoid.toricCurveOrigin k ex3Gen)) :=
    (PaperLib.AddSubmonoid.isAlmostGorenstein_toricCurveOrigin_iff k hS).mpr
      (ex3Semigroup_eq_closure_range ▸ isAlmostSymmetricNumerical_ex3)
  have htype : moduleType
      (ModuleCat.of
        ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin k ex3Gen))
        ((Spec (.of (MvPolynomial (Fin 6) k ⧸ TauCeti.toricIdeal k ex3Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin k ex3Gen))) = 14 := by
    rw [AddSubmonoid.moduleType_toricCurveOrigin_eq k hS, ← ex3Semigroup_eq_closure_range,
      numericalType_ex3]
  refine ⟨hg_pos, hS, he, hAG, htype, ?_⟩
  rw [he, htype]
  decide

/-- Non-vacuity witness for `thm_main`, `thm_main_explicit_bound`, and `thm_main_monomialCurve`:
over `ℚ`, the affine curve in $\mathbb{A}^5$ defined by `ex2Gen = ![64, 67, 91, 138, 150]` jointly
satisfies all hypotheses of the main theorem while being non-Gorenstein of type `4 ≤ 473`. -/
theorem nonVacuity_thm_main :
    (∀ i : Fin 5, 0 < ex2Gen i) ∧
      (AddSubmonoid.closure (Set.range ex2Gen)).IsNumericalSemigroup ∧
      (AddSubmonoid.closure (Set.range ex2Gen)).embeddingDimension = 5 ∧
      IsAlmostGorenstein
        ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin ℚ ex2Gen)) ∧
      ¬ TauCeti.IsIwanagaGorenstein
        ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin ℚ ex2Gen)) ∧
      moduleType
        (ModuleCat.of
          ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin ℚ ex2Gen))
          ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
            (AddSubmonoid.toricCurveOrigin ℚ ex2Gen))) = 4 ∧
      IsAlmostGorenstein
        ((AddSubmonoid.monomialCurveScheme ℚ ex2Semigroup).presheaf.stalk
          (AddSubmonoid.monomialCurveOrigin ℚ ex2Semigroup)) ∧
      moduleType
        (ModuleCat.of ((AddSubmonoid.monomialCurveScheme ℚ ex2Semigroup).presheaf.stalk
          (AddSubmonoid.monomialCurveOrigin ℚ ex2Semigroup))
          ((AddSubmonoid.monomialCurveScheme ℚ ex2Semigroup).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin ℚ ex2Semigroup))) = 4 ∧
      4 ≤ 473 := by
  obtain ⟨hg_pos, hS, he, hAG, htype⟩ := ex2_toricCurve_almostGorenstein_type ℚ
  have hnGor : ¬ TauCeti.IsIwanagaGorenstein
      ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
        (AddSubmonoid.toricCurveOrigin ℚ ex2Gen)) := by
    intro hGor
    have hAG' := (isAlmostGorenstein_iff _).mp hAG
    have _ : IsNoetherianRing
        ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin ℚ ex2Gen)) :=
      hAG'.1
    have hCM : TauCeti.Ring.IsCohenMacaulay
        ((Spec (.of (MvPolynomial (Fin 5) ℚ ⧸ TauCeti.toricIdeal ℚ ex2Gen))).presheaf.stalk
          (AddSubmonoid.toricCurveOrigin ℚ ex2Gen)) :=
      hAG'.2.1
    have h1 := (isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp hGor).2
    omega
  have hAG_mono : IsAlmostGorenstein
      ((AddSubmonoid.monomialCurveScheme ℚ ex2Semigroup).presheaf.stalk
        (AddSubmonoid.monomialCurveOrigin ℚ ex2Semigroup)) :=
    (PaperLib.AddSubmonoid.isAlmostGorenstein_monomialCurveOrigin_iff ℚ
      isNumericalSemigroup_ex2).mpr isAlmostSymmetricNumerical_ex2
  have htype_mono :
      moduleType
          (ModuleCat.of ((AddSubmonoid.monomialCurveScheme ℚ ex2Semigroup).presheaf.stalk
            (AddSubmonoid.monomialCurveOrigin ℚ ex2Semigroup))
            ((AddSubmonoid.monomialCurveScheme ℚ ex2Semigroup).presheaf.stalk
              (AddSubmonoid.monomialCurveOrigin ℚ ex2Semigroup))) = 4 := by
    rw [AddSubmonoid.moduleType_monomialCurveOrigin_eq ℚ isNumericalSemigroup_ex2,
      numericalType_ex2]
  exact ⟨hg_pos, hS, he, hAG, hnGor, htype, hAG_mono, htype_mono, by decide⟩

end AffineRealizationsAndNonVacuity

end Papers.arxiv_2208_14100
