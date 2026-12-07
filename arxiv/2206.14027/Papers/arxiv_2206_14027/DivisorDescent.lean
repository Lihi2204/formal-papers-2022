/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Remarks on Catalan's equation
   over function fields", arXiv:2206.14027 (v6), https://arxiv.org/abs/2206.14027v6, DOI:
   https://doi.org/10.1016/j.ffa.2023.102271. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2206_14027.ConstantExtensionSetup
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Cyclotomic Constant Extensions and Prime-Power Divisor Descent

This module constructs the cyclotomic constant field extensions `F(\mu_m) = F · \kappa(\mu_m)`
used in Anwesh Ray, *Remarks on Catalan's equation over function fields* (`arXiv:2206.14027`),
proves model independence of the class number `h_{F(\mu_m)}`, and establishes the unified
prime-power divisor descent lemma underlying all cases of Theorem `\ref{main}`.

## Main declarations

* `Papers.arxiv_2206_14027.kappaCyclotomic`: `\kappa(\mu_m)`, the splitting field of `X^m - 1`
  over `\kappa` inside `\bar{\kappa}`.
* `Papers.arxiv_2206_14027.cycExtField`: the compositum `F(\mu_m) = F · \kappa(\mu_m)` inside
  `F'`.
* `Papers.arxiv_2206_14027.cyclotomicClassNumber`: `h_{F(\mu_m)} = \#\mathrm{Cl}^0(F(\mu_m))`.
* `Papers.arxiv_2206_14027.cyclotomicClassNumber_eq_of_isSplittingField`: any model `F · K` where
  `K` is a splitting field of `X^m - 1` over `\kappa` has class number `h_{F(\mu_m)}`.
* `Papers.arxiv_2206_14027.exists_isPrimitiveRoot_kappaCyclotomic`: `\kappa(\mu_m)` contains a
  primitive `m`-th root of unity when `(m : \kappa) ≠ 0`.
* `Papers.arxiv_2206_14027.X_pow_sub_one_eq_fin_prod`: factorization of `X^m - 1` over `\mu_m`.
* `Papers.arxiv_2206_14027.exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow`: if
  `∏ j : Fin r, (Z + a j) = v ^ q` in `F(\mu_m)` with `q \nmid h_{F(\mu_m)}`,
  `Z \in A \setminus \bar{\kappa}`, and distinct constants `a j \in \kappa(\mu_m)`, then each
  factor `Z + a j` is a `q`-th power in `A`.

## Source correspondence

* `main.tex` (Section 1, line 216; Section 2, lines 266–285):
  `F(\mu_p)`, `h_{F(\mu_p)}`, divisor descent on `\mathrm{div}(X - \zeta^j)` and
  `\mathrm{div}(Y \pm \eta)`.

## Formalization Notes

See `Papers/arxiv_2206_14027/CatalanTheorem.lean` and `README.md#formalization-notes`
for the statement discrepancy regarding disjointness of supports at `P'_\infty` in lines 270–271
and 277–278 (`arXiv:2206.14027`). The descent proved here isolates `P'_\infty` first via the
ramification relation and `\gcd(r, q) = 1`.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.Place
open scoped IntermediateField

namespace Papers.arxiv_2206_14027

section CyclotomicConstantExtension

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- The cyclotomic constant field `\kappa(\mu_m)`, defined as the subfield of `\bar{\kappa}`
generated over `\kappa` by the roots of `X^m - 1`. -/
def kappaCyclotomic (m : ℕ) : IntermediateField k (constClosure k F) :=
  IntermediateField.adjoin k ((Polynomial.X ^ m - 1 : Polynomial k).rootSet (constClosure k F))

/-- Definitional formula for `kappaCyclotomic`. -/
theorem kappaCyclotomic_def (m : ℕ) :
    kappaCyclotomic k F m = IntermediateField.adjoin k
      ((Polynomial.X ^ m - 1 : Polynomial k).rootSet (constClosure k F)) :=
  (rfl)

/-- `\kappa(\mu_m)` is a splitting field of `X^m - 1` over `\kappa`. -/
scoped instance instIsSplittingFieldKappaCyclotomic (m : ℕ) :
    Polynomial.IsSplittingField k (kappaCyclotomic k F m) (Polynomial.X ^ m - 1) :=
  IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits
      ((Polynomial.X ^ m - 1 : Polynomial k).map (algebraMap k (constClosure k F))))

/-- `\kappa(\mu_m)` is finite-dimensional over `\kappa`. -/
scoped instance instFiniteDimensionalKappaCyclotomic (m : ℕ) :
    FiniteDimensional k (kappaCyclotomic k F m) :=
  Polynomial.IsSplittingField.finiteDimensional (kappaCyclotomic k F m)
    (Polynomial.X ^ m - 1 : Polynomial k)

/-- `\kappa(\mu_m)` is algebraic over `\kappa`. -/
scoped instance instIsAlgebraicKappaCyclotomic (m : ℕ) :
    Algebra.IsAlgebraic k (kappaCyclotomic k F m) :=
  Algebra.IsAlgebraic.of_finite k (kappaCyclotomic k F m)

/-- The compositum `F(\mu_m) = F · \kappa(\mu_m)` inside `F' = F · \bar{\kappa}`. -/
def cycExtField (m : ℕ) : IntermediateField F (constExtField k F) :=
  constantCompositum F (kappaCyclotomic k F m) (constExtField k F)

/-- Definitional formula for `cycExtField`. -/
theorem cycExtField_def (m : ℕ) :
    cycExtField k F m = constantCompositum F (kappaCyclotomic k F m) (constExtField k F) :=
  (rfl)

/-- Canonical `\kappa(\mu_m)`-algebra structure on `F(\mu_m) = F · \kappa(\mu_m)`. -/
scoped instance instAlgebraKappaCycExtField (m : ℕ) :
    Algebra (kappaCyclotomic k F m) (cycExtField k F m) :=
  ((algebraMap (kappaCyclotomic k F m) (constExtField k F)).codRestrict
    (cycExtField k F m).toSubfield fun c ↦ by
      rw [cycExtField_def]
      exact algebraMap_mem_constantCompositum F (kappaCyclotomic k F m)
        (constExtField k F) c).toAlgebra

/-- Scalar tower `\kappa(\mu_m) → F(\mu_m) → F'`. -/
scoped instance instIsScalarTowerKappaCycExtConstExt (m : ℕ) :
    IsScalarTower (kappaCyclotomic k F m) (cycExtField k F m) (constExtField k F) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- Scalar tower `k → \kappa(\mu_m) → F(\mu_m)`. -/
scoped instance instIsScalarTowerBaseKappaCycExt (m : ℕ) :
    IsScalarTower k (kappaCyclotomic k F m) (cycExtField k F m) :=
  .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    exact IsScalarTower.algebraMap_apply k (kappaCyclotomic k F m) (constExtField k F) c

variable {k F}

/-- The compositum `F · \kappa(\mu_m)` inside `F(\mu_m)` is all of `F(\mu_m)`. -/
theorem constantCompositum_kappaCyclotomic_cycExtField_eq_top (m : ℕ) :
    constantCompositum F (kappaCyclotomic k F m) (cycExtField k F m) = ⊤ :=
  (constantCompositum_eq_top_iff F (kappaCyclotomic k F m) (constExtField k F)
    (cycExtField k F m)).mpr (cycExtField_def k F m).symm

/-- `F(\mu_m)` is algebraic over `F`. -/
theorem isAlgebraic_cycExtField (m : ℕ) : Algebra.IsAlgebraic F (cycExtField k F m) :=
  isAlgebraic_of_constantCompositum_eq_top (k := k)
    (constantCompositum_kappaCyclotomic_cycExtField_eq_top m)

/-- `F'` is algebraic over `F(\mu_m)`. -/
theorem isAlgebraic_cycExtField_constExtField (m : ℕ) :
    Algebra.IsAlgebraic (cycExtField k F m) (constExtField k F) :=
  let _ : Algebra.IsAlgebraic F (constExtField k F) := isAlgebraic_constExtField
  Algebra.IsAlgebraic.tower_top (K := F) (cycExtField k F m)

/-- `F(\mu_m)` is finite-dimensional over `F`. -/
theorem finiteDimensional_cycExtField (m : ℕ) : FiniteDimensional F (cycExtField k F m) :=
  finiteDimensional_of_constantCompositum_eq_top (k := k)
    (constantCompositum_kappaCyclotomic_cycExtField_eq_top m)

/-- `F(\mu_m)` is an algebraic function field over `\kappa(\mu_m)`. -/
theorem isFunctionField_cycExtField (hF : IsFunctionField k F) (m : ℕ) :
    IsFunctionField (kappaCyclotomic k F m) (cycExtField k F m) :=
  hF.of_constantCompositum_eq_top (constantCompositum_kappaCyclotomic_cycExtField_eq_top m)

/-- When `\kappa` is finite and `P_\infty` has degree `1`, `\kappa(\mu_m)` is the exact constant
field of `F(\mu_m)`. -/
theorem isIntegrallyClosedIn_kappaCyclotomic_cycExtField [Finite k] {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) (m : ℕ) :
    IsIntegrallyClosedIn (kappaCyclotomic k F m) (cycExtField k F m) := by
  have : Algebra.IsSeparable k (kappaCyclotomic k F m) := inferInstance
  exact IsIntegrallyClosedIn.of_constantCompositum_eq_top
    (P_inf.isIntegrallyClosedIn_of_degree_eq_one hP_inf)
    (constantCompositum_kappaCyclotomic_cycExtField_eq_top m)

/-- The class number `h_{F(\mu_m)} = \#\mathrm{Cl}^0(F(\mu_m))`. -/
def cyclotomicClassNumber (hF : IsFunctionField k F) (m : ℕ) : ℕ :=
  Divisor.classNumber (isFunctionField_cycExtField hF m)

/-- Definitional formula for `cyclotomicClassNumber`. -/
theorem cyclotomicClassNumber_def (hF : IsFunctionField k F) (m : ℕ) :
    cyclotomicClassNumber hF m = Divisor.classNumber (isFunctionField_cycExtField hF m) :=
  (rfl)

end CyclotomicConstantExtension

section ModelIndependence

private lemma isSplittingField_over_base_of_constantCompositum_eq_top
    {k F K E : Type*} [Field k] [Field F] [Field K] [Field E]
    [Algebra k F] [Algebra k K] [Algebra k E] [Algebra K E] [Algebra F E]
    [IsScalarTower k K E] [IsScalarTower k F E] (m : ℕ)
    [Polynomial.IsSplittingField k K (Polynomial.X ^ m - 1)]
    (hK_top : constantCompositum F K E = ⊤) :
    Polynomial.IsSplittingField F E (Polynomial.X ^ m - 1) := by
  have hmap : (Polynomial.X ^ m - 1 : Polynomial F) =
      (Polynomial.X ^ m - 1 : Polynomial k).map (algebraMap k F) := by
    simp
  have hsplits : ((Polynomial.X ^ m - 1 : Polynomial F).map (algebraMap F E)).Splits := by
    rw [hmap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq k F E,
      IsScalarTower.algebraMap_eq k K E, ← Polynomial.map_map]
    exact (Polynomial.IsSplittingField.splits K (Polynomial.X ^ m - 1)).map (algebraMap K E)
  refine ⟨hsplits, ?_⟩
  let A_E : IntermediateField F E :=
    IntermediateField.adjoin F ((Polynomial.X ^ m - 1 : Polynomial F).rootSet E)
  have hK_le : ∀ c : K, algebraMap K E c ∈ A_E := by
    let S_K : Subalgebra k K :=
      (A_E.toSubalgebra.restrictScalars k).comap (IsScalarTower.toAlgHom k K E)
    have htop_le : (⊤ : Subalgebra k K) ≤ S_K := by
      rw [← Polynomial.IsSplittingField.adjoin_rootSet K (Polynomial.X ^ m - 1 : Polynomial k),
        Algebra.adjoin_le_iff]
      intro x hx
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
        IntermediateField.mem_toSubalgebra]
      apply IntermediateField.subset_adjoin F
      rw [IsScalarTower.coe_toAlgHom']
      rw [Polynomial.mem_rootSet] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [hmap]
        exact Polynomial.map_ne_zero hx.1
      · have hx0 : x ^ m - 1 = 0 := by simpa using hx.2
        have hcoe : (algebraMap K E x) ^ m - 1 = algebraMap K E (x ^ m - 1) := by simp
        simp [hcoe, hx0]
    intro c
    have hc := htop_le (Algebra.mem_top : c ∈ (⊤ : Subalgebra k K))
    simpa [S_K] using hc
  have htop_AE : A_E = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← hK_top, constantCompositum_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact hK_le c
  have htoSub : A_E.toSubalgebra =
      Algebra.adjoin F ((Polynomial.X ^ m - 1 : Polynomial F).rootSet E) := by
    simpa [A_E] using IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun _ hx ↦ _root_.isAlgebraic_of_mem_rootSet hx)
  rw [← htoSub, htop_AE, IntermediateField.top_toSubalgebra]

/-- Any model `F · K` of the cyclotomic extension, where `K` is a splitting field of `X^m - 1`
over `\kappa`, has degree-zero class number equal to `cyclotomicClassNumber hF m`. -/
theorem cyclotomicClassNumber_eq_of_isSplittingField {k F K E : Type*} [Field k] [Field F]
    [Field K] [Field E] [Algebra k F] [Algebra k K] [Algebra k E] [Algebra K E] [Algebra F E]
    [IsScalarTower k K E] [IsScalarTower k F E] (hF : IsFunctionField k F) (m : ℕ)
    [Polynomial.IsSplittingField k K (Polynomial.X ^ m - 1)]
    (hK_top : constantCompositum F K E = ⊤) (hE_ff : IsFunctionField K E) :
    Divisor.classNumber hE_ff = cyclotomicClassNumber hF m := by
  have : Polynomial.IsSplittingField F E (Polynomial.X ^ m - 1) :=
    isSplittingField_over_base_of_constantCompositum_eq_top (k := k) m hK_top
  have : Polynomial.IsSplittingField F (cycExtField k F m) (Polynomial.X ^ m - 1) :=
    isSplittingField_over_base_of_constantCompositum_eq_top (k := k) m
      (constantCompositum_kappaCyclotomic_cycExtField_eq_top m)
  let τ : E ≃ₐ[F] cycExtField k F m :=
    (Polynomial.IsSplittingField.algEquiv (K := F) (L := E) (Polynomial.X ^ m - 1)).trans
      (Polynomial.IsSplittingField.algEquiv (K := F) (L := cycExtField k F m)
        (Polynomial.X ^ m - 1)).symm
  let τk : E ≃ₐ[k] cycExtField k F m := τ.restrictScalars k
  let f₁ : K →ₐ[k] E := IsScalarTower.toAlgHom k K E
  let f₂ : kappaCyclotomic k F m →ₐ[k] cycExtField k F m :=
    IsScalarTower.toAlgHom k (kappaCyclotomic k F m) (cycExtField k F m)
  have hroot_map : τk '' ((Polynomial.X ^ m - 1 : Polynomial k).rootSet E) =
      (Polynomial.X ^ m - 1 : Polynomial k).rootSet (cycExtField k F m) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Polynomial.mem_rootSet] at hx ⊢
      refine ⟨hx.1, ?_⟩
      change Polynomial.aeval (τk.toAlgHom x) _ = 0
      rw [Polynomial.aeval_algHom_apply, hx.2, map_zero]
    · intro hy
      refine ⟨τk.symm y, ?_, τk.apply_symm_apply y⟩
      rw [Polynomial.mem_rootSet] at hy ⊢
      refine ⟨hy.1, ?_⟩
      change Polynomial.aeval (τk.symm.toAlgHom y) _ = 0
      rw [Polynomial.aeval_algHom_apply, hy.2, map_zero]
  have hrange_map : f₁.range.map τk.toAlgHom = f₂.range := by
    rw [← Polynomial.IsSplittingField.adjoin_rootSet_eq_range (K := k) (L := K)
        (Polynomial.X ^ m - 1) f₁,
      ← Polynomial.IsSplittingField.adjoin_rootSet_eq_range (K := k) (L := kappaCyclotomic k F m)
        (Polynomial.X ^ m - 1) f₂,
      AlgHom.map_adjoin, show ⇑τk.toAlgHom = ⇑τk from rfl, hroot_map]
  let e₁ : K ≃ₐ[k] f₁.range :=
    AlgEquiv.ofInjective f₁ (FaithfulSMul.algebraMap_injective K E)
  let eₘ : f₁.range ≃ₐ[k] f₁.range.map τk.toAlgHom :=
    Subalgebra.equivMapOfInjective f₁.range τk.toAlgHom τk.injective
  let eeq : f₁.range.map τk.toAlgHom ≃ₐ[k] f₂.range := Subalgebra.equivOfEq _ _ hrange_map
  let e₂ : f₂.range ≃ₐ[k] kappaCyclotomic k F m :=
    (AlgEquiv.ofInjective f₂ (FaithfulSMul.algebraMap_injective _ _)).symm
  let σ : K ≃ₐ[k] kappaCyclotomic k F m := e₁.trans (eₘ.trans (eeq.trans e₂))
  have hcompat : ∀ c : K, τ (algebraMap K E c) =
      algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (σ c) := by
    intro c
    let y : f₂.range := eeq (eₘ (e₁ c))
    have hy1 : (y : cycExtField k F m) = τ (algebraMap K E c) := rfl
    have hy2 : f₂ (e₂ y) = (y : cycExtField k F m) := by
      rw [← AlgEquiv.ofInjective_apply f₂ (FaithfulSMul.algebraMap_injective _ _) (e₂ y)]
      exact congrArg Subtype.val
        ((AlgEquiv.ofInjective f₂ (FaithfulSMul.algebraMap_injective _ _)).apply_symm_apply y)
    change τ (algebraMap K E c) = f₂ (e₂ y)
    rw [hy2, hy1]
  let eCl := Divisor.degreeZeroClassGroupEquivOfRingEquiv σ.toRingEquiv τ.toRingEquiv
    hcompat hE_ff (isFunctionField_cycExtField hF m)
  rw [cyclotomicClassNumber_def, Divisor.classNumber_def, Divisor.classNumber_def]
  exact Nat.card_congr eCl.toEquiv

end ModelIndependence

section RootsOfUnity

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- When `(m : k) ≠ 0`, the cyclotomic constant field `\kappa(\mu_m)` contains a primitive `m`-th
root of unity. -/
theorem exists_isPrimitiveRoot_kappaCyclotomic (m : ℕ) (hm : (m : k) ≠ 0) :
    ∃ ζ : kappaCyclotomic k F m, IsPrimitiveRoot ζ m := by
  have hm_bar : NeZero (m : constClosure k F) :=
    ⟨fun h ↦ hm ((algebraMap k (constClosure k F)).injective (by simpa using h))⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (constClosure k F) m
  have hp_ne : (Polynomial.X ^ m - 1 : Polynomial k) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    exact hm_pos.ne' hdeg
  have hmem : ζ ∈ (Polynomial.X ^ m - 1 : Polynomial k).rootSet (constClosure k F) := by
    rw [Polynomial.mem_rootSet]
    exact ⟨hp_ne, by simp [hζ.pow_eq_one]⟩
  refine ⟨⟨ζ, IntermediateField.subset_adjoin k _ hmem⟩, ?_⟩
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
  exact hζ

/-- Any primitive `m`-th root of unity `\zeta` in a field factors `X^m - 1` as
`∏ j : Fin m, (X - C (\zeta ^ j))`. -/
theorem X_pow_sub_one_eq_fin_prod {R : Type*} [Field R] {ζ : R} {m : ℕ}
    (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Polynomial.X ^ m - 1 = ∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ))) := by
  rw [Polynomial.X_pow_sub_one_eq_prod hm hζ]
  symm
  refine Finset.prod_bij (fun (j : Fin m) _ ↦ ζ ^ (j : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    rw [Polynomial.mem_nthRootsFinset hm, ← pow_mul, mul_comm (j : ℕ) m, pow_mul, hζ.pow_eq_one,
      one_pow]
  · intro i _ j _ hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  · intro μ hμ
    rw [Polynomial.mem_nthRootsFinset hm] at hμ
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

end RootsOfUnity

section PrimePowerDescent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma ord_finset_prod {K₀ F₀ ι : Type*} [Field K₀] [Field F₀] [Algebra K₀ F₀]
    (P : Place K₀ F₀) {s : Finset ι} {f : ι → F₀} (hf : ∀ i ∈ s, f i ≠ 0) :
    P.ord (∏ i ∈ s, f i) = ∑ i ∈ s, P.ord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.ord_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        P.ord_mul (hf a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- The infinite place `P_{E,\infty}` of `F(\mu_m)` lying below `P'_\infty` of `F'`. -/
def infPlaceCycExt (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    (m : ℕ) : Place (kappaCyclotomic k F m) (cycExtField k F m) :=
  let _ : Algebra.IsIntegral (cycExtField k F m) (constExtField k F) :=
    (isAlgebraic_cycExtField_constExtField m).isIntegral
  (infPlaceExt hF hP_inf).restrict (kappaCyclotomic k F m) (cycExtField k F m)

/-- Definitional formula for `infPlaceCycExt`. -/
theorem infPlaceCycExt_def (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) (m : ℕ) :
    infPlaceCycExt hF hP_inf m =
      (let _ : Algebra.IsIntegral (cycExtField k F m) (constExtField k F) :=
        (isAlgebraic_cycExtField_constExtField m).isIntegral
      (infPlaceExt hF hP_inf).restrict (kappaCyclotomic k F m) (cycExtField k F m)) :=
  (rfl)

private lemma ord_infPlaceCycExt_lt_zero [Finite k] (hF : IsFunctionField k F)
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) (m : ℕ) {Z : cycExtField k F m}
    (hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf)
    (hZ_nconst : (Z : constExtField k F) ∉
      Set.range (algebraMap (constClosure k F) (constExtField k F))) :
    (infPlaceCycExt hF hP_inf m).ord Z < 0 := by
  let _ : Algebra.IsIntegral (cycExtField k F m) (constExtField k F) :=
    (isAlgebraic_cycExtField_constExtField m).isIntegral
  have hZ0 : (Z : constExtField k F) ≠ 0 := fun h0 ↦ hZ_nconst ⟨0, by rw [map_zero, h0]⟩
  have hpole := (infPoleOrder_nonneg_and_pos_iff hF hP_inf hZA hZ0).2.mpr hZ_nconst
  rw [infPoleOrder_def] at hpole
  have hZ_inf_neg : (infPlaceExt hF hP_inf).ord (Z : constExtField k F) < 0 := by omega
  have hord := ord_algebraMap_restrict (kappaCyclotomic k F m) (cycExtField k F m)
    (infPlaceExt hF hP_inf) Z
  have he : (0 : ℤ) ≤ ramificationIdx (cycExtField k F m) (infPlaceExt hF hP_inf) :=
    Int.natCast_nonneg _
  rw [infPlaceCycExt_def]
  exact neg_of_mul_neg_right (hord ▸ hZ_inf_neg) he

private lemma ord_infPlaceCycExt_dvd_of_prod_eq_pow [Finite k]
    (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    {m r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hrq : r ≠ q)
    {Z v : cycExtField k F m}
    (hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf)
    (hZ_nconst : (Z : constExtField k F) ∉
      Set.range (algebraMap (constClosure k F) (constExtField k F)))
    {a : Fin r → kappaCyclotomic k F m}
    (hw0 : ∀ j : Fin r, Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j) ≠ 0)
    (hprod : ∏ j : Fin r, (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) =
      v ^ q) :
    ∀ j : Fin r, (q : ℤ) ∣ (infPlaceCycExt hF hP_inf m).ord
      (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) := by
  let P_E_inf := infPlaceCycExt hF hP_inf m
  have hPE_Z_neg : P_E_inf.ord Z < 0 := ord_infPlaceCycExt_lt_zero hF hP_inf m hZA hZ_nconst
  have hZE0 : Z ≠ 0 := fun h ↦ hZ_nconst ⟨0, by simp [h]⟩
  have hPE_w_eq : ∀ j : Fin r, P_E_inf.ord
      (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) = P_E_inf.ord Z := by
    intro j
    by_cases ha0 : a j = 0
    · simp [ha0]
    · have ha_ne : algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j) ≠ 0 := by
        simpa using ha0
      have ha_ord : P_E_inf.ord
          (algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) = 0 :=
        P_E_inf.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (a j))
      have hne : P_E_inf.ord Z ≠
          P_E_inf.ord (algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) := by omega
      rw [Place.ord_add_eq_min_of_ord_ne P_E_inf hZE0 ha_ne hne, min_eq_left (by omega)]
  have hPE_prod : (r : ℤ) * P_E_inf.ord Z = (q : ℤ) * P_E_inf.ord v := by
    have h1 := ord_finset_prod P_E_inf (s := Finset.univ) (fun j _ ↦ hw0 j)
    simp only [hPE_w_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hprod, P_E_inf.ord_pow] at h1
    exact h1.symm
  have hcop : IsCoprime (q : ℤ) (r : ℤ) :=
    (Nat.coprime_primes hq hr |>.mpr hrq.symm).isCoprime
  have hq_dvd_Z : (q : ℤ) ∣ P_E_inf.ord Z := hcop.dvd_of_dvd_mul_left ⟨P_E_inf.ord v, hPE_prod⟩
  intro j
  rw [hPE_w_eq j]
  exact hq_dvd_Z

private lemma ord_finite_place_dvd_of_prod_eq_pow [Finite k]
    (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    {m r q : ℕ} {Z v : cycExtField k F m}
    (hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf)
    {a : Fin r → kappaCyclotomic k F m} (ha_inj : Function.Injective a)
    (hw0 : ∀ j : Fin r, Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j) ≠ 0)
    (hprod : ∏ j : Fin r, (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) =
      v ^ q)
    {Q : Place (kappaCyclotomic k F m) (cycExtField k F m)} (hQP : Q ≠ infPlaceCycExt hF hP_inf m) :
    ∀ j : Fin r, (q : ℤ) ∣
      Q.ord (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) := by
  let _ : Algebra.IsIntegral (cycExtField k F m) (constExtField k F) :=
    (isAlgebraic_cycExtField_constExtField m).isIntegral
  have hF'_ff : IsFunctionField (constClosure k F) (constExtField k F) :=
    isFunctionField_constExtField hF
  obtain ⟨Q', hQ'⟩ :=
    Place.restrict_surjective (k := kappaCyclotomic k F m) (F := cycExtField k F m) hF'_ff Q
  dsimp only at hQ'
  have hQ'ne : Q' ≠ infPlaceExt hF hP_inf := by
    intro hEq
    apply hQP
    rw [infPlaceCycExt_def, ← hQ', hEq]
  have hQ'Z : 0 ≤ Q'.ord (Z : constExtField k F) :=
    (mem_extRingOfIntegers_iff_forall_ord_nonneg hF hP_inf).mp hZA Q' hQ'ne
  have hord_res := ord_algebraMap_restrict (kappaCyclotomic k F m) (cycExtField k F m) Q' Z
  rw [hQ'] at hord_res
  have he : (0 : ℤ) < ramificationIdx (cycExtField k F m) Q' :=
    mod_cast ramificationIdx_pos (cycExtField k F m) Q'
  have hQ_Z : 0 ≤ Q.ord Z := nonneg_of_mul_nonneg_right (hord_res ▸ hQ'Z) he
  let w : Fin r → cycExtField k F m :=
    fun j ↦ Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)
  have hQ_w : ∀ i : Fin r, 0 ≤ Q.ord (w i) := by
    intro i
    rw [← Q.mem_integers_iff_ord_nonneg]
    exact add_mem (Q.mem_integers_iff_ord_nonneg.mpr hQ_Z) (Q.algebraMap_mem_integers (a i))
  have hQ_sum : ∑ i : Fin r, Q.ord (w i) = (q : ℤ) * Q.ord v := by
    rw [← ord_finset_prod Q (s := Finset.univ) fun i _ ↦ hw0 i]
    change Q.ord (∏ i : Fin r,
      (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a i))) = _
    rw [hprod, Q.ord_pow]
  intro j
  by_cases hwj0 : Q.ord (w j) = 0
  · change (q : ℤ) ∣ Q.ord (w j)
    rw [hwj0]
    exact dvd_zero _
  · have hwj_pos : 0 < Q.ord (w j) := lt_of_le_of_ne (hQ_w j) (Ne.symm hwj0)
    have hwi0 : ∀ i : Fin r, i ≠ j → Q.ord (w i) = 0 := by
      intro i hij
      by_contra hne0
      have hwi_pos : 0 < Q.ord (w i) := lt_of_le_of_ne (hQ_w i) (Ne.symm hne0)
      have hvi : Q.valuation (w i) < 1 := (Q.valuation_lt_one_iff_ord_pos (hw0 i)).mpr hwi_pos
      have hvj : Q.valuation (w j) < 1 := (Q.valuation_lt_one_iff_ord_pos (hw0 j)).mpr hwj_pos
      have hsub : w i - w j =
          algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a i - a j) := by
        simp only [w, map_sub]
        ring
      have hval_sub : Q.valuation (w i - w j) < 1 := Valuation.map_sub_lt Q.valuation hvi hvj
      have hne_a : a i - a j ≠ 0 := sub_ne_zero.mpr (ha_inj.ne hij)
      have hval_one : Q.valuation (w i - w j) = 1 := by
        rw [hsub]
        exact Q.isTrivialOn.eq_one (a i - a j) hne_a
      exact lt_irrefl (1 : _) (hval_one ▸ hval_sub)
    rw [Finset.sum_eq_single j (fun i _ hij ↦ hwi0 i hij)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hQ_sum
    exact ⟨Q.ord v, hQ_sum⟩

/-- **Unified prime-power divisor descent**: over a global function field `F / \kappa` with a
degree-one place `P_\infty`, if `Z, v ∈ F(\mu_m)` satisfy `∏ j : Fin r, (Z + a j) = v ^ q` for
distinct primes `r ≠ q` with `q \nmid h_{F(\mu_m)}`, `Z \in A \setminus \bar{\kappa}`, and pairwise
distinct constants `a j ∈ \kappa(\mu_m)`, then each factor `Z + a j` is the `q`-th power of an
element of `A = \mathcal{O}_F · \bar{\kappa}`. -/
theorem exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow [Finite k]
    (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    {m r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hrq : r ≠ q)
    (hq_ndvd : ¬ q ∣ cyclotomicClassNumber hF m)
    {Z v : cycExtField k F m}
    (hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf)
    (hZ_nconst : (Z : constExtField k F) ∉
      Set.range (algebraMap (constClosure k F) (constExtField k F)))
    {a : Fin r → kappaCyclotomic k F m} (ha_inj : Function.Injective a)
    (hprod : ∏ j : Fin r, (Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) =
      v ^ q) :
    ∀ j : Fin r, ∃ α : constExtField k F, α ∈ extRingOfIntegers k F P_inf ∧
      (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F m) (constExtField k F) (a j) = α ^ q := by
  classical
  have hE_ff : IsFunctionField (kappaCyclotomic k F m) (cycExtField k F m) :=
    isFunctionField_cycExtField hF m
  have hex_E : IsIntegrallyClosedIn (kappaCyclotomic k F m) (cycExtField k F m) :=
    isIntegrallyClosedIn_kappaCyclotomic_cycExtField hP_inf m
  let w : Fin r → cycExtField k F m :=
    fun j ↦ Z + algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)
  have hw0 : ∀ j : Fin r, w j ≠ 0 := by
    intro j hwj
    apply hZ_nconst
    refine ⟨(-a j : kappaCyclotomic k F m), ?_⟩
    have hZ_eq : Z = algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (-a j) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hwj
    have hcoe := congrArg (algebraMap (cycExtField k F m) (constExtField k F)) hZ_eq
    rw [← IsScalarTower.algebraMap_apply (kappaCyclotomic k F m) (cycExtField k F m)
        (constExtField k F),
      IsScalarTower.algebraMap_apply (kappaCyclotomic k F m) (constClosure k F)
        (constExtField k F)] at hcoe
    exact hcoe.symm
  have hq_dvd_ord : ∀ (j : Fin r) (Q : Place (kappaCyclotomic k F m) (cycExtField k F m)),
      (q : ℤ) ∣ Q.ord (w j) := by
    intro j Q
    by_cases hQP : Q = infPlaceCycExt hF hP_inf m
    · rw [hQP]
      exact ord_infPlaceCycExt_dvd_of_prod_eq_pow hF hP_inf hr hq hrq hZA hZ_nconst hw0 hprod j
    · exact ord_finite_place_dvd_of_prod_eq_pow hF hP_inf hZA ha_inj hw0 hprod hQP j
  intro j
  let w_u : (cycExtField k F m)ˣ := Units.mk0 (w j) (hw0 j)
  let D : Divisor (kappaCyclotomic k F m) (cycExtField k F m) :=
    Finsupp.mapRange (· / (q : ℤ)) (Int.zero_ediv _) (Divisor.principal hE_ff w_u)
  have hqD : (q : ℕ) • D = Divisor.principal hE_ff w_u := by
    ext Q
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul]
    have hD : D.coeff Q = Q.ord (w j) / (q : ℤ) := by
      change (Finsupp.mapRange (· / (q : ℤ)) (Int.zero_ediv _)
        (Divisor.principal hE_ff w_u)) Q = _
      rw [Finsupp.mapRange_apply]
      change (Divisor.principal hE_ff w_u).coeff Q / (q : ℤ) = _
      rw [Divisor.coeff_principal, Units.val_mk0]
    rw [hD, Divisor.coeff_principal, Units.val_mk0]
    exact Int.mul_ediv_cancel' (hq_dvd_ord j Q)
  have hdegD : Divisor.degree D = 0 := by
    have hdeg_q : (q : ℤ) * Divisor.degree D = 0 := by
      calc (q : ℤ) * Divisor.degree D = Divisor.degree ((q : ℕ) • D) := by
            rw [map_nsmul, nsmul_eq_mul]
        _ = Divisor.degree (Divisor.principal hE_ff w_u) := by rw [hqD]
        _ = 0 := Divisor.degree_principal hE_ff w_u
    exact (mul_eq_zero.mp hdeg_q).resolve_left (by exact_mod_cast hq.ne_zero)
  let c : (Divisor.degreeClass hE_ff).ker :=
    ⟨(Place.orderSystem hE_ff).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdegD]⟩
  have hqc : (q : ℕ) • c = 0 := by
    apply Subtype.ext
    change (q : ℕ) • (Place.orderSystem hE_ff).divisorClass D = 0
    rw [← map_nsmul, hqD, Divisor.divisorClass_eq_zero_iff]
    exact ⟨w_u, rfl⟩
  have hord_dvd_q : addOrderOf c ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hqc
  have hord_dvd_h : addOrderOf c ∣ cyclotomicClassNumber hF m := by
    rw [cyclotomicClassNumber_def, Divisor.classNumber_def]
    exact addOrderOf_dvd_natCard c
  have hord_eq_one : addOrderOf c = 1 :=
    (Nat.Prime.eq_one_or_self_of_dvd hq _ hord_dvd_q).resolve_right fun hqeq ↦
      hq_ndvd (hqeq ▸ hord_dvd_h)
  have hc0 : c = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hord_eq_one
  have hclass0 : (Place.orderSystem hE_ff).divisorClass D = 0 := congrArg Subtype.val hc0
  obtain ⟨γ, hγ⟩ := (Divisor.divisorClass_eq_zero_iff hE_ff).mp hclass0
  have hprin_eq : Divisor.principal hE_ff w_u = Divisor.principal hE_ff (γ ^ q) := by
    rw [← zpow_natCast γ q, Divisor.principal_zpow, hγ, natCast_zsmul, hqD]
  obtain ⟨u, hu⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hE_ff hex_E hprin_eq
  obtain ⟨vu, hvu⟩ := IsAlgClosed.exists_pow_nat_eq (u : constClosure k F) hq.pos
  let α : constExtField k F :=
    algebraMap (constClosure k F) (constExtField k F) vu * (γ : constExtField k F)
  have hα_pow : (Z : constExtField k F) +
      algebraMap (kappaCyclotomic k F m) (constExtField k F) (a j) = α ^ q := by
    have hcoe := congrArg (algebraMap (cycExtField k F m) (constExtField k F)) hu
    change (Z : constExtField k F) +
        algebraMap (cycExtField k F m) (constExtField k F)
          (algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (a j)) =
      algebraMap (cycExtField k F m) (constExtField k F)
        (algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (u : kappaCyclotomic k F m)) *
      ((γ : constExtField k F) ^ q) at hcoe
    simp_rw [← IsScalarTower.algebraMap_apply (kappaCyclotomic k F m) (cycExtField k F m)
      (constExtField k F)] at hcoe
    have hu_coe :
        algebraMap (kappaCyclotomic k F m) (constExtField k F) (u : kappaCyclotomic k F m) =
        algebraMap (constClosure k F) (constExtField k F) (u : constClosure k F) := by
      rw [IsScalarTower.algebraMap_apply (kappaCyclotomic k F m) (constClosure k F)
        (constExtField k F)]
      rfl
    rw [hu_coe, ← hvu, map_pow, ← mul_pow] at hcoe
    exact hcoe
  have hw_memA : (Z : constExtField k F) +
      algebraMap (kappaCyclotomic k F m) (constExtField k F) (a j) ∈
      extRingOfIntegers k F P_inf := by
    refine add_mem hZA ?_
    rw [IsScalarTower.algebraMap_apply (kappaCyclotomic k F m) (constClosure k F)
      (constExtField k F)]
    exact Subalgebra.algebraMap_mem _ _
  have hα_memA : α ∈ extRingOfIntegers k F P_inf := by
    rw [mem_extRingOfIntegers_iff_forall_ord_nonneg hF hP_inf]
    intro Q' hQ'ne
    have hQ'w : 0 ≤ Q'.ord ((Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F m) (constExtField k F) (a j)) :=
      (mem_extRingOfIntegers_iff_forall_ord_nonneg hF hP_inf).mp hw_memA Q' hQ'ne
    rw [hα_pow, Q'.ord_pow] at hQ'w
    exact nonneg_of_mul_nonneg_right hQ'w (by exact_mod_cast hq.pos)
  exact ⟨α, hα_memA, hα_pow⟩

end PrimePowerDescent

end Papers.arxiv_2206_14027
