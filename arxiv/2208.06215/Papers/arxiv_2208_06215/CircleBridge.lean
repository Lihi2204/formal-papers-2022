module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactAbelianHardy
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.RepresentationTheory.Compact.Circle

import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Circle Hardy Bridge between `Circle` and `UnitAddCircle`

This module establishes the isometric bridge between the compact abelian Hardy spaces on `Circle`
(`CompactAbelianHardy.HardySpace Circle` and `CompactAbelianHardy.NegHardySpace Circle` with
normalized Haar probability measure `TauCeti.haarProb Circle`) and the unit additive circle Hardy
spaces on `UnitAddCircle` (`TauCeti.HardySpace` and `↥TauCeti.hardySubmoduleᗮ` with
`AddCircle.haarAddCircle (T := 1)`), proved under standard Lean axioms:

1. **Scoped order on `PontryaginDual Circle`**: the multiplicative group equivalence
   `zpowIntEquiv : Multiplicative ℤ ≃* PontryaginDual Circle` and the scoped instances
   `instLinearOrderPontryaginDualCircle` and `instIsOrderedMonoidPontryaginDualCircle`, together
   with `zpowHom_one_isLeast_strictPosCone`, `circlePosChar`, and `circleStrictChar`.
2. **Measure-preserving circle identification**: `measurePreserving_toCircle`, the inverse
   homeomorphism `circleToUnitAddCircle`, and the isometric equivalences `circleL2Equiv`,
   `circleHardyEquiv`, and `circleNegHardyEquiv`.
3. **Flip operator and holomorphic/anti-holomorphic extensions**: the involutive unitary flip
   `circleFlipL2` (`(J f)(z) = star (z : ℂ) * f z⁻¹`), its restriction `circleFlip` compatible
   with `TauCeti.hardyFlip`, and the disk/anti-disk extensions `circleDiskFunction` and
   `circleAntiDiskFunction`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2208_06215

/-! ### 1. Scoped Order on `PontryaginDual Circle` -/

section ScopedOrder

/-- Multiplicative equivalence between `Multiplicative ℤ` and `PontryaginDual Circle`, obtained
from `PontryaginDual.zpowEquiv`. -/
def zpowIntEquiv : Multiplicative ℤ ≃* PontryaginDual Circle :=
  PontryaginDual.zpowEquiv.toMulEquiv

/-- Definitional unfolding of `zpowIntEquiv`. -/
theorem zpowIntEquiv_def : zpowIntEquiv = PontryaginDual.zpowEquiv.toMulEquiv := by rfl

/-- Evaluation of `zpowIntEquiv` in terms of `PontryaginDual.zpowHom`. -/
@[simp]
theorem zpowIntEquiv_apply (m : Multiplicative ℤ) :
    zpowIntEquiv m = PontryaginDual.zpowHom (Multiplicative.toAdd m) :=
  PontryaginDual.ext fun z ↦ by
    change (PontryaginDual.zpowEquiv m z : Circle) =
      PontryaginDual.zpowHom (Multiplicative.toAdd m) z
    rw [PontryaginDual.zpowEquiv_apply, PontryaginDual.zpowHom_apply]

/-- `zpowIntEquiv` sends `Multiplicative.ofAdd k` to `PontryaginDual.zpowHom k`. -/
theorem zpowIntEquiv_ofAdd (k : ℤ) :
    zpowIntEquiv (Multiplicative.ofAdd k) = PontryaginDual.zpowHom k := by simp

/-- The inverse of `zpowIntEquiv` sends `PontryaginDual.zpowHom k` to `Multiplicative.ofAdd k`. -/
@[simp]
theorem zpowIntEquiv_symm_zpowHom (k : ℤ) :
    zpowIntEquiv.symm (PontryaginDual.zpowHom k) = Multiplicative.ofAdd k :=
  zpowIntEquiv.symm_apply_eq.mpr (zpowIntEquiv_ofAdd k).symm

/-- Reconstructing a character from its `zpowIntEquiv.symm` exponent recovers it as a `zpowHom`. -/
@[simp]
theorem zpowHom_toAdd_zpowIntEquiv_symm (χ : PontryaginDual Circle) :
    PontryaginDual.zpowHom (Multiplicative.toAdd (zpowIntEquiv.symm χ)) = χ := by
  rw [← zpowIntEquiv_apply, zpowIntEquiv.apply_symm_apply]

/-- Scoped linear order on `PontryaginDual Circle` transported from `ℤ` via `zpowEquiv`. -/
scoped instance instLinearOrderPontryaginDualCircle :
    LinearOrder (PontryaginDual Circle) :=
  LinearOrder.lift'
    (fun χ : PontryaginDual Circle ↦ Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm χ))
    (Multiplicative.toAdd.injective.comp PontryaginDual.zpowEquiv.symm.injective)

/-- Scoped ordered-monoid structure on `PontryaginDual Circle`. -/
scoped instance instIsOrderedMonoidPontryaginDualCircle :
    IsOrderedMonoid (PontryaginDual Circle) where
  mul_le_mul_left a b hab c := by
    change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (a * c)) ≤
      Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (b * c))
    change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm a) ≤
      Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm b) at hab
    simp only [map_mul, toAdd_mul]
    exact add_le_add hab le_rfl

end ScopedOrder

open scoped Papers.arxiv_2208_06215

section OrderLemmas

private lemma toAdd_zpowEquiv_symm_zpowHom (k : ℤ) :
    Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom k)) = k := by
  change Multiplicative.toAdd (zpowIntEquiv.symm (PontryaginDual.zpowHom k)) = k
  rw [zpowIntEquiv_symm_zpowHom, toAdd_ofAdd]

/-- Order comparison on `PontryaginDual.zpowHom` agrees with integer order. -/
@[simp]
theorem zpowHom_le_zpowHom_iff (m n : ℤ) :
    PontryaginDual.zpowHom m ≤ PontryaginDual.zpowHom n ↔ m ≤ n := by
  change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom m)) ≤
    Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom n)) ↔ m ≤ n
  rw [toAdd_zpowEquiv_symm_zpowHom, toAdd_zpowEquiv_symm_zpowHom]

/-- Strict order comparison on `PontryaginDual.zpowHom` agrees with integer strict order. -/
@[simp]
theorem zpowHom_lt_zpowHom_iff (m n : ℤ) :
    PontryaginDual.zpowHom m < PontryaginDual.zpowHom n ↔ m < n := by
  rw [lt_iff_le_not_ge, zpowHom_le_zpowHom_iff, zpowHom_le_zpowHom_iff, ← lt_iff_le_not_ge]

/-- `1 ≤ zpowHom n` holds iff `0 ≤ n`. -/
@[simp]
theorem one_le_zpowHom_iff (n : ℤ) :
    (1 : PontryaginDual Circle) ≤ PontryaginDual.zpowHom n ↔ 0 ≤ n := by
  rw [← PontryaginDual.zpowHom_zero, zpowHom_le_zpowHom_iff]

/-- `1 < zpowHom n` holds iff `0 < n`. -/
@[simp]
theorem one_lt_zpowHom_iff (n : ℤ) :
    (1 : PontryaginDual Circle) < PontryaginDual.zpowHom n ↔ 0 < n := by
  rw [← PontryaginDual.zpowHom_zero, zpowHom_lt_zpowHom_iff]

/-- `zpowHom n < 1` holds iff `n < 0`. -/
@[simp]
theorem zpowHom_lt_one_iff (n : ℤ) :
    PontryaginDual.zpowHom n < (1 : PontryaginDual Circle) ↔ n < 0 := by
  rw [← PontryaginDual.zpowHom_zero, zpowHom_lt_zpowHom_iff]

/-- `zpowHom n ≤ 1` holds iff `n ≤ 0`. -/
@[simp]
theorem zpowHom_le_one_iff (n : ℤ) :
    PontryaginDual.zpowHom n ≤ (1 : PontryaginDual Circle) ↔ n ≤ 0 := by
  rw [← PontryaginDual.zpowHom_zero, zpowHom_le_zpowHom_iff]

/-- `PontryaginDual.zpowHom 1` is the least element of
`CompactAbelianHardy.strictPosCone Circle`. -/
theorem zpowHom_one_isLeast_strictPosCone :
    IsLeast (CompactAbelianHardy.strictPosCone Circle) (PontryaginDual.zpowHom 1) := by
  refine ⟨?_, fun χ hχ ↦ ?_⟩
  · rw [CompactAbelianHardy.mem_strictPosCone_iff, one_lt_zpowHom_iff]
    exact zero_lt_one
  · rw [CompactAbelianHardy.mem_strictPosCone_iff] at hχ
    obtain ⟨k, rfl⟩ := PontryaginDual.surjective_zpowHom χ
    rw [one_lt_zpowHom_iff] at hχ
    rw [zpowHom_le_zpowHom_iff]
    omega

/-- The `k`-th nonnegative character `z ↦ z ^ (k : ℤ)` in
`CompactAbelianHardy.positiveCone Circle`. -/
def circlePosChar (k : ℕ) : CompactAbelianHardy.positiveCone Circle :=
  ⟨PontryaginDual.zpowHom (k : ℤ),
    (CompactAbelianHardy.mem_positiveCone_iff Circle _).mpr
      ((one_le_zpowHom_iff _).mpr (Int.natCast_nonneg k))⟩

/-- Definitional unfolding of `circlePosChar`. -/
theorem circlePosChar_def (k : ℕ) :
    circlePosChar k = ⟨PontryaginDual.zpowHom (k : ℤ),
      (CompactAbelianHardy.mem_positiveCone_iff Circle _).mpr
        ((one_le_zpowHom_iff _).mpr (Int.natCast_nonneg k))⟩ := by rfl

/-- Coercion of `circlePosChar k` to `PontryaginDual Circle`. -/
@[simp]
theorem coe_circlePosChar (k : ℕ) :
    (circlePosChar k : PontryaginDual Circle) = PontryaginDual.zpowHom (k : ℤ) := by rfl

/-- `circlePosChar` is injective. -/
theorem circlePosChar_injective : Function.Injective circlePosChar := fun k₁ k₂ h ↦ by
  have hk := congrArg Subtype.val h
  rw [coe_circlePosChar, coe_circlePosChar] at hk
  exact Int.ofNat.inj (PontryaginDual.zpowHom_injective hk)

/-- `circlePosChar` is surjective onto `CompactAbelianHardy.positiveCone Circle`. -/
theorem circlePosChar_surjective : Function.Surjective circlePosChar := by
  rintro ⟨χ, hχ⟩
  obtain ⟨m, rfl⟩ := PontryaginDual.surjective_zpowHom χ
  rw [CompactAbelianHardy.mem_positiveCone_iff, one_le_zpowHom_iff] at hχ
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hχ
  exact ⟨k, Subtype.ext rfl⟩

/-- `circlePosChar` is bijective onto `CompactAbelianHardy.positiveCone Circle`. -/
theorem circlePosChar_bijective : Function.Bijective circlePosChar :=
  ⟨circlePosChar_injective, circlePosChar_surjective⟩

/-- Bijection between `ℕ` and `CompactAbelianHardy.positiveCone Circle`. -/
def circlePosCharEquiv : ℕ ≃ CompactAbelianHardy.positiveCone Circle :=
  Equiv.ofBijective circlePosChar circlePosChar_bijective

/-- Application of `circlePosCharEquiv`. -/
@[simp]
theorem circlePosCharEquiv_apply (k : ℕ) : circlePosCharEquiv k = circlePosChar k := by rfl

/-- The `(n + 1)`-st strictly positive character `z ↦ z ^ ((n : ℤ) + 1)` on `Circle`. -/
def circleStrictChar (n : ℕ) : {ξ : PontryaginDual Circle // 1 < ξ} :=
  ⟨PontryaginDual.zpowHom ((n : ℤ) + 1), (one_lt_zpowHom_iff _).mpr (by omega)⟩

/-- Definitional unfolding of `circleStrictChar`. -/
theorem circleStrictChar_def (n : ℕ) :
    circleStrictChar n =
      ⟨PontryaginDual.zpowHom ((n : ℤ) + 1), (one_lt_zpowHom_iff _).mpr (by omega)⟩ := by rfl

/-- Coercion of `circleStrictChar n` to `PontryaginDual Circle`. -/
@[simp]
theorem coe_circleStrictChar (n : ℕ) :
    (circleStrictChar n : PontryaginDual Circle) = PontryaginDual.zpowHom ((n : ℤ) + 1) := by rfl

/-- `circleStrictChar` is injective. -/
theorem circleStrictChar_injective : Function.Injective circleStrictChar := fun n₁ n₂ h ↦ by
  have hn := congrArg Subtype.val h
  rw [coe_circleStrictChar, coe_circleStrictChar] at hn
  have h1 := PontryaginDual.zpowHom_injective hn
  omega

/-- `circleStrictChar` is surjective onto `{ξ : PontryaginDual Circle // 1 < ξ}`. -/
theorem circleStrictChar_surjective : Function.Surjective circleStrictChar := by
  rintro ⟨ξ, hξ⟩
  obtain ⟨m, rfl⟩ := PontryaginDual.surjective_zpowHom ξ
  rw [one_lt_zpowHom_iff] at hξ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
  refine ⟨n, Subtype.ext ?_⟩
  rw [coe_circleStrictChar, show (n : ℤ) + 1 = m by omega]

/-- `circleStrictChar` is bijective onto `{ξ : PontryaginDual Circle // 1 < ξ}`. -/
theorem circleStrictChar_bijective : Function.Bijective circleStrictChar :=
  ⟨circleStrictChar_injective, circleStrictChar_surjective⟩

/-- Bijection between `ℕ` and `{ξ : PontryaginDual Circle // 1 < ξ}`. -/
def circleStrictCharEquiv : ℕ ≃ {ξ : PontryaginDual Circle // 1 < ξ} :=
  Equiv.ofBijective circleStrictChar circleStrictChar_bijective

/-- Application of `circleStrictCharEquiv`. -/
@[simp]
theorem circleStrictCharEquiv_apply (n : ℕ) :
    circleStrictCharEquiv n = circleStrictChar n := by rfl

end OrderLemmas

/-! ### 2. Measure-Preserving Circle ↔ UnitAddCircle Bridge -/

section MeasureAndLpBridge

/-- `AddCircle.toCircle : UnitAddCircle → Circle` is surjective. -/
theorem surjective_toCircle :
    Function.Surjective (AddCircle.toCircle : UnitAddCircle → Circle) := by
  intro z
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  exact ⟨t, (AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero t).symm.trans ht⟩

/-- Homeomorphism `UnitAddCircle ≃ₜ Circle` whose forward map is `AddCircle.toCircle`. -/
def unitAddCircleHomeomorphCircle : UnitAddCircle ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (AddCircle.toCircle : UnitAddCircle → Circle)
      ⟨AddCircle.injective_toCircle one_ne_zero, surjective_toCircle⟩)
    AddCircle.continuous_toCircle

/-- Forward evaluation of `unitAddCircleHomeomorphCircle`. -/
@[simp]
theorem unitAddCircleHomeomorphCircle_apply (t : UnitAddCircle) :
    unitAddCircleHomeomorphCircle t = AddCircle.toCircle t := by rfl

/-- Inverse homeomorphism `Circle → UnitAddCircle` to `AddCircle.toCircle`. -/
def circleToUnitAddCircle : Circle → UnitAddCircle :=
  unitAddCircleHomeomorphCircle.symm

/-- Definitional unfolding of `circleToUnitAddCircle`. -/
theorem circleToUnitAddCircle_def :
    circleToUnitAddCircle = unitAddCircleHomeomorphCircle.symm := by rfl

/-- `circleToUnitAddCircle` is continuous. -/
theorem continuous_circleToUnitAddCircle : Continuous circleToUnitAddCircle :=
  unitAddCircleHomeomorphCircle.continuous_invFun

/-- `circleToUnitAddCircle` is measurable. -/
theorem measurable_circleToUnitAddCircle : Measurable circleToUnitAddCircle :=
  continuous_circleToUnitAddCircle.measurable

/-- `circleToUnitAddCircle` is a right inverse of `AddCircle.toCircle`. -/
@[simp]
theorem toCircle_circleToUnitAddCircle (z : Circle) :
    AddCircle.toCircle (circleToUnitAddCircle z) = z := by
  rw [circleToUnitAddCircle_def, ← unitAddCircleHomeomorphCircle_apply]
  exact unitAddCircleHomeomorphCircle.apply_symm_apply z

/-- `circleToUnitAddCircle` is a left inverse of `AddCircle.toCircle`. -/
@[simp]
theorem circleToUnitAddCircle_toCircle (t : UnitAddCircle) :
    circleToUnitAddCircle (AddCircle.toCircle t) = t := by
  rw [circleToUnitAddCircle_def, ← unitAddCircleHomeomorphCircle_apply]
  exact unitAddCircleHomeomorphCircle.symm_apply_apply t

/-- `circleToUnitAddCircle` sends `1` to `0`. -/
@[simp]
theorem circleToUnitAddCircle_one : circleToUnitAddCircle (1 : Circle) = 0 := by
  rw [← AddCircle.toCircle_zero (T := (1 : ℝ)), circleToUnitAddCircle_toCircle]

/-- `circleToUnitAddCircle` sends multiplication to addition. -/
@[simp]
theorem circleToUnitAddCircle_mul (z w : Circle) :
    circleToUnitAddCircle (z * w) = circleToUnitAddCircle z + circleToUnitAddCircle w := by
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  rw [AddCircle.toCircle_add, toCircle_circleToUnitAddCircle, toCircle_circleToUnitAddCircle,
    toCircle_circleToUnitAddCircle]

/-- `circleToUnitAddCircle` sends inversion to negation. -/
@[simp]
theorem circleToUnitAddCircle_inv (z : Circle) :
    circleToUnitAddCircle z⁻¹ = -circleToUnitAddCircle z := by
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  rw [AddCircle.toCircle_neg, toCircle_circleToUnitAddCircle, toCircle_circleToUnitAddCircle]

/-- `AddCircle.toCircle` is measure-preserving between `AddCircle.haarAddCircle (T := 1)` and
`TauCeti.haarProb Circle`. -/
theorem measurePreserving_toCircle :
    MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle)
      (AddCircle.haarAddCircle (T := 1)) (TauCeti.haarProb Circle) := by
  refine ⟨AddCircle.continuous_toCircle.measurable, ?_⟩
  let μ : Measure Circle :=
    Measure.map (AddCircle.toCircle : UnitAddCircle → Circle) (AddCircle.haarAddCircle (T := 1))
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hleft : Measure.IsMulLeftInvariant μ := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, rfl⟩ := surjective_toCircle z
    have hmeas_mul : Measurable (fun x : Circle ↦ AddCircle.toCircle a * x) :=
      (continuous_const.mul continuous_id).measurable
    have hmeas_add : Measurable (fun t : UnitAddCircle ↦ a + t) :=
      (continuous_const.add continuous_id).measurable
    have hcomp :
        ((fun x : Circle ↦ AddCircle.toCircle a * x) ∘
            (AddCircle.toCircle : UnitAddCircle → Circle)) =
          (AddCircle.toCircle : UnitAddCircle → Circle) ∘ (fun t ↦ a + t) := by
      funext t; exact (AddCircle.toCircle_add a t).symm
    dsimp [μ]
    rw [Measure.map_map hmeas_mul AddCircle.continuous_toCircle.measurable, hcomp,
      ← Measure.map_map AddCircle.continuous_toCircle.measurable hmeas_add,
      map_add_left_eq_self]
  have hopen : Measure.IsOpenPosMeasure μ := by
    refine ⟨fun U hU hne ↦ ?_⟩
    rw [Measure.map_apply AddCircle.continuous_toCircle.measurable hU.measurableSet]
    obtain ⟨z, hz⟩ := hne
    obtain ⟨t, rfl⟩ := surjective_toCircle z
    exact ((hU.preimage AddCircle.continuous_toCircle).measure_pos
      (AddCircle.haarAddCircle (T := 1)) ⟨t, hz⟩).ne'
  have hhaar : μ.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (TauCeti.haarProb Circle)

/-- `circleToUnitAddCircle` is measure-preserving between `TauCeti.haarProb Circle` and
`AddCircle.haarAddCircle (T := 1)`. -/
theorem measurePreserving_circleToUnitAddCircle :
    MeasurePreserving circleToUnitAddCircle
      (TauCeti.haarProb Circle) (AddCircle.haarAddCircle (T := 1)) := by
  refine ⟨measurable_circleToUnitAddCircle, ?_⟩
  rw [← measurePreserving_toCircle.map_eq,
    Measure.map_map measurable_circleToUnitAddCircle AddCircle.continuous_toCircle.measurable]
  have hid : (circleToUnitAddCircle ∘ (AddCircle.toCircle : UnitAddCircle → Circle)) = id := by
    funext t; exact circleToUnitAddCircle_toCircle t
  rw [hid, Measure.map_id]

/-- Isometric equivalence `L²(Circle, haarProb Circle) ≃ₗᵢ[ℂ] L²(UnitAddCircle, haarAddCircle)`
induced by precomposition with `AddCircle.toCircle`. -/
def circleL2Equiv :
    Lp ℂ 2 (TauCeti.haarProb Circle) ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_toCircle
    measurePreserving_circleToUnitAddCircle (Eventually.of_forall toCircle_circleToUnitAddCircle)

/-- Definitional unfolding of `circleL2Equiv`. -/
theorem circleL2Equiv_def :
    circleL2Equiv = Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_toCircle
      measurePreserving_circleToUnitAddCircle
      (Eventually.of_forall toCircle_circleToUnitAddCircle) := by rfl

/-- Almost-everywhere representative of `circleL2Equiv f`. -/
theorem coeFn_circleL2Equiv (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    (circleL2Equiv f : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ f (AddCircle.toCircle t) := by
  rw [circleL2Equiv_def]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f

/-- Almost-everywhere representative of `circleL2Equiv.symm g`. -/
theorem coeFn_circleL2Equiv_symm (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (circleL2Equiv.symm g : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z ↦ g (circleToUnitAddCircle z) := by
  rw [circleL2Equiv_def]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ g

/-- `circleL2Equiv` sends the character `PontryaginDual.toLp (zpowHom k)` to `fourierBasis k`. -/
@[simp]
theorem circleL2Equiv_toLp_zpowHom (k : ℤ) :
    circleL2Equiv (PontryaginDual.toLp (PontryaginDual.zpowHom k)) = fourierBasis (T := 1) k := by
  let F : C(Circle, ℂ) := PontryaginDual.toContinuousMap (PontryaginDual.zpowHom k)
  let φ : C(UnitAddCircle, Circle) := ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩
  have hcomp : F.comp φ = fourier (T := 1) k := ContinuousMap.ext fun t ↦ by
    rw [ContinuousMap.comp_apply]
    change (F (AddCircle.toCircle t) : ℂ) = fourier (T := 1) k t
    dsimp only [F]
    rw [PontryaginDual.toContinuousMap_apply, PontryaginDual.zpowHom_apply,
      ← AddCircle.toCircle_zsmul, fourier_apply]
  have happ : circleL2Equiv (PontryaginDual.toLp (PontryaginDual.zpowHom k)) =
      Lp.compMeasurePreserving (φ : UnitAddCircle → Circle) measurePreserving_toCircle
        (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ F) := by
    rw [circleL2Equiv_def, PontryaginDual.toLp_def]
    exact Lp.compMeasurePreservingₗᵢEquiv_apply ℂ measurePreserving_toCircle
      measurePreserving_circleToUnitAddCircle _ _
  rw [happ, Lp.compMeasurePreserving_toLp ℂ F φ measurePreserving_toCircle, hcomp, coe_fourierBasis]

/-- `circleL2Equiv.symm` sends `fourierLp (T := 1) 2 k` to `PontryaginDual.toLp (zpowHom k)`. -/
@[simp]
theorem circleL2Equiv_symm_fourierLp (k : ℤ) :
    circleL2Equiv.symm (fourierLp (T := 1) 2 k) =
      PontryaginDual.toLp (PontryaginDual.zpowHom k) :=
  (circleL2Equiv.symm_apply_eq).mpr <| by
    rw [circleL2Equiv_toLp_zpowHom, coe_fourierBasis]

/-- `circleL2Equiv.symm` sends `fourierBasis k` to `PontryaginDual.toLp (zpowHom k)`. -/
theorem circleL2Equiv_symm_fourierBasis (k : ℤ) :
    circleL2Equiv.symm (fourierBasis (T := 1) k) =
      PontryaginDual.toLp (PontryaginDual.zpowHom k) :=
  (circleL2Equiv.symm_apply_eq).mpr (circleL2Equiv_toLp_zpowHom k).symm

/-- `circleL2Equiv` preserves Fourier coefficients indexed by `ℤ`. -/
@[simp]
theorem fourierCoeff_circleL2Equiv (f : Lp ℂ 2 (TauCeti.haarProb Circle)) (k : ℤ) :
    fourierCoeff (circleL2Equiv f : UnitAddCircle → ℂ) k =
      PontryaginDual.fourierCoeff (f : Circle → ℂ) (PontryaginDual.zpowHom k) := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, ← circleL2Equiv_toLp_zpowHom k,
    circleL2Equiv.inner_map_map, ← PontryaginDual.coe_hilbertBasis (PontryaginDual.zpowHom k),
    ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply]

/-- `circleL2Equiv` identifies `CompactAbelianHardy.hardySubmodule Circle` with
`TauCeti.hardySubmodule`. -/
theorem circleL2Equiv_mem_hardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    circleL2Equiv f ∈ TauCeti.hardySubmodule ↔
      f ∈ CompactAbelianHardy.hardySubmodule Circle := by
  rw [TauCeti.mem_hardySubmodule_iff, CompactAbelianHardy.mem_hardySubmodule_iff]
  constructor
  · intro hf χ hχ
    obtain ⟨k, rfl⟩ := PontryaginDual.surjective_zpowHom χ
    rw [zpowHom_lt_one_iff] at hχ
    rw [← fourierCoeff_circleL2Equiv]
    exact hf k hχ
  · intro hf k hk
    rw [fourierCoeff_circleL2Equiv]
    exact hf (PontryaginDual.zpowHom k) ((zpowHom_lt_one_iff k).mpr hk)

/-- `circleL2Equiv` identifies `CompactAbelianHardy.negHardySubmodule Circle` with
`TauCeti.hardySubmoduleᗮ`. -/
theorem circleL2Equiv_mem_negHardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    circleL2Equiv f ∈ TauCeti.hardySubmoduleᗮ ↔
      f ∈ CompactAbelianHardy.negHardySubmodule Circle := by
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff, CompactAbelianHardy.mem_negHardySubmodule_iff]
  constructor
  · intro hf χ hχ
    obtain ⟨k, rfl⟩ := PontryaginDual.surjective_zpowHom χ
    rw [one_le_zpowHom_iff] at hχ
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hχ
    rw [← fourierCoeff_circleL2Equiv]
    exact hf n
  · intro hf n
    rw [fourierCoeff_circleL2Equiv]
    exact hf (PontryaginDual.zpowHom (n : ℤ)) ((one_le_zpowHom_iff _).mpr (Int.natCast_nonneg n))

/-- Isometric equivalence `CompactAbelianHardy.HardySpace Circle ≃ₗᵢ[ℂ] TauCeti.HardySpace`. -/
def circleHardyEquiv : CompactAbelianHardy.HardySpace Circle ≃ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun f := ⟨circleL2Equiv f.1, (circleL2Equiv_mem_hardySubmodule_iff f.1).mpr f.2⟩
  invFun f := ⟨circleL2Equiv.symm f.1, (circleL2Equiv_mem_hardySubmodule_iff (circleL2Equiv.symm
    f.1)).mp (by simpa only [LinearIsometryEquiv.apply_symm_apply] using f.2)⟩
  left_inv f := Subtype.ext (circleL2Equiv.left_inv f.1)
  right_inv f := Subtype.ext (circleL2Equiv.right_inv f.1)
  map_add' f₁ f₂ := Subtype.ext (circleL2Equiv.map_add f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (circleL2Equiv.map_smul c f.1)
  norm_map' f := circleL2Equiv.norm_map f.1

/-- Ambient `L²` coercion of `circleHardyEquiv f`. -/
@[simp]
theorem coe_circleHardyEquiv (f : CompactAbelianHardy.HardySpace Circle) :
    ((circleHardyEquiv f : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      circleL2Equiv (f : Lp ℂ 2 (TauCeti.haarProb Circle)) := by
  rfl

/-- Ambient `L²` coercion of `circleHardyEquiv.symm f`. -/
@[simp]
theorem coe_circleHardyEquiv_symm (f : TauCeti.HardySpace) :
    ((circleHardyEquiv.symm f : CompactAbelianHardy.HardySpace Circle) :
        Lp ℂ 2 (TauCeti.haarProb Circle)) =
      circleL2Equiv.symm (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  rfl

/-- `circleHardyEquiv` sends the `k`-th Hardy basis vector of `Circle` to `TauCeti.hardyBasis k`. -/
@[simp]
theorem circleHardyEquiv_circlePosBasis (k : ℕ) :
    circleHardyEquiv (CompactAbelianHardy.hardyBasis Circle (circlePosChar k)) =
      TauCeti.hardyBasis k := by
  apply Subtype.ext
  rw [coe_circleHardyEquiv, CompactAbelianHardy.coe_hardyBasis, coe_circlePosChar,
    circleL2Equiv_toLp_zpowHom, TauCeti.coe_hardyBasis]

/-- `circleHardyEquiv.symm` sends `TauCeti.hardyBasis k` to the `k`-th Hardy basis vector of
`Circle`. -/
@[simp]
theorem circleHardyEquiv_symm_hardyBasis (k : ℕ) :
    circleHardyEquiv.symm (TauCeti.hardyBasis k) =
      CompactAbelianHardy.hardyBasis Circle (circlePosChar k) :=
  (circleHardyEquiv.symm_apply_eq).mpr (circleHardyEquiv_circlePosBasis k).symm

/-- `circleHardyEquiv` preserves Hardy basis coordinates. -/
@[simp]
theorem hardyBasis_repr_circleHardyEquiv (f : CompactAbelianHardy.HardySpace Circle) (k : ℕ) :
    TauCeti.hardyBasis.repr (circleHardyEquiv f) k =
      (CompactAbelianHardy.hardyBasis Circle).repr f (circlePosChar k) := by
  rw [TauCeti.hardyBasis_repr, coe_circleHardyEquiv, fourierCoeff_circleL2Equiv,
    CompactAbelianHardy.hardyBasis_repr, coe_circlePosChar]

/-- Isometric equivalence
`CompactAbelianHardy.NegHardySpace Circle ≃ₗᵢ[ℂ] ↥TauCeti.hardySubmoduleᗮ`. -/
def circleNegHardyEquiv :
    CompactAbelianHardy.NegHardySpace Circle ≃ₗᵢ[ℂ] ↥TauCeti.hardySubmoduleᗮ where
  toFun g := ⟨circleL2Equiv g.1, (circleL2Equiv_mem_negHardySubmodule_iff g.1).mpr g.2⟩
  invFun g := ⟨circleL2Equiv.symm g.1, (circleL2Equiv_mem_negHardySubmodule_iff
    (circleL2Equiv.symm g.1)).mp (by simpa only [LinearIsometryEquiv.apply_symm_apply] using g.2)⟩
  left_inv g := Subtype.ext (circleL2Equiv.left_inv g.1)
  right_inv g := Subtype.ext (circleL2Equiv.right_inv g.1)
  map_add' g₁ g₂ := Subtype.ext (circleL2Equiv.map_add g₁.1 g₂.1)
  map_smul' c g := Subtype.ext (circleL2Equiv.map_smul c g.1)
  norm_map' g := circleL2Equiv.norm_map g.1

/-- Ambient `L²` coercion of `circleNegHardyEquiv g`. -/
@[simp]
theorem coe_circleNegHardyEquiv (g : CompactAbelianHardy.NegHardySpace Circle) :
    ((circleNegHardyEquiv g : ↥TauCeti.hardySubmoduleᗮ) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      circleL2Equiv (g : Lp ℂ 2 (TauCeti.haarProb Circle)) := by rfl

/-- Ambient `L²` coercion of `circleNegHardyEquiv.symm g`. -/
@[simp]
theorem coe_circleNegHardyEquiv_symm (g : ↥TauCeti.hardySubmoduleᗮ) :
    ((circleNegHardyEquiv.symm g : CompactAbelianHardy.NegHardySpace Circle) :
        Lp ℂ 2 (TauCeti.haarProb Circle)) =
      circleL2Equiv.symm (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by rfl

/-- `circleNegHardyEquiv` sends the `n`-th negative Hardy basis vector of `Circle` to
`TauCeti.negativeHardyBasis n`. -/
@[simp]
theorem circleNegHardyEquiv_circleNegBasis (n : ℕ) :
    circleNegHardyEquiv (CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n)) =
      TauCeti.negativeHardyBasis n := by
  apply Subtype.ext
  rw [coe_circleNegHardyEquiv, CompactAbelianHardy.coe_negHardyBasis, coe_circleStrictChar,
    ← PontryaginDual.zpowHom_neg, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring,
    circleL2Equiv_toLp_zpowHom, TauCeti.coe_negativeHardyBasis]

/-- `circleNegHardyEquiv.symm` sends `TauCeti.negativeHardyBasis n` to the `n`-th negative Hardy
basis vector of `Circle`. -/
@[simp]
theorem circleNegHardyEquiv_symm_negativeHardyBasis (n : ℕ) :
    circleNegHardyEquiv.symm (TauCeti.negativeHardyBasis n) =
      CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n) :=
  (circleNegHardyEquiv.symm_apply_eq).mpr (circleNegHardyEquiv_circleNegBasis n).symm

/-- `circleNegHardyEquiv` preserves negative Hardy basis coordinates. -/
@[simp]
theorem negativeHardyBasis_repr_circleNegHardyEquiv
    (g : CompactAbelianHardy.NegHardySpace Circle) (n : ℕ) :
    TauCeti.negativeHardyBasis.repr (circleNegHardyEquiv g) n =
      (CompactAbelianHardy.negHardyBasis Circle).repr g (circleStrictChar n) := by
  rw [TauCeti.negativeHardyBasis_repr, coe_circleNegHardyEquiv,
    show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring, fourierCoeff_circleL2Equiv,
    CompactAbelianHardy.negHardyBasis_repr, coe_circleStrictChar, PontryaginDual.zpowHom_neg]

end MeasureAndLpBridge

/-! ### 3. Flip Operator $J$ and Disk / Anti-Disk Functions -/

section FlipAndDisk

private def circleInvL2 :
    Lp ℂ 2 (TauCeti.haarProb Circle) ≃ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle))
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle))
    (Eventually.of_forall inv_inv)

private def circleFlipMap :
    Lp ℂ 2 (TauCeti.haarProb Circle) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) :=
  CompactAbelianHardy.bilateralShift (PontryaginDual.zpowHom (-1)) ∘L
    circleInvL2.toLinearIsometry.toContinuousLinearMap

private lemma coeFn_circleFlipMap (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    (circleFlipMap f : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z ↦ star (z : ℂ) * f z⁻¹ := by
  have h1 := CompactAbelianHardy.coeFn_bilateralShift (PontryaginDual.zpowHom (-1)) (circleInvL2 f)
  have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle))
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle))
    (Eventually.of_forall inv_inv) f
  have hflip : (circleFlipMap f : Circle → ℂ) =
      (CompactAbelianHardy.bilateralShift (PontryaginDual.zpowHom (-1)) (circleInvL2 f) :
        Circle → ℂ) := rfl
  have hinv : (circleInvL2 f : Circle → ℂ) =
      (Lp.compMeasurePreservingₗᵢEquiv ℂ
        (Measure.measurePreserving_inv (TauCeti.haarProb Circle))
        (Measure.measurePreserving_inv (TauCeti.haarProb Circle))
        (Eventually.of_forall inv_inv) f : Circle → ℂ) := rfl
  rw [hflip]
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hinv, hz2, PontryaginDual.zpowHom_apply, zpow_neg_one, Circle.coe_inv_eq_conj,
    ← Complex.star_def, Function.comp_apply]

private lemma circleFlipMap_involutive (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    circleFlipMap (circleFlipMap f) = f := by
  apply Lp.ext
  have h1 := coeFn_circleFlipMap (circleFlipMap f)
  have h2 : (fun z : Circle ↦ (circleFlipMap f : Circle → ℂ) z⁻¹) =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ star ((z⁻¹ : Circle) : ℂ) * f (z⁻¹)⁻¹ :=
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_circleFlipMap f)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2, inv_inv, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star, ← mul_assoc]
  have hmul : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    simp [Circle.norm_coe]
  rw [hmul, one_mul]

private lemma norm_circleFlipMap (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    ‖circleFlipMap f‖ = ‖f‖ := by
  dsimp only [circleFlipMap, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [(CompactAbelianHardy.isometry_bilateralShift (G := Circle)
    (PontryaginDual.zpowHom (-1))).norm_map_of_map_zero (map_zero _), circleInvL2.norm_map]

/-- The involutive unitary flip operator $J : L^2(\mathbb{T}) \to L^2(\mathbb{T})$ given by
$(J f)(z) = \overline{z}\, f(\overline{z})$. -/
def circleFlipL2 : Lp ℂ 2 (TauCeti.haarProb Circle) ≃ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) where
  toFun := circleFlipMap
  invFun := circleFlipMap
  left_inv := circleFlipMap_involutive
  right_inv := circleFlipMap_involutive
  map_add' := circleFlipMap.map_add
  map_smul' := circleFlipMap.map_smul
  norm_map' := norm_circleFlipMap

/-- Almost-everywhere representative of `circleFlipL2 f`. -/
theorem coeFn_circleFlipL2 (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    (circleFlipL2 f : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z ↦ star (z : ℂ) * f z⁻¹ :=
  coeFn_circleFlipMap f

/-- `circleFlipL2` is self-inverse (`circleFlipL2.symm = circleFlipL2`). -/
@[simp]
theorem circleFlipL2_symm : circleFlipL2.symm = circleFlipL2 := by rfl

/-- `circleFlipL2` is an involution on $L^2(\mathbb{T})$. -/
@[simp]
theorem circleFlipL2_involutive (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    circleFlipL2 (circleFlipL2 f) = f :=
  circleFlipMap_involutive f

/-- `circleFlipL2` maps `toLp (zpowHom k)` to `toLp (zpowHom (-k - 1))`. -/
@[simp]
theorem circleFlipL2_toLp (k : ℤ) :
    circleFlipL2 (PontryaginDual.toLp (PontryaginDual.zpowHom k)) =
      PontryaginDual.toLp (PontryaginDual.zpowHom (-k - 1)) := by
  apply Lp.ext
  have hinv :
      (fun z : Circle ↦
        (PontryaginDual.toLp (PontryaginDual.zpowHom k) : Circle → ℂ) z⁻¹) =ᵐ[
          TauCeti.haarProb Circle]
        fun z : Circle ↦ ((PontryaginDual.zpowHom k z⁻¹ : Circle) : ℂ) :=
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle)).quasiMeasurePreserving.ae_eq_comp
      (PontryaginDual.coeFn_toLp (PontryaginDual.zpowHom k))
  filter_upwards [coeFn_circleFlipL2 (PontryaginDual.toLp (PontryaginDual.zpowHom k)), hinv,
    PontryaginDual.coeFn_toLp (PontryaginDual.zpowHom (-k - 1))] with z h1 h2 h3
  rw [h1, h2, h3, PontryaginDual.zpowHom_apply, PontryaginDual.zpowHom_apply,
    Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_zpow, ← zpow_neg,
    ← zpow_neg_one, ← zpow_add]
  congr 2; ring

/-- Fourier coefficients of `circleFlipL2 f` at `zpowHom k` equal those of `f` at
`zpowHom (-k - 1)`. -/
@[simp]
theorem fourierCoeff_circleFlipL2 (f : Lp ℂ 2 (TauCeti.haarProb Circle)) (k : ℤ) :
    PontryaginDual.fourierCoeff (circleFlipL2 f : Circle → ℂ) (PontryaginDual.zpowHom k) =
      PontryaginDual.fourierCoeff (f : Circle → ℂ) (PontryaginDual.zpowHom (-k - 1)) := by
  rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply,
    PontryaginDual.coe_hilbertBasis]
  have h1 : PontryaginDual.toLp (PontryaginDual.zpowHom k) =
      circleFlipL2 (PontryaginDual.toLp (PontryaginDual.zpowHom (-k - 1))) := by
    rw [circleFlipL2_toLp, show -(-k - 1) - 1 = k by ring]
  rw [h1, circleFlipL2.inner_map_map, ← PontryaginDual.coe_hilbertBasis,
    ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply]

/-- `circleFlipL2 f ∈ hardySubmodule Circle` iff `f ∈ negHardySubmodule Circle`. -/
theorem circleFlipL2_mem_hardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    circleFlipL2 f ∈ CompactAbelianHardy.hardySubmodule Circle ↔
      f ∈ CompactAbelianHardy.negHardySubmodule Circle := by
  rw [CompactAbelianHardy.mem_hardySubmodule_iff, CompactAbelianHardy.mem_negHardySubmodule_iff]
  constructor
  · intro hf χ hχ
    obtain ⟨m, rfl⟩ := PontryaginDual.surjective_zpowHom χ
    rw [one_le_zpowHom_iff] at hχ
    have hm := hf (PontryaginDual.zpowHom (-m - 1)) ((zpowHom_lt_one_iff _).mpr (by omega))
    rw [fourierCoeff_circleFlipL2, show -(-m - 1) - 1 = m by ring] at hm
    exact hm
  · intro hf χ hχ
    obtain ⟨k, rfl⟩ := PontryaginDual.surjective_zpowHom χ
    rw [zpowHom_lt_one_iff] at hχ
    rw [fourierCoeff_circleFlipL2]
    exact hf (PontryaginDual.zpowHom (-k - 1)) ((one_le_zpowHom_iff _).mpr (by omega))

/-- `circleFlipL2 f ∈ negHardySubmodule Circle` iff `f ∈ hardySubmodule Circle`. -/
theorem circleFlipL2_mem_negHardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    circleFlipL2 f ∈ CompactAbelianHardy.negHardySubmodule Circle ↔
      f ∈ CompactAbelianHardy.hardySubmodule Circle := by
  rw [← circleFlipL2_mem_hardySubmodule_iff (circleFlipL2 f), circleFlipL2_involutive]

/-- Restriction of `circleFlipL2` to an isometric equivalence
`CompactAbelianHardy.NegHardySpace Circle ≃ₗᵢ[ℂ] CompactAbelianHardy.HardySpace Circle`. -/
def circleFlip :
    CompactAbelianHardy.NegHardySpace Circle ≃ₗᵢ[ℂ] CompactAbelianHardy.HardySpace Circle where
  toFun g := ⟨circleFlipL2 g.1, (circleFlipL2_mem_hardySubmodule_iff g.1).mpr g.2⟩
  invFun f := ⟨circleFlipL2 f.1, (circleFlipL2_mem_negHardySubmodule_iff f.1).mpr f.2⟩
  left_inv g := Subtype.ext (circleFlipL2_involutive g.1)
  right_inv f := Subtype.ext (circleFlipL2_involutive f.1)
  map_add' g₁ g₂ := Subtype.ext (circleFlipL2.map_add g₁.1 g₂.1)
  map_smul' c g := Subtype.ext (circleFlipL2.map_smul c g.1)
  norm_map' g := circleFlipL2.norm_map g.1

/-- Ambient `L²` coercion of `circleFlip g`. -/
@[simp]
theorem coe_circleFlip (g : CompactAbelianHardy.NegHardySpace Circle) :
    ((circleFlip g : CompactAbelianHardy.HardySpace Circle) :
        Lp ℂ 2 (TauCeti.haarProb Circle)) =
      circleFlipL2 (g : Lp ℂ 2 (TauCeti.haarProb Circle)) := by rfl

/-- Ambient `L²` coercion of `circleFlip.symm f`. -/
@[simp]
theorem coe_circleFlip_symm (f : CompactAbelianHardy.HardySpace Circle) :
    ((circleFlip.symm f : CompactAbelianHardy.NegHardySpace Circle) :
        Lp ℂ 2 (TauCeti.haarProb Circle)) =
      circleFlipL2 (f : Lp ℂ 2 (TauCeti.haarProb Circle)) := by rfl

/-- `circleFlip` maps the `n`-th negative Hardy basis vector to the `n`-th positive Hardy basis
vector. -/
@[simp]
theorem circleFlip_negBasis (n : ℕ) :
    circleFlip (CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n)) =
      CompactAbelianHardy.hardyBasis Circle (circlePosChar n) := by
  apply Subtype.ext
  rw [coe_circleFlip, CompactAbelianHardy.coe_negHardyBasis, coe_circleStrictChar,
    ← PontryaginDual.zpowHom_neg, circleFlipL2_toLp,
    show -(-((n : ℤ) + 1)) - 1 = (n : ℤ) by ring, CompactAbelianHardy.coe_hardyBasis,
    coe_circlePosChar]

/-- `circleFlip.symm` maps the `n`-th positive Hardy basis vector to the `n`-th negative Hardy
basis vector. -/
@[simp]
theorem circleFlip_symm_posBasis (n : ℕ) :
    circleFlip.symm (CompactAbelianHardy.hardyBasis Circle (circlePosChar n)) =
      CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n) :=
  (circleFlip.symm_apply_eq).mpr (circleFlip_negBasis n).symm

/-- `circleFlip` matches `TauCeti.hardyFlip` under the `Circle ↔ UnitAddCircle` Hardy bridge. -/
theorem circleFlip_eq_hardyFlip :
    circleFlip =
      circleNegHardyEquiv.trans (TauCeti.hardyFlip.trans circleHardyEquiv.symm) := by
  refine LinearIsometryEquiv.ext fun g ↦ (CompactAbelianHardy.hardyBasis Circle).repr.injective ?_
  apply lp.ext; funext χ
  obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
  have hlhs :
      (CompactAbelianHardy.hardyBasis Circle).repr (circleFlip g) (circlePosChar k) =
        (CompactAbelianHardy.negHardyBasis Circle).repr g (circleStrictChar k) := by
    rw [HilbertBasis.repr_apply_apply, ← circleFlip.symm.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply, circleFlip_symm_posBasis,
      ← HilbertBasis.repr_apply_apply]
  have hrhs :
      (CompactAbelianHardy.hardyBasis Circle).repr
          ((circleNegHardyEquiv.trans (TauCeti.hardyFlip.trans circleHardyEquiv.symm)) g)
          (circlePosChar k) =
        (CompactAbelianHardy.negHardyBasis Circle).repr g (circleStrictChar k) := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      HilbertBasis.repr_apply_apply, ← circleHardyEquiv.inner_map_map,
      LinearIsometryEquiv.apply_symm_apply, circleHardyEquiv_circlePosBasis,
      ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr_hardyFlip,
      negativeHardyBasis_repr_circleNegHardyEquiv]
  exact hlhs.trans hrhs.symm

/-- Holomorphic disk extension $f(w) = \sum_{n=0}^\infty \widehat{f}(n)\,w^n$ of
`f : CompactAbelianHardy.HardySpace Circle`. -/
def circleDiskFunction (f : CompactAbelianHardy.HardySpace Circle) (w : ℂ) : ℂ :=
  (circleHardyEquiv f).diskFunction w

/-- Definitional unfolding of `circleDiskFunction`. -/
theorem circleDiskFunction_def (f : CompactAbelianHardy.HardySpace Circle) (w : ℂ) :
    circleDiskFunction f w = (circleHardyEquiv f).diskFunction w := by rfl

/-- Power-series expansion of `circleDiskFunction f w`. -/
theorem circleDiskFunction_eq_tsum (f : CompactAbelianHardy.HardySpace Circle) (w : ℂ) :
    circleDiskFunction f w =
      ∑' n : ℕ, ⟪CompactAbelianHardy.hardyBasis Circle (circlePosChar n), f⟫_ℂ * w ^ n := by
  rw [circleDiskFunction_def, TauCeti.HardySpace.diskFunction_def]
  congr 1; funext n
  rw [coe_circleHardyEquiv, fourierCoeff_circleL2Equiv, ← coe_circlePosChar n,
    ← CompactAbelianHardy.hardyBasis_repr f (circlePosChar n), HilbertBasis.repr_apply_apply]

/-- Pointwise growth estimate $\|f(w)\| \le \|f\| / \sqrt{1 - \|w\|^2}$ on the open unit disk. -/
theorem norm_circleDiskFunction_le (f : CompactAbelianHardy.HardySpace Circle) {w : ℂ}
    (hw : ‖w‖ < 1) :
    ‖circleDiskFunction f w‖ ≤ ‖f‖ / Real.sqrt (1 - ‖w‖ ^ 2) := by
  rw [circleDiskFunction_def, ← circleHardyEquiv.norm_map f]
  exact (circleHardyEquiv f).norm_diskFunction_le hw

/-- `circleDiskFunction` evaluates to the monomial `w ^ k` on the `k`-th Hardy basis vector. -/
@[simp]
theorem circleDiskFunction_hardyBasis (k : ℕ) (w : ℂ) :
    circleDiskFunction (CompactAbelianHardy.hardyBasis Circle (circlePosChar k)) w = w ^ k := by
  rw [circleDiskFunction_def, circleHardyEquiv_circlePosBasis,
    TauCeti.HardySpace.diskFunction_hardyBasis]

/-- `circleDiskFunction` vanishes identically for `f = 0`. -/
@[simp]
theorem circleDiskFunction_zero (w : ℂ) : circleDiskFunction 0 w = 0 := by
  rw [circleDiskFunction_def, map_zero, TauCeti.HardySpace.diskFunction_zero]

/-- `circleDiskFunction` is additive on the open unit disk. -/
theorem circleDiskFunction_add (f₁ f₂ : CompactAbelianHardy.HardySpace Circle) {w : ℂ}
    (hw : ‖w‖ < 1) :
    circleDiskFunction (f₁ + f₂) w = circleDiskFunction f₁ w + circleDiskFunction f₂ w := by
  rw [circleDiskFunction_def, map_add, TauCeti.HardySpace.diskFunction_add _ _ hw]
  rfl

/-- `circleDiskFunction` commutes with scalar multiplication everywhere. -/
theorem circleDiskFunction_smul (c : ℂ) (f : CompactAbelianHardy.HardySpace Circle) (w : ℂ) :
    circleDiskFunction (c • f) w = c * circleDiskFunction f w := by
  rw [circleDiskFunction_def, map_smul, TauCeti.HardySpace.diskFunction_smul]
  rfl

/-- `circleDiskFunction f` is analytic on the open unit disk. -/
theorem analyticOnNhd_circleDiskFunction (f : CompactAbelianHardy.HardySpace Circle) :
    AnalyticOnNhd ℂ (circleDiskFunction f) (Metric.ball 0 1) := by
  rw [show circleDiskFunction f = (circleHardyEquiv f).diskFunction from
    funext (circleDiskFunction_def f)]
  exact (circleHardyEquiv f).analyticOnNhd_diskFunction

/-- `circleDiskFunction f` is holomorphic on the open unit disk. -/
theorem differentiableOn_circleDiskFunction (f : CompactAbelianHardy.HardySpace Circle) :
    DifferentiableOn ℂ (circleDiskFunction f) (Metric.ball 0 1) :=
  (analyticOnNhd_circleDiskFunction f).differentiableOn

/-- Anti-holomorphic disk extension
$g(w) = \sum_{n=0}^\infty \langle \overline{\chi_{n+1}}, g \rangle \overline{w}^{n+1}$ of
`g : CompactAbelianHardy.NegHardySpace Circle`. -/
def circleAntiDiskFunction (g : CompactAbelianHardy.NegHardySpace Circle) (w : ℂ) : ℂ :=
  star w * (circleHardyEquiv (circleFlip g)).diskFunction (star w)

/-- Definitional unfolding of `circleAntiDiskFunction`. -/
theorem circleAntiDiskFunction_def (g : CompactAbelianHardy.NegHardySpace Circle) (w : ℂ) :
    circleAntiDiskFunction g w =
      star w * (circleHardyEquiv (circleFlip g)).diskFunction (star w) := by rfl

private lemma fourierCoeff_circleHardyEquiv_circleFlip
    (g : CompactAbelianHardy.NegHardySpace Circle) (n : ℕ) :
    fourierCoeff ((circleHardyEquiv (circleFlip g) : TauCeti.HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
      ⟪CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n), g⟫_ℂ := by
  rw [coe_circleHardyEquiv, fourierCoeff_circleL2Equiv, ← coe_circlePosChar n,
    ← CompactAbelianHardy.hardyBasis_repr (circleFlip g) (circlePosChar n),
    HilbertBasis.repr_apply_apply, ← circleFlip.symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply, circleFlip_symm_posBasis]

/-- Power-series expansion of `circleAntiDiskFunction g w`. -/
theorem circleAntiDiskFunction_eq_tsum (g : CompactAbelianHardy.NegHardySpace Circle) (w : ℂ) :
    circleAntiDiskFunction g w =
      ∑' n : ℕ,
        ⟪CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n), g⟫_ℂ *
          (star w) ^ (n + 1) := by
  rw [circleAntiDiskFunction_def, TauCeti.HardySpace.diskFunction_def, ← tsum_mul_left]
  congr 1; funext n
  rw [fourierCoeff_circleHardyEquiv_circleFlip g n, pow_succ']
  ring

/-- On the open unit disk, `circleAntiDiskFunction g w` is the `HasSum` limit of its
anti-holomorphic series. -/
theorem hasSum_circleAntiDiskFunction (g : CompactAbelianHardy.NegHardySpace Circle) {w : ℂ}
    (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦
      ⟪CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n), g⟫_ℂ * (star w) ^ (n + 1))
      (circleAntiDiskFunction g w) := by
  have hwstar : ‖star w‖ < 1 := by simpa only [norm_star] using hw
  have h := ((circleHardyEquiv (circleFlip g)).hasSum_diskFunction hwstar).mul_left (star w)
  have hseq :
      (fun n : ℕ ↦
        star w *
          (fourierCoeff ((circleHardyEquiv (circleFlip g) : TauCeti.HardySpace) :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n * (star w) ^ n)) =
        fun n : ℕ ↦
          ⟪CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n), g⟫_ℂ *
            (star w) ^ (n + 1) := by
    funext n
    rw [fourierCoeff_circleHardyEquiv_circleFlip g n, pow_succ']
    ring
  rwa [hseq] at h

/-- Dividing `circleAntiDiskFunction g w` by `star w` removes the zero at the origin. -/
theorem circleAntiDiskFunction_div_star_eq (g : CompactAbelianHardy.NegHardySpace Circle)
    {w : ℂ} (hw : w ≠ 0) :
    circleAntiDiskFunction g w / star w =
      (circleHardyEquiv (circleFlip g)).diskFunction (star w) := by
  rw [circleAntiDiskFunction_def, mul_div_cancel_left₀ _ (star_ne_zero.mpr hw)]

/-- Pointwise growth estimate for `circleAntiDiskFunction` on the open unit disk. -/
theorem norm_circleAntiDiskFunction_le (g : CompactAbelianHardy.NegHardySpace Circle)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖circleAntiDiskFunction g w‖ ≤ ‖w‖ * ‖g‖ / Real.sqrt (1 - ‖w‖ ^ 2) := by
  have hwstar : ‖star w‖ < 1 := by simpa only [norm_star] using hw
  have hbd := (circleHardyEquiv (circleFlip g)).norm_diskFunction_le hwstar
  rw [circleHardyEquiv.norm_map, circleFlip.norm_map, norm_star] at hbd
  rw [circleAntiDiskFunction_def, norm_mul, norm_star, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hbd (norm_nonneg w)

/-- `circleAntiDiskFunction g 0 = 0`. -/
@[simp]
theorem circleAntiDiskFunction_apply_zero (g : CompactAbelianHardy.NegHardySpace Circle) :
    circleAntiDiskFunction g 0 = 0 := by
  rw [circleAntiDiskFunction_def, star_zero, zero_mul]

/-- `circleAntiDiskFunction` evaluates to `(star w) ^ (n + 1)` on the `n`-th negative Hardy basis
vector. -/
@[simp]
theorem circleAntiDiskFunction_negHardyBasis (n : ℕ) (w : ℂ) :
    circleAntiDiskFunction (CompactAbelianHardy.negHardyBasis Circle (circleStrictChar n)) w =
      (star w) ^ (n + 1) := by
  rw [circleAntiDiskFunction_def, circleFlip_negBasis, circleHardyEquiv_circlePosBasis,
    TauCeti.HardySpace.diskFunction_hardyBasis, ← pow_succ']

/-- `circleAntiDiskFunction` vanishes identically for `g = 0`. -/
@[simp]
theorem circleAntiDiskFunction_zero (w : ℂ) : circleAntiDiskFunction 0 w = 0 := by
  rw [circleAntiDiskFunction_def, map_zero, map_zero, TauCeti.HardySpace.diskFunction_zero,
    mul_zero]

/-- `circleAntiDiskFunction` is additive on the open unit disk. -/
theorem circleAntiDiskFunction_add (g₁ g₂ : CompactAbelianHardy.NegHardySpace Circle) {w : ℂ}
    (hw : ‖w‖ < 1) :
    circleAntiDiskFunction (g₁ + g₂) w =
      circleAntiDiskFunction g₁ w + circleAntiDiskFunction g₂ w := by
  have hwstar : ‖star w‖ < 1 := by simpa only [norm_star] using hw
  rw [circleAntiDiskFunction_def, map_add, map_add,
    TauCeti.HardySpace.diskFunction_add _ _ hwstar, mul_add]
  rfl

/-- `circleAntiDiskFunction` commutes with scalar multiplication everywhere. -/
theorem circleAntiDiskFunction_smul (c : ℂ) (g : CompactAbelianHardy.NegHardySpace Circle)
    (w : ℂ) :
    circleAntiDiskFunction (c • g) w = c * circleAntiDiskFunction g w := by
  rw [circleAntiDiskFunction_def, map_smul, map_smul, TauCeti.HardySpace.diskFunction_smul]
  dsimp [circleAntiDiskFunction]; ring

end FlipAndDisk

end Papers.arxiv_2208_06215

end
