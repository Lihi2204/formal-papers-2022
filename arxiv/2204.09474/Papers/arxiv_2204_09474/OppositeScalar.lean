module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09474.NonAbelianCohomology

import PaperLib.Algebra.NonAssociative.FourAlgebra.LowDim
import Mathlib.Data.ZMod.Basic

/-!
# Opposite Scalar Crossed Systems $\mathcal{CT}(V)$, $\mathbb{GH}^2(k, V)$, and Codim-$1$ Algebras

Section 3b (`\prlabel{cohocflagbb}`, `\colabel{desccompcon2b}`, lines 851–884) and Example 2.6
(`\exlabel{unumic}`, lines 474–487) of G. Militaru, *Crossed products of $4$-algebras.
Applications*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Opposite scalar systems (`\prlabel{cohocflagbb}`)**: `oppositeScalarAct`,
  `oppositeScalarCocycle`, `IsOppositeScalarTriple`, `IsOppositeScalarSplitTriple`,
  `isOppositeScalarTriple_iff_split_of_isUnit_cube_sub`, `opposite_scalar_split_of_four_le_card`,
  `opposite_scalar_split_of_infinite`, `isCrossedTriple_oppositeScalar_iff`,
  `oppositeScalarTriples`, `crossedSystemsOppositeScalarEquiv`, `OppositeScalarExt`,
  `oppositeScalarExt_mul`, `isFourAlgebra_oppositeScalarExt_iff`.
- **Char-$3$ witness (`ZMod 3`)**: `f3OppositeScalarMul`, `f3OppositeScalarTheta`,
  `f3OppositeScalarF`, `isOppositeScalarTriple_f3Witness`, `isFourAlgebra_f3Witness`,
  `not_isOppositeScalarSplitTriple_f3Witness`.
- **Decomposition (`\colabel{desccompcon2b}`)**: `OppositeScalarPairSet`,
  `IsOppositeScalarCohomologous`, `oppositeScalarCohomSetoid`,
  `nonAbelianH2EquivOppositeScalarQuotient`, `globalH2OppositeScalarDecompEquiv`,
  `nontrivial_oppositeScalarQuotient_f3`, `nontrivial_globalH2_abelian_f3`.
- **Codim-$1$ derived algebra (`\exlabel{unumic}`)**: `oppositeScalarExt_basis_mul`,
  `codimOneDerived_decomposition`, `codimOneDerived_basis_mul`.

## Formalization Notes and corrections

- **Erratum 2 (`\prlabel{cohocflagbb}`, lines 853–865)**: `\eqlabel{trif}` claims
  `θ(x) ·_V x² = θ(x) ·_V F = 0` for `char k ≠ 2`; over `ZMod 3` (`a^3 = a`), only
  `x² ·_V θ(x) + θ(x) ·_V F = 0` and `(a^3 - a) • θ(x) ·_V F = 0` hold (`f3OppositeScalarTheta`,
  `f3OppositeScalarF`, `f3OppositeScalarMul`), while split equivalence holds whenever
  `∃ c : R, IsUnit (c ^ 3 - c)`.
- **Example 2.6 (`\exlabel{unumic}`, `\eqlabel{twpr222bb}`, lines 474–487)**: Line 479 prints
  `e_i ∘ e_j := e_j ·_V e_j` (the same typographical slip as `\eqlabel{twpr222}`, see Erratum 4)
  and line 484 writes `x ·_V F` without the square on `x`; `codimOneDerived_decomposition` and
  `codimOneDerived_basis_mul` formalize `\exlabel{unumic}` using `e_i * e_j` and
  `(x * x) * F + 2 • ((x * x) * ξ x) + 2 • (ξ x * ξ x) + 2 • (ξ x * F) = 0`.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra

/-! ### 1. Opposite scalar triples `CT(V)` and `V_{(θ, F, ·_V)}` (`\prlabel{cohocflagbb}`) -/

section OppositeScalarDefs

variable {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]

/-- Scalar-induced action `a ▷ x = a • θ x` of `AbelianAlg R` on `V`. -/
def oppositeScalarAct (θ : V →ₗ[R] V) : AbelianAlg R →ₗ[R] V →ₗ[R] V where
  toFun a := (toAbelianAlg R R).symm a • θ
  map_add' _ _ := by rw [map_add, add_smul]
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, mul_smul]; rfl
theorem oppositeScalarAct_def (θ : V →ₗ[R] V) (a : AbelianAlg R) :
    oppositeScalarAct θ a = (toAbelianAlg R R).symm a • θ := by rfl
@[simp, grind =] theorem oppositeScalarAct_apply (θ : V →ₗ[R] V) (a : AbelianAlg R) (x : V) :
    oppositeScalarAct θ a x = (toAbelianAlg R R).symm a • θ x := by rfl

/-- Scalar-induced symmetric `2`-cocycle `f a b = (a * b) • F` on `AbelianAlg R`. -/
def oppositeScalarCocycle (F : V) : AbelianAlg R →ₗ[R] AbelianAlg R →ₗ[R] V where
  toFun a :=
    { toFun := fun b ↦ ((toAbelianAlg R R).symm a * (toAbelianAlg R R).symm b) • F
      map_add' := fun _ _ ↦ by simp only [map_add, mul_add, add_smul]
      map_smul' := fun _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm, mul_smul]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp only [map_add, add_mul, add_smul]; rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_smul, smul_eq_mul, mul_assoc, mul_smul]; rfl
theorem oppositeScalarCocycle_def (F : V) (a b : AbelianAlg R) :
    oppositeScalarCocycle (R := R) F a b =
      ((toAbelianAlg R R).symm a * (toAbelianAlg R R).symm b) • F := by rfl
@[simp, grind =] theorem oppositeScalarCocycle_apply (F : V) (a b : AbelianAlg R) :
    oppositeScalarCocycle (R := R) F a b =
      ((toAbelianAlg R R).symm a * (toAbelianAlg R R).symm b) • F := by rfl

section PredicateDefs
variable (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V)

/-- Sharp unconditional compatibility predicate for opposite scalar triples `(θ, F, mulV)` over
any commutative ring `R` (including `ZMod 3`). -/
def IsOppositeScalarTriple : Prop :=
  IsFourAlgMul mulV ∧ mulV F F = 0 ∧
    (∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0) ∧
    (∀ x : V, mulV (mulV x x) (θ x) + mulV (θ x) F = 0) ∧
    (∀ (a : R) (x : V), (a ^ 3 - a) • mulV (θ x) F = 0)
theorem isOppositeScalarTriple_def :
    IsOppositeScalarTriple θ F mulV = (IsFourAlgMul mulV ∧ mulV F F = 0 ∧
      (∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0) ∧
      (∀ x : V, mulV (mulV x x) (θ x) + mulV (θ x) F = 0) ∧
      (∀ (a : R) (x : V), (a ^ 3 - a) • mulV (θ x) F = 0)) := by rfl
@[simp, grind =] theorem isOppositeScalarTriple_iff :
    IsOppositeScalarTriple θ F mulV ↔ IsFourAlgMul mulV ∧ mulV F F = 0 ∧
      (∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0) ∧
      (∀ x : V, mulV (mulV x x) (θ x) + mulV (θ x) F = 0) ∧
      (∀ (a : R) (x : V), (a ^ 3 - a) • mulV (θ x) F = 0) := Iff.rfl

/-- Split compatibility predicate (`\eqlabel{trif}`) for opposite scalar triples `(θ, F, mulV)`,
equivalent to `IsOppositeScalarTriple` whenever `∃ c : R, IsUnit (c ^ 3 - c)`. -/
def IsOppositeScalarSplitTriple : Prop :=
  IsFourAlgMul mulV ∧ mulV F F = 0 ∧ (∀ x : V, mulV (mulV x x) (θ x) = 0) ∧
    (∀ x : V, mulV (θ x) F = 0) ∧ (∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0)
theorem isOppositeScalarSplitTriple_def :
    IsOppositeScalarSplitTriple θ F mulV = (IsFourAlgMul mulV ∧ mulV F F = 0 ∧
      (∀ x : V, mulV (mulV x x) (θ x) = 0) ∧ (∀ x : V, mulV (θ x) F = 0) ∧
      (∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0)) := by rfl
@[simp, grind =] theorem isOppositeScalarSplitTriple_iff :
    IsOppositeScalarSplitTriple θ F mulV ↔ IsFourAlgMul mulV ∧ mulV F F = 0 ∧
      (∀ x : V, mulV (mulV x x) (θ x) = 0) ∧ (∀ x : V, mulV (θ x) F = 0) ∧
      (∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0) := Iff.rfl
end PredicateDefs

/-- Sharp split criterion: `IsOppositeScalarTriple` is equivalent to `IsOppositeScalarSplitTriple`
whenever `∃ c : R, IsUnit (c ^ 3 - c)`. -/
theorem isOppositeScalarTriple_iff_split_of_isUnit_cube_sub {c : R} (hc : IsUnit (c ^ 3 - c))
    (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsOppositeScalarTriple θ F mulV ↔ IsOppositeScalarSplitTriple θ F mulV := by
  refine ⟨fun ⟨hmul, hFF, h2, hsum, hcub⟩ ↦ ?_, fun ⟨hmul, hFF, hsqθ, hθF, h2⟩ ↦
    ⟨hmul, hFF, h2, fun x ↦ by rw [hsqθ x, hθF x, add_zero], fun a x ↦ by rw [hθF x, smul_zero]⟩⟩
  have hθF : ∀ x : V, mulV (θ x) F = 0 := fun x ↦ by
    obtain ⟨u, hu⟩ := hc; have h0 := hcub c x; rw [← hu] at h0
    simpa [Units.smul_def, ← mul_smul] using congrArg (fun v : V ↦ u⁻¹ • v) h0
  exact ⟨hmul, hFF, fun x ↦ by simpa [hθF x] using hsum x, hθF, h2⟩

/-- Over a ring in which both `2` and `3` are invertible, `IsOppositeScalarTriple` is equivalent
to `IsOppositeScalarSplitTriple`. -/
theorem isOppositeScalarTriple_iff_split [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsOppositeScalarTriple θ F mulV ↔ IsOppositeScalarSplitTriple θ F mulV :=
  isOppositeScalarTriple_iff_split_of_isUnit_cube_sub (c := (2 : R))
    (by rw [show (2 : R) ^ 3 - 2 = (2 : R) * 3 by ring]
        exact (isUnit_of_invertible (2 : R)).mul (isUnit_of_invertible (3 : R))) θ F mulV

end OppositeScalarDefs

section FieldSplitCriteria

private theorem isUnit_cube_sub_of_notMem {k : Type*} [Field k] [DecidableEq k] {c : k}
    (hc : c ∉ ({0, 1, -1} : Finset k)) : IsUnit (c ^ 3 - c) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  refine IsUnit.mk0 _ ?_; rw [show c ^ 3 - c = c * (c - 1) * (c + 1) by ring]
  exact mul_ne_zero (mul_ne_zero hc.1 (sub_ne_zero.mpr hc.2.1))
    (add_eq_zero_iff_eq_neg.not.mpr hc.2.2)

/-- Over any finite field `k` with `4 ≤ Fintype.card k`, `IsOppositeScalarTriple` is equivalent to
`IsOppositeScalarSplitTriple`. -/
theorem opposite_scalar_split_of_four_le_card {k V : Type*} [Field k] [Fintype k]
    (hcard : 4 ≤ Fintype.card k) [AddCommMonoid V] [Module k V]
    (θ : V →ₗ[k] V) (F : V) (mulV : V →ₗ[k] V →ₗ[k] V) :
    IsOppositeScalarTriple θ F mulV ↔ IsOppositeScalarSplitTriple θ F mulV := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_le_of_lt ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
      hcard)
  exact isOppositeScalarTriple_iff_split_of_isUnit_cube_sub (isUnit_cube_sub_of_notMem hc) θ F mulV

/-- Over any infinite field `k`, `IsOppositeScalarTriple` is equivalent to
`IsOppositeScalarSplitTriple`. -/
theorem opposite_scalar_split_of_infinite {k V : Type*} [Field k] [Infinite k]
    [AddCommMonoid V] [Module k V] (θ : V →ₗ[k] V) (F : V) (mulV : V →ₗ[k] V →ₗ[k] V) :
    IsOppositeScalarTriple θ F mulV ↔ IsOppositeScalarSplitTriple θ F mulV := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  exact isOppositeScalarTriple_iff_split_of_isUnit_cube_sub (isUnit_cube_sub_of_notMem hc) θ F mulV

end FieldSplitCriteria

section CrossedCharacterization

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem cancel_two_smul_os {x : V} [Invertible (2 : R)] (hx : (2 : R) • x = 0) :
    x = 0 := by rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, hx, smul_zero]

private theorem cs3_oppositeScalar_expand (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V)
    (a : AbelianAlg R) (x : V) :
    oppositeScalarAct θ (a * a) (mulV x x) + mulV (mulV x x) (oppositeScalarCocycle F a a) +
      (2 : R) • mulV (mulV x x) (oppositeScalarAct θ a x) +
      (2 : R) • mulV (oppositeScalarAct θ a x) (oppositeScalarAct θ a x) +
      (2 : R) • mulV (oppositeScalarAct θ a x) (oppositeScalarCocycle F a a) +
      (2 : R) • oppositeScalarAct θ (a * a) (oppositeScalarAct θ a x) =
      let c := (toAbelianAlg R R).symm a
      c ^ 2 • ((2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F) +
        (2 * c) • (mulV (mulV x x) (θ x) + mulV (θ x) F) +
        (2 : R) • ((c ^ 3 - c) • mulV (θ x) F) := by
  simp only [AbelianAlg.mul_eq_zero, map_zero, LinearMap.zero_apply, smul_zero, zero_add,
    add_zero, oppositeScalarAct_apply, oppositeScalarCocycle_apply, map_smul,
    LinearMap.smul_apply, smul_add, ← mul_smul, pow_two, add_assoc]
  set c := (toAbelianAlg R R).symm a
  rw [show (c * c) * (2 : R) = 2 * (c * c) by ring, ← add_smul,
    show 2 * c + 2 * (c ^ 3 - c) = 2 * (c * c * c) by ring, mul_assoc c c c]; abel

/-- Forward direction: any opposite scalar triple `(θ, F, mulV)` induces a crossed system
`(oppositeScalarAct θ, oppositeScalarCocycle F, mulV)` (without requiring `2` invertible). -/
theorem IsOppositeScalarTriple.isCrossedTriple {θ : V →ₗ[R] V} {F : V}
    {mulV : V →ₗ[R] V →ₗ[R] V} (h : IsOppositeScalarTriple θ F mulV) :
    IsCrossedTriple (oppositeScalarAct θ) (oppositeScalarCocycle F) mulV := by
  obtain ⟨hmul, hFF, h2, hsum, hcub⟩ := (isOppositeScalarTriple_iff θ F mulV).mp h
  refine (isCrossedTriple_iff _ _ _).mpr ⟨⟨hmul, fun a b ↦ ?_⟩, fun a ↦ ?_, fun a x ↦ ?_⟩
  · simp only [oppositeScalarCocycle_apply, mul_comm]
  · simp only [AbelianAlg.mul_eq_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero,
      oppositeScalarCocycle_apply, map_smul, LinearMap.smul_apply, hFF]
  · rw [cs3_oppositeScalar_expand]; dsimp only
    rw [h2 x, hsum x, hcub _ x, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Characterization of opposite scalar crossed systems (`\prlabel{cohocflagbb}`, sharp version):
valid for every `[CommRing R] [Invertible (2 : R)]` (including `ZMod 3`). -/
theorem isCrossedTriple_oppositeScalar_iff [Invertible (2 : R)] (θ : V →ₗ[R] V) (F : V)
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsCrossedTriple (oppositeScalarAct θ) (oppositeScalarCocycle F) mulV ↔
      IsOppositeScalarTriple θ F mulV := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isCrossedTriple⟩
  obtain ⟨⟨hmul, _⟩, hCS2, hCS3⟩ := (isCrossedTriple_iff _ _ _).mp h
  have hFF : mulV F F = 0 := by
    simpa only [AbelianAlg.mul_eq_zero, map_zero, LinearMap.zero_apply, smul_zero, zero_add,
      add_zero, oppositeScalarCocycle_apply, LinearEquiv.symm_apply_apply, mul_one, one_smul]
      using hCS2 (toAbelianAlg R R 1)
  have hP : ∀ (c : R) (x : V), c ^ 2 • ((2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F) +
      (2 * c) • (mulV (mulV x x) (θ x) + mulV (θ x) F) +
      (2 : R) • ((c ^ 3 - c) • mulV (θ x) F) = 0 := fun c x ↦ by
    have hcx := hCS3 (toAbelianAlg R R c) x
    rw [cs3_oppositeScalar_expand] at hcx; simpa only [LinearEquiv.symm_apply_apply] using hcx
  have hp1 : ∀ x : V, ((2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F) +
      (2 : R) • (mulV (mulV x x) (θ x) + mulV (θ x) F) = 0 := fun x ↦ by
    simpa [one_pow, one_smul, mul_one] using hP 1 x
  have h2 : ∀ x : V, (2 : R) • mulV (θ x) (θ x) + mulV (mulV x x) F = 0 := fun x ↦ by
    have hpm1 := hP (-1) x
    rw [show (-1 : R) ^ 3 - (-1) = 0 by ring, zero_smul, smul_zero, add_zero, neg_one_sq,
      one_smul, show 2 * (-1 : R) = -(2 : R) by ring, neg_smul] at hpm1
    exact cancel_two_smul_os (by
      have hs := congrArg₂ (· + ·) (hp1 x) hpm1
      rwa [add_zero, show ∀ u v : V, (u + v) + (u + -v) = (2 : R) • u from fun u v ↦ by
        rw [two_smul R]; abel] at hs)
  have hsum : ∀ x : V, mulV (mulV x x) (θ x) + mulV (θ x) F = 0 := fun x ↦
    cancel_two_smul_os (by simpa [h2 x] using hp1 x)
  exact ⟨hmul, hFF, h2, hsum, fun a x ↦ cancel_two_smul_os (by
    have hpa := hP a x; rwa [h2 x, hsum x, smul_zero, smul_zero, zero_add, zero_add] at hpa)⟩

end CrossedCharacterization

section CrossedSystemsEquiv

/-- The set `CT(V)` of all opposite scalar triples `(θ, F, mulV)` on `(R, V)`. -/
def oppositeScalarTriples (R V : Type*) [CommRing R] [AddCommMonoid V] [Module R V] :
    Set ((V →ₗ[R] V) × V × (V →ₗ[R] V →ₗ[R] V)) :=
  {t | IsOppositeScalarTriple t.1 t.2.1 t.2.2}
theorem oppositeScalarTriples_def (R V : Type*) [CommRing R] [AddCommMonoid V] [Module R V] :
    oppositeScalarTriples R V = {t | IsOppositeScalarTriple t.1 t.2.1 t.2.2} := by rfl
@[simp, grind =] theorem mem_oppositeScalarTriples_iff (R V : Type*) [CommRing R]
    [AddCommMonoid V] [Module R V] (t : (V →ₗ[R] V) × V × (V →ₗ[R] V →ₗ[R] V)) :
    t ∈ oppositeScalarTriples R V ↔ IsOppositeScalarTriple t.1 t.2.1 t.2.2 := Iff.rfl

section AlgHelpers
variable {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
private theorem abelianAlg_eq_smul_one (a : AbelianAlg R) :
    a = (toAbelianAlg R R).symm a • toAbelianAlg R R 1 :=
  (toAbelianAlg R R).symm.injective
    (by simp only [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one])
private theorem bilin_abelianAlg_apply (g : AbelianAlg R →ₗ[R] AbelianAlg R →ₗ[R] V)
    (a b : AbelianAlg R) : g a b = ((toAbelianAlg R R).symm a * (toAbelianAlg R R).symm b) •
      g (toAbelianAlg R R 1) (toAbelianAlg R R 1) := by
  conv_lhs => rw [abelianAlg_eq_smul_one a, abelianAlg_eq_smul_one b]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]; exact congrArg (· • _) (mul_comm _ _)
private theorem act_eq_oppositeScalarAct (act : AbelianAlg R →ₗ[R] V →ₗ[R] V) :
    oppositeScalarAct (act (toAbelianAlg R R 1)) = act :=
  LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
    (conv_rhs => rw [abelianAlg_eq_smul_one a, map_smul, LinearMap.smul_apply]); rfl
private theorem cocycle_eq_oppositeScalarCocycle (f : AbelianAlg R →ₗ[R] AbelianAlg R →ₗ[R] V) :
    oppositeScalarCocycle (f (toAbelianAlg R R 1) (toAbelianAlg R R 1)) = f :=
  LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ (bilin_abelianAlg_apply f a b).symm
end AlgHelpers

section EquivOps
variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]

/-- Bijection `CS(k, V) ≃ CT(V)` (`\prlabel{cohocflagbb}`) between crossed systems of
`AbelianAlg R` by `V` and opposite scalar triples `oppositeScalarTriples R V`. -/
def crossedSystemsOppositeScalarEquiv :
    crossedSystems R (AbelianAlg R) V ≃ oppositeScalarTriples R V where
  toFun c :=
    ⟨(c.1.1 (toAbelianAlg R R 1), c.1.2.1 (toAbelianAlg R R 1) (toAbelianAlg R R 1), c.1.2.2), by
      rw [mem_oppositeScalarTriples_iff, ← isCrossedTriple_oppositeScalar_iff,
        act_eq_oppositeScalarAct, cocycle_eq_oppositeScalarCocycle]
      exact (mem_crossedSystems_iff R (AbelianAlg R) V c.1).mp c.2⟩
  invFun t := ⟨(oppositeScalarAct t.1.1, oppositeScalarCocycle t.1.2.1, t.1.2.2),
    (mem_crossedSystems_iff R (AbelianAlg R) V _).mpr
      ((isCrossedTriple_oppositeScalar_iff t.1.1 t.1.2.1 t.1.2.2).mpr
        ((mem_oppositeScalarTriples_iff R V t.1).mp t.2))⟩
  left_inv c := Subtype.ext <| Prod.ext (act_eq_oppositeScalarAct c.1.1)
    (Prod.ext (cocycle_eq_oppositeScalarCocycle c.1.2.1) rfl)
  right_inv _ := Subtype.ext <| Prod.ext (LinearMap.ext fun _ ↦ by
    simp only [oppositeScalarAct_apply, LinearEquiv.symm_apply_apply, one_smul])
    (Prod.ext (by simp only [oppositeScalarCocycle_apply, LinearEquiv.symm_apply_apply, mul_one,
      one_smul]) rfl)
@[simp, grind =] theorem crossedSystemsOppositeScalarEquiv_apply_theta
    (c : crossedSystems R (AbelianAlg R) V) :
    (crossedSystemsOppositeScalarEquiv c).1.1 = c.1.1 (toAbelianAlg R R 1) := by rfl
@[simp, grind =] theorem crossedSystemsOppositeScalarEquiv_apply_F
    (c : crossedSystems R (AbelianAlg R) V) :
    (crossedSystemsOppositeScalarEquiv c).1.2.1 =
      c.1.2.1 (toAbelianAlg R R 1) (toAbelianAlg R R 1) := by rfl
@[simp, grind =] theorem crossedSystemsOppositeScalarEquiv_apply_mul
    (c : crossedSystems R (AbelianAlg R) V) :
    (crossedSystemsOppositeScalarEquiv c).1.2.2 = c.1.2.2 := by rfl
@[simp, grind =] theorem crossedSystemsOppositeScalarEquiv_symm_apply_act
    (t : oppositeScalarTriples R V) :
    (crossedSystemsOppositeScalarEquiv.symm t).1.1 = oppositeScalarAct t.1.1 := by rfl
@[simp, grind =] theorem crossedSystemsOppositeScalarEquiv_symm_apply_f
    (t : oppositeScalarTriples R V) :
    (crossedSystemsOppositeScalarEquiv.symm t).1.2.1 = oppositeScalarCocycle t.1.2.1 := by rfl
@[simp, grind =] theorem crossedSystemsOppositeScalarEquiv_symm_apply_mul
    (t : oppositeScalarTriples R V) :
    (crossedSystemsOppositeScalarEquiv.symm t).1.2.2 = t.1.2.2 := by rfl
end EquivOps

end CrossedSystemsEquiv

section OppositeScalarExtension
/-- The opposite scalar crossed product `V_{(θ, F, ·_V)} := V # k` (`\prlabel{cohocflagbb}`,
`\eqlabel{patratnul}`). -/
abbrev OppositeScalarExt {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
    (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) : Type _ :=
  CrossedProduct (A := AbelianAlg R) (oppositeScalarAct θ) (oppositeScalarCocycle F) mulV
/-- Explicit multiplication rule (`\eqlabel{patratnul}`) on `OppositeScalarExt θ F mulV`. -/
theorem oppositeScalarExt_mul {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
    (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) (u v : OppositeScalarExt θ F mulV) :
    (u * v).fst = mulV u.fst v.fst + (toAbelianAlg R R).symm u.snd • θ v.fst +
      (toAbelianAlg R R).symm v.snd • θ u.fst +
      ((toAbelianAlg R R).symm u.snd * (toAbelianAlg R R).symm v.snd) • F ∧ (u * v).snd = 0 :=
  ⟨by rw [CrossedProduct.mul_fst, oppositeScalarAct_apply, oppositeScalarAct_apply,
    oppositeScalarCocycle_apply], CrossedProduct.mul_snd u v ▸ AbelianAlg.mul_eq_zero _ _⟩
/-- Explicit pair-level multiplication formula (`\eqlabel{patratnul}`) on
`OppositeScalarExt θ F mulV`. -/
theorem oppositeScalarExt_pair_mul {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
    (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) (x y : V) (a b : R) :
    (⟨x, toAbelianAlg R R a⟩ : OppositeScalarExt θ F mulV) * ⟨y, toAbelianAlg R R b⟩ =
      ⟨mulV x y + a • θ y + b • θ x + (a * b) • F, 0⟩ :=
  CrossedProduct.ext (by simp only [CrossedProduct.mul_fst, oppositeScalarAct_apply,
    oppositeScalarCocycle_apply, LinearEquiv.symm_apply_apply])
    (by rw [CrossedProduct.mul_snd, AbelianAlg.mul_eq_zero])
/-- If `IsOppositeScalarTriple θ F mulV`, then `OppositeScalarExt θ F mulV` is a `4`-algebra. -/
theorem IsOppositeScalarTriple.isFourAlgebra_oppositeScalarExt {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {θ : V →ₗ[R] V} {F : V} {mulV : V →ₗ[R] V →ₗ[R] V}
    (h : IsOppositeScalarTriple θ F mulV) : IsFourAlgebra (OppositeScalarExt θ F mulV) :=
  h.isCrossedTriple.isFourAlgebra_crossedProduct
/-- `OppositeScalarExt θ F mulV` is a `4`-algebra iff `IsOppositeScalarTriple θ F mulV` holds
when `2` is invertible in `R`. -/
theorem isFourAlgebra_oppositeScalarExt_iff {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsFourAlgebra (OppositeScalarExt θ F mulV) ↔ IsOppositeScalarTriple θ F mulV :=
  (isFourAlgebra_crossedProduct_iff _ _ _).trans (isCrossedTriple_oppositeScalar_iff θ F mulV)
end OppositeScalarExtension

/-! ### 2. Six-dimensional characteristic-`3` witness (`ZMod 3`) for Erratum 2 -/

section Char3Witness

private def f3OppositeScalarFun (x y : Fin 6 → ZMod 3) : Fin 6 → ZMod 3
  | 0 | 2 | 4 => 0
  | 1 => x 0 * y 0
  | 3 => x 1 * y 2 + x 2 * y 1 + x 4 * y 4
  | 5 => x 4 * y 2 + x 2 * y 4 - (x 1 * y 4 + x 4 * y 1)

/-- Bilinear multiplication on `Fin 6 → ZMod 3` with `e₀² = e₁`, `e₁ e₂ = e₃`, `e₄² = e₃`,
`e₄ e₂ = e₅`, `e₁ e₄ = -e₅` (all other basis products zero). -/
def f3OppositeScalarMul :
    (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 6 → ZMod 3) :=
  LinearMap.mk₂ (ZMod 3) f3OppositeScalarFun
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | rfl | (simp [f3OppositeScalarFun]; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | rfl | (simp [f3OppositeScalarFun]; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | rfl | (simp [f3OppositeScalarFun]; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | rfl | (simp [f3OppositeScalarFun]; ring))
@[simp] theorem f3OppositeScalarMul_apply (x y : Fin 6 → ZMod 3) (i : Fin 6) :
    f3OppositeScalarMul x y i = match i with
      | 0 | 2 | 4 => 0 | 1 => x 0 * y 0 | 3 => x 1 * y 2 + x 2 * y 1 + x 4 * y 4
      | 5 => x 4 * y 2 + x 2 * y 4 - (x 1 * y 4 + x 4 * y 1) := by fin_cases i <;> rfl

/-- Linear endomorphism `θ(x) = x₀ • e₄` on `Fin 6 → ZMod 3`. -/
def f3OppositeScalarTheta : (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 6 → ZMod 3) where
  toFun x i := if i = 4 then x 0 else 0
  map_add' _ _ := by ext i; by_cases h : i = 4 <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i = 4 <;> simp [h]
@[simp, grind =] theorem f3OppositeScalarTheta_apply (x : Fin 6 → ZMod 3) (i : Fin 6) :
    f3OppositeScalarTheta x i = if i = 4 then x 0 else 0 := by rfl

/-- Distinguished vector `F = e₂` in `Fin 6 → ZMod 3`. -/
def f3OppositeScalarF : Fin 6 → ZMod 3 := Pi.single (M := fun _ ↦ ZMod 3) 2 1
@[simp, grind =] theorem f3OppositeScalarF_apply (i : Fin 6) :
    f3OppositeScalarF i = if i = 2 then 1 else 0 := Pi.single_apply 2 1 i

private theorem zmod3_cube_sub_eq_zero (a : ZMod 3) : a ^ 3 - a = 0 := by fin_cases a <;> decide

/-- `LinearMap.BilinAlg f3OppositeScalarMul` is a `6`-dimensional `4`-algebra over `ZMod 3`. -/
theorem isFourAlgebra_f3OppositeScalarBase :
    IsFourAlgebra (LinearMap.BilinAlg f3OppositeScalarMul) := by
  rw [isFourAlgebra_bilinAlg_iff, isFourAlgMul_iff]
  refine ⟨fun x y ↦ by ext i; fin_cases i <;> simp only [f3OppositeScalarMul_apply] <;> ring,
    fun x ↦ by ext i; fin_cases i <;> simp only [f3OppositeScalarMul_apply, Pi.zero_apply,
      mul_zero, zero_mul, add_zero, sub_self]⟩

/-- The `6`-dimensional `ZMod 3` triple `(f3OppositeScalarTheta, f3OppositeScalarF,
f3OppositeScalarMul)` satisfies `IsOppositeScalarTriple`. -/
theorem isOppositeScalarTriple_f3Witness :
    IsOppositeScalarTriple f3OppositeScalarTheta f3OppositeScalarF f3OppositeScalarMul := by
  refine (isOppositeScalarTriple_iff _ _ _).mpr
    ⟨(isFourAlgebra_bilinAlg_iff _).mp isFourAlgebra_f3OppositeScalarBase,
      ?_, fun x ↦ ?_, fun x ↦ ?_, fun a x ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> try rfl
    all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      f3OppositeScalarMul_apply, f3OppositeScalarTheta_apply, f3OppositeScalarF_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · rw [show (2 : ZMod 3) * (0 * 0 + 0 * 0 + x 0 * x 0) + (x 0 * x 0 * 1 + 0 * 0 + 0 * 0) =
        (3 : ZMod 3) * (x 0 * x 0) by ring, show (3 : ZMod 3) = 0 by decide, zero_mul]
    · ring
  · ext i; fin_cases i <;> try rfl
    all_goals simp only [Pi.add_apply, Pi.zero_apply, f3OppositeScalarMul_apply,
      f3OppositeScalarTheta_apply, f3OppositeScalarF_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one]
    rw [sub_zero, show (0 : ZMod 3) - x 0 * x 0 * x 0 + x 0 = -(x 0 ^ 3 - x 0) by ring,
      zmod3_cube_sub_eq_zero (x 0), neg_zero]
  · rw [zmod3_cube_sub_eq_zero a, zero_smul]

/-- The `7`-dimensional extension `OppositeScalarExt f3OppositeScalarTheta f3OppositeScalarF
f3OppositeScalarMul` over `ZMod 3` is a genuine `4`-algebra. -/
theorem isFourAlgebra_f3Witness : IsFourAlgebra
    (OppositeScalarExt f3OppositeScalarTheta f3OppositeScalarF f3OppositeScalarMul) :=
  isOppositeScalarTriple_f3Witness.isFourAlgebra_oppositeScalarExt
/-- In the `ZMod 3` witness, `mulV (θ e₀) F ≠ 0`. -/
theorem f3Witness_mul_theta_F_ne_zero :
    f3OppositeScalarMul (f3OppositeScalarTheta (Pi.single 0 1)) f3OppositeScalarF ≠ 0 :=
  fun h ↦ by have h5 := congrFun h 5; simp at h5
/-- In the `ZMod 3` witness, `mulV (mulV e₀ e₀) (θ e₀) ≠ 0`. -/
theorem f3Witness_mul_sq_theta_ne_zero :
    f3OppositeScalarMul (f3OppositeScalarMul (Pi.single 0 1) (Pi.single 0 1))
      (f3OppositeScalarTheta (Pi.single 0 1)) ≠ 0 :=
  fun h ↦ by have h5 := congrFun h 5; simp at h5
/-- The `ZMod 3` witness violates the split `CT(V)` equations (`\eqlabel{trif}`). -/
theorem not_isOppositeScalarSplitTriple_f3Witness : ¬ IsOppositeScalarSplitTriple
    f3OppositeScalarTheta f3OppositeScalarF f3OppositeScalarMul :=
  fun h ↦ f3Witness_mul_theta_F_ne_zero (h.2.2.2.1 (Pi.single 0 1))

end Char3Witness

/-! ### 3. Cohomology decomposition of `GH²(k, V)` (`\colabel{desccompcon2b}`) -/

section OppositeScalarCohomology

/-- The set `T_{·_V}(V)` of opposite scalar pairs `(θ, F)` compatible with `mulV`. -/
def OppositeScalarPairSet (R V : Type*) [CommRing R] [AddCommMonoid V] [Module R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) : Set ((V →ₗ[R] V) × V) :=
  {p | IsOppositeScalarTriple p.1 p.2 mulV}
theorem oppositeScalarPairSet_def (R V : Type*) [CommRing R] [AddCommMonoid V] [Module R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    OppositeScalarPairSet R V mulV = {p | IsOppositeScalarTriple p.1 p.2 mulV} := by rfl
@[simp, grind =] theorem mem_oppositeScalarPairSet_iff (R V : Type*) [CommRing R]
    [AddCommMonoid V] [Module R V] (mulV : V →ₗ[R] V →ₗ[R] V) (p : (V →ₗ[R] V) × V) :
    p ∈ OppositeScalarPairSet R V mulV ↔ IsOppositeScalarTriple p.1 p.2 mulV := Iff.rfl
/-- Cohomology relation `≈_{·_V}` on `OppositeScalarPairSet R V mulV` (`main.tex` 872–875). -/
def IsOppositeScalarCohomologous {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) (p p' : OppositeScalarPairSet R V mulV) : Prop :=
  ∃ r : V, (∀ x : V, p.1.1 x = p'.1.1 x + mulV r x) ∧
    p.1.2 = p'.1.2 + (2 : R) • p'.1.1 r + mulV r r
theorem isOppositeScalarCohomologous_def {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (mulV : V →ₗ[R] V →ₗ[R] V) (p p' : OppositeScalarPairSet R V mulV) :
    IsOppositeScalarCohomologous mulV p p' = (∃ r : V, (∀ x : V, p.1.1 x = p'.1.1 x + mulV r x) ∧
      p.1.2 = p'.1.2 + (2 : R) • p'.1.1 r + mulV r r) := by rfl
@[simp, grind =] theorem isOppositeScalarCohomologous_iff {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (mulV : V →ₗ[R] V →ₗ[R] V)
    (p p' : OppositeScalarPairSet R V mulV) :
    IsOppositeScalarCohomologous mulV p p' ↔ ∃ r : V, (∀ x : V, p.1.1 x = p'.1.1 x + mulV r x) ∧
      p.1.2 = p'.1.2 + (2 : R) • p'.1.1 r + mulV r r := Iff.rfl
/-- `IsOppositeScalarCohomologous mulV` is an equivalence relation on `OppositeScalarPairSet`. -/
theorem equivalence_isOppositeScalarCohomologous {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (mulV : V →ₗ[R] V →ₗ[R] V) :
    Equivalence (IsOppositeScalarCohomologous (R := R) (V := V) mulV) where
  refl _ := ⟨0, fun _ ↦ by simp, by simp⟩
  symm := fun ⟨r, h1, h2⟩ ↦ ⟨-r, fun x ↦ by rw [map_neg, LinearMap.neg_apply, h1 x]; abel, by
    simp only [map_neg, LinearMap.neg_apply, h2, h1 r, two_smul]; abel⟩
  trans {p₁ p₂ p₃} := fun ⟨r₁, h12, hF12⟩ ⟨r₂, h23, hF23⟩ ↦ ⟨r₁ + r₂,
    fun x ↦ by rw [h12 x, h23 x, map_add, LinearMap.add_apply]; abel, by
    have hcomm := ((isFourAlgMul_iff mulV).mp ((isOppositeScalarTriple_iff _ _ _).mp p₃.2).1).1
      r₁ r₂
    rw [hF12, hF23, h23 r₁]; simp only [map_add, LinearMap.add_apply, hcomm, two_smul]; abel⟩
/-- Setoid of cohomologous opposite scalar pairs on `OppositeScalarPairSet R V mulV`. -/
def oppositeScalarCohomSetoid (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) : Setoid (OppositeScalarPairSet R V mulV) :=
  ⟨IsOppositeScalarCohomologous mulV, equivalence_isOppositeScalarCohomologous mulV⟩
@[simp, grind =] theorem oppositeScalarCohomSetoid_r {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (mulV : V →ₗ[R] V →ₗ[R] V) (p₁ p₂ : OppositeScalarPairSet R V mulV) :
    (oppositeScalarCohomSetoid R V mulV).r p₁ p₂ ↔
      IsOppositeScalarCohomologous mulV p₁ p₂ := Iff.rfl
/-- Two pairs in `OppositeScalarPairSet R V mulV` define the same quotient class iff
cohomologous. -/
theorem oppositeScalarQuotient_mk_eq_iff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) (p₁ p₂ : OppositeScalarPairSet R V mulV) :
    Quotient.mk (oppositeScalarCohomSetoid R V mulV) p₁ =
        Quotient.mk (oppositeScalarCohomSetoid R V mulV) p₂ ↔
      IsOppositeScalarCohomologous mulV p₁ p₂ :=
  Quotient.eq (r := oppositeScalarCohomSetoid R V mulV)

section DecompEquiv

variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]

private def crossedPairsOppositeScalarEquiv (mulV : V →ₗ[R] V →ₗ[R] V) :
    crossedPairs R (AbelianAlg R) mulV ≃ OppositeScalarPairSet R V mulV where
  toFun p := ⟨(p.1.1 (toAbelianAlg R R 1), p.1.2 (toAbelianAlg R R 1) (toAbelianAlg R R 1)), by
    rw [mem_oppositeScalarPairSet_iff, ← isCrossedTriple_oppositeScalar_iff,
      act_eq_oppositeScalarAct, cocycle_eq_oppositeScalarCocycle]
    exact (isCrossedPair_iff _ _).mp ((mem_crossedPairs_iff _ _ _ _).mp p.2)⟩
  invFun p := ⟨(oppositeScalarAct p.1.1, oppositeScalarCocycle p.1.2),
    (mem_crossedPairs_iff _ _ _ _).mpr ((isCrossedPair_iff _ _).mpr
      ((isCrossedTriple_oppositeScalar_iff p.1.1 p.1.2 mulV).mpr
        ((mem_oppositeScalarPairSet_iff _ _ _ _).mp p.2)))⟩
  left_inv p := Subtype.ext <| Prod.ext (act_eq_oppositeScalarAct p.1.1)
    (cocycle_eq_oppositeScalarCocycle p.1.2)
  right_inv _ := Subtype.ext <| Prod.ext (LinearMap.ext fun _ ↦ by
    simp only [oppositeScalarAct_apply, LinearEquiv.symm_apply_apply, one_smul])
    (by simp only [oppositeScalarCocycle_apply, LinearEquiv.symm_apply_apply, mul_one, one_smul])

private theorem isMulVCohomologous_iff_isOppositeScalarCohomologous (mulV : V →ₗ[R] V →ₗ[R] V)
    (p p' : crossedPairs R (AbelianAlg R) mulV) :
    IsMulVCohomologous mulV p p' ↔ IsOppositeScalarCohomologous mulV
      (crossedPairsOppositeScalarEquiv mulV p) (crossedPairsOppositeScalarEquiv mulV p') := by
  rw [isMulVCohomologous_iff, isOppositeScalarCohomologous_iff]; constructor
  · rintro ⟨r, hr1, hr2⟩; let e₁ := toAbelianAlg R R 1
    refine ⟨r e₁, fun x ↦ hr1 e₁ x, ?_⟩
    have h2 := hr2 e₁ e₁; simp only [AbelianAlg.mul_eq_zero, map_zero, sub_zero] at h2
    change p.1.2 e₁ e₁ = p'.1.2 e₁ e₁ + (2 : R) • p'.1.1 e₁ (r e₁) + mulV (r e₁) (r e₁)
    rw [h2, two_smul R]; abel
  · rintro ⟨r0, hr1, hr2⟩; let e₁ := toAbelianAlg R R 1
    change ∀ x : V, p.1.1 e₁ x = p'.1.1 e₁ x + mulV r0 x at hr1
    change p.1.2 e₁ e₁ = p'.1.2 e₁ e₁ + (2 : R) • p'.1.1 e₁ r0 + mulV r0 r0 at hr2
    let r : AbelianAlg R →ₗ[R] V :=
      { toFun := fun a ↦ (toAbelianAlg R R).symm a • r0
        map_add' := fun _ _ ↦ by simp only [map_add, add_smul]
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_smul]; rfl }
    refine ⟨r, fun a x ↦ ?_, fun a b ↦ ?_⟩
    · (conv_lhs => rw [abelianAlg_eq_smul_one a, map_smul, LinearMap.smul_apply])
      (conv_rhs => rw [abelianAlg_eq_smul_one a, map_smul, LinearMap.smul_apply])
      have hre₁ : r e₁ = r0 := by simp [r, e₁]
      rw [hr1 x, map_smul, smul_add, hre₁, map_smul, LinearMap.smul_apply]
    · set ca := (toAbelianAlg R R).symm a; set cb := (toAbelianAlg R R).symm b
      have hact : ∀ (g : AbelianAlg R →ₗ[R] V →ₗ[R] V) u v, g u (r v) =
          ((toAbelianAlg R R).symm u * (toAbelianAlg R R).symm v) • g e₁ r0 := fun g u v ↦ by
        conv_lhs => rw [abelianAlg_eq_smul_one u]
        simp only [map_smul, LinearMap.smul_apply, r, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
        exact congrArg (· • _) (mul_comm _ _)
      have hMulR : mulV (r a) (r b) = (ca * cb) • mulV r0 r0 := by
        simp only [r, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_smul]
        exact congrArg (· • _) (mul_comm _ _)
      rw [bilin_abelianAlg_apply p.1.2 a b, bilin_abelianAlg_apply p'.1.2 a b, hact p'.1.1 a b,
        hact p'.1.1 b a, mul_comm cb ca, hMulR, AbelianAlg.mul_eq_zero, map_zero, sub_zero, hr2,
        smul_add, smul_add, two_smul R, smul_add]; abel

/-- Fiberwise equivalence `H²_nab(k, (V, mulV)) ≃ T_{mulV}(V) / ≈_{mulV}`. -/
def nonAbelianH2EquivOppositeScalarQuotient (mulV : V →ₗ[R] V →ₗ[R] V) :
    NonAbelianH2 R (AbelianAlg R) mulV ≃ Quotient (oppositeScalarCohomSetoid R V mulV) where
  toFun := Quotient.lift (fun p ↦ Quotient.mk _ (crossedPairsOppositeScalarEquiv mulV p))
    fun _ _ h ↦ Quotient.sound ((oppositeScalarCohomSetoid_r _ _ _).mpr
      ((isMulVCohomologous_iff_isOppositeScalarCohomologous mulV _ _).mp
        ((crossedPairsSetoid_r mulV _ _).mp h)))
  invFun := Quotient.lift (fun p ↦ Quotient.mk _ ((crossedPairsOppositeScalarEquiv mulV).symm p))
    fun _ _ h ↦ Quotient.sound ((crossedPairsSetoid_r mulV _ _).mpr
      ((isMulVCohomologous_iff_isOppositeScalarCohomologous mulV _ _).mpr <| by
        simpa only [Equiv.apply_symm_apply] using (oppositeScalarCohomSetoid_r _ _ _).mp h))
  left_inv := Quotient.ind fun _ ↦ Quotient.sound <| (crossedPairsSetoid_r mulV _ _).mpr <| by
    rw [isMulVCohomologous_iff_isOppositeScalarCohomologous, Equiv.apply_symm_apply]
    exact (equivalence_isOppositeScalarCohomologous mulV).refl _
  right_inv := Quotient.ind fun _ ↦ Quotient.sound <| (oppositeScalarCohomSetoid_r _ _ _).mpr <|
    by rw [Equiv.apply_symm_apply]; exact (equivalence_isOppositeScalarCohomologous mulV).refl _

/-- Coproduct decomposition of `\mathbb{GH}^2(k, V)` (`\colabel{desccompcon2b}`,
`\eqlabel{balsoib}`). -/
def globalH2OppositeScalarDecompEquiv : GlobalH2 R (AbelianAlg R) V ≃
    Σ mulV : {m : V →ₗ[R] V →ₗ[R] V // IsFourAlgMul m},
      Quotient (oppositeScalarCohomSetoid R V mulV.1) :=
  globalH2EquivSigma.trans (Equiv.sigmaCongrRight fun mulV ↦
    nonAbelianH2EquivOppositeScalarQuotient mulV.1)
@[simp, grind =] theorem globalH2OppositeScalarDecompEquiv_apply
    (c : crossedSystems R (AbelianAlg R) V) :
    globalH2OppositeScalarDecompEquiv (Quotient.mk (crossedSystemsSetoid R (AbelianAlg R) V) c) =
      ⟨⟨c.1.2.2, ((isCrossedTriple_iff _ _ _).mp
        ((mem_crossedSystems_iff R (AbelianAlg R) V c.1).mp c.2)).1.1⟩,
        Quotient.mk (oppositeScalarCohomSetoid R V c.1.2.2)
          ⟨(c.1.1 (toAbelianAlg R R 1), c.1.2.1 (toAbelianAlg R R 1) (toAbelianAlg R R 1)), by
            rw [mem_oppositeScalarPairSet_iff, ← isCrossedTriple_oppositeScalar_iff,
              act_eq_oppositeScalarAct, cocycle_eq_oppositeScalarCocycle]
            exact (mem_crossedSystems_iff R (AbelianAlg R) V c.1).mp c.2⟩⟩ := by
  change (Equiv.sigmaCongrRight fun m : {m : V →ₗ[R] V →ₗ[R] V // IsFourAlgMul m} ↦
    nonAbelianH2EquivOppositeScalarQuotient m.1) (globalH2EquivSigma (Quotient.mk _ c)) = _
  rw [globalH2EquivSigma_apply]; rfl
@[simp, grind =] theorem globalH2OppositeScalarDecompEquiv_symm_apply
    (m : {m : V →ₗ[R] V →ₗ[R] V // IsFourAlgMul m}) (p : OppositeScalarPairSet R V m.1) :
    (globalH2OppositeScalarDecompEquiv (R := R) (V := V)).symm
        ⟨m, Quotient.mk (oppositeScalarCohomSetoid R V m.1) p⟩ =
      Quotient.mk (crossedSystemsSetoid R (AbelianAlg R) V)
        ⟨(oppositeScalarAct p.1.1, oppositeScalarCocycle p.1.2, m.1),
          (mem_crossedSystems_iff R (AbelianAlg R) V _).mpr
            ((isCrossedTriple_oppositeScalar_iff p.1.1 p.1.2 m.1).mpr
              ((mem_oppositeScalarPairSet_iff R V m.1 _).mp p.2))⟩ := by
  refine (Equiv.symm_apply_eq _).mpr (Eq.trans ?_ (globalH2OppositeScalarDecompEquiv_apply _).symm)
  refine Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ ?_))))
  · ext x; simp only [oppositeScalarAct_apply, LinearEquiv.symm_apply_apply, one_smul]
  · simp only [oppositeScalarCocycle_apply, LinearEquiv.symm_apply_apply, mul_one, one_smul]

end DecompEquiv

section WitnessCohomology

/-- Nonzero opposite scalar pair `(f3OppositeScalarTheta, f3OppositeScalarF)` on `ZMod 3`. -/
def f3OppositeScalarPair : OppositeScalarPairSet (ZMod 3) (Fin 6 → ZMod 3) f3OppositeScalarMul :=
  ⟨(f3OppositeScalarTheta, f3OppositeScalarF), isOppositeScalarTriple_f3Witness⟩
/-- Zero opposite scalar pair `(0, 0)` on `(Fin 6 → ZMod 3, f3OppositeScalarMul)`. -/
def f3ZeroPair : OppositeScalarPairSet (ZMod 3) (Fin 6 → ZMod 3) f3OppositeScalarMul :=
  ⟨(0, 0), (isOppositeScalarTriple_iff _ _ _).mpr
    ⟨(isFourAlgebra_bilinAlg_iff _).mp isFourAlgebra_f3OppositeScalarBase, by simp,
      fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
/-- `f3OppositeScalarPair` and `f3ZeroPair` are not cohomologous over `ZMod 3`. -/
theorem f3OppositeScalarPair_not_cohomologous :
    ¬ IsOppositeScalarCohomologous f3OppositeScalarMul f3OppositeScalarPair f3ZeroPair := by
  rintro ⟨r, hr, _⟩; have h4 := congrFun (hr (Pi.single 0 1)) 4
  simp [f3OppositeScalarPair, f3ZeroPair] at h4
/-- Nontriviality of the cohomology quotient for `f3OppositeScalarMul` over `ZMod 3`. -/
theorem nontrivial_oppositeScalarQuotient_f3 : Nontrivial
    (Quotient (oppositeScalarCohomSetoid (ZMod 3) (Fin 6 → ZMod 3) f3OppositeScalarMul)) :=
  ⟨⟨_, _, (ne_eq _ _).symm ▸
    (oppositeScalarQuotient_mk_eq_iff _ _ _).not.mpr f3OppositeScalarPair_not_cohomologous⟩⟩
/-- Nontriviality of `GlobalH2 (ZMod 3) (AbelianAlg (ZMod 3)) (Fin 6 → ZMod 3)`. -/
theorem nontrivial_globalH2_abelian_f3 :
    Nontrivial (GlobalH2 (ZMod 3) (AbelianAlg (ZMod 3)) (Fin 6 → ZMod 3)) := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  let m : {m : (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 6 → ZMod 3) //
      IsFourAlgMul m} :=
    ⟨f3OppositeScalarMul, (isFourAlgebra_bilinAlg_iff _).mp isFourAlgebra_f3OppositeScalarBase⟩
  let e := globalH2OppositeScalarDecompEquiv (R := ZMod 3) (V := Fin 6 → ZMod 3)
  obtain ⟨q₁, q₂, hq⟩ := nontrivial_oppositeScalarQuotient_f3.exists_pair_ne
  exact ⟨⟨e.symm ⟨m, q₁⟩, e.symm ⟨m, q₂⟩,
    fun h ↦ hq (eq_of_heq (Sigma.ext_iff.mp (e.symm.injective h)).2)⟩⟩

end WitnessCohomology

end OppositeScalarCohomology

/-! ### 4. Codimension-$1$ derived algebra decomposition (`\exlabel{unumic}`) -/

section CodimOneDerived

/-- Explicit basis multiplication rules in `OppositeScalarExt θ F mulV`:
`eᵢ * eⱼ = (mulV (e i) (e j), 0)`, `eᵢ * f₀ = f₀ * eᵢ = (θ (e i), 0)`, `f₀ * f₀ = (F, 0)`. -/
theorem oppositeScalarExt_basis_mul {R V ι : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
    (θ : V →ₗ[R] V) (F : V) (mulV : V →ₗ[R] V →ₗ[R] V) (e : ι → V) :
    let eExt : ι → OppositeScalarExt θ F mulV := fun i ↦ ⟨e i, 0⟩
    let f₀ : OppositeScalarExt θ F mulV := ⟨0, toAbelianAlg R R 1⟩
    (∀ i j : ι, eExt i * eExt j = ⟨mulV (e i) (e j), 0⟩) ∧ (∀ i : ι, eExt i * f₀ = ⟨θ (e i), 0⟩) ∧
      (∀ i : ι, f₀ * eExt i = ⟨θ (e i), 0⟩) ∧ f₀ * f₀ = ⟨F, 0⟩ := by
  refine ⟨fun _ _ ↦ CrossedProduct.ext ?_ ?_, fun _ ↦ CrossedProduct.ext ?_ ?_,
    fun _ ↦ CrossedProduct.ext ?_ ?_, CrossedProduct.ext ?_ ?_⟩ <;>
    simp only [CrossedProduct.mul_fst, CrossedProduct.mul_snd, oppositeScalarAct_apply,
      oppositeScalarCocycle_apply, map_zero, LinearMap.zero_apply, LinearEquiv.symm_apply_apply,
      one_smul, mul_one, mul_zero, zero_mul, add_zero, zero_add, AbelianAlg.mul_eq_zero]

/-- Structure theorem for `4`-algebras whose derived subalgebra `S = derivedSubalgebra k E` has
codimension `1` (`\exlabel{unumic}`, `\eqlabel{twpr222bb}`, with corrected `e_i * e_j` and
`(x * x) * F`): `E` is isomorphic to `OppositeScalarExt ξ F (mulBilin k S)` for `(ξ, F)`
satisfying `IsOppositeScalarTriple`, `F * F = 0`, and
`(x * x) * F + 2 • ((x * x) * ξ x) + 2 • (ξ x * ξ x) + 2 • (ξ x * F) = 0`. -/
theorem codimOneDerived_decomposition {k E : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (hcodim : Module.finrank k (E ⧸ FourAlgebra.squareIdeal k E) = 1) :
    let S := derivedSubalgebra k E
    ∃ (ξ : S →ₗ[k] S) (F : S), IsOppositeScalarTriple ξ F (mulBilin k S) ∧ F * F = 0 ∧
      (∀ x : S, (x * x) * F + (2 : k) • ((x * x) * ξ x) +
        (2 : k) • (ξ x * ξ x) + (2 : k) • (ξ x * F) = 0) ∧
      Nonempty (E ≃ₙₐ[k] CrossedProduct (A := AbelianAlg k)
        (oppositeScalarAct ξ) (oppositeScalarCocycle F) (mulBilin k S)) := by
  intro S; set I := FourAlgebra.squareIdeal k E
  let _ : IsFourAlgebra (E ⧸ I) := isFourAlgebra_quotient_squareIdeal
  obtain ⟨eQ⟩ := nonempty_algEquiv_abelianAlg_of_finrank_eq_one hcodim
  let π : E →ₙₐ[k] AbelianAlg k := eQ.toNonUnitalAlgHom.comp I.mkQ
  have hker_iff : ∀ x : E, x ∈ LinearMap.ker (π : E →ₗ[k] AbelianAlg k) ↔ x ∈ S := fun x ↦ by
    rw [LinearMap.mem_ker, mem_derivedSubalgebra_iff, ← mem_squareIdeal_iff (R := k) (A := E)]
    exact (map_eq_zero_iff eQ eQ.injective).trans NonAssocAlgebra.Ideal.mkQ_eq_zero_iff
  obtain ⟨act, f, hCT, e, _, _⟩ :=
    surjection_crossedProduct_isomorphism π (eQ.surjective.comp I.mkQ_surjective)
  let eK : LinearMap.ker (π : E →ₗ[k] AbelianAlg k) ≃ₗ[k] S :=
    { toFun := fun x ↦ ⟨x.1, (hker_iff x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (hker_iff y.1).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let c₀ : crossedSystems k (AbelianAlg k) (LinearMap.ker (π : E →ₗ[k] AbelianAlg k)) :=
    ⟨(act, f, mulKer π), (mem_crossedSystems_iff k (AbelianAlg k) _ _).mpr hCT⟩
  let t₀ := crossedSystemsOppositeScalarEquiv c₀
  have hact_eq : oppositeScalarAct t₀.1.1 = act :=
    congrArg (·.1.1) (crossedSystemsOppositeScalarEquiv.symm_apply_apply c₀)
  have hf_eq : oppositeScalarCocycle t₀.1.2.1 = f :=
    congrArg (·.1.2.1) (crossedSystemsOppositeScalarEquiv.symm_apply_apply c₀)
  let ξ : S →ₗ[k] S := eK.toLinearMap.comp (t₀.1.1.comp eK.symm.toLinearMap)
  let F : S := eK t₀.1.2.1
  have hmulK : ∀ x y : S, mulBilin k S x y = eK (mulKer π (eK.symm x) (eK.symm y)) := fun x y ↦
    Subtype.ext (by rw [mulBilin_apply, NonUnitalSubalgebra.coe_mul]
                    exact (mulKer_apply π (eK.symm x) (eK.symm y)).symm)
  let e' : CrossedProduct act f (mulKer π) ≃ₙₐ[k] OppositeScalarExt ξ F (mulBilin k S) :=
    { toFun := fun u ↦ ⟨eK u.fst, u.snd⟩, invFun := fun v ↦ ⟨eK.symm v.fst, v.snd⟩
      left_inv := fun u ↦ CrossedProduct.ext (eK.symm_apply_apply u.fst) rfl
      right_inv := fun v ↦ CrossedProduct.ext (eK.apply_symm_apply v.fst) rfl
      map_add' := fun _ _ ↦ CrossedProduct.ext (eK.map_add _ _) rfl
      map_smul' := fun _ _ ↦ CrossedProduct.ext (eK.map_smul _ _) rfl
      map_mul' := fun u v ↦ CrossedProduct.ext (by
        simp only [CrossedProduct.mul_fst, map_add, ← hact_eq, ← hf_eq, oppositeScalarAct_apply,
          oppositeScalarCocycle_apply, map_smul]
        rw [hmulK (eK u.fst) (eK v.fst), eK.symm_apply_apply, eK.symm_apply_apply]; rfl) rfl }
  have ht₀ : IsOppositeScalarTriple t₀.1.1 t₀.1.2.1 (mulKer π) := by
    have hmem := (mem_oppositeScalarTriples_iff k _ _).mp t₀.2
    rwa [crossedSystemsOppositeScalarEquiv_apply_mul c₀] at hmem
  have hT : IsOppositeScalarTriple ξ F (mulBilin k S) := by
    refine (isOppositeScalarTriple_iff _ _ _).mpr ⟨isFourAlgMul_mulBilin k S, ?_, fun x ↦ ?_,
      fun x ↦ ?_, fun a x ↦ ?_⟩ <;>
      simp only [hmulK, F, eK.symm_apply_apply,
        show ∀ y : S, eK.symm (ξ y) = t₀.1.1 (eK.symm y) from fun _ ↦ eK.symm_apply_apply _]
    · rw [ht₀.2.1, map_zero]
    · rw [← map_smul, ← map_add, ht₀.2.2.1 (eK.symm x), map_zero]
    · rw [← map_add, ht₀.2.2.2.1 (eK.symm x), map_zero]
    · rw [← map_smul, ht₀.2.2.2.2 a (eK.symm x), map_zero]
  refine ⟨ξ, F, hT, by simpa only [mulBilin_apply] using hT.2.1, fun x ↦ ?_, ⟨e.symm.trans e'⟩⟩
  have h0 := congrArg₂ (· + (2 : k) • ·) (hT.2.2.1 x) (hT.2.2.2.1 x)
  simp only [mulBilin_apply, smul_add, smul_zero, add_zero] at h0; rw [← h0]; abel

/-- Basis multiplication rules (`\eqlabel{twpr222bb}`, with corrected `e_i * e_j` and
`(x * x) * F`) for a `4`-algebra `E` with codimension-`1` derived algebra
`S = derivedSubalgebra k E`: for any family `e : ι → S`, `E` is isomorphic via
`φ : E ≃ₙₐ[k] OppositeScalarExt ξ F (mulBilin k S)` to the algebra whose generators
`e'ᵢ := φ.symm ⟨e i, 0⟩` and `f₀ := φ.symm ⟨0, toAbelianAlg k k 1⟩` multiply by
`e'ᵢ * e'ⱼ = φ.symm ⟨e i * e j, 0⟩` (fixing printed `e_j ·_V e_j`),
`e'ᵢ * f₀ = f₀ * e'ᵢ = φ.symm ⟨ξ (e i), 0⟩`, and `f₀ * f₀ = φ.symm ⟨F, 0⟩`. -/
theorem codimOneDerived_basis_mul {k E ι : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (hcodim : Module.finrank k (E ⧸ FourAlgebra.squareIdeal k E) = 1)
    (e : ι → derivedSubalgebra k E) :
    let S := derivedSubalgebra k E
    ∃ (ξ : S →ₗ[k] S) (F : S) (φ : E ≃ₙₐ[k] OppositeScalarExt ξ F (mulBilin k S)),
      IsOppositeScalarTriple ξ F (mulBilin k S) ∧ F * F = 0 ∧
      (∀ x : S, (x * x) * F + (2 : k) • ((x * x) * ξ x) +
        (2 : k) • (ξ x * ξ x) + (2 : k) • (ξ x * F) = 0) ∧
      let eE : ι → E := fun i ↦ φ.symm ⟨e i, 0⟩
      let f₀ : E := φ.symm ⟨0, toAbelianAlg k k 1⟩
      (∀ i j : ι, eE i * eE j = φ.symm ⟨e i * e j, 0⟩) ∧
      (∀ i : ι, eE i * f₀ = φ.symm ⟨ξ (e i), 0⟩) ∧
      (∀ i : ι, f₀ * eE i = φ.symm ⟨ξ (e i), 0⟩) ∧ f₀ * f₀ = φ.symm ⟨F, 0⟩ := by
  intro S
  obtain ⟨ξ, F, hT, hFF, hcompat, ⟨φ⟩⟩ := codimOneDerived_decomposition (k := k) (E := E) hcodim
  obtain ⟨hm1, hm2, hm3, hm4⟩ := oppositeScalarExt_basis_mul ξ F (mulBilin k S) e
  refine ⟨ξ, F, φ, hT, hFF, hcompat, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩ <;>
    rw [← map_mul φ.symm] <;>
    first | rw [hm1 _ _, mulBilin_apply] | rw [hm2 _] | rw [hm3 _] | rw [hm4]

end CodimOneDerived

end Papers.arxiv_2204_09474
