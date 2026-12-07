module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.Basic
public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Orthogonal 3-Transposition Groups over $\mathbb{F}_3$: Forms, Centers, Witt Extension, and Duality

This module develops the structural foundations for the orthogonal 3-transposition groups
$O_n^{\mu,\pi}(3)$ and $PO_n^{\mu,\pi}(3)$ over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ from Sections
2–4 of `arXiv:2203.10801`:

1. Standard quadratic forms `orthFormPlusF3` ($\mu = +$) and `orthFormMinusF3` ($\mu = -$) on
   `Fin n → ZMod 3`, polar bilinear forms, and nondegeneracy.
2. Orthogonal reflections `orthReflectionF3`, reflection-generated subgroups
   `orthReflectionGroupF3` ($O_n^{\mu,\pi}(3)$), projective quotients `projOrthGroupF3`
   ($PO_n^{\mu,\pi}(3)$), and their 3-transposition group structures.
3. Scalar-center classification (`center_orthReflectionGroupF3_plus_eq_scalar` for $n \ge 3$ and
   `center_orthReflectionGroupF3_minus_eq_scalar` for $n \ge 4$) and injectivity of the central
   quotient map on reflections.
4. Witt-type chain extension over $\mathbb{F}_3$ (`exists_extend_orthF3Chain`, Lemma 4 / `main`).
5. Sign-duality equivalences (`transpositionMulEquiv_projOrthPlusMinusF3_odd`,
   `transpositionMulEquiv_projOrthPlusMinusF3_even`,
   `transpositionMulEquiv_projOrthMinusMinusF3_odd`,
   `transpositionMulEquiv_projOrthMinusMinusF3_even`) corresponding to Section 2 line 93 and
   Section 4 line 189.

## Main declarations

- `Papers.arxiv_2203_10801.orthFormPlusF3`, `Papers.arxiv_2203_10801.orthFormMinusF3`
- `Papers.arxiv_2203_10801.orthReflectionF3`, `Papers.arxiv_2203_10801.orthReflectionGroupF3`,
  `Papers.arxiv_2203_10801.orthReflectionGenSetF3`, `Papers.arxiv_2203_10801.projOrthGroupF3`,
  `Papers.arxiv_2203_10801.projOrthReflectionSetF3`,
  `Papers.arxiv_2203_10801.orthReflectionScalarSubgroupF3`,
  `Papers.arxiv_2203_10801.pglOrthGroupF3`, `Papers.arxiv_2203_10801.pglOrthReflectionSetF3`,
  `Papers.arxiv_2203_10801.transpositionMulEquiv_pglOrthPlusF3`,
  `Papers.arxiv_2203_10801.transpositionMulEquiv_pglOrthMinusF3`
- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_orthReflectionGroupF3`,
  `Papers.arxiv_2203_10801.isThreeTranspositionGroup_projOrthGroupF3_plus`,
  `Papers.arxiv_2203_10801.isThreeTranspositionGroup_projOrthGroupF3_minus`
- `Papers.arxiv_2203_10801.exists_extend_orthF3Chain`
- `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthPlusMinusF3_odd`,
  `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthPlusMinusF3_even`,
  `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthMinusMinusF3_odd`,
  `Papers.arxiv_2203_10801.transpositionMulEquiv_projOrthMinusMinusF3_even`

## Source correspondence

- `main.tex`:
  - Section 2 orthogonal $\mathbb{F}_3$ notation & sign-duality (lines 90, 92–93):
    `orthFormPlusF3`, `orthFormMinusF3`, `orthReflectionGroupF3`, `projOrthGroupF3`,
    `commute_orthReflectionF3_iff_of_ne`, `transpositionMulEquiv_projOrthPlusMinusF3_odd`,
    `transpositionMulEquiv_projOrthPlusMinusF3_even`.
  - Lemma 4 (`main`, lines 117–122, orthogonal $\mathbb{F}_3$ case): `exists_extend_orthF3Chain`.
  - Section 4 sign-duality remark (line 189):
    `transpositionMulEquiv_projOrthMinusMinusF3_odd`,
    `transpositionMulEquiv_projOrthMinusMinusF3_even`.
-/

public section

namespace Papers.arxiv_2203_10801

section PrivateHelpers

scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- `Invertible` structure on any nonzero element of `ZMod 3`. -/
@[expose, instance_reducible] noncomputable def zmod3Invertible {x : ZMod 3} (hx : x ≠ 0) :
    Invertible x :=
  invertibleOfNonzero hx

lemma zmod3_unit_sq_val (π : (ZMod 3)ˣ) : ((π : ZMod 3)) ^ 2 = 1 := by
  fin_cases π <;> rfl

lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = -1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

lemma eq_zero_of_neg_eq_self_f3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {y : V} (hy : -y = y) : y = 0 := by
  have h0 : (3 : ZMod 3) • y = 0 := by rw [show (3 : ZMod 3) = 0 from rfl, zero_smul]
  rw [show (3 : ZMod 3) = 1 + 1 + 1 from rfl, add_smul, add_smul, one_smul] at h0
  calc y = y + (y + y + y) := by rw [h0, add_zero]
    _ = (y + -y) + (y + -y) := by nth_rw 2 [← hy]; nth_rw 4 [← hy]; module
    _ = 0 := by simp

end PrivateHelpers

section Forms

/-- The standard orthogonal quadratic form of discriminant `+1` on `Fin n → ZMod 3`,
defined by `Q(x) = -∑ i, x i ^ 2` so `(e_i, e_i) = 1` and `Q(v) = -(v, v)`. -/
@[expose] def orthFormPlusF3 (n : ℕ) : QuadraticForm (ZMod 3) (Fin n → ZMod 3) :=
  -∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i)

/-- Explicit definition of `orthFormPlusF3`. -/
theorem orthFormPlusF3_def (n : ℕ) :
    orthFormPlusF3 n = -∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i) := rfl

/-- Coordinate formula for `orthFormPlusF3`. -/
@[simp, grind =] theorem orthFormPlusF3_apply (n : ℕ) (x : Fin n → ZMod 3) :
    orthFormPlusF3 n x = -∑ i : Fin n, x i ^ 2 := by
  simp [orthFormPlusF3, sq]

/-- Polar bilinear form of `orthFormPlusF3`: `(x, y) = ∑ i, x i * y i`. -/
@[grind =] theorem orthFormPlusF3_polarBilin_apply (n : ℕ) (x y : Fin n → ZMod 3) :
    (orthFormPlusF3 n).polarBilin x y = ∑ i : Fin n, x i * y i := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, orthFormPlusF3_apply,
    orthFormPlusF3_apply, orthFormPlusF3_apply, sub_neg_eq_add, sub_neg_eq_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : (-2 : ZMod 3) = 1 := by decide
  calc -(x i + y i) ^ 2 + x i ^ 2 + y i ^ 2 = (-2 : ZMod 3) * (x i * y i) := by ring
    _ = x i * y i := by rw [h2, one_mul]

/-- Simp-normal polar formula for `orthFormPlusF3`. -/
@[simp] theorem orthFormPlusF3_polar (n : ℕ) (x y : Fin n → ZMod 3) :
    QuadraticMap.polar (orthFormPlusF3 n) x y = ∑ i : Fin n, x i * y i := by
  rw [← QuadraticMap.polarBilin_apply_apply, orthFormPlusF3_polarBilin_apply]

/-- The standard orthogonal quadratic form of discriminant `-1` (for `n ≥ 1`) on `Fin n → ZMod 3`,
defined by `Q(x) = -∑ i, (if i.1 + 1 = n then -1 else 1) * x i ^ 2`. -/
@[expose] def orthFormMinusF3 (n : ℕ) : QuadraticForm (ZMod 3) (Fin n → ZMod 3) :=
  -∑ i : Fin n,
    (if i.1 + 1 = n then (-1 : ZMod 3) else 1) • QuadraticMap.sq.comp (LinearMap.proj i)

/-- Explicit definition of `orthFormMinusF3`. -/
theorem orthFormMinusF3_def (n : ℕ) :
    orthFormMinusF3 n =
      -∑ i : Fin n,
        (if i.1 + 1 = n then (-1 : ZMod 3) else 1) • QuadraticMap.sq.comp (LinearMap.proj i) := rfl

/-- Coordinate formula for `orthFormMinusF3`. -/
@[simp, grind =] theorem orthFormMinusF3_apply (n : ℕ) (x : Fin n → ZMod 3) :
    orthFormMinusF3 n x =
      -∑ i : Fin n, (if i.1 + 1 = n then (-1 : ZMod 3) else 1) * x i ^ 2 := by
  simp only [orthFormMinusF3, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    QuadraticMap.comp_apply, QuadraticMap.sq_apply, LinearMap.proj_apply, sq]

/-- Polar bilinear form of `orthFormMinusF3`. -/
@[grind =] theorem orthFormMinusF3_polarBilin_apply (n : ℕ) (x y : Fin n → ZMod 3) :
    (orthFormMinusF3 n).polarBilin x y =
      ∑ i : Fin n, (if i.1 + 1 = n then (-1 : ZMod 3) else 1) * x i * y i := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, orthFormMinusF3_apply,
    orthFormMinusF3_apply, orthFormMinusF3_apply, sub_neg_eq_add, sub_neg_eq_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : (-2 : ZMod 3) = 1 := by decide
  set c : ZMod 3 := if i.1 + 1 = n then (-1 : ZMod 3) else 1
  calc -(c * (x i + y i) ^ 2) + c * x i ^ 2 + c * y i ^ 2
      = c * ((-2 : ZMod 3) * (x i * y i)) := by ring
    _ = c * x i * y i := by rw [h2, one_mul, mul_assoc]

/-- Simp-normal polar formula for `orthFormMinusF3`. -/
@[simp] theorem orthFormMinusF3_polar (n : ℕ) (x y : Fin n → ZMod 3) :
    QuadraticMap.polar (orthFormMinusF3 n) x y =
      ∑ i : Fin n, (if i.1 + 1 = n then (-1 : ZMod 3) else 1) * x i * y i := by
  rw [← QuadraticMap.polarBilin_apply_apply, orthFormMinusF3_polarBilin_apply]

/-- The polar bilinear form of any quadratic form over `ZMod 3` is symmetric. -/
theorem isSymm_polarBilin_f3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) : Q.polarBilin.IsSymm :=
  ⟨fun x y ↦ QuadraticMap.polar_comm Q x y⟩

private theorem nondegenerate_diag_polarBilin_f3 {n : ℕ}
    (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3))
    (d : Fin n → ZMod 3) (hd : ∀ i, d i ≠ 0)
    (hpolar : ∀ x y, Q.polarBilin x y = ∑ i : Fin n, d i * x i * y i) :
    Q.polarBilin.Nondegenerate := by
  have hleft : Q.polarBilin.SeparatingLeft := fun x hx ↦ funext fun i ↦ by
    have h := hx (Pi.single i 1)
    simp only [hpolar, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (hd i)
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (isSymm_polarBilin_f3 _).eq x y ▸ hy x⟩

/-- The polar bilinear form of `orthFormPlusF3 n` is nondegenerate. -/
theorem nondegenerate_orthFormPlusF3_polarBilin (n : ℕ) :
    (orthFormPlusF3 n).polarBilin.Nondegenerate :=
  nondegenerate_diag_polarBilin_f3 _ (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun x y ↦ by rw [orthFormPlusF3_polarBilin_apply]; simp)

/-- The polar bilinear form of `orthFormMinusF3 n` is nondegenerate. -/
theorem nondegenerate_orthFormMinusF3_polarBilin (n : ℕ) :
    (orthFormMinusF3 n).polarBilin.Nondegenerate :=
  nondegenerate_diag_polarBilin_f3 _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
    (fun i ↦ by split_ifs <;> decide) (orthFormMinusF3_polarBilin_apply n)

end Forms

section Reflections

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

private abbrev OrthGrp (Q : QuadraticForm (ZMod 3) V) := TauCeti.QuadraticMap.orthogonalGroup Q
private abbrev OrthLin (W : Type*) [AddCommGroup W] [Module (ZMod 3) W] := W ≃ₗ[ZMod 3] W

/-- Orthogonal reflection in `v` for a vector with `Q v = (π : ZMod 3)` over `ZMod 3`. -/
@[expose] noncomputable def orthReflectionF3 (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) : TauCeti.QuadraticMap.orthogonalGroup Q :=
  @TauCeti.QuadraticMap.reflectionOrthogonal (ZMod 3) V _ _ _ Q v
    (zmod3Invertible (hv ▸ π.ne_zero))

/-- Explicit action of `orthReflectionF3 Q v hv` on a vector `y : V`. -/
@[simp, grind =] theorem orthReflectionF3_apply (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) (y : V) :
    ((orthReflectionF3 Q v hv : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[ZMod 3] V) y =
      y - ((π : ZMod 3) * Q.polarBilin v y) • v := by
  simp only [orthReflectionF3, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply, QuadraticMap.polarBilin_apply_apply]
  let _ : Invertible (Q v) := zmod3Invertible (hv ▸ π.ne_zero)
  have hinv : ⅟(Q v) * (π : ZMod 3) = 1 := by
    calc ⅟(Q v) * (π : ZMod 3) = ⅟(Q v) * Q v := by rw [← hv]
      _ = 1 := invOf_mul_self (Q v)
  rw [← mul_one (⅟(Q v)), ← zmod3_unit_sq_val π, sq, ← mul_assoc, hinv, one_mul]

/-- Evaluating `orthReflectionF3 Q v hv` on `v` gives `-v`. -/
@[grind =] theorem orthReflectionF3_apply_self (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) :
    ((orthReflectionF3 Q v hv : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[ZMod 3] V) v =
      -v := by
  rw [orthReflectionF3_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
    nsmul_eq_mul, Nat.cast_ofNat, hv,
    show (π : ZMod 3) * ((2 : ZMod 3) * (π : ZMod 3)) = 2 by
      linear_combination 2 * zmod3_unit_sq_val π, two_smul, sub_add_cancel_left]

/-- Every `orthReflectionF3 Q v hv` is an involution (`r * r = 1`). -/
@[simp] theorem orthReflectionF3_mul_self (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) :
    orthReflectionF3 Q v hv * orthReflectionF3 Q v hv = 1 :=
  @TauCeti.QuadraticMap.reflectionOrthogonal_mul_self (ZMod 3) V _ _ _ Q v
    (zmod3Invertible (hv ▸ π.ne_zero))

/-- Every `orthReflectionF3 Q v hv` is nontrivial. -/
theorem orthReflectionF3_ne_one (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) : orthReflectionF3 Q v hv ≠ 1 := by
  intro h; have h1 := congrArg (fun g : OrthGrp Q ↦ (g : OrthLin V) v) h
  simp only [orthReflectionF3_apply_self, Subgroup.coe_one, FunLike.coe_one_eq_id, id_eq] at h1
  rw [eq_zero_of_neg_eq_self_f3 h1, map_zero] at hv; exact π.ne_zero hv.symm

/-- Every `orthReflectionF3 Q v hv` has order `2`. -/
theorem orderOf_orthReflectionF3 (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) : orderOf (orthReflectionF3 Q v hv) = 2 :=
  orderOf_eq_prime (by rw [sq]; exact orthReflectionF3_mul_self Q v hv)
    (orthReflectionF3_ne_one Q v hv)

/-- Two reflections in vectors of norm `π` coincide if and only if the vectors agree up to sign. -/
theorem orthReflectionF3_eq_iff (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    {v u : V} (hv : Q v = (π : ZMod 3)) (hu : Q u = (π : ZMod 3)) :
    orthReflectionF3 Q v hv = orthReflectionF3 Q u hu ↔ v = u ∨ v = -u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have happ := congrArg (fun g : OrthGrp Q ↦ (g : OrthLin V) v) h
    simp only [orthReflectionF3_apply_self, orthReflectionF3_apply] at happ
    set c : ZMod 3 := -((π : ZMod 3) * Q.polarBilin u v)
    have hvc : v = c • u := by
      have h2v : (2 : ZMod 3) • v = ((π : ZMod 3) * Q.polarBilin u v) • u := by
        rw [two_smul, ← sub_sub_cancel v (((π : ZMod 3) * Q.polarBilin u v) • u),
          ← happ, sub_neg_eq_add]
      rwa [show (2 : ZMod 3) = -1 by decide, neg_smul, one_smul, neg_eq_iff_eq_neg, ← neg_smul]
        at h2v
    rcases zmod3_cases c with hc0 | hc1 | hcm1
    · exfalso; rw [hvc, hc0, zero_smul, map_zero] at hv; exact π.ne_zero hv.symm
    · exact Or.inl (by rw [hvc, hc1, one_smul])
    · exact Or.inr (by rw [hvc, hcm1, neg_smul, one_smul])
  · rcases h with rfl | rfl
    · rfl
    · ext y; simp only [orthReflectionF3_apply, map_neg, LinearMap.neg_apply, mul_neg, neg_smul_neg]

private lemma prod_orthReflectionF3_apply_right (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    {v u : V} (hv : Q v = (π : ZMod 3)) (hu : Q u = (π : ZMod 3)) :
    ((orthReflectionF3 Q v hv * orthReflectionF3 Q u hu : OrthGrp Q) : OrthLin V) u =
    -u + ((π : ZMod 3) * Q.polarBilin v u) • v := by
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, orthReflectionF3_apply_self, map_neg,
    orthReflectionF3_apply]; module

private lemma prod_orthReflectionF3_apply_left (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    {v u : V} (hv : Q v = (π : ZMod 3)) (hu : Q u = (π : ZMod 3)) :
    ((orthReflectionF3 Q v hv * orthReflectionF3 Q u hu : OrthGrp Q) : OrthLin V) v =
    -v + (-((π : ZMod 3) * Q.polarBilin v u) • u + (Q.polarBilin v u ^ 2) • v) := by
  have huv : Q.polarBilin u v = Q.polarBilin v u := QuadraticMap.polar_comm Q u v
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, orthReflectionF3_apply, huv, map_sub, map_smul,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, hv]
  rw [show (π : ZMod 3) * ((2 : ZMod 3) * (π : ZMod 3)) = 2 by
      linear_combination 2 * zmod3_unit_sq_val π, two_smul]
  simp only [← QuadraticMap.polarBilin_apply_apply, smul_sub, smul_smul,
    show ((π : ZMod 3) * Q.polarBilin v u) * ((π : ZMod 3) * Q.polarBilin v u) =
      Q.polarBilin v u ^ 2 by linear_combination Q.polarBilin v u ^ 2 * zmod3_unit_sq_val π]
  module

/-- Distinct reflections in `orthReflectionF3` commute iff their vectors are orthogonal. -/
theorem commute_orthReflectionF3_iff_of_ne (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    {v u : V} (hv : Q v = (π : ZMod 3)) (hu : Q u = (π : ZMod 3))
    (hne : orthReflectionF3 Q v hv ≠ orthReflectionF3 Q u hu) :
    Commute (orthReflectionF3 Q v hv) (orthReflectionF3 Q u hu) ↔ Q.polarBilin v u = 0 := by
  have huv : Q.polarBilin u v = Q.polarBilin v u := QuadraticMap.polar_comm Q u v
  refine ⟨fun hcomm ↦ ?_, fun hortho ↦ ?_⟩
  · have happ := congrArg (fun g : OrthGrp Q ↦ (g : OrthLin V) u) hcomm.eq
    rw [prod_orthReflectionF3_apply_right, prod_orthReflectionF3_apply_left, huv] at happ
    set a : ZMod 3 := (π : ZMod 3) * Q.polarBilin v u; have hsub := add_left_cancel happ
    have hrel : -a • v = (Q.polarBilin v u ^ 2) • u := by
      have h2a : (2 : ZMod 3) • (a • v) = -a • v := by
        rw [← smul_assoc, smul_eq_mul, show (2 : ZMod 3) = -1 by decide]; module
      calc -a • v = (a • v) + (a • v) := h2a.symm.trans (two_smul (ZMod 3) (a • v))
        _ = (a • v) + (-a • v + (Q.polarBilin v u ^ 2) • u) := by nth_rw 2 [hsub]
        _ = (Q.polarBilin v u ^ 2) • u := by module
    by_contra hb
    have hb2 : Q.polarBilin v u ^ 2 = 1 := by
      rcases zmod3_cases (Q.polarBilin v u) with h0 | h1 | hm1 <;>
        [exact absurd h0 hb; rw [h1]; rw [hm1]] <;> decide
    rw [hb2, one_smul] at hrel
    rcases zmod3_cases (-a) with hc0 | hc1 | hcm1
    · rw [hc0, zero_smul] at hrel; exfalso; rw [← hrel, map_zero] at hu; exact π.ne_zero hu.symm
    · exact hne ((orthReflectionF3_eq_iff Q hv hu).mpr (Or.inl (by rwa [hc1, one_smul] at hrel)))
    · refine hne ((orthReflectionF3_eq_iff Q hv hu).mpr (Or.inr ?_))
      rw [hcm1, neg_smul, one_smul] at hrel; exact neg_eq_iff_eq_neg.mp hrel
  · ext y; simp only [Subgroup.coe_mul, mul_apply_eq_comp, orthReflectionF3_apply, map_sub,
      map_smul, hortho, huv.trans hortho, mul_zero, zero_smul, sub_zero]; module

/-- If `Q.polarBilin v u ≠ 0`, then `(orthReflectionF3 Q v hv * orthReflectionF3 Q u hu) ^ 3 = 1`.
-/
theorem orthReflectionF3_mul_pow_three (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    {v u : V} (hv : Q v = (π : ZMod 3)) (hu : Q u = (π : ZMod 3))
    (hb : Q.polarBilin v u ≠ 0) :
    (orthReflectionF3 Q v hv * orthReflectionF3 Q u hu) ^ 3 = 1 := by
  set T := ((orthReflectionF3 Q v hv * orthReflectionF3 Q u hu : OrthGrp Q) : OrthLin V)
  set a : ZMod 3 := (π : ZMod 3) * Q.polarBilin v u
  have hb2 : Q.polarBilin v u ^ 2 = 1 := by
    rcases zmod3_cases (Q.polarBilin v u) with h0 | h1 | hm1 <;>
      [exact absurd h0 hb; rw [h1]; rw [hm1]] <;> decide
  have haa : ∀ w : V, (a * a) • w = w := fun w ↦ by
    rw [← sq, show a ^ 2 = (π : ZMod 3) ^ 2 * Q.polarBilin v u ^ 2 by ring,
      zmod3_unit_sq_val π, hb2, mul_one, one_smul]
  have hTu : T u = -u + a • v := prod_orthReflectionF3_apply_right Q hv hu
  have hTv : T v = (-a) • u := by
    have h1 := prod_orthReflectionF3_apply_left Q hv hu; rw [hb2, one_smul] at h1
    calc T v = -v + (-a • u + v) := h1
      _ = (-a) • u := by module
  have hu0 : u + T u + T (T u) = 0 := by
    have hT2u : T (T u) = (-a) • v := by
      rw [hTu, map_add, map_neg, map_smul, hTu, hTv]
      calc _ = (u - (a * a) • u) + (-a) • v := by module
        _ = (-a) • v := by rw [haa u, sub_self, zero_add]
    rw [hT2u, hTu]; module
  have hv0 : v + T v + T (T v) = 0 := by
    have hT2v : T (T v) = a • u - v := by
      rw [hTv, map_smul, hTu]; calc _ = a • u - (a * a) • v := by module
        _ = a • u - v := by rw [haa v]
    rw [hT2v, hTv]; module
  ext y; simp only [Subgroup.coe_pow, FunLike.coe_pow_eq_iterate, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq, Subgroup.coe_one, FunLike.coe_one_eq_id]
  change T (T (T y)) = y
  set x : ZMod 3 := (π : ZMod 3) * Q.polarBilin u y
  set z : ZMod 3 := (π : ZMod 3) * Q.polarBilin v y
  have hTy : T y = y - x • u + (a * x - z) • v := by
    simp only [T, Subgroup.coe_mul, mul_apply_eq_comp, orthReflectionF3_apply, map_sub, map_smul,
      x, z, a]; module
  have hT2y : T (T y) = T y - x • T u + (a * x - z) • T v := by
    conv_lhs => rw [hTy]; simp only [map_add, map_sub, map_smul]
  calc T (T (T y)) = T (T y) - x • T (T u) + (a * x - z) • T (T v) := by
        conv_lhs => rw [hT2y]; simp only [map_add, map_sub, map_smul]
    _ = y - x • (u + T u + T (T u)) + (a * x - z) • (v + T v + T (T v)) := by
        rw [hT2y, hTy]; module
    _ = y := by rw [hu0, hv0, smul_zero, smul_zero, sub_zero, add_zero]

/-- If `orthReflectionF3 Q v hv ≠ orthReflectionF3 Q u hu` and `Q.polarBilin v u ≠ 0`, the product
has order `3`. -/
theorem orderOf_orthReflectionF3_mul_eq_three (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    {v u : V} (hv : Q v = (π : ZMod 3)) (hu : Q u = (π : ZMod 3))
    (hne : orthReflectionF3 Q v hv ≠ orthReflectionF3 Q u hu) (hb : Q.polarBilin v u ≠ 0) :
    orderOf (orthReflectionF3 Q v hv * orthReflectionF3 Q u hu) = 3 :=
  orderOf_eq_prime (orthReflectionF3_mul_pow_three Q hv hu hb) fun h1 ↦ hne <|
    (mul_eq_one_iff_eq_inv.mp h1).trans
      (inv_eq_of_mul_eq_one_right (orthReflectionF3_mul_self Q u hu))

/-- The subgroup `O_n^{\mu,\pi}(3)` of `orthogonalGroup Q` generated by reflections in vectors of
quadratic value `(π : ZMod 3)`. -/
@[expose] def orthReflectionGroupF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Subgroup (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  Subgroup.closure {g | ∃ (v : V) (hv : Q v = (π : ZMod 3)), g = orthReflectionF3 Q v hv}

/-- Explicit definition of `orthReflectionGroupF3`. -/
theorem orthReflectionGroupF3_def (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    orthReflectionGroupF3 Q π =
      Subgroup.closure {g | ∃ (v : V) (hv : Q v = (π : ZMod 3)), g = orthReflectionF3 Q v hv} := rfl

/-- The generating set of reflections in `orthReflectionGroupF3 Q π`. -/
@[expose] def orthReflectionGenSetF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Set (orthReflectionGroupF3 Q π) :=
  {g | ∃ (v : V) (hv : Q v = (π : ZMod 3)),
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) = orthReflectionF3 Q v hv}

/-- Membership characterization for `orthReflectionGenSetF3`. -/
@[simp, grind =] theorem mem_orthReflectionGenSetF3_iff (Q : QuadraticForm (ZMod 3) V)
    (π : (ZMod 3)ˣ) (g : orthReflectionGroupF3 Q π) :
    g ∈ orthReflectionGenSetF3 Q π ↔
      ∃ (v : V) (hv : Q v = (π : ZMod 3)),
        (g : TauCeti.QuadraticMap.orthogonalGroup Q) = orthReflectionF3 Q v hv := Iff.rfl

/-- Bundled element of `orthReflectionGenSetF3 Q π` corresponding to `v` with
`Q v = (π : ZMod 3)`. -/
@[expose] noncomputable def orthReflectionGenF3 (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) : orthReflectionGroupF3 Q π :=
  ⟨orthReflectionF3 Q v hv, Subgroup.subset_closure ⟨v, hv, rfl⟩⟩

@[simp, grind =] theorem coe_orthReflectionGenF3 (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) :
    (orthReflectionGenF3 Q v hv : TauCeti.QuadraticMap.orthogonalGroup Q) =
      orthReflectionF3 Q v hv := rfl

theorem orthReflectionGenF3_mem (Q : QuadraticForm (ZMod 3) V) {π : (ZMod 3)ˣ}
    (v : V) (hv : Q v = (π : ZMod 3)) :
    orthReflectionGenF3 Q v hv ∈ orthReflectionGenSetF3 Q π := ⟨v, hv, rfl⟩

/-- The projective reflection-generated orthogonal group `PO_n^{\mu,\pi}(3)`, defined as the
quotient of `orthReflectionGroupF3 Q π` by its center. -/
abbrev projOrthGroupF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) : Type _ :=
  orthReflectionGroupF3 Q π ⧸ Subgroup.center (orthReflectionGroupF3 Q π)

/-- The image of `orthReflectionGenSetF3 Q π` in `projOrthGroupF3 Q π`. -/
@[expose] def projOrthReflectionSetF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Set (projOrthGroupF3 Q π) :=
  QuotientGroup.mk '' orthReflectionGenSetF3 Q π

/-- Explicit definition of `projOrthReflectionSetF3`. -/
theorem projOrthReflectionSetF3_def (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    projOrthReflectionSetF3 Q π = QuotientGroup.mk '' orthReflectionGenSetF3 Q π := rfl

/-- `orthReflectionGenSetF3 Q π` is closed under conjugation in `orthReflectionGroupF3 Q π`. -/
theorem conj_mem_orthReflectionGenSetF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ)
    (g : orthReflectionGroupF3 Q π) {d : orthReflectionGroupF3 Q π}
    (hd : d ∈ orthReflectionGenSetF3 Q π) : g * d * g⁻¹ ∈ orthReflectionGenSetF3 Q π := by
  obtain ⟨v, hv, hdv⟩ := hd; let gO : OrthGrp Q := g
  have hw := (TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup gO.2 v).trans hv
  refine ⟨(gO : OrthLin V) v, hw, ?_⟩; simp only [Subgroup.coe_mul, Subgroup.coe_inv, hdv]
  change gO * orthReflectionF3 Q v hv * gO⁻¹ = orthReflectionF3 Q ((gO : OrthLin V) v) hw
  unfold orthReflectionF3
  let _ : Invertible (Q v) := zmod3Invertible (hv ▸ π.ne_zero)
  let _ : Invertible (Q ((gO : OrthLin V) v)) := zmod3Invertible (hw ▸ π.ne_zero)
  exact (@TauCeti.QuadraticMap.mul_reflectionOrthogonal_mul_inv (ZMod 3) V _ _ _ Q gO v _ _).trans
    (by congr 1)

/-- `orthReflectionGenSetF3 Q π` generates `orthReflectionGroupF3 Q π`. -/
theorem closure_orthReflectionGenSetF3_eq_top (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Subgroup.closure (orthReflectionGenSetF3 Q π) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨g, hg⟩ _
  induction hg using Subgroup.closure_induction with
  | mem y hy => obtain ⟨v, hv, rfl⟩ := hy; exact Subgroup.subset_closure ⟨v, hv, rfl⟩
  | one => exact one_mem _
  | mul _ _ _ _ ihx ihy => exact mul_mem (ihx trivial) (ihy trivial)
  | inv _ _ ihx => exact inv_mem (ihx trivial)

/-- `(orthReflectionGroupF3 Q π, orthReflectionGenSetF3 Q π)` is a 3-transposition group for any
quadratic form `Q` over `ZMod 3` and `π : (ZMod 3)ˣ`. -/
theorem isThreeTranspositionGroup_orthReflectionGroupF3
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    PaperLib.Group.IsThreeTranspositionGroup (orthReflectionGroupF3 Q π)
      (orthReflectionGenSetF3 Q π) := by
  rw [PaperLib.Group.isThreeTranspositionGroup_iff, PaperLib.Group.isNTranspositionGroup_iff]
  refine ⟨le_rfl, fun d ⟨v, hv, hdv⟩ ↦ by
      rw [← Subgroup.orderOf_coe, hdv]; exact orderOf_orthReflectionF3 Q v hv,
    conj_mem_orthReflectionGenSetF3 Q π, closure_orthReflectionGenSetF3_eq_top Q π, ?_⟩
  rintro d₁ ⟨v₁, hv₁, hd₁⟩ d₂ ⟨v₂, hv₂, hd₂⟩
  rw [← Subgroup.orderOf_coe, show ((d₁ * d₂ : orthReflectionGroupF3 Q π) : OrthGrp Q) =
    orthReflectionF3 Q v₁ hv₁ * orthReflectionF3 Q v₂ hv₂ by simp [hd₁, hd₂]]
  by_cases heq : orthReflectionF3 Q v₁ hv₁ = orthReflectionF3 Q v₂ hv₂
  · rw [heq, orthReflectionF3_mul_self, orderOf_one]; decide
  · by_cases hb : Q.polarBilin v₁ v₂ = 0
    · have hcomm := (commute_orthReflectionF3_iff_of_ne Q hv₁ hv₂ heq).mpr hb
      rw [orderOf_eq_prime
        (by rw [sq, ← mul_assoc, mul_assoc (orthReflectionF3 Q v₁ hv₁), ← hcomm.eq,
          ← mul_assoc, orthReflectionF3_mul_self, one_mul, orthReflectionF3_mul_self])
        fun h1 ↦ heq <| (mul_eq_one_iff_eq_inv.mp h1).trans
          (inv_eq_of_mul_eq_one_right (orthReflectionF3_mul_self Q v₂ hv₂))]; decide
    · rw [orderOf_orthReflectionF3_mul_eq_three Q hv₁ hv₂ heq hb]; decide

end Reflections

section CentralQuotientBridge

variable {G : Type*} [Group G]

/-- If `QuotientGroup.mk : G → G ⧸ N` avoids `1` on a conjugation-invariant set `D` of
involutions generating a 3-transposition group `(G, D)`, then `(G ⧸ N, mk '' D)` is
a 3-transposition group. -/
theorem isThreeTranspositionGroup_quotient_of_one_notMem {D : Set G}
    (hG : PaperLib.Group.IsThreeTranspositionGroup G D) (N : Subgroup G) [N.Normal]
    (hone : (1 : G ⧸ N) ∉ QuotientGroup.mk '' D) :
    PaperLib.Group.IsThreeTranspositionGroup (G ⧸ N) (QuotientGroup.mk '' D) := by
  rw [PaperLib.Group.isThreeTranspositionGroup_iff, PaperLib.Group.isNTranspositionGroup_iff]
  refine ⟨le_rfl, fun _ ⟨d, hd, h⟩ ↦ h ▸ orderOf_eq_prime
      (by rw [← QuotientGroup.mk_pow, hG.sq_eq_one hd, QuotientGroup.mk_one])
      (fun h1 ↦ hone ⟨d, hd, h1⟩),
    fun g' ↦ QuotientGroup.induction_on g' fun g _ ⟨d, hd, h⟩ ↦ h ▸
      ⟨g * d * g⁻¹, hG.conj_mem g hd, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩,
    ?_, ?_⟩
  · change Subgroup.closure ((QuotientGroup.mk' N) '' D) = ⊤
    rw [← MonoidHom.map_closure, hG.closure_eq_top, Subgroup.map_top, QuotientGroup.range_mk']
  · rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    have hdvd := orderOf_dvd_of_pow_eq_one (by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, pow_orderOf_eq_one,
        QuotientGroup.mk_one] :
      ((QuotientGroup.mk d₁ : G ⧸ N) * QuotientGroup.mk d₂) ^ orderOf (d₁ * d₂) = 1)
    exact ⟨Nat.pos_of_dvd_of_pos hdvd (hG.orderOf_mul_pos hd₁ hd₂),
      le_trans (Nat.le_of_dvd (hG.orderOf_mul_pos hd₁ hd₂) hdvd) (hG.orderOf_mul_le hd₁ hd₂)⟩

private lemma commute_quotient_iff_of_injOn {D : Set G}
    (hconj : ∀ g : G, ∀ d ∈ D, g * d * g⁻¹ ∈ D) (N : Subgroup G) [N.Normal]
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ N) D) {x y : G} (hy : y ∈ D) :
    Commute (QuotientGroup.mk x : G ⧸ N) (QuotientGroup.mk y) ↔ Commute x y := by
  refine ⟨fun hcomm ↦ ?_, fun hcomm ↦ hcomm.map (QuotientGroup.mk' N)⟩
  have hmk : (QuotientGroup.mk (x * y * x⁻¹) : G ⧸ N) = QuotientGroup.mk y := by
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hcomm ⊢
    rw [hcomm.eq, mul_inv_cancel_right]
  calc x * y = (x * y * x⁻¹) * x := (inv_mul_cancel_right _ _).symm
    _ = y * x := by rw [hinj (hconj x y hy) hy hmk]

/-- When `QuotientGroup.mk` is injective on `D` and `D` is conjugation-invariant,
`QuotientGroup.mk ∘ c` is a transposition chain in `mk '' D` iff `c` is in `D`. -/
theorem isTranspositionChain_quotient_iff_of_injOn {D : Set G}
    (hconj : ∀ g : G, ∀ d ∈ D, g * d * g⁻¹ ∈ D) (N : Subgroup G) [N.Normal]
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ N) D)
    {m : ℕ} {c : Fin m → G} (hcD : ∀ i, c i ∈ D) :
    PaperLib.Group.IsTranspositionChain (QuotientGroup.mk '' D)
        (QuotientGroup.mk ∘ c : Fin m → G ⧸ N) ↔
      PaperLib.Group.IsTranspositionChain D c := by
  rw [PaperLib.Group.isTranspositionChain_iff, PaperLib.Group.isTranspositionChain_iff]
  refine ⟨fun hq ↦ ⟨hcD, fun i j hij ↦ hq.2.1 (congrArg QuotientGroup.mk hij), fun i j hij ↦ ?_⟩,
    fun hc ↦ ⟨fun i ↦ ⟨c i, hcD i, rfl⟩, fun i j hij ↦ hc.2.1 (hinj (hcD i) (hcD j) hij),
      fun i j hij ↦ ?_⟩⟩
  · exact (commute_quotient_iff_of_injOn hconj N hinj (hcD j)).symm.trans (hq.2.2 i j hij)
  · exact (commute_quotient_iff_of_injOn hconj N hinj (hcD j)).trans (hc.2.2 i j hij)

/-- Every transposition chain in `QuotientGroup.mk '' D` lifts to a transposition chain in `D`
when `QuotientGroup.mk` is injective on `D`. -/
theorem exists_lift_transpositionChain_of_injOn {D : Set G}
    (hconj : ∀ g : G, ∀ d ∈ D, g * d * g⁻¹ ∈ D) (N : Subgroup G) [N.Normal]
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ N) D)
    {m : ℕ} {c' : Fin m → G ⧸ N}
    (hc' : PaperLib.Group.IsTranspositionChain (QuotientGroup.mk '' D) c') :
    ∃ c : Fin m → G,
      (∀ i, QuotientGroup.mk (c i) = c' i) ∧ PaperLib.Group.IsTranspositionChain D c := by
  choose c hcD hc_eq using fun i ↦ hc'.1 i
  refine ⟨c, hc_eq, (isTranspositionChain_quotient_iff_of_injOn hconj N hinj hcD).mp ?_⟩
  rwa [show (QuotientGroup.mk ∘ c : Fin m → G ⧸ N) = c' from funext hc_eq]

section ScalarCenter

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- Standard coordinate basis vector `e_k` in `Fin n → ZMod 3`. -/
@[expose] def eF3 (n k : ℕ) : Fin n → ZMod 3 := fun i ↦ if i.1 = k then 1 else 0
/-- Adjacent root difference `e_k - e_{k+1}` in `Fin n → ZMod 3`. -/
@[expose] def diffF3 (n k : ℕ) : Fin n → ZMod 3 :=
  fun i ↦ (if i.1 = k then (1 : ZMod 3) else 0) - (if i.1 = k + 1 then 1 else 0)
@[simp] lemma diffF3_apply (n k : ℕ) (i : Fin n) :
    diffF3 n k i = (if i.1 = k then (1 : ZMod 3) else 0) - (if i.1 = k + 1 then 1 else 0) := rfl
/-- Sum `e_0 + e_1` of the first two standard basis vectors in `Fin n → ZMod 3`. -/
@[expose] def sum01F3 (n : ℕ) : Fin n → ZMod 3 :=
  fun i ↦ (if i.1 = 0 then (1 : ZMod 3) else 0) + (if i.1 = 1 then 1 else 0)

private lemma sum_single_f3 {n : ℕ} (a : Fin n) (f : Fin n → ZMod 3)
    (hzero : ∀ i : Fin n, i ≠ a → f i = 0) : ∑ i : Fin n, f i = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ hzero i hi) (fun h ↦ absurd (Finset.mem_univ _) h)

lemma sum_two_points_f3 {n : ℕ} (a b : Fin n) (hab : a ≠ b) (f : Fin n → ZMod 3)
    (hzero : ∀ i : Fin n, i ≠ a → i ≠ b → f i = 0) : ∑ i : Fin n, f i = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), ← add_assoc,
    Finset.sum_eq_zero fun i hi ↦ hzero i
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi), add_zero]

lemma sum_fin_f3 {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ZMod 3)
    (hzero : ∀ i : Fin n, i ∉ S → f i = 0) : ∑ i : Fin n, f i = ∑ i ∈ S, f i :=
  (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hzero i hi).symm

lemma sum_pair_val_f3 {n : ℕ} (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (f : Fin n → ZMod 3) (hz : ∀ i : Fin n, i.1 ≠ a → i.1 ≠ b → f i = 0) :
    ∑ i : Fin n, f i = f ⟨a, ha⟩ + f ⟨b, hb⟩ :=
  sum_two_points_f3 ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ne_of_val_ne hab) f fun i h1 h2 ↦
    hz i (Fin.val_ne_of_ne h1) (Fin.val_ne_of_ne h2)

lemma norm_diag_diffF3 {n k : ℕ} (hk : k + 1 < n)
    (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3)) (d : Fin n → ZMod 3)
    (hquad : ∀ x, Q x = -∑ i : Fin n, d i * x i ^ 2)
    (hd0 : d ⟨k, by omega⟩ = 1) (hd1 : d ⟨k + 1, hk⟩ = 1) : Q (diffF3 n k) = 1 := by
  rw [hquad, sum_pair_val_f3 k (k + 1) (by omega) hk (by omega) _ fun i ha hb ↦ by
    simp [diffF3, ha, hb]]
  simp only [diffF3, ↓reduceIte, show k ≠ k + 1 by omega, show k + 1 ≠ k by omega,
    sub_zero, zero_sub, hd0, hd1]; decide

lemma polar_diag_diffF3_left {n k : ℕ} (hk : k + 1 < n)
    (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3)) (d : Fin n → ZMod 3)
    (hpolar : ∀ x y, Q.polarBilin x y = ∑ i : Fin n, d i * x i * y i)
    (hd0 : d ⟨k, by omega⟩ = 1) (hd1 : d ⟨k + 1, hk⟩ = 1) (w : Fin n → ZMod 3) :
    Q.polarBilin (diffF3 n k) w = w ⟨k, by omega⟩ - w ⟨k + 1, hk⟩ := by
  rw [hpolar, sum_pair_val_f3 k (k + 1) (by omega) hk (by omega) _ fun i ha hb ↦ by
    simp [diffF3, ha, hb]]
  simp only [diffF3, ↓reduceIte, show k ≠ k + 1 by omega, show k + 1 ≠ k by omega,
    sub_zero, zero_sub, hd0, hd1]; ring

lemma orthFormPlusF3_diffF3 (n k : ℕ) (hk : k + 1 < n) :
    orthFormPlusF3 n (diffF3 n k) = 1 :=
  norm_diag_diffF3 hk _ (fun _ ↦ 1) (fun x ↦ by simp [orthFormPlusF3_apply]) rfl rfl

lemma orthFormPlusF3_sum01F3 (n : ℕ) (hn : 2 ≤ n) : orthFormPlusF3 n (sum01F3 n) = 1 := by
  rw [orthFormPlusF3_apply, sum_pair_val_f3 0 1 (by omega) (by omega) (by omega) _ fun i ha hb ↦ by
    simp [sum01F3, ha, hb]]; dsimp [sum01F3]; decide

lemma polar_plus_diffF3_succ (n k : ℕ) (hk : k + 2 < n) :
    (orthFormPlusF3 n).polarBilin (diffF3 n k) (diffF3 n (k + 1)) = -1 := by
  rw [polar_diag_diffF3_left (by omega) _ (fun _ ↦ 1)
    (fun x y ↦ by rw [orthFormPlusF3_polarBilin_apply]; simp) rfl rfl]
  simp only [diffF3, show ¬ (k = k + 1) by omega, show ¬ (k = k + 1 + 1) by omega,
    show ¬ (k + 1 = k + 1 + 1) by omega, ↓reduceIte]
  decide

lemma polar_plus_sum01F3_diff1 (n : ℕ) (hn : 3 ≤ n) :
    (orthFormPlusF3 n).polarBilin (sum01F3 n) (diffF3 n 1) = 1 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply,
    polar_diag_diffF3_left (by omega) _ (fun _ ↦ 1)
      (fun x y ↦ by rw [orthFormPlusF3_polarBilin_apply]; simp) rfl rfl]
  dsimp [sum01F3]; decide

lemma orthFormMinusF3_diffF3 (n k : ℕ) (hk : k + 2 < n) :
    orthFormMinusF3 n (diffF3 n k) = 1 :=
  norm_diag_diffF3 (by omega) _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
    (orthFormMinusF3_apply n) (by simp; omega) (by simp; omega)

lemma orthFormMinusF3_sum01F3 (n : ℕ) (hn : 3 ≤ n) : orthFormMinusF3 n (sum01F3 n) = 1 := by
  rw [orthFormMinusF3_apply, sum_pair_val_f3 0 1 (by omega) (by omega) (by omega) _
    fun i ha hb ↦ by simp [sum01F3, ha, hb]]
  suffices -((1 : ZMod 3) * 1 ^ 2 + 1 * 1 ^ 2) = 1 by
    simpa [sum01F3, show ¬ (1 = n) by omega, show ¬ (2 = n) by omega] using this
  decide

lemma polar_minus_diffF3_succ (n k : ℕ) (hk : k + 3 < n) :
    (orthFormMinusF3 n).polarBilin (diffF3 n k) (diffF3 n (k + 1)) = -1 := by
  rw [polar_diag_diffF3_left (by omega) _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
    (orthFormMinusF3_polarBilin_apply n) (by simp; omega) (by simp; omega)]
  simp only [diffF3, show ¬ (k = k + 1) by omega, show ¬ (k = k + 1 + 1) by omega,
    show ¬ (k + 1 = k + 1 + 1) by omega, ↓reduceIte]
  decide

lemma polar_minus_sum01F3_diff1 (n : ℕ) (hn : 4 ≤ n) :
    (orthFormMinusF3 n).polarBilin (sum01F3 n) (diffF3 n 1) = 1 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply,
    polar_diag_diffF3_left (by omega) _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
      (orthFormMinusF3_polarBilin_apply n) (by simp; omega) (by simp; omega)]
  dsimp [sum01F3]; decide

private lemma center_apply_norm_one_eq_smul (Q : QuadraticForm (ZMod 3) V)
    {z : orthReflectionGroupF3 Q 1} (hz : z ∈ Subgroup.center (orthReflectionGroupF3 Q 1))
    {v : V} (hv : Q v = 1) :
    ∃ ε : ZMod 3, (ε = 1 ∨ ε = -1) ∧ ((z : OrthGrp Q) : OrthLin V) v = ε • v := by
  let zO : OrthGrp Q := z; let w : V := (zO : OrthLin V) v
  have hw : Q w = 1 := (TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup zO.2 v).trans hv
  have hcomm := ((Subgroup.mem_center_iff.mp hz) (orthReflectionGenF3 Q v hv)).symm
  have hconj : zO * orthReflectionF3 Q (π := 1) v hv * zO⁻¹ = orthReflectionF3 Q (π := 1) v hv := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_orthReflectionGenF3] using
      congrArg (fun g : orthReflectionGroupF3 Q 1 ↦ (g : OrthGrp Q))
        (by rw [hcomm, mul_inv_cancel_right] :
          z * orthReflectionGenF3 Q v hv * z⁻¹ = orthReflectionGenF3 Q v hv)
  have hconj' :
      zO * orthReflectionF3 Q (π := 1) v hv * zO⁻¹ = orthReflectionF3 Q (π := 1) w hw := by
    unfold orthReflectionF3
    let _ : Invertible (Q v) := zmod3Invertible (by rw [hv]; decide)
    let _ : Invertible (Q ((zO : OrthLin V) v)) := zmod3Invertible (by rw [hw]; decide)
    exact (@TauCeti.QuadraticMap.mul_reflectionOrthogonal_mul_inv (ZMod 3) V _ _ _ Q zO v _ _).trans
      (by congr 1)
  rcases (orthReflectionF3_eq_iff Q hw hv).mp (hconj'.symm.trans hconj) with h1 | hm1
  · exact ⟨1, .inl rfl, by simpa [w] using h1⟩
  · exact ⟨-1, .inr rfl, by simpa [w] using hm1⟩

private lemma center_same_sign_of_polar_ne_zero (Q : QuadraticForm (ZMod 3) V)
    {z : orthReflectionGroupF3 Q 1} {v₁ v₂ : V} {ε₁ ε₂ : ZMod 3}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hz₁ : ((z : OrthGrp Q) : OrthLin V) v₁ = ε₁ • v₁)
    (hz₂ : ((z : OrthGrp Q) : OrthLin V) v₂ = ε₂ • v₂)
    (hb : Q.polarBilin v₁ v₂ ≠ 0) : ε₁ = ε₂ := by
  have hpres := TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup (z : OrthGrp Q).2 v₁ v₂
  rw [hz₁, hz₂] at hpres
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> try rfl
  · exfalso; rw [one_smul, neg_smul, one_smul] at hpres
    simp only [← QuadraticMap.polarBilin_apply_apply, map_neg] at hpres
    exact hb (eq_zero_of_neg_eq_self_f3 hpres)
  · exfalso; rw [neg_smul, one_smul, one_smul] at hpres
    simp only [← QuadraticMap.polarBilin_apply_apply, map_neg, LinearMap.neg_apply] at hpres
    exact hb (eq_zero_of_neg_eq_self_f3 hpres)

private lemma scalar_on_init_eF3 {n m : ℕ} (hm2 : 2 ≤ m)
    (zL : OrthLin (Fin n → ZMod 3)) (ε : ZMod 3)
    (hw : ∀ k, k + 1 < m → zL (diffF3 n k) = ε • diffF3 n k)
    (hu : zL (sum01F3 n) = ε • sum01F3 n) : ∀ k < m, zL (eF3 n k) = ε • eF3 n k := by
  have hsum : sum01F3 n + diffF3 n 0 = (2 : ZMod 3) • eF3 n 0 := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum01F3, diffF3, eF3]; ring
  have hz_sum := congrArg zL hsum
  rw [map_add, hu, hw 0 (by omega), ← smul_add, hsum, map_smul, smul_comm] at hz_sum
  have h4 : ∀ w : Fin n → ZMod 3, (2 : ZMod 3) • ((2 : ZMod 3) • w) = w := fun w ↦ by
    rw [← mul_smul, show (2 : ZMod 3) * 2 = 1 by decide, one_smul]
  have he0 : zL (eF3 n 0) = ε • eF3 n 0 := by
    calc _ = (2 : ZMod 3) • ((2 : ZMod 3) • zL (eF3 n 0)) := (h4 _).symm
      _ = (2 : ZMod 3) • ((2 : ZMod 3) • (ε • eF3 n 0)) := by rw [hz_sum]
      _ = ε • eF3 n 0 := h4 _
  intro k; induction k with
  | zero => intro _; exact he0
  | succ k ih =>
    intro hk; have hstep : eF3 n (k + 1) = eF3 n k - diffF3 n k := by
      ext i; simp only [Pi.sub_apply, eF3, diffF3]; ring
    have hk_eq := congrArg zL hstep
    rwa [map_sub, ih (by omega), hw k hk, ← smul_sub, ← hstep] at hk_eq

private lemma eq_smul_of_eF3 {n : ℕ} (zL : OrthLin (Fin n → ZMod 3)) (ε : ZMod 3)
    (he : ∀ i : Fin n, zL (eF3 n i.1) = ε • eF3 n i.1) (x : Fin n → ZMod 3) : zL x = ε • x := by
  have hx : x = ∑ i : Fin n, x i • eF3 n i.1 := by
    ext j; simp only [eF3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Fin.val_eq_val, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hx, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, he i, smul_comm]

private lemma center_scalar_on_diag_f3 {n bound : ℕ} (hb3 : 3 ≤ bound) (_hbn : bound ≤ n)
    (Q : QuadraticForm (ZMod 3) (Fin n → ZMod 3))
    {z : orthReflectionGroupF3 Q 1} (hz : z ∈ Subgroup.center (orthReflectionGroupF3 Q 1))
    (hdiff : ∀ k < bound - 1, Q (diffF3 n k) = 1)
    (hpolar : ∀ k, k + 1 < bound - 1 → Q.polarBilin (diffF3 n k) (diffF3 n (k + 1)) = -1)
    (hsum : Q (sum01F3 n) = 1) (hsum_p : Q.polarBilin (sum01F3 n) (diffF3 n 1) = 1) :
    ∃ ε : ZMod 3, (ε = 1 ∨ ε = -1) ∧
      ((z : OrthGrp Q) : OrthLin (Fin n → ZMod 3)) (diffF3 n 0) = ε • diffF3 n 0 ∧
      ∀ k < bound, ((z : OrthGrp Q) : OrthLin (Fin n → ZMod 3)) (eF3 n k) = ε • eF3 n k := by
  obtain ⟨ε, hε, hw0_eq⟩ := center_apply_norm_one_eq_smul Q hz (hdiff 0 (by omega))
  have hw_all : ∀ k < bound - 1,
      ((z : OrthGrp Q) : OrthLin (Fin n → ZMod 3)) (diffF3 n k) = ε • diffF3 n k := by
    intro k; induction k with
    | zero => intro _; exact hw0_eq
    | succ k ih =>
      intro hk; obtain ⟨ε', hε', hwk⟩ := center_apply_norm_one_eq_smul Q hz (hdiff (k + 1) hk)
      rwa [← center_same_sign_of_polar_ne_zero Q hε hε' (ih (by omega)) hwk
        (by rw [hpolar k hk]; decide)] at hwk
  obtain ⟨εu, hεu, hu_eq⟩ := center_apply_norm_one_eq_smul Q hz hsum
  rw [center_same_sign_of_polar_ne_zero Q hεu hε hu_eq (hw_all 1 (by omega))
    (by rw [hsum_p]; decide)] at hu_eq
  exact ⟨ε, hε, hw0_eq,
    scalar_on_init_eF3 (by omega) _ ε (fun k hk ↦ hw_all k (by omega)) hu_eq⟩

/-- Every central element of `O_n^{+,+}(3)` (`n ≥ 3`) acts as a scalar `±1` on `Fin n → ZMod 3`. -/
theorem center_orthReflectionGroupF3_plus_eq_scalar {n : ℕ} (hn : 3 ≤ n)
    {z : orthReflectionGroupF3 (orthFormPlusF3 n) 1}
    (hz : z ∈ Subgroup.center (orthReflectionGroupF3 (orthFormPlusF3 n) 1)) :
    ∃ ε : ZMod 3, (ε = 1 ∨ ε = -1) ∧
      ∀ x : Fin n → ZMod 3,
        ((z : TauCeti.QuadraticMap.orthogonalGroup (orthFormPlusF3 n)) :
          (Fin n → ZMod 3) ≃ₗ[ZMod 3] (Fin n → ZMod 3)) x = ε • x := by
  obtain ⟨ε, hε, _, he_all⟩ := center_scalar_on_diag_f3 hn le_rfl (orthFormPlusF3 n) hz
    (fun k hk ↦ orthFormPlusF3_diffF3 n k (by omega))
    (fun k hk ↦ polar_plus_diffF3_succ n k (by omega))
    (orthFormPlusF3_sum01F3 n (by omega)) (polar_plus_sum01F3_diff1 n hn)
  exact ⟨ε, hε, eq_smul_of_eF3 _ ε fun i ↦ he_all i.1 i.2⟩

/-- Every central element of `O_n^{-,+}(3)` (`n ≥ 4`) acts as a scalar `±1` on `Fin n → ZMod 3`. -/
theorem center_orthReflectionGroupF3_minus_eq_scalar {n : ℕ} (hn : 4 ≤ n)
    {z : orthReflectionGroupF3 (orthFormMinusF3 n) 1}
    (hz : z ∈ Subgroup.center (orthReflectionGroupF3 (orthFormMinusF3 n) 1)) :
    ∃ ε : ZMod 3, (ε = 1 ∨ ε = -1) ∧
      ∀ x : Fin n → ZMod 3,
        ((z : TauCeti.QuadraticMap.orthogonalGroup (orthFormMinusF3 n)) :
          (Fin n → ZMod 3) ≃ₗ[ZMod 3] (Fin n → ZMod 3)) x = ε • x := by
  obtain ⟨ε, hε, hw0_eq, he_init⟩ := center_scalar_on_diag_f3 (by omega) (by omega : n - 1 ≤ n)
    (orthFormMinusF3 n) hz (fun k hk ↦ orthFormMinusF3_diffF3 n k (by omega))
    (fun k hk ↦ polar_minus_diffF3_succ n k (by omega))
    (orthFormMinusF3_sum01F3 n (by omega)) (polar_minus_sum01F3_diff1 n hn)
  have hvlast_norm : orthFormMinusF3 n (eF3 n (n - 1)) = 1 := by
    rw [orthFormMinusF3_apply, sum_single_f3 ⟨n - 1, by omega⟩ _ fun i hi ↦ by
      simp [eF3, Fin.val_ne_of_ne hi]]
    simp [eF3, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  let vbridge : Fin n → ZMod 3 := fun i ↦ diffF3 n 0 i + eF3 n 2 i + eF3 n (n - 1) i
  have hvbridge_norm : orthFormMinusF3 n vbridge = 1 := by
    rw [orthFormMinusF3_apply, sum_fin_f3 ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      ⟨n - 1, by omega⟩} : Finset (Fin n)) _ fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
        simp [vbridge, diffF3, eF3, hi],
      Finset.sum_insert (by simp [Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton]
    suffices -((1 : ZMod 3) * 1 ^ 2 + 1 * (-1) ^ 2 + 1 * 1 ^ 2 + (-1) * 1 ^ 2) = 1 by
      simpa [vbridge, diffF3, eF3, show 0 ≠ n - 1 by omega, show 1 ≠ n - 1 by omega,
        show 2 ≠ n - 1 by omega, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
        show n - 1 ≠ 2 by omega, show ¬ (1 = n) by omega, show ¬ (2 = n) by omega,
        show ¬ (3 = n) by omega, show n - 1 + 1 = n by omega] using this
    decide
  obtain ⟨εb, hεb, hb_eq⟩ := center_apply_norm_one_eq_smul (orthFormMinusF3 n) hz hvbridge_norm
  rw [center_same_sign_of_polar_ne_zero (orthFormMinusF3 n) hεb hε hb_eq hw0_eq (by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply,
      polar_diag_diffF3_left (by omega) _ (fun i ↦ if i.1 + 1 = n then -1 else 1)
        (orthFormMinusF3_polarBilin_apply n) (by simp; omega) (by simp; omega)]
    suffices (1 : ZMod 3) + 1 ≠ 0 by
      simpa [vbridge, eF3, show 0 ≠ n - 1 by omega, show 1 ≠ n - 1 by omega] using this
    decide)] at hb_eq
  obtain ⟨εl, hεl, hl_eq⟩ := center_apply_norm_one_eq_smul (orthFormMinusF3 n) hz hvlast_norm
  rw [center_same_sign_of_polar_ne_zero (orthFormMinusF3 n) hεl hε hl_eq hb_eq (by
    rw [orthFormMinusF3_polarBilin_apply, sum_single_f3 ⟨n - 1, by omega⟩ _ fun i hi ↦ by
      simp [eF3, Fin.val_ne_of_ne hi]]
    simp [vbridge, diffF3, eF3, Nat.sub_add_cancel (by omega : 1 ≤ n),
      show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega])] at hl_eq
  refine ⟨ε, hε, eq_smul_of_eF3 _ ε fun i ↦ ?_⟩
  by_cases hi : i.1 + 1 = n
  · rw [show i.1 = n - 1 by omega]; exact hl_eq
  · exact he_init i.1 (by omega)

/-- When every central element of `orthReflectionGroupF3 Q 1` acts as a scalar `±1` and
`3 ≤ finrank (ZMod 3) V`, the quotient map `QuotientGroup.mk` is injective on
`orthReflectionGenSetF3 Q 1` and avoids `1`. -/
theorem injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    [Module.Finite (ZMod 3) V] (hdim : 3 ≤ Module.finrank (ZMod 3) V)
    (Q : QuadraticForm (ZMod 3) V)
    (hcent : ∀ z ∈ Subgroup.center (orthReflectionGroupF3 Q 1),
      ∃ ε : ZMod 3, (ε = 1 ∨ ε = -1) ∧
        ∀ x : V, ((z : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[ZMod 3] V) x = ε • x) :
    Set.InjOn (QuotientGroup.mk : orthReflectionGroupF3 Q 1 → projOrthGroupF3 Q 1)
      (orthReflectionGenSetF3 Q 1) ∧
    (1 : projOrthGroupF3 Q 1) ∉ projOrthReflectionSetF3 Q 1 := by
  have hno_neg : ∀ (g : OrthGrp Q) (v₁ v₂ : V),
      (∀ y, Q.polarBilin v₁ y = 0 → Q.polarBilin v₂ y = 0 → (g : OrthLin V) y = y) →
      ¬ ∀ x, (g : OrthLin V) x = (-1 : ZMod 3) • x := by
    intro g v₁ v₂ hfix hneg
    have hker : ∀ v : V, Module.finrank (ZMod 3) V ≤
        Module.finrank (ZMod 3) (LinearMap.ker (Q.polarBilin v)) + 1 := fun v ↦ by
      have := LinearMap.finrank_range_add_finrank_ker (Q.polarBilin v)
      have : Module.finrank (ZMod 3) (LinearMap.range (Q.polarBilin v)) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range (Q.polarBilin v))
      omega
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (Q.polarBilin v₁)) (LinearMap.ker (Q.polarBilin v₂))
    have h2 := Submodule.finrank_le
      (LinearMap.ker (Q.polarBilin v₁) ⊔ LinearMap.ker (Q.polarBilin v₂))
    have hk1 := hker v₁; have hk2 := hker v₂
    have hne : LinearMap.ker (Q.polarBilin v₁) ⊓ LinearMap.ker (Q.polarBilin v₂) ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at h1; omega
    obtain ⟨y, hym, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hym1 : Q.polarBilin v₁ y = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hym).1
    have hym2 : Q.polarBilin v₂ y = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hym).2
    have heqy : (-1 : ZMod 3) • y = y := (hneg y).symm.trans (hfix y hym1 hym2)
    rw [neg_smul, one_smul] at heqy
    exact hy0 (eq_zero_of_neg_eq_self_f3 heqy)
  refine ⟨?_, ?_⟩
  · rintro d₁ ⟨v₁, hv₁, hd₁⟩ d₂ ⟨v₂, hv₂, hd₂⟩ hmk
    obtain ⟨ε, hε, hscal⟩ := hcent (d₁⁻¹ * d₂) (QuotientGroup.eq.mp hmk)
    rcases hε with rfl | rfl
    · exact inv_mul_eq_one.mp (by ext z; simpa [one_smul] using hscal z)
    · exfalso
      refine hno_neg (d₁⁻¹ * d₂ : orthReflectionGroupF3 Q 1) v₁ v₂ (fun y hy₁ hy₂ ↦ ?_) hscal
      have hinv1 := inv_eq_of_mul_eq_one_left (congrArg
        (fun g : OrthGrp Q ↦ (g : OrthLin V)) (orthReflectionF3_mul_self Q v₁ hv₁))
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hd₁, hd₂, mul_apply_eq_comp, hinv1,
        orthReflectionF3_apply, hy₁, hy₂, mul_zero, zero_smul, sub_zero]
  · rintro ⟨d, ⟨v, hv, hdv⟩, h1⟩
    obtain ⟨ε, hε, hscal⟩ := hcent d ((QuotientGroup.eq_one_iff d).mp h1)
    rcases hε with rfl | rfl
    · have hd1 : d = 1 := by ext z; simpa [one_smul] using hscal z
      have hord := (isThreeTranspositionGroup_orthReflectionGroupF3 Q 1).orderOf_eq_two ⟨v, hv, hdv⟩
      rw [hd1, orderOf_one] at hord; omega
    · exfalso; refine hno_neg (d : orthReflectionGroupF3 Q 1) v v (fun y hy₁ _ ↦ ?_) hscal
      rw [hdv, orthReflectionF3_apply, hy₁, mul_zero, zero_smul, sub_zero]

/-- `PO_n^{+,+}(3)` (`n ≥ 3`) is a 3-transposition group. -/
theorem isThreeTranspositionGroup_projOrthGroupF3_plus {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Group.IsThreeTranspositionGroup (projOrthGroupF3 (orthFormPlusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) := by
  obtain ⟨_, hone⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simpa [Module.finrank_pi] using hn) (orthFormPlusF3 n)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar hn hz)
  exact isThreeTranspositionGroup_quotient_of_one_notMem
    (isThreeTranspositionGroup_orthReflectionGroupF3 (orthFormPlusF3 n) 1) _ hone

/-- `PO_n^{-,+}(3)` (`n ≥ 4`) is a 3-transposition group. -/
theorem isThreeTranspositionGroup_projOrthGroupF3_minus {n : ℕ} (hn : 4 ≤ n) :
    PaperLib.Group.IsThreeTranspositionGroup (projOrthGroupF3 (orthFormMinusF3 n) 1)
      (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) := by
  obtain ⟨_, hone⟩ := injOn_and_one_notMem_projOrthReflectionSetF3_of_scalar_center
    (by simpa [Module.finrank_pi] using (by omega : 3 ≤ n)) (orthFormMinusF3 n)
    (fun _ hz ↦ center_orthReflectionGroupF3_minus_eq_scalar hn hz)
  exact isThreeTranspositionGroup_quotient_of_one_notMem
    (isThreeTranspositionGroup_orthReflectionGroupF3 (orthFormMinusF3 n) 1) _ hone

end ScalarCenter

end CentralQuotientBridge

section ScalarProjective

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- The scalar subgroup `O_n^{\mu,\pi}(3) ∩ {±I}` of `orthReflectionGroupF3 Q π`. -/
@[expose] def orthReflectionScalarSubgroupF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Subgroup (orthReflectionGroupF3 Q π) where
  carrier := {g | ∃ ε : ZMod 3, (ε = 1 ∨ ε = -1) ∧
    ∀ x : V, ((g : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[ZMod 3] V) x = ε • x}
  one_mem' := ⟨1, .inl rfl, fun x ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨εa, hεa, ha⟩ ⟨εb, hεb, hb⟩
    refine ⟨εa * εb, ?_, fun x ↦ by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, hb, ha, smul_smul]⟩
    rcases hεa with rfl | rfl <;> rcases hεb with rfl | rfl <;> simp
  inv_mem' := by
    rintro a ⟨ε, hε, ha⟩
    refine ⟨ε, hε, fun x ↦ ((a : TauCeti.QuadraticMap.orthogonalGroup Q) :
      V ≃ₗ[ZMod 3] V).injective ?_⟩
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
    have hmul := congrArg (fun g : orthReflectionGroupF3 Q π ↦
      ((g : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[ZMod 3] V) x) (mul_inv_cancel a)
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, Subgroup.coe_one,
      FunLike.coe_one_eq_id, id_eq] at hmul
    rw [hmul, map_smul, ha, smul_smul, hε2, one_smul]

private lemma orthReflectionScalarSubgroupF3_le_center (Q : QuadraticForm (ZMod 3) V)
    (π : (ZMod 3)ˣ) :
    orthReflectionScalarSubgroupF3 Q π ≤ Subgroup.center (orthReflectionGroupF3 Q π) := by
  rintro z ⟨ε, _, hz⟩; rw [Subgroup.mem_center_iff]; intro g; ext x
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, hz, map_smul]

/-- `orthReflectionScalarSubgroupF3 Q π` is a normal (central) subgroup of
`orthReflectionGroupF3 Q π`. -/
instance instNormalOrthReflectionScalarSubgroupF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    (orthReflectionScalarSubgroupF3 Q π).Normal where
  conj_mem z hz g := by
    have hcomm := Subgroup.mem_center_iff.mp (orthReflectionScalarSubgroupF3_le_center Q π hz) g
    rwa [hcomm, mul_inv_cancel_right]

/-- The scalar projective orthogonal group `PO_n^{\mu,\pi}(3) = O_n^{\mu,\pi}(3) / (O ∩ {±I})`. -/
abbrev pglOrthGroupF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) : Type _ :=
  orthReflectionGroupF3 Q π ⧸ orthReflectionScalarSubgroupF3 Q π

/-- The image of `orthReflectionGenSetF3 Q π` in `pglOrthGroupF3 Q π`. -/
@[expose] def pglOrthReflectionSetF3 (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Set (pglOrthGroupF3 Q π) :=
  QuotientGroup.mk '' orthReflectionGenSetF3 Q π

/-- In `O_n^{+,+}(3)` (`n ≥ 3`), the scalar subgroup `O ∩ {±I}` equals the center. -/
theorem orthReflectionScalarSubgroupF3_eq_center_plus {n : ℕ} (hn : 3 ≤ n) :
    orthReflectionScalarSubgroupF3 (orthFormPlusF3 n) 1 =
      Subgroup.center (orthReflectionGroupF3 (orthFormPlusF3 n) 1) :=
  le_antisymm (orthReflectionScalarSubgroupF3_le_center _ _)
    (fun _ hz ↦ center_orthReflectionGroupF3_plus_eq_scalar hn hz)

/-- In `O_n^{-,+}(3)` (`n ≥ 4`), the scalar subgroup `O ∩ {±I}` equals the center. -/
theorem orthReflectionScalarSubgroupF3_eq_center_minus {n : ℕ} (hn : 4 ≤ n) :
    orthReflectionScalarSubgroupF3 (orthFormMinusF3 n) 1 =
      Subgroup.center (orthReflectionGroupF3 (orthFormMinusF3 n) 1) :=
  le_antisymm (orthReflectionScalarSubgroupF3_le_center _ _)
    (fun _ hz ↦ center_orthReflectionGroupF3_minus_eq_scalar hn hz)

private noncomputable def transpositionMulEquiv_pglOrth_of_eq_center
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ)
    (heq : orthReflectionScalarSubgroupF3 Q π = Subgroup.center (orthReflectionGroupF3 Q π)) :
    PaperLib.Group.TranspositionMulEquiv (pglOrthGroupF3 Q π) (pglOrthReflectionSetF3 Q π)
      (projOrthGroupF3 Q π) (projOrthReflectionSetF3 Q π) where
  toMulEquiv := QuotientGroup.quotientMulEquivOfEq heq
  map_set' := by
    ext q; simp only [Set.mem_image, pglOrthReflectionSetF3, projOrthReflectionSetF3]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨QuotientGroup.mk d, ⟨d, hd, rfl⟩, rfl⟩

/-- Canonical `TranspositionMulEquiv` identifying `pglOrthGroupF3 (orthFormPlusF3 n) 1` with
`projOrthGroupF3 (orthFormPlusF3 n) 1` for `n ≥ 3`. -/
noncomputable def transpositionMulEquiv_pglOrthPlusF3 {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Group.TranspositionMulEquiv (pglOrthGroupF3 (orthFormPlusF3 n) 1)
      (pglOrthReflectionSetF3 (orthFormPlusF3 n) 1)
      (projOrthGroupF3 (orthFormPlusF3 n) 1) (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) :=
  transpositionMulEquiv_pglOrth_of_eq_center (orthFormPlusF3 n) 1
    (orthReflectionScalarSubgroupF3_eq_center_plus hn)

/-- Canonical `TranspositionMulEquiv` identifying `pglOrthGroupF3 (orthFormMinusF3 n) 1` with
`projOrthGroupF3 (orthFormMinusF3 n) 1` for `n ≥ 4`. -/
noncomputable def transpositionMulEquiv_pglOrthMinusF3 {n : ℕ} (hn : 4 ≤ n) :
    PaperLib.Group.TranspositionMulEquiv (pglOrthGroupF3 (orthFormMinusF3 n) 1)
      (pglOrthReflectionSetF3 (orthFormMinusF3 n) 1)
      (projOrthGroupF3 (orthFormMinusF3 n) 1) (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) :=
  transpositionMulEquiv_pglOrth_of_eq_center (orthFormMinusF3 n) 1
    (orthReflectionScalarSubgroupF3_eq_center_minus hn)

end ScalarProjective

section WittChainExtension

/-- Recursive `±1` sign sequence matching adjacent polar inner products along two chains. -/
@[expose] def signSeqF3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q₁ Q₂ : QuadraticForm (ZMod 3) V) {m r : ℕ} (hmr : m ≤ r)
    (v : Fin m → V) (w : Fin r → V) : ℕ → ZMod 3
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < m then
      if Q₂.polarBilin (signSeqF3 Q₁ Q₂ hmr v w k • w ⟨k, Nat.lt_of_lt_of_le (by omega) hmr⟩)
          (w ⟨k + 1, Nat.lt_of_lt_of_le hk hmr⟩) =
          Q₁.polarBilin (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) then 1 else -1
    else 1

lemma signSeqF3_pm {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q₁ Q₂ : QuadraticForm (ZMod 3) V) {m r : ℕ} (hmr : m ≤ r)
    (v : Fin m → V) (w : Fin r → V) (k : ℕ) :
    signSeqF3 Q₁ Q₂ hmr v w k = 1 ∨ signSeqF3 Q₁ Q₂ hmr v w k = -1 := by
  cases k with | zero => exact Or.inl rfl | succ k => simp only [signSeqF3]; split_ifs <;> simp

lemma signSeqF3_polarBilin {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q₁ Q₂ : QuadraticForm (ZMod 3) V) {m r : ℕ} (hmr : m ≤ r)
    {v : Fin m → V} (hv : ∀ i, Q₁ (v i) = 1)
    (hv_chain : ∀ i j : Fin m, i ≠ j →
      (Q₁.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    {w : Fin r → V} (hw : ∀ j, Q₂ (w j) = 1)
    (hw_chain : ∀ i j : Fin r, i ≠ j →
      (Q₂.polarBilin (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    ∀ i j : Fin m,
      Q₂.polarBilin (signSeqF3 Q₁ Q₂ hmr v w i.1 • w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩)
        (signSeqF3 Q₁ Q₂ hmr v w j.1 • w ⟨j.1, Nat.lt_of_lt_of_le j.2 hmr⟩) =
      Q₁.polarBilin (v i) (v j) := by
  let s := signSeqF3 Q₁ Q₂ hmr v w
  have hs_pm : ∀ k, s k = 1 ∨ s k = -1 := signSeqF3_pm Q₁ Q₂ hmr v w
  have hs_ne : ∀ k, s k ≠ 0 := fun k ↦ by
    rcases hs_pm k with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> decide
  have hs_step : ∀ k (hk : k + 1 < m),
      Q₂.polarBilin (s k • w ⟨k, Nat.lt_of_lt_of_le (by omega) hmr⟩)
        (s (k + 1) • w ⟨k + 1, Nat.lt_of_lt_of_le hk hmr⟩) =
      Q₁.polarBilin (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := by
    intro k hk
    set bw : ZMod 3 := Q₂.polarBilin (s k • w ⟨k, Nat.lt_of_lt_of_le (by omega) hmr⟩)
      (w ⟨k + 1, Nat.lt_of_lt_of_le hk hmr⟩)
    set bv : ZMod 3 := Q₁.polarBilin (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩)
    have hbv_ne : bv ≠ 0 := fun h0 ↦
      ((hv_chain ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.ne_of_val_ne (by simp))).mp h0).1 rfl
    have hbw_ne : bw ≠ 0 := by
      dsimp [bw]; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_ne_zero (hs_ne k) fun h0 ↦
        ((hw_chain _ _ (Fin.ne_of_val_ne (by simp))).mp h0).1 rfl
    have hs1 : s (k + 1) = if bw = bv then 1 else -1 := dite_eq_left hk
    rw [hs1, map_smul (Q₂.polarBilin _), smul_eq_mul]
    change (if bw = bv then 1 else -1) * bw = bv
    split_ifs with heq
    · rw [one_mul]; exact heq
    · rcases zmod3_cases bw with h0 | h1 | hm1 <;> rcases zmod3_cases bv with g0 | g1 | gm1
      · exact absurd h0 hbw_ne
      · exact absurd h0 hbw_ne
      · exact absurd h0 hbw_ne
      · exact absurd g0 hbv_ne
      · exact absurd (h1.trans g1.symm) heq
      · rw [h1, gm1]; decide
      · exact absurd g0 hbv_ne
      · rw [hm1, g1]; decide
      · exact absurd (hm1.trans gm1.symm) heq
  intro i j; by_cases hij : i = j
  · subst hij; have hsq : s i.1 ^ 2 = 1 := by
      rcases hs_pm i.1 with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> decide
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat, hv, hw]
    calc s i.1 * (s i.1 * (2 * 1)) = 2 * (s i.1 ^ 2) := by ring
      _ = 2 * 1 := by rw [hsq]
  · by_cases hsucc : j.1 = i.1 + 1
    · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hsucc]; exact hs_step i.1 (by omega)
    · by_cases hpred : i.1 = j.1 + 1
      · simp only [QuadraticMap.polarBilin_apply_apply]
        rw [QuadraticMap.polar_comm Q₂ _ _, QuadraticMap.polar_comm Q₁ (v i) (v j)]
        simp only [← QuadraticMap.polarBilin_apply_apply]
        rw [show i = ⟨j.1 + 1, by omega⟩ from Fin.ext hpred]; exact hs_step j.1 (by omega)
      · have hv0 := (hv_chain i j hij).mpr ⟨fun h ↦ hsucc h.symm, fun h ↦ hpred h.symm⟩
        have hw0 := (hw_chain ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmr⟩
          (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))).mpr ⟨fun h ↦ hsucc h.symm, fun h ↦ hpred h.symm⟩
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hw0, hv0, mul_zero]

lemma linearIndependent_smul_pm_f3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {m : ℕ} {w : Fin m → V} (hw : LinearIndependent (ZMod 3) w)
    {s : Fin m → ZMod 3} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    LinearIndependent (ZMod 3) (fun i ↦ s i • w i) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hmul := Fintype.linearIndependent_iff.mp hw (fun i ↦ a i * s i)
    (by simpa only [smul_smul] using ha)
  exact fun i ↦ (mul_eq_zero.mp (hmul i)).resolve_right fun h0 ↦ by
    rcases hs i with h1 | hm1 <;> [rw [h1] at h0; rw [hm1] at h0] <;> contradiction

/-- **Lemma 4 (`main`)** for orthogonal spaces over $\mathbb{F}_3$: given a linearly independent
chain `v_0, ..., v_{m-1}` of norm-`1` vectors and a chain `w_0, ..., w_{r-1}` (`m ≤ r`) of
norm-`1` vectors whose first `m` vectors are linearly independent, there is an isometry
`g ∈ O(Q)` mapping `w_i` to `±v_i` for `i < m` and hence extending the chain to length `r`. -/
theorem exists_extend_orthF3Chain {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Module.Finite (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V)
    (hnd : Q.polarBilin.Nondegenerate) {m r : ℕ} (hmr : m ≤ r)
    {v : Fin m → V} (hv : ∀ i, Q (v i) = 1) (hv_li : LinearIndependent (ZMod 3) v)
    (hv_chain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    {w : Fin r → V} (hw : ∀ j, Q (w j) = 1)
    (hw_chain : ∀ i j : Fin r, i ≠ j →
      (Q.polarBilin (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    (hw_li : LinearIndependent (ZMod 3) (fun i : Fin m ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩)) :
    ∃ (g : TauCeti.QuadraticMap.orthogonalGroup Q) (c : Fin m → ZMod 3),
      (∀ i : Fin m, c i = 1 ∨ c i = -1) ∧
      (∀ i : Fin m,
        (g : V ≃ₗ[ZMod 3] V) (w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩) = c i • v i) := by
  let s := signSeqF3 Q Q hmr v w
  have hs_pm : ∀ k, s k = 1 ∨ s k = -1 := signSeqF3_pm Q Q hmr v w
  have hs_ne : ∀ k, s k ≠ 0 := fun k ↦ by
    rcases hs_pm k with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> decide
  let w' : Fin m → V := fun i ↦ s i.1 • w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩
  have hw'_li := linearIndependent_smul_pm_f3 hw_li (fun i ↦ hs_pm i.1)
  have hw'_bilin := signSeqF3_polarBilin Q Q hmr hv hv_chain hw hw_chain
  let b := Module.Basis.span hw'_li
  let f : Submodule.span (ZMod 3) (Set.range w') →ₗ[ZMod 3] V := b.constr (ZMod 3) v
  have hf_sum : ∀ x, f x = ∑ i : Fin m, b.repr x i • v i := fun x ↦ by
    conv_lhs => rw [← b.sum_repr x]; simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Module.Basis.constr_basis]
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, hf_sum] at hx
    rw [← b.sum_repr x]; simp [Fintype.linearIndependent_iff.mp hv_li (b.repr x) hx]
  have hf_bilin : ∀ x y : Submodule.span (ZMod 3) (Set.range w'),
      Q.polarBilin (f x) (f y) = Q.polarBilin x y := fun x y ↦ by
    have hval : ∀ z : Submodule.span (ZMod 3) (Set.range w'), (z : V) = ∑ i, b.repr z i • w' i :=
      fun z ↦ by conv_lhs => rw [← b.sum_repr z]; simp [b, Module.Basis.span_apply]
    rw [hf_sum x, hf_sum y, hval x, hval y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (b.repr y i * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hw'_bilin j i])
  obtain ⟨Φ, hΦ⟩ := LinearMap.BilinForm.IsSymm.exists_isometryGroup_extend
    (by decide : (2 : ZMod 3) ≠ 0) ⟨fun x y ↦ QuadraticMap.polar_comm Q x y⟩ hnd f hf_inj hf_bilin
  have horth_eq := TauCeti.QuadraticMap.orthogonalGroup_eq_isometryGroup_polarBilin
    (fun {a b} _ ↦ by revert a b; decide) Q
  refine ⟨⟨(Φ : V ≃ₗ[ZMod 3] V), horth_eq.symm ▸ Φ.2⟩, fun i ↦ (s i.1)⁻¹,
    fun i ↦ (hs_pm i.1).elim (fun h ↦ .inl (by dsimp; rw [h, inv_one]))
      (fun h ↦ .inr (by dsimp; rw [h, inv_neg, inv_one])), fun i ↦ ?_⟩
  have hw_eq : w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩ = (s i.1)⁻¹ • (b i : V) := by
    rw [congrArg Subtype.val (Module.Basis.span_apply hw'_li i)]
    simp only [smul_smul, inv_mul_cancel₀ (hs_ne i.1), one_smul]
  rw [hw_eq, map_smul, hΦ (b i), Module.Basis.constr_basis]

/-- Corollary of `exists_extend_orthF3Chain` when `m < r`: linear independence of the first `m`
vectors of `w` follows automatically from Lemma 3 (`small`). -/
theorem exists_extend_orthF3Chain_of_lt {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Module.Finite (ZMod 3) V] (Q : QuadraticForm (ZMod 3) V)
    (hnd : Q.polarBilin.Nondegenerate) {m r : ℕ} (hmr : m < r)
    {v : Fin m → V} (hv : ∀ i, Q (v i) = 1) (hv_li : LinearIndependent (ZMod 3) v)
    (hv_chain : ∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))
    {w : Fin r → V} (hw : ∀ j, Q (w j) = 1)
    (hw_chain : ∀ i j : Fin r, i ≠ j →
      (Q.polarBilin (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    ∃ (g : TauCeti.QuadraticMap.orthogonalGroup Q) (c : Fin m → ZMod 3),
      (∀ i : Fin m, c i = 1 ∨ c i = -1) ∧
      (∀ i : Fin m,
        (g : V ≃ₗ[ZMod 3] V) (w ⟨i.1, Nat.lt_trans i.2 hmr⟩) = c i • v i) :=
  exists_extend_orthF3Chain Q hnd (Nat.le_of_lt hmr) hv hv_li hv_chain hw hw_chain
    (linearIndependent_of_bilinChain Q.polarBilin
      (fun i : Fin (m + 1) ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmr⟩)
      (fun i j hij ↦ (hw_chain _ _ (Fin.ne_of_val_ne (by simp; omega))).mpr
        ⟨by simp; omega, by simp; omega⟩)
      (fun i h0 ↦ ((hw_chain _ _ (Fin.ne_of_val_ne (by simp))).mp h0).1 (by simp)))

end WittChainExtension

section SignDuality

/-- Helper lifting a `MulEquiv` between orthogonal groups that identifies reflection generators
into a `TranspositionMulEquiv` of reflection-generated subgroups. -/
noncomputable def transpositionMulEquiv_orthReflectionGroupF3_of_mulEquiv
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 3) V₁]
    [AddCommGroup V₂] [Module (ZMod 3) V₂]
    {Q₁ : QuadraticForm (ZMod 3) V₁} {Q₂ : QuadraticForm (ZMod 3) V₂}
    {π₁ π₂ : (ZMod 3)ˣ}
    (Φ : TauCeti.QuadraticMap.orthogonalGroup Q₁ ≃* TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (hfwd : ∀ (v : V₁) (hv : Q₁ v = (π₁ : ZMod 3)),
      ∃ (w : V₂) (hw : Q₂ w = (π₂ : ZMod 3)),
        Φ (orthReflectionF3 Q₁ v hv) = orthReflectionF3 Q₂ w hw)
    (hbwd : ∀ (w : V₂) (hw : Q₂ w = (π₂ : ZMod 3)),
      ∃ (v : V₁) (hv : Q₁ v = (π₁ : ZMod 3)),
        Φ (orthReflectionF3 Q₁ v hv) = orthReflectionF3 Q₂ w hw) :
    PaperLib.Group.TranspositionMulEquiv (orthReflectionGroupF3 Q₁ π₁)
      (orthReflectionGenSetF3 Q₁ π₁)
      (orthReflectionGroupF3 Q₂ π₂) (orthReflectionGenSetF3 Q₂ π₂) := by
  have hsub : Subgroup.map Φ.toMonoidHom (orthReflectionGroupF3 Q₁ π₁) =
      orthReflectionGroupF3 Q₂ π₂ := le_antisymm
    (by rw [Subgroup.map_le_iff_le_comap, orthReflectionGroupF3, Subgroup.closure_le]
        rintro g ⟨v, hv, rfl⟩; obtain ⟨w, hw, heq⟩ := hfwd v hv
        change Φ (orthReflectionF3 Q₁ v hv) ∈ orthReflectionGroupF3 Q₂ π₂
        rw [heq]; exact Subgroup.subset_closure ⟨w, hw, rfl⟩)
    (by rw [orthReflectionGroupF3, Subgroup.closure_le]
        rintro g ⟨w, hw, rfl⟩; obtain ⟨v, hv, heq⟩ := hbwd w hw
        exact ⟨orthReflectionF3 Q₁ v hv, Subgroup.subset_closure ⟨v, hv, rfl⟩, heq⟩)
  let eMul : orthReflectionGroupF3 Q₁ π₁ ≃* orthReflectionGroupF3 Q₂ π₂ :=
    (MulEquiv.subgroupMap Φ (orthReflectionGroupF3 Q₁ π₁)).trans (MulEquiv.subgroupCongr hsub)
  refine { toMulEquiv := eMul, map_set' := ?_ }
  ext x; simp only [Set.mem_image]; constructor
  · rintro ⟨d, ⟨v, hv, hdv⟩, rfl⟩; obtain ⟨w, hw, heq⟩ := hfwd v hv
    refine ⟨w, hw, Subtype.ext (by
      ext y; exact congrArg (fun g : TauCeti.QuadraticMap.orthogonalGroup Q₂ ↦
        (g : V₂ ≃ₗ[ZMod 3] V₂) y) (by
          change Φ (d : TauCeti.QuadraticMap.orthogonalGroup Q₁) = orthReflectionF3 Q₂ w hw
          rw [hdv, heq]))⟩
  · rintro ⟨w, hw, hxw⟩; obtain ⟨v, hv, heq⟩ := hbwd w hw
    refine ⟨orthReflectionGenF3 Q₁ v hv, ⟨v, hv, rfl⟩, Subtype.ext ?_⟩
    change Φ (orthReflectionF3 Q₁ v hv) = (x : TauCeti.QuadraticMap.orthogonalGroup Q₂)
    rw [heq, hxw]

/-- Negating both the quadratic form `Q` and the reflection value `π` yields an isomorphic
reflection-generated 3-transposition group `(O(-Q, -π), D_{-π}) ≃ (O(Q, π), D_π)`. -/
noncomputable def transpositionMulEquiv_orthReflectionGroupF3_neg
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    PaperLib.Group.TranspositionMulEquiv (orthReflectionGroupF3 (-Q) (-π))
      (orthReflectionGenSetF3 (-Q) (-π))
      (orthReflectionGroupF3 Q π) (orthReflectionGenSetF3 Q π) := by
  let Φ := MulEquiv.subgroupCongr (TauCeti.orthogonalGroup_neg (Q := Q))
  have hrefl : ∀ (v : V) (hv : (-Q) v = ((-π : (ZMod 3)ˣ) : ZMod 3)) (hv' : Q v = (π : ZMod 3)),
      Φ (orthReflectionF3 (-Q) v hv) = orthReflectionF3 Q v hv' := fun v hv hv' ↦ by
    ext y; simp only [Φ, MulEquiv.subgroupCongr_apply, orthReflectionF3_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, neg_apply, Units.val_neg]
    congr 2; ring
  exact transpositionMulEquiv_orthReflectionGroupF3_of_mulEquiv Φ
    (fun v hv ↦ ⟨v, neg_inj.mp (by simpa using hv), hrefl v hv _⟩)
    (fun v hv' ↦ ⟨v, by simp [hv'], hrefl v _ hv'⟩)

/-- An isometric equivalence `e : Q₁.IsometryEquiv Q₂` induces a `TranspositionMulEquiv`
between `(O(Q₁, π), D₁)` and `(O(Q₂, π), D₂)`. -/
noncomputable def transpositionMulEquiv_orthReflectionGroupF3_of_isometryEquiv
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 3) V₁]
    [AddCommGroup V₂] [Module (ZMod 3) V₂]
    {Q₁ : QuadraticForm (ZMod 3) V₁} {Q₂ : QuadraticForm (ZMod 3) V₂}
    (e : Q₁.IsometryEquiv Q₂) (π : (ZMod 3)ˣ) :
    PaperLib.Group.TranspositionMulEquiv (orthReflectionGroupF3 Q₁ π) (orthReflectionGenSetF3 Q₁ π)
      (orthReflectionGroupF3 Q₂ π) (orthReflectionGenSetF3 Q₂ π) := by
  have hrefl_map : ∀ (v : V₁) (hv : Q₁ v = (π : ZMod 3)),
      e.orthogonalGroupCongr (orthReflectionF3 Q₁ v hv) =
        orthReflectionF3 Q₂ (e v) ((e.map_app v).trans hv) := fun v hv ↦ by
    unfold orthReflectionF3
    let _ : Invertible (Q₁ v) := zmod3Invertible (hv ▸ π.ne_zero)
    let _ : Invertible (Q₂ (e v)) := zmod3Invertible (((e.map_app v).trans hv) ▸ π.ne_zero)
    exact (TauCeti.QuadraticMap.orthogonalGroupCongr_reflectionOrthogonal e v).trans (by congr 1)
  refine transpositionMulEquiv_orthReflectionGroupF3_of_mulEquiv e.orthogonalGroupCongr
    (fun v hv ↦ ⟨e v, (e.map_app v).trans hv, hrefl_map v hv⟩)
    (fun w hw ↦ ?_)
  have hv : Q₁ (e.symm w) = (π : ZMod 3) := (e.symm.map_app w).trans hw
  exact ⟨e.symm w, hv, by rw [hrefl_map (e.symm w) hv]; simp [e.apply_symm_apply]⟩

/-- A `TranspositionMulEquiv` between `(G₁, D₁)` and `(G₂, D₂)` descends to their central
quotients `(G₁ ⧸ Z(G₁), mk '' D₁)` and `(G₂ ⧸ Z(G₂), mk '' D₂)`. -/
def transpositionMulEquiv_quotient_center {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {D₁ : Set G₁} {D₂ : Set G₂} (e : PaperLib.Group.TranspositionMulEquiv G₁ D₁ G₂ D₂) :
    PaperLib.Group.TranspositionMulEquiv (G₁ ⧸ Subgroup.center G₁) (QuotientGroup.mk '' D₁)
      (G₂ ⧸ Subgroup.center G₂) (QuotientGroup.mk '' D₂) := by
  have hcent :
      Subgroup.map (e.toMulEquiv : G₁ →* G₂) (Subgroup.center G₁) = Subgroup.center G₂ := by
    ext y; simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, Subgroup.mem_center_iff]; constructor
    · rintro ⟨x, hx, rfl⟩ g₂
      simpa only [map_mul, MulEquiv.apply_symm_apply] using
        congrArg e.toMulEquiv (hx (e.toMulEquiv.symm g₂))
    · intro hy
      refine ⟨e.toMulEquiv.symm y, fun g₁ ↦ e.toMulEquiv.injective ?_, e.apply_symm_apply y⟩
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hy (e.toMulEquiv g₁)
  refine { toMulEquiv := QuotientGroup.congr _ _ e.toMulEquiv hcent, map_set' := ?_ }
  ext q; simp only [Set.mem_image]; constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨e d, e.apply_mem_iff.mpr hd, rfl⟩
  · rintro ⟨d', hd', rfl⟩; exact ⟨QuotientGroup.mk (e.symm d'),
      ⟨e.symm d', e.symm_apply_mem_iff.mpr hd', rfl⟩, by simp⟩

/-- Coordinate-pair similarity `(x_a, x_b) ↦ (x_a + x_b, x_a - x_b)` negating two squares over
`ZMod 3` (`2 = -1`). -/
@[expose] def pairRotF3 {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (Fin n → ZMod 3) ≃ₗ[ZMod 3] (Fin n → ZMod 3) where
  toFun x i := if i = a then x a + x b else if i = b then x a - x b else x i
  invFun x i := if i = a then -(x a + x b) else if i = b then -(x a - x b) else x i
  left_inv x := funext fun i ↦ by
    have h3 : (3 : ZMod 3) = 0 := rfl
    by_cases hi : i = a
    · simp only [hi, ↓reduceIte, hab.symm]; linear_combination -x a * h3
    · by_cases hj : i = b
      · simp only [hj, ↓reduceIte, hab.symm]; linear_combination -x b * h3
      · simp only [hi, hj, ↓reduceIte]
  right_inv x := funext fun i ↦ by
    have h3 : (3 : ZMod 3) = 0 := rfl
    by_cases hi : i = a
    · simp only [hi, ↓reduceIte, hab.symm]; linear_combination -x a * h3
    · by_cases hj : i = b
      · simp only [hj, ↓reduceIte, hab.symm]; linear_combination -x b * h3
      · simp only [hi, hj, ↓reduceIte]
  map_add' x y := funext fun i ↦ by
    by_cases hi : i = a <;> by_cases hj : i = b <;> simp [hi, hj, hab.symm] <;> ring
  map_smul' c x := funext fun i ↦ by
    by_cases hi : i = a <;> by_cases hj : i = b <;> simp [hi, hj, hab.symm, mul_add, mul_sub]

private lemma pairRotF3_sq_sum {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → ZMod 3) :
    ∑ i : Fin n, (pairRotF3 a b hab x i) ^ 2 = (∑ i : Fin n, x i ^ 2) + (x a ^ 2 + x b ^ 2) := by
  have hdiff : ∑ i : Fin n, ((pairRotF3 a b hab x i) ^ 2 - x i ^ 2) = x a ^ 2 + x b ^ 2 := by
    rw [sum_two_points_f3 a b hab _ fun i hia hib ↦ by simp [pairRotF3, hia, hib]]
    simp only [pairRotF3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hab.symm]
    ring
  rw [Finset.sum_sub_distrib] at hdiff; exact sub_eq_iff_eq_add'.mp hdiff

/-- Product of `k` disjoint coordinate-pair similarities on `Fin n → ZMod 3` (`2 * k ≤ n`). -/
@[expose] def rotEquivF3 : ∀ (k n : ℕ) (_ : 2 * k ≤ n),
    (Fin n → ZMod 3) ≃ₗ[ZMod 3] (Fin n → ZMod 3)
  | 0, n, _ => LinearEquiv.refl (ZMod 3) (Fin n → ZMod 3)
  | k + 1, n, hk => (rotEquivF3 k n (by omega)).trans
      (pairRotF3 ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ (Fin.ne_of_val_ne (by simp)))

private lemma rotEquivF3_apply_ge : ∀ (k n : ℕ) (hk : 2 * k ≤ n) (x : Fin n → ZMod 3) (i : Fin n),
    2 * k ≤ i.1 → rotEquivF3 k n hk x i = x i
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, hk, x, i, hi => by
    have hne0 : i ≠ ⟨2 * k, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : i ≠ ⟨2 * k + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [rotEquivF3, LinearEquiv.trans_apply, pairRotF3, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hne0, hne1, ↓reduceIte]
    exact rotEquivF3_apply_ge k n (by omega) x i (by omega)

private lemma rotEquivF3_sq_sum : ∀ (k n : ℕ) (hk : 2 * k ≤ n) (x : Fin n → ZMod 3),
    ∑ i : Fin n, (rotEquivF3 k n hk x i) ^ 2 =
      ∑ i : Fin n, (if i.1 < 2 * k then -(x i ^ 2) else x i ^ 2)
  | 0, _, _, _ => by simp [rotEquivF3]
  | k + 1, n, hk, x => by
    let a : Fin n := ⟨2 * k, by omega⟩; let b : Fin n := ⟨2 * k + 1, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
    simp only [rotEquivF3, LinearEquiv.trans_apply]
    rw [pairRotF3_sq_sum, rotEquivF3_sq_sum k n (by omega) x,
      rotEquivF3_apply_ge k n (by omega) x _ (by simp),
      rotEquivF3_apply_ge k n (by omega) x _ (by simp)]
    symm; rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      sum_two_points_f3 a b hab _ fun i hia hib ↦ by
        have ha' : i.1 ≠ 2 * k := fun h ↦ hia (Fin.ext h)
        have hb' : i.1 ≠ 2 * k + 1 := fun h ↦ hib (Fin.ext h)
        have hlt_iff : (i.1 < 2 * (k + 1)) ↔ (i.1 < 2 * k) := by omega
        simp [hlt_iff]]
    have h3 : (3 : ZMod 3) = 0 := rfl
    simp only [a, b, show 2 * k < 2 * (k + 1) by omega, show ¬ (2 * k < 2 * k) by omega,
      show 2 * k + 1 < 2 * (k + 1) by omega, show ¬ (2 * k + 1 < 2 * k) by omega, ↓reduceIte]
    linear_combination -(x ⟨2 * k, by omega⟩ ^ 2 + x ⟨2 * k + 1, by omega⟩ ^ 2) * h3

lemma orthFormMinusF3_apply_eq {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ZMod 3) :
    orthFormMinusF3 n y = orthFormPlusF3 n y + 2 * y ⟨n - 1, by omega⟩ ^ 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsum_erase : ∑ i ∈ Finset.univ.erase last,
      (if i.1 + 1 = n then (-1 : ZMod 3) else 1) * y i ^ 2 =
      ∑ i ∈ Finset.univ.erase last, y i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by dsimp [last]; omega)) (Finset.ne_of_mem_erase hi), one_mul]
  have hlast_ite : (if last.1 + 1 = n then (-1 : ZMod 3) else 1) = -1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [last]; omega) h
  rw [orthFormMinusF3_apply, orthFormPlusF3_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ y i ^ 2) (Finset.mem_univ last),
    hsum_erase, hlast_ite]
  change -((-1) * y last ^ 2 + _) = -(_ + _) + 2 * y last ^ 2
  ring

/-- Isometric equivalence `(-orthFormPlusF3 n).IsometryEquiv (orthFormPlusF3 n)` for `Even n`. -/
def isometryEquiv_neg_orthFormPlusF3_even (n : ℕ) (hn : Even n) :
    (-orthFormPlusF3 n).IsometryEquiv (orthFormPlusF3 n) where
  toLinearEquiv := rotEquivF3 (n / 2) n (by omega)
  map_app' x := by
    have h2n : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := hn; omega
    change orthFormPlusF3 n (rotEquivF3 (n / 2) n (by omega) x) = -orthFormPlusF3 n x
    rw [orthFormPlusF3_apply, orthFormPlusF3_apply, rotEquivF3_sq_sum,
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr (by have := i.isLt; omega),
      Finset.sum_neg_distrib, neg_neg]

/-- Isometric equivalence `(-orthFormPlusF3 n).IsometryEquiv (orthFormMinusF3 n)` for `Odd n`. -/
def isometryEquiv_neg_orthFormPlusF3_odd (n : ℕ) (hn : Odd n) :
    (-orthFormPlusF3 n).IsometryEquiv (orthFormMinusF3 n) where
  toLinearEquiv := rotEquivF3 (n / 2) n (by omega)
  map_app' x := by
    have hn1 : 1 ≤ n := hn.pos
    have h2n : 2 * (n / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
    let last : Fin n := ⟨n - 1, by omega⟩
    change orthFormMinusF3 n (rotEquivF3 (n / 2) n (by omega) x) = -orthFormPlusF3 n x
    rw [orthFormMinusF3_apply_eq hn1, show (⟨n - 1, by omega⟩ : Fin n) = last from rfl,
      orthFormPlusF3_apply, orthFormPlusF3_apply, neg_neg, rotEquivF3_sq_sum,
      rotEquivF3_apply_ge (n / 2) n (by omega) x last (by dsimp [last]; omega),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ last),
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr (by
        have hne := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
        have hilt := i.isLt; dsimp [last] at hne; omega),
      Finset.sum_neg_distrib, ite_eq_right_iff.mpr (by dsimp [last]; omega)]
    ring

/-- Isometric equivalence `(-orthFormMinusF3 n).IsometryEquiv (orthFormPlusF3 n)` for `Odd n`. -/
def isometryEquiv_neg_orthFormMinusF3_odd (n : ℕ) (hn : Odd n) :
    (-orthFormMinusF3 n).IsometryEquiv (orthFormPlusF3 n) where
  toLinearEquiv := (isometryEquiv_neg_orthFormPlusF3_odd n hn).symm.toLinearEquiv
  map_app' x := by
    have h := (isometryEquiv_neg_orthFormPlusF3_odd n hn).symm.map_app x
    change (-orthFormPlusF3 n) _ = _ at h; change _ = (-orthFormMinusF3 n) x
    simp only [neg_apply] at h ⊢; exact neg_eq_iff_eq_neg.mp h

/-- Isometric equivalence `(-orthFormMinusF3 n).IsometryEquiv (orthFormMinusF3 n)` for `Even n`. -/
def isometryEquiv_neg_orthFormMinusF3_even (n : ℕ) (hn : Even n) :
    (-orthFormMinusF3 n).IsometryEquiv (orthFormMinusF3 n) :=
  if h0 : n = 0 then
    { toLinearEquiv := LinearEquiv.refl (ZMod 3) (Fin n → ZMod 3)
      map_app' := fun x ↦ by subst h0; change orthFormMinusF3 0 x = -orthFormMinusF3 0 x; simp }
  else
    let m : ℕ := n / 2 - 1
    have hm2 : 2 * m + 2 = n := by obtain ⟨k, rfl⟩ := hn; omega
    let a : Fin n := ⟨2 * m, by omega⟩
    let b : Fin n := ⟨2 * m + 1, by omega⟩
    let sw := LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (Equiv.swap a b)
    { toLinearEquiv := (rotEquivF3 m n (by omega)).trans sw
      map_app' := fun x ↦ by
        have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
        change orthFormMinusF3 n (sw (rotEquivF3 m n (by omega) x)) = -orthFormMinusF3 n x
        rw [orthFormMinusF3_apply_eq (by omega), orthFormMinusF3_apply_eq (by omega),
          orthFormPlusF3_apply, orthFormPlusF3_apply]
        have hsw_sum : ∑ i : Fin n, (sw (rotEquivF3 m n (by omega) x) i) ^ 2 =
            ∑ i : Fin n, (rotEquivF3 m n (by omega) x i) ^ 2 :=
          Equiv.sum_comp (Equiv.swap a b) (fun i ↦ (rotEquivF3 m n (by omega) x i) ^ 2)
        have hsw_b : sw (rotEquivF3 m n (by omega) x) b = x a := by
          simpa [sw] using rotEquivF3_apply_ge m n (by omega) x a le_rfl
        have hrot_diff : (∑ i : Fin n, (rotEquivF3 m n (by omega) x i) ^ 2) -
            (∑ i : Fin n, -(x i ^ 2)) = 2 * x a ^ 2 + 2 * x b ^ 2 := by
          rw [rotEquivF3_sq_sum, ← Finset.sum_sub_distrib,
            sum_two_points_f3 a b hab _ fun i hia hib ↦ by
              have ha' : i.1 ≠ 2 * m := fun h ↦ hia (Fin.ext h)
              have hb' : i.1 ≠ 2 * m + 1 := fun h ↦ hib (Fin.ext h)
              have hilt := i.isLt
              simp [show i.1 < 2 * m by omega]]
          simp only [a, b, show ¬ (2 * m < 2 * m) by omega, show ¬ (2 * m + 1 < 2 * m) by omega,
            ↓reduceIte]; ring
        rw [show (⟨n - 1, by omega⟩ : Fin n) = b from Fin.ext (by dsimp [b]; omega),
          hsw_sum, hsw_b, eq_add_of_sub_eq hrot_diff, Finset.sum_neg_distrib]; ring }

/-- `TranspositionMulEquiv` between `projOrthGroupF3 Q₁ (-1)` and `projOrthGroupF3 Q₂ 1` induced by
an isometry equivalence `(-Q₁).IsometryEquiv Q₂`. -/
noncomputable def transpositionMulEquiv_projOrth_neg_of_isometryEquiv
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 3) V₁]
    [AddCommGroup V₂] [Module (ZMod 3) V₂]
    {Q₁ : QuadraticForm (ZMod 3) V₁} {Q₂ : QuadraticForm (ZMod 3) V₂}
    (e : (-Q₁).IsometryEquiv Q₂) :
    PaperLib.Group.TranspositionMulEquiv (projOrthGroupF3 Q₁ (-1))
      (projOrthReflectionSetF3 Q₁ (-1))
      (projOrthGroupF3 Q₂ 1) (projOrthReflectionSetF3 Q₂ 1) :=
  transpositionMulEquiv_quotient_center
    ((transpositionMulEquiv_orthReflectionGroupF3_neg Q₁ (-1)).symm.trans
      (transpositionMulEquiv_orthReflectionGroupF3_of_isometryEquiv e 1))

/-- **Sign-duality (line 189)**: for `Odd n`, `PO_n^{+,-}(3) ≃ PO_n^{-,+}(3)`. -/
noncomputable def transpositionMulEquiv_projOrthPlusMinusF3_odd (n : ℕ) (hn : Odd n) :
    PaperLib.Group.TranspositionMulEquiv (projOrthGroupF3 (orthFormPlusF3 n) (-1))
      (projOrthReflectionSetF3 (orthFormPlusF3 n) (-1))
      (projOrthGroupF3 (orthFormMinusF3 n) 1) (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) :=
  transpositionMulEquiv_projOrth_neg_of_isometryEquiv (isometryEquiv_neg_orthFormPlusF3_odd n hn)

/-- **Sign-duality (line 189)**: for `Even n`, `PO_n^{+,-}(3) ≃ PO_n^{+,+}(3)`. -/
noncomputable def transpositionMulEquiv_projOrthPlusMinusF3_even (n : ℕ) (hn : Even n) :
    PaperLib.Group.TranspositionMulEquiv (projOrthGroupF3 (orthFormPlusF3 n) (-1))
      (projOrthReflectionSetF3 (orthFormPlusF3 n) (-1))
      (projOrthGroupF3 (orthFormPlusF3 n) 1) (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) :=
  transpositionMulEquiv_projOrth_neg_of_isometryEquiv (isometryEquiv_neg_orthFormPlusF3_even n hn)

/-- **Sign-duality (line 189)**: for `Odd n`, `PO_n^{-,-}(3) ≃ PO_n^{+,+}(3)`. -/
noncomputable def transpositionMulEquiv_projOrthMinusMinusF3_odd (n : ℕ) (hn : Odd n) :
    PaperLib.Group.TranspositionMulEquiv (projOrthGroupF3 (orthFormMinusF3 n) (-1))
      (projOrthReflectionSetF3 (orthFormMinusF3 n) (-1))
      (projOrthGroupF3 (orthFormPlusF3 n) 1) (projOrthReflectionSetF3 (orthFormPlusF3 n) 1) :=
  transpositionMulEquiv_projOrth_neg_of_isometryEquiv (isometryEquiv_neg_orthFormMinusF3_odd n hn)

/-- **Sign-duality (line 189)**: for `Even n`, `PO_n^{-,-}(3) ≃ PO_n^{-,+}(3)`. -/
noncomputable def transpositionMulEquiv_projOrthMinusMinusF3_even (n : ℕ) (hn : Even n) :
    PaperLib.Group.TranspositionMulEquiv (projOrthGroupF3 (orthFormMinusF3 n) (-1))
      (projOrthReflectionSetF3 (orthFormMinusF3 n) (-1))
      (projOrthGroupF3 (orthFormMinusF3 n) 1) (projOrthReflectionSetF3 (orthFormMinusF3 n) 1) :=
  transpositionMulEquiv_projOrth_neg_of_isometryEquiv (isometryEquiv_neg_orthFormMinusF3_even n hn)

end SignDuality

end Papers.arxiv_2203_10801
