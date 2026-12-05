module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "C*-algebraic Schoenberg
   Conjecture", arXiv:2206.06653, https://arxiv.org/abs/2206.06653. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_2206_06653.ComplexPolynomials
public import Papers.arxiv_2206_06653.CStarPolynomials

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Commutative C*-Algebraic Schoenberg, de Bruin–Sharma, and Kushel–Tyaglov Theorems

This module establishes the scalar `ℂ` polynomial bridge and proves under standard Lean axioms
that all three C\*-algebraic derivative-zero inequalities proposed in K. Mahesh Krishna,
*"C\*-algebraic Schoenberg Conjecture"* (`arXiv:2206.06653v1`) — the C\*-algebraic Schoenberg
conjecture, the centered C\*-algebraic de Bruin–Sharma conjecture, and the C\*-algebraic
Kushel–Tyaglov conjecture with the `1 / d` inner coefficient — hold unconditionally for every
degree `d ≥ 2` on every commutative C\*-algebra, both unital (`[CommCStarAlgebra A]`) and
possibly non-unital (`[NonUnitalCommCStarAlgebra A]`).

For non-unital commutative C\*-algebras `A`, we pass to the minimal unitization
`A⁺¹ := Unitization ℂ A`, embed the spectral/star order via `Unitization.inr_le_inr_iff`, and
apply the Gelfand star-isomorphism
`gelfandStarTransform A⁺¹ : A⁺¹ ≃⋆ₐ[ℂ] C(characterSpace ℂ A⁺¹, ℂ)` to reduce positivity to
pointwise complex inequalities at each character `φ` of `A⁺¹`. Either `φ` annihilates `A` (in
which case all projected root tuples vanish identically) or `φ` restricts to a surjective
non-unital algebra homomorphism `A →ₙₐ[ℂ] ℂ`, transferring `IsNonUnitalDerivFactorization` to
`IsComplexDerivZeros` and invoking the scalar Malamud–Pereira, Cheung–Ng, and Kushel–Tyaglov
theorems. The unital `CommCStarAlgebra` theorems then follow immediately from the equivalence
between the unital and non-unital formulations for `d ≥ 2`.

We also prove that the printed `1 / d ^ 2` inner-coefficient variant of the C\*-algebraic
Kushel–Tyaglov conjecture fails already on the commutative scalar C\*-algebra `ℂ` at `d = 2`, and
we construct explicit infinite-dimensional witnesses on `C([0, 1], ℂ)` at `d = 3`, on
`C([0, 1], ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ` at `d = 2`, and on the genuinely non-unital
commutative C\*-algebra `C₀(ℕ, ℂ)` at `d = 3`.

## Main declarations

* `cstarPoly_complex_eq_eval`, `cstarPolyDeriv_complex_eq_eval_derivative`,
  `isCStarDerivFactorization_complex_iff`: scalar bridges between `cstarPoly`, `cstarPolyDeriv`,
  `IsCStarDerivFactorization` on `ℂ` and `complexFactorPoly`, `IsComplexDerivZeros` on `ℂ[X]`.
* `cstarSchoenbergConjectureAt_complex`, `cstarDeBruinSharmaConjectureAt_complex`,
  `cstarKushelTyaglovConjectureAt_complex`: all three C\*-algebraic conjectures hold on `ℂ` for all
  `d ≥ 2`.
* `not_cstarKushelTyaglovConjecturePrintedAt_complex_two`: the printed `1 / d ^ 2` variant fails on
  `ℂ` at `d = 2`.
* `nonUnitalCommCStar_schoenbergConjectureAt`, `nonUnitalCommCStar_deBruinSharmaConjectureAt`,
  `nonUnitalCommCStar_kushelTyaglovConjectureAt`: all three conjectures hold on every (possibly
  non-unital) commutative C\*-algebra for all `d ≥ 2`.
* `commCStar_cstarSchoenbergConjectureAt`, `commCStar_cstarDeBruinSharmaConjectureAt`,
  `commCStar_cstarKushelTyaglovConjectureAt`: all three conjectures hold on every unital
  commutative C\*-algebra for all `d ≥ 2`.
* `iccWitness_joint_cstar_inequalities`, `prodWitness_degree_two_schoenberg`,
  `c0NatWitness_joint_nonUnital_inequalities`: explicit infinite-dimensional examples on
  `C([0, 1], ℂ)`, `C([0, 1], ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ`, and `C₀(ℕ, ℂ)`.

## Source correspondence

* Section 1 bridged to Section 2:
  `cstarSchoenbergConjectureAt_complex`, `cstarDeBruinSharmaConjectureAt_complex`,
  `cstarKushelTyaglovConjectureAt_complex`, `commCStar_cstarSchoenbergConjectureAt`,
  `commCStar_cstarDeBruinSharmaConjectureAt`, `commCStar_cstarKushelTyaglovConjectureAt`,
  `nonUnitalCommCStar_schoenbergConjectureAt`, `nonUnitalCommCStar_deBruinSharmaConjectureAt`,
  `nonUnitalCommCStar_kushelTyaglovConjectureAt`.

## Formalization Notes

* In `arXiv:2206.06653v1`, Conjecture 2.4 (, lines 192 and 198) carries over the
  printed `1 / d ^ 2` inner coefficient from line 131 in the quadratic term
  `∑ a_j^2 - (1 / d ^ 2) (∑ a_k)^2`. Theorem
  `not_cstarKushelTyaglovConjecturePrintedAt_complex_two` shows that this printed formula already
  fails on the one-dimensional commutative C\*-algebra `ℂ` at `d = 2` for `a = ![1 + i, 1 - i]`,
  `b = ![1]`, whereas the `1 / d` formulation holds on all commutative C\*-algebras for all
  `d ≥ 2` (`commCStar_cstarKushelTyaglovConjectureAt`,
  `nonUnitalCommCStar_kushelTyaglovConjectureAt`).
-/

public section

noncomputable section

open Polynomial WeakDual
open scoped ComplexOrder CStarAlgebra ZeroAtInfty Topology

namespace Papers.arxiv_2206_06653

/-! ### Scalar `ℂ` polynomial bridges and fixed-algebra `ℂ` theorems -/

section ScalarBridge

/-- Over `ℂ`, evaluating the ordered C\*-algebraic polynomial `cstarPoly a` at `z` agrees with
evaluating `complexFactorPoly a : ℂ[X]` at `z`. -/
theorem cstarPoly_complex_eq_eval {d : ℕ} (a : Fin d → ℂ) (z : ℂ) :
    cstarPoly a z = (complexFactorPoly a).eval z := by
  rw [cstarPoly_eq_eval, complexFactorPoly_def]

/-- Over `ℂ`, evaluating the formal hat-omission derivative `cstarPolyDeriv a` at `z` agrees with
evaluating `(complexFactorPoly a).derivative` at `z`. -/
theorem cstarPolyDeriv_complex_eq_eval_derivative {d : ℕ} (a : Fin d → ℂ) (z : ℂ) :
    cstarPolyDeriv a z = (complexFactorPoly a).derivative.eval z := by
  rw [cstarPolyDeriv_eq_eval_derivative, complexFactorPoly_def]

/-- Over `ℂ`, the C\*-algebraic derivative factorization `IsCStarDerivFactorization a b` is
equivalent to the classical complex polynomial derivative-zeros predicate
`IsComplexDerivZeros a b`. -/
@[simp, grind =]
theorem isCStarDerivFactorization_complex_iff {d : ℕ} (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) :
    IsCStarDerivFactorization a b ↔ IsComplexDerivZeros a b := by
  rw [isCStarDerivFactorization_def, isComplexDerivZeros_iff_eval]
  refine forall_congr' fun z ↦ ?_
  rw [cstarPolyDeriv_complex_eq_eval_derivative, cstarPoly_complex_eq_eval, eval_complexFactorPoly]

private lemma complex_ofReal_le_ofReal_iff {x y : ℝ} : (x : ℂ) ≤ (y : ℂ) ↔ x ≤ y := by
  simp [Complex.le_def]

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_mul_star_self_sq (z : ℂ) : (z * star z) ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
  rw [complex_mul_star_self, ← Complex.ofReal_pow]; congr 1; ring

private lemma complex_real_smul_ofReal (r s : ℝ) : r • (s : ℂ) = ((r * s : ℝ) : ℂ) := by
  rw [Complex.real_smul, Complex.ofReal_mul]

private lemma complex_one_div_nat_smul (d : ℕ) (z : ℂ) :
    (1 / (d : ℝ)) • z = (1 / (d : ℂ)) * z := by
  rw [Complex.real_smul]; push_cast; rfl

private lemma complex_one_div_nat_sq_smul (d : ℕ) (z : ℂ) :
    (1 / (d : ℝ) ^ 2) • z = (1 / (d : ℂ) ^ 2) * z := by
  rw [Complex.real_smul]; push_cast; rfl

/-- The C\*-algebraic Schoenberg conjecture holds on the scalar C\*-algebra `ℂ` for every degree
`d ≥ 2`. -/
theorem cstarSchoenbergConjectureAt_complex {d : ℕ} (hd : 2 ≤ d) :
    CStarSchoenbergConjectureAt ℂ d := by
  rw [cstarSchoenbergConjectureAt_def]
  intro a b hfac
  have hsmp :=
    schoenberg_malamud_pereira hd a b ((isCStarDerivFactorization_complex_iff a b).mp hfac)
  have hright :
      ∑ k, b k * star (b k) ≤
        (1 / (d : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
          (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, a j * star (a j) := by
    simp only [complex_mul_star_self, ← Complex.ofReal_sum, complex_real_smul_ofReal,
      ← Complex.ofReal_add, complex_ofReal_le_ofReal_iff]
    exact hsmp
  exact ⟨hright, by simpa only [mul_comm (star _) _] using hright⟩

/-- The centered C\*-algebraic de Bruin–Sharma conjecture holds on the scalar C\*-algebra `ℂ` for
every degree `d ≥ 2`. -/
theorem cstarDeBruinSharmaConjectureAt_complex {d : ℕ} (hd : 2 ≤ d) :
    CStarDeBruinSharmaConjectureAt ℂ d := by
  rw [cstarDeBruinSharmaConjectureAt_def]
  intro a b hfac hsum
  have hdbs :=
    de_bruin_sharma_cheung_ng hd a b ((isCStarDerivFactorization_complex_iff a b).mp hfac) hsum
  have hright :
      ∑ k, (b k * star (b k)) ^ 2 ≤
        (2 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
          (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2 := by
    simp_rw [complex_mul_star_self_sq, complex_mul_star_self]
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_pow, complex_real_smul_ofReal,
      ← Complex.ofReal_add, complex_ofReal_le_ofReal_iff]
    exact hdbs
  exact ⟨hright, by simpa only [mul_comm (star _) _] using hright⟩

private lemma complex_kt_term4 {d : ℕ} (a : Fin d → ℂ) (j : Fin d) :
    a j * (a j + (1 / (d : ℝ)) • ∑ k, a k) *
        star (a j + (1 / (d : ℝ)) • ∑ k, a k) * star (a j) =
      ((‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k, a k‖ ^ 2 : ℝ) : ℂ) := by
  rw [complex_one_div_nat_smul]
  calc
    a j * (a j + (1 / (d : ℂ)) * ∑ k, a k) *
          star (a j + (1 / (d : ℂ)) * ∑ k, a k) * star (a j)
        = (a j * star (a j)) *
            ((a j + (1 / (d : ℂ)) * ∑ k, a k) * star (a j + (1 / (d : ℂ)) * ∑ k, a k)) := by ring
    _ = ((‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k, a k‖ ^ 2 : ℝ) : ℂ) := by
        rw [complex_mul_star_self, complex_mul_star_self, Complex.ofReal_mul]

private lemma complex_kt_term5 {d : ℕ} (a : Fin d → ℂ) :
    (∑ j : Fin d, a j * (∑ k, a k) * star (∑ k, a k) * star (a j)) =
      (((∑ j, ‖a j‖ ^ 2) * ‖∑ k, a k‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : ∀ j : Fin d,
      a j * (∑ k, a k) * star (∑ k, a k) * star (a j) =
        ((‖a j‖ ^ 2 * ‖∑ k, a k‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
    calc
      a j * (∑ k, a k) * star (∑ k, a k) * star (a j)
          = (a j * star (a j)) * ((∑ k, a k) * star (∑ k, a k)) := by ring
      _ = ((‖a j‖ ^ 2 * ‖∑ k, a k‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_mul_star_self, complex_mul_star_self, Complex.ofReal_mul]
  simp_rw [hpt, ← Complex.ofReal_sum, ← Finset.sum_mul]

private lemma cstarKushelTyaglovRightRHS_complex {d : ℕ} (a : Fin d → ℂ) :
    cstarKushelTyaglovRightRHS a =
      (((((d : ℝ) - 6) / (d : ℝ)) * (∑ j, ‖a j‖ ^ 4) +
          (1 / (d : ℝ) ^ 2) * (∑ j, ‖a j‖ ^ 2) ^ 2 +
          (1 / (d : ℝ) ^ 2) * ‖(∑ j, a j ^ 2) - (1 / (d : ℂ)) * (∑ k, a k) ^ 2‖ ^ 2 +
          (2 / (d : ℝ)) * (∑ j, ‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k, a k‖ ^ 2) -
          (4 / (d : ℝ) ^ 3) * (∑ j, ‖a j‖ ^ 2) * ‖∑ k, a k‖ ^ 2 : ℝ) : ℂ) := by
  rw [cstarKushelTyaglovRightRHS_def]
  simp_rw [complex_kt_term4, complex_kt_term5, complex_one_div_nat_smul, complex_mul_star_self_sq,
    complex_mul_star_self, ← Complex.ofReal_sum, ← Complex.ofReal_pow, complex_real_smul_ofReal]
  push_cast; ring

private lemma cstarKushelTyaglovLeftRHS_eq_rightRHS_comm {A : Type*} [CommCStarAlgebra A]
    {d : ℕ} (a : Fin d → A) :
    cstarKushelTyaglovLeftRHS a = cstarKushelTyaglovRightRHS a := by
  rw [cstarKushelTyaglovLeftRHS_def, cstarKushelTyaglovRightRHS_def]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (star (a j)) (a j)]
        · congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (star (a j)) (a j)]
      · rw [mul_comm (star _) _]
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The C\*-algebraic Kushel–Tyaglov conjecture (with the `1 / d` inner coefficient) holds on the
scalar C\*-algebra `ℂ` for every degree `d ≥ 2`. -/
theorem cstarKushelTyaglovConjectureAt_complex {d : ℕ} (hd : 2 ≤ d) :
    CStarKushelTyaglovConjectureAt ℂ d := by
  rw [cstarKushelTyaglovConjectureAt_def]
  intro a b hfac
  have hkt := kushel_tyaglov hd a b ((isCStarDerivFactorization_complex_iff a b).mp hfac)
  have hright : ∑ k, (b k * star (b k)) ^ 2 ≤ cstarKushelTyaglovRightRHS a := by
    rw [cstarKushelTyaglovRightRHS_complex]
    simp_rw [complex_mul_star_self_sq]
    simp only [← Complex.ofReal_sum, complex_ofReal_le_ofReal_iff]
    exact hkt
  refine ⟨hright, ?_⟩
  rw [cstarKushelTyaglovLeftRHS_eq_rightRHS_comm]
  simpa only [mul_comm (star _) _] using hright

private lemma cstarKushelTyaglovPrintedRightRHS_complex {d : ℕ} (a : Fin d → ℂ) :
    cstarKushelTyaglovPrintedRightRHS a = ((kushelTyaglovPrintedRHS a : ℝ) : ℂ) := by
  rw [cstarKushelTyaglovPrintedRightRHS_def, kushelTyaglovPrintedRHS_def,
    show (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • (∑ k, a k) ^ 2) =
      (∑ j, a j ^ 2 - (1 / (d : ℂ) ^ 2) * (∑ k, a k) ^ 2) by rw [complex_one_div_nat_sq_smul]]
  simp_rw [complex_kt_term4, complex_kt_term5, complex_mul_star_self_sq, complex_mul_star_self,
    ← Complex.ofReal_sum, ← Complex.ofReal_pow, complex_real_smul_ofReal]
  push_cast; ring

/-- The printed `1 / d ^ 2` variant of the C\*-algebraic Kushel–Tyaglov conjecture fails already on
the commutative scalar C\*-algebra `ℂ` at degree `d = 2` (witnessed by
`a = ![1 + Complex.I, 1 - Complex.I]` and `b = ![1]`, where `1 ≤ 1 / 4` fails). -/
theorem not_cstarKushelTyaglovConjecturePrintedAt_complex_two :
    ¬ CStarKushelTyaglovConjecturePrintedAt ℂ 2 := by
  intro hconj
  rw [cstarKushelTyaglovConjecturePrintedAt_def] at hconj
  have hfac : IsCStarDerivFactorization ![1 + Complex.I, 1 - Complex.I] ![1] :=
    (isCStarDerivFactorization_complex_iff _ _).mpr isComplexDerivZeros_counterexample_two
  have hle := (hconj ![1 + Complex.I, 1 - Complex.I] ![1] hfac).1
  rw [cstarKushelTyaglovPrintedRightRHS_complex] at hle
  simp_rw [complex_mul_star_self_sq] at hle
  simp only [← Complex.ofReal_sum, complex_ofReal_le_ofReal_iff] at hle
  rw [sum_norm_pow_four_counterexample_two, kushelTyaglovPrintedRHS_counterexample_two] at hle
  linarith

end ScalarBridge

/-! ### Commutative C*-algebras (non-unital and unital) via Gelfand duality -/

section CommutativeCStar

private lemma le_iff_forall_characterSpace {B : Type*} [CommCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {x y : B} :
    x ≤ y ↔ ∀ φ : characterSpace ℂ B, φ x ≤ φ y := by
  rw [← map_le_map_iff (gelfandStarTransform B), ContinuousMap.le_def]; rfl

private noncomputable def unitizationCharRestrict {A : Type*} [NonUnitalCommCStarAlgebra A]
    (φ : characterSpace ℂ (Unitization ℂ A)) : A →⋆ₙₐ[ℂ] ℂ :=
  (StarAlgHom.ofClass φ : Unitization ℂ A →⋆ₐ[ℂ] ℂ).toNonUnitalStarAlgHom.comp
    (Unitization.inrNonUnitalStarAlgHom ℂ A)

@[simp]
private lemma unitizationCharRestrict_apply {A : Type*} [NonUnitalCommCStarAlgebra A]
    (φ : characterSpace ℂ (Unitization ℂ A)) (x : A) :
    unitizationCharRestrict φ x = φ (x : Unitization ℂ A) := rfl

private lemma unitizationCharRestrict_real_smul {A : Type*} [NonUnitalCommCStarAlgebra A]
    (φ : characterSpace ℂ (Unitization ℂ A)) (r : ℝ) (x : A) :
    unitizationCharRestrict φ (r • x) = r • unitizationCharRestrict φ x := by
  have hr : r • x = (r : ℂ) • x := by rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]
  rw [hr, map_smul, Complex.real_smul, smul_eq_mul]

private lemma nonUnital_le_iff_forall_unitizationChar {A : Type*} [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x y : A} :
    x ≤ y ↔ ∀ φ : characterSpace ℂ (Unitization ℂ A),
      unitizationCharRestrict φ x ≤ unitizationCharRestrict φ y := by
  rw [← Unitization.inr_le_inr_iff (A := A), le_iff_forall_characterSpace]; rfl

private lemma nonUnital_and_le_of_forall_unitizationChar {A : Type*} [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x₁ y₁ x₂ y₂ : A}
    (h : ∀ φ : characterSpace ℂ (Unitization ℂ A),
      unitizationCharRestrict φ x₁ ≤ unitizationCharRestrict φ y₁ ∧
        unitizationCharRestrict φ x₂ ≤ unitizationCharRestrict φ y₂) :
    x₁ ≤ y₁ ∧ x₂ ≤ y₂ := by
  rwa [nonUnital_le_iff_forall_unitizationChar, nonUnital_le_iff_forall_unitizationChar,
    ← forall_and]

private lemma isCStarDerivFactorization_unitizationCharRestrict {A : Type*}
    [NonUnitalCommCStarAlgebra A] {d : ℕ} (hd : 2 ≤ d)
    {a : Fin d → A} {b : Fin (d - 1) → A} (hfac : IsNonUnitalDerivFactorization a b)
    (φ : characterSpace ℂ (Unitization ℂ A)) :
    IsCStarDerivFactorization (unitizationCharRestrict φ ∘ a) (unitizationCharRestrict φ ∘ b) := by
  by_cases hzero : ∀ u : A, unitizationCharRestrict φ u = 0
  · rw [isCStarDerivFactorization_complex_iff,
      show unitizationCharRestrict φ ∘ a = fun _ ↦ (0 : ℂ) from funext fun j ↦ hzero (a j),
      show unitizationCharRestrict φ ∘ b = fun _ ↦ (0 : ℂ) from funext fun k ↦ hzero (b k)]
    exact isComplexDerivZeros_const 0
  · push Not at hzero
    obtain ⟨u, hu⟩ := hzero
    have hsurj : Function.Surjective (unitizationCharRestrict φ) := fun ζ ↦
      ⟨(ζ * (unitizationCharRestrict φ u)⁻¹) • u, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one]⟩
    exact (isNonUnitalDerivFactorization_iff_cstar hd _ _).mp
      (hfac.map (unitizationCharRestrict φ) hsurj)

/-- The C\*-algebraic Schoenberg conjecture holds for every (possibly non-unital) commutative
C\*-algebra `A` and every degree `d ≥ 2`. -/
theorem nonUnitalCommCStar_schoenbergConjectureAt (A : Type*) [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d : ℕ} (hd : 2 ≤ d) :
    NonUnitalCStarSchoenbergConjectureAt A d := by
  rw [nonUnitalCStarSchoenbergConjectureAt_def]
  intro a b hfac
  refine nonUnital_and_le_of_forall_unitizationChar fun φ ↦ ?_
  have hC := ((cstarSchoenbergConjectureAt_def ℂ d).mp (cstarSchoenbergConjectureAt_complex hd))
    _ _ (isCStarDerivFactorization_unitizationCharRestrict hd hfac φ)
  exact ⟨by simpa only [map_add, unitizationCharRestrict_real_smul, map_sum, map_mul, map_star,
      Function.comp_apply] using hC.1,
    by simpa only [map_add, unitizationCharRestrict_real_smul, map_sum, map_mul, map_star,
      Function.comp_apply] using hC.2⟩

/-- The centered C\*-algebraic de Bruin–Sharma conjecture holds for every (possibly non-unital)
commutative C\*-algebra `A` and every degree `d ≥ 2`. -/
theorem nonUnitalCommCStar_deBruinSharmaConjectureAt (A : Type*) [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d : ℕ} (hd : 2 ≤ d) :
    NonUnitalCStarDeBruinSharmaConjectureAt A d := by
  rw [nonUnitalCStarDeBruinSharmaConjectureAt_def]
  intro a b hfac hsum
  refine nonUnital_and_le_of_forall_unitizationChar fun φ ↦ ?_
  have hsumC : ∑ j, (unitizationCharRestrict φ ∘ a) j = 0 := by
    simp only [Function.comp_apply, ← map_sum, hsum, map_zero]
  have hC := ((cstarDeBruinSharmaConjectureAt_def ℂ d).mp
    (cstarDeBruinSharmaConjectureAt_complex hd)) _ _
    (isCStarDerivFactorization_unitizationCharRestrict hd hfac φ) hsumC
  exact ⟨by simpa only [sq, map_add, unitizationCharRestrict_real_smul, map_sum, map_mul,
      map_star, Function.comp_apply] using hC.1,
    by simpa only [sq, map_add, unitizationCharRestrict_real_smul, map_sum, map_mul, map_star,
      Function.comp_apply] using hC.2⟩

/-- The C\*-algebraic Kushel–Tyaglov conjecture (with the `1 / d` inner coefficient) holds for
every (possibly non-unital) commutative C\*-algebra `A` and every degree `d ≥ 2`. -/
theorem nonUnitalCommCStar_kushelTyaglovConjectureAt (A : Type*) [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d : ℕ} (hd : 2 ≤ d) :
    NonUnitalCStarKushelTyaglovConjectureAt A d := by
  rw [nonUnitalCStarKushelTyaglovConjectureAt_def]
  intro a b hfac
  dsimp only
  refine nonUnital_and_le_of_forall_unitizationChar fun φ ↦ ?_
  obtain ⟨hC₁, hC₂⟩ := ((cstarKushelTyaglovConjectureAt_def ℂ d).mp
    (cstarKushelTyaglovConjectureAt_complex hd)) _ _
    (isCStarDerivFactorization_unitizationCharRestrict hd hfac φ)
  rw [cstarKushelTyaglovRightRHS_def] at hC₁
  rw [cstarKushelTyaglovLeftRHS_def] at hC₂
  exact ⟨by simpa only [sq, map_sub, map_add, unitizationCharRestrict_real_smul, map_sum, map_mul,
      map_star, Function.comp_apply] using hC₁,
    by simpa only [sq, map_sub, map_add, unitizationCharRestrict_real_smul, map_sum, map_mul,
      map_star, Function.comp_apply] using hC₂⟩

/-- The C\*-algebraic Schoenberg conjecture holds for every unital commutative C\*-algebra `A` and
every degree `d ≥ 2`. -/
theorem commCStar_cstarSchoenbergConjectureAt (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : ℕ} (hd : 2 ≤ d) :
    CStarSchoenbergConjectureAt A d :=
  (nonUnitalCStarSchoenbergConjectureAt_iff_cstar A hd).mp
    (nonUnitalCommCStar_schoenbergConjectureAt A hd)

/-- The centered C\*-algebraic de Bruin–Sharma conjecture holds for every unital commutative
C\*-algebra `A` and every degree `d ≥ 2`. -/
theorem commCStar_cstarDeBruinSharmaConjectureAt (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : ℕ} (hd : 2 ≤ d) :
    CStarDeBruinSharmaConjectureAt A d :=
  (nonUnitalCStarDeBruinSharmaConjectureAt_iff_cstar A hd).mp
    (nonUnitalCommCStar_deBruinSharmaConjectureAt A hd)

/-- The C\*-algebraic Kushel–Tyaglov conjecture (with the `1 / d` inner coefficient) holds for
every unital commutative C\*-algebra `A` and every degree `d ≥ 2`. -/
theorem commCStar_cstarKushelTyaglovConjectureAt (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : ℕ} (hd : 2 ≤ d) :
    CStarKushelTyaglovConjectureAt A d :=
  (nonUnitalCStarKushelTyaglovConjectureAt_iff_cstar A hd).mp
    (nonUnitalCommCStar_kushelTyaglovConjectureAt A hd)

end CommutativeCStar

/-! ### Infinite-dimensional unital commutative C*-algebra witness on `C([0, 1], ℂ)` (`d = 3`) -/

section IccCommutativeWitness

/-- Non-constant, non-self-adjoint generator `t ↦ t + i` in `C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
noncomputable def iccWitnessBase : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ (t.1 : ℂ) + Complex.I, by fun_prop⟩

/-- Underlying function characterization of `iccWitnessBase`. -/
theorem iccWitnessBase_def :
    (iccWitnessBase : Set.Icc (0 : ℝ) 1 → ℂ) = fun t ↦ (t.1 : ℂ) + Complex.I := by rfl

/-- Pointwise evaluation of `iccWitnessBase`. -/
@[simp, grind =]
theorem iccWitnessBase_apply (t : Set.Icc (0 : ℝ) 1) :
    iccWitnessBase t = (t.1 : ℂ) + Complex.I := by rfl

/-- Centered degree-`3` root tuple `![√3 • g, 0, -(√3 • g)]` in `C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
noncomputable def iccWitnessRoots : Fin 3 → C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ![(Real.sqrt 3 : ℝ) • iccWitnessBase, 0, -((Real.sqrt 3 : ℝ) • iccWitnessBase)]

/-- Unfolding equation for `iccWitnessRoots`. -/
theorem iccWitnessRoots_def :
    iccWitnessRoots =
      ![(Real.sqrt 3 : ℝ) • iccWitnessBase, 0, -((Real.sqrt 3 : ℝ) • iccWitnessBase)] := by rfl

/-- Degree-`2` derivative-zero tuple `![g, -g]` in `C(Set.Icc (0 : ℝ) 1, ℂ)` associated with
`iccWitnessRoots`. -/
noncomputable def iccWitnessDerivZeros : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ![iccWitnessBase, -iccWitnessBase]

/-- Unfolding equation for `iccWitnessDerivZeros`. -/
theorem iccWitnessDerivZeros_def :
    iccWitnessDerivZeros = ![iccWitnessBase, -iccWitnessBase] := by rfl

private def iccMonomial (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ (t.1 : ℂ) ^ n, by fun_prop⟩

private lemma linearIndependent_iccMonomial : LinearIndependent ℂ iccMonomial := by
  rw [linearIndependent_iff']
  intro s c hsum
  let p : ℂ[X] := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
  have hp_zero : p = 0 := by
    by_contra hp_ne
    let N := p.natDegree + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let sample : Fin N → ℂ := fun k ↦ (((k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ)
    have hsample_inj : Function.Injective sample := fun k₁ k₂ hk ↦
      Fin.ext <| Nat.cast_injective <| (div_left_inj₀ hN_pos.ne').mp (Complex.ofReal_injective hk)
    have hsub : Finset.univ.image sample ⊆ p.roots.toFinset := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      let t : Set.Icc (0 : ℝ) 1 :=
        ⟨(k.1 : ℝ) / (N : ℝ), ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast k.2.le)⟩⟩
      have heval_zero : (∑ i ∈ s, c i • iccMonomial i) t = 0 := by rw [hsum]; rfl
      change Polynomial.eval (t.1 : ℂ) p = 0
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simpa [iccMonomial, Polynomial.eval_mul, Polynomial.eval_pow, Complex.real_smul] using
        heval_zero
    have hcard₁ : N ≤ (Finset.univ.image sample).card := by
      rw [Finset.card_image_of_injective _ hsample_inj, Finset.card_fin]
    have hcard₂ : (Finset.univ.image sample).card ≤ p.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
    omega
  intro i hi
  have hcoeff : (Polynomial.lcoeff ℂ i) p = 0 := by rw [hp_zero, map_zero]
  rw [map_sum] at hcoeff
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi] using hcoeff

/-- The unital commutative C\*-algebra `C(Set.Icc (0 : ℝ) 1, ℂ)` is infinite-dimensional over
`ℂ`. -/
theorem not_finiteDimensional_continuousMap_Icc :
    ¬ FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite iccMonomial linearIndependent_iccMonomial

/-- The roots in `iccWitnessRoots` are pairwise distinct, non-self-adjoint, and non-constant on
`[0, 1]`. -/
theorem iccWitnessRoots_nondegenerate :
    iccWitnessRoots 0 ≠ iccWitnessRoots 1 ∧
      iccWitnessRoots 1 ≠ iccWitnessRoots 2 ∧
      iccWitnessRoots 0 ≠ iccWitnessRoots 2 ∧
      star (iccWitnessRoots 0) ≠ iccWitnessRoots 0 ∧
      iccWitnessRoots 0 ⟨0, by norm_num⟩ ≠ iccWitnessRoots 0 ⟨1, by norm_num⟩ := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := hsqrt_pos.ne'
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ (f t₀).im) h
    simp [iccWitnessRoots, t₀, hsqrt_ne] at ht
  · have ht := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ (f t₀).im) h
    simp [iccWitnessRoots, t₀, hsqrt_ne] at ht
  · have ht := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ (f t₀).im) h
    simp [iccWitnessRoots, t₀] at ht; linarith
  · have ht := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ (f t₀).im) h
    simp [iccWitnessRoots, t₀] at ht; linarith
  · have ht := congrArg Complex.re h
    simp [iccWitnessRoots] at ht; linarith

/-- The root tuple `iccWitnessRoots` is centered (`∑ j, iccWitnessRoots j = 0`). -/
@[simp, grind =]
theorem sum_iccWitnessRoots_eq_zero : ∑ j : Fin 3, iccWitnessRoots j = 0 := by
  rw [Fin.sum_univ_three, iccWitnessRoots_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; abel

/-- On `C(Set.Icc (0 : ℝ) 1, ℂ)`, `iccWitnessRoots` and `iccWitnessDerivZeros` satisfy the exact
degree-`3` derivative factorization `IsCStarDerivFactorization`. -/
theorem isCStarDerivFactorization_iccWitness :
    IsCStarDerivFactorization iccWitnessRoots iccWitnessDerivZeros := by
  rw [isCStarDerivFactorization_def]; intro z
  rw [cstarPolyDeriv_three, cstarPoly_two, iccWitnessRoots_def, iccWitnessDerivZeros_def]
  ext t
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
    ContinuousMap.neg_apply, ContinuousMap.zero_apply, ContinuousMap.smul_apply,
    ContinuousMap.natCast_apply, Complex.real_smul]
  have hsq : ((Real.sqrt 3 : ℂ) * iccWitnessBase t) ^ 2 = 3 * (iccWitnessBase t) ^ 2 := by
    calc
      ((Real.sqrt 3 : ℂ) * iccWitnessBase t) ^ 2
          = (((Real.sqrt 3 ^ 2 : ℝ) : ℂ)) * (iccWitnessBase t) ^ 2 := by push_cast; ring
      _ = 3 * (iccWitnessBase t) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination -hsq

/-- Joint infinite-dimensional witness on `C(Set.Icc (0 : ℝ) 1, ℂ)` at degree `d = 3`: the algebra
is infinite-dimensional, `iccWitnessRoots` is centered, pairwise distinct, and non-self-adjoint,
`IsCStarDerivFactorization iccWitnessRoots iccWitnessDerivZeros` holds, and all three C\*-algebraic
inequalities (Schoenberg, centered de Bruin–Sharma, and `1 / d` Kushel–Tyaglov) hold
simultaneously. -/
theorem iccWitness_joint_cstar_inequalities :
    ¬ FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) ∧
      ∑ j : Fin 3, iccWitnessRoots j = 0 ∧
      IsCStarDerivFactorization iccWitnessRoots iccWitnessDerivZeros ∧
      (∑ k, iccWitnessDerivZeros k * star (iccWitnessDerivZeros k) ≤
          (1 / (3 : ℝ) ^ 2) • ((∑ j, iccWitnessRoots j) * star (∑ j, iccWitnessRoots j)) +
            (((3 : ℝ) - 2) / (3 : ℝ)) • ∑ j, iccWitnessRoots j * star (iccWitnessRoots j)) ∧
      (∑ k, (iccWitnessDerivZeros k * star (iccWitnessDerivZeros k)) ^ 2 ≤
          (2 / (3 : ℝ) ^ 2) • (∑ j, iccWitnessRoots j * star (iccWitnessRoots j)) ^ 2 +
            (((3 : ℝ) - 4) / (3 : ℝ)) •
              ∑ j, (iccWitnessRoots j * star (iccWitnessRoots j)) ^ 2) ∧
      (∑ k, (iccWitnessDerivZeros k * star (iccWitnessDerivZeros k)) ^ 2 ≤
          cstarKushelTyaglovRightRHS iccWitnessRoots) := by
  have hsch := ((cstarSchoenbergConjectureAt_def C(Set.Icc (0 : ℝ) 1, ℂ) 3).mp
    (commCStar_cstarSchoenbergConjectureAt C(Set.Icc (0 : ℝ) 1, ℂ) (d := 3) (by decide)))
    iccWitnessRoots iccWitnessDerivZeros isCStarDerivFactorization_iccWitness
  have hdbs := ((cstarDeBruinSharmaConjectureAt_def C(Set.Icc (0 : ℝ) 1, ℂ) 3).mp
    (commCStar_cstarDeBruinSharmaConjectureAt C(Set.Icc (0 : ℝ) 1, ℂ) (d := 3) (by decide)))
    iccWitnessRoots iccWitnessDerivZeros isCStarDerivFactorization_iccWitness
    sum_iccWitnessRoots_eq_zero
  have hkt := ((cstarKushelTyaglovConjectureAt_def C(Set.Icc (0 : ℝ) 1, ℂ) 3).mp
    (commCStar_cstarKushelTyaglovConjectureAt C(Set.Icc (0 : ℝ) 1, ℂ) (d := 3) (by decide)))
    iccWitnessRoots iccWitnessDerivZeros isCStarDerivFactorization_iccWitness
  exact ⟨not_finiteDimensional_continuousMap_Icc, sum_iccWitnessRoots_eq_zero,
    isCStarDerivFactorization_iccWitness,
    by simpa only [Nat.cast_ofNat] using hsch.1,
    by simpa only [Nat.cast_ofNat] using hdbs.1, hkt.1⟩

end IccCommutativeWitness

/-! ### Infinite-dimensional noncommutative unital C*-algebra witness at `d = 2` -/

section NoncommutativeDegreeTwoWitness

attribute [local instance 2000] PartialOrder.toPreorder Preorder.toLE

/-- First root `(iccWitnessBase, E₁₂)` in the infinite-dimensional noncommutative unital
C\*-algebra `C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def prodWitnessRootZero :
    C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ :=
  (iccWitnessBase, CStarMatrix.ofMatrix (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]))

/-- Unfolding equation for `prodWitnessRootZero`. -/
theorem prodWitnessRootZero_def :
    prodWitnessRootZero =
      (iccWitnessBase, CStarMatrix.ofMatrix (Matrix.of ![![(0 : ℂ), 1], ![0, 0]])) := by rfl

/-- Second root `(-iccWitnessBase, E₁₁)` in
`C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ`, non-commuting with
`prodWitnessRootZero`. -/
noncomputable def prodWitnessRootOne :
    C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ :=
  (-iccWitnessBase, CStarMatrix.ofMatrix (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]))

/-- Unfolding equation for `prodWitnessRootOne`. -/
theorem prodWitnessRootOne_def :
    prodWitnessRootOne =
      (-iccWitnessBase, CStarMatrix.ofMatrix (Matrix.of ![![(1 : ℂ), 0], ![0, 0]])) := by rfl

/-- Unique degree-`2` derivative zero `2⁻¹ • (prodWitnessRootZero + prodWitnessRootOne)` in
`C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def prodWitnessDerivZero :
    C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℝ)⁻¹ • (prodWitnessRootZero + prodWitnessRootOne)

/-- Unfolding equation for `prodWitnessDerivZero`. -/
theorem prodWitnessDerivZero_def :
    prodWitnessDerivZero = (2 : ℝ)⁻¹ • (prodWitnessRootZero + prodWitnessRootOne) := by rfl

/-- The product C\*-algebra `C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ` is
infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_prod_Icc_cstarMatrix :
    ¬ FiniteDimensional ℂ (C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  fun _ ↦ not_finiteDimensional_continuousMap_Icc <|
    Module.Finite.of_surjective
      (LinearMap.fst ℂ (C(Set.Icc (0 : ℝ) 1, ℂ)) (CStarMatrix (Fin 2) (Fin 2) ℂ))
      fun f ↦ ⟨(f, 0), rfl⟩

/-- `prodWitnessRootZero` and `prodWitnessRootOne` do not commute. -/
theorem prodWitnessRoots_mul_ne_comm :
    prodWitnessRootZero * prodWitnessRootOne ≠ prodWitnessRootOne * prodWitnessRootZero := by
  intro hcomm
  have hentry := congrArg (fun p : C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ ↦
    p.2 0 1) hcomm
  simp [prodWitnessRootZero, prodWitnessRootOne, CStarMatrix.mul_apply, Fin.sum_univ_two] at hentry

/-- `prodWitnessRootZero` has non-constant first coordinate on `[0, 1]`. -/
theorem prodWitnessRootZero_fst_nonconst :
    prodWitnessRootZero.1 ⟨0, by norm_num⟩ ≠ prodWitnessRootZero.1 ⟨1, by norm_num⟩ := by
  intro h; have hre := congrArg Complex.re h; simp [prodWitnessRootZero] at hre

/-- Degree-`2` derivative factorization for `![prodWitnessRootZero, prodWitnessRootOne]` and
`![prodWitnessDerivZero]`. -/
theorem isCStarDerivFactorization_prodWitness :
    IsCStarDerivFactorization ![prodWitnessRootZero, prodWitnessRootOne]
      ![prodWitnessDerivZero] := by
  rw [isCStarDerivFactorization_two_iff, prodWitnessDerivZero_def]; rfl

private lemma cstar_degree_two_rhs_eq {A : Type*} [CStarAlgebra A] (x y : A) :
    (1 / ((2 : ℕ) : ℝ) ^ 2) • x + ((((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ)) • y =
      ((1 / 4 : ℂ)) • x := by
  have h0 : ((((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ)) = 0 := by norm_num
  have h1 : (1 / ((2 : ℕ) : ℝ) ^ 2) • (1 : ℂ) = (1 / 4 : ℂ) := by
    rw [Complex.real_smul]; norm_num
  rw [h0, zero_smul, add_zero, ← smul_one_smul ℂ, h1]

/-- Infinite-dimensional noncommutative degree-`2` Schoenberg witness on
`C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ` equipped with its C\*-algebra spectral
product order: the algebra is infinite-dimensional, `prodWitnessRootZero` and `prodWitnessRootOne`
are non-commuting with non-constant first coordinate, and both right and left Schoenberg
inequalities hold via `cstarSchoenbergConjectureAt_two`. -/
theorem prodWitness_degree_two_schoenberg :
    let a := ![prodWitnessRootZero, prodWitnessRootOne]
    let b := ![prodWitnessDerivZero]
    ¬ FiniteDimensional ℂ (C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      prodWitnessRootZero * prodWitnessRootOne ≠ prodWitnessRootOne * prodWitnessRootZero ∧
      CStarSchoenbergConjectureAt (C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ) 2 ∧
      IsCStarDerivFactorization a b ∧
      (∑ k, b k * star (b k) ≤
          (1 / (2 : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
            (((2 : ℝ) - 2) / (2 : ℝ)) • ∑ j, a j * star (a j)) ∧
      (∑ k, star (b k) * b k ≤
          (1 / (2 : ℝ) ^ 2) • (star (∑ j, a j) * (∑ j, a j)) +
            (((2 : ℝ) - 2) / (2 : ℝ)) • ∑ j, star (a j) * a j) := by
  have hconj :=
    cstarSchoenbergConjectureAt_two (C(Set.Icc (0 : ℝ) 1, ℂ) × CStarMatrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨h₁, h₂⟩ := ((cstarSchoenbergConjectureAt_def _ 2).mp hconj)
    ![prodWitnessRootZero, prodWitnessRootOne] ![prodWitnessDerivZero]
    isCStarDerivFactorization_prodWitness
  rw [cstar_degree_two_rhs_eq] at h₁ h₂
  have hquarter : (1 / (2 : ℝ) ^ 2) • (1 : ℂ) = (1 / 4 : ℂ) := by
    rw [Complex.real_smul]; norm_num
  refine ⟨not_finiteDimensional_prod_Icc_cstarMatrix, prodWitnessRoots_mul_ne_comm, hconj,
    isCStarDerivFactorization_prodWitness, ?_, ?_⟩
  · simp only [sub_self, zero_div, zero_smul, add_zero]; rwa [← smul_one_smul ℂ, hquarter]
  · simp only [sub_self, zero_div, zero_smul, add_zero]; rwa [← smul_one_smul ℂ, hquarter]

end NoncommutativeDegreeTwoWitness

/-! ### Genuinely non-unital infinite-dimensional commutative C*-algebra witness on `C₀(ℕ, ℂ)` -/

section NonUnitalC0NatWitness

private lemma tendsto_cocompact_nat_single (k : ℕ) (z : ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ if n = k then z else 0) (Filter.cocompact ℕ) (𝓝 0) := by
  rw [Filter.cocompact_eq_cofinite]
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine (Set.finite_singleton k).subset fun n hn ↦ ?_
  rw [Set.mem_singleton_iff]
  by_contra hnk; exact hn (by simp [hnk])

private def c0NatBasis (k : ℕ) : C₀(ℕ, ℂ) where
  toFun n := if n = k then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := tendsto_cocompact_nat_single k 1

@[simp]
private lemma c0NatBasis_apply (k n : ℕ) : c0NatBasis k n = if n = k then 1 else 0 := rfl

/-- The commutative C\*-algebra `C₀(ℕ, ℂ)` of sequences vanishing at infinity has no left
multiplicative identity (and in particular no two-sided multiplicative identity). -/
theorem not_exists_left_id_c0Nat : ¬ ∃ e : C₀(ℕ, ℂ), ∀ x : C₀(ℕ, ℂ), e * x = x := by
  rintro ⟨e, he⟩
  have hconst : (e : ℕ → ℂ) = fun _ ↦ (1 : ℂ) := funext fun n ↦ by
    simpa [c0NatBasis_apply] using congrArg (fun f : C₀(ℕ, ℂ) ↦ f n) (he (c0NatBasis n))
  have hlim : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℂ)) (Filter.cocompact ℕ) (𝓝 0) := by
    simpa only [hconst] using ZeroAtInftyContinuousMapClass.zero_at_infty e
  rw [Filter.cocompact_eq_cofinite] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- The non-unital commutative C\*-algebra `C₀(ℕ, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_c0Nat : ¬ FiniteDimensional ℂ C₀(ℕ, ℂ) := fun _ ↦ by
  have hli : LinearIndependent ℂ c0NatBasis := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    let ev : C₀(ℕ, ℂ) →+ ℂ := AddMonoidHom.mk' (fun f ↦ f i) fun _ _ ↦ rfl
    have heval : ev (∑ j ∈ s, c j • c0NatBasis j) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at heval
    simpa [ev, c0NatBasis_apply, hi] using heval
  exact Module.Finite.not_linearIndependent_of_infinite c0NatBasis hli

/-- Nonzero, non-self-adjoint sequence in `C₀(ℕ, ℂ)` supported at `0` (`g₀ 0 = 1 + i`). -/
noncomputable def c0NatWitnessBase : C₀(ℕ, ℂ) where
  toFun n := if n = 0 then 1 + Complex.I else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := tendsto_cocompact_nat_single 0 (1 + Complex.I)

/-- Underlying function characterization of `c0NatWitnessBase`. -/
theorem c0NatWitnessBase_def :
    (c0NatWitnessBase : ℕ → ℂ) = fun n ↦ if n = 0 then 1 + Complex.I else 0 := by rfl

/-- Evaluation of `c0NatWitnessBase` at `0`. -/
@[simp, grind =]
theorem c0NatWitnessBase_zero : c0NatWitnessBase 0 = 1 + Complex.I := by rfl

/-- Evaluation of `c0NatWitnessBase` at `n + 1`. -/
@[simp, grind =]
theorem c0NatWitnessBase_succ (n : ℕ) : c0NatWitnessBase (n + 1) = 0 := by rfl

/-- `c0NatWitnessBase` is nonzero and non-self-adjoint in `C₀(ℕ, ℂ)`. -/
theorem c0NatWitnessBase_ne_zero_and_not_selfAdjoint :
    c0NatWitnessBase ≠ 0 ∧ star c0NatWitnessBase ≠ c0NatWitnessBase := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun f : C₀(ℕ, ℂ) ↦ (f 0).re) h; simp at h0
  · have h0 := congrArg (fun f : C₀(ℕ, ℂ) ↦ (f 0).im) h
    simp [ZeroAtInftyContinuousMap.star_apply] at h0; linarith

/-- Centered degree-`3` root tuple `![√3 • g₀, 0, -(√3 • g₀)]` in `C₀(ℕ, ℂ)`. -/
noncomputable def c0NatWitnessRoots : Fin 3 → C₀(ℕ, ℂ) :=
  ![(Real.sqrt 3 : ℝ) • c0NatWitnessBase, 0, -((Real.sqrt 3 : ℝ) • c0NatWitnessBase)]

/-- Unfolding equation for `c0NatWitnessRoots`. -/
theorem c0NatWitnessRoots_def :
    c0NatWitnessRoots =
      ![(Real.sqrt 3 : ℝ) • c0NatWitnessBase, 0, -((Real.sqrt 3 : ℝ) • c0NatWitnessBase)] := by rfl

/-- Degree-`2` derivative-zero tuple `![g₀, -g₀]` in `C₀(ℕ, ℂ)` associated with
`c0NatWitnessRoots`. -/
noncomputable def c0NatWitnessDerivZeros : Fin 2 → C₀(ℕ, ℂ) :=
  ![c0NatWitnessBase, -c0NatWitnessBase]

/-- Unfolding equation for `c0NatWitnessDerivZeros`. -/
theorem c0NatWitnessDerivZeros_def :
    c0NatWitnessDerivZeros = ![c0NatWitnessBase, -c0NatWitnessBase] := by rfl

/-- The root tuple `c0NatWitnessRoots` is centered (`∑ j, c0NatWitnessRoots j = 0`). -/
@[simp, grind =]
theorem sum_c0NatWitnessRoots_eq_zero : ∑ j : Fin 3, c0NatWitnessRoots j = 0 := by
  rw [Fin.sum_univ_three, c0NatWitnessRoots_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; abel

/-- On `C₀(ℕ, ℂ)`, `c0NatWitnessRoots` and `c0NatWitnessDerivZeros` satisfy the exact degree-`3`
non-unital derivative factorization `IsNonUnitalDerivFactorization`. -/
theorem isNonUnitalDerivFactorization_c0NatWitness :
    IsNonUnitalDerivFactorization c0NatWitnessRoots c0NatWitnessDerivZeros := by
  rw [isNonUnitalDerivFactorization_def]; intro z
  rw [nonUnitalPolyDeriv_three, nonUnitalPoly_two, c0NatWitnessRoots_def,
    c0NatWitnessDerivZeros_def]; ext n
  have h3nsmul : ∀ x : C₀(ℕ, ℂ), (3 : ℕ) • x = x + x + x := fun x ↦ by
    rw [succ_nsmul, two_nsmul, add_assoc]
  rw [h3nsmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, add_apply, mul_apply, sub_apply, neg_apply, zero_apply, smul_apply,
    Complex.real_smul]
  have hsq : ((Real.sqrt 3 : ℂ) * c0NatWitnessBase n) ^ 2 = 3 * (c0NatWitnessBase n) ^ 2 := by
    calc ((Real.sqrt 3 : ℂ) * c0NatWitnessBase n) ^ 2
        = (((Real.sqrt 3 ^ 2 : ℝ) : ℂ)) * (c0NatWitnessBase n) ^ 2 := by push_cast; ring
      _ = 3 * (c0NatWitnessBase n) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination -hsq

section SpectralOrderOnC0Nat

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- Joint witness on the genuinely non-unital, infinite-dimensional commutative C\*-algebra
`C₀(ℕ, ℂ)` equipped with `CStarAlgebra.spectralOrder C₀(ℕ, ℂ)` at degree `d = 3`: `C₀(ℕ, ℂ)` has
no multiplicative identity and is infinite-dimensional, `c0NatWitnessRoots` is centered and
non-self-adjoint, `IsNonUnitalDerivFactorization c0NatWitnessRoots c0NatWitnessDerivZeros` holds,
and all three non-unital commutative C\*-algebraic inequalities (Schoenberg, centered
de Bruin–Sharma, and `1 / d` Kushel–Tyaglov) hold simultaneously. -/
theorem c0NatWitness_joint_nonUnital_inequalities :
    let a := c0NatWitnessRoots
    let b := c0NatWitnessDerivZeros
    let s := ∑ k, a k
    (¬ ∃ e : C₀(ℕ, ℂ), ∀ x : C₀(ℕ, ℂ), e * x = x) ∧
      ¬ FiniteDimensional ℂ C₀(ℕ, ℂ) ∧
      s = 0 ∧
      IsNonUnitalDerivFactorization a b ∧
      (∑ k, b k * star (b k) ≤
          (1 / (3 : ℝ) ^ 2) • (s * star s) +
            (((3 : ℝ) - 2) / (3 : ℝ)) • ∑ j, a j * star (a j)) ∧
      (∑ k, (b k * star (b k)) * (b k * star (b k)) ≤
          (2 / (3 : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
            (((3 : ℝ) - 4) / (3 : ℝ)) •
              ∑ j, (a j * star (a j)) * (a j * star (a j))) ∧
      (∑ k, (b k * star (b k)) * (b k * star (b k)) ≤
          (((3 : ℝ) - 6) / (3 : ℝ)) • ∑ j, (a j * star (a j)) * (a j * star (a j)) +
            (1 / (3 : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
            (1 / (3 : ℝ) ^ 2) • ((∑ j, a j * a j - (1 / (3 : ℝ)) • (s * s)) *
              star (∑ j, a j * a j - (1 / (3 : ℝ)) • (s * s))) +
            (2 / (3 : ℝ)) • ∑ j, a j * (a j + (1 / (3 : ℝ)) • s) *
              star (a j + (1 / (3 : ℝ)) • s) * star (a j) -
            (4 / (3 : ℝ) ^ 3) • ∑ j, a j * s * star s * star (a j)) := by
  have hsch := ((nonUnitalCStarSchoenbergConjectureAt_def C₀(ℕ, ℂ) 3).mp
    (nonUnitalCommCStar_schoenbergConjectureAt C₀(ℕ, ℂ) (d := 3) (by decide)))
    c0NatWitnessRoots c0NatWitnessDerivZeros isNonUnitalDerivFactorization_c0NatWitness
  have hdbs := ((nonUnitalCStarDeBruinSharmaConjectureAt_def C₀(ℕ, ℂ) 3).mp
    (nonUnitalCommCStar_deBruinSharmaConjectureAt C₀(ℕ, ℂ) (d := 3) (by decide)))
    c0NatWitnessRoots c0NatWitnessDerivZeros isNonUnitalDerivFactorization_c0NatWitness
    sum_c0NatWitnessRoots_eq_zero
  have hkt := ((nonUnitalCStarKushelTyaglovConjectureAt_def C₀(ℕ, ℂ) 3).mp
    (nonUnitalCommCStar_kushelTyaglovConjectureAt C₀(ℕ, ℂ) (d := 3) (by decide)))
    c0NatWitnessRoots c0NatWitnessDerivZeros isNonUnitalDerivFactorization_c0NatWitness
  exact ⟨not_exists_left_id_c0Nat, not_finiteDimensional_c0Nat, sum_c0NatWitnessRoots_eq_zero,
    isNonUnitalDerivFactorization_c0NatWitness,
    by simpa only [Nat.cast_ofNat] using hsch.1,
    by simpa only [Nat.cast_ofNat] using hdbs.1,
    by simpa only [Nat.cast_ofNat] using hkt.1⟩

end SpectralOrderOnC0Nat

end NonUnitalC0NatWitness

end Papers.arxiv_2206_06653

end
