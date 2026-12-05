module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2204_03677.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Multivariate Rational Functions, Group Actions, and Hyperplane Residues

This module develops, under standard Lean axioms, the multivariate rational function field
`RatFuncn n = FractionRing (MvPolynomial (Fin n) ℂ)`, total degree `ratFuncDeg`, linear and
translation shift automorphisms, polynomial non-vanishing density on `ℂⁿ`, hyperplane regularity
and simple-pole predicates, orthogonal hyperplane restriction `restrHyperplane`, and algebraic
hyperplane residues `hyperplaneResidue`.

## Main declarations

* `RatFuncn`, `exists_relPrime_div`, `ratFuncDeg`: multivariate rational function field over `ℂ`,
  coprime polynomial fraction representation, and `WithBot ℤ`-valued total degree.
* `polyMapLinearEquiv`, `ratMapLinearEquiv`, `taylorAlgEquiv`, `shiftRatFunc`: left linear
  automorphisms $(w \cdot f)(z) = f(w^{-1} z)$ and translation shifts $(T_\tau f)(z) = f(z + \tau)$
  on polynomials and rational functions.
* `dense_eval_ne_zero`, `eq_zero_on_hyperplane_of_eval_mul_eq_zero`: density of non-zero loci of
  multivariate polynomials on `ℂⁿ` and hyperplane factor cancellation for continuous functions.
* `IsRegularAtHyperplane`, `HasAtMostSimplePole`, `HasSimplePoleAtHyperplane`: algebraic regularity
  and simple-pole predicates along $\langle \alpha, z \rangle = a$.
* `hyperplaneProjVec`, `hyperplaneProjPoly`, `restrHyperplane`, `hyperplaneResidue`: orthogonal
  projection onto $\langle \alpha, z \rangle = a$, rational restriction, and hyperplane residue
  with linearity, regularity characterization, and orthogonal equivariance.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Section 3, lines 551–565: `RatFuncn`, `ratFuncDeg`, `shiftRatFunc`, `ratMapLinearEquiv`,
  `HasSimplePoleAtHyperplane`.
* Section 3, lines 598–610, 686–696: `restrHyperplane`, `hyperplaneResidue`,
  `hyperplaneResidue_ratMapLinearEquiv`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Rational Function Field `RatFuncn` and Total Degree -/

section RatFuncDeg

/-- The field $\mathbb{C}(z_1, \dots, z_n)$ of rational functions in `n` complex variables,
realized as the fraction ring of `MvPolynomial (Fin n) ℂ`. -/
abbrev RatFuncn (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℂ)

/-- Every multivariate rational function admits a coprime polynomial numerator and denominator. -/
theorem exists_relPrime_div {n : ℕ} (f : RatFuncn n) :
    ∃ P Q : MvPolynomial (Fin n) ℂ,
      Q ≠ 0 ∧ IsRelPrime P Q ∧
        f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q :=
  ⟨IsFractionRing.num (MvPolynomial (Fin n) ℂ) f,
    (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1,
    nonZeroDivisors.coe_ne_zero _,
    IsFractionRing.num_den_reduced (MvPolynomial (Fin n) ℂ) f,
    (IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) f).symm⟩

private lemma algebraMap_poly_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hP

private lemma poly_eq_of_div_eq_div {n : ℕ} {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin n) ℂ}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (heq : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₁ /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁ =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₂ /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₂) :
    P₁ * Q₂ = P₂ * Q₁ := by
  apply IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n)
  rw [map_mul, map_mul]
  exact (div_eq_div_iff (algebraMap_poly_ne_zero hQ₁) (algebraMap_poly_ne_zero hQ₂)).mp heq

private lemma add_div_poly_eq {n : ℕ} (P₁ : MvPolynomial (Fin n) ℂ) {Q₁ : MvPolynomial (Fin n) ℂ}
    (hQ₁ : Q₁ ≠ 0) (P₂ : MvPolynomial (Fin n) ℂ) {Q₂ : MvPolynomial (Fin n) ℂ} (hQ₂ : Q₂ ≠ 0) :
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₁ /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁ +
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₂ /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₂ =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P₁ * Q₂ + P₂ * Q₁) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (Q₁ * Q₂) := by
  rw [div_add_div _ _ (algebraMap_poly_ne_zero hQ₁) (algebraMap_poly_ne_zero hQ₂),
    map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap _ _ Q₁)]

/-- Total degree $\deg(P / Q) = \deg P - \deg Q \in \mathbb{Z} \cup \{\perp\}$ of a rational
function `f : RatFuncn n`, with `ratFuncDeg 0 = ⊥`. -/
noncomputable def ratFuncDeg {n : ℕ} (f : RatFuncn n) : WithBot ℤ := by
  classical
  exact if f = 0 then ⊥
    else (((IsFractionRing.num (MvPolynomial (Fin n) ℂ) f).totalDegree : ℤ) -
      ((IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1.totalDegree : ℤ) : WithBot ℤ)

@[simp]
theorem ratFuncDeg_zero {n : ℕ} : ratFuncDeg (0 : RatFuncn n) = ⊥ := by
  classical simp [ratFuncDeg]

/-- Degree formula for a non-zero fraction `algebraMap P / algebraMap Q`. -/
theorem ratFuncDeg_div {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ratFuncDeg (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) =
      (((P.totalDegree : ℤ) - (Q.totalDegree : ℤ) : ℤ) : WithBot ℤ) := by
  classical
  set f := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q
  have hf0 : f ≠ 0 := div_ne_zero (algebraMap_poly_ne_zero hP) (algebraMap_poly_ne_zero hQ)
  simp only [ratFuncDeg, hf0, ↓reduceIte]
  set N := IsFractionRing.num (MvPolynomial (Fin n) ℂ) f
  set D : MvPolynomial (Fin n) ℂ := (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1
  have hD : D ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hND : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) N /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) D = f :=
    IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) f
  have hN : N ≠ 0 := fun hN0 ↦ hf0 (by rw [← hND, hN0, map_zero, zero_div])
  have hmul : N * Q = P * D := poly_eq_of_div_eq_div hD hQ hND
  have hdeg := congrArg MvPolynomial.totalDegree hmul
  rw [MvPolynomial.totalDegree_mul_of_isDomain hN hQ,
    MvPolynomial.totalDegree_mul_of_isDomain hP hD] at hdeg
  congr 1
  omega

/-- Total degree of a non-zero embedded polynomial `P`. -/
theorem ratFuncDeg_algebraMap_of_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    ratFuncDeg (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) = (P.totalDegree : ℤ) := by
  have h1 : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) 1 := by simp
  rw [h1, ratFuncDeg_div hP one_ne_zero, MvPolynomial.totalDegree_one, Nat.cast_zero, sub_zero]

@[simp]
theorem ratFuncDeg_one {n : ℕ} : ratFuncDeg (1 : RatFuncn n) = 0 := by
  rw [← map_one (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)),
    ratFuncDeg_algebraMap_of_ne_zero one_ne_zero, MvPolynomial.totalDegree_one, Nat.cast_zero,
    WithBot.coe_zero]

theorem ratFuncDeg_algebraMap_C_of_ne_zero {n : ℕ} {c : ℂ} (hc : c ≠ 0) :
    ratFuncDeg (algebraMap ℂ (RatFuncn n) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
    MvPolynomial.algebraMap_eq, ratFuncDeg_algebraMap_of_ne_zero (by simpa using hc),
    MvPolynomial.totalDegree_C, Nat.cast_zero, WithBot.coe_zero]

/-- Multiplicativity of `ratFuncDeg`. -/
theorem ratFuncDeg_mul {n : ℕ} (f g : RatFuncn n) :
    ratFuncDeg (f * g) = ratFuncDeg f + ratFuncDeg g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨P₁, Q₁, hQ₁, _, rfl⟩ := exists_relPrime_div f
  obtain ⟨P₂, Q₂, hQ₂, _, rfl⟩ := exists_relPrime_div g
  have hP₁ : P₁ ≠ 0 := fun h ↦ hf (by simp [h])
  have hP₂ : P₂ ≠ 0 := fun h ↦ hg (by simp [h])
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    ratFuncDeg_div (mul_ne_zero hP₁ hP₂) (mul_ne_zero hQ₁ hQ₂),
    ratFuncDeg_div hP₁ hQ₁, ratFuncDeg_div hP₂ hQ₂,
    MvPolynomial.totalDegree_mul_of_isDomain hP₁ hP₂,
    MvPolynomial.totalDegree_mul_of_isDomain hQ₁ hQ₂, ← WithBot.coe_add]
  congr 1
  push_cast
  ring

@[simp]
theorem ratFuncDeg_neg {n : ℕ} (f : RatFuncn n) : ratFuncDeg (-f) = ratFuncDeg f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨P, Q, hQ, _, rfl⟩ := exists_relPrime_div f
  have hP : P ≠ 0 := fun h ↦ hf (by simp [h])
  have hneg : -(algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (-P) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q := by
    rw [map_neg, neg_div]
  rw [hneg, ratFuncDeg_div (neg_ne_zero.mpr hP) hQ, ratFuncDeg_div hP hQ,
    MvPolynomial.totalDegree_neg]

/-- Ultrametric triangle inequality for `ratFuncDeg`. -/
theorem ratFuncDeg_add_le {n : ℕ} (f g : RatFuncn n) :
    ratFuncDeg (f + g) ≤ max (ratFuncDeg f) (ratFuncDeg g) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hfg : f + g = 0
  · simp [hfg]
  obtain ⟨P₁, Q₁, hQ₁, _, rfl⟩ := exists_relPrime_div f
  obtain ⟨P₂, Q₂, hQ₂, _, rfl⟩ := exists_relPrime_div g
  have hP₁ : P₁ ≠ 0 := fun h ↦ hf (by simp [h])
  have hP₂ : P₂ ≠ 0 := fun h ↦ hg (by simp [h])
  have hsum := add_div_poly_eq P₁ hQ₁ P₂ hQ₂
  have hnum : P₁ * Q₂ + P₂ * Q₁ ≠ 0 := fun h ↦ hfg (by rw [hsum, h, map_zero, zero_div])
  rw [hsum, ratFuncDeg_div hnum (mul_ne_zero hQ₁ hQ₂), ratFuncDeg_div hP₁ hQ₁,
    ratFuncDeg_div hP₂ hQ₂, ← WithBot.coe_max, WithBot.coe_le_coe]
  have hadd := MvPolynomial.totalDegree_add (P₁ * Q₂) (P₂ * Q₁)
  rw [MvPolynomial.totalDegree_mul_of_isDomain hP₁ hQ₂,
    MvPolynomial.totalDegree_mul_of_isDomain hP₂ hQ₁] at hadd
  rw [MvPolynomial.totalDegree_mul_of_isDomain hQ₁ hQ₂]
  rcases le_max_iff.mp hadd with h1 | h2
  · exact le_max_of_le_left (by omega)
  · exact le_max_of_le_right (by omega)

theorem ratFuncDeg_sub_le {n : ℕ} (f g : RatFuncn n) :
    ratFuncDeg (f - g) ≤ max (ratFuncDeg f) (ratFuncDeg g) := by
  simpa [sub_eq_add_neg] using ratFuncDeg_add_le f (-g)

theorem ratFuncDeg_finset_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RatFuncn n)
    (d : WithBot ℤ) (h : ∀ i ∈ s, ratFuncDeg (f i) ≤ d) :
    ratFuncDeg (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ratFuncDeg_add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

end RatFuncDeg

/-! ### 2. Linear and Translation Shift Actions on Polynomials and `RatFuncn` -/

section GroupAndShiftActions

private noncomputable def polyPullbackLinear {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin n, MvPolynomial.C (u (Pi.single j 1) i) * MvPolynomial.X j

private lemma eval_polyPullbackLinear {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (z : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (polyPullbackLinear u P) = MvPolynomial.eval (u z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [polyPullbackLinear]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
    congr 1
    simp only [polyPullbackLinear, MvPolynomial.aeval_X, map_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hz, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [u.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Left `ℂ`-algebra automorphism of `MvPolynomial (Fin n) ℂ` induced by `w ∈ GL_n(ℂ)` via
`(w · P)(z) = P(w⁻¹ z)`. -/
noncomputable def polyMapLinearEquiv {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom (polyPullbackLinear w.symm.toLinearMap) (polyPullbackLinear w.toLinearMap)
    (MvPolynomial.algHom_ext fun i ↦ MvPolynomial.funext fun z ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, eval_polyPullbackLinear, eval_polyPullbackLinear]
      simp)
    (MvPolynomial.algHom_ext fun i ↦ MvPolynomial.funext fun z ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, eval_polyPullbackLinear, eval_polyPullbackLinear]
      simp)

@[simp]
theorem eval_polyMapLinearEquiv {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (z : Fin n → ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (polyMapLinearEquiv w P) = MvPolynomial.eval (w.symm z) P :=
  eval_polyPullbackLinear w.symm.toLinearMap z P

@[simp]
theorem polyMapLinearEquiv_refl {n : ℕ} :
    polyMapLinearEquiv (LinearEquiv.refl ℂ (Fin n → ℂ)) = AlgEquiv.refl := by
  ext P : 1
  exact MvPolynomial.funext fun z ↦ by simp

@[simp]
theorem polyMapLinearEquiv_one {n : ℕ} :
    polyMapLinearEquiv (1 : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) = AlgEquiv.refl :=
  polyMapLinearEquiv_refl

theorem polyMapLinearEquiv_mul {n : ℕ} (w₁ w₂ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n) ℂ) :
    polyMapLinearEquiv (w₁ * w₂) P = polyMapLinearEquiv w₁ (polyMapLinearEquiv w₂ P) :=
  MvPolynomial.funext fun z ↦ by
    rw [eval_polyMapLinearEquiv, eval_polyMapLinearEquiv, eval_polyMapLinearEquiv]
    rfl

@[simp]
theorem polyMapLinearEquiv_symm {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (polyMapLinearEquiv w).symm = polyMapLinearEquiv w.symm := by rfl

private lemma totalDegree_polyMapLinearEquiv_le {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n) ℂ) :
    (polyMapLinearEquiv w P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hdef : polyMapLinearEquiv w (MvPolynomial.monomial d (P.coeff d)) =
      polyPullbackLinear w.symm.toLinearMap (MvPolynomial.monomial d (P.coeff d)) := rfl
  rw [hdef, polyPullbackLinear, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    (le_trans ?_ (MvPolynomial.le_totalDegree hd))
  refine Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans ?_
  refine (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_finsetSum _ _).trans ?_)).trans_eq
    (mul_one _)
  refine Finset.sup_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

@[simp]
theorem totalDegree_polyMapLinearEquiv {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n) ℂ) :
    (polyMapLinearEquiv w P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_polyMapLinearEquiv_le w P) ?_
  have h := totalDegree_polyMapLinearEquiv_le w.symm (polyMapLinearEquiv w P)
  rwa [← polyMapLinearEquiv_symm, AlgEquiv.symm_apply_apply] at h

theorem polyMapLinearEquiv_affineLinearForm {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) :
    polyMapLinearEquiv w (affineLinearForm α a) = affineLinearForm (w α) a :=
  MvPolynomial.funext fun z ↦ by
    rw [eval_polyMapLinearEquiv, eval_affineLinearForm, eval_affineLinearForm,
      ← hw α (w.symm z), w.apply_symm_apply]

/-- Bundled `ℂ`-algebra equivalence given by polynomial translation `(T_τ P)(z) = P(z + τ)`. -/
noncomputable def taylorAlgEquiv {n : ℕ} (τ : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom (MvPolynomial.taylor τ) (MvPolynomial.taylor (-τ))
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.taylor_taylor, add_neg_cancel, MvPolynomial.taylor_zero,
        AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.taylor_taylor, neg_add_cancel, MvPolynomial.taylor_zero,
        AlgHom.id_apply])

@[simp]
theorem taylorAlgEquiv_apply {n : ℕ} (τ : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    taylorAlgEquiv τ P = MvPolynomial.taylor τ P := by rfl

theorem taylorAlgEquiv_symm {n : ℕ} (τ : Fin n → ℂ) :
    (taylorAlgEquiv τ).symm = taylorAlgEquiv (-τ) := by
  ext P; rfl

theorem totalDegree_taylor_eq {n : ℕ} (τ : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.taylor τ P).totalDegree = P.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_taylor_le τ P) ?_
  have h := MvPolynomial.totalDegree_taylor_le (-τ) (MvPolynomial.taylor τ P)
  rwa [MvPolynomial.taylor_taylor, neg_add_cancel, MvPolynomial.taylor_zero] at h

theorem taylor_affineLinearForm {n : ℕ} (τ α : Fin n → ℂ) (a : ℂ) :
    MvPolynomial.taylor τ (affineLinearForm α a) = affineLinearForm α (a - bilinPair α τ) :=
  MvPolynomial.funext fun z ↦ by
    rw [MvPolynomial.eval_taylor, eval_affineLinearForm, eval_affineLinearForm,
      bilinPair_add_right]
    ring

theorem polyMapLinearEquiv_taylor {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (τ : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    polyMapLinearEquiv w (MvPolynomial.taylor τ P) =
      MvPolynomial.taylor (w τ) (polyMapLinearEquiv w P) :=
  MvPolynomial.funext fun z ↦ by
    rw [eval_polyMapLinearEquiv, MvPolynomial.eval_taylor, MvPolynomial.eval_taylor,
      eval_polyMapLinearEquiv, map_add, w.symm_apply_apply]

/-- Left `ℂ`-algebra automorphism of `RatFuncn n` induced by `w ∈ GL_n(ℂ)` via
`(w · f)(z) = f(w⁻¹ z)`. -/
noncomputable def ratMapLinearEquiv {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    RatFuncn n ≃ₐ[ℂ] RatFuncn n :=
  IsFractionRing.algEquivOfAlgEquiv (polyMapLinearEquiv w)

@[simp]
theorem ratMapLinearEquiv_algebraMap {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n) ℂ) :
    ratMapLinearEquiv w (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (polyMapLinearEquiv w P) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (polyMapLinearEquiv w) P

@[simp]
theorem ratMapLinearEquiv_symm {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (ratMapLinearEquiv w).symm = ratMapLinearEquiv w.symm := by rfl

@[simp]
theorem ratMapLinearEquiv_one {n : ℕ} (f : RatFuncn n) :
    ratMapLinearEquiv (1 : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) f = f := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  simp

theorem ratMapLinearEquiv_mul {n : ℕ} (w₁ w₂ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : RatFuncn n) :
    ratMapLinearEquiv (w₁ * w₂) f = ratMapLinearEquiv w₁ (ratMapLinearEquiv w₂ f) := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  simp [polyMapLinearEquiv_mul]

@[simp]
theorem ratFuncDeg_ratMapLinearEquiv {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : RatFuncn n) :
    ratFuncDeg (ratMapLinearEquiv w f) = ratFuncDeg f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨P, Q, hQ, _, rfl⟩ := exists_relPrime_div f
  have hP : P ≠ 0 := fun h ↦ hf (by simp [h])
  have hPw : polyMapLinearEquiv w P ≠ 0 :=
    (map_ne_zero_iff _ (polyMapLinearEquiv w).injective).mpr hP
  have hQw : polyMapLinearEquiv w Q ≠ 0 :=
    (map_ne_zero_iff _ (polyMapLinearEquiv w).injective).mpr hQ
  rw [map_div₀, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap,
    ratFuncDeg_div hPw hQw, ratFuncDeg_div hP hQ, totalDegree_polyMapLinearEquiv,
    totalDegree_polyMapLinearEquiv]

/-- Translation shift `ℂ`-algebra automorphism `(T_τ f)(z) = f(z + τ)` on `RatFuncn n`. -/
noncomputable def shiftRatFunc {n : ℕ} (τ : Fin n → ℂ) : RatFuncn n ≃ₐ[ℂ] RatFuncn n :=
  IsFractionRing.algEquivOfAlgEquiv (taylorAlgEquiv τ)

@[simp]
theorem shiftRatFunc_algebraMap {n : ℕ} (τ : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    shiftRatFunc τ (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.taylor τ P) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (taylorAlgEquiv τ) P

theorem shiftRatFunc_symm {n : ℕ} (τ : Fin n → ℂ) :
    (shiftRatFunc τ).symm = shiftRatFunc (-τ) := by
  unfold shiftRatFunc
  rw [IsFractionRing.algEquivOfAlgEquiv_symm, taylorAlgEquiv_symm]

@[simp]
theorem shiftRatFunc_zero {n : ℕ} (f : RatFuncn n) : shiftRatFunc 0 f = f := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  simp

theorem shiftRatFunc_add {n : ℕ} (τ σ : Fin n → ℂ) (f : RatFuncn n) :
    shiftRatFunc (τ + σ) f = shiftRatFunc τ (shiftRatFunc σ f) := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  simp [MvPolynomial.taylor_taylor, add_comm τ σ]

@[simp]
theorem ratFuncDeg_shiftRatFunc {n : ℕ} (τ : Fin n → ℂ) (f : RatFuncn n) :
    ratFuncDeg (shiftRatFunc τ f) = ratFuncDeg f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨P, Q, hQ, _, rfl⟩ := exists_relPrime_div f
  have hP : P ≠ 0 := fun h ↦ hf (by simp [h])
  have hPt : MvPolynomial.taylor τ P ≠ 0 :=
    (map_ne_zero_iff _ (taylorAlgEquiv τ).injective).mpr hP
  have hQt : MvPolynomial.taylor τ Q ≠ 0 :=
    (map_ne_zero_iff _ (taylorAlgEquiv τ).injective).mpr hQ
  rw [map_div₀, shiftRatFunc_algebraMap, shiftRatFunc_algebraMap, ratFuncDeg_div hPt hQt,
    ratFuncDeg_div hP hQ, totalDegree_taylor_eq, totalDegree_taylor_eq]

/-- Intertwining identity `w (T_τ f) = T_{w τ} (w f)` on `RatFuncn n`. -/
theorem ratMapLinearEquiv_shiftRatFunc {n : ℕ} (w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (τ : Fin n → ℂ) (f : RatFuncn n) :
    ratMapLinearEquiv w (shiftRatFunc τ f) = shiftRatFunc (w τ) (ratMapLinearEquiv w f) := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  simp [polyMapLinearEquiv_taylor]

end GroupAndShiftActions

/-! ### 3. Polynomial Non-Vanishing Density on `ℂⁿ` and Hyperplanes -/

section PolynomialDensity

/-- For any non-zero polynomial `Q : MvPolynomial (Fin n) ℂ`, the Zariski-open locus
`{z : Fin n → ℂ | MvPolynomial.eval z Q ≠ 0}` is dense in `Fin n → ℂ`. -/
theorem dense_eval_ne_zero {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {z : Fin n → ℂ | MvPolynomial.eval z Q ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z₀, hz₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Fin n → ℂ, MvPolynomial.eval z₁ Q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ (MvPolynomial.funext fun z ↦ by simpa using hall z)
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (z₀ i) + Polynomial.C (z₁ i - z₀ i) * Polynomial.X)
  have hφ_eval : ∀ (P : MvPolynomial (Fin n) ℂ) (ζ : ℂ),
      Polynomial.eval ζ (φ P) = MvPolynomial.eval (z₀ + ζ • (z₁ - z₀)) P := by
    intro P ζ
    induction P using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, MvPolynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, hp]
      simp [φ, mul_comm]
  let linePoly : Polynomial ℂ := φ Q
  have hline_ne : linePoly ≠ 0 := fun h0 ↦ hz₁ (by
    have h1 := hφ_eval Q 1
    change Polynomial.eval 1 linePoly = _ at h1
    rw [h0, Polynomial.eval_zero, one_smul, add_sub_cancel] at h1
    exact h1.symm)
  classical
  let bad : Finset ℂ := linePoly.roots.toFinset
  let w := z₁ - z₀
  let δ : ℝ := r / (2 * (‖w‖ + 1))
  have hδ_pos : 0 < δ := div_pos hr (by positivity)
  let fstep : ℕ → ℂ := fun k ↦ ((δ / (k + 1 : ℝ) : ℝ) : ℂ)
  have hfstep_inj : Function.Injective fstep := fun k₁ k₂ heq ↦ by
    have hreal : δ / (k₁ + 1 : ℝ) = δ / (k₂ + 1 : ℝ) := Complex.ofReal_injective heq
    have hk1 : (0 : ℝ) < k₁ + 1 := by positivity
    have hk2 : (0 : ℝ) < k₂ + 1 := by positivity
    have hdiv := (div_eq_div_iff hk1.ne' hk2.ne').mp hreal
    have hmul := mul_left_cancel₀ hδ_pos.ne' hdiv
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = k₂)
  have hnot_sub : ¬ (Finset.range (bad.card + 1)).image fstep ⊆ bad := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfstep_inj, Finset.card_range] at hcard
    omega
  obtain ⟨t, ht_mem, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht_mem
  refine ⟨z₀ + fstep k • w, hball ?_, fun heval0 ↦ ht_not_bad ?_⟩
  · rw [mem_ball, dist_self_add_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg hδ_pos.le (by positivity))]
    have hk_ge : (1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have h1 : δ / (k + 1 : ℝ) ≤ δ := div_le_self hδ_pos.le hk_ge
    have h2 : δ * ‖w‖ ≤ r / 2 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg w, hr]
    calc (δ / (k + 1 : ℝ)) * ‖w‖ ≤ δ * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
      _ ≤ r / 2 := h2
      _ < r := by linarith
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hline_ne, Polynomial.IsRoot]
    change Polynomial.eval (fstep k) (φ Q) = 0
    rw [hφ_eval]
    exact heval0

/-- A continuous function `F : (Fin n → ℂ) → ℂ` killed everywhere by a non-zero polynomial `Q`
is identically zero. -/
theorem eq_zero_of_eval_mul_eq_zero {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    {F : (Fin n → ℂ) → ℂ} (hF : Continuous F)
    (h : ∀ z : Fin n → ℂ, MvPolynomial.eval z Q * F z = 0) : F = 0 := by
  have hon : ∀ z ∈ {z : Fin n → ℂ | MvPolynomial.eval z Q ≠ 0}, F z = (0 : (Fin n → ℂ) → ℂ) z :=
    fun z hz ↦ (mul_eq_zero.mp (h z)).resolve_left hz
  exact Continuous.ext_on (dense_eval_ne_zero hQ) hF continuous_const hon

/-- If `¬ (affineLinearForm α a ∣ Q)` (`α ≠ 0`), `F` is continuous on `ℂⁿ`, and
`eval z Q * F z = 0` on the hyperplane `bilinPair α z = a`, then `F` vanishes on
`bilinPair α z = a`. -/
theorem eq_zero_on_hyperplane_of_eval_mul_eq_zero {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : ¬ affineLinearForm α a ∣ Q)
    {F : (Fin n → ℂ) → ℂ} (hF : Continuous F)
    (h : ∀ z : Fin n → ℂ, bilinPair α z = a → MvPolynomial.eval z Q * F z = 0) :
    ∀ z : Fin n → ℂ, bilinPair α z = a → F z = 0 := by
  let v := dualBasisVec α
  let proj : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ w - (bilinPair α w - a) • v
  have hproj_on : ∀ w : Fin n → ℂ, bilinPair α (proj w) = a := fun w ↦ by
    simp only [proj, v, bilinPair_sub_right, bilinPair_smul_right, bilinPair_dualBasisVec hα,
      mul_one]
    ring
  have hproj_id : ∀ z : Fin n → ℂ, bilinPair α z = a → proj z = z := fun z hz ↦ by
    simp [proj, hz]
  let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i - MvPolynomial.C (v i) * affineLinearForm α a)
  have hψ_eval : ∀ (P : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ),
      MvPolynomial.eval w (ψ P) = MvPolynomial.eval (proj w) P := by
    intro P w
    induction P using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add p q hp hq => rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
      congr 1
      simp only [ψ, MvPolynomial.aeval_X, map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, eval_affineLinearForm, proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hQp_ne : ψ Q ≠ 0 := fun h0 ↦ hQ ((affineLinearForm_dvd_iff_forall_eval_eq_zero hα a).mpr
    fun z hz ↦ by rw [← hproj_id z hz, ← hψ_eval Q z, h0, map_zero])
  have hproj_cont : Continuous proj := by
    have hbil : Continuous fun w : Fin n → ℂ ↦ bilinPair α w - a :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (analyticOnNhd_bilinPair_right α y (mem_univ y)).continuousAt).sub continuous_const
    exact continuous_id.sub (hbil.smul continuous_const)
  have hzero := eq_zero_of_eval_mul_eq_zero hQp_ne (hF.comp hproj_cont) fun w ↦ by
    rw [hψ_eval Q w, Function.comp_apply]
    exact h (proj w) (hproj_on w)
  intro z hz
  simpa [Function.comp_apply, hproj_id z hz] using congrFun hzero z

end PolynomialDensity

/-! ### 4. Hyperplane Regularity, Simple Poles, Projection, and Restriction -/

section HyperplaneRestriction

/-- A rational function `f : RatFuncn n` is regular along the hyperplane $\langle \alpha, z \rangle
= a$ if it admits a fraction representation `P / Q` whose denominator `Q` is not divisible by
`affineLinearForm α a`. -/
def IsRegularAtHyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) : Prop :=
  ∃ P Q : MvPolynomial (Fin n) ℂ, ¬ (affineLinearForm α a ∣ Q) ∧
    f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q

theorem isRegularAtHyperplane_iff {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    IsRegularAtHyperplane α a f ↔
      ∃ P Q : MvPolynomial (Fin n) ℂ, ¬ (affineLinearForm α a ∣ Q) ∧
        f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q := by rfl

/-- A rational function `f` has at most a simple pole along $\langle \alpha, z \rangle = a$ if
$(\langle \alpha, z \rangle - a) f$ is regular along $\langle \alpha, z \rangle = a$. -/
def HasAtMostSimplePole {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) : Prop :=
  IsRegularAtHyperplane α a
    (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a) * f)

theorem hasAtMostSimplePole_iff {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    HasAtMostSimplePole α a f ↔
      IsRegularAtHyperplane α a
        (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a) * f) := by rfl

/-- A rational function `f` has a genuine simple pole along $\langle \alpha, z \rangle = a$ if it
is not regular there while $(\langle \alpha, z \rangle - a) f$ is regular there. -/
def HasSimplePoleAtHyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) : Prop :=
  ¬ IsRegularAtHyperplane α a f ∧ HasAtMostSimplePole α a f

theorem hasSimplePoleAtHyperplane_iff {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    HasSimplePoleAtHyperplane α a f ↔
      ¬ IsRegularAtHyperplane α a f ∧ HasAtMostSimplePole α a f := by rfl

theorem isRegularAtHyperplane_of_div {n : ℕ} {α : Fin n → ℂ} {a : ℂ}
    (P : MvPolynomial (Fin n) ℂ) {Q : MvPolynomial (Fin n) ℂ}
    (hQ : ¬ affineLinearForm α a ∣ Q) :
    IsRegularAtHyperplane α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) :=
  ⟨P, Q, hQ, rfl⟩

theorem ne_zero_of_not_affineLinearForm_dvd {n : ℕ} {α : Fin n → ℂ} {a : ℂ}
    {Q : MvPolynomial (Fin n) ℂ} (hQ : ¬ affineLinearForm α a ∣ Q) : Q ≠ 0 :=
  fun h0 ↦ hQ (h0 ▸ dvd_zero _)

/-- Coprime fraction characterization of `IsRegularAtHyperplane`. -/
theorem isRegularAtHyperplane_div_of_isRelPrime_iff {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {P Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) (hcop : IsRelPrime P Q) :
    IsRegularAtHyperplane α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) ↔
      ¬ (affineLinearForm α a ∣ Q) := by
  refine ⟨fun ⟨P', Q', hQ', heq⟩ hdvd ↦ ?_, fun hndvd ↦ ⟨P, Q, hndvd, rfl⟩⟩
  have hmul := poly_eq_of_div_eq_div hQ (ne_zero_of_not_affineLinearForm_dvd hQ') heq
  have hp := prime_affineLinearForm hα a
  have hdvd_prod : affineLinearForm α a ∣ P * Q' := hmul ▸ dvd_mul_of_dvd_right hdvd P'
  have hdvd_P : affineLinearForm α a ∣ P := (hp.dvd_or_dvd hdvd_prod).resolve_right hQ'
  exact hp.not_isUnit (hcop hdvd_P hdvd)

/-- When `Q = affineLinearForm α a * Q₁` with `¬ (affineLinearForm α a ∣ Q₁)` and `α ≠ 0`,
`P / Q` is regular at `(α, a)` iff `affineLinearForm α a ∣ P`. -/
theorem isRegularAtHyperplane_div_mul_iff {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {P Q₁ : MvPolynomial (Fin n) ℂ} (hQ₁ : ¬ affineLinearForm α a ∣ Q₁) :
    IsRegularAtHyperplane α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q₁)) ↔
      affineLinearForm α a ∣ P := by
  have hp := prime_affineLinearForm hα a
  have hQ₁0 : Q₁ ≠ 0 := ne_zero_of_not_affineLinearForm_dvd hQ₁
  constructor
  · rintro ⟨P', Q', hQ', heq⟩
    have hmul := poly_eq_of_div_eq_div (mul_ne_zero hp.ne_zero hQ₁0)
      (ne_zero_of_not_affineLinearForm_dvd hQ') heq
    have hdvd : affineLinearForm α a ∣ P * Q' :=
      hmul ▸ ⟨P' * Q₁, by ring⟩
    exact (hp.dvd_or_dvd hdvd).resolve_right hQ'
  · rintro ⟨P₁, rfl⟩
    refine ⟨P₁, Q₁, hQ₁, ?_⟩
    rw [map_mul, map_mul, mul_div_mul_left _ _ (algebraMap_poly_ne_zero hp.ne_zero)]

/-- Simple-pole criterion when `Q = affineLinearForm α a * Q₁` with `¬ (affineLinearForm α a ∣ Q₁)`:
`P / Q` has a simple pole at `(α, a)` iff `¬ (affineLinearForm α a ∣ P)`. -/
theorem hasSimplePoleAtHyperplane_div_mul_iff {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {P Q₁ : MvPolynomial (Fin n) ℂ} (hQ₁ : ¬ affineLinearForm α a ∣ Q₁) :
    HasSimplePoleAtHyperplane α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q₁)) ↔
      ¬ (affineLinearForm α a ∣ P) := by
  have hp := prime_affineLinearForm hα a
  rw [HasSimplePoleAtHyperplane, isRegularAtHyperplane_div_mul_iff hα a hQ₁]
  refine and_iff_left ⟨P, Q₁, hQ₁, ?_⟩
  rw [map_mul, ← mul_div_assoc, mul_div_mul_left _ _ (algebraMap_poly_ne_zero hp.ne_zero)]

theorem isRegularAtHyperplane_algebraMap {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    IsRegularAtHyperplane α a (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) :=
  ⟨P, 1, (prime_affineLinearForm hα a).not_dvd_one, by simp⟩

theorem isRegularAtHyperplane_zero {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ) :
    IsRegularAtHyperplane α a (0 : RatFuncn n) := by
  simpa using isRegularAtHyperplane_algebraMap hα a 0

theorem isRegularAtHyperplane_one {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ) :
    IsRegularAtHyperplane α a (1 : RatFuncn n) := by
  simpa using isRegularAtHyperplane_algebraMap hα a 1

theorem IsRegularAtHyperplane.add {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) {a : ℂ}
    {f g : RatFuncn n} (hf : IsRegularAtHyperplane α a f) (hg : IsRegularAtHyperplane α a g) :
    IsRegularAtHyperplane α a (f + g) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl⟩ := hf
  obtain ⟨P₂, Q₂, hQ₂, rfl⟩ := hg
  exact ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
    (prime_affineLinearForm hα a).not_dvd_mul hQ₁ hQ₂,
    add_div_poly_eq P₁ (ne_zero_of_not_affineLinearForm_dvd hQ₁) P₂
      (ne_zero_of_not_affineLinearForm_dvd hQ₂)⟩

theorem IsRegularAtHyperplane.neg {n : ℕ} {α : Fin n → ℂ} {a : ℂ}
    {f : RatFuncn n} (hf : IsRegularAtHyperplane α a f) :
    IsRegularAtHyperplane α a (-f) := by
  obtain ⟨P, Q, hQ, rfl⟩ := hf
  exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

theorem IsRegularAtHyperplane.sub {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) {a : ℂ}
    {f g : RatFuncn n} (hf : IsRegularAtHyperplane α a f) (hg : IsRegularAtHyperplane α a g) :
    IsRegularAtHyperplane α a (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hα hg.neg

theorem IsRegularAtHyperplane.mul {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) {a : ℂ}
    {f g : RatFuncn n} (hf : IsRegularAtHyperplane α a f) (hg : IsRegularAtHyperplane α a g) :
    IsRegularAtHyperplane α a (f * g) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl⟩ := hf
  obtain ⟨P₂, Q₂, hQ₂, rfl⟩ := hg
  refine ⟨P₁ * P₂, Q₁ * Q₂, (prime_affineLinearForm hα a).not_dvd_mul hQ₁ hQ₂, ?_⟩
  rw [div_mul_div_comm, map_mul, map_mul]

theorem IsRegularAtHyperplane.hasAtMostSimplePole {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) {a : ℂ}
    {f : RatFuncn n} (hf : IsRegularAtHyperplane α a f) :
    HasAtMostSimplePole α a f :=
  (isRegularAtHyperplane_algebraMap hα a _).mul hα hf

theorem HasAtMostSimplePole.add {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) {a : ℂ}
    {f g : RatFuncn n} (hf : HasAtMostSimplePole α a f) (hg : HasAtMostSimplePole α a g) :
    HasAtMostSimplePole α a (f + g) := by
  unfold HasAtMostSimplePole at hf hg ⊢
  rw [mul_add]
  exact hf.add hα hg

theorem HasAtMostSimplePole.neg {n : ℕ} {α : Fin n → ℂ} {a : ℂ}
    {f : RatFuncn n} (hf : HasAtMostSimplePole α a f) :
    HasAtMostSimplePole α a (-f) := by
  unfold HasAtMostSimplePole at hf ⊢
  rw [mul_neg]
  exact hf.neg

/-- Orthogonal vector projection $z \mapsto z - \frac{\langle \alpha, z \rangle - a}{\langle \alpha,
\alpha \rangle} \alpha$ onto the affine hyperplane $\langle \alpha, z \rangle = a$. -/
noncomputable def hyperplaneProjVec {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  z - ((bilinPair α z - a) / bilinPair α α) • α

@[simp]
theorem bilinPair_hyperplaneProjVec {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    (z : Fin n → ℂ) : bilinPair α (hyperplaneProjVec α a z) = a := by
  simp only [hyperplaneProjVec, bilinPair_sub_right, bilinPair_smul_right, div_mul_cancel₀ _ hα]
  ring

theorem hyperplaneProjVec_of_bilinPair_eq {n : ℕ} {α : Fin n → ℂ} {a : ℂ} {z : Fin n → ℂ}
    (hz : bilinPair α z = a) : hyperplaneProjVec α a z = z := by
  simp [hyperplaneProjVec, hz]

theorem hyperplaneProjVec_mul_self_eq_add_smul {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (t : ℂ) (z : Fin n → ℂ) :
    hyperplaneProjVec α (t * bilinPair α α) z = hyperplaneProjVec α 0 z + t • α := by
  ext i
  simp only [hyperplaneProjVec, sub_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hα]
  ring

@[simp]
theorem hyperplaneProjVec_neg_hyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (z : Fin n → ℂ) :
    hyperplaneProjVec (-α) (-a) z = hyperplaneProjVec α a z := by
  ext i
  simp only [hyperplaneProjVec, bilinPair_neg_left, bilinPair_neg_right, neg_neg, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Polynomial algebra endomorphism induced by orthogonal projection onto
$\langle \alpha, z \rangle = a$. -/
noncomputable def hyperplaneProjPoly {n : ℕ} (α : Fin n → ℂ) (a : ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i ↦
    MvPolynomial.X i - MvPolynomial.C (α i / bilinPair α α) * affineLinearForm α a

@[simp]
theorem eval_hyperplaneProjPoly {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (z : Fin n → ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (hyperplaneProjPoly α a P) =
      MvPolynomial.eval (hyperplaneProjVec α a z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [hyperplaneProjPoly]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
    congr 1
    simp only [hyperplaneProjPoly, MvPolynomial.aeval_X, map_sub, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, eval_affineLinearForm, hyperplaneProjVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Kernel theorem for `hyperplaneProjPoly`: for non-isotropic `α`, `hyperplaneProjPoly α a Q = 0`
if and only if `affineLinearForm α a ∣ Q`. -/
theorem hyperplaneProjPoly_eq_zero_iff {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {Q : MvPolynomial (Fin n) ℂ} :
    hyperplaneProjPoly α a Q = 0 ↔ affineLinearForm α a ∣ Q := by
  rw [affineLinearForm_dvd_iff_forall_eval_eq_zero (ne_zero_of_bilinPair_self_ne_zero hα) a]
  constructor
  · intro h0 z hz
    rw [← hyperplaneProjVec_of_bilinPair_eq hz, ← eval_hyperplaneProjPoly, h0, map_zero]
  · intro hvan
    exact MvPolynomial.funext fun z ↦ by
      rw [eval_hyperplaneProjPoly, map_zero, hvan _ (bilinPair_hyperplaneProjVec hα a z)]

@[simp]
theorem hyperplaneProjPoly_neg_hyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    hyperplaneProjPoly (-α) (-a) P = hyperplaneProjPoly α a P :=
  MvPolynomial.funext fun z ↦ by simp

theorem hyperplaneProjPoly_zero_taylor_smul {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (t : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    hyperplaneProjPoly α 0 (MvPolynomial.taylor (t • α) P) =
      hyperplaneProjPoly α (t * bilinPair α α) P :=
  MvPolynomial.funext fun z ↦ by
    rw [eval_hyperplaneProjPoly, MvPolynomial.eval_taylor, eval_hyperplaneProjPoly,
      hyperplaneProjVec_mul_self_eq_add_smul hα]

theorem polyMapLinearEquiv_hyperplaneProjPoly {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    polyMapLinearEquiv w (hyperplaneProjPoly α a P) =
      hyperplaneProjPoly (w α) a (polyMapLinearEquiv w P) :=
  MvPolynomial.funext fun z ↦ by
    rw [eval_polyMapLinearEquiv, eval_hyperplaneProjPoly, eval_hyperplaneProjPoly,
      eval_polyMapLinearEquiv]
    have hvec : hyperplaneProjVec α a (w.symm z) = w.symm (hyperplaneProjVec (w α) a z) := by
      simp only [hyperplaneProjVec, map_sub, map_smul, w.symm_apply_apply]
      rw [← hw α (w.symm z), w.apply_symm_apply, hw α α]
    rw [hvec]

theorem polyMapLinearEquiv_orthoReflect_hyperplaneProjPoly_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) (P : MvPolynomial (Fin n) ℂ) :
    polyMapLinearEquiv (orthoReflectEquiv α hα) (hyperplaneProjPoly α 0 P) =
      hyperplaneProjPoly α 0 P :=
  MvPolynomial.funext fun z ↦ by
    rw [eval_polyMapLinearEquiv, eval_hyperplaneProjPoly, eval_hyperplaneProjPoly]
    have hvec : hyperplaneProjVec α 0 (orthoReflectEquiv α hα z) = hyperplaneProjVec α 0 z := by
      rw [orthoReflectEquiv_apply, hyperplaneProjVec, hyperplaneProjVec, sub_zero,
        bilinPair_orthoReflect_self_left hα, orthoReflect_apply_eq]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hα]
      ring
    simpa using congrArg (fun v ↦ MvPolynomial.eval v P) hvec

/-- Restriction of `f : RatFuncn n` regular along $\langle \alpha, z \rangle = a$
($\langle \alpha, \alpha \rangle \neq 0$) via orthogonal hyperplane projection, returning `0`
otherwise. -/
noncomputable def restrHyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    RatFuncn n := by
  classical
  exact if bilinPair α α ≠ 0 ∧ IsRegularAtHyperplane α a f then
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (hyperplaneProjPoly α a (IsFractionRing.num (MvPolynomial (Fin n) ℂ) f)) /
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (hyperplaneProjPoly α a (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1)
  else 0

/-- Fraction formula for `restrHyperplane` on any `P / Q` with `¬ (affineLinearForm α a ∣ Q)`. -/
theorem restrHyperplane_div {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    (P : MvPolynomial (Fin n) ℂ) {Q : MvPolynomial (Fin n) ℂ}
    (hQ : ¬ affineLinearForm α a ∣ Q) :
    restrHyperplane α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (hyperplaneProjPoly α a P) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (hyperplaneProjPoly α a Q) := by
  classical
  set f := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q
  have hcond : bilinPair α α ≠ 0 ∧ IsRegularAtHyperplane α a f := ⟨hα, ⟨P, Q, hQ, rfl⟩⟩
  unfold restrHyperplane
  rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim]
  set N := IsFractionRing.num (MvPolynomial (Fin n) ℂ) f
  set D : MvPolynomial (Fin n) ℂ := (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1
  have hD0 : D ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hndvdD : ¬ (affineLinearForm α a ∣ D) :=
    (isRegularAtHyperplane_div_of_isRelPrime_iff (ne_zero_of_bilinPair_self_ne_zero hα) a hD0
      (IsFractionRing.num_den_reduced (MvPolynomial (Fin n) ℂ) f)).mp
      (by rw [IsFractionRing.mk'_num_den']; exact hcond.2)
  have hprojD : hyperplaneProjPoly α a D ≠ 0 :=
    mt (hyperplaneProjPoly_eq_zero_iff hα a).mp hndvdD
  have hprojQ : hyperplaneProjPoly α a Q ≠ 0 :=
    mt (hyperplaneProjPoly_eq_zero_iff hα a).mp hQ
  have hmul : N * Q = P * D := poly_eq_of_div_eq_div hD0 (ne_zero_of_not_affineLinearForm_dvd hQ)
    (IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) f)
  rw [div_eq_div_iff (algebraMap_poly_ne_zero hprojD) (algebraMap_poly_ne_zero hprojQ),
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, hmul]

theorem restrHyperplane_algebraMap {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    restrHyperplane α a (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (hyperplaneProjPoly α a P) := by
  have hp := prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα) a
  have h1 : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) 1 := by simp
  rw [h1, restrHyperplane_div hα a P hp.not_dvd_one, map_one, map_one, div_one]

@[simp]
theorem restrHyperplane_zero {n : ℕ} (α : Fin n → ℂ) (a : ℂ) :
    restrHyperplane α a (0 : RatFuncn n) = 0 := by
  by_cases hα : bilinPair α α = 0
  · classical simp [restrHyperplane, hα]
  · rw [← map_zero (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)),
      restrHyperplane_algebraMap hα, map_zero, map_zero]

theorem restrHyperplane_one {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ) :
    restrHyperplane α a (1 : RatFuncn n) = 1 := by
  rw [← map_one (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)),
    restrHyperplane_algebraMap hα, map_one, map_one]

theorem restrHyperplane_add {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {f g : RatFuncn n} (hf : IsRegularAtHyperplane α a f) (hg : IsRegularAtHyperplane α a g) :
    restrHyperplane α a (f + g) = restrHyperplane α a f + restrHyperplane α a g := by
  obtain ⟨P₁, Q₁, hQ₁, rfl⟩ := hf
  obtain ⟨P₂, Q₂, hQ₂, rfl⟩ := hg
  have hp := prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα) a
  have hQ₁₂ : ¬ affineLinearForm α a ∣ Q₁ * Q₂ := hp.not_dvd_mul hQ₁ hQ₂
  have hsum := add_div_poly_eq P₁ (ne_zero_of_not_affineLinearForm_dvd hQ₁) P₂
    (ne_zero_of_not_affineLinearForm_dvd hQ₂)
  rw [hsum, restrHyperplane_div hα a _ hQ₁₂, restrHyperplane_div hα a P₁ hQ₁,
    restrHyperplane_div hα a P₂ hQ₂,
    add_div_poly_eq _ (mt (hyperplaneProjPoly_eq_zero_iff hα a).mp hQ₁) _
      (mt (hyperplaneProjPoly_eq_zero_iff hα a).mp hQ₂),
    map_add, map_mul, map_mul, map_mul]

theorem restrHyperplane_neg {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    restrHyperplane α a (-f) = -restrHyperplane α a f := by
  by_cases h : bilinPair α α ≠ 0 ∧ IsRegularAtHyperplane α a f
  · obtain ⟨P, Q, hQ, rfl⟩ := h.2
    have hneg : -(algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (-P) /
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q := by rw [map_neg, neg_div]
    rw [hneg, restrHyperplane_div h.1 a (-P) hQ, restrHyperplane_div h.1 a P hQ, map_neg, map_neg,
      neg_div]
  · have h' : ¬ (bilinPair α α ≠ 0 ∧ IsRegularAtHyperplane α a (-f)) := fun ⟨h1, h2⟩ ↦
      h ⟨h1, by simpa using h2.neg⟩
    classical
    simp only [restrHyperplane, h, h', ↓reduceIte, neg_zero]

theorem restrHyperplane_sub {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {f g : RatFuncn n} (hf : IsRegularAtHyperplane α a f) (hg : IsRegularAtHyperplane α a g) :
    restrHyperplane α a (f - g) = restrHyperplane α a f - restrHyperplane α a g := by
  rw [sub_eq_add_neg, restrHyperplane_add hα a hf hg.neg, restrHyperplane_neg, sub_eq_add_neg]

theorem restrHyperplane_mul {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {f g : RatFuncn n} (hf : IsRegularAtHyperplane α a f) (hg : IsRegularAtHyperplane α a g) :
    restrHyperplane α a (f * g) = restrHyperplane α a f * restrHyperplane α a g := by
  obtain ⟨P₁, Q₁, hQ₁, rfl⟩ := hf
  obtain ⟨P₂, Q₂, hQ₂, rfl⟩ := hg
  have hp := prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα) a
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    restrHyperplane_div hα a _ (hp.not_dvd_mul hQ₁ hQ₂),
    restrHyperplane_div hα a P₁ hQ₁, restrHyperplane_div hα a P₂ hQ₂,
    div_mul_div_comm, map_mul, map_mul, map_mul, map_mul]

/-- Divisibility criterion for `restrHyperplane α a (P / Q) = 0`. -/
theorem restrHyperplane_div_eq_zero_iff {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {P Q : MvPolynomial (Fin n) ℂ} (hQ : ¬ affineLinearForm α a ∣ Q) :
    restrHyperplane α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) = 0 ↔
      affineLinearForm α a ∣ P := by
  rw [restrHyperplane_div hα a P hQ,
    div_eq_zero_iff,
    or_iff_left (algebraMap_poly_ne_zero (mt (hyperplaneProjPoly_eq_zero_iff hα a).mp hQ)),
    IsFractionRing.to_map_eq_zero_iff, hyperplaneProjPoly_eq_zero_iff hα a]

/-- Vanishing characterization of `restrHyperplane` for regular rational functions. -/
theorem restrHyperplane_eq_zero_iff {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {f : RatFuncn n} (hf : IsRegularAtHyperplane α a f) :
    restrHyperplane α a f = 0 ↔
      ∃ P Q : MvPolynomial (Fin n) ℂ, ¬ (affineLinearForm α a ∣ Q) ∧ affineLinearForm α a ∣ P ∧
        f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q := by
  obtain ⟨P, Q, hQ, rfl⟩ := hf
  constructor
  · intro h0
    exact ⟨P, Q, hQ, (restrHyperplane_div_eq_zero_iff hα a hQ).mp h0, rfl⟩
  · rintro ⟨P', Q', hQ', hP', heq⟩
    rw [heq]
    exact (restrHyperplane_div_eq_zero_iff hα a hQ').mpr hP'

/-- Shifting by `t • α` and restricting to `⟨α, z⟩ = 0` preserves hyperplane regularity relative
to `⟨α, z⟩ = t * ⟨α, α⟩`. -/
theorem isRegularAtHyperplane_zero_shiftRatFunc_smul_iff {n : ℕ} (α : Fin n → ℂ)
    (t : ℂ) (f : RatFuncn n) :
    IsRegularAtHyperplane α 0 (shiftRatFunc (t • α) f) ↔
      IsRegularAtHyperplane α (t * bilinPair α α) f := by
  constructor
  · rintro ⟨P, Q, hQ, heq⟩
    refine ⟨MvPolynomial.taylor (-(t • α)) P, MvPolynomial.taylor (-(t • α)) Q, ?_, ?_⟩
    · intro hdvd
      apply hQ
      have h := map_dvd (MvPolynomial.taylor (t • α)) hdvd
      rwa [MvPolynomial.taylor_taylor, add_neg_cancel, MvPolynomial.taylor_zero,
        taylor_affineLinearForm, bilinPair_smul_right, sub_self] at h
    · have h := congrArg (shiftRatFunc (-(t • α))) heq
      simpa [← shiftRatFunc_add] using h
  · rintro ⟨P, Q, hQ, rfl⟩
    refine ⟨MvPolynomial.taylor (t • α) P, MvPolynomial.taylor (t • α) Q, ?_, by simp⟩
    intro hdvd
    apply hQ
    have h := map_dvd (MvPolynomial.taylor (-(t • α))) hdvd
    have hsub : (0 : ℂ) - bilinPair α (-(t • α)) = t * bilinPair α α := by
      simp
    rwa [MvPolynomial.taylor_taylor, neg_add_cancel, MvPolynomial.taylor_zero,
      taylor_affineLinearForm, hsub] at h

theorem restrHyperplane_zero_shiftRatFunc_smul {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (t : ℂ) (f : RatFuncn n) :
    restrHyperplane α 0 (shiftRatFunc (t • α) f) =
      restrHyperplane α (t * bilinPair α α) f := by
  by_cases hf : IsRegularAtHyperplane α (t * bilinPair α α) f
  · obtain ⟨P, Q, hQ, rfl⟩ := hf
    have hQt : ¬ affineLinearForm α 0 ∣ MvPolynomial.taylor (t • α) Q := by
      rw [← hyperplaneProjPoly_eq_zero_iff hα 0, hyperplaneProjPoly_zero_taylor_smul hα,
        hyperplaneProjPoly_eq_zero_iff hα]
      exact hQ
    rw [map_div₀, shiftRatFunc_algebraMap, shiftRatFunc_algebraMap,
      restrHyperplane_div hα 0 _ hQt, restrHyperplane_div hα (t * bilinPair α α) P hQ,
      hyperplaneProjPoly_zero_taylor_smul hα, hyperplaneProjPoly_zero_taylor_smul hα]
  · have hft : ¬ IsRegularAtHyperplane α 0 (shiftRatFunc (t • α) f) :=
      mt (isRegularAtHyperplane_zero_shiftRatFunc_smul_iff α t f).mp hf
    classical
    simp [restrHyperplane, hf, hft]

theorem affineLinearForm_neg {n : ℕ} (α : Fin n → ℂ) (a : ℂ) :
    affineLinearForm (-α) (-a) = -affineLinearForm α a :=
  MvPolynomial.funext fun z ↦ by simp; ring

@[simp]
theorem isRegularAtHyperplane_neg_hyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    IsRegularAtHyperplane (-α) (-a) f ↔ IsRegularAtHyperplane α a f := by
  simp only [IsRegularAtHyperplane, affineLinearForm_neg, neg_dvd]

@[simp]
theorem restrHyperplane_neg_hyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    restrHyperplane (-α) (-a) f = restrHyperplane α a f := by
  classical
  simp [restrHyperplane]

theorem isRegularAtHyperplane_ratMapLinearEquiv_iff {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    IsRegularAtHyperplane (w α) a (ratMapLinearEquiv w f) ↔ IsRegularAtHyperplane α a f := by
  constructor
  · rintro ⟨P, Q, hQ, heq⟩
    refine ⟨polyMapLinearEquiv w.symm P, polyMapLinearEquiv w.symm Q, fun hdvd ↦ hQ ?_, ?_⟩
    · have h := map_dvd (polyMapLinearEquiv w) hdvd
      rwa [polyMapLinearEquiv_affineLinearForm hw, ← polyMapLinearEquiv_symm,
        AlgEquiv.apply_symm_apply] at h
    · have h := congrArg (ratMapLinearEquiv w.symm) heq
      rw [← ratMapLinearEquiv_symm, AlgEquiv.symm_apply_apply] at h
      simpa using h
  · rintro ⟨P, Q, hQ, rfl⟩
    refine ⟨polyMapLinearEquiv w P, polyMapLinearEquiv w Q, fun hdvd ↦ hQ ?_, by simp⟩
    have hwsym : ∀ u v : Fin n → ℂ, bilinPair (w.symm u) (w.symm v) = bilinPair u v :=
      fun u v ↦ by rw [← hw (w.symm u) (w.symm v), w.apply_symm_apply, w.apply_symm_apply]
    have h := map_dvd (polyMapLinearEquiv w.symm) hdvd
    rwa [polyMapLinearEquiv_affineLinearForm hwsym, w.symm_apply_apply, ← polyMapLinearEquiv_symm,
      AlgEquiv.symm_apply_apply] at h

/-- Orthogonal equivariance of `restrHyperplane`. -/
theorem restrHyperplane_ratMapLinearEquiv {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    restrHyperplane (w α) a (ratMapLinearEquiv w f) =
      ratMapLinearEquiv w (restrHyperplane α a f) := by
  by_cases h : bilinPair α α ≠ 0 ∧ IsRegularAtHyperplane α a f
  · obtain ⟨P, Q, hQ, rfl⟩ := h.2
    have hQw : ¬ affineLinearForm (w α) a ∣ polyMapLinearEquiv w Q := by
      intro hdvd
      have hwsym : ∀ u v : Fin n → ℂ, bilinPair (w.symm u) (w.symm v) = bilinPair u v :=
        fun u v ↦ by rw [← hw (w.symm u) (w.symm v), w.apply_symm_apply, w.apply_symm_apply]
      have hdvd' := map_dvd (polyMapLinearEquiv w.symm) hdvd
      rw [polyMapLinearEquiv_affineLinearForm hwsym, w.symm_apply_apply,
        ← polyMapLinearEquiv_symm, AlgEquiv.symm_apply_apply] at hdvd'
      exact hQ hdvd'
    have hwα : bilinPair (w α) (w α) ≠ 0 := by rw [hw]; exact h.1
    rw [map_div₀, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap,
      restrHyperplane_div hwα a _ hQw, restrHyperplane_div h.1 a P hQ,
      map_div₀, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap,
      polyMapLinearEquiv_hyperplaneProjPoly hw, polyMapLinearEquiv_hyperplaneProjPoly hw]
  · have hw' : ¬ (bilinPair (w α) (w α) ≠ 0 ∧
        IsRegularAtHyperplane (w α) a (ratMapLinearEquiv w f)) := by
      rw [hw α α, isRegularAtHyperplane_ratMapLinearEquiv_iff hw]
      exact h
    classical
    simp only [restrHyperplane, hw', h, ↓reduceIte, map_zero]

theorem ratMapLinearEquiv_orthoReflect_restrHyperplane_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) (f : RatFuncn n) :
    ratMapLinearEquiv (orthoReflectEquiv α hα) (restrHyperplane α 0 f) =
      restrHyperplane α 0 f := by
  by_cases hf : IsRegularAtHyperplane α 0 f
  · obtain ⟨P, Q, hQ, rfl⟩ := hf
    rw [restrHyperplane_div hα 0 P hQ, map_div₀, ratMapLinearEquiv_algebraMap,
      ratMapLinearEquiv_algebraMap, polyMapLinearEquiv_orthoReflect_hyperplaneProjPoly_zero,
      polyMapLinearEquiv_orthoReflect_hyperplaneProjPoly_zero]
  · classical simp [restrHyperplane, hf]

end HyperplaneRestriction

/-! ### 5. Algebraic Hyperplane Residue `hyperplaneResidue` -/

section HyperplaneResidue

/-- Algebraic residue $\mathrm{res}_{\langle \alpha, z \rangle = a}(f) =
\left.((\langle \alpha, z \rangle - a) f)\right|_{\langle \alpha, z \rangle = a}$ of a rational
function along the hyperplane $\langle \alpha, z \rangle = a$. -/
noncomputable def hyperplaneResidue {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    RatFuncn n :=
  restrHyperplane α a
    (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a) * f)

theorem hyperplaneResidue_def {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    hyperplaneResidue α a f =
      restrHyperplane α a
        (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a) * f) := by rfl

/-- Explicit formula for `hyperplaneResidue` on `P / (affineLinearForm α a * Q₁)` when
`¬ (affineLinearForm α a ∣ Q₁)`. -/
theorem hyperplaneResidue_div_mul {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    (P : MvPolynomial (Fin n) ℂ) {Q₁ : MvPolynomial (Fin n) ℂ}
    (hQ₁ : ¬ affineLinearForm α a ∣ Q₁) :
    hyperplaneResidue α a
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q₁)) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (hyperplaneProjPoly α a P) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (hyperplaneProjPoly α a Q₁) := by
  have hp := prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα) a
  rw [hyperplaneResidue_def, map_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (algebraMap_poly_ne_zero hp.ne_zero), restrHyperplane_div hα a P hQ₁]

/-- Additivity of `hyperplaneResidue` on rational functions with at most a simple pole. -/
theorem hyperplaneResidue_add {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) (a : ℂ)
    {f g : RatFuncn n} (hf : HasAtMostSimplePole α a f) (hg : HasAtMostSimplePole α a g) :
    hyperplaneResidue α a (f + g) = hyperplaneResidue α a f + hyperplaneResidue α a g := by
  rw [hyperplaneResidue_def, mul_add, restrHyperplane_add hα a hf hg, ← hyperplaneResidue_def,
    ← hyperplaneResidue_def]

theorem hyperplaneResidue_neg {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    hyperplaneResidue α a (-f) = -hyperplaneResidue α a f := by
  rw [hyperplaneResidue_def, mul_neg, restrHyperplane_neg, ← hyperplaneResidue_def]

/-- For `f` with at most a simple pole at `(α, a)` (`⟨α, α⟩ ≠ 0`), `f` is regular at `(α, a)`
if and only if `hyperplaneResidue α a f = 0`. -/
theorem isRegularAtHyperplane_iff_hyperplaneResidue_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) (a : ℂ) {f : RatFuncn n} (hf : HasAtMostSimplePole α a f) :
    IsRegularAtHyperplane α a f ↔ hyperplaneResidue α a f = 0 := by
  obtain ⟨P, Q₁, hQ₁, heq⟩ := hf
  have hp := prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα) a
  have hf_eq : f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q₁) := by
    apply mul_left_cancel₀ (algebraMap_poly_ne_zero hp.ne_zero)
    rw [heq, map_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ (algebraMap_poly_ne_zero hp.ne_zero)]
  rw [hf_eq, isRegularAtHyperplane_div_mul_iff (ne_zero_of_bilinPair_self_ne_zero hα) a hQ₁,
    hyperplaneResidue_def, ← hf_eq, heq, restrHyperplane_div_eq_zero_iff hα a hQ₁]

/-- Pointwise hyperplane vanishing criterion for `hyperplaneResidue`: when
`f * algebraMap (affineLinearForm α a * Q) = algebraMap P` with `¬ (affineLinearForm α a ∣ Q)`,
`hyperplaneResidue α a f = 0` iff `P` vanishes on `bilinPair α z = a`. -/
theorem hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) (a : ℂ) {f : RatFuncn n} {P Q : MvPolynomial (Fin n) ℂ}
    (hQ : ¬ affineLinearForm α a ∣ Q)
    (hclear : f * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) :
    hyperplaneResidue α a f = 0 ↔
      ∀ z : Fin n → ℂ, bilinPair α z = a → MvPolynomial.eval z P = 0 := by
  have hp := prime_affineLinearForm (ne_zero_of_bilinPair_self_ne_zero hα) a
  have hQ0 : Q ≠ 0 := ne_zero_of_not_affineLinearForm_dvd hQ
  have hf_eq : f = algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q) :=
    (eq_div_iff (algebraMap_poly_ne_zero (mul_ne_zero hp.ne_zero hQ0))).mpr hclear
  have hhp : HasAtMostSimplePole α a f := ⟨P, Q, hQ, by
    rw [hf_eq, map_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ (algebraMap_poly_ne_zero hp.ne_zero)]⟩
  rw [← isRegularAtHyperplane_iff_hyperplaneResidue_eq_zero hα a hhp, hf_eq,
    isRegularAtHyperplane_div_mul_iff (ne_zero_of_bilinPair_self_ne_zero hα) a hQ,
    affineLinearForm_dvd_iff_forall_eval_eq_zero (ne_zero_of_bilinPair_self_ne_zero hα) a]

/-- Negating `(α, a)` flips the sign of `hyperplaneResidue`. -/
@[simp]
theorem hyperplaneResidue_neg_hyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    hyperplaneResidue (-α) (-a) f = -hyperplaneResidue α a f := by
  rw [hyperplaneResidue_def, affineLinearForm_neg, map_neg, neg_mul, restrHyperplane_neg_hyperplane,
    restrHyperplane_neg, ← hyperplaneResidue_def]

theorem hasAtMostSimplePole_ratMapLinearEquiv_iff {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    HasAtMostSimplePole (w α) a (ratMapLinearEquiv w f) ↔ HasAtMostSimplePole α a f := by
  rw [HasAtMostSimplePole, ← polyMapLinearEquiv_affineLinearForm hw, ← ratMapLinearEquiv_algebraMap,
    ← map_mul, isRegularAtHyperplane_ratMapLinearEquiv_iff hw, HasAtMostSimplePole]

theorem hasSimplePoleAtHyperplane_ratMapLinearEquiv_iff {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    HasSimplePoleAtHyperplane (w α) a (ratMapLinearEquiv w f) ↔
      HasSimplePoleAtHyperplane α a f := by
  rw [HasSimplePoleAtHyperplane, HasSimplePoleAtHyperplane,
    isRegularAtHyperplane_ratMapLinearEquiv_iff hw,
    hasAtMostSimplePole_ratMapLinearEquiv_iff hw]

/-- Orthogonal equivariance of `hyperplaneResidue`. -/
theorem hyperplaneResidue_ratMapLinearEquiv {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (α : Fin n → ℂ) (a : ℂ) (f : RatFuncn n) :
    hyperplaneResidue (w α) a (ratMapLinearEquiv w f) =
      ratMapLinearEquiv w (hyperplaneResidue α a f) := by
  rw [hyperplaneResidue_def, ← polyMapLinearEquiv_affineLinearForm hw,
    ← ratMapLinearEquiv_algebraMap, ← map_mul, restrHyperplane_ratMapLinearEquiv hw,
    ← hyperplaneResidue_def]

/-- Orthogonal reflection across `⟨α, z⟩ = 0` negates the residue at `⟨α, z⟩ = 0`. -/
theorem hyperplaneResidue_orthoReflect_zero {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (f : RatFuncn n) :
    hyperplaneResidue α 0 (ratMapLinearEquiv (orthoReflectEquiv α hα) f) =
      -hyperplaneResidue α 0 f := by
  have hw : ∀ u v : Fin n → ℂ,
      bilinPair (orthoReflectEquiv α hα u) (orthoReflectEquiv α hα v) = bilinPair u v :=
    bilinPair_orthoReflect hα
  have h1 := hyperplaneResidue_ratMapLinearEquiv hw α 0 f
  have hneg0 : (-0 : ℂ) = 0 := neg_zero
  rw [orthoReflectEquiv_apply, orthoReflect_self hα, ← hneg0,
    hyperplaneResidue_neg_hyperplane, hneg0] at h1
  conv_rhs at h1 =>
    rw [hyperplaneResidue_def, ratMapLinearEquiv_orthoReflect_restrHyperplane_zero hα,
      ← hyperplaneResidue_def]
  linear_combination -h1

end HyperplaneResidue

end Papers.arxiv_2204_03677
