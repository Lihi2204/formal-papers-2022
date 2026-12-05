module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2212_09852.ModularMonoids

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Case $k = 5$: Cyclotomic Ring $\mathbb{Z}[\zeta_5]$ and $\mathrm{SL}_2(\mathbb{F}_5)$ Isomorphism

This module formalizes under standard Lean axioms the algebraic core of the $k = 5$ case of
Remark 2.4 (`qmarkoff.tex`, lines 531–534, 538, 559–560) from
Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity
conjecture holds* (`arXiv:2212.09852v4`).

## Main declarations

- Cyclotomic ring & homomorphisms: `ZetaFiveRing`, `z5`, `isPrimitiveRoot_zeta_five`,
  `zeta_five_cyclotomic`, `zetaFiveToComplex`, `zetaFiveToComplex_injective`, `zetaFiveToZMod5`.
- Entrywise mod-$5$ reduction: `qMu_zeta_five_eq_map`, `zetaFiveToZMod5_qMu`,
  `mu_mod_five_eq_of_qMu_zeta_five_eq`.
- 120-element normal form: `A5`, `B5`, `S5`, `C5`, `J1_5`, `J2_5`, `J3_5`, `matQ5`, `norm5Elem`,
  `qMuNorm5`, `qMuNormalized_five_eq_map`, `qMu_eq_z5_pow_smul_qMuNorm5`,
  `exists_norm5Elem_eq_qMuNorm5`, `exists_word_qMuNorm5_eq_norm5Elem`,
  `exists_norm5_of_qMu_z5`, `exists_word_qMu_z5_eq`.
- Isomorphism & finite-group theorem: `qMuNormalizedMonoid_five_equiv`,
  `isFiniteGroupSubmonoid_qMuMonoid_five`.

## Source correspondence

- `qmarkoff.tex`, Section 2 (Remark 2.4, lines 531–534, 538,
  559–560): $\mathrm{SL}_2(\mathbb{F}_5)$ isomorphism for the normalized submonoid at $k = 5$,
  finiteness of the generated matrix groups, and entrywise reduction modulo $5$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Exact Cyclotomic Integer Ring $\mathbb{Z}[\zeta_5]$ -/

/-- Exact representation of cyclotomic integers
$c_0 + c_1 \zeta_5 + c_2 \zeta_5^2 + c_3 \zeta_5^3 \in \mathbb{Z}[\zeta_5] \cong
\mathbb{Z}[X] / (\Phi_5(X))$. -/
@[ext]
structure ZetaFiveRing where
  /-- Constant coefficient ($1$). -/
  c0 : ℤ
  /-- Coefficient of $\zeta_5$. -/
  c1 : ℤ
  /-- Coefficient of $\zeta_5^2$. -/
  c2 : ℤ
  /-- Coefficient of $\zeta_5^3$. -/
  c3 : ℤ
deriving DecidableEq

/-- Zero element of `ZetaFiveRing`. -/
instance instZeroZetaFiveRing : Zero ZetaFiveRing := ⟨⟨0, 0, 0, 0⟩⟩

/-- Multiplicative identity of `ZetaFiveRing`. -/
instance instOneZetaFiveRing : One ZetaFiveRing := ⟨⟨1, 0, 0, 0⟩⟩

/-- Componentwise addition on `ZetaFiveRing`. -/
instance instAddZetaFiveRing : Add ZetaFiveRing :=
  ⟨fun p q ↦ ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3⟩⟩

/-- Componentwise negation on `ZetaFiveRing`. -/
instance instNegZetaFiveRing : Neg ZetaFiveRing := ⟨fun p ↦ ⟨-p.c0, -p.c1, -p.c2, -p.c3⟩⟩

/-- Componentwise subtraction on `ZetaFiveRing`. -/
instance instSubZetaFiveRing : Sub ZetaFiveRing :=
  ⟨fun p q ↦ ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3⟩⟩

/-- Multiplication on `ZetaFiveRing` reduced modulo $\Phi_5(X) = 1 + X + X^2 + X^3 + X^4$. -/
instance instMulZetaFiveRing : Mul ZetaFiveRing :=
  ⟨fun p q ↦
    let r4 := p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1
    ⟨p.c0 * q.c0 - r4 + (p.c2 * q.c3 + p.c3 * q.c2),
     (p.c0 * q.c1 + p.c1 * q.c0) - r4 + p.c3 * q.c3,
     (p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0) - r4,
     (p.c0 * q.c3 + p.c1 * q.c2 + p.c2 * q.c1 + p.c3 * q.c0) - r4⟩⟩

private lemma zf_zero : (0 : ZetaFiveRing) = ⟨0, 0, 0, 0⟩ := rfl
private lemma zf_one : (1 : ZetaFiveRing) = ⟨1, 0, 0, 0⟩ := rfl
private lemma zf_add (p q : ZetaFiveRing) :
    p + q = ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3⟩ := rfl
private lemma zf_neg (p : ZetaFiveRing) : -p = ⟨-p.c0, -p.c1, -p.c2, -p.c3⟩ := rfl
private lemma zf_sub (p q : ZetaFiveRing) :
    p - q = ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3⟩ := rfl
private lemma zf_mul (p q : ZetaFiveRing) :
    p * q = ⟨p.c0 * q.c0 - (p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1) +
        (p.c2 * q.c3 + p.c3 * q.c2),
      (p.c0 * q.c1 + p.c1 * q.c0) - (p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1) + p.c3 * q.c3,
      (p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0) - (p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1),
      (p.c0 * q.c3 + p.c1 * q.c2 + p.c2 * q.c1 + p.c3 * q.c0) -
        (p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1)⟩ := rfl

/-- Commutative ring structure on `ZetaFiveRing` modulo $\Phi_5(X)$. -/
instance instCommRingZetaFiveRing : CommRing ZetaFiveRing where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp only [zf_add] <;> ring
  zero_add a := by ext <;> simp only [zf_zero, zf_add] <;> ring
  add_zero a := by ext <;> simp only [zf_zero, zf_add] <;> ring
  sub_eq_add_neg a b := by ext <;> simp only [zf_sub, zf_add, zf_neg] <;> ring
  neg_add_cancel a := by ext <;> simp only [zf_zero, zf_add, zf_neg] <;> ring
  add_comm a b := by ext <;> simp only [zf_add] <;> ring
  left_distrib a b c := by ext <;> simp only [zf_add, zf_mul] <;> ring
  right_distrib a b c := by ext <;> simp only [zf_add, zf_mul] <;> ring
  zero_mul a := by ext <;> simp only [zf_zero, zf_mul] <;> ring
  mul_zero a := by ext <;> simp only [zf_zero, zf_mul] <;> ring
  mul_assoc a b c := by ext <;> simp only [zf_mul] <;> ring
  one_mul a := by ext <;> simp only [zf_one, zf_mul] <;> ring
  mul_one a := by ext <;> simp only [zf_one, zf_mul] <;> ring
  mul_comm a b := by ext <;> simp only [zf_mul] <;> ring

/-- The canonical generator $\zeta_5 \in \mathbb{Z}[\zeta_5]$. -/
@[expose] def z5 : ZetaFiveRing := ⟨0, 1, 0, 0⟩

theorem z5_def : z5 = ⟨0, 1, 0, 0⟩ := by rfl
@[simp, grind =] theorem z5_pow_five : z5 ^ 5 = 1 := by decide
/-- Coordinate representation of $\zeta_5^2$ in `ZetaFiveRing`. -/
theorem z5_sq : z5 ^ 2 = ⟨0, 0, 1, 0⟩ := by decide
/-- Coordinate representation of $\zeta_5^3$ in `ZetaFiveRing`. -/
theorem z5_cube : z5 ^ 3 = ⟨0, 0, 0, 1⟩ := by decide
/-- Cyclotomic reduction $\zeta_5^4 = -1 - \zeta_5 - \zeta_5^2 - \zeta_5^3$ in `ZetaFiveRing`. -/
theorem z5_pow_four : z5 ^ 4 = ⟨-1, -1, -1, -1⟩ := by decide

/-- Cyclotomic relation $1 + \zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4 = 0$ in
`ZetaFiveRing`. -/
theorem z5_cyclotomic : 1 + z5 + z5 ^ 2 + z5 ^ 3 + z5 ^ 4 = 0 := by decide

/-- Periodicity reduction $\zeta_5^n = \zeta_5^{n \bmod 5}$ in `ZetaFiveRing`. -/
theorem z5_pow_mod (n : ℕ) : z5 ^ n = z5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, z5_pow_five, one_pow, one_mul]

/-! ### 2. Complex Embedding and Reduction mod $5$ -/

/-- The complex root $\zeta_5 = \exp(2\pi i / 5)$ is a primitive fifth root of unity. -/
theorem isPrimitiveRoot_zeta_five : IsPrimitiveRoot (zeta 5) 5 := by
  rw [zeta_def]; simpa using Complex.isPrimitiveRoot_exp 5 (by decide)

/-- Cyclotomic relation $1 + \zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4 = 0$ in $\mathbb{C}$. -/
theorem zeta_five_cyclotomic : 1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
  simpa [Finset.sum_range_succ, add_assoc] using
    isPrimitiveRoot_zeta_five.geom_sum_eq_zero (by decide : 1 < 5)

/-- Periodicity relation $\zeta_5^5 = 1$ in $\mathbb{C}$. -/
@[simp, grind =] theorem zeta_five_pow_five : zeta 5 ^ 5 = 1 := zeta_pow_self (by decide)

/-- Inverse identity $\zeta_5^{-1} = \zeta_5^4$ in $\mathbb{C}$. -/
theorem zeta_five_inv : (zeta 5)⁻¹ = zeta 5 ^ 4 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', zeta_five_pow_five])

/-- Squared inverse identity $(\zeta_5^{-1})^2 = \zeta_5^3$ in $\mathbb{C}$. -/
theorem zeta_five_inv_sq : (zeta 5)⁻¹ ^ 2 = zeta 5 ^ 3 := by
  rw [zeta_five_inv, ← pow_mul, show (4 : ℕ) * 2 = 5 + 3 by rfl, pow_add, zeta_five_pow_five,
    one_mul]

/-- Canonical ring homomorphism $\mathbb{Z}[\zeta_5] \to \mathbb{C}$ sending `z5` to `zeta 5`. -/
noncomputable def zetaFiveToComplex : ZetaFiveRing →+* ℂ where
  toFun p :=
    (p.c0 : ℂ) + (p.c1 : ℂ) * zeta 5 + (p.c2 : ℂ) * zeta 5 ^ 2 + (p.c3 : ℂ) * zeta 5 ^ 3
  map_one' := by simp [zf_one]
  map_mul' p q := by
    simp only [zf_mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
    set z := zeta 5
    have hcyc : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := zeta_five_cyclotomic
    linear_combination
      (-(((p.c1 : ℂ) * q.c3 + p.c2 * q.c2 + p.c3 * q.c1) +
        ((p.c2 : ℂ) * q.c3 + p.c3 * q.c2) * (z - 1) +
        ((p.c3 : ℂ) * q.c3) * z * (z - 1))) * hcyc
  map_zero' := by simp [zf_zero]
  map_add' p q := by simp only [zf_add, Int.cast_add]; ring

theorem zetaFiveToComplex_apply (p : ZetaFiveRing) :
    zetaFiveToComplex p =
      (p.c0 : ℂ) + (p.c1 : ℂ) * zeta 5 + (p.c2 : ℂ) * zeta 5 ^ 2 + (p.c3 : ℂ) * zeta 5 ^ 3 := by
  rfl

@[simp, grind =] theorem zetaFiveToComplex_z5 : zetaFiveToComplex z5 = zeta 5 := by
  rw [zetaFiveToComplex_apply, z5_def]; simp

/-- The complex embedding $\mathbb{Z}[\zeta_5] \hookrightarrow \mathbb{C}$ is injective, since
$\Phi_5(X)$ is the minimal polynomial of $\zeta_5$ over $\mathbb{Q}$ and has degree $4$. -/
theorem zetaFiveToComplex_injective : Function.Injective zetaFiveToComplex := by
  rw [injective_iff_map_eq_zero]; intro p hp
  let f : Polynomial ℚ :=
    Polynomial.C (p.c0 : ℚ) + Polynomial.C (p.c1 : ℚ) * Polynomial.X ^ 1 +
      Polynomial.C (p.c2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (p.c3 : ℚ) * Polynomial.X ^ 3
  have hdvd : minpoly ℚ (zeta 5) ∣ f :=
    minpoly.dvd ℚ (zeta 5) (by simpa [f, zetaFiveToComplex_apply] using hp)
  have hdeg_min : (minpoly ℚ (zeta 5)).natDegree = 4 := by
    rw [← isPrimitiveRoot_zeta_five.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by decide)), Polynomial.natDegree_cyclotomic]; decide
  have hdeg_f : f.natDegree ≤ 3 := Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_X_pow_le _ 1).trans (by decide)))
      ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by decide)))
    (Polynomial.natDegree_C_mul_X_pow_le _ 3)
  have hf_zero : f = 0 := by
    by_contra hf_ne; have := Polynomial.natDegree_le_of_dvd hdvd hf_ne; omega
  have hcoeff (k : ℕ) : (if k = 0 then (p.c0 : ℚ) else 0) + (if k = 1 then (p.c1 : ℚ) else 0) +
      (if k = 2 then (p.c2 : ℚ) else 0) + (if k = 3 then (p.c3 : ℚ) else 0) = 0 := by
    simpa only [f, Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow] using congrArg (fun g : Polynomial ℚ ↦ g.coeff k) hf_zero
  rw [zf_zero]; ext <;> exact Int.cast_injective (α := ℚ) (by
    first | simpa using hcoeff 0 | simpa using hcoeff 1
          | simpa using hcoeff 2 | simpa using hcoeff 3)

/-- Reduction homomorphism $\mathbb{Z}[\zeta_5] \to \mathbb{Z}/5\mathbb{Z}$ sending
$\zeta_5 \mapsto 1$. -/
@[expose] def zetaFiveToZMod5 : ZetaFiveRing →+* ZMod 5 where
  toFun p := ((p.c0 + p.c1 + p.c2 + p.c3 : ℤ) : ZMod 5)
  map_one' := by simp [zf_one]
  map_mul' p q := by
    have hEq : (p * q).c0 + (p * q).c1 + (p * q).c2 + (p * q).c3 =
        (p.c0 + p.c1 + p.c2 + p.c3) * (q.c0 + q.c1 + q.c2 + q.c3) -
          5 * (p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1) := by simp only [zf_mul]; ring
    rw [hEq]; push_cast; simp [show (5 : ZMod 5) = 0 by decide]
  map_zero' := by simp [zf_zero]
  map_add' p q := by simp only [zf_add]; push_cast; ring

theorem zetaFiveToZMod5_apply (p : ZetaFiveRing) :
    zetaFiveToZMod5 p = ((p.c0 + p.c1 + p.c2 + p.c3 : ℤ) : ZMod 5) := by rfl

@[simp, grind =] theorem zetaFiveToZMod5_z5 : zetaFiveToZMod5 z5 = 1 := by decide

/-- Functorial factorization $\mu_{\zeta_5}(w) = \mathrm{mapMatrix}(\mu_{z_5}(w))$ through
`ZetaFiveRing`. -/
theorem qMu_zeta_five_eq_map (w : List Bool) :
    qMu (zeta 5) w = zetaFiveToComplex.mapMatrix (qMu z5 w) := by
  rw [RingHom.mapMatrix_apply, map_qMu, zetaFiveToComplex_z5]

/-- Reducing $\mu_{z_5}(w)_{ij}$ via `zetaFiveToZMod5` yields $\mu(w)_{ij} \bmod 5$. -/
theorem zetaFiveToZMod5_qMu (w : List Bool) (i j : Fin 2) :
    zetaFiveToZMod5 (qMu z5 w i j) = (mu w i j : ZMod 5) := by
  rw [map_qMu_apply, zetaFiveToZMod5_z5, ← qMu_one_eq_mu]
  simpa using (map_qMu_apply (Int.castRingHom (ZMod 5)) (1 : ℤ) w i j).symm

/-- Entrywise determination modulo $5$: for all binary words $w, w'$ and matrix coordinates
$(i, j)$, equality $\mu_{\zeta_5}(w)_{ij} = \mu_{\zeta_5}(w')_{ij}$ implies
$\mu_1(w)_{ij} \equiv \mu_1(w')_{ij} \pmod 5$. -/
theorem mu_mod_five_eq_of_qMu_zeta_five_eq {w w' : List Bool} {i j : Fin 2}
    (h : qMu (zeta 5) w i j = qMu (zeta 5) w' i j) : mu w i j % 5 = mu w' i j % 5 := by
  have heq : qMu z5 w i j = qMu z5 w' i j :=
    zetaFiveToComplex_injective (by
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (qMu_zeta_five_eq_map w)
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (qMu_zeta_five_eq_map w')
      rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h1 h2
      exact h1.symm.trans (h.trans h2))
  exact (ZMod.intCast_eq_intCast_iff _ _ 5).mp
    (by rw [← zetaFiveToZMod5_qMu, ← zetaFiveToZMod5_qMu, heq])

/-! ### 3. Exact 120-Element Normal Form over $\mathbb{Z}[\zeta_5]$ -/

/-- Normalized generator $A_5 = \zeta_5^4 \mu_{\zeta_5}(\mathtt{0})$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def A5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨1, 1, 0, 0⟩, ⟨-1, -1, -1, -1⟩], ![⟨1, 0, 0, 0⟩, ⟨-1, -1, -1, -1⟩]]

/-- Normalized generator $B_5 = \zeta_5^3 \mu_{\zeta_5}(\mathtt{1})$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def B5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨1, 0, 0, -1⟩, ⟨-1, -1, -1, 0⟩], ![⟨0, -1, -1, -1⟩, ⟨0, 0, 0, 1⟩]]

/-- Order-5 element $S_5 = A_5^2$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def S5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨0, 1, 0, -1⟩, ⟨0, -1, -1, 0⟩], ![⟨0, 0, -1, -1⟩, ⟨-1, -1, -1, 0⟩]]

/-- Order-3 element $C_5 = B_5^2$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def C5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨0, 0, 0, -1⟩, ⟨-1, -1, -1, 0⟩], ![⟨0, -1, -1, -1⟩, ⟨-1, 0, 0, 1⟩]]

/-- First quaternion-subgroup generator $J_1 = A_5^3 B_5^2 A_5$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def J1_5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨-1, -1, -1, 0⟩, ⟨1, 1, 1, 1⟩], ![⟨-1, 0, 0, 1⟩, ⟨1, 1, 1, 0⟩]]

/-- Second quaternion-subgroup generator $J_2 = C_5 J_1 C_5^2$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def J2_5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩], ![⟨1, 1, 1, 1⟩, ⟨0, 0, 0, -1⟩]]

/-- Third quaternion-subgroup generator $J_3 = J_1 J_2$ over $\mathbb{Z}[\zeta_5]$. -/
@[expose] def J3_5 : Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  Matrix.of ![![⟨0, 1, 1, 1⟩, ⟨1, 0, 0, -1⟩], ![⟨0, 1, 1, 0⟩, ⟨0, -1, -1, -1⟩]]

/-- The 8 quaternion-subgroup matrices $\{\pm 1, \pm J_1, \pm J_2, \pm J_3\}$ in
$\mathrm{Mat}_2(\mathbb{Z}[\zeta_5])$. -/
@[expose] def matQ5 : Fin 8 → Matrix (Fin 2) (Fin 2) ZetaFiveRing
  | 0 => 1 | 1 => -1 | 2 => J1_5 | 3 => -J1_5
  | 4 => J2_5 | 5 => -J2_5 | 6 => J3_5 | 7 => -J3_5

/-- The 120-element normal form $Q \cdot C_5^s \cdot S_5^r$ in
$\mathrm{Mat}_2(\mathbb{Z}[\zeta_5])$ parametrizing `qMuNormalizedMonoid 5`. -/
@[expose] def norm5Elem (q : Fin 8) (s : Fin 3) (r : Fin 5) :
    Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  matQ5 q * C5 ^ s.val * S5 ^ r.val

theorem norm5Elem_def (q : Fin 8) (s : Fin 3) (r : Fin 5) :
    norm5Elem q s r = matQ5 q * C5 ^ s.val * S5 ^ r.val := by rfl

/-- Exact normalized word product over $\mathbb{Z}[\zeta_5]$, mapping `false` to `A5` and
`true` to `B5`. -/
@[expose] def qMuNorm5 : List Bool → Matrix (Fin 2) (Fin 2) ZetaFiveRing
  | [] => 1
  | b :: w => cond b B5 A5 * qMuNorm5 w

@[simp, grind =] theorem qMuNorm5_nil : qMuNorm5 [] = 1 := by rfl
@[simp, grind =] theorem qMuNorm5_cons (b : Bool) (w : List Bool) :
    qMuNorm5 (b :: w) = cond b B5 A5 * qMuNorm5 w := by rfl
@[grind =] theorem qMuNorm5_singleton_false : qMuNorm5 [false] = A5 := by simp
@[grind =] theorem qMuNorm5_singleton_true : qMuNorm5 [true] = B5 := by simp
@[simp, grind =] theorem qMuNorm5_append (u v : List Bool) :
    qMuNorm5 (u ++ v) = qMuNorm5 u * qMuNorm5 v := by
  induction u with | nil => simp | cons b u ih => simp [ih, Matrix.mul_assoc]

/-- Explicit formula `A5 = z5 ^ 4 • qMuGen z5 false` over `ZetaFiveRing`. -/
theorem A5_eq : A5 = (z5 ^ 4) • qMuGen z5 false := by
  rw [qMuGen_false, A5]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; decide)

/-- Explicit formula `B5 = z5 ^ 3 • qMuGen z5 true` over `ZetaFiveRing`. -/
theorem B5_eq : B5 = (z5 ^ 3) • qMuGen z5 true := by
  rw [qMuGen_true, B5]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; decide)

/-- The complex normalized word product `qMuNormalized 5 w` is the image of `qMuNorm5 w` under
`zetaFiveToComplex`. -/
theorem qMuNormalized_five_eq_map (w : List Bool) :
    qMuNormalized 5 w = zetaFiveToComplex.mapMatrix (qMuNorm5 w) := by
  have hmap (b : Bool) (n : ℕ) :
      zetaFiveToComplex.mapMatrix ((z5 ^ n) • qMuGen z5 b) =
        (zeta 5 ^ n) • qMuGen (zeta 5) b := Matrix.ext fun i j ↦ by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, map_pow, zetaFiveToComplex_z5]
    change _ * ((qMuGen z5 b).map zetaFiveToComplex i j) = _
    rw [map_qMuGen, zetaFiveToComplex_z5]
  induction w with
  | nil => rw [qMuNormalized_nil, qMuNorm5_nil, map_one]
  | cons b w ih =>
    rw [qMuNorm5_cons, map_mul, ← ih, show b :: w = [b] ++ w from rfl, qMuNormalized_append]
    cases b
    · rw [qMuNormalized_singleton_false, Bool.cond_false, A5_eq, hmap, ← zeta_five_inv]
    · rw [qMuNormalized_singleton_true, Bool.cond_true, B5_eq, hmap, ← zeta_five_inv_sq]

/-- Exact scalar factorization
$\mu_{z_5}(w) = z_5^{|w| + |w|_{\mathtt{1}}} \cdot \mathrm{qMuNorm5}(w)$
in $\mathrm{Mat}_2(\mathbb{Z}[\zeta_5])$. -/
theorem qMu_eq_z5_pow_smul_qMuNorm5 (w : List Bool) :
    qMu z5 w = (z5 ^ (w.length + countOne w)) • qMuNorm5 w := by
  have hA : qMuGen z5 false = z5 • A5 := by
    rw [A5_eq, smul_smul, ← pow_succ', z5_pow_five, one_smul]
  have hB : qMuGen z5 true = (z5 ^ 2) • B5 := by
    rw [B5_eq, smul_smul, ← pow_add, z5_pow_five, one_smul]
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [qMu_cons, qMuNorm5_cons, ih]
    cases b
    · rw [Bool.cond_false, hA, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ']
      congr 2; simp only [List.length_cons, countOne_cons, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [Bool.cond_true, hB, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      congr 2; simp only [List.length_cons, countOne_cons, ↓reduceIte]; omega

private lemma m2 {a b c d e f g h x y z w : ZetaFiveRing}
    (hp : (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h) = (x, y, z, w)) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![x, y], ![z, w]] := by
  simp only [Prod.mk.injEq] at hp; rcases hp with ⟨h00, h01, h10, h11⟩; rw [Matrix.mul_fin_two]
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
private lemma m2eq {a b c d e f g h p q r s t u v w : ZetaFiveRing}
    (hp : (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h) =
      (p * t + q * v, p * u + q * w, r * t + s * v, r * u + s * w)) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![p, q], ![r, s]] * Matrix.of ![![t, u], ![v, w]] := by
  simp only [Prod.mk.injEq] at hp; rcases hp with ⟨h00, h01, h10, h11⟩
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
private lemma one_mat2 :
    (1 : Matrix (Fin 2) (Fin 2) ZetaFiveRing) = Matrix.of ![![1, 0], ![0, 1]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
private lemma neg_mat2 (a b c d : ZetaFiveRing) :
    -(Matrix.of ![![a, b], ![c, d]]) = Matrix.of ![![-a, -b], ![-c, -d]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma S5_eq : S5 = A5 ^ 2 := by rw [sq, A5, S5]; exact (m2 (by decide)).symm
private lemma C5_eq : C5 = B5 ^ 2 := by rw [sq, B5, C5]; exact (m2 (by decide)).symm
private lemma S5_sq : S5 ^ 2 =
    Matrix.of ![![⟨1, 1, 1, 1⟩, ⟨-1, -1, -1, -1⟩], ![⟨1, 0, 0, 0⟩, ⟨-1, -1, 0, 0⟩]] := by
  rw [sq, S5]; exact m2 (by decide)
private lemma S5_cube : S5 ^ 3 = -A5 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, S5_sq, S5, A5, neg_mat2]; exact m2 (by decide)
private lemma S5_pow_four : S5 ^ 4 =
    Matrix.of ![![⟨-1, -1, -1, 0⟩, ⟨0, 1, 1, 0⟩], ![⟨0, 0, 1, 1⟩, ⟨0, 1, 0, -1⟩]] := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, S5_cube, A5, neg_mat2, S5]; exact m2 (by decide)
private lemma C5_sq : C5 ^ 2 =
    Matrix.of ![![⟨-1, 0, 0, 1⟩, ⟨1, 1, 1, 0⟩], ![⟨0, 1, 1, 1⟩, ⟨0, 0, 0, -1⟩]] := by
  rw [sq, C5]; exact m2 (by decide)
private lemma S5_pow_five : S5 ^ 5 = 1 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, S5_pow_four, S5, one_mat2]; exact m2 (by decide)
private lemma C5_pow_three : C5 ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, C5_sq, C5, one_mat2]; exact m2 (by decide)
private lemma A5_eq_neg_S5_cube : A5 = -(S5 ^ 3) := by rw [S5_cube, neg_neg]
private lemma A5_pow_five : A5 ^ 5 = -1 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_succ, pow_mul, ← S5_eq, S5_sq, A5, one_mat2, neg_mat2]
  exact m2 (by decide)
private lemma B5_pow_six : B5 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, ← C5_eq, C5_pow_three]
private lemma C5_mul_J1_val : C5 * J1_5 =
    Matrix.of ![![⟨1, 1, 1, 0⟩, ⟨0, -1, -1, -1⟩], ![⟨0, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩]] := by
  rw [C5, J1_5]; exact m2 (by decide)
private lemma J1_5_eq : J1_5 = A5 ^ 3 * B5 ^ 2 * A5 := by
  have h1 : A5 ^ 3 = -(S5 ^ 4) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, ← S5_eq, A5_eq_neg_S5_cube, Matrix.mul_neg,
      ← pow_succ']
  have h2 : -(S5 ^ 4) * C5 =
      Matrix.of ![![⟨-1, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩], ![⟨0, 0, 1, 1⟩, ⟨0, 1, 0, 0⟩]] := by
    rw [S5_pow_four, neg_mat2, C5]; exact m2 (by decide)
  rw [h1, ← C5_eq, h2, A5, J1_5]; exact (m2 (by decide)).symm
private lemma J2_5_eq : J2_5 = C5 * J1_5 * C5 ^ 2 := by
  rw [C5_mul_J1_val, C5_sq, J2_5]; exact (m2 (by decide)).symm
private lemma J3_5_eq : J3_5 = J1_5 * J2_5 := by rw [J1_5, J2_5, J3_5]; exact (m2 (by decide)).symm
private lemma J1_5_sq : J1_5 * J1_5 = -1 := by rw [J1_5, one_mat2, neg_mat2]; exact m2 (by decide)
private lemma J2_5_sq : J2_5 * J2_5 = -1 := by rw [J2_5, one_mat2, neg_mat2]; exact m2 (by decide)
private lemma J2_5_mul_J1_5 : J2_5 * J1_5 = -J3_5 := by
  rw [J2_5, J1_5, J3_5, neg_mat2]; exact m2 (by decide)
private lemma J2_5_mul_J3_5 : J2_5 * J3_5 = J1_5 := by
  rw [J3_5_eq, ← Matrix.mul_assoc, J2_5_mul_J1_5, J3_5_eq, Matrix.neg_mul, Matrix.mul_assoc,
    J2_5_sq, Matrix.mul_neg, mul_one, neg_neg]
private lemma J3_5_mul_J2_5 : J3_5 * J2_5 = -J1_5 := by
  rw [J3_5_eq, Matrix.mul_assoc, J2_5_sq, Matrix.mul_neg, mul_one]
private lemma J1_5_mul_J3_5 : J1_5 * J3_5 = -J2_5 := by
  rw [J3_5_eq, ← Matrix.mul_assoc, J1_5_sq, Matrix.neg_mul, one_mul]
private lemma J3_5_mul_J1_5 : J3_5 * J1_5 = J2_5 := by
  simpa using congrArg Neg.neg (show -J3_5 * J1_5 = -J2_5 by
    rw [← J2_5_mul_J1_5, Matrix.mul_assoc, J1_5_sq, Matrix.mul_neg, mul_one])
private lemma J3_5_sq : J3_5 * J3_5 = -1 := by
  rw [J3_5_eq, Matrix.mul_assoc, ← J3_5_eq, J2_5_mul_J3_5, J1_5_sq]
private lemma C5_mul_J1_5 : C5 * J1_5 = J2_5 * C5 := by rw [C5, J1_5, J2_5]; exact m2eq (by decide)
private lemma C5_mul_J2_5 : C5 * J2_5 = J3_5 * C5 := by rw [C5, J2_5, J3_5]; exact m2eq (by decide)
private lemma C5_mul_J3_5 : C5 * J3_5 = J1_5 * C5 := by
  rw [J3_5_eq, ← Matrix.mul_assoc, C5_mul_J1_5, Matrix.mul_assoc, C5_mul_J2_5, ← Matrix.mul_assoc,
    J2_5_mul_J3_5]

private lemma det_qMuNorm5 (w : List Bool) : (qMuNorm5 w).det = 1 := by
  have hdet {a b c d : ZetaFiveRing} (h : a * d - b * c = 1) :
      (Matrix.of ![![a, b], ![c, d]]).det = 1 := by simpa [Matrix.det_fin_two] using h
  have hA : A5.det = 1 := hdet (by decide)
  have hB : B5.det = 1 := hdet (by decide)
  induction w with
  | nil => simp
  | cons b w ih => rw [qMuNorm5_cons, Matrix.det_mul, ih, mul_one]; cases b <;> simp [hA, hB]

private lemma S5_pow_mod (n : ℕ) : S5 ^ n = S5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5]; rw [pow_add, pow_mul, S5_pow_five, one_pow, one_mul]
private lemma C5_pow_mod (n : ℕ) : C5 ^ n = C5 ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]; rw [pow_add, pow_mul, C5_pow_three, one_pow, one_mul]

private def qMul : Fin 8 → Fin 8 → Fin 8
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 3 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 3 | 6, 5 => 2 | 6, 6 => 1 | 6, 7 => 0
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 2 | 7, 5 => 3 | 7, 6 => 0 | 7, 7 => 1
private def qInv : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
private def qConj : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 2 | 7 => 3

private lemma matQ5_mul (q₁ q₂ : Fin 8) : matQ5 q₁ * matQ5 q₂ = matQ5 (qMul q₁ q₂) := by
  fin_cases q₁ <;> fin_cases q₂ <;>
    simp [matQ5, qMul, J1_5_sq, J2_5_sq, J3_5_sq, ← J3_5_eq, J2_5_mul_J1_5, J2_5_mul_J3_5,
      J3_5_mul_J2_5, J1_5_mul_J3_5, J3_5_mul_J1_5]
private lemma matQ5_inv_mul (q : Fin 8) : matQ5 (qInv q) * matQ5 q = 1 := by
  fin_cases q <;> simp [matQ5, qInv, J1_5_sq, J2_5_sq, J3_5_sq]
private lemma matQ5_pow_four (q : Fin 8) : matQ5 q ^ 4 = 1 := by
  have hsq : matQ5 q ^ 2 = 1 ∨ matQ5 q ^ 2 = -1 := by
    rw [sq]; fin_cases q <;> simp [matQ5, J1_5_sq, J2_5_sq, J3_5_sq]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; rcases hsq with h | h <;> rw [h] <;> simp
private lemma C5_pow_mul_matQ5 (n : ℕ) (q : Fin 8) :
    C5 ^ n * matQ5 q = matQ5 (qConj^[n] q) * C5 ^ n := by
  have h1 : ∀ q : Fin 8, C5 * matQ5 q = matQ5 (qConj q) * C5 := fun q ↦ by
    fin_cases q <;> simp [matQ5, qConj, C5_mul_J1_5, C5_mul_J2_5, C5_mul_J3_5]
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ,
      Function.iterate_succ_apply]
private lemma H5_mul_eq (q₁ q₂ : Fin 8) (s₁ s₂ : Fin 3) :
    (matQ5 q₁ * C5 ^ s₁.val) * (matQ5 q₂ * C5 ^ s₂.val) =
      matQ5 (qMul q₁ (qConj^[s₁.val] q₂)) * C5 ^ ((s₁.val + s₂.val) % 3) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C5 ^ s₁.val), C5_pow_mul_matQ5, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, matQ5_mul, Matrix.mul_assoc, ← pow_add, C5_pow_mod]

private lemma S5_pow_mul_B5 (r : Fin 5) :
    ∃ (q : Fin 8) (s : Fin 3) (r' : Fin 5), S5 ^ r.val * B5 = norm5Elem q s r' := by
  fin_cases r
  · refine ⟨1, 2, 0, ?_⟩; change S5 ^ 0 * B5 = (-1) * C5 ^ 2 * S5 ^ 0
    rw [pow_zero, one_mul, mul_one, C5_sq, Matrix.neg_mul, one_mul, ← one_mul B5, one_mat2, B5,
      neg_mat2]; exact m2 (by decide)
  · refine ⟨4, 1, 1, ?_⟩; change S5 ^ 1 * B5 = J2_5 * C5 ^ 1 * S5 ^ 1
    rw [pow_one, pow_one, ← C5_mul_J1_5, C5_mul_J1_val, S5, B5]; exact m2eq (by decide)
  · refine ⟨2, 0, 4, ?_⟩; change S5 ^ 2 * B5 = J1_5 * C5 ^ 0 * S5 ^ 4
    rw [pow_zero, mul_one, S5_sq, S5_pow_four, B5, J1_5]; exact m2eq (by decide)
  · refine ⟨0, 1, 2, ?_⟩; change S5 ^ 3 * B5 = 1 * C5 ^ 1 * S5 ^ 2
    rw [one_mul, pow_one, S5_cube, A5, neg_mat2, S5_sq, B5, C5]; exact m2eq (by decide)
  · refine ⟨2, 2, 3, ?_⟩; change S5 ^ 4 * B5 = J1_5 * C5 ^ 2 * S5 ^ 3
    have hJC : J1_5 * C5 ^ 2 =
        Matrix.of ![![⟨0, 1, 1, 0⟩, ⟨0, -1, -1, -1⟩], ![⟨0, 0, 0, -1⟩, ⟨-1, -1, -1, 0⟩]] := by
      rw [J1_5, C5_sq]; exact m2 (by decide)
    rw [hJC, S5_pow_four, S5_cube, A5, neg_mat2, B5]; exact m2eq (by decide)

/-- Every normalized word product `qMuNorm5 w` lies in the 120-element normal form
`norm5Elem q s r`. -/
theorem exists_norm5Elem_eq_qMuNorm5 (w : List Bool) :
    ∃ (q : Fin 8) (s : Fin 3) (r : Fin 5), qMuNorm5 w = norm5Elem q s r := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, 0, 0, by simp [norm5Elem_def, matQ5]⟩
  | append_singleton u b ih =>
    obtain ⟨q, s, r, hu⟩ := ih; rw [qMuNorm5_append, hu]
    cases b
    · refine ⟨qMul q 1, s, ⟨(r.val + 3) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [qMuNorm5_singleton_false, norm5Elem_def, norm5Elem_def, A5_eq_neg_S5_cube,
        Matrix.mul_neg, Matrix.mul_assoc, ← pow_add, S5_pow_mod, ← matQ5_mul]
      change _ = (matQ5 q * (-1)) * C5 ^ s.val * S5 ^ ((r.val + 3) % 5); simp [Matrix.mul_assoc]
    · obtain ⟨q₁, s₁, r₁, hB⟩ := S5_pow_mul_B5 r
      refine ⟨qMul q (qConj^[s.val] q₁), ⟨(s.val + s₁.val) % 3, Nat.mod_lt _ (by decide)⟩, r₁, ?_⟩
      rw [qMuNorm5_singleton_true, norm5Elem_def, Matrix.mul_assoc, hB, norm5Elem_def,
        norm5Elem_def, ← Matrix.mul_assoc (matQ5 q * C5 ^ s.val), H5_mul_eq]

private lemma qMuNorm5_replicate (b : Bool) (n : ℕ) :
    qMuNorm5 (List.replicate n b) = cond b B5 A5 ^ n := by
  induction n with | zero => simp | succ n ih =>
    cases b <;> simp [List.replicate_succ, ih, pow_succ']

/-- Every normal-form matrix `norm5Elem q s r` is realized by an explicit binary word
`w : List Bool` under `qMuNorm5`. -/
theorem exists_word_qMuNorm5_eq_norm5Elem (q : Fin 8) (s : Fin 3) (r : Fin 5) :
    ∃ w : List Bool, qMuNorm5 w = norm5Elem q s r := by
  have hmul : ∀ {X Y}, (∃ u, qMuNorm5 u = X) → (∃ v, qMuNorm5 v = Y) → ∃ w, qMuNorm5 w = X * Y :=
    fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u ++ v, by rw [qMuNorm5_append, hu, hv]⟩
  have hpow : ∀ {X}, (∃ u, qMuNorm5 u = X) → ∀ n : ℕ, ∃ w, qMuNorm5 w = X ^ n := fun hX n ↦ by
    induction n with | zero => exact ⟨[], by simp⟩ | succ n ih => rw [pow_succ]; exact hmul ih hX
  have hA : ∃ w, qMuNorm5 w = A5 := ⟨[false], by simp⟩
  have hB : ∃ w, qMuNorm5 w = B5 := ⟨[true], by simp⟩
  have hn1 : ∃ w, qMuNorm5 w = -1 :=
    ⟨List.replicate 5 false, by rw [qMuNorm5_replicate, Bool.cond_false, A5_pow_five]⟩
  have hS : ∃ w, qMuNorm5 w = S5 := S5_eq ▸ hpow hA 2
  have hC : ∃ w, qMuNorm5 w = C5 := C5_eq ▸ hpow hB 2
  have hJ1 : ∃ w, qMuNorm5 w = J1_5 := J1_5_eq ▸ hmul (hmul (hpow hA 3) (hpow hB 2)) hA
  have hJ2 : ∃ w, qMuNorm5 w = J2_5 := J2_5_eq ▸ hmul (hmul hC hJ1) (hpow hC 2)
  have hJ3 : ∃ w, qMuNorm5 w = J3_5 := J3_5_eq ▸ hmul hJ1 hJ2
  have hneg : ∀ {X}, (∃ w, qMuNorm5 w = X) → ∃ w, qMuNorm5 w = -X := fun hX ↦ by
    simpa using hmul hn1 hX
  have hQ : ∃ w, qMuNorm5 w = matQ5 q := match q with
    | 0 => ⟨[], by simp [matQ5]⟩ | 1 => hn1 | 2 => hJ1 | 3 => hneg hJ1
    | 4 => hJ2 | 5 => hneg hJ2 | 6 => hJ3 | 7 => hneg hJ3
  rw [norm5Elem_def]; exact hmul (hmul hQ (hpow hC s.val)) (hpow hS r.val)

/-- Every matrix $\mu_{z_5}(w)$ equals $z_5^k \cdot \mathrm{norm5Elem}\;q\;s\;r$ for some
$(k, q, s, r)$. -/
theorem exists_norm5_of_qMu_z5 (w : List Bool) :
    ∃ (k : Fin 5) (q : Fin 8) (s : Fin 3) (r : Fin 5),
      qMu z5 w = (z5 ^ k.val) • norm5Elem q s r := by
  obtain ⟨q, s, r, hq⟩ := exists_norm5Elem_eq_qMuNorm5 w
  exact ⟨⟨(w.length + countOne w) % 5, Nat.mod_lt _ (by decide)⟩, q, s, r, by
    rw [qMu_eq_z5_pow_smul_qMuNorm5, z5_pow_mod, hq]⟩

/-- Every scaled normal-form matrix $z_5^k \cdot \mathrm{norm5Elem}\;q\;s\;r$ is attained as
$\mu_{z_5}(w)$ for an explicit binary word $w$. -/
theorem exists_word_qMu_z5_eq (k : Fin 5) (q : Fin 8) (s : Fin 3) (r : Fin 5) :
    ∃ w : List Bool, qMu z5 w = (z5 ^ k.val) • norm5Elem q s r := by
  obtain ⟨u, hu⟩ := exists_word_qMuNorm5_eq_norm5Elem q s r
  let m : ℕ := 3 * (5 + k.val - (u.length + countOne u) % 5)
  refine ⟨u ++ List.replicate (6 * m) true, ?_⟩
  have hnorm : qMuNorm5 (u ++ List.replicate (6 * m) true) = norm5Elem q s r := by
    rw [qMuNorm5_append, hu, qMuNorm5_replicate, Bool.cond_true, pow_mul, B5_pow_six, one_pow,
      mul_one]
  have hcnt : countOne (List.replicate (6 * m) true) = 6 * m := by
    rw [countOne_eq_count_true, List.count_replicate]; simp
  have hmod : ((u ++ List.replicate (6 * m) true).length +
      countOne (u ++ List.replicate (6 * m) true)) % 5 = k.val := by
    rw [List.length_append, List.length_replicate, countOne_append, hcnt]
    have hk := k.isLt; have hu5 := Nat.mod_lt (u.length + countOne u) (by decide : 0 < 5); omega
  rw [qMu_eq_z5_pow_smul_qMuNorm5, z5_pow_mod, hmod, hnorm]

/-! ### 4. Isomorphism with $\mathrm{SL}_2(\mathbb{F}_5)$ and Finite-Group Theorem -/

private def norm5ToSL5 (p : Fin 8 × Fin 3 × Fin 5) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨zetaFiveToZMod5.mapMatrix (norm5Elem p.1 p.2.1 p.2.2), by
    obtain ⟨w, hw⟩ := exists_word_qMuNorm5_eq_norm5Elem p.1 p.2.1 p.2.2
    rw [← RingHom.map_det, ← hw, det_qMuNorm5, map_one]⟩

private lemma H5_pow_twelve (q : Fin 8) (s : Fin 3) : (matQ5 q * C5 ^ s.val) ^ 12 = 1 := by
  have h2 : (matQ5 q * C5 ^ s.val) ^ 2 =
      matQ5 (qMul q (qConj^[s.val] q)) * C5 ^ ((s.val + s.val) % 3) := by rw [sq, H5_mul_eq]
  have h3 : (matQ5 q * C5 ^ s.val) ^ 3 =
      matQ5 (qMul (qMul q (qConj^[s.val] q)) (qConj^[((s.val + s.val) % 3)] q)) := by
    let s2 : Fin 3 := ⟨(s.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hm := H5_mul_eq (qMul q (qConj^[s.val] q)) q s2 s
    have hmod : ((s.val + s.val) % 3 + s.val) % 3 = 0 := by omega
    rw [pow_succ, h2]; simpa [s2, hmod] using hm
  rw [show (12 : ℕ) = 3 * 4 by rfl, pow_mul, h3, matQ5_pow_four]
private lemma H5_pow_exists (q : Fin 8) (s : Fin 3) (n : ℕ) :
    ∃ (q' : Fin 8) (s' : Fin 3), (matQ5 q * C5 ^ s.val) ^ n = matQ5 q' * C5 ^ s'.val := by
  induction n with
  | zero => exact ⟨0, 0, by simp [matQ5]⟩
  | succ n ih =>
    obtain ⟨q₁, s₁, h1⟩ := ih
    exact ⟨qMul q₁ (qConj^[s₁.val] q), ⟨(s₁.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩, by
      rw [pow_succ, h1, H5_mul_eq]⟩
private lemma z5ne {M : Matrix (Fin 2) (Fin 2) ZetaFiveRing} {a b c d : ZetaFiveRing}
    (hM : M = Matrix.of ![![a, b], ![c, d]])
    (h : zetaFiveToZMod5 a ≠ 1 ∨ zetaFiveToZMod5 b ≠ 0) :
    zetaFiveToZMod5.mapMatrix M ≠ 1 := by
  rw [hM]; intro heq; rcases h with h0 | h1
  · exact h0 (by simpa using congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ N 0 0) heq)
  · exact h1 (by simpa using congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ N 0 1) heq)
private lemma zmod5_S5_pow_eq_one (d : Fin 5) (h : zetaFiveToZMod5.mapMatrix (S5 ^ d.val) = 1) :
    d = 0 := by
  fin_cases d
  · rfl
  · exact absurd h (z5ne (by rw [pow_one, S5]) (Or.inl (by decide)))
  · exact absurd h (z5ne S5_sq (Or.inl (by decide)))
  · exact absurd h (z5ne (by rw [S5_cube, A5, neg_mat2]) (Or.inl (by decide)))
  · exact absurd h (z5ne S5_pow_four (Or.inl (by decide)))
private lemma zmod5_C5_pow_eq_one (t : Fin 3) (h : zetaFiveToZMod5.mapMatrix (C5 ^ t.val) = 1) :
    t = 0 := by
  fin_cases t
  · rfl
  · exact absurd h (z5ne (by rw [pow_one, C5]) (Or.inl (by decide)))
  · exact absurd h (z5ne C5_sq (Or.inl (by decide)))
private lemma zmod5_matQ5_eq_one (q : Fin 8) (h : zetaFiveToZMod5.mapMatrix (matQ5 q) = 1) :
    q = 0 := by
  fin_cases q
  · rfl
  · exact absurd h (z5ne (by change -1 = _; rw [one_mat2, neg_mat2]) (Or.inl (by decide)))
  · exact absurd h (z5ne (by change J1_5 = _; rw [J1_5]) (Or.inl (by decide)))
  · exact absurd h (z5ne (by change -J1_5 = _; rw [J1_5, neg_mat2]) (Or.inl (by decide)))
  · exact absurd h (z5ne (by change J2_5 = _; rw [J2_5]) (Or.inr (by decide)))
  · exact absurd h (z5ne (by change -J2_5 = _; rw [J2_5, neg_mat2]) (Or.inl (by decide)))
  · exact absurd h (z5ne (by change J3_5 = _; rw [J3_5]) (Or.inl (by decide)))
  · exact absurd h (z5ne (by change -J3_5 = _; rw [J3_5, neg_mat2]) (Or.inl (by decide)))

private lemma norm5ToSL5_injective : Function.Injective norm5ToSL5 := by
  rintro ⟨q₁, s₁, r₁⟩ ⟨q₂, s₂, r₂⟩ hSL
  let f : Matrix (Fin 2) (Fin 2) ZetaFiveRing →+* Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    zetaFiveToZMod5.mapMatrix
  let H₁ := matQ5 q₁ * C5 ^ s₁.val
  let H₂ := matQ5 q₂ * C5 ^ s₂.val
  have heq : f (H₁ * S5 ^ r₁.val) = f (H₂ * S5 ^ r₂.val) := congrArg Subtype.val hSL
  obtain ⟨qa, sa, ha⟩ := H5_pow_exists q₂ s₂ 11
  let d : Fin 5 := ⟨(r₂.val + (5 - r₁.val)) % 5, Nat.mod_lt _ (by decide)⟩
  let q₃ : Fin 8 := qMul qa (qConj^[sa.val] q₁)
  let s₃ : Fin 3 := ⟨(sa.val + s₁.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hSd : f (S5 ^ d.val) = f (matQ5 q₃ * C5 ^ s₃.val) := by
    have h := congrArg (fun M ↦ f (H₂ ^ 11) * M * f (S5 ^ (5 - r₁.val))) heq.symm
    simp only [← map_mul, Matrix.mul_assoc] at h
    rwa [← Matrix.mul_assoc (H₂ ^ 11), ← pow_succ, H5_pow_twelve, one_mul, ← pow_add, S5_pow_mod,
      ← Matrix.mul_assoc (H₂ ^ 11), ha, H5_mul_eq, ← pow_add,
      show r₁.val + (5 - r₁.val) = 5 by omega, S5_pow_five, mul_one] at h
  have hd1 : f (S5 ^ d.val) = 1 := by
    have h12 : f (S5 ^ d.val) ^ 12 = 1 := by rw [hSd, ← map_pow, H5_pow_twelve, map_one]
    have h25 : f (S5 ^ d.val) ^ 25 = 1 := by
      rw [← map_pow, ← pow_mul, show d.val * 25 = 5 * (5 * d.val) by ring, pow_mul, S5_pow_five,
        one_pow, map_one]
    conv_lhs => rw [← one_mul (f (S5 ^ d.val)), ← one_pow 2, ← h12, ← pow_mul, ← pow_succ]
    exact h25
  have hr_eq : r₁ = r₂ := Fin.ext (by
    have h0 := congrArg Fin.val (zmod5_S5_pow_eq_one d hd1)
    simp only [d, Fin.val_zero] at h0; omega)
  subst hr_eq
  have hH : f H₁ = f H₂ := by
    have h := congrArg (· * f (S5 ^ (5 - r₁.val))) heq
    simp only [← map_mul, Matrix.mul_assoc, ← pow_add,
      show r₁.val + (5 - r₁.val) = 5 by omega, S5_pow_five, mul_one] at h
    exact h
  let t : Fin 3 := ⟨(s₂.val + (3 - s₁.val)) % 3, Nat.mod_lt _ (by decide)⟩
  have hCt : f (C5 ^ t.val) = f (matQ5 (qMul (qInv q₂) q₁)) := by
    have h := congrArg (fun M ↦ f (matQ5 (qInv q₂)) * M * f (C5 ^ (3 - s₁.val))) hH.symm
    simp only [H₁, H₂, ← map_mul, Matrix.mul_assoc] at h
    rwa [← Matrix.mul_assoc (matQ5 (qInv q₂)), matQ5_inv_mul, one_mul, ← pow_add, C5_pow_mod,
      ← Matrix.mul_assoc (matQ5 (qInv q₂)), matQ5_mul, ← pow_add,
      show s₁.val + (3 - s₁.val) = 3 by omega, C5_pow_three, mul_one] at h
  have ht1 : f (C5 ^ t.val) = 1 := by
    have h4 : f (C5 ^ t.val) ^ 4 = 1 := by rw [hCt, ← map_pow, matQ5_pow_four, map_one]
    have h3 : f (C5 ^ t.val) ^ 3 = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, C5_pow_three, one_pow, map_one]
    conv_lhs => rw [← one_mul (f (C5 ^ t.val)), ← h3, ← pow_succ]
    exact h4
  have hs_eq : s₁ = s₂ := Fin.ext (by
    have h0 := congrArg Fin.val (zmod5_C5_pow_eq_one t ht1)
    simp only [t, Fin.val_zero] at h0; omega)
  have hq0 : qMul (qInv q₂) q₁ = 0 := zmod5_matQ5_eq_one _ (by rw [← hCt, ht1])
  have hq_eq : q₁ = q₂ := (by decide : ∀ a b : Fin 8, qMul (qInv b) a = 0 → a = b) q₁ q₂ hq0
  subst hs_eq hq_eq; rfl
private lemma card_sl2_zmod5_le :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ≤ 120 := by
  have hcancel : ∀ a x y : ZMod 5, a ≠ 0 → a * x = a * y → x = y := by decide
  have h01 : ∀ M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5), M.1 0 0 = 0 → M.1 0 1 ≠ 0 := by
    intro M ha hb; have hd := M.2; rw [Matrix.det_fin_two, ha, hb] at hd
    exact absurd (by simpa using hd : (0 : ZMod 5) = 1) (by decide)
  let enc : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) →
      ({x : ZMod 5 // x ≠ 0} × ZMod 5) ⊕ ({x : ZMod 5 // x ≠ 0} × ZMod 5 × ZMod 5) := fun M ↦
    if ha : M.1 0 0 = 0 then Sum.inl (⟨M.1 0 1, h01 M ha⟩, M.1 1 1)
    else Sum.inr (⟨M.1 0 0, ha⟩, M.1 0 1, M.1 1 0)
  have henc : Function.Injective enc := fun M₁ M₂ h ↦ by
    have h1 := M₁.2; have h2 := M₂.2; rw [Matrix.det_fin_two] at h1 h2; dsimp only [enc] at h
    by_cases ha₁ : M₁.1 0 0 = 0 <;> by_cases ha₂ : M₂.1 0 0 = 0 <;>
      simp only [ha₁, ha₂, ↓reduceDIte] at h
    · obtain ⟨hb', hd⟩ := Prod.mk.inj (Sum.inl.inj h)
      have hb : M₁.1 0 1 = M₂.1 0 1 := congrArg Subtype.val hb'
      have hc : M₁.1 1 0 = M₂.1 1 0 := hcancel (M₁.1 0 1) _ _ (h01 M₁ ha₁) (by
        rw [ha₁, hb] at h1; rw [ha₂] at h2; rw [hb]; linear_combination -(h1 - h2))
      exact Subtype.ext (Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [ha₁, ha₂, hb, hc, hd])
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · obtain ⟨ha', hbc⟩ := Prod.mk.inj (Sum.inr.inj h); obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
      have ha : M₁.1 0 0 = M₂.1 0 0 := congrArg Subtype.val ha'
      have hd : M₁.1 1 1 = M₂.1 1 1 := hcancel (M₁.1 0 0) _ _ ha₁ (by
        rw [ha, hb, hc] at h1; rw [ha]; linear_combination h1 - h2)
      exact Subtype.ext (Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd])
  refine (Nat.card_le_card_of_injective enc henc).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, show Fintype.card {x : ZMod 5 // x ≠ 0} = 4 by decide, ZMod.card]
private lemma norm5ToSL5_bijective : Function.Bijective norm5ToSL5 := by
  have : Fintype (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) := Fintype.ofFinite _
  have hcard_sl : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
    rw [← Nat.card_eq_fintype_card]; refine le_antisymm card_sl2_zmod5_le ?_
    simpa [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective norm5ToSL5 norm5ToSL5_injective
  exact (Fintype.bijective_iff_injective_and_card norm5ToSL5).mpr
    ⟨norm5ToSL5_injective, by simp [hcard_sl]⟩
private noncomputable def liftZetaFive (M : qMuNormalizedMonoid 5) :
    Matrix (Fin 2) (Fin 2) ZetaFiveRing :=
  qMuNorm5 (Classical.choose ((mem_qMuNormalizedMonoid_iff_exists_word 5 M.1).mp M.2))
private lemma zetaFiveToComplex_liftZetaFive (M : qMuNormalizedMonoid 5) :
    zetaFiveToComplex.mapMatrix (liftZetaFive M) = M.1 := by
  rw [liftZetaFive, ← qMuNormalized_five_eq_map]
  exact Classical.choose_spec ((mem_qMuNormalizedMonoid_iff_exists_word 5 M.1).mp M.2)
private lemma zetaFiveToComplex_mapMatrix_injective :
    Function.Injective (zetaFiveToComplex.mapMatrix :
      Matrix (Fin 2) (Fin 2) ZetaFiveRing → Matrix (Fin 2) (Fin 2) ℂ) := fun _ _ h ↦
  Matrix.ext fun i j ↦ zetaFiveToComplex_injective (congrArg (fun M ↦ M i j) h)
private noncomputable def qMuNormalizedMonoidFiveHom :
    qMuNormalizedMonoid 5 →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) where
  toFun M := ⟨zetaFiveToZMod5.mapMatrix (liftZetaFive M), by
    rw [← RingHom.map_det, liftZetaFive, det_qMuNorm5, map_one]⟩
  map_one' := Subtype.ext (by
    have h1 : liftZetaFive 1 = 1 :=
      zetaFiveToComplex_mapMatrix_injective (by rw [zetaFiveToComplex_liftZetaFive, map_one]; rfl)
    change zetaFiveToZMod5.mapMatrix (liftZetaFive 1) = 1; rw [h1, map_one])
  map_mul' M₁ M₂ := Subtype.ext (by
    have hm : liftZetaFive (M₁ * M₂) = liftZetaFive M₁ * liftZetaFive M₂ :=
      zetaFiveToComplex_mapMatrix_injective (by
        rw [zetaFiveToComplex_liftZetaFive, map_mul, zetaFiveToComplex_liftZetaFive,
          zetaFiveToComplex_liftZetaFive]; rfl)
    change zetaFiveToZMod5.mapMatrix (liftZetaFive (M₁ * M₂)) =
      zetaFiveToZMod5.mapMatrix (liftZetaFive M₁) * zetaFiveToZMod5.mapMatrix (liftZetaFive M₂)
    rw [hm, map_mul])

/-- The normalized submonoid at $k = 5$ is isomorphic as a monoid to
$\mathrm{SL}_2(\mathbb{F}_5)$. -/
noncomputable def qMuNormalizedMonoid_five_equiv :
    qMuNormalizedMonoid 5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  MulEquiv.ofBijective qMuNormalizedMonoidFiveHom ⟨fun M₁ M₂ h ↦ by
    obtain ⟨q₁, s₁, r₁, h₁⟩ := exists_norm5Elem_eq_qMuNorm5
      (Classical.choose ((mem_qMuNormalizedMonoid_iff_exists_word 5 M₁.1).mp M₁.2))
    obtain ⟨q₂, s₂, r₂, h₂⟩ := exists_norm5Elem_eq_qMuNorm5
      (Classical.choose ((mem_qMuNormalizedMonoid_iff_exists_word 5 M₂.1).mp M₂.2))
    have hSL : norm5ToSL5 (q₁, s₁, r₁) = norm5ToSL5 (q₂, s₂, r₂) := Subtype.ext (by
      have hv : zetaFiveToZMod5.mapMatrix (liftZetaFive M₁) =
          zetaFiveToZMod5.mapMatrix (liftZetaFive M₂) := congrArg Subtype.val h
      change zetaFiveToZMod5.mapMatrix (norm5Elem q₁ s₁ r₁) =
        zetaFiveToZMod5.mapMatrix (norm5Elem q₂ s₂ r₂)
      rwa [← h₁, ← h₂])
    have hlift : liftZetaFive M₁ = liftZetaFive M₂ := by
      change qMuNorm5 _ = qMuNorm5 _; rw [h₁, h₂]; cases norm5ToSL5_injective hSL; rfl
    exact Subtype.ext (by
      rw [← zetaFiveToComplex_liftZetaFive M₁, ← zetaFiveToComplex_liftZetaFive M₂, hlift]),
    fun G ↦ by
    obtain ⟨⟨q, s, r⟩, hG⟩ := norm5ToSL5_bijective.2 G
    obtain ⟨w, hw⟩ := exists_word_qMuNorm5_eq_norm5Elem q s r
    refine ⟨⟨qMuNormalized 5 w, qMuNormalized_mem_qMuNormalizedMonoid 5 w⟩, Subtype.ext ?_⟩
    have hl : liftZetaFive ⟨qMuNormalized 5 w, qMuNormalized_mem_qMuNormalizedMonoid 5 w⟩ =
        qMuNorm5 w := zetaFiveToComplex_mapMatrix_injective (by
      rw [zetaFiveToComplex_liftZetaFive]; exact qMuNormalized_five_eq_map w)
    change zetaFiveToZMod5.mapMatrix (liftZetaFive _) = G.1
    rw [hl, hw]; exact congrArg Subtype.val hG⟩

/-- For $k = 5$, both `qMuNormalizedMonoid 5` and `qMuMonoid 5` are finite groups. -/
theorem isFiniteGroupSubmonoid_qMuMonoid_five :
    IsFiniteGroupSubmonoid (qMuNormalizedMonoid 5) ∧ IsFiniteGroupSubmonoid (qMuMonoid 5) :=
  isFiniteGroupSubmonoid_qMuMonoid_of_norm_equiv (by decide) qMuNormalizedMonoid_five_equiv

end Papers.arxiv_2212_09852
