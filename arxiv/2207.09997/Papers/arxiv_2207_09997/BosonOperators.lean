module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate r-stirling numbers via boson operators", arXiv:2207.09997,
   https://arxiv.org/abs/2207.09997, DOI: https://doi.org/10.1134/S1061920822040094. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.Polynomial.Roots

/-!
# Boson Operators, Fock Space, and Formal Differential Realizations

Operator-algebraic, Fock-space, universal Weyl-algebra, and formal power-series differential
infrastructure for normal-ordering identities of degenerate falling factorials of the bosonic
number operator under standard Lean axioms.

## Main declarations

- `algDegDescFactorial`, `algDegDescFactorial_succ`, `algDegDescFactorial_succ_left`,
  `AlgHom.map_algDegDescFactorial`, `algDegDescFactorial_add_algebraMap`: operator degenerate
  falling factorials $(T)_{n, \lambda} = \prod_{j=0}^{n-1} (T - j\lambda)$ in arbitrary associative
  $R$-algebras, naturality under algebra homomorphisms, and scalar-shift Chu--Vandermonde expansion.
- `boson_annihilate_mul_number`, `boson_number_mul_create`,
  `create_pow_mul_algDegDescFactorial_number_add`, `number_mul_algDegDescFactorial_sub_one`,
  `number_mul_algDegDescFactorial_add_sub_one`,
  `aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow`,
  `number_pow_eq_sum_stirlingSecond`,
  `algDegDescFactorial_number_eq_sum_degenerateStirlingSecond`: general bosonic intertwining
  identities and normal-ordering expansions for any pair $a, a^+ \in B$ satisfying
  $a a^+ - a^+ a = 1$.
- `FockSpace`, `ket`, `bosonCreate`, `bosonAnnihilate`, `bosonNumber`,
  `bosonNumber_eq_create_mul_annihilate`, `bosonAnnihilate_mul_bosonCreate_sub`,
  `aeval_bosonNumber_ket`, `aeval_bosonNumber_injective`,
  `eq_of_sum_smul_create_pow_mul_annihilate_pow_eq`,
  `eq_of_sum_smul_algDegDescFactorial_bosonNumber_add_eq`: concrete bosonic Fock-space realization
  on $\bigoplus_{k \ge 0} \mathbb{C} |k\rangle$, number-basis eigenvalues, and normal-ordering
  coefficient uniqueness, paired with universal `WeylAlgebra R Unit` generators `weylCreate`,
  `weylAnnihilate`, and `weylNumber`.
- `psMulX`, `psDeriv`, `psEuler`, `psDeriv_mul_psMulX_sub`, `coeff_aeval_psEuler`,
  `coeff_X_pow_mul_psDeriv_pow`, `coeff_psDeriv_pow`,
  `psMulX_pow_mul_algDegDescFactorial_psEuler_add`: formal power-series differential realization
  $x, D = \frac{d}{dx}, xD \in \mathrm{End}_R(R\llbracket X \rrbracket)$ satisfying $Dx - xD = 1$,
  coefficient action formulas, and Euler intertwining.

## Source correspondence

Source file: `main.tex` (`arXiv:2207.09997v1`):

- Section 1, Eq. (3) (operator extension): `algDegDescFactorial`, `algDegDescFactorial_def`,
  `algDegDescFactorial_zero`, `algDegDescFactorial_succ`, `algDegDescFactorial_succ_left`,
  `algDegDescFactorial_one`, `algDegDescFactorial_two`, `algDegDescFactorial_zero_left`,
  `algDegDescFactorial_one_left`, `algDegDescFactorial_self_ring`,
  `AlgHom.map_algDegDescFactorial`, `algDegDescFactorial_add_algebraMap`.
- Section 1, Eqs. (7)--(9): `FockSpace`, `ket`, `bosonCreate`, `bosonAnnihilate`, `bosonNumber`,
  `bosonCreate_ket`, `bosonAnnihilate_ket`, `bosonAnnihilate_ket_zero`, `bosonAnnihilate_ket_succ`,
  `bosonNumber_ket`, `bosonNumber_eq_create_mul_annihilate`,
  `bosonAnnihilate_mul_bosonCreate_sub`, `bosonAnnihilate_mul_bosonNumber_sub`,
  `bosonNumber_mul_bosonCreate_sub`, `boson_comm_eq`, `boson_annihilate_mul_number`,
  `boson_number_mul_create`, `weylCreate`, `weylAnnihilate`, `weylNumber`,
  `weylAnnihilate_mul_weylCreate_sub`.
- Section 1, Eqs. (9-1)--(9-2): `aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow`,
  `number_pow_eq_sum_stirlingSecond`, `algDegDescFactorial_number_eq_sum_degenerateStirlingSecond`,
  `bosonNumber_pow_eq_sum_stirlingSecond`,
  `algDegDescFactorial_bosonNumber_eq_sum_degenerateStirlingSecond`,
  `weylNumber_pow_eq_sum_stirlingSecond`,
  `algDegDescFactorial_weylNumber_eq_sum_degenerateStirlingSecond`,
  `psEuler_pow_eq_sum_stirlingSecond`,
  `algDegDescFactorial_psEuler_eq_sum_degenerateStirlingSecond`.
- Section 2, Eqs. (15), (27)--(28), and Theorem 6 (first identity): `psMulX`, `psDeriv`,
  `psEuler`, `psDeriv_mul_psMulX_sub`, `coeff_aeval_psEuler`, `coeff_X_pow_mul_psDeriv_pow`,
  `coeff_psDeriv_pow`, `psMulX_pow_mul_algDegDescFactorial_psEuler_add`,
  `X_pow_mul_algDegDescFactorial_psEuler_add_apply`,
  `create_pow_mul_algDegDescFactorial_number_add`,
  `bosonCreate_pow_mul_algDegDescFactorial_bosonNumber_add`,
  `weylCreate_pow_mul_algDegDescFactorial_weylNumber_add`.
- Section 2, Eqs. (33)--(34) and Lemma 8: `number_mul_algDegDescFactorial_sub_one`,
  `number_mul_algDegDescFactorial_add_sub_one`,
  `bosonNumber_mul_algDegDescFactorial_bosonNumber_add_sub_one`,
  `weylNumber_mul_algDegDescFactorial_weylNumber_add_sub_one`,
  `psEuler_mul_algDegDescFactorial_psEuler_add_sub_one`.

## Formalization Notes

None in the bosonic operator, Fock-space, and formal differential identities covered in this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_09997

open Finset Polynomial
open scoped PowerSeries

/-! ### Operator degenerate falling factorials in associative algebras -/

section AlgDegDescFactorial

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- The operator degenerate falling factorial
$(T)_{n, \lambda} = \prod_{j=0}^{n-1} (T - j\lambda) \in B$ of an element $T$ in an associative
$R$-algebra $B$ (`[CommRing R] [Ring B] [Algebra R B]`), defined by evaluating the degenerate
falling Pochhammer polynomial `degenerateDescPochhammer R lam n` at $T$. -/
noncomputable def algDegDescFactorial (lam : R) (T : B) (n : ℕ) : B :=
  Polynomial.aeval T (degenerateDescPochhammer R lam n)

/-- Unfolding identity for `algDegDescFactorial` in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_def (lam : R) (T : B) (n : ℕ) :
    algDegDescFactorial lam T n = Polynomial.aeval T (degenerateDescPochhammer R lam n) := rfl

/-- Base value $(T)_{0, \lambda} = 1$ in an associative $R$-algebra $B$. -/
@[simp, grind =] theorem algDegDescFactorial_zero (lam : R) (T : B) :
    algDegDescFactorial lam T 0 = 1 := by simp [algDegDescFactorial_def]

/-- Right-factor successor recurrence $(T)_{n + 1, \lambda} = (T)_{n, \lambda} (T - n\lambda)$
in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_succ (lam : R) (T : B) (n : ℕ) :
    algDegDescFactorial lam T (n + 1) =
      algDegDescFactorial lam T n * (T - algebraMap R B ((n : R) * lam)) := by
  rw [algDegDescFactorial_def, degenerateDescPochhammer_succ, map_mul, map_sub, aeval_X, aeval_C,
    ← algDegDescFactorial_def]

/-- Left-factor successor recurrence $(T)_{n + 1, \lambda} = T \cdot (T - \lambda)_{n, \lambda}$
in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_succ_left (lam : R) (T : B) (n : ℕ) :
    algDegDescFactorial lam T (n + 1) =
      T * algDegDescFactorial lam (T - algebraMap R B lam) n := by
  induction n with
  | zero => simp [algDegDescFactorial_succ]
  | succ n ih =>
    rw [algDegDescFactorial_succ lam T (n + 1), ih,
      algDegDescFactorial_succ lam (T - algebraMap R B lam) n, mul_assoc]
    congr 2
    rw [Nat.cast_succ, add_mul, one_mul, map_add, sub_sub, add_comm]

/-- Degree-$1$ evaluation $(T)_{1, \lambda} = T$ in an associative $R$-algebra $B$. -/
@[simp, grind =] theorem algDegDescFactorial_one (lam : R) (T : B) :
    algDegDescFactorial lam T 1 = T := by simp [algDegDescFactorial_succ]

/-- Degree-$2$ evaluation $(T)_{2, \lambda} = T (T - \lambda)$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_two (lam : R) (T : B) :
    algDegDescFactorial lam T 2 = T * (T - algebraMap R B lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, algDegDescFactorial_succ]; simp

/-- Classical power specialization $(T)_{n, 0} = T^n$ in an associative $R$-algebra $B$. -/
@[simp, grind =] theorem algDegDescFactorial_zero_left (T : B) (n : ℕ) :
    algDegDescFactorial (0 : R) T n = T ^ n := by simp [algDegDescFactorial_def]

/-- Falling Pochhammer specialization $(T)_{n, 1} = T^{\underline{n}}$ in an associative
$R$-algebra $B$. -/
theorem algDegDescFactorial_one_left (T : B) (n : ℕ) :
    algDegDescFactorial (1 : R) T n = Polynomial.aeval T (descPochhammer R n) := by
  simp [algDegDescFactorial_def]

/-- Over a commutative ring $R$ viewed as an algebra over itself, `algDegDescFactorial` coincides
with `degenerateDescFactorial`. -/
@[simp] theorem algDegDescFactorial_self_ring (lam x : R) (n : ℕ) :
    algDegDescFactorial lam x n = degenerateDescFactorial lam x n := by
  simp [algDegDescFactorial_def]

/-- Any $R$-algebra homomorphism $\varphi : B \to B'$ preserves `algDegDescFactorial`. -/
@[simp] theorem AlgHom.map_algDegDescFactorial {B' : Type*} [Ring B'] [Algebra R B']
    (φ : B →ₐ[R] B') (lam : R) (T : B) (n : ℕ) :
    φ (algDegDescFactorial lam T n) = algDegDescFactorial lam (φ T) n := by
  rw [algDegDescFactorial_def, algDegDescFactorial_def, ← Polynomial.aeval_algHom_apply]

/-- Evaluating a polynomial composed with $X + c$ at $T \in B$ agrees with evaluating at
$T + c \cdot 1_B$. -/
theorem aeval_comp_X_add_C (T : B) (c : R) (p : R[X]) :
    Polynomial.aeval T (p.comp (Polynomial.X + Polynomial.C c)) =
      Polynomial.aeval (T + algebraMap R B c) p := by
  have hcomp :
      (Polynomial.aeval T).comp (Polynomial.aeval (Polynomial.X + Polynomial.C c : R[X])) =
        Polynomial.aeval (T + algebraMap R B c) := by ext; simp
  rw [Polynomial.comp_eq_aeval, ← AlgHom.comp_apply, hcomp]

/-- Evaluating a polynomial composed with $X + r$ ($r \in \mathbb{N}$) at $T \in B$ agrees with
evaluating at $T + r$. -/
theorem aeval_comp_X_add_natCast (T : B) (r : ℕ) (p : R[X]) :
    Polynomial.aeval T (p.comp (Polynomial.X + (r : R[X]))) =
      Polynomial.aeval (T + (r : B)) p := by
  simpa [Polynomial.C_eq_natCast] using aeval_comp_X_add_C T (r : R) p

private lemma degenerateDescPochhammer_comp_X_add_C (lam c : R) (n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (Polynomial.X + Polynomial.C c) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) •
          (degenerateDescPochhammer R lam l *
            Polynomial.C (degenerateDescFactorial lam c (n - l))) := by
  have hX : ∀ l : ℕ, degenerateDescFactorial (C lam) (X : R[X]) l =
      degenerateDescPochhammer R lam l := fun l ↦ by
    simp [degenerateDescFactorial_def, degenerateDescPochhammer_def]
  have hC : ∀ m : ℕ, degenerateDescFactorial (C lam) (C c : R[X]) m =
      C (degenerateDescFactorial lam c m) := fun m ↦
    (RingHom.map_degenerateDescFactorial C lam c m).symm
  calc (degenerateDescPochhammer R lam n).comp (X + C c)
      = Polynomial.aeval (X + C c : R[X]) (degenerateDescPochhammer R lam n) := by
          rw [Polynomial.comp_eq_aeval]
    _ = degenerateDescFactorial (C lam) (X + C c : R[X]) n := by
          rw [aeval_degenerateDescPochhammer, Polynomial.algebraMap_eq]
    _ = ∑ l ∈ Finset.range (n + 1),
          (n.choose l : R[X]) * degenerateDescFactorial (C lam) (X : R[X]) l *
            degenerateDescFactorial (C lam) (C c : R[X]) (n - l) :=
          degenerateDescFactorial_add (C lam) X (C c) n
    _ = ∑ l ∈ Finset.range (n + 1),
          (n.choose l : R) •
            (degenerateDescPochhammer R lam l * C (degenerateDescFactorial lam c (n - l))) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hX, hC, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast, mul_assoc]

/-- Scalar-shift Chu--Vandermonde identity in an associative $R$-algebra $B$:
$(T + c)_{n, \lambda} = \sum_{l=0}^{n} \binom{n}{l} (T)_{l, \lambda} (c)_{n - l, \lambda}$. -/
theorem algDegDescFactorial_add_algebraMap (lam : R) (T : B) (c : R) (n : ℕ) :
    algDegDescFactorial lam (T + algebraMap R B c) n =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) •
          (algDegDescFactorial lam T l *
            algebraMap R B (degenerateDescFactorial lam c (n - l))) := by
  rw [algDegDescFactorial_def, ← aeval_comp_X_add_C, degenerateDescPochhammer_comp_X_add_C,
    map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_mul, aeval_C, ← algDegDescFactorial_def]

/-- If $S$ and $T$ commute in an associative $R$-algebra $B$, then $S$ commutes with
`algDegDescFactorial lam T n`. -/
theorem Commute.algDegDescFactorial_right {S T : B} (h : Commute S T) (lam : R) (n : ℕ) :
    Commute S (algDegDescFactorial lam T n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [algDegDescFactorial_succ]
    exact ih.mul_right (h.sub_right (Algebra.commute_algebraMap_right _ S))

/-- If $S$ and $T$ commute in an associative $R$-algebra $B$, then `algDegDescFactorial lam S n`
commutes with $T$. -/
theorem Commute.algDegDescFactorial_left {S T : B} (h : Commute S T) (lam : R) (n : ℕ) :
    Commute (algDegDescFactorial lam S n) T :=
  (Commute.algDegDescFactorial_right h.symm lam n).symm

end AlgDegDescFactorial

/-! ### General bosonic operator identities -/

section BosonIdentities

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

private lemma intertwine_pow {u x y : B} (h : u * x = y * u) (m : ℕ) :
    u * x ^ m = y ^ m * u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]

private lemma intertwine_aeval {u x y : B} (h : u * x = y * u) (p : R[X]) :
    u * Polynomial.aeval x p = Polynomial.aeval y p * u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial m c =>
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes c u, mul_assoc,
      intertwine_pow h m, ← mul_assoc]

/-- Rewriting form $a a^+ = a^+ a + 1$ of the bosonic commutation relation
$a a^+ - a^+ a = 1$ in a ring $B$. -/
theorem boson_comm_eq {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    a * aPlus = aPlus * a + 1 := by rw [← hcomm]; abel

/-- Any pair $a, a^+ \in B$ satisfying $a a^+ - a^+ a = 1$ forms a `Unit`-indexed Weyl pair
$(a^+, a)$ in $B$. -/
theorem boson_isWeylPair {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    IsWeylPair (fun _ : Unit ↦ aPlus) (fun _ : Unit ↦ a) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun {i j} hij ↦ False.elim (hij (Subsingleton.elim i j)),
    fun _ ↦ boson_comm_eq hcomm⟩

/-- Commutation relation $a (a^+ a) - (a^+ a) a = a$ between the annihilation operator and the
number operator in a ring $B$. -/
theorem boson_annihilate_mul_number {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    a * (aPlus * a) - (aPlus * a) * a = a := by rw [← mul_assoc, ← sub_mul, hcomm, one_mul]

/-- Commutation relation $(a^+ a) a^+ - a^+ (a^+ a) = a^+$ between the number operator and the
creation operator in a ring $B$. -/
theorem boson_number_mul_create {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    (aPlus * a) * aPlus - aPlus * (aPlus * a) = aPlus := by
  rw [mul_assoc aPlus a aPlus, ← mul_sub, hcomm, mul_one]

/-- Creation-power intertwining $(a^+)^r (a^+ a + r) = (a^+ a) (a^+)^r$ in a ring $B$. -/
theorem create_pow_mul_number_add {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) (r : ℕ) :
    aPlus ^ r * (aPlus * a + (r : B)) = (aPlus * a) * aPlus ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : aPlus * (aPlus * a + 1) = (aPlus * a) * aPlus := by
      rw [← boson_comm_eq hcomm, mul_assoc]
    have hnat : aPlus * (r : B) = (r : B) * aPlus := (Nat.commute_cast aPlus r).eq
    calc aPlus ^ (r + 1) * (aPlus * a + ((r + 1 : ℕ) : B))
        = aPlus ^ r * (aPlus * ((aPlus * a + 1) + (r : B))) := by
            rw [pow_succ, mul_assoc, Nat.cast_succ, add_comm (r : B) 1, ← add_assoc]
      _ = aPlus ^ r * ((aPlus * a) * aPlus + (r : B) * aPlus) := by rw [mul_add, h1, hnat]
      _ = (aPlus ^ r * (aPlus * a + (r : B))) * aPlus := by rw [← add_mul, ← mul_assoc]
      _ = (aPlus * a) * aPlus ^ (r + 1) := by rw [ih, mul_assoc, ← pow_succ]

/-- Creation-power intertwining $(a^+)^r (a^+ a + r)_{n, \lambda} = (a^+ a)_{n, \lambda} (a^+)^r$
for operator degenerate falling factorials in an associative $R$-algebra $B$. -/
theorem create_pow_mul_algDegDescFactorial_number_add {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r n : ℕ) :
    aPlus ^ r * algDegDescFactorial lam (aPlus * a + (r : B)) n =
      algDegDescFactorial lam (aPlus * a) n * aPlus ^ r :=
  intertwine_aeval (create_pow_mul_number_add hcomm r) (degenerateDescPochhammer R lam n)

private lemma annihilate_mul_number_add_sub_one {a aPlus z : B}
    (hcomm : a * aPlus - aPlus * a = 1) (hz : a * z = z * a) :
    a * (aPlus * a + z - 1) = (aPlus * a + z) * a := by
  calc a * (aPlus * a + z - 1)
      = (a * aPlus) * a + a * z - a := by rw [mul_sub, mul_add, mul_assoc, mul_one]
    _ = (aPlus * a) * a + a + z * a - a := by rw [boson_comm_eq hcomm, add_mul, one_mul, hz]
    _ = (aPlus * a + z) * a := by rw [add_mul]; abel

/-- Scalar-shifted number-operator factorization
$(a^+ a)(a^+ a + c - 1)_{k, \lambda} = a^+ (a^+ a + c)_{k, \lambda} a$ in an associative
$R$-algebra $B$. -/
theorem number_mul_algDegDescFactorial_sub_one {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam c : R) (k : ℕ) :
    (aPlus * a) * algDegDescFactorial lam (aPlus * a + algebraMap R B c - 1) k =
      aPlus * algDegDescFactorial lam (aPlus * a + algebraMap R B c) k * a := by
  have hinter := intertwine_aeval
    (annihilate_mul_number_add_sub_one hcomm (Algebra.commutes c a).symm)
    (degenerateDescPochhammer R lam k)
  rw [mul_assoc, algDegDescFactorial_def, hinter, ← algDegDescFactorial_def, ← mul_assoc]

/-- Integer-shifted number-operator factorization
$(a^+ a)(a^+ a + r - 1)_{k, \lambda} = a^+ (a^+ a + r)_{k, \lambda} a$ in an associative
$R$-algebra $B$. -/
theorem number_mul_algDegDescFactorial_add_sub_one {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    (aPlus * a) * algDegDescFactorial lam (aPlus * a + (r : B) - 1) k =
      aPlus * algDegDescFactorial lam (aPlus * a + (r : B)) k * a := by
  simpa using number_mul_algDegDescFactorial_sub_one hcomm lam (r : R) k

private lemma annihilate_pow_mul_number_sub {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (k : ℕ) :
    a ^ k * (aPlus * a - (k : B)) = aPlus * a ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * (aPlus * a - ((k + 1 : ℕ) : B))
        = a * (a ^ k * (aPlus * a - (k : B) - 1)) := by
            rw [pow_succ', mul_assoc, Nat.cast_succ, sub_add_eq_sub_sub]
      _ = a * (a ^ k * (aPlus * a - (k : B)) - a ^ k) := by rw [mul_sub, mul_one]
      _ = (a * aPlus) * a ^ (k + 1) - a ^ (k + 1) := by rw [ih, mul_sub, ← mul_assoc, ← pow_succ']
      _ = (aPlus * a) * a ^ (k + 1) := by
            rw [boson_comm_eq hcomm, add_mul, one_mul, add_sub_cancel_right]
      _ = aPlus * a ^ (k + 2) := by rw [mul_assoc, ← pow_succ']

/-- Normal-ordered falling-factorial identity $(a^+ a)^{\underline{k}} = (a^+)^k a^k$ in an
associative $R$-algebra $B$. -/
theorem aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (k : ℕ) :
    Polynomial.aeval (aPlus * a) (descPochhammer R k) = aPlus ^ k * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, map_mul, map_sub, aeval_X, map_natCast, ih, mul_assoc,
      annihilate_pow_mul_number_sub hcomm k, ← mul_assoc, ← pow_succ]

/-- Normal ordering $(a^+ a)^k = \sum_{l=0}^{k} S_2(k, l) (a^+)^l a^l$ of integral powers of the
number operator in an associative $R$-algebra $B$. -/
theorem number_pow_eq_sum_stirlingSecond {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (k : ℕ) :
    (aPlus * a) ^ k =
      ∑ l ∈ Finset.range (k + 1), (k.stirlingSecond l : R) • (aPlus ^ l * a ^ l) := by
  have h := congrArg (Polynomial.aeval (aPlus * a : B))
    (X_pow_eq_sum_stirlingSecond_descPochhammer R k)
  rw [map_pow, aeval_X, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [map_smul, aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow hcomm l]

/-- Normal ordering $(a^+ a)_{k, \lambda} = \sum_{l=0}^{k} S_{2, \lambda}(k, l) (a^+)^l a^l$ of
degenerate falling factorials of the number operator in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_eq_sum_degenerateStirlingSecond {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (k : ℕ) :
    algDegDescFactorial lam (aPlus * a) k =
      ∑ l ∈ Finset.range (k + 1), degenerateStirlingSecond lam k l • (aPlus ^ l * a ^ l) := by
  rw [algDegDescFactorial_def, degenerateDescPochhammer_eq_sum_degenerateStirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, aeval_C, ← Algebra.smul_def,
    aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow hcomm l]

end BosonIdentities

/-! ### Concrete Fock-space realization and coefficient extraction -/

section FockSpace

/-- The algebraic bosonic Fock space $\bigoplus_{k=0}^{\infty} \mathbb{C} |k\rangle$, modeled as
finitely supported $\mathbb{C}$-valued sequences on $\mathbb{N}$. -/
abbrev FockSpace : Type := ℕ →₀ ℂ

/-- The $k$-th number-basis ket $|k\rangle \in \mathrm{FockSpace}$. -/
noncomputable def ket (k : ℕ) : FockSpace := Finsupp.single k 1

/-- Unfolding identity for `ket`. -/
theorem ket_def (k : ℕ) : ket k = Finsupp.single k 1 := rfl

/-- Every number-basis ket $|k\rangle$ is nonzero in `FockSpace`. -/
theorem ket_ne_zero (k : ℕ) : ket k ≠ 0 := by
  intro h; simpa [ket_def] using congrArg (fun f : FockSpace ↦ f k) h

/-- Scalar multiples of a number-basis ket $|k\rangle$ determine the scalar uniquely. -/
theorem eq_of_smul_ket_eq {c d : ℂ} {k : ℕ} (h : c • ket k = d • ket k) : c = d := by
  simpa [ket_def] using congrArg (fun f : FockSpace ↦ f k) h

/-- The family $\{|k\rangle\}_{k \in \mathbb{N}}$ of number-basis kets is $\mathbb{C}$-linearly
independent in `FockSpace`. -/
theorem ket_linearIndependent : LinearIndependent ℂ ket := by
  refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
  simpa [ket_def, Finsupp.single_apply, hi] using congrArg (Finsupp.lapply (R := ℂ) i) hg

/-- Two $\mathbb{C}$-linear endomorphisms of `FockSpace` coincide when they agree on every
number-basis ket $|k\rangle$. -/
theorem fockEnd_ext {S T : Module.End ℂ FockSpace} (h : ∀ k : ℕ, S (ket k) = T (ket k)) :
    S = T :=
  Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring (h k)

/-- The bosonic creation operator $a^+ \in \mathrm{End}_{\mathbb{C}}(\mathrm{FockSpace})$ acting by
$a^+ |k\rangle = \sqrt{k + 1}\, |k + 1\rangle$. -/
noncomputable def bosonCreate : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ fun k : ℕ ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ket (k + 1)

/-- Unfolding identity for `bosonCreate`. -/
theorem bosonCreate_def :
    bosonCreate =
      Finsupp.linearCombination ℂ fun k : ℕ ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ket (k + 1) := rfl

/-- The bosonic annihilation operator $a \in \mathrm{End}_{\mathbb{C}}(\mathrm{FockSpace})$ acting
by $a |0\rangle = 0$ and $a |k + 1\rangle = \sqrt{k + 1}\, |k\rangle$. -/
noncomputable def bosonAnnihilate : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ fun k : ℕ ↦
    if k = 0 then 0 else (Real.sqrt (k : ℝ) : ℂ) • ket (k - 1)

/-- Unfolding identity for `bosonAnnihilate`. -/
theorem bosonAnnihilate_def :
    bosonAnnihilate =
      Finsupp.linearCombination ℂ fun k : ℕ ↦
        if k = 0 then 0 else (Real.sqrt (k : ℝ) : ℂ) • ket (k - 1) := rfl

/-- The bosonic number operator $\hat{n} \in \mathrm{End}_{\mathbb{C}}(\mathrm{FockSpace})$ acting
by $\hat{n} |k\rangle = k |k\rangle$. -/
noncomputable def bosonNumber : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ fun k : ℕ ↦ (k : ℂ) • ket k

/-- Unfolding identity for `bosonNumber`. -/
theorem bosonNumber_def :
    bosonNumber = Finsupp.linearCombination ℂ fun k : ℕ ↦ (k : ℂ) • ket k := rfl

/-- Action $a^+ |k\rangle = \sqrt{k + 1}\, |k + 1\rangle$ of `bosonCreate` on $|k\rangle$. -/
@[simp, grind =] theorem bosonCreate_ket (k : ℕ) :
    bosonCreate (ket k) = (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ket (k + 1) := by
  simp [bosonCreate_def, ket_def]

/-- Action of `bosonAnnihilate` on $|k\rangle$. -/
@[simp, grind =] theorem bosonAnnihilate_ket (k : ℕ) :
    bosonAnnihilate (ket k) =
      if k = 0 then 0 else (Real.sqrt (k : ℝ) : ℂ) • ket (k - 1) := by
  simp [bosonAnnihilate_def, ket_def]

/-- Vacuum annihilation $a |0\rangle = 0$ in `FockSpace`. -/
theorem bosonAnnihilate_ket_zero : bosonAnnihilate (ket 0) = 0 := by simp

/-- Action $a |k + 1\rangle = \sqrt{k + 1}\, |k\rangle$ of `bosonAnnihilate` on excited number
states. -/
theorem bosonAnnihilate_ket_succ (k : ℕ) :
    bosonAnnihilate (ket (k + 1)) = (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ket k := by simp

/-- Eigenvalue action $\hat{n} |k\rangle = k |k\rangle$ of `bosonNumber` on $|k\rangle$. -/
@[simp, grind =] theorem bosonNumber_ket (k : ℕ) : bosonNumber (ket k) = (k : ℂ) • ket k := by
  simp [bosonNumber_def, ket_def]

private lemma ofReal_sqrt_mul_self_nat (m : ℕ) :
    (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]

/-- Factorization $\hat{n} = a^+ a$ of the number operator on `FockSpace`. -/
theorem bosonNumber_eq_create_mul_annihilate : bosonNumber = bosonCreate * bosonAnnihilate := by
  refine fockEnd_ext fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    rw [bosonNumber_ket, mul_apply_eq_comp, bosonAnnihilate_ket_succ, map_smul, bosonCreate_ket,
      smul_smul, ofReal_sqrt_mul_self_nat (m + 1)]

/-- Canonical bosonic commutation relation $a a^+ - a^+ a = 1$ in
$\mathrm{End}_{\mathbb{C}}(\mathrm{FockSpace})$. -/
theorem bosonAnnihilate_mul_bosonCreate_sub :
    bosonAnnihilate * bosonCreate - bosonCreate * bosonAnnihilate = 1 := by
  rw [← bosonNumber_eq_create_mul_annihilate]
  refine fockEnd_ext fun k ↦ ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, bosonCreate_ket, map_smul,
    bosonAnnihilate_ket_succ, smul_smul, ofReal_sqrt_mul_self_nat (k + 1), bosonNumber_ket,
    ← sub_smul, Nat.cast_succ, add_sub_cancel_left, one_smul, one_apply_eq_self]

/-- Commutation relation $a \hat{n} - \hat{n} a = a$ on `FockSpace`. -/
theorem bosonAnnihilate_mul_bosonNumber_sub :
    bosonAnnihilate * bosonNumber - bosonNumber * bosonAnnihilate = bosonAnnihilate := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact boson_annihilate_mul_number bosonAnnihilate_mul_bosonCreate_sub

/-- Commutation relation $\hat{n} a^+ - a^+ \hat{n} = a^+$ on `FockSpace`. -/
theorem bosonNumber_mul_bosonCreate_sub :
    bosonNumber * bosonCreate - bosonCreate * bosonNumber = bosonCreate := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact boson_number_mul_create bosonAnnihilate_mul_bosonCreate_sub

private lemma bosonNumber_pow_ket (k n : ℕ) :
    (bosonNumber ^ k) (ket n) = ((n : ℂ) ^ k) • ket n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, bosonNumber_ket, smul_smul, pow_succ]

/-- Any polynomial $p(\hat{n})$ in the bosonic number operator acts diagonally on $|n\rangle$ with
eigenvalue $p(n)$. -/
theorem aeval_bosonNumber_ket (p : ℂ[X]) (n : ℕ) :
    (Polynomial.aeval bosonNumber p) (ket n) = p.eval (n : ℂ) • ket n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial k c =>
    rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, LinearMap.smul_apply,
      bosonNumber_pow_ket, smul_smul]

/-- Any polynomial $p(\hat{n} + c)$ in the shifted number operator acts diagonally on $|n\rangle$
with eigenvalue $p(n + c)$. -/
theorem aeval_bosonNumber_add_ket (c : ℂ) (p : ℂ[X]) (n : ℕ) :
    (Polynomial.aeval (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) c) p) (ket n) =
      p.eval ((n : ℂ) + c) • ket n := by
  rw [← aeval_comp_X_add_C, aeval_bosonNumber_ket, eval_comp, eval_add, eval_X, eval_C]

/-- Eigenvalue action $(a^+)^m a^m |n\rangle = n^{\underline{m}} |n\rangle$ of normal-ordered
bosonic powers on `FockSpace`. -/
theorem create_pow_mul_annihilate_pow_ket (m n : ℕ) :
    (bosonCreate ^ m * bosonAnnihilate ^ m) (ket n) =
      (descPochhammer ℂ m).eval (n : ℂ) • ket n := by
  rw [← aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow (R := ℂ)
    bosonAnnihilate_mul_bosonCreate_sub m, ← bosonNumber_eq_create_mul_annihilate,
    aeval_bosonNumber_ket]

/-- Eigenvalue action $(\hat{n})_{m, \lambda} |n\rangle = (n)_{m, \lambda} |n\rangle$ on
`FockSpace`. -/
theorem algDegDescFactorial_bosonNumber_ket (lam : ℂ) (m n : ℕ) :
    (algDegDescFactorial lam bosonNumber m) (ket n) =
      degenerateDescFactorial lam (n : ℂ) m • ket n := by
  rw [algDegDescFactorial_def, aeval_bosonNumber_ket, eval_degenerateDescPochhammer]

/-- Eigenvalue action $(\hat{n} + r)_{m, \lambda} |n\rangle = (n + r)_{m, \lambda} |n\rangle$ on
`FockSpace`. -/
theorem algDegDescFactorial_bosonNumber_add_ket (lam : ℂ) (r m n : ℕ) :
    (algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) m) (ket n) =
      degenerateDescFactorial lam ((n : ℂ) + (r : ℂ)) m • ket n := by
  have hcast : (r : Module.End ℂ FockSpace) = algebraMap ℂ (Module.End ℂ FockSpace) (r : ℂ) :=
    (map_natCast (algebraMap ℂ (Module.End ℂ FockSpace)) r).symm
  rw [hcast, algDegDescFactorial_def, aeval_bosonNumber_add_ket, eval_degenerateDescPochhammer]

/-- Functional calculus $p \mapsto p(\hat{n})$ from $\mathbb{C}[X]$ into
$\mathrm{End}_{\mathbb{C}}(\mathrm{FockSpace})$ is injective. -/
theorem aeval_bosonNumber_injective :
    Function.Injective (Polynomial.aeval bosonNumber : ℂ[X] →ₐ[ℂ] Module.End ℂ FockSpace) := by
  intro p q hpq
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℂ := (Finset.range ((p - q).natDegree + 1)).image Nat.cast
  have hsub_roots : s ⊆ (p - q).roots.toFinset := by
    intro z hz
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def, eval_sub,
      sub_eq_zero]
    apply eq_of_smul_ket_eq (k := n)
    rw [← aeval_bosonNumber_ket, ← aeval_bosonNumber_ket, hpq]
  have hcard1 : s.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : s.card ≤ (p - q).natDegree :=
    (Finset.card_le_card hsub_roots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q)))
  omega

private lemma eq_of_sum_C_mul_monic_eq {A : Type*} [CommRing A] [Nontrivial A]
    {P : ℕ → A[X]} (hmon : ∀ m, (P m).Monic) (hdeg : ∀ m, (P m).natDegree = m) :
    ∀ {N : ℕ} {f g : ℕ → A},
      ∑ m ∈ Finset.range N, C (f m) * P m = ∑ m ∈ Finset.range N, C (g m) * P m →
        ∀ {m : ℕ}, m < N → f m = g m
  | 0, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | N + 1, f, g, hsum, m, hm => by
    have htop : f N = g N := by
      have hc := congrArg (fun p : A[X] ↦ p.coeff N) hsum
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
      have hvan : ∀ h : ℕ → A,
          ∑ k ∈ Finset.range (N + 1), h k * (P k).coeff N = h N := fun h ↦ by
        rw [Finset.sum_range_succ]
        have hlow : ∑ k ∈ Finset.range N, h k * (P k).coeff N = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hlt : (P k).natDegree < N := by rw [hdeg k]; exact Finset.mem_range.mp hk
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        have hlead : (P N).coeff N = 1 := by simpa [hdeg N] using (hmon N).coeff_natDegree
        rw [hlow, zero_add, hlead, mul_one]
      rwa [hvan f, hvan g] at hc
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
    · exact htop
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, htop, add_left_inj] at hsum
      exact eq_of_sum_C_mul_monic_eq hmon hdeg hsum hlt

/-- Shifted degenerate number-operator powers $\{(\hat{n} + c)_{m, \lambda}\}_{m \ge 0}$ on
`FockSpace` have unique scalar coefficients for any $\lambda, c \in \mathbb{C}$. -/
theorem eq_of_sum_smul_algDegDescFactorial_bosonNumber_add_eq (lam c : ℂ) {N : ℕ} {f g : ℕ → ℂ}
    (h : ∑ m ∈ Finset.range N,
        f m • algDegDescFactorial lam (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) c) m =
      ∑ m ∈ Finset.range N,
        g m • algDegDescFactorial lam (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) c) m)
    {m : ℕ} (hm : m < N) : f m = g m := by
  let P : ℕ → ℂ[X] := fun k ↦ (degenerateDescPochhammer ℂ lam k).comp (X + C c)
  have hmon : ∀ k, (P k).Monic := fun k ↦
    (monic_degenerateDescPochhammer lam k).comp (Polynomial.monic_X_add_C c)
      (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hdeg : ∀ k, (P k).natDegree = k := fun k ↦ by
    rw [Polynomial.natDegree_comp, natDegree_degenerateDescPochhammer,
      Polynomial.natDegree_X_add_C, mul_one]
  have haeval :
      Polynomial.aeval bosonNumber (∑ k ∈ Finset.range N, C (f k) * P k) =
        Polynomial.aeval bosonNumber (∑ k ∈ Finset.range N, C (g k) * P k) := by
    have hrew : ∀ u : ℕ → ℂ,
        Polynomial.aeval bosonNumber (∑ k ∈ Finset.range N, C (u k) * P k) =
          ∑ k ∈ Finset.range N,
            u k • algDegDescFactorial lam
              (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) c) k := fun u ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, aeval_C, ← Algebra.smul_def, aeval_comp_X_add_C, ← algDegDescFactorial_def]
    rw [hrew f, hrew g, h]
  exact eq_of_sum_C_mul_monic_eq hmon hdeg (aeval_bosonNumber_injective haeval) hm

/-- Normal-ordered bosonic operators $\{(a^+)^m a^m\}_{m \ge 0}$ on `FockSpace` have unique
scalar coefficients. -/
theorem eq_of_sum_smul_create_pow_mul_annihilate_pow_eq {N : ℕ} {f g : ℕ → ℂ}
    (h : ∑ m ∈ Finset.range N, f m • (bosonCreate ^ m * bosonAnnihilate ^ m) =
      ∑ m ∈ Finset.range N, g m • (bosonCreate ^ m * bosonAnnihilate ^ m))
    {m : ℕ} (hm : m < N) : f m = g m := by
  have hdeg1 : ∀ k : ℕ,
      algDegDescFactorial (1 : ℂ)
          (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) 0) k =
        bosonCreate ^ k * bosonAnnihilate ^ k := fun k ↦ by
    rw [map_zero, add_zero, algDegDescFactorial_one_left, bosonNumber_eq_create_mul_annihilate,
      aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow (R := ℂ)
        bosonAnnihilate_mul_bosonCreate_sub k]
  refine eq_of_sum_smul_algDegDescFactorial_bosonNumber_add_eq (1 : ℂ) (0 : ℂ) ?_ hm
  simpa only [hdeg1] using h

/-- Fock-space normal ordering $\hat{n}^k = \sum_{l=0}^{k} S_2(k, l) (a^+)^l a^l$. -/
theorem bosonNumber_pow_eq_sum_stirlingSecond (k : ℕ) :
    bosonNumber ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (k.stirlingSecond l : ℂ) • (bosonCreate ^ l * bosonAnnihilate ^ l) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact number_pow_eq_sum_stirlingSecond bosonAnnihilate_mul_bosonCreate_sub k

/-- Fock-space normal ordering $(\hat{n})_{k, \lambda} = \sum_{l=0}^{k} S_{2, \lambda}(k, l)
(a^+)^l a^l$. -/
theorem algDegDescFactorial_bosonNumber_eq_sum_degenerateStirlingSecond (lam : ℂ) (k : ℕ) :
    algDegDescFactorial lam bosonNumber k =
      ∑ l ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k l • (bosonCreate ^ l * bosonAnnihilate ^ l) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_eq_sum_degenerateStirlingSecond
    bosonAnnihilate_mul_bosonCreate_sub lam k

/-- Fock-space creation intertwining $(a^+)^r (\hat{n} + r)_{n, \lambda} =
(\hat{n})_{n, \lambda} (a^+)^r$. -/
theorem bosonCreate_pow_mul_algDegDescFactorial_bosonNumber_add (lam : ℂ) (r n : ℕ) :
    bosonCreate ^ r * algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) n =
      algDegDescFactorial lam bosonNumber n * bosonCreate ^ r := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_mul_algDegDescFactorial_number_add bosonAnnihilate_mul_bosonCreate_sub lam r n

/-- Fock-space number factorization $\hat{n} (\hat{n} + r - 1)_{k, \lambda} =
a^+ (\hat{n} + r)_{k, \lambda} a$. -/
theorem bosonNumber_mul_algDegDescFactorial_bosonNumber_add_sub_one (lam : ℂ) (r k : ℕ) :
    bosonNumber * algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace) - 1) k =
      bosonCreate * algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) k *
        bosonAnnihilate := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact number_mul_algDegDescFactorial_add_sub_one bosonAnnihilate_mul_bosonCreate_sub lam r k

end FockSpace

/-! ### Universal one-mode Weyl-algebra realization -/

section WeylBoson

/-- The universal bosonic creation generator $a^+ = X_{()} \in W_{\mathrm{Unit}}(R)$ over a
commutative ring $R$. -/
def weylCreate (R : Type*) [CommRing R] : WeylAlgebra R Unit := WeylAlgebra.X R ()

/-- Unfolding identity for `weylCreate`. -/
theorem weylCreate_def (R : Type*) [CommRing R] : weylCreate R = WeylAlgebra.X R () := rfl

/-- The universal bosonic annihilation generator $a = D_{()} \in W_{\mathrm{Unit}}(R)$ over a
commutative ring $R$. -/
def weylAnnihilate (R : Type*) [CommRing R] : WeylAlgebra R Unit := WeylAlgebra.D R ()

/-- Unfolding identity for `weylAnnihilate`. -/
theorem weylAnnihilate_def (R : Type*) [CommRing R] : weylAnnihilate R = WeylAlgebra.D R () := rfl

/-- The universal bosonic number element $\hat{n} = a^+ a \in W_{\mathrm{Unit}}(R)$ over a
commutative ring $R$. -/
def weylNumber (R : Type*) [CommRing R] : WeylAlgebra R Unit := weylCreate R * weylAnnihilate R

/-- Unfolding identity for `weylNumber`. -/
theorem weylNumber_def (R : Type*) [CommRing R] :
    weylNumber R = weylCreate R * weylAnnihilate R := rfl

/-- Bosonic commutation relation $a a^+ - a^+ a = 1$ in `WeylAlgebra R Unit` over any commutative
ring $R$. -/
theorem weylAnnihilate_mul_weylCreate_sub (R : Type*) [CommRing R] :
    weylAnnihilate R * weylCreate R - weylCreate R * weylAnnihilate R = 1 :=
  WeylAlgebra.D_mul_X_sub_X_mul_D_self ()

/-- The unique $R$-algebra homomorphism $W_{\mathrm{Unit}}(R) \to B$ sending `weylCreate R` to
`aPlus` and `weylAnnihilate R` to `a` for any bosonic pair $a a^+ - a^+ a = 1$ in $B$. -/
def weylBosonAlgHom {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) : WeylAlgebra R Unit →ₐ[R] B :=
  WeylAlgebra.lift R ⟨(fun _ ↦ aPlus, fun _ ↦ a), boson_isWeylPair hcomm⟩

/-- Evaluation of `weylBosonAlgHom` on `weylCreate R`. -/
@[simp, grind =] theorem weylBosonAlgHom_weylCreate {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    weylBosonAlgHom (R := R) hcomm (weylCreate R) = aPlus := by
  simp [weylBosonAlgHom, weylCreate_def]

/-- Evaluation of `weylBosonAlgHom` on `weylAnnihilate R`. -/
@[simp, grind =] theorem weylBosonAlgHom_weylAnnihilate {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    weylBosonAlgHom (R := R) hcomm (weylAnnihilate R) = a := by
  simp [weylBosonAlgHom, weylAnnihilate_def]

/-- Evaluation of `weylBosonAlgHom` on `weylNumber R`. -/
@[simp, grind =] theorem weylBosonAlgHom_weylNumber {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) :
    weylBosonAlgHom (R := R) hcomm (weylNumber R) = aPlus * a := by simp [weylNumber_def]

/-- Universal Weyl-algebra normal ordering
$\hat{n}^k = \sum_{l=0}^{k} S_2(k, l) (a^+)^l a^l$ over any commutative ring $R$. -/
theorem weylNumber_pow_eq_sum_stirlingSecond (R : Type*) [CommRing R] (k : ℕ) :
    weylNumber R ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (k.stirlingSecond l : R) • (weylCreate R ^ l * weylAnnihilate R ^ l) :=
  number_pow_eq_sum_stirlingSecond (weylAnnihilate_mul_weylCreate_sub R) k

/-- Universal Weyl-algebra normal ordering
$(\hat{n})_{k, \lambda} = \sum_{l=0}^{k} S_{2, \lambda}(k, l) (a^+)^l a^l$ over any commutative
ring $R$. -/
theorem algDegDescFactorial_weylNumber_eq_sum_degenerateStirlingSecond {R : Type*} [CommRing R]
    (lam : R) (k : ℕ) :
    algDegDescFactorial lam (weylNumber R) k =
      ∑ l ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k l • (weylCreate R ^ l * weylAnnihilate R ^ l) :=
  algDegDescFactorial_number_eq_sum_degenerateStirlingSecond (weylAnnihilate_mul_weylCreate_sub R)
    lam k

/-- Universal Weyl-algebra creation intertwining
$(a^+)^r (\hat{n} + r)_{n, \lambda} = (\hat{n})_{n, \lambda} (a^+)^r$ over any commutative
ring $R$. -/
theorem weylCreate_pow_mul_algDegDescFactorial_weylNumber_add {R : Type*} [CommRing R]
    (lam : R) (r n : ℕ) :
    weylCreate R ^ r * algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) n =
      algDegDescFactorial lam (weylNumber R) n * weylCreate R ^ r :=
  create_pow_mul_algDegDescFactorial_number_add (weylAnnihilate_mul_weylCreate_sub R) lam r n

/-- Universal Weyl-algebra number factorization
$\hat{n} (\hat{n} + r - 1)_{k, \lambda} = a^+ (\hat{n} + r)_{k, \lambda} a$ over any commutative
ring $R$. -/
theorem weylNumber_mul_algDegDescFactorial_weylNumber_add_sub_one {R : Type*} [CommRing R]
    (lam : R) (r k : ℕ) :
    weylNumber R * algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit) - 1) k =
      weylCreate R * algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) k *
        weylAnnihilate R :=
  number_mul_algDegDescFactorial_add_sub_one (weylAnnihilate_mul_weylCreate_sub R) lam r k

end WeylBoson

/-! ### Formal power-series differential realization -/

section PowerSeriesRealization

/-- Multiplication by the indeterminate $X$ as an $R$-linear endomorphism of
$R\llbracket X \rrbracket$ over a commutative ring $R$. -/
noncomputable def psMulX (R : Type*) [CommRing R] : Module.End R R⟦X⟧ :=
  LinearMap.mulLeft R PowerSeries.X

/-- Unfolding identity for `psMulX`. -/
theorem psMulX_def (R : Type*) [CommRing R] : psMulX R = LinearMap.mulLeft R PowerSeries.X := rfl

/-- Formal differentiation $D = \frac{d}{dX}$ as an $R$-linear endomorphism of
$R\llbracket X \rrbracket$ over a commutative ring $R$. -/
noncomputable def psDeriv (R : Type*) [CommRing R] : Module.End R R⟦X⟧ :=
  (PowerSeries.derivative (R := R)).toLinearMap

/-- Unfolding identity for `psDeriv`. -/
theorem psDeriv_def (R : Type*) [CommRing R] :
    psDeriv R = (PowerSeries.derivative (R := R)).toLinearMap := rfl

/-- The Euler operator $X D = X \frac{d}{dX}$ as an $R$-linear endomorphism of
$R\llbracket X \rrbracket$ over a commutative ring $R$. -/
noncomputable def psEuler (R : Type*) [CommRing R] : Module.End R R⟦X⟧ := psMulX R * psDeriv R

/-- Unfolding identity for `psEuler`. -/
theorem psEuler_def (R : Type*) [CommRing R] : psEuler R = psMulX R * psDeriv R := rfl

variable {R : Type*} [CommRing R]

/-- Evaluation of `psMulX R` on $f \in R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem psMulX_apply (f : R⟦X⟧) : psMulX R f = PowerSeries.X * f := rfl

/-- Evaluation of `(psMulX R ^ m)` on $f \in R\llbracket X \rrbracket$ multiplies $f$ by $X^m$. -/
theorem psMulX_pow_apply (m : ℕ) (f : R⟦X⟧) : (psMulX R ^ m) f = PowerSeries.X ^ m * f := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, psMulX_apply, pow_succ', mul_assoc]

/-- Evaluation of `psDeriv R` on $f \in R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem psDeriv_apply (f : R⟦X⟧) : psDeriv R f = PowerSeries.derivative f := rfl

/-- Evaluation of `(psDeriv R ^ m)` on $f \in R\llbracket X \rrbracket$ iterates formal
differentiation $m$ times. -/
theorem psDeriv_pow_apply (m : ℕ) (f : R⟦X⟧) :
    (psDeriv R ^ m) f = (PowerSeries.derivative (R := R))^[m] f := by
  rw [pow_apply_eq_iterate]; rfl

/-- Evaluation of `psEuler R` on $f \in R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem psEuler_apply (f : R⟦X⟧) :
    psEuler R f = PowerSeries.X * PowerSeries.derivative f := rfl

variable (R) in
/-- Differential Weyl commutation relation $D X - X D = 1$ in
$\mathrm{End}_R(R\llbracket X \rrbracket)$ over any commutative ring $R$. -/
theorem psDeriv_mul_psMulX_sub : psDeriv R * psMulX R - psMulX R * psDeriv R = 1 := by
  ext f n
  have hleib := (PowerSeries.derivative (R := R)).leibniz PowerSeries.X f
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, psMulX_apply, psDeriv_apply,
    one_apply_eq_self]
  rw [hleib, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_sub_cancel_left]

/-- The Euler operator $X D$ multiplies the $k$-th coefficient of $f \in R\llbracket X \rrbracket$
by $k$. -/
theorem coeff_psEuler (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (psEuler R f) = (k : R) * PowerSeries.coeff k f := by
  cases k with
  | zero => simp [psEuler_apply]
  | succ n =>
    rw [psEuler_apply, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ,
      mul_comm]

private lemma coeff_psEuler_pow (m : ℕ) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k ((psEuler R ^ m) f) = (k : R) ^ m * PowerSeries.coeff k f := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, coeff_psEuler, ih, pow_succ', mul_assoc]

/-- Any polynomial $p(X D)$ in the Euler operator acts coefficientwise on
$f \in R\llbracket X \rrbracket$ by multiplying the $k$-th coefficient by $p(k)$. -/
theorem coeff_aeval_psEuler (p : R[X]) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k ((Polynomial.aeval (psEuler R) p) f) =
      p.eval (k : R) * PowerSeries.coeff k f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, eval_add, add_mul]
  | monomial m c =>
    rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, LinearMap.smul_apply,
      PowerSeries.coeff_smul, coeff_psEuler_pow, smul_eq_mul, mul_assoc]

/-- Any polynomial $p(X D + c)$ in the scalar-shifted Euler operator multiplies the $k$-th
coefficient of $f \in R\llbracket X \rrbracket$ by $p(k + c)$. -/
theorem coeff_aeval_psEuler_add (c : R) (p : R[X]) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k
        ((Polynomial.aeval (psEuler R + algebraMap R (Module.End R R⟦X⟧) c) p) f) =
      p.eval ((k : R) + c) * PowerSeries.coeff k f := by
  rw [← aeval_comp_X_add_C, coeff_aeval_psEuler, eval_comp, eval_add, eval_X, eval_C]

/-- Evaluating $p(X D)$ on the geometric series $\sum_{n=0}^{\infty} X^n \in
R\llbracket X \rrbracket$ extracts the polynomial values $p(k)$ as coefficients over any
commutative ring $R$. -/
theorem coeff_aeval_psEuler_ones (p : R[X]) (k : ℕ) :
    PowerSeries.coeff k ((Polynomial.aeval (psEuler R) p) (PowerSeries.mk fun _ ↦ (1 : R))) =
      p.eval (k : R) := by
  rw [coeff_aeval_psEuler, PowerSeries.coeff_mk, mul_one]

/-- Coefficient formula for $(X D)_{m, \lambda} f$ in $R\llbracket X \rrbracket$. -/
theorem coeff_algDegDescFactorial_psEuler (lam : R) (m : ℕ) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k ((algDegDescFactorial lam (psEuler R) m) f) =
      degenerateDescFactorial lam (k : R) m * PowerSeries.coeff k f := by
  rw [algDegDescFactorial_def, coeff_aeval_psEuler, eval_degenerateDescPochhammer]

/-- Coefficient formula for $(X D + c)_{m, \lambda} f$ in $R\llbracket X \rrbracket$. -/
theorem coeff_algDegDescFactorial_psEuler_add (lam c : R) (m : ℕ) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k
        ((algDegDescFactorial lam (psEuler R + algebraMap R (Module.End R R⟦X⟧) c) m) f) =
      degenerateDescFactorial lam ((k : R) + c) m * PowerSeries.coeff k f := by
  rw [algDegDescFactorial_def, coeff_aeval_psEuler_add, eval_degenerateDescPochhammer]

/-- Coefficient formula for $(X D + r)_{m, \lambda} f$ ($r \in \mathbb{N}$) in
$R\llbracket X \rrbracket$. -/
theorem coeff_algDegDescFactorial_psEuler_add_natCast (lam : R) (r m : ℕ) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k
        ((algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) m) f) =
      degenerateDescFactorial lam ((k : R) + (r : R)) m * PowerSeries.coeff k f := by
  have hcast : (r : Module.End R R⟦X⟧) = algebraMap R (Module.End R R⟦X⟧) (r : R) :=
    (map_natCast (algebraMap R (Module.End R R⟦X⟧)) r).symm
  rw [hcast, coeff_algDegDescFactorial_psEuler_add]

/-- Operator identity $X^l D^l = (X D)^{\underline{l}}$ in
$\mathrm{End}_R(R\llbracket X \rrbracket)$. -/
theorem psMulX_pow_mul_psDeriv_pow_eq_aeval (l : ℕ) :
    psMulX R ^ l * psDeriv R ^ l = Polynomial.aeval (psEuler R) (descPochhammer R l) :=
  (aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow (psDeriv_mul_psMulX_sub R) l).symm

/-- Coefficient formula $\mathrm{coeff}_k(X^l D^l f) = k^{\underline{l}} \mathrm{coeff}_k(f)$ in
$R\llbracket X \rrbracket$. -/
theorem coeff_X_pow_mul_psDeriv_pow (l k : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff k (PowerSeries.X ^ l * (psDeriv R ^ l) f) =
      (descPochhammer R l).eval (k : R) * PowerSeries.coeff k f := by
  rw [← psMulX_pow_apply, ← mul_apply_eq_comp, psMulX_pow_mul_psDeriv_pow_eq_aeval,
    coeff_aeval_psEuler]

private lemma coeff_add_X_pow_mul (l k : ℕ) (g : R⟦X⟧) :
    PowerSeries.coeff (k + l) (PowerSeries.X ^ l * g) = PowerSeries.coeff k g := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih]

/-- Coefficient formula $\mathrm{coeff}_k(D^l f) = (k + l)^{\underline{l}}
\mathrm{coeff}_{k + l}(f)$ for iterated formal derivatives in $R\llbracket X \rrbracket$. -/
theorem coeff_psDeriv_pow (l k : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff k ((psDeriv R ^ l) f) =
      (descPochhammer R l).eval ((k + l : ℕ) : R) * PowerSeries.coeff (k + l) f := by
  rw [← coeff_add_X_pow_mul l k ((psDeriv R ^ l) f), coeff_X_pow_mul_psDeriv_pow]

/-- Formal differential operator intertwining $X^r (X D + r)_{n, \lambda} = (X D)_{n, \lambda} X^r$
in $\mathrm{End}_R(R\llbracket X \rrbracket)$ over any commutative ring $R$. -/
theorem psMulX_pow_mul_algDegDescFactorial_psEuler_add (lam : R) (r n : ℕ) :
    psMulX R ^ r * algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) n =
      algDegDescFactorial lam (psEuler R) n * psMulX R ^ r :=
  create_pow_mul_algDegDescFactorial_number_add (psDeriv_mul_psMulX_sub R) lam r n

/-- Pointwise power-series intertwining $X^r \cdot (X D + r)_{n, \lambda} f =
(X D)_{n, \lambda} (X^r f)$ in $R\llbracket X \rrbracket$. -/
theorem X_pow_mul_algDegDescFactorial_psEuler_add_apply (lam : R) (r n : ℕ) (f : R⟦X⟧) :
    PowerSeries.X ^ r * (algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) n) f =
      (algDegDescFactorial lam (psEuler R) n) (PowerSeries.X ^ r * f) := by
  have h := LinearMap.congr_fun (psMulX_pow_mul_algDegDescFactorial_psEuler_add lam r n) f
  simpa only [mul_apply_eq_comp, psMulX_pow_apply] using h

variable (R) in
/-- Formal Euler-operator normal ordering $(X D)^k = \sum_{l=0}^{k} S_2(k, l) X^l D^l$ in
$\mathrm{End}_R(R\llbracket X \rrbracket)$. -/
theorem psEuler_pow_eq_sum_stirlingSecond (k : ℕ) :
    psEuler R ^ k =
      ∑ l ∈ Finset.range (k + 1), (k.stirlingSecond l : R) • (psMulX R ^ l * psDeriv R ^ l) :=
  number_pow_eq_sum_stirlingSecond (psDeriv_mul_psMulX_sub R) k

/-- Formal Euler-operator degenerate normal ordering
$(X D)_{k, \lambda} = \sum_{l=0}^{k} S_{2, \lambda}(k, l) X^l D^l$ in
$\mathrm{End}_R(R\llbracket X \rrbracket)$. -/
theorem algDegDescFactorial_psEuler_eq_sum_degenerateStirlingSecond (lam : R) (k : ℕ) :
    algDegDescFactorial lam (psEuler R) k =
      ∑ l ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k l • (psMulX R ^ l * psDeriv R ^ l) :=
  algDegDescFactorial_number_eq_sum_degenerateStirlingSecond (psDeriv_mul_psMulX_sub R) lam k

/-- Formal Euler-operator factorization
$(X D)(X D + r - 1)_{k, \lambda} = X (X D + r)_{k, \lambda} D$ in
$\mathrm{End}_R(R\llbracket X \rrbracket)$. -/
theorem psEuler_mul_algDegDescFactorial_psEuler_add_sub_one (lam : R) (r k : ℕ) :
    psEuler R * algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧) - 1) k =
      psMulX R * algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) k * psDeriv R :=
  number_mul_algDegDescFactorial_add_sub_one (psDeriv_mul_psMulX_sub R) lam r k

end PowerSeriesRealization

end Papers.arxiv_2207_09997
