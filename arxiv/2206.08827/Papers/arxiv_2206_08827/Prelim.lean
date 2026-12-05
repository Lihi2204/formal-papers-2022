module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saikat Panja and Sachchidanand Prasad, "The image of polynomials and Waring type problems on
upper triangular matrix algebras", arXiv:2206.08827, https://arxiv.org/abs/2206.08827, Journal of
Algebra (2023), DOI https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.PolynomialIdentity.Defs.FreePoly
public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Basic
public import PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Conjectures
public import PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Drensky
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Preliminaries on Polynomial Maps over Upper Triangular Matrix Algebras

Foundational definitions, order invariants, examples, and multivariate polynomial nonvanishing
lemmas for `Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on upper
triangular matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), all
scoped inside `namespace Papers.arxiv_2206_08827`:

1. **Zero-constant-term free polynomials (`sec_prelim.tex`)**:
   - `HasZeroConstTerm` with `_def`, `_iff`, `@[simp]` algebraic closure API, constant evaluation
     `lift_zero_eq_wordCoeff_one`, and positive-word expansion `eq_sum_positive_words`.
   - Monotone identity inheritance along upper-triangular matrix sizes via
     `Matrix.satisfiesPoly_upperTriangular_of_le`.
2. **Order of a polynomial and degree-four commutator square (`sec_prelim.tex`)**:
   - `HasPolyOrder` (`_def`, `_iff`, `hasPolyOrder_zero_iff`, `hasPolyOrder_succ_iff`),
     `HasPolyOrder.satisfiesPoly_of_le`, `HasPolyOrder.not_satisfiesPoly_of_lt`, and
     `HasPolyOrder.unique`.
   - `commutatorSqPoly`, `satisfiesPoly_commutatorSqPoly_upperTriangular_two`,
     `not_satisfiesPoly_commutatorSqPoly_upperTriangular_three`, `hasPolyOrder_commutatorSqPoly`,
     and the characteristic-`2`/`3` discrepancy check for the displayed $3 \times 3$ matrices
     (`displayed_commutatorSq_eval_eq_neg_six`, `displayed_commutatorSq_eval_zero_zmod_two_three`).
   - Example of $T_4(K)^{(2)}$ (`mem_upperTriangularFilter_four_two_iff`) and Drensky's theorem
     corollary on `T_m(K)`.
3. **Core polynomial evaluation lemmas (`sec_prelim.tex`, `sec_proof_for_4.tex`,
   `sec_poly_and_power.tex`)**:
   - `exists_lift_eq_of_hasZeroConstTerm_of_not_satisfiesPoly_one`: surjectivity onto `K` over
     algebraically closed fields when order is `0`.
   - `exists_forall_inj_eval_ne_zero_finset`, `exists_forall_perm_eval_ne_zero`, and
     `exists_eval_ne_zero_three`: simultaneous nonvanishing over infinite fields.

## Main declarations

- `Papers.arxiv_2206_08827.polyImage_eq_singleton_zero_iff`
- `Papers.arxiv_2206_08827.eq_sum_positive_words`
- `Papers.arxiv_2206_08827.commutatorSqPoly`,
  `Papers.arxiv_2206_08827.hasPolyOrder_commutatorSqPoly`,
  `Papers.arxiv_2206_08827.not_satisfiesPoly_commutatorSqPoly_upperTriangular_three`,
  `Papers.arxiv_2206_08827.displayed_commutatorSq_eval_zero_zmod_two_three`
- `Papers.arxiv_2206_08827.exists_lift_eq_of_hasZeroConstTerm_of_not_satisfiesPoly_one`
- `Papers.arxiv_2206_08827.exists_eval_ne_zero_three`,
  `Papers.arxiv_2206_08827.exists_forall_perm_eval_ne_zero`,
  `Papers.arxiv_2206_08827.exists_forall_inj_eval_ne_zero_finset`

## Source correspondence

- `sec_intro.tex` (Conjectures 1 and 2, lines 40–50): canonical conjectures in
  `PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Conjectures`
  (`Algebra.LvovKaplanskyConjecture`, `Algebra.FagundesDeMelloConjecture`).
- `sec_prelim.tex` (lines 6–88, Theorem 5.4 of Drensky):
  `HasZeroConstTerm`, `eq_sum_positive_words`, `mem_upperTriangularFilter_four_two_iff`,
  `HasPolyOrder`, `commutatorSqPoly`, `hasPolyOrder_commutatorSqPoly`, and
  `Algebra.tIdeal_upperTriangular_nat_eq_tIdealSpan`.
- `sec_proof_for_4.tex` (`\label{lem:polyNonZero}`, lines 293–310): `exists_eval_ne_zero_three`.
- `sec_poly_and_power.tex` (`\label{prop:ifOneNonzeroThenManynonzero}`, lines 363–373):
  `exists_forall_perm_eval_ne_zero`, `exists_forall_inj_eval_ne_zero_finset`.

## Formalization notes

In `sec_prelim.tex` (lines 35–51), the displayed $3 \times 3$ matrices intended to witness
$(x_1 x_2 - x_2 x_1)^2 \notin \mathrm{Id}(T_3(K))$ evaluate to $-6 E_{13}$, which vanishes in
characteristics $2$ and $3$; we verify this explicitly and use $E_{01} + E_{12}$ and $E_{11}$
(yielding $-E_{02} \neq 0$) to prove `\label{eg:order2}` over every field.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra Algebra

/-! ### 1. Upper-triangular carrier abbreviation and polynomial evaluation image -/

/-- The algebra `T_m(R)` of `m × m` upper-triangular matrices over a commutative semiring `R`. -/
abbrev UpperTriangularAlg (R : Type*) [CommSemiring R] (m : ℕ) :=
  Matrix.blockTriangularSubalgebra R R (_root_.id : Fin m → Fin m)

/-- The evaluation image `p(T_m(R)) = { FreeAlgebra.lift R u p | u : Fin n → T_m(R) }` of a
noncommutative polynomial `p : FreeAlgebra R (Fin n)` on `T_m(R)`. -/
@[expose] def polyImage {R : Type*} [CommSemiring R] {n : ℕ} (m : ℕ) (p : FreeAlgebra R (Fin n)) :
    Set (UpperTriangularAlg R m) :=
  Set.range fun u : Fin n → UpperTriangularAlg R m ↦ FreeAlgebra.lift R u p

/-- Definitional unfolding of `polyImage`. -/
theorem polyImage_def {R : Type*} [CommSemiring R] {n : ℕ} (m : ℕ) (p : FreeAlgebra R (Fin n)) :
    polyImage m p = Set.range fun u : Fin n → UpperTriangularAlg R m ↦ FreeAlgebra.lift R u p := by
  rfl

/-- Membership characterization for `polyImage`. -/
@[grind =]
theorem mem_polyImage_iff {R : Type*} [CommSemiring R] {n : ℕ} {m : ℕ}
    {p : FreeAlgebra R (Fin n)} {X : UpperTriangularAlg R m} :
    X ∈ polyImage m p ↔ ∃ u : Fin n → UpperTriangularAlg R m, FreeAlgebra.lift R u p = X := by
  exact Iff.rfl

/-- `p(T_m(R)) = {0}` if and only if `p` is a polynomial identity of `T_m(R)`. -/
theorem polyImage_eq_singleton_zero_iff {R : Type*} [CommSemiring R] {n m : ℕ}
    {p : FreeAlgebra R (Fin n)} :
    polyImage m p = {0} ↔ SatisfiesPoly R (UpperTriangularAlg R m) p := by
  rw [satisfiesPoly_iff, Set.ext_iff]
  constructor
  · intro h u
    exact (h (FreeAlgebra.lift R u p)).mp ⟨u, rfl⟩
  · intro h X
    simp only [mem_polyImage_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ h u, fun hX ↦ ⟨0, h 0 ▸ hX.symm⟩⟩

/-! ### 2. Zero-constant-term polynomials and monotone upper-triangular identities -/

section HasZeroConstTerm

variable {R X : Type*} [CommSemiring R]

/-- A noncommutative polynomial `p : FreeAlgebra R X` has **zero constant term** if the coefficient
of the empty word `1 : FreeMonoid X` in `p` vanishes. -/
def HasZeroConstTerm (p : FreeAlgebra R X) : Prop :=
  wordCoeff p 1 = 0

/-- Definitional equality expanding `HasZeroConstTerm`. -/
theorem hasZeroConstTerm_def (p : FreeAlgebra R X) :
    HasZeroConstTerm p = (wordCoeff p 1 = 0) := by
  rfl

/-- Characterization of `HasZeroConstTerm` as vanishing of `wordCoeff p 1`. -/
@[grind =]
theorem hasZeroConstTerm_iff {p : FreeAlgebra R X} :
    HasZeroConstTerm p ↔ wordCoeff p 1 = 0 := by
  exact Iff.rfl

private lemma freeMonoid_mul_eq_one_iff {u v : FreeMonoid X} :
    u * v = (1 : FreeMonoid X) ↔ u = 1 ∧ v = 1 := by
  rw [FreeMonoid.ext_iff, FreeMonoid.ext_iff, FreeMonoid.ext_iff, FreeMonoid.toList_mul,
    FreeMonoid.toList_one, List.append_eq_nil_iff]

/-- The empty-word coefficient of a product `a * b` in `FreeAlgebra R X` is the product of the
empty-word coefficients of `a` and `b`. -/
theorem wordCoeff_mul_one (a b : FreeAlgebra R X) :
    wordCoeff (a * b) 1 = wordCoeff a 1 * wordCoeff b 1 := by
  classical
  rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_mul,
    Finsupp.sum_eq_single 1]
  · rw [Finsupp.sum_eq_single 1]
    · simp [wordCoeff_def]
    · intro v _ hv
      simp [hv]
    · intro _
      simp
  · intro u _ hu
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hne : u * v ≠ 1 := fun h ↦ hu (freeMonoid_mul_eq_one_iff.mp h).1
    simp [hne]
  · intro _
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- The zero polynomial has zero constant term. -/
@[simp]
theorem hasZeroConstTerm_zero : HasZeroConstTerm (0 : FreeAlgebra R X) := by
  rw [hasZeroConstTerm_iff, wordCoeff_zero]

/-- A scalar `algebraMap R (FreeAlgebra R X) r` has zero constant term iff `r = 0`. -/
@[simp]
theorem hasZeroConstTerm_algebraMap (r : R) :
    HasZeroConstTerm (algebraMap R (FreeAlgebra R X) r) ↔ r = 0 := by
  rw [hasZeroConstTerm_iff, wordCoeff_algebraMap_one]

/-- Over a nontrivial semiring `R`, `1 : FreeAlgebra R X` does not have zero constant term. -/
theorem not_hasZeroConstTerm_one [Nontrivial R] : ¬ HasZeroConstTerm (1 : FreeAlgebra R X) := by
  rw [hasZeroConstTerm_iff, wordCoeff_one_one]
  exact one_ne_zero

/-- Every generator `FreeAlgebra.ι R x` has zero constant term. -/
@[simp]
theorem hasZeroConstTerm_ι (x : X) : HasZeroConstTerm (FreeAlgebra.ι R x) := by
  classical
  rw [hasZeroConstTerm_iff, wordCoeff_ι]
  simp

/-- Sums of polynomials with zero constant term have zero constant term. -/
@[simp]
theorem HasZeroConstTerm.add {p q : FreeAlgebra R X} (hp : HasZeroConstTerm p)
    (hq : HasZeroConstTerm q) : HasZeroConstTerm (p + q) := by
  rw [hasZeroConstTerm_iff, wordCoeff_add, hp, hq, add_zero]

/-- Scalar multiples of polynomials with zero constant term have zero constant term. -/
@[simp]
theorem HasZeroConstTerm.smul (r : R) {p : FreeAlgebra R X} (hp : HasZeroConstTerm p) :
    HasZeroConstTerm (r • p) := by
  rw [hasZeroConstTerm_iff, wordCoeff_smul, hp, smul_zero]

/-- Left multiples of a polynomial with zero constant term have zero constant term. -/
@[simp]
theorem HasZeroConstTerm.mul_left (q : FreeAlgebra R X) {p : FreeAlgebra R X}
    (hp : HasZeroConstTerm p) : HasZeroConstTerm (q * p) := by
  rw [hasZeroConstTerm_iff, wordCoeff_mul_one, hp, mul_zero]

/-- Right multiples of a polynomial with zero constant term have zero constant term. -/
@[simp]
theorem HasZeroConstTerm.mul_right {p : FreeAlgebra R X} (hp : HasZeroConstTerm p)
    (q : FreeAlgebra R X) : HasZeroConstTerm (p * q) := by
  rw [hasZeroConstTerm_iff, wordCoeff_mul_one, hp, zero_mul]

/-- Positive powers of a polynomial with zero constant term have zero constant term. -/
theorem HasZeroConstTerm.pow {p : FreeAlgebra R X} (hp : HasZeroConstTerm p) {k : ℕ}
    (hk : 1 ≤ k) : HasZeroConstTerm (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ]
  exact hp.mul_left _

/-- Evaluating `p : FreeAlgebra R X` at the zero tuple `0 : X → R` extracts `wordCoeff p 1`. -/
theorem lift_zero_eq_wordCoeff_one (p : FreeAlgebra R X) :
    FreeAlgebra.lift R (0 : X → R) p = wordCoeff p 1 := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x =>
    classical
    simp [wordCoeff_ι]
  | mul a b ha hb => rw [map_mul, ha, hb, wordCoeff_mul_one]
  | add a b ha hb => rw [map_add, ha, hb, wordCoeff_add]

/-- A polynomial `p : FreeAlgebra R X` has zero constant term iff `lift R 0 p = 0`. -/
theorem hasZeroConstTerm_iff_lift_zero {p : FreeAlgebra R X} :
    HasZeroConstTerm p ↔ FreeAlgebra.lift R (0 : X → R) p = 0 := by
  rw [hasZeroConstTerm_iff, lift_zero_eq_wordCoeff_one]

/-- Evaluating a zero-constant-term polynomial at `0 : X → A` in any `R`-algebra `A` yields `0`. -/
theorem lift_zero_of_hasZeroConstTerm {A : Type*} [Semiring A] [Algebra R A]
    {p : FreeAlgebra R X} (hp : HasZeroConstTerm p) :
    FreeAlgebra.lift R (0 : X → A) p = 0 := by
  have hcomp : FreeAlgebra.lift R (0 : X → A) =
      (Algebra.ofId R A).comp (FreeAlgebra.lift R (0 : X → R)) := by
    ext x
    simp
  rw [hcomp, AlgHom.comp_apply, hasZeroConstTerm_iff_lift_zero.mp hp, map_zero]

/-- Every polynomial `p : FreeAlgebra R X` with zero constant term is an `R`-linear combination of
nonempty generator words `(l.map (FreeAlgebra.ι R)).prod` (`1 ≤ l.length`). -/
theorem eq_sum_positive_words {p : FreeAlgebra R X} (hp : HasZeroConstTerm p) :
    ∃ (S : Finset (List X)) (c : List X → R),
      (∀ l ∈ S, 1 ≤ l.length) ∧
        p = ∑ l ∈ S, c l • (l.map (FreeAlgebra.ι R)).prod := by
  classical
  let m : MonoidAlgebra R (FreeMonoid X) := equivMonoidAlgebraFreeMonoid p
  refine ⟨m.coeff.support.image FreeMonoid.toList,
    fun l ↦ wordCoeff p (FreeMonoid.ofList l), ?_, ?_⟩
  · intro l hl
    obtain ⟨w, hw_supp, rfl⟩ := Finset.mem_image.mp hl
    have hw_ne : w ≠ 1 := by
      rintro rfl
      have hcoeff : wordCoeff p 1 ≠ 0 := by
        simpa [m, wordCoeff_def] using Finsupp.mem_support_iff.mp hw_supp
      exact hcoeff hp
    have hnil : w.toList ≠ [] := fun hnil ↦
      hw_ne (FreeMonoid.ext (by simpa using hnil))
    exact List.length_pos_iff.mpr hnil
  · rw [Finset.sum_image (fun u _ v _ huv ↦ FreeMonoid.ext huv)]
    apply equivMonoidAlgebraFreeMonoid.injective
    apply MonoidAlgebra.coeff_inj.mp
    rw [map_sum]
    change m.coeff = (∑ w ∈ m.coeff.support,
      equivMonoidAlgebraFreeMonoid
        (wordCoeff p (FreeMonoid.ofList w.toList) • (w.toList.map (FreeAlgebra.ι R)).prod)).coeff
    have hterm (w : FreeMonoid X) :
        (equivMonoidAlgebraFreeMonoid
            (wordCoeff p (FreeMonoid.ofList w.toList) •
              (w.toList.map (FreeAlgebra.ι R)).prod)).coeff =
          Finsupp.single w (m.coeff w) := by
      rw [map_smul, equivMonoidAlgebraFreeMonoid_list_prod_map_ι, FreeMonoid.ofList_toList,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one, wordCoeff_def]
      rfl
    have hsum : (∑ w ∈ m.coeff.support,
        equivMonoidAlgebraFreeMonoid
          (wordCoeff p (FreeMonoid.ofList w.toList) •
            (w.toList.map (FreeAlgebra.ι R)).prod)).coeff =
        ∑ w ∈ m.coeff.support, Finsupp.single w (m.coeff w) := by
      rw [MonoidAlgebra.coeff_sum]
      exact Finset.sum_congr rfl fun w _ ↦ hterm w
    rw [hsum]
    exact (Finsupp.sum_single m.coeff).symm

end HasZeroConstTerm

section HasZeroConstTermRing

variable {R X : Type*} [CommRing R]

/-- Over a commutative ring, `-p` has zero constant term if and only if `p` does. -/
@[simp]
theorem hasZeroConstTerm_neg {p : FreeAlgebra R X} :
    HasZeroConstTerm (-p) ↔ HasZeroConstTerm p := by
  rw [hasZeroConstTerm_iff, hasZeroConstTerm_iff, wordCoeff_neg, neg_eq_zero]

/-- Differences of polynomials with zero constant term have zero constant term. -/
@[simp]
theorem HasZeroConstTerm.sub {p q : FreeAlgebra R X} (hp : HasZeroConstTerm p)
    (hq : HasZeroConstTerm q) : HasZeroConstTerm (p - q) := by
  rw [hasZeroConstTerm_iff, wordCoeff_sub, hp, hq, sub_zero]

/-- **Monotone chain of upper-triangular polynomial identities**: for `m ≤ m'`, if a
zero-constant-term polynomial `p` is a polynomial identity of `T_{m'}(R)`, then `p` is also a
polynomial identity of `T_m(R)`. -/
theorem satisfiesPoly_upperTriangular_of_le_of_hasZeroConstTerm
    {m m' : ℕ} (hmm' : m ≤ m') {p : FreeAlgebra R X} (hp : HasZeroConstTerm p)
    (hsat : SatisfiesPoly R (UpperTriangularAlg R m') p) :
    SatisfiesPoly R (UpperTriangularAlg R m) p :=
  Matrix.satisfiesPoly_upperTriangular_of_le hmm' hp hsat

end HasZeroConstTermRing

/-! ### 3. Order of a polynomial, filtration example, and commutator-square example -/

/-- Explicit description of `T_4(K)^{(2)}`: a matrix in `T_4(K)` lies in `upperTriangularFilter K
4 2` if and only if it is a scalar multiple of the top-right matrix unit `E_{0, 3}`. -/
theorem mem_upperTriangularFilter_four_two_iff {K : Type*} [CommRing K]
    (A : UpperTriangularAlg K 4) :
    A ∈ Matrix.upperTriangularFilter K 4 2 ↔
      ∃ x : K, (A : Matrix (Fin 4) (Fin 4) K) = Matrix.single (0 : Fin 4) (3 : Fin 4) x := by
  rw [Matrix.mem_upperTriangularFilter_iff]
  constructor
  · intro hA
    refine ⟨(A : Matrix (Fin 4) (Fin 4) K) 0 3, ?_⟩
    ext i j
    by_cases h03 : i = 0 ∧ j = 3
    · rcases h03 with ⟨rfl, rfl⟩
      simp
    · have h03' : ¬ (0 = i ∧ 3 = j) := fun h ↦ h03 ⟨h.1.symm, h.2.symm⟩
      rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h03']
      exact hA i j (by omega)
  · rintro ⟨x, hx⟩ i j hij
    rw [hx, Matrix.single_apply]
    split_ifs with h
    · exfalso
      rcases h with ⟨rfl, rfl⟩
      omega
    · rfl

/-- The canonical `R`-algebra isomorphism `T_1(R) ≃ₐ[R] R` extracting the `(0, 0)` entry. -/
def upperTriangularOneAlgEquiv (R : Type*) [CommSemiring R] :
    UpperTriangularAlg R 1 ≃ₐ[R] R where
  toFun A := (A : Matrix (Fin 1) (Fin 1) R) 0 0
  invFun a := ⟨Matrix.of fun _ _ ↦ a, fun i j hij ↦
    absurd hij (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl _)⟩
  left_inv A := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' A B := by
    change ((A : Matrix (Fin 1) (Fin 1) R) * (B : Matrix (Fin 1) (Fin 1) R)) 0 0 = _
    simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by
    change (algebraMap R (Matrix (Fin 1) (Fin 1) R) r) 0 0 = r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]

/-- Evaluation of `upperTriangularOneAlgEquiv` extracts the `(0, 0)` entry. -/
@[simp, grind =]
theorem upperTriangularOneAlgEquiv_apply {R : Type*} [CommSemiring R]
    (A : UpperTriangularAlg R 1) :
    upperTriangularOneAlgEquiv R A = (A : Matrix (Fin 1) (Fin 1) R) 0 0 := by
  rfl

/-- Inverse of `upperTriangularOneAlgEquiv` forms the `1 × 1` matrix with entry `a`. -/
@[simp, grind =]
theorem upperTriangularOneAlgEquiv_symm_apply {R : Type*} [CommSemiring R] (a : R)
    (i j : Fin 1) :
    ((upperTriangularOneAlgEquiv R).symm a : Matrix (Fin 1) (Fin 1) R) i j = a := by
  rfl

/-- `T_1(R)` satisfies a polynomial `p` if and only if `R` satisfies `p`. -/
theorem satisfiesPoly_upperTriangular_one_iff {R X : Type*} [CommSemiring R]
    {p : FreeAlgebra R X} :
    SatisfiesPoly R (UpperTriangularAlg R 1) p ↔ SatisfiesPoly R R p :=
  (upperTriangularOneAlgEquiv R).satisfiesPoly_iff

/-- A noncommutative polynomial `p : FreeAlgebra K (Fin n)` over a field `K` has **order** `t` if
either `t = 0` and `p` does not vanish identically on `T_1(K) ≃ K`, or `1 ≤ t`, `p` is a
polynomial identity of `T_t(K)`, and `p` is not a polynomial identity of `T_{t+1}(K)`. -/
@[expose]
def HasPolyOrder (K : Type*) [Field K] {n : ℕ} (p : FreeAlgebra K (Fin n)) (t : ℕ) : Prop :=
  (t = 0 ∧ ¬ SatisfiesPoly K (UpperTriangularAlg K 1) p) ∨
    (1 ≤ t ∧
      SatisfiesPoly K (UpperTriangularAlg K t) p ∧
      ¬ SatisfiesPoly K (UpperTriangularAlg K (t + 1)) p)

/-- Definitional equality expanding `HasPolyOrder`. -/
theorem hasPolyOrder_def (K : Type*) [Field K] {n : ℕ} (p : FreeAlgebra K (Fin n)) (t : ℕ) :
    HasPolyOrder K p t =
      ((t = 0 ∧ ¬ SatisfiesPoly K (UpperTriangularAlg K 1) p) ∨
        (1 ≤ t ∧
          SatisfiesPoly K (UpperTriangularAlg K t) p ∧
          ¬ SatisfiesPoly K (UpperTriangularAlg K (t + 1)) p)) := by
  rfl

/-- Unfolding characterization of `HasPolyOrder`. -/
theorem hasPolyOrder_iff {K : Type*} [Field K] {n : ℕ} {p : FreeAlgebra K (Fin n)} {t : ℕ} :
    HasPolyOrder K p t ↔
      (t = 0 ∧ ¬ SatisfiesPoly K (UpperTriangularAlg K 1) p) ∨
        (1 ≤ t ∧
          SatisfiesPoly K (UpperTriangularAlg K t) p ∧
          ¬ SatisfiesPoly K (UpperTriangularAlg K (t + 1)) p) := by
  rfl

/-- A polynomial has order `0` if and only if it is not a polynomial identity of `T_1(K)`. -/
@[simp]
theorem hasPolyOrder_zero_iff {K : Type*} [Field K] {n : ℕ} {p : FreeAlgebra K (Fin n)} :
    HasPolyOrder K p 0 ↔ ¬ SatisfiesPoly K (UpperTriangularAlg K 1) p := by
  simp [HasPolyOrder]

/-- A polynomial has order `0` if and only if it takes a nonzero value on `K^n`. -/
theorem hasPolyOrder_zero_iff_exists_lift_ne_zero {K : Type*} [Field K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} :
    HasPolyOrder K p 0 ↔ ∃ v : Fin n → K, FreeAlgebra.lift K v p ≠ 0 := by
  rw [hasPolyOrder_zero_iff, satisfiesPoly_upperTriangular_one_iff, satisfiesPoly_iff]
  push Not
  rfl

/-- A polynomial has positive order `t + 1` if and only if it is a polynomial identity of
`T_{t+1}(K)` and not of `T_{t+2}(K)`. -/
theorem hasPolyOrder_succ_iff {K : Type*} [Field K] {n t : ℕ} {p : FreeAlgebra K (Fin n)} :
    HasPolyOrder K p (t + 1) ↔
      SatisfiesPoly K (UpperTriangularAlg K (t + 1)) p ∧
      ¬ SatisfiesPoly K (UpperTriangularAlg K (t + 2)) p := by
  simp [HasPolyOrder]

/-- If a zero-constant-term polynomial `p` has positive order `t ≥ 1`, then it is a polynomial
identity of `T_k(K)` for every `k ≤ t`. -/
theorem HasPolyOrder.satisfiesPoly_of_le {K : Type*} [Field K] {n t k : ℕ}
    {p : FreeAlgebra K (Fin n)} (hord : HasPolyOrder K p t) (hp : HasZeroConstTerm p)
    (ht : 1 ≤ t) (hkt : k ≤ t) :
    SatisfiesPoly K (UpperTriangularAlg K k) p := by
  rcases hord with ⟨rfl, _⟩ | ⟨_, hsat, _⟩
  · omega
  · exact satisfiesPoly_upperTriangular_of_le_of_hasZeroConstTerm hkt hp hsat

/-- If a zero-constant-term polynomial `p` has order `t`, then it is not a polynomial identity of
`T_k(K)` for any `k > t`. -/
theorem HasPolyOrder.not_satisfiesPoly_of_lt {K : Type*} [Field K] {n t k : ℕ}
    {p : FreeAlgebra K (Fin n)} (hord : HasPolyOrder K p t) (hp : HasZeroConstTerm p)
    (htk : t < k) :
    ¬ SatisfiesPoly K (UpperTriangularAlg K k) p := by
  intro hsat
  rcases hord with ⟨rfl, hnot⟩ | ⟨_, _, hnot⟩
  · exact hnot (satisfiesPoly_upperTriangular_of_le_of_hasZeroConstTerm htk hp hsat)
  · exact hnot (satisfiesPoly_upperTriangular_of_le_of_hasZeroConstTerm htk hp hsat)

/-- Uniqueness of polynomial order for polynomials with zero constant term. -/
theorem HasPolyOrder.unique {K : Type*} [Field K] {n t₁ t₂ : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (h₁ : HasPolyOrder K p t₁) (h₂ : HasPolyOrder K p t₂) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    rcases h₂ with ⟨rfl, _⟩ | ⟨_, hsat, _⟩
    · omega
    · exact h₁.not_satisfiesPoly_of_lt hp hlt hsat
  · rfl
  · exfalso
    rcases h₁ with ⟨rfl, _⟩ | ⟨_, hsat, _⟩
    · omega
    · exact h₂.not_satisfiesPoly_of_lt hp hgt hsat

/-- The commutator-square polynomial `(X_0 X_1 - X_1 X_0)^2` in `FreeAlgebra K (Fin 2)`. -/
def commutatorSqPoly (K : Type*) [CommRing K] : FreeAlgebra K (Fin 2) :=
  (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) ^ 2

/-- Definitional unfolding of `commutatorSqPoly`. -/
theorem commutatorSqPoly_def (K : Type*) [CommRing K] :
    commutatorSqPoly K =
      (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) ^ 2 := by
  rfl

/-- Evaluating `commutatorSqPoly K` at `v : Fin 2 → A` yields `(v 0 * v 1 - v 1 * v 0) ^ 2`. -/
@[simp, grind =]
theorem lift_commutatorSqPoly {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (v : Fin 2 → A) :
    FreeAlgebra.lift K v (commutatorSqPoly K) = (v 0 * v 1 - v 1 * v 0) ^ 2 := by
  simp [commutatorSqPoly]

/-- The commutator-square polynomial `commutatorSqPoly K` has zero constant term. -/
theorem hasZeroConstTerm_commutatorSqPoly (K : Type*) [CommRing K] :
    HasZeroConstTerm (commutatorSqPoly K) := by
  rw [commutatorSqPoly_def]
  exact (((hasZeroConstTerm_ι 1).mul_left _).sub ((hasZeroConstTerm_ι 0).mul_left _)).pow
    (by decide)

/-- Over any commutative ring `K`, `T_2(K)` satisfies `(X_0 X_1 - X_1 X_0)^2`. -/
theorem satisfiesPoly_commutatorSqPoly_upperTriangular_two (K : Type*) [CommRing K] :
    SatisfiesPoly K (UpperTriangularAlg K 2) (commutatorSqPoly K) := by
  rw [satisfiesPoly_iff]
  intro v
  rw [lift_commutatorSqPoly]
  ext i j
  have hv0 : (v 0 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := (v 0).2 (by decide : (0 : Fin 2) < 1)
  have hv1 : (v 1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := (v 1).2 (by decide : (0 : Fin 2) < 1)
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, hv0, hv1] <;> ring

/-- Counterexample witnessing that the specific $3 \times 3$ matrices displayed in `sec_prelim.tex`
(lines 35–51) satisfy `[u₁, u₂]^2 = -6 E_{02}`, which vanishes over every field of characteristic
`2` or `3`. -/
theorem displayed_commutatorSq_eval_eq_neg_six (K : Type*) [CommRing K] :
    let u₁ : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 2
        else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 3
        else if i = 2 ∧ j = 2 then 1 else 0
    let u₂ : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 4
        else if i = 1 ∧ j = 1 then 2 else if i = 1 ∧ j = 2 then 5
        else if i = 2 ∧ j = 2 then 1 else 0
    (u₁ * u₂ - u₂ * u₁) ^ 2 = Matrix.single (0 : Fin 3) (2 : Fin 3) (-6 : K) := by
  intro u₁ u₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u₁, u₂, sq, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- In characteristic `2` or `3` (e.g. `ZMod 2` and `ZMod 3`), the displayed matrices in
`sec_prelim.tex` lines 35–51 evaluate `(x₁ x₂ - x₂ x₁)^2` to `0`. -/
theorem displayed_commutatorSq_eval_zero_zmod_two_three :
    let check (K : Type) [CommRing K] : Prop :=
      let u₁ : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 2
          else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 3
          else if i = 2 ∧ j = 2 then 1 else 0
      let u₂ : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 4
          else if i = 1 ∧ j = 1 then 2 else if i = 1 ∧ j = 2 then 5
          else if i = 2 ∧ j = 2 then 1 else 0
      (u₁ * u₂ - u₂ * u₁) ^ 2 = 0
    check (ZMod 2) ∧ check (ZMod 3) := by
  constructor
  · change _ = 0
    rw [displayed_commutatorSq_eval_eq_neg_six (ZMod 2)]
    have h6 : (-6 : ZMod 2) = 0 := by decide
    rw [h6, Matrix.single_zero]
  · change _ = 0
    rw [displayed_commutatorSq_eval_eq_neg_six (ZMod 3)]
    have h6 : (-6 : ZMod 3) = 0 := by decide
    rw [h6, Matrix.single_zero]

/-- Over any nontrivial commutative ring `K` (in particular every field, including characteristics
`2` and `3`), `T_3(K)` does **not** satisfy `(X_0 X_1 - X_1 X_0)^2`, witnessed by
`E_{01} + E_{12}` and `E_{11}`. -/
theorem not_satisfiesPoly_commutatorSqPoly_upperTriangular_three (K : Type*) [CommRing K]
    [Nontrivial K] :
    ¬ SatisfiesPoly K (UpperTriangularAlg K 3) (commutatorSqPoly K) := by
  intro hsat
  let u₁ : UpperTriangularAlg K 3 :=
    ⟨Matrix.single (0 : Fin 3) 1 1 + Matrix.single (1 : Fin 3) 2 1,
      Matrix.BlockTriangular.add (Matrix.blockTriangular_single (by decide : (0 : Fin 3) ≤ 1) 1)
        (Matrix.blockTriangular_single (by decide : (1 : Fin 3) ≤ 2) 1)⟩
  let u₂ : UpperTriangularAlg K 3 :=
    ⟨Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : K),
      Matrix.blockTriangular_single (m := Fin 3) (b := _root_.id) (i := 1) (j := 1) le_rfl 1⟩
  have hzero := (satisfiesPoly_iff.mp hsat) ![u₁, u₂]
  rw [lift_commutatorSqPoly] at hzero
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hzero
  have h02 := congrArg (fun M : UpperTriangularAlg K 3 ↦ (M : Matrix (Fin 3) (Fin 3) K) 0 2) hzero
  have hcomm : (u₁ : Matrix (Fin 3) (Fin 3) K) * (u₂ : Matrix (Fin 3) (Fin 3) K) -
      (u₂ : Matrix (Fin 3) (Fin 3) K) * (u₁ : Matrix (Fin 3) (Fin 3) K) =
      Matrix.single (0 : Fin 3) 1 1 - Matrix.single (1 : Fin 3) 2 1 := by
    simp [u₁, u₂, add_mul, mul_add]
  have hsq : (((u₁ * u₂ - u₂ * u₁ : UpperTriangularAlg K 3) ^ 2 : UpperTriangularAlg K 3) :
      Matrix (Fin 3) (Fin 3) K) = -Matrix.single (0 : Fin 3) 2 1 := by
    simp only [SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
    rw [hcomm, sq, sub_mul, mul_sub, mul_sub]
    simp
  rw [hsq] at h02
  simp at h02

/-- Over every field `K`, the commutator-square polynomial `(X_0 X_1 - X_1 X_0)^2` has order `2`. -/
theorem hasPolyOrder_commutatorSqPoly (K : Type*) [Field K] :
    HasPolyOrder K (commutatorSqPoly K) 2 := by
  rw [hasPolyOrder_succ_iff]
  exact ⟨satisfiesPoly_commutatorSqPoly_upperTriangular_two K,
    not_satisfiesPoly_commutatorSqPoly_upperTriangular_three K⟩

/-! ### 4. Core polynomial evaluation and simultaneous nonvanishing lemmas -/

/-- Over an algebraically closed field `K`, if a zero-constant-term polynomial `p` does not vanish
identically on `T_1(K) ≃ K`, then `v ↦ FreeAlgebra.lift K v p` is surjective onto `K`. -/
theorem exists_lift_eq_of_hasZeroConstTerm_of_not_satisfiesPoly_one
    {K X : Type*} [Field K] [IsAlgClosed K] {p : FreeAlgebra K X} (hp : HasZeroConstTerm p)
    (hnot : ¬ SatisfiesPoly K (UpperTriangularAlg K 1) p) (c : K) :
    ∃ v : X → K, FreeAlgebra.lift K v p = c := by
  rw [satisfiesPoly_upperTriangular_one_iff, satisfiesPoly_iff] at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  let q : Polynomial K := FreeAlgebra.lift K (fun i ↦ Polynomial.C (v₀ i) * Polynomial.X) p
  have hq_eval (t : K) : q.eval t = FreeAlgebra.lift K (t • v₀) p := by
    have hcomp : (Polynomial.aeval t).comp
        (FreeAlgebra.lift K (fun i ↦ Polynomial.C (v₀ i) * Polynomial.X)) =
        FreeAlgebra.lift K (t • v₀) := by
      ext i
      dsimp only [Function.comp_apply]
      rw [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    simpa [q, Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun hcomp p
  have hq0 : q.eval 0 = 0 := by
    rw [hq_eval 0, zero_smul]
    exact lift_zero_of_hasZeroConstTerm hp
  have hq1 : q.eval 1 ≠ 0 := by
    rwa [hq_eval 1, one_smul]
  have hdeg : (q - Polynomial.C c).degree ≠ 0 := by
    intro hzero
    have hC := Polynomial.eq_C_of_degree_le_zero hzero.le
    have heq := congrArg (Polynomial.eval 0) hC
    have heq1 := congrArg (Polynomial.eval 1) hC
    simp only [Polynomial.eval_C] at heq heq1
    have h01 : (q - Polynomial.C c).eval 0 = (q - Polynomial.C c).eval 1 := heq.trans heq1.symm
    simp only [Polynomial.eval_sub, Polynomial.eval_C, hq0] at h01
    exact hq1 (sub_left_inj.mp h01.symm)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (q - Polynomial.C c) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, hq_eval] at ht
  exact ⟨t • v₀, ht⟩

/-- Over an infinite field `K`, given a `Finset` of nonzero multivariate polynomials
`S ⊆ MvPolynomial (Fin r × Fin n) K` and any `m : ℕ`, there exists an `m`-tuple of vectors
`v : Fin m → Fin n → K` such that every `f ∈ S` evaluates to a nonzero value along every injective
selection `σ : Fin r ↪ Fin m`. -/
theorem exists_forall_inj_eval_ne_zero_finset {K : Type*} [Field K] [Infinite K] {r n : ℕ}
    (S : Finset (MvPolynomial (Fin r × Fin n) K)) (hS : ∀ f ∈ S, f ≠ 0) (m : ℕ) :
    ∃ v : Fin m → Fin n → K, ∀ f ∈ S, ∀ σ : Fin r ↪ Fin m,
      MvPolynomial.eval (Function.uncurry (v ∘ σ)) f ≠ 0 := by
  classical
  let _ : Fintype (Fin r ↪ Fin m) := Fintype.ofFinite _
  let embVar (σ : Fin r ↪ Fin m) : Fin r × Fin n → Fin m × Fin n := fun p ↦ (σ p.1, p.2)
  have hemb_inj (σ : Fin r ↪ Fin m) : Function.Injective (embVar σ) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [embVar, Prod.mk.injEq] at h
    exact Prod.ext (σ.injective h.1) h.2
  let Q : MvPolynomial (Fin m × Fin n) K :=
    ∏ f ∈ S, ∏ σ : Fin r ↪ Fin m, MvPolynomial.rename (embVar σ) f
  have hQ : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun f hf ↦
      Finset.prod_ne_zero_iff.mpr fun σ _ ↦ ?_
    intro hzero
    exact hS f hf (MvPolynomial.rename_injective (embVar σ) (hemb_inj σ) (by simpa using hzero))
  have hex : ∃ x : Fin m × Fin n → K, MvPolynomial.eval x Q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (MvPolynomial.funext fun x ↦ by simpa using hall x)
  obtain ⟨x, hx⟩ := hex
  refine ⟨fun i j ↦ x (i, j), fun f hf σ heval ↦ hx ?_⟩
  have hrename_eval : MvPolynomial.eval x (MvPolynomial.rename (embVar σ) f) =
      MvPolynomial.eval (Function.uncurry ((fun i j ↦ x (i, j)) ∘ σ)) f := by
    rw [MvPolynomial.eval_rename]
    rfl
  have hfac : MvPolynomial.eval x (MvPolynomial.rename (embVar σ) f) = 0 :=
    hrename_eval.trans heval
  have hdvd : MvPolynomial.rename (embVar σ) f ∣ Q :=
    dvd_trans (Finset.dvd_prod_of_mem (fun τ : Fin r ↪ Fin m ↦ MvPolynomial.rename (embVar τ) f)
      (Finset.mem_univ σ))
      (Finset.dvd_prod_of_mem
        (fun g ↦ ∏ τ : Fin r ↪ Fin m, MvPolynomial.rename (embVar τ) g) hf)
  rcases hdvd with ⟨g, hg⟩
  rw [hg, map_mul, hfac, zero_mul]

/-- Over an infinite field `K`, if a polynomial `f : MvPolynomial (Fin r × Fin n) K` is nonzero at
some tuple `a : Fin r → Fin n → K`, then for any `l : ℕ` there exists a tuple
`v : Fin (r + l) → Fin n → K` such that `f` evaluates to nonzero along every permutation of
`Fin (r + l)` restricted to the first `r` coordinates. -/
theorem exists_forall_perm_eval_ne_zero {K : Type*} [Field K] [Infinite K] {r n : ℕ}
    {f : MvPolynomial (Fin r × Fin n) K}
    (hf : ∃ a : Fin r → Fin n → K, MvPolynomial.eval (Function.uncurry a) f ≠ 0) (l : ℕ) :
    ∃ v : Fin (r + l) → Fin n → K, ∀ σ : Equiv.Perm (Fin (r + l)),
      MvPolynomial.eval (Function.uncurry fun i : Fin r ↦ v (σ (Fin.castAdd l i))) f ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hf
    simp at ha
  obtain ⟨v, hv⟩ := exists_forall_inj_eval_ne_zero_finset {f} (by simpa using hf_ne) (r + l)
  refine ⟨v, fun σ ↦ ?_⟩
  let τ : Fin r ↪ Fin (r + l) := ⟨fun i ↦ σ (Fin.castAdd l i),
    σ.injective.comp (Fin.castAdd_injective r l)⟩
  exact hv f (Finset.mem_singleton_self f) τ

/-- Over an infinite field `K`, if `p : MvPolynomial (Fin 3 × Fin n) K` evaluates to nonzero at
`(a, b, d)`, then there exist `a', b', c', d' : Fin n → K` such that `p` evaluates to nonzero at
all four strictly increasing triples `(a', b', c')`, `(a', b', d')`, `(a', c', d')`, and
`(b', c', d')`. -/
theorem exists_eval_ne_zero_three {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin 3 × Fin n) K} {a b d : Fin n → K}
    (hp : MvPolynomial.eval (Function.uncurry ![a, b, d]) p ≠ 0) :
    ∃ a' b' c' d' : Fin n → K,
      MvPolynomial.eval (Function.uncurry ![a', b', c']) p ≠ 0 ∧
      MvPolynomial.eval (Function.uncurry ![a', b', d']) p ≠ 0 ∧
      MvPolynomial.eval (Function.uncurry ![a', c', d']) p ≠ 0 ∧
      MvPolynomial.eval (Function.uncurry ![b', c', d']) p ≠ 0 := by
  have hp_ne : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨v, hv⟩ := exists_forall_inj_eval_ne_zero_finset {p} (by simpa using hp_ne) 4
  refine ⟨v 0, v 1, v 2, v 3, ?_, ?_, ?_, ?_⟩
  · have hvec : ![v 0, v 1, v 2] = v ∘ (![0, 1, 2] : Fin 3 → Fin 4) := by
      ext i j; fin_cases i <;> rfl
    rw [hvec]
    exact hv p (Finset.mem_singleton_self p) ⟨![0, 1, 2], by decide⟩
  · have hvec : ![v 0, v 1, v 3] = v ∘ (![0, 1, 3] : Fin 3 → Fin 4) := by
      ext i j; fin_cases i <;> rfl
    rw [hvec]
    exact hv p (Finset.mem_singleton_self p) ⟨![0, 1, 3], by decide⟩
  · have hvec : ![v 0, v 2, v 3] = v ∘ (![0, 2, 3] : Fin 3 → Fin 4) := by
      ext i j; fin_cases i <;> rfl
    rw [hvec]
    exact hv p (Finset.mem_singleton_self p) ⟨![0, 2, 3], by decide⟩
  · have hvec : ![v 1, v 2, v 3] = v ∘ (![1, 2, 3] : Fin 3 → Fin 4) := by
      ext i j; fin_cases i <;> rfl
    rw [hvec]
    exact hv p (Finset.mem_singleton_self p) ⟨![1, 2, 3], by decide⟩

end Papers.arxiv_2206_08827
