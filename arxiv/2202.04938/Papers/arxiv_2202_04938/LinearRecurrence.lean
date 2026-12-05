module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2202_04938.PositionalSystem

/-!
# Linear Recurrence Relations for Bertrand Numeration Systems

This module formalizes the linear recurrence relations and characteristic polynomials associated
with Bertrand numeration systems whose defining infinite word is ultimately periodic or finite.
Using Mathlib's `LinearRecurrence` and `LinearRecurrence.charPoly`, we connect the Bertrand
recurrence $U(i) = \sum_{j=1}^{i} a_j U(i - j) + 1$ to explicit monic characteristic polynomials
and prove the canonical, non-canonical, and simple Parry recurrence results alongside concrete
examples (the unary system, canonical and non-canonical base $3$, and canonical and non-canonical
golden-ratio systems).

## Main declarations

- `SatisfiesLinearRecurrencePoly`, `shiftLinearRecurrence`: bridge between monic characteristic
  polynomials and `LinearRecurrence.IsSolution`, with canonical uniqueness over nontrivial
  commutative rings and order-shifting by powers of $X$.
- `SatisfiesBertrandRecurrence`, `evalDigits_infPrefix`,
  `satisfiesBertrandRecurrence_of_greedyRep_eq_infPrefix`: the Bertrand recurrence relation
  $U(i) = \sum_{j=1}^{i} a_j U(i - j) + 1$ and its derivation from
  $\mathrm{rep}_U(U(i) - 1) = \mathrm{Pref}_i(a)$.
- `bertrandCharPoly`, `bertrandRecurrence`, `bertrandRecurrence_charPoly`,
  `bertrandRecurrence_isSolution`, `pro_bertrandParry_canonical`: characteristic polynomial and
  linear recurrence for ultimately periodic words $d_1 \cdots d_m (d_{m+1} \cdots d_{m+n})^\omega$.
- `nonCanonicalCharPoly`, `nonCanonicalRecurrence`, `nonCanonicalRecurrence_charPoly`,
  `nonCanonicalRecurrence_isSolution`, `pro_bertrandParry_nonCanonical`: characteristic polynomial
  and linear recurrence for finite words $t_1 \cdots t_n 0^\omega$.
- `simpleParryCharPoly`, `simpleParryRecurrence`, `simpleParryRecurrence_charPoly`,
  `bertrandCharPoly_zero_eq_simpleParryCharPoly`, `nonCanonicalCharPoly_eq_X_sub_one_mul`,
  `cor_simpleParryPolynomial`: simplified characteristic polynomial
  $X^n - \sum_{j=1}^n t_j X^{n-j}$ for canonical simple Parry systems (including trailing zeros).
- Concrete linear recurrences for $U(i) = i + 1$, canonical and non-canonical base $3$, Zeckendorf
  (canonical golden ratio), and non-canonical golden-ratio systems.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`):
- Section 3 (`\label{Eq : NewBertrand}`, `\label{Ex : CounterExampleBertrand}`):
  `SatisfiesBertrandRecurrence`, `satisfiesBertrandRecurrence_of_greedyRep_eq_infPrefix`,
  `nonCanonicalBase3`, `zeckendorfSeq`, `nonCanonicalPhiSeq`.
- Section 4 (`\label{Sec : Linear}`, `\label{Pro : BertrandParry}`):
  `bertrandCharPoly`, `bertrandRecurrence_isSolution`, `pro_bertrandParry_canonical`,
  `nonCanonicalCharPoly`, `nonCanonicalRecurrence_isSolution`, `pro_bertrandParry_nonCanonical`.
- Section 4 (`\label{Cor : SimpleParryPolynomial}`):
  `simpleParryCharPoly`, `bertrandCharPoly_zero_eq_simpleParryCharPoly`,
  `cor_simpleParryPolynomial`.

-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2202_04938

private lemma sum_fin_rev {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ i : Fin n, f (n - 1 - i.1) i.1 = ∑ j ∈ range n, f j (n - 1 - j) := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ n - 1 - i.1)
    (fun i _ ↦ Finset.mem_range.mpr (by omega))
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨n - 1 - j, by rw [Finset.mem_range] at hj; omega⟩,
      Finset.mem_univ _, by rw [Finset.mem_range] at hj; change n - 1 - (n - 1 - j) = j; omega⟩)
    (fun i _ ↦ ?_)
  congr 1
  omega

section RecurrenceBridge

variable {R : Type*} [CommRing R]

/-- A sequence `u : ℕ → R` satisfies the linear recurrence relation of characteristic polynomial
`P : R[X]` when there exists a `LinearRecurrence R` with characteristic polynomial `P` of which
`u` is a solution. -/
def SatisfiesLinearRecurrencePoly (P : R[X]) (u : ℕ → R) : Prop :=
  ∃ E : LinearRecurrence R, E.charPoly = P ∧ E.IsSolution u

/-- Definitional unfolding for `SatisfiesLinearRecurrencePoly`. -/
lemma satisfiesLinearRecurrencePoly_def (P : R[X]) (u : ℕ → R) :
    SatisfiesLinearRecurrencePoly P u =
      ∃ E : LinearRecurrence R, E.charPoly = P ∧ E.IsSolution u := rfl

/-- Characterization of `SatisfiesLinearRecurrencePoly`. -/
@[simp] lemma satisfiesLinearRecurrencePoly_iff {P : R[X]} {u : ℕ → R} :
    SatisfiesLinearRecurrencePoly P u ↔
      ∃ E : LinearRecurrence R, E.charPoly = P ∧ E.IsSolution u := Iff.rfl

/-- Any solution of a `LinearRecurrence` satisfies the recurrence of its characteristic
polynomial. -/
lemma LinearRecurrence.IsSolution.satisfiesLinearRecurrencePoly {E : LinearRecurrence R}
    {u : ℕ → R} (h : E.IsSolution u) : SatisfiesLinearRecurrencePoly E.charPoly u :=
  ⟨E, rfl, h⟩

/-- Coefficient of `E.charPoly` below `E.order` equals the negated recurrence coefficient. -/
lemma linearRecurrence_charPoly_coeff_of_lt (E : LinearRecurrence R) {i : ℕ} (hi : i < E.order) :
    E.charPoly.coeff i = -E.coeffs ⟨i, hi⟩ := by
  rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, Finsupp.single_apply,
    ite_eq_right (Nat.ne_of_gt hi), finsetSum_coeff, zero_sub]
  congr 1
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hj
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    exact fun hval ↦ hj (Fin.ext hval)
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Over a nontrivial commutative ring, two linear recurrences with the same characteristic
polynomial have the same solutions. -/
lemma linearRecurrence_isSolution_iff_of_charPoly_eq [Nontrivial R] {E₁ E₂ : LinearRecurrence R}
    (h : E₁.charPoly = E₂.charPoly) (u : ℕ → R) : E₁.IsSolution u ↔ E₂.IsSolution u := by
  rcases E₁ with ⟨o₁, c₁⟩
  rcases E₂ with ⟨o₂, c₂⟩
  have hord : o₁ = o₂ := by
    have hdeg := congrArg Polynomial.degree h
    rw [LinearRecurrence.charPoly_degree_eq_order,
      LinearRecurrence.charPoly_degree_eq_order] at hdeg
    exact Nat.cast_injective (WithBot.coe_injective hdeg)
  subst hord
  have hcoeff : c₁ = c₂ := by
    ext ⟨i, hi⟩
    have hc := congrArg (fun p : R[X] ↦ p.coeff i) h
    rw [linearRecurrence_charPoly_coeff_of_lt ⟨o₁, c₁⟩ hi,
      linearRecurrence_charPoly_coeff_of_lt ⟨o₁, c₂⟩ hi] at hc
    exact neg_injective hc
  subst hcoeff
  rfl

/-- For a monic polynomial `P` over a nontrivial commutative ring, `SatisfiesLinearRecurrencePoly`
is equivalent to the explicit recurrence `u (k + deg P) = ∑ i < deg P, (-P.coeff i) * u (k + i)`.
-/
theorem satisfiesLinearRecurrencePoly_iff_of_monic [Nontrivial R] {P : R[X]} (hP : P.Monic)
    (u : ℕ → R) :
    SatisfiesLinearRecurrencePoly P u ↔
      ∀ k : ℕ, u (k + P.natDegree) = ∑ i : Fin P.natDegree, (-P.coeff i.1) * u (k + i.1) := by
  let E₀ : LinearRecurrence R := ⟨P.natDegree, fun i ↦ -P.coeff i.1⟩
  have hE₀ : E₀.charPoly = P := by
    ext n
    by_cases hlt : n < P.natDegree
    · rw [linearRecurrence_charPoly_coeff_of_lt E₀ hlt]; simp [E₀]
    · by_cases heq : n = P.natDegree
      · subst heq
        rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial_same, finsetSum_coeff,
          Finset.sum_eq_zero, sub_zero, hP.coeff_natDegree]
        intro j _; rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (Nat.ne_of_lt j.2)]
      · have hgt : P.natDegree < n := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, Finsupp.single_apply,
          ite_eq_right (Nat.ne_of_lt hgt),
          finsetSum_coeff, Finset.sum_eq_zero, sub_zero, coeff_eq_zero_of_natDegree_lt hgt]
        intro j _
        rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (Nat.ne_of_lt (lt_trans j.2 hgt))]
  constructor
  · rintro ⟨E, rfl, hE⟩
    exact (linearRecurrence_isSolution_iff_of_charPoly_eq hE₀.symm u).mp hE
  · exact fun h ↦ ⟨E₀, hE₀, h⟩

/-- Shift a `LinearRecurrence` by order `s`, prepending `s` zero coefficients at the bottom so that
its characteristic polynomial is multiplied by `X ^ s`. -/
def shiftLinearRecurrence (E : LinearRecurrence R) (s : ℕ) : LinearRecurrence R where
  order := s + E.order
  coeffs i := if h : s ≤ i.1 then E.coeffs ⟨i.1 - s, by omega⟩ else 0

/-- The characteristic polynomial of `shiftLinearRecurrence E s` is `X ^ s * E.charPoly`. -/
lemma shiftLinearRecurrence_charPoly (E : LinearRecurrence R) (s : ℕ) :
    (shiftLinearRecurrence E s).charPoly = X ^ s * E.charPoly := by
  rw [LinearRecurrence.charPoly, LinearRecurrence.charPoly, mul_sub]
  change Polynomial.monomial (s + E.order) (1 : R) -
      ∑ i : Fin (s + E.order),
        Polynomial.monomial i.1 (if h : s ≤ i.1 then E.coeffs ⟨i.1 - s, by omega⟩ else 0) =
    X ^ s * Polynomial.monomial E.order (1 : R) -
      X ^ s * ∑ i : Fin E.order, Polynomial.monomial i.1 (E.coeffs i)
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [Fin.sum_univ_add, pow_add, Finset.mul_sum]
  have hzero : ∑ i : Fin s,
      C (if h : s ≤ (Fin.castAdd E.order i).1 then
        E.coeffs ⟨(Fin.castAdd E.order i).1 - s, by omega⟩ else 0) *
      X ^ (Fin.castAdd E.order i).1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Nat.not_le.mpr i.2]
  rw [hzero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_natAdd, Nat.le_add_right s i.1, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [pow_add]
  ring

/-- Every solution of `E` is also a solution of `shiftLinearRecurrence E s`. -/
lemma shiftLinearRecurrence_isSolution {E : LinearRecurrence R} {u : ℕ → R}
    (h : E.IsSolution u) (s : ℕ) : (shiftLinearRecurrence E s).IsSolution u := by
  intro k
  change u (k + (s + E.order)) = ∑ i : Fin (s + E.order),
    (if h : s ≤ i.1 then E.coeffs ⟨i.1 - s, by omega⟩ else 0) * u (k + i.1)
  rw [Fin.sum_univ_add]
  have hzero : ∑ i : Fin s,
      (if h : s ≤ (Fin.castAdd E.order i).1 then
        E.coeffs ⟨(Fin.castAdd E.order i).1 - s, by omega⟩ else 0) *
      u (k + (Fin.castAdd E.order i).1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Nat.not_le.mpr i.2]
  rw [hzero, zero_add, ← Nat.add_assoc, h (k + s)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_natAdd, Nat.le_add_right s i.1, ↓reduceDIte, Nat.add_sub_cancel_left,
    Nat.add_assoc]

/-- Multiplying a characteristic polynomial by `X ^ s` preserves `SatisfiesLinearRecurrencePoly`. -/
lemma SatisfiesLinearRecurrencePoly.mul_X_pow {P : R[X]} {u : ℕ → R}
    (h : SatisfiesLinearRecurrencePoly P u) (s : ℕ) :
    SatisfiesLinearRecurrencePoly (X ^ s * P) u := by
  rcases h with ⟨E, rfl, hE⟩
  exact ⟨shiftLinearRecurrence E s, shiftLinearRecurrence_charPoly E s,
    shiftLinearRecurrence_isSolution hE s⟩

/-- A sequence `U : ℕ → ℕ` satisfies the Bertrand recurrence with digit sequence `a : ℕ → ℕ` if
$U(i) = \sum_{j=0}^{i-1} a_j U(i - 1 - j) + 1$ for all $i \ge 0$. -/
def SatisfiesBertrandRecurrence (a : ℕ → ℕ) (U : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, U i = (∑ j ∈ range i, a j * U (i - 1 - j)) + 1

/-- Definitional unfolding for `SatisfiesBertrandRecurrence`. -/
lemma satisfiesBertrandRecurrence_def (a : ℕ → ℕ) (U : ℕ → ℕ) :
    SatisfiesBertrandRecurrence a U =
      ∀ i : ℕ, U i = (∑ j ∈ range i, a j * U (i - 1 - j)) + 1 := rfl

/-- Characterization of `SatisfiesBertrandRecurrence`. -/
@[simp] lemma satisfiesBertrandRecurrence_iff {a : ℕ → ℕ} {U : ℕ → ℕ} :
    SatisfiesBertrandRecurrence a U ↔
      ∀ i : ℕ, U i = (∑ j ∈ range i, a j * U (i - 1 - j)) + 1 := Iff.rfl

/-- Any sequence satisfying `SatisfiesBertrandRecurrence` starts at `U 0 = 1`. -/
lemma SatisfiesBertrandRecurrence.apply_zero {a U : ℕ → ℕ}
    (h : SatisfiesBertrandRecurrence a U) : U 0 = 1 := by
  simpa using h 0

/-- Cast the Bertrand recurrence to any commutative ring `R`. -/
lemma SatisfiesBertrandRecurrence.cast_eq {a U : ℕ → ℕ}
    (h : SatisfiesBertrandRecurrence a U) (i : ℕ) :
    (U i : R) = (∑ j ∈ range i, (a j : R) * (U (i - 1 - j) : R)) + 1 := by
  have hi := congrArg (Nat.cast (R := R)) (h i)
  simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one] using hi

/-- Evaluating `List.infPrefix a i` in a positional system `U` equals
$\sum_{j=0}^{i-1} a_j U(i - 1 - j)$. -/
lemma evalDigits_infPrefix (U a : ℕ → ℕ) (i : ℕ) :
    evalDigits U (List.infPrefix a i) = ∑ j ∈ range i, a j * U (i - 1 - j) := by
  induction i generalizing U with
  | zero => simp
  | succ i ih =>
    rw [List.infPrefix_succ, evalDigits_append, evalDigits_singleton,
      List.length_singleton, ih (fun j ↦ U (j + 1)), Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < i := Finset.mem_range.mp hj
    rw [show i - 1 - j + 1 = i - j by omega]

/-- If $\mathrm{rep}_U(U(i) - 1) = \mathrm{Pref}_i(a)$ for all $i \ge 0$ in a positional numeration
system `U`, then `U` satisfies the Bertrand recurrence with digit sequence `a`. -/
theorem satisfiesBertrandRecurrence_of_greedyRep_eq_infPrefix {U a : ℕ → ℕ}
    (hU : IsPositionalNumeration U)
    (ha : ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix a i) :
    SatisfiesBertrandRecurrence a U := by
  intro i
  have heval := evalDigits_greedyRep hU (U i - 1)
  rw [ha i, evalDigits_infPrefix] at heval
  have h1 : 1 ≤ U i := hU.one_le_apply i
  omega

end RecurrenceBridge

section ParryPolynomials

variable {R : Type*} [CommRing R]

/-- Characteristic polynomial
$(X^{m+n} - \sum_{j=0}^{m+n-1} d_j X^{m+n-1-j}) - (X^m - \sum_{j=0}^{m-1} d_j X^{m-1-j})$
associated with an ultimately periodic word $d_1 \cdots d_m (d_{m+1} \cdots d_{m+n})^\omega$. -/
noncomputable def bertrandCharPoly (m n : ℕ) (d : ℕ → ℕ) : R[X] :=
  (X ^ (m + n) - ∑ j ∈ range (m + n), C (d j : R) * X ^ (m + n - 1 - j)) -
    (X ^ m - ∑ j ∈ range m, C (d j : R) * X ^ (m - 1 - j))

/-- Definitional unfolding for `bertrandCharPoly`. -/
lemma bertrandCharPoly_def (m n : ℕ) (d : ℕ → ℕ) :
    bertrandCharPoly (R := R) m n d =
      (X ^ (m + n) - ∑ j ∈ range (m + n), C (d j : R) * X ^ (m + n - 1 - j)) -
        (X ^ m - ∑ j ∈ range m, C (d j : R) * X ^ (m - 1 - j)) := rfl

/-- Explicit `LinearRecurrence R` of order `m + n` realizing `bertrandCharPoly m n d` when
`1 ≤ n`. -/
def bertrandRecurrence (m n : ℕ) (d : ℕ → ℕ) : LinearRecurrence R where
  order := m + n
  coeffs i := (d (m + n - 1 - i.1) : R) + (if i.1 = m then 1 else 0) -
    (if i.1 < m then (d (m - 1 - i.1) : R) else 0)

private lemma sum_bertrand_coeffs {A : Type*} [AddCommGroup A] [Module R A] {m n : ℕ}
    (hn : 1 ≤ n) (d : ℕ → ℕ) (f : ℕ → A) :
    ∑ i : Fin (m + n),
        ((d (m + n - 1 - i.1) : R) + (if i.1 = m then 1 else 0) -
          (if i.1 < m then (d (m - 1 - i.1) : R) else 0)) • f i.1 =
      (∑ j ∈ range (m + n), (d j : R) • f (m + n - 1 - j)) + f m -
        ∑ j ∈ range m, (d j : R) • f (m - 1 - j) := by
  simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (m + n), (d (m + n - 1 - i.1) : R) • f i.1 =
      ∑ j ∈ range (m + n), (d j : R) • f (m + n - 1 - j) :=
    sum_fin_rev (m + n) (fun a b ↦ (d a : R) • f b)
  have h2 : ∑ i : Fin (m + n), (if i.1 = m then (1 : R) else 0) • f i.1 = f m := by
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + n))]
    · simp
    · intro j _ hj; simp [show j.1 ≠ m from fun h ↦ hj (Fin.ext h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h3 : ∑ i : Fin (m + n), (if i.1 < m then (d (m - 1 - i.1) : R) else 0) • f i.1 =
      ∑ j ∈ range m, (d j : R) • f (m - 1 - j) := by
    rw [Fin.sum_univ_add]
    have htail : ∑ i : Fin n,
        (if (Fin.natAdd m i).1 < m then (d (m - 1 - (Fin.natAdd m i).1) : R) else 0) •
        f (Fin.natAdd m i).1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [show ¬m + i.1 < m by omega]
    rw [htail, add_zero]
    have hhead : ∑ i : Fin m,
        (if (Fin.castAdd n i).1 < m then (d (m - 1 - (Fin.castAdd n i).1) : R) else 0) •
        f (Fin.castAdd n i).1 = ∑ i : Fin m, (d (m - 1 - i.1) : R) • f i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hhead]
    exact sum_fin_rev m (fun a b ↦ (d a : R) • f b)
  rw [h1, h2, h3]

/-- The characteristic polynomial of `bertrandRecurrence m n d` is `bertrandCharPoly m n d` for
every `n ≥ 1`. -/
lemma bertrandRecurrence_charPoly {m n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℕ) :
    (bertrandRecurrence (R := R) m n d).charPoly = bertrandCharPoly m n d := by
  rw [LinearRecurrence.charPoly, bertrandCharPoly]
  change Polynomial.monomial (m + n) (1 : R) -
      ∑ i : Fin (m + n),
        Polynomial.monomial i.1 ((d (m + n - 1 - i.1) : R) + (if i.1 = m then 1 else 0) -
          (if i.1 < m then (d (m - 1 - i.1) : R) else 0)) = _
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, ← smul_eq_C_mul]
  rw [sum_bertrand_coeffs (R := R) hn d (fun k ↦ (X : R[X]) ^ k)]
  simp only [smul_eq_C_mul]
  ring

/-- `bertrandCharPoly m n d` is monic whenever `1 ≤ n`. -/
lemma bertrandCharPoly_monic {m n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℕ) :
    (bertrandCharPoly (R := R) m n d).Monic := by
  rw [← bertrandRecurrence_charPoly hn d]
  exact LinearRecurrence.charPoly_monic _

/-- Over a nontrivial commutative ring, `bertrandCharPoly m n d` has degree `m + n` for `1 ≤ n`. -/
lemma bertrandCharPoly_degree [Nontrivial R] {m n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℕ) :
    (bertrandCharPoly (R := R) m n d).degree = (m + n : ℕ) := by
  rw [← bertrandRecurrence_charPoly hn d]
  exact LinearRecurrence.charPoly_degree_eq_order _

/-- Difference identity for an ultimately periodic Bertrand recurrence: for all $i \ge m + n$,
$U(i) - U(i - n) = \sum_{j=0}^{m+n-1} d_j U(i - 1 - j) - \sum_{j=0}^{m-1} d_j U(i - n - 1 - j)$.
-/
lemma bertrand_sub_eq_sum {m n : ℕ} {d U : ℕ → ℕ}
    (hper : ∀ k ≥ m, d (k + n) = d k) (hU : SatisfiesBertrandRecurrence d U)
    {i : ℕ} (hi : m + n ≤ i) :
    (U i : R) - (U (i - n) : R) =
      (∑ j ∈ range (m + n), (d j : R) * (U (i - 1 - j) : R)) -
        (∑ j ∈ range m, (d j : R) * (U (i - n - 1 - j) : R)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [hU.cast_eq (R := R) (m + n + k), hU.cast_eq (R := R) (m + n + k - n),
    Finset.sum_range_add _ (m + n) k, show m + n + k - n = m + k by omega,
    Finset.sum_range_add _ m k]
  have hcancel :
      ∑ r ∈ range k, (d (m + n + r) : R) * (U (m + n + k - 1 - (m + n + r)) : R) =
      ∑ r ∈ range k, (d (m + r) : R) * (U (m + k - 1 - (m + r)) : R) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hd : d (m + n + r) = d (m + r) := by
      rw [show m + n + r = m + r + n by omega, hper (m + r) (Nat.le_add_right m r)]
    rw [hd, show m + n + k - 1 - (m + n + r) = m + k - 1 - (m + r) by omega]
  rw [hcancel]
  ring

/-- Any sequence satisfying the Bertrand recurrence for an ultimately periodic word
$d_1 \cdots d_m (d_{m+1} \cdots d_{m+n})^\omega$ (`n ≥ 1`) is a solution of
`bertrandRecurrence m n d`. -/
theorem bertrandRecurrence_isSolution {m n : ℕ} (hn : 1 ≤ n) {d U : ℕ → ℕ}
    (hper : ∀ k ≥ m, d (k + n) = d k) (hU : SatisfiesBertrandRecurrence d U) :
    (bertrandRecurrence (R := R) m n d).IsSolution (fun i ↦ (U i : R)) := by
  intro k
  have hsub := bertrand_sub_eq_sum (R := R) hper hU (i := k + (m + n)) (by omega)
  rw [show k + (m + n) - n = k + m by omega] at hsub
  change (U (k + (m + n)) : R) = ∑ i : Fin (m + n),
    ((d (m + n - 1 - i.1) : R) + (if i.1 = m then 1 else 0) -
      (if i.1 < m then (d (m - 1 - i.1) : R) else 0)) • (U (k + i.1) : R)
  rw [sum_bertrand_coeffs (R := R) hn d (fun j ↦ (U (k + j) : R))]
  simp only [smul_eq_mul]
  have h1 : ∑ j ∈ range (m + n), (d j : R) * (U (k + (m + n - 1 - j)) : R) =
      ∑ j ∈ range (m + n), (d j : R) * (U (k + (m + n) - 1 - j) : R) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < m + n := Finset.mem_range.mp hj
      rw [show k + (m + n - 1 - j) = k + (m + n) - 1 - j by omega]
  have h2 : ∑ j ∈ range m, (d j : R) * (U (k + (m - 1 - j)) : R) =
      ∑ j ∈ range m, (d j : R) * (U (k + m - 1 - j) : R) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < m := Finset.mem_range.mp hj
      rw [show k + (m - 1 - j) = k + m - 1 - j by omega]
  rw [h1, h2]
  calc (U (k + (m + n)) : R)
      = (U (k + (m + n)) : R) - (U (k + m) : R) + (U (k + m) : R) := by ring
    _ = _ := by rw [hsub]; ring

/-- Canonical Parry recurrence theorem: if `U` satisfies the Bertrand recurrence for an ultimately
periodic word $d_1 \cdots d_m (d_{m+1} \cdots d_{m+n})^\omega$ (`n ≥ 1`), then `U` satisfies the
linear recurrence relation of characteristic polynomial `bertrandCharPoly m n d`. -/
theorem pro_bertrandParry_canonical {m n : ℕ} (hn : 1 ≤ n) {d U : ℕ → ℕ}
    (hper : ∀ k ≥ m, d (k + n) = d k) (hU : SatisfiesBertrandRecurrence d U) :
    SatisfiesLinearRecurrencePoly (bertrandCharPoly (R := R) m n d) (fun i ↦ (U i : R)) :=
  ⟨bertrandRecurrence m n d, bertrandRecurrence_charPoly hn d,
    bertrandRecurrence_isSolution hn hper hU⟩

/-- Characteristic polynomial
$(X^{n+1} - \sum_{j=0}^{n-1} t_j X^{n-j}) - (X^n - \sum_{j=0}^{n-1} t_j X^{n-1-j})$
associated with a finite word $t_1 \cdots t_n 0^\omega$. -/
noncomputable def nonCanonicalCharPoly (n : ℕ) (t : ℕ → ℕ) : R[X] :=
  (X ^ (n + 1) - ∑ j ∈ range n, C (t j : R) * X ^ (n - j)) -
    (X ^ n - ∑ j ∈ range n, C (t j : R) * X ^ (n - 1 - j))

/-- Definitional unfolding for `nonCanonicalCharPoly`. -/
lemma nonCanonicalCharPoly_def (n : ℕ) (t : ℕ → ℕ) :
    nonCanonicalCharPoly (R := R) n t =
      (X ^ (n + 1) - ∑ j ∈ range n, C (t j : R) * X ^ (n - j)) -
        (X ^ n - ∑ j ∈ range n, C (t j : R) * X ^ (n - 1 - j)) := rfl

/-- Explicit `LinearRecurrence R` of order `n + 1` realizing `nonCanonicalCharPoly n t`. -/
def nonCanonicalRecurrence (n : ℕ) (t : ℕ → ℕ) : LinearRecurrence R where
  order := n + 1
  coeffs i := (if 0 < i.1 then (t (n - i.1) : R) else 0) + (if i.1 = n then 1 else 0) -
    (if i.1 < n then (t (n - 1 - i.1) : R) else 0)

private lemma sum_nonCanonical_coeffs {A : Type*} [AddCommGroup A] [Module R A] (n : ℕ)
    (t : ℕ → ℕ) (f : ℕ → A) :
    ∑ i : Fin (n + 1),
        ((if 0 < i.1 then (t (n - i.1) : R) else 0) + (if i.1 = n then 1 else 0) -
          (if i.1 < n then (t (n - 1 - i.1) : R) else 0)) • f i.1 =
      (∑ j ∈ range n, (t j : R) • f (n - j)) + f n -
        ∑ j ∈ range n, (t j : R) • f (n - 1 - j) := by
  simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (n + 1), (if 0 < i.1 then (t (n - i.1) : R) else 0) • f i.1 =
      ∑ j ∈ range n, (t j : R) • f (n - j) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_smul, zero_add,
      Fin.val_succ, Nat.succ_pos]
    have hrew : ∑ i : Fin n, (t (n - (i.1 + 1)) : R) • f (i.1 + 1) =
        ∑ i : Fin n, (t (n - 1 - i.1) : R) • f (i.1 + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show n - (i.1 + 1) = n - 1 - i.1 by omega]
    rw [hrew, sum_fin_rev n (fun a b ↦ (t a : R) • f (b + 1))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n := Finset.mem_range.mp hj
    rw [show n - 1 - j + 1 = n - j by omega]
  have h2 : ∑ i : Fin (n + 1), (if i.1 = n then (1 : R) else 0) • f i.1 = f n := by
    rw [Fin.sum_univ_castSucc]
    have hhead : ∑ i : Fin n,
        (if (Fin.castSucc i).1 = n then (1 : R) else 0) • f (Fin.castSucc i).1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.ne_of_lt i.2]
    rw [hhead, zero_add]
    simp
  have h3 : ∑ i : Fin (n + 1), (if i.1 < n then (t (n - 1 - i.1) : R) else 0) • f i.1 =
      ∑ j ∈ range n, (t j : R) • f (n - 1 - j) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, zero_smul, add_zero, Fin.val_castSucc]
    have hhead : ∑ i : Fin n, (if i.1 < n then (t (n - 1 - i.1) : R) else 0) • f i.1 =
        ∑ i : Fin n, (t (n - 1 - i.1) : R) • f i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hhead]
    exact sum_fin_rev n (fun a b ↦ (t a : R) • f b)
  rw [h1, h2, h3]

/-- The characteristic polynomial of `nonCanonicalRecurrence n t` is `nonCanonicalCharPoly n t`. -/
lemma nonCanonicalRecurrence_charPoly (n : ℕ) (t : ℕ → ℕ) :
    (nonCanonicalRecurrence (R := R) n t).charPoly = nonCanonicalCharPoly n t := by
  rw [LinearRecurrence.charPoly, nonCanonicalCharPoly]
  change Polynomial.monomial (n + 1) (1 : R) -
      ∑ i : Fin (n + 1),
        Polynomial.monomial i.1 ((if 0 < i.1 then (t (n - i.1) : R) else 0) +
          (if i.1 = n then 1 else 0) - (if i.1 < n then (t (n - 1 - i.1) : R) else 0)) = _
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, ← smul_eq_C_mul]
  rw [sum_nonCanonical_coeffs (R := R) n t (fun k ↦ (X : R[X]) ^ k)]
  simp only [smul_eq_C_mul]
  ring

/-- When `t n = 0`, `bertrandCharPoly n 1 t` coincides with `nonCanonicalCharPoly n t`. -/
lemma bertrandCharPoly_eq_nonCanonicalCharPoly {n : ℕ} {t : ℕ → ℕ} (htn : t n = 0) :
    bertrandCharPoly (R := R) n 1 t = nonCanonicalCharPoly n t := by
  rw [bertrandCharPoly, nonCanonicalCharPoly, Finset.sum_range_succ]
  simp only [htn, Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.add_sub_cancel]

/-- `nonCanonicalCharPoly n t` is always monic. -/
lemma nonCanonicalCharPoly_monic (n : ℕ) (t : ℕ → ℕ) :
    (nonCanonicalCharPoly (R := R) n t).Monic := by
  rw [← nonCanonicalRecurrence_charPoly n t]
  exact LinearRecurrence.charPoly_monic _

/-- Over a nontrivial commutative ring, `nonCanonicalCharPoly n t` has degree `n + 1`. -/
lemma nonCanonicalCharPoly_degree [Nontrivial R] (n : ℕ) (t : ℕ → ℕ) :
    (nonCanonicalCharPoly (R := R) n t).degree = (n + 1 : ℕ) := by
  rw [← nonCanonicalRecurrence_charPoly n t]
  exact LinearRecurrence.charPoly_degree_eq_order _

/-- Difference identity for a finite-support Bertrand recurrence: if `t j = 0` for all `j ≥ n`,
then $U(i) - U(i - 1) = \sum_{j=0}^{n-1} t_j U(i - 1 - j) - \sum_{j=0}^{n-1} t_j U(i - 2 - j)$
for all $i \ge n + 1$. -/
lemma nonCanonical_sub_eq_sum {n : ℕ} {t U : ℕ → ℕ}
    (ht : ∀ j ≥ n, t j = 0) (hU : SatisfiesBertrandRecurrence t U)
    {i : ℕ} (hi : n + 1 ≤ i) :
    (U i : R) - (U (i - 1) : R) =
      (∑ j ∈ range n, (t j : R) * (U (i - 1 - j) : R)) -
        (∑ j ∈ range n, (t j : R) * (U (i - 2 - j) : R)) := by
  have htrunc : ∀ m ≥ n, ∑ j ∈ range m, (t j : R) * (U (m - 1 - j) : R) =
      ∑ j ∈ range n, (t j : R) * (U (m - 1 - j) : R) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Finset.sum_range_add]
    have hzero : ∑ r ∈ range k, (t (n + r) : R) * (U (n + k - 1 - (n + r)) : R) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [ht (n + r) (Nat.le_add_right n r)]
    rw [hzero, add_zero]
  rw [hU.cast_eq (R := R) i, hU.cast_eq (R := R) (i - 1),
    htrunc i (by omega), htrunc (i - 1) (by omega)]
  have hcongr : ∑ j ∈ range n, (t j : R) * (U (i - 1 - 1 - j) : R) =
      ∑ j ∈ range n, (t j : R) * (U (i - 2 - j) : R) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show i - 1 - 1 - j = i - 2 - j by omega]
  rw [hcongr]
  ring

/-- Any sequence satisfying the Bertrand recurrence for a finite word `t` (`t j = 0` for `j ≥ n`)
is a solution of `nonCanonicalRecurrence n t`. -/
theorem nonCanonicalRecurrence_isSolution {n : ℕ} {t U : ℕ → ℕ}
    (ht : ∀ j ≥ n, t j = 0) (hU : SatisfiesBertrandRecurrence t U) :
    (nonCanonicalRecurrence (R := R) n t).IsSolution (fun i ↦ (U i : R)) := by
  intro k
  have hsub := nonCanonical_sub_eq_sum (R := R) ht hU (i := k + (n + 1)) (by omega)
  rw [show k + (n + 1) - 1 = k + n by omega] at hsub
  change (U (k + (n + 1)) : R) = ∑ i : Fin (n + 1),
    ((if 0 < i.1 then (t (n - i.1) : R) else 0) + (if i.1 = n then 1 else 0) -
      (if i.1 < n then (t (n - 1 - i.1) : R) else 0)) • (U (k + i.1) : R)
  rw [sum_nonCanonical_coeffs (R := R) n t (fun j ↦ (U (k + j) : R))]
  simp only [smul_eq_mul]
  have h1 : ∑ j ∈ range n, (t j : R) * (U (k + (n - j)) : R) =
      ∑ j ∈ range n, (t j : R) * (U (k + n - j) : R) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < n := Finset.mem_range.mp hj
      rw [show k + (n - j) = k + n - j by omega]
  have h2 : ∑ j ∈ range n, (t j : R) * (U (k + (n - 1 - j)) : R) =
      ∑ j ∈ range n, (t j : R) * (U (k + (n + 1) - 2 - j) : R) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < n := Finset.mem_range.mp hj
      rw [show k + (n - 1 - j) = k + (n + 1) - 2 - j by omega]
  rw [h1, h2]
  calc (U (k + (n + 1)) : R)
      = (U (k + (n + 1)) : R) - (U (k + n) : R) + (U (k + n) : R) := by ring
    _ = _ := by rw [hsub]; ring

/-- Non-canonical Parry recurrence theorem: if `U` satisfies the Bertrand recurrence for a finite
word $t_1 \cdots t_n 0^\omega$, then `U` satisfies the linear recurrence relation of characteristic
polynomial `nonCanonicalCharPoly n t`. -/
theorem pro_bertrandParry_nonCanonical {n : ℕ} {t U : ℕ → ℕ}
    (ht : ∀ j ≥ n, t j = 0) (hU : SatisfiesBertrandRecurrence t U) :
    SatisfiesLinearRecurrencePoly (nonCanonicalCharPoly (R := R) n t) (fun i ↦ (U i : R)) :=
  ⟨nonCanonicalRecurrence n t, nonCanonicalRecurrence_charPoly n t,
    nonCanonicalRecurrence_isSolution ht hU⟩

/-- Simplified characteristic polynomial $X^n - \sum_{j=0}^{n-1} t_j X^{n-1-j}$ for a canonical
simple Parry numeration system with $d_\beta(1) = t_1 \cdots t_n 0^\omega$. -/
noncomputable def simpleParryCharPoly (n : ℕ) (t : ℕ → ℕ) : R[X] :=
  X ^ n - ∑ j ∈ range n, C (t j : R) * X ^ (n - 1 - j)

/-- Definitional unfolding for `simpleParryCharPoly`. -/
lemma simpleParryCharPoly_def (n : ℕ) (t : ℕ → ℕ) :
    simpleParryCharPoly (R := R) n t = X ^ n - ∑ j ∈ range n, C (t j : R) * X ^ (n - 1 - j) :=
  rfl

/-- Factorization identity relating the non-canonical and simple Parry characteristic polynomials:
`nonCanonicalCharPoly n t = (X - 1) * simpleParryCharPoly n t`. -/
lemma nonCanonicalCharPoly_eq_X_sub_one_mul (n : ℕ) (t : ℕ → ℕ) :
    nonCanonicalCharPoly (R := R) n t = (X - 1) * simpleParryCharPoly n t := by
  rw [nonCanonicalCharPoly, simpleParryCharPoly, sub_mul, one_mul, mul_sub, Finset.mul_sum]
  congr 1
  rw [show X * X ^ n = X ^ (n + 1) by rw [pow_succ']]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := Finset.mem_range.mp hj
  have hexp : n - 1 - j + 1 = n - j := by omega
  calc C (t j : R) * X ^ (n - j)
      = C (t j : R) * (X ^ (n - 1 - j) * X) := by rw [← pow_succ, hexp]
    _ = X * (C (t j : R) * X ^ (n - 1 - j)) := by ring

/-- Explicit `LinearRecurrence R` of order `n` realizing `simpleParryCharPoly n t`. -/
def simpleParryRecurrence (n : ℕ) (t : ℕ → ℕ) : LinearRecurrence R where
  order := n
  coeffs i := (t (n - 1 - i.1) : R)

/-- The characteristic polynomial of `simpleParryRecurrence n t` is `simpleParryCharPoly n t`. -/
lemma simpleParryRecurrence_charPoly (n : ℕ) (t : ℕ → ℕ) :
    (simpleParryRecurrence (R := R) n t).charPoly = simpleParryCharPoly n t := by
  rw [LinearRecurrence.charPoly, simpleParryCharPoly]
  change Polynomial.monomial n (1 : R) -
      ∑ i : Fin n, Polynomial.monomial i.1 (t (n - 1 - i.1) : R) = _
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  congr 1
  exact sum_fin_rev n (fun a b ↦ C (t a : R) * X ^ b)

/-- `simpleParryCharPoly n t` is always monic. -/
lemma simpleParryCharPoly_monic (n : ℕ) (t : ℕ → ℕ) :
    (simpleParryCharPoly (R := R) n t).Monic := by
  rw [← simpleParryRecurrence_charPoly n t]
  exact LinearRecurrence.charPoly_monic _

/-- Over a nontrivial commutative ring, `simpleParryCharPoly n t` has degree `n`. -/
lemma simpleParryCharPoly_degree [Nontrivial R] (n : ℕ) (t : ℕ → ℕ) :
    (simpleParryCharPoly (R := R) n t).degree = (n : ℕ) := by
  rw [← simpleParryRecurrence_charPoly n t]
  exact LinearRecurrence.charPoly_degree_eq_order _

/-- Algebraic simplification from the canonical Parry characteristic polynomial at `m = 0` to
`simpleParryCharPoly n t`: when `d` agrees with `t` on `{0, ..., n - 2}` and
`d (n - 1) = t (n - 1) - 1` with `1 ≤ t (n - 1)`, then
$(X^n - \sum_{j=0}^{n-2} t_j X^{n-1-j} - (t_{n-1} - 1)) - 1 = X^n - \sum_{j=0}^{n-1} t_j X^{n-1-j}$.
-/
lemma bertrandCharPoly_zero_eq_simpleParryCharPoly {n : ℕ} (hn : 1 ≤ n) {d t : ℕ → ℕ}
    (hlt : ∀ j < n - 1, d j = t j) (hlast : d (n - 1) = t (n - 1) - 1)
    (htpos : 1 ≤ t (n - 1)) :
    bertrandCharPoly (R := R) 0 n d = simpleParryCharPoly n t := by
  rw [bertrandCharPoly, simpleParryCharPoly]
  simp only [Nat.zero_add, pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsub : m + 1 - 1 = m := rfl
  rw [hsub] at hlast htpos hlt ⊢
  simp only [Nat.sub_self, pow_zero, mul_one]
  have hpref : ∑ j ∈ range m, C (d j : R) * X ^ (m - j) =
      ∑ j ∈ range m, C (t j : R) * X ^ (m - j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hlt j (Finset.mem_range.mp hj)]
  rw [hpref, hlast, Nat.cast_sub htpos, Nat.cast_one, map_sub, map_one]
  ring

/-- Trailing zeros multiply `simpleParryCharPoly` by a power of `X`: if `k ≤ n` and `t j = 0` for
all `j ≥ k`, then `simpleParryCharPoly n t = X ^ (n - k) * simpleParryCharPoly k t`. -/
lemma simpleParryCharPoly_of_trailing_zeros {k n : ℕ} (hkn : k ≤ n) {t : ℕ → ℕ}
    (ht : ∀ j ≥ k, t j = 0) :
    simpleParryCharPoly (R := R) n t = X ^ (n - k) * simpleParryCharPoly k t := by
  rw [simpleParryCharPoly, simpleParryCharPoly, mul_sub, ← pow_add,
    Nat.sub_add_cancel hkn, Finset.mul_sum]
  congr 1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left, Finset.sum_range_add]
  have htail : ∑ r ∈ range s, C (t (k + r) : R) * X ^ (k + s - 1 - (k + r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [ht (k + r) (Nat.le_add_right k r)]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < k := Finset.mem_range.mp hj
  have hexp : s + (k - 1 - j) = k + s - 1 - j := by omega
  calc C (t j : R) * X ^ (k + s - 1 - j)
      = C (t j : R) * (X ^ s * X ^ (k - 1 - j)) := by rw [← pow_add, hexp]
    _ = X ^ s * (C (t j : R) * X ^ (k - 1 - j)) := by ring

/-- Trailing zeros preserve solutions of `simpleParryRecurrence`. -/
lemma simpleParryRecurrence_isSolution_of_trailing_zeros {k n : ℕ} (hkn : k ≤ n) {t : ℕ → ℕ}
    (ht : ∀ j ≥ k, t j = 0) {u : ℕ → R}
    (hsol : (simpleParryRecurrence (R := R) k t).IsSolution u) :
    (simpleParryRecurrence (R := R) n t).IsSolution u := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkn
  intro r
  have hr := hsol (r + s)
  change u (r + (k + s)) = ∑ i : Fin (k + s), (t (k + s - 1 - i.1) : R) * u (r + i.1)
  have hr' : u (r + (k + s)) = ∑ j : Fin k, (t (k - 1 - j.1) : R) * u (r + s + j.1) := by
    rw [show r + (k + s) = r + s + k by omega]; exact hr
  rw [hr', sum_fin_rev k (fun a b ↦ (t a : R) * u (r + s + b)),
    sum_fin_rev (k + s) (fun a b ↦ (t a : R) * u (r + b)), Finset.sum_range_add]
  have htail : ∑ m ∈ range s, (t (k + m) : R) * u (r + (k + s - 1 - (k + m))) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [ht (k + m) (Nat.le_add_right k m)]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < k := Finset.mem_range.mp hj
  rw [show r + s + (k - 1 - j) = r + (k + s - 1 - j) by omega]

/-- Canonical simple Parry recurrence (`t_{n-1} ≥ 1` case): if `d` is the purely periodic word
$(t_1 \cdots t_{n-1} (t_n - 1))^\omega$ with `n ≥ 1` and `t_n ≥ 1`, and `U` satisfies the Bertrand
recurrence for `d`, then `U` is a solution of `simpleParryRecurrence n t`. -/
theorem simpleParryRecurrence_isSolution_of_pos {n : ℕ} (hn : 1 ≤ n) {d t U : ℕ → ℕ}
    (hper : ∀ k : ℕ, d (k + n) = d k) (hlt : ∀ j < n - 1, d j = t j)
    (hlast : d (n - 1) = t (n - 1) - 1) (htpos : 1 ≤ t (n - 1))
    (hU : SatisfiesBertrandRecurrence d U) :
    (simpleParryRecurrence (R := R) n t).IsSolution (fun i ↦ (U i : R)) := by
  have hsol := bertrandRecurrence_isSolution (R := R) (m := 0) hn (fun k _ ↦ hper k) hU
  intro k
  have hk := hsol k
  change (U (k + (0 + n)) : R) = ∑ i : Fin (0 + n),
    ((d (0 + n - 1 - i.1) : R) + (if i.1 = 0 then 1 else 0) -
      (if i.1 < 0 then (d (0 - 1 - i.1) : R) else 0)) * (U (k + i.1) : R) at hk
  change (U (k + n) : R) = ∑ i : Fin n, (t (n - 1 - i.1) : R) * (U (k + i.1) : R)
  rw [show k + (0 + n) = k + n by omega] at hk
  rw [hk]
  refine Finset.sum_bij (fun (i : Fin (0 + n)) _ ↦ (⟨i.1, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hij ↦ Fin.ext (Fin.mk.inj hij))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
  simp only [Nat.zero_add, Nat.not_lt_zero, ↓reduceIte, sub_zero]
  congr 1
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, Nat.sub_zero, hlast, Nat.cast_sub htpos, Nat.cast_one]
    ring
  · simp only [hi0, ↓reduceIte, add_zero]
    rw [hlt (n - 1 - i.1) (by omega)]

/-- Canonical simple Parry characteristic polynomial corollary (`t_{n-1} ≥ 1` case). -/
theorem cor_simpleParryPolynomial_of_pos {n : ℕ} (hn : 1 ≤ n) {d t U : ℕ → ℕ}
    (hper : ∀ k : ℕ, d (k + n) = d k) (hlt : ∀ j < n - 1, d j = t j)
    (hlast : d (n - 1) = t (n - 1) - 1) (htpos : 1 ≤ t (n - 1))
    (hU : SatisfiesBertrandRecurrence d U) :
    SatisfiesLinearRecurrencePoly (simpleParryCharPoly (R := R) n t) (fun i ↦ (U i : R)) :=
  ⟨simpleParryRecurrence n t, simpleParryRecurrence_charPoly n t,
    simpleParryRecurrence_isSolution_of_pos hn hper hlt hlast htpos hU⟩

/-- General canonical simple Parry recurrence (handling trailing zeros `t_k = ⋯ = t_n = 0`):
if `1 ≤ k ≤ n`, `1 ≤ t (k - 1)`, `t j = 0` for all `j ≥ k`, `d` is the purely periodic quasi-greedy
word of period `k` associated with `t`, and `U` satisfies the Bertrand recurrence for `d`, then
`U` is a solution of `simpleParryRecurrence n t`. -/
theorem simpleParryRecurrence_isSolution {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {d t U : ℕ → ℕ}
    (hd : ∀ i : ℕ, d i = if i % k = k - 1 then t (k - 1) - 1 else t (i % k))
    (htpos : 1 ≤ t (k - 1)) (htzero : ∀ j ≥ k, t j = 0)
    (hU : SatisfiesBertrandRecurrence d U) :
    (simpleParryRecurrence (R := R) n t).IsSolution (fun i ↦ (U i : R)) := by
  have hper : ∀ m : ℕ, d (m + k) = d m := fun m ↦ by
    rw [hd (m + k), hd m, Nat.add_mod_right]
  have hlt : ∀ j < k - 1, d j = t j := fun j hj ↦ by
    rw [hd j, Nat.mod_eq_of_lt (by omega)]
    simp [show j ≠ k - 1 by omega]
  have hlast : d (k - 1) = t (k - 1) - 1 := by
    rw [hd (k - 1), Nat.mod_eq_of_lt (by omega)]
    simp
  exact simpleParryRecurrence_isSolution_of_trailing_zeros hkn htzero
    (simpleParryRecurrence_isSolution_of_pos (R := R) hk hper hlt hlast htpos hU)

/-- General simple Parry characteristic polynomial corollary (including trailing zeros):
`U` satisfies the linear recurrence relation of characteristic polynomial
$X^n - \sum_{j=0}^{n-1} t_j X^{n-1-j}$ for any $n \ge k$ once $t_j = 0$ for $j \ge k$. -/
theorem cor_simpleParryPolynomial {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {d t U : ℕ → ℕ}
    (hd : ∀ i : ℕ, d i = if i % k = k - 1 then t (k - 1) - 1 else t (i % k))
    (htpos : 1 ≤ t (k - 1)) (htzero : ∀ j ≥ k, t j = 0)
    (hU : SatisfiesBertrandRecurrence d U) :
    SatisfiesLinearRecurrencePoly (simpleParryCharPoly (R := R) n t) (fun i ↦ (U i : R)) :=
  ⟨simpleParryRecurrence n t, simpleParryRecurrence_charPoly n t,
    simpleParryRecurrence_isSolution hk hkn hd htpos htzero hU⟩

end ParryPolynomials

section ConcreteExamples

/-- Non-canonical base-$3$ Bertrand numeration system defined by $U(0) = 1$ and
$U(i + 1) = 3 U(i) + 1$. -/
def nonCanonicalBase3 : ℕ → ℕ
  | 0 => 1
  | i + 1 => 3 * nonCanonicalBase3 i + 1

/-- Definitional base value `nonCanonicalBase3 0 = 1`. -/
@[simp] lemma nonCanonicalBase3_zero : nonCanonicalBase3 0 = 1 := rfl

/-- Definitional step `nonCanonicalBase3 (i + 1) = 3 * nonCanonicalBase3 i + 1`. -/
@[simp] lemma nonCanonicalBase3_succ (i : ℕ) :
    nonCanonicalBase3 (i + 1) = 3 * nonCanonicalBase3 i + 1 := rfl

/-- Canonical golden-ratio (Zeckendorf) Bertrand numeration system defined by $U(0) = 1$,
$U(1) = 2$, and $U(i + 2) = U(i + 1) + U(i)$. -/
def zeckendorfSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => zeckendorfSeq (i + 1) + zeckendorfSeq i

/-- Base value `zeckendorfSeq 0 = 1`. -/
@[simp] lemma zeckendorfSeq_zero : zeckendorfSeq 0 = 1 := rfl

/-- Second term `zeckendorfSeq 1 = 2`. -/
@[simp] lemma zeckendorfSeq_one : zeckendorfSeq 1 = 2 := rfl

/-- Fibonacci recurrence step `zeckendorfSeq (i + 2) = zeckendorfSeq (i + 1) + zeckendorfSeq i`. -/
@[simp] lemma zeckendorfSeq_succ_succ (i : ℕ) :
    zeckendorfSeq (i + 2) = zeckendorfSeq (i + 1) + zeckendorfSeq i := rfl

/-- Non-canonical golden-ratio Bertrand numeration system defined by $U(0) = 1$, $U(1) = 2$, and
$U(i + 2) = U(i + 1) + U(i) + 1$. -/
def nonCanonicalPhiSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => nonCanonicalPhiSeq (i + 1) + nonCanonicalPhiSeq i + 1

/-- Base value `nonCanonicalPhiSeq 0 = 1`. -/
@[simp] lemma nonCanonicalPhiSeq_zero : nonCanonicalPhiSeq 0 = 1 := rfl

/-- Second term `nonCanonicalPhiSeq 1 = 2`. -/
@[simp] lemma nonCanonicalPhiSeq_one : nonCanonicalPhiSeq 1 = 2 := rfl

/-- Recurrence step for `nonCanonicalPhiSeq`. -/
@[simp] lemma nonCanonicalPhiSeq_succ_succ (i : ℕ) :
    nonCanonicalPhiSeq (i + 2) = nonCanonicalPhiSeq (i + 1) + nonCanonicalPhiSeq i + 1 := rfl

/-- The unary system $U(i) = i + 1$ satisfies the Bertrand recurrence for $10^\omega$. -/
lemma satisfiesBertrandRecurrence_unary :
    SatisfiesBertrandRecurrence (fun j ↦ if j = 0 then 1 else 0) (fun i ↦ i + 1) := by
  intro i
  cases i with
  | zero => simp
  | succ i => rw [Finset.sum_range_succ']; simp

/-- The unary system $U(i) = i + 1$ satisfies the linear recurrence relation of characteristic
polynomial $X^2 - 2X + 1$. -/
theorem satisfiesLinearRecurrencePoly_unary :
    SatisfiesLinearRecurrencePoly (X ^ 2 - 2 * X + 1 : ℤ[X]) (fun i ↦ ((i + 1 : ℕ) : ℤ)) := by
  have hpoly : nonCanonicalCharPoly (R := ℤ) 1 (fun j ↦ if j = 0 then 1 else 0) =
      X ^ 2 - 2 * X + 1 := by
    simp only [nonCanonicalCharPoly, Finset.range_one, Finset.sum_singleton, ↓reduceIte,
      Nat.cast_one, map_one, one_mul, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero]
    ring
  rw [← hpoly]
  refine pro_bertrandParry_nonCanonical (fun j hj ↦ ?_) satisfiesBertrandRecurrence_unary
  simp [show j ≠ 0 by omega]

/-- Canonical base $3$ ($U(i) = 3^i$) satisfies the Bertrand recurrence for $2^\omega$. -/
lemma satisfiesBertrandRecurrence_canonicalBase3 :
    SatisfiesBertrandRecurrence (fun _ ↦ 2) (fun i ↦ 3 ^ i) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ']
    have hrew : ∑ k ∈ range i, 2 * 3 ^ (i + 1 - 1 - (k + 1)) =
        ∑ k ∈ range i, 2 * 3 ^ (i - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show i + 1 - 1 - (k + 1) = i - 1 - k by omega]
    rw [hrew, show i + 1 - 1 - 0 = i by omega, pow_succ']
    omega

/-- Canonical base $3$ ($U(i) = 3^i$) satisfies the linear recurrence relation of characteristic
polynomial $X - 3$. -/
theorem satisfiesLinearRecurrencePoly_canonicalBase3 :
    SatisfiesLinearRecurrencePoly (X - 3 : ℤ[X]) (fun i ↦ ((3 ^ i : ℕ) : ℤ)) := by
  have hpoly : simpleParryCharPoly (R := ℤ) 1 (fun j ↦ if j = 0 then 3 else 0) = X - 3 := by
    simp [simpleParryCharPoly]
  rw [← hpoly]
  exact cor_simpleParryPolynomial_of_pos (n := 1) le_rfl (fun _ ↦ rfl)
    (fun j hj ↦ by omega) (by decide) (by decide) satisfiesBertrandRecurrence_canonicalBase3

/-- Non-canonical base $3$ satisfies the Bertrand recurrence for $30^\omega$. -/
lemma satisfiesBertrandRecurrence_nonCanonicalBase3 :
    SatisfiesBertrandRecurrence (fun j ↦ if j = 0 then 3 else 0) nonCanonicalBase3 := by
  intro i
  cases i with
  | zero => simp
  | succ i => rw [Finset.sum_range_succ']; simp

/-- Non-canonical base $3$ satisfies the linear recurrence relation of characteristic polynomial
$X^2 - 4X + 3$. -/
theorem satisfiesLinearRecurrencePoly_nonCanonicalBase3 :
    SatisfiesLinearRecurrencePoly (X ^ 2 - 4 * X + 3 : ℤ[X])
      (fun i ↦ (nonCanonicalBase3 i : ℤ)) := by
  have hpoly : nonCanonicalCharPoly (R := ℤ) 1 (fun j ↦ if j = 0 then 3 else 0) =
      X ^ 2 - 4 * X + 3 := by
    simp only [nonCanonicalCharPoly, Finset.range_one, Finset.sum_singleton, ↓reduceIte,
      Nat.cast_ofNat, map_ofNat, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one]
    ring
  rw [← hpoly]
  refine pro_bertrandParry_nonCanonical (fun j hj ↦ ?_)
    satisfiesBertrandRecurrence_nonCanonicalBase3
  simp [show j ≠ 0 by omega]

/-- The Zeckendorf system satisfies the Bertrand recurrence for $(10)^\omega$. -/
lemma satisfiesBertrandRecurrence_zeckendorf :
    SatisfiesBertrandRecurrence (fun j ↦ if j % 2 = 0 then 1 else 0) zeckendorfSeq := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp
    | 1 => decide
    | m + 2 =>
      rw [zeckendorfSeq_succ_succ, Finset.sum_range_succ', Finset.sum_range_succ']
      have hsum : ∑ k ∈ range m,
          (if (k + 1 + 1) % 2 = 0 then 1 else 0) * zeckendorfSeq (m + 2 - 1 - (k + 1 + 1)) =
          ∑ k ∈ range m, (if k % 2 = 0 then 1 else 0) * zeckendorfSeq (m - 1 - k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show (k + 1 + 1) % 2 = k % 2 by omega,
            show m + 2 - 1 - (k + 1 + 1) = m - 1 - k by omega]
      rw [hsum]
      have h0 : (0 : ℕ) % 2 = 0 := rfl
      have h1 : (1 : ℕ) % 2 ≠ 0 := by decide
      simp only [h0, ↓reduceIte, one_mul, h1, zero_mul, add_zero,
        show m + 2 - 1 - 0 = m + 1 by omega]
      have ihm := ih m (by omega)
      dsimp only at ihm
      omega

/-- The Zeckendorf system satisfies the linear recurrence relation of characteristic polynomial
$X^2 - X - 1$. -/
theorem satisfiesLinearRecurrencePoly_zeckendorf :
    SatisfiesLinearRecurrencePoly (X ^ 2 - X - 1 : ℤ[X]) (fun i ↦ (zeckendorfSeq i : ℤ)) := by
  have hpoly : simpleParryCharPoly (R := ℤ) 2 (fun j ↦ if j < 2 then 1 else 0) =
      X ^ 2 - X - 1 := by
    simp only [simpleParryCharPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte, Nat.cast_one,
      map_one, one_mul]
    ring
  rw [← hpoly]
  refine cor_simpleParryPolynomial_of_pos (n := 2) (by decide)
    (fun k ↦ by simp [Nat.add_mod_right]) ?_ (by decide) (by decide)
    satisfiesBertrandRecurrence_zeckendorf
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  decide

/-- The non-canonical golden-ratio system satisfies the Bertrand recurrence for $110^\omega$. -/
lemma satisfiesBertrandRecurrence_nonCanonicalPhi :
    SatisfiesBertrandRecurrence (fun j ↦ if j < 2 then 1 else 0) nonCanonicalPhiSeq := by
  intro i
  match i with
  | 0 => simp
  | 1 => decide
  | m + 2 =>
    rw [nonCanonicalPhiSeq_succ_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : ∑ k ∈ range m,
        (if k + 1 + 1 < 2 then 1 else 0) * nonCanonicalPhiSeq (m + 2 - 1 - (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [show ¬k + 1 + 1 < 2 by omega]
    rw [hzero]
    simp only [zero_add, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte,
      one_mul, show m + 2 - 1 - 1 = m by omega, show m + 2 - 1 - 0 = m + 1 by omega]
    omega

/-- The non-canonical golden-ratio system satisfies the linear recurrence relation of
characteristic polynomial $X^3 - 2X^2 + 1$. -/
theorem satisfiesLinearRecurrencePoly_nonCanonicalPhi :
    SatisfiesLinearRecurrencePoly (X ^ 3 - 2 * X ^ 2 + 1 : ℤ[X])
      (fun i ↦ (nonCanonicalPhiSeq i : ℤ)) := by
  have hpoly : nonCanonicalCharPoly (R := ℤ) 2 (fun j ↦ if j < 2 then 1 else 0) =
      X ^ 3 - 2 * X ^ 2 + 1 := by
    simp only [nonCanonicalCharPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte, Nat.cast_one,
      map_one, one_mul]
    ring
  rw [← hpoly]
  refine pro_bertrandParry_nonCanonical (fun j hj ↦ ?_) satisfiesBertrandRecurrence_nonCanonicalPhi
  simp [show ¬j < 2 by omega]

end ConcreteExamples

end Papers.arxiv_2202_04938
