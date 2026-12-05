module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Alexis B. Gemino, Alexander J.
   Balsomo, Geneveve M. Parreño-Lachica, Dave Ryll B. Libre, Marc Raniel A. Nuñeza, "Formula for
   the $n$th $k$-Generalized Fibonacci-like Number", arXiv:2209.03165 (v1),
   https://arxiv.org/abs/2209.03165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03165.Recurrence
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Characteristic Roots, Eigenbasis, and Lagrange Identities for $k$-Generalized Fibonacci Sequences

This module develops the root, derivative, reciprocal-root, Vandermonde eigenbasis, and Lagrange
interpolation identities for the $k$-generalized Fibonacci characteristic polynomial
`kGenFibCharPoly K k` over arbitrary fields in Lean with standard axioms.

## Main declarations
- `Papers.«arxiv-2209.03165».X_sub_one_mul_kGenFibCharPoly`,
  `Papers.«arxiv-2209.03165».kGenFibCharPoly_eval_zero`,
  `Papers.«arxiv-2209.03165».kGenFibCharPoly_eval_one`,
  `Papers.«arxiv-2209.03165».kGenFibCharPoly_root_ne_zero`,
  `Papers.«arxiv-2209.03165».kGenFibCharPoly_root_ne_one`, and
  `Papers.«arxiv-2209.03165».root_eq_sum_inv_pow`: algebraic evaluations, non-degeneracy, and the
  reciprocal-root identity $\lambda = \sum_{i=0}^{k-1} \lambda^{-i}$.
- `Papers.«arxiv-2209.03165».injective_of_kGenFibCharPoly_eq_prod`,
  `Papers.«arxiv-2209.03165».kGenFibCharPoly_eq_prod_iff`,
  `Papers.«arxiv-2209.03165».exists_injective_roots_kGenFibCharPoly_complex`, and
  `Papers.«arxiv-2209.03165».exists_roots_kGenFibCharPoly_complex`: distinctness of roots in
  characteristic zero and complete splitting into $k$ distinct roots over `ℂ`.
- `Papers.«arxiv-2209.03165».kGenFibCharPoly_derivative_eval`,
  `Papers.«arxiv-2209.03165».prod_sub_eq_derivative_eval`,
  `Papers.«arxiv-2209.03165».kGenFibCharPoly_product_identity`, and
  `Papers.«arxiv-2209.03165».inv_prod_sub_eq_nBonacciBinetCoeff`: product identity
  $((k+1)\lambda_m - 2k)\lambda_m^{k-1}/(\lambda_m - 1) = \prod_{j \neq m} (\lambda_m - \lambda_j)$
  and Binet coefficient bridge.
- `Papers.«arxiv-2209.03165».sum_pow_div_prod_sub_eq_zero_of_lt`,
  `Papers.«arxiv-2209.03165».sum_pow_div_prod_sub_eq_one`,
  `Papers.«arxiv-2209.03165».fibLikeWeightPoly`, and
  `Papers.«arxiv-2209.03165».sum_X_pow_mul_fibLikeWeightPoly_div_prod_sub`: Lagrange–Vandermonde
  power-sum and initial-condition orthogonality identities.
- `Papers.«arxiv-2209.03165».linearIndependent_kGenFibEigenvec` and
  `Papers.«arxiv-2209.03165».basis_kGenFibEigenvec`: linear independence and basis property of
  Vandermonde eigenvectors for distinct characteristic roots.
- `Papers.«arxiv-2209.03165».quartic_root_eq_of_deriv_eq`: injectivity of the derivative on roots
  of the tetrabonacci characteristic polynomial.

## Source correspondence
- Characteristic polynomial evaluations, Eq. (10) root product identity, Eq. (27) reciprocal-root
  identity, and eigenvector basis: Abstract, Methods, and Results and Discussion of Gemino et al.,
  `arXiv:2209.03165v1`.
- Tetrabonacci quartic root separation for the denominator typography in Eq. (6) of
  `arXiv:2209.03165v1`.

## Source notes
- See `Papers/arxiv-2209.03165/README.md` under `## Formalization Notes` for details on source
  discrepancies.
-/

public section

namespace Papers.arxiv_2209_03165

open Polynomial Finset

/-! ### Characteristic polynomial evaluations and root properties -/

/-- Multiplying `kGenFibCharPoly K k` by `X - 1` yields the trinomial
`X ^ (k + 1) - 2 * X ^ k + 1`. -/
theorem X_sub_one_mul_kGenFibCharPoly (K : Type*) [CommRing K] (k : ℕ) :
    (Polynomial.X - 1) * kGenFibCharPoly K k =
      Polynomial.X ^ (k + 1) - 2 * Polynomial.X ^ k + 1 :=
  LinearRecurrence.X_sub_one_mul_nBonacciCharPoly K k

/-- Evaluating `kGenFibCharPoly K k` at `0` yields `-1` whenever `1 ≤ k`. -/
theorem kGenFibCharPoly_eval_zero (K : Type*) [CommRing K] {k : ℕ} (hk : 1 ≤ k) :
    (kGenFibCharPoly K k).eval 0 = -1 :=
  LinearRecurrence.eval_zero_nBonacciCharPoly K hk

/-- Every root of `kGenFibCharPoly K k` (`1 ≤ k`) in a nontrivial ring is nonzero. -/
theorem kGenFibCharPoly_root_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) {r : K} (hr : (kGenFibCharPoly K k).IsRoot r) : r ≠ 0 := by
  rintro rfl
  rw [IsRoot.def, kGenFibCharPoly_eval_zero K hk] at hr
  exact neg_ne_zero.mpr one_ne_zero hr

/-- Evaluating `kGenFibCharPoly K k` at `1` yields `1 - (k : K)`. -/
theorem kGenFibCharPoly_eval_one (K : Type*) [CommRing K] (k : ℕ) :
    (kGenFibCharPoly K k).eval 1 = 1 - (k : K) :=
  LinearRecurrence.eval_one_nBonacciCharPoly K k

/-- Every root of `kGenFibCharPoly K k` (`2 ≤ k`) in characteristic zero differs from `1`. -/
theorem kGenFibCharPoly_root_ne_one {K : Type*} [CommRing K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {r : K} (hr : (kGenFibCharPoly K k).IsRoot r) : r ≠ 1 := by
  rintro rfl
  rw [IsRoot.def, kGenFibCharPoly_eval_one] at hr
  have hk1 : (k : K) = ((1 : ℕ) : K) := by
    simpa using (sub_eq_zero.mp hr).symm
  exact absurd (Nat.cast_injective hk1) (by omega)

/-- Reciprocal-root identity (Eq. 27): every root `r` of `kGenFibCharPoly K k` over a field `K`
satisfies `r = ∑ i : Fin k, r⁻¹ ^ (i : ℕ)`. -/
theorem root_eq_sum_inv_pow {K : Type*} [Field K] {k : ℕ} {r : K}
    (hr : (kGenFibCharPoly K k).IsRoot r) :
    r = ∑ i : Fin k, r⁻¹ ^ (i : ℕ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [kGenFibCharPoly_def, LinearRecurrence.nBonacciCharPoly_zero] at hr
  · have hr0 : r ≠ 0 := kGenFibCharPoly_root_ne_zero hk hr
    have hpow_ne : r ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hr0
    have hroot_eq : r ^ k = ∑ i : Fin k, r ^ (i : ℕ) := by
      have h0 := hr.eq_zero
      rw [kGenFibCharPoly_eq, eval_sub, eval_X_pow, eval_finsetSum] at h0
      simp only [eval_X_pow] at h0
      exact sub_eq_zero.mp h0
    apply mul_left_cancel₀ hpow_ne
    calc r ^ (k - 1) * r
        = r ^ ((k - 1) + 1) := (pow_succ r (k - 1)).symm
      _ = r ^ k := by congr 1; omega
      _ = ∑ i : Fin k, r ^ (i : ℕ) := hroot_eq
      _ = ∑ i ∈ Finset.range k, r ^ i := Fin.sum_univ_eq_sum_range (fun i ↦ r ^ i) k
      _ = ∑ i ∈ Finset.range k, r ^ (k - 1 - i) :=
          (Finset.sum_range_reflect (fun i ↦ r ^ i) k).symm
      _ = ∑ i : Fin k, r ^ (k - 1 - (i : ℕ)) :=
          (Fin.sum_univ_eq_sum_range (fun i ↦ r ^ (k - 1 - i)) k).symm
      _ = ∑ i : Fin k, r ^ (k - 1) * r⁻¹ ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrev : (k - 1 - (i : ℕ)) + (i : ℕ) = k - 1 := Nat.sub_add_cancel (by omega)
          calc r ^ (k - 1 - (i : ℕ))
              = r ^ (k - 1 - (i : ℕ)) * (r * r⁻¹) ^ (i : ℕ) := by
                rw [mul_inv_cancel₀ hr0, one_pow, mul_one]
            _ = (r ^ (k - 1 - (i : ℕ)) * r ^ (i : ℕ)) * r⁻¹ ^ (i : ℕ) := by
                rw [mul_pow, mul_assoc]
            _ = r ^ (k - 1) * r⁻¹ ^ (i : ℕ) := by rw [← pow_add, hrev]
      _ = r ^ (k - 1) * ∑ i : Fin k, r⁻¹ ^ (i : ℕ) := (Finset.mul_sum _ _ _).symm

/-- Any tuple of `k` roots factoring `kGenFibCharPoly K k` over a characteristic-zero field is
pairwise distinct. -/
theorem injective_of_kGenFibCharPoly_eq_prod {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) :
    Function.Injective lam := by
  have hsep : (∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))).Separable := by
    rw [← hlam]
    exact LinearRecurrence.separable_nBonacciCharPoly K k
  exact Polynomial.separable_prod_X_sub_C_iff.mp hsep

/-- A tuple `lam : Fin k → K` over a characteristic-zero field factors `kGenFibCharPoly K k` into
linear factors if and only if `lam` is injective and every `lam m` is a root. -/
theorem kGenFibCharPoly_eq_prod_iff {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (lam : Fin k → K) :
    kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)) ↔
      Function.Injective lam ∧ ∀ m : Fin k, (kGenFibCharPoly K k).IsRoot (lam m) := by
  constructor
  · intro hlam
    refine ⟨injective_of_kGenFibCharPoly_eq_prod hlam, fun m ↦ ?_⟩
    rw [IsRoot.def, hlam, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  · rintro ⟨hinj, hroots⟩
    have hmonP : (kGenFibCharPoly K k).Monic := kGenFibCharPoly_monic K k
    have hmonQ : (Lagrange.nodal Finset.univ lam).Monic := Lagrange.nodal_monic
    have hdegP : (kGenFibCharPoly K k).degree = k := by
      rw [degree_eq_natDegree hmonP.ne_zero, kGenFibCharPoly_natDegree]
    have hdegQ : (Lagrange.nodal Finset.univ lam).degree = k := by
      simp [Lagrange.degree_nodal]
    rw [← Lagrange.nodal_eq]
    refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hinj.injOn ?_ ?_ ?_ ?_
    · rw [hdegP, Finset.card_fin]
    · rw [hdegP, hdegQ]
    · rw [hmonP.leadingCoeff, hmonQ.leadingCoeff]
    · intro m hm
      rw [(hroots m).eq_zero, Lagrange.eval_nodal_at_node hm]

/-- Over `ℂ`, there exists an injective tuple of `k` roots of `kGenFibCharPoly ℂ k`. -/
theorem exists_injective_roots_kGenFibCharPoly_complex (k : ℕ) :
    ∃ lam : Fin k → ℂ,
      Function.Injective lam ∧ ∀ m : Fin k, (kGenFibCharPoly ℂ k).IsRoot (lam m) :=
  LinearRecurrence.exists_injective_roots_nBonacciCharPoly_complex k

/-- Over `ℂ`, `kGenFibCharPoly ℂ k` splits into `k` linear factors indexed by `Fin k`. -/
theorem exists_roots_kGenFibCharPoly_complex (k : ℕ) :
    ∃ lam : Fin k → ℂ,
      kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)) := by
  obtain ⟨lam, hinj, hroots⟩ := exists_injective_roots_kGenFibCharPoly_complex k
  exact ⟨lam, (kGenFibCharPoly_eq_prod_iff lam).mpr ⟨hinj, hroots⟩⟩

/-! ### Derivative and root-product identities -/

/-- Derivative evaluation formula at any root `r` of `kGenFibCharPoly K k` (`2 ≤ k`) over a
characteristic-zero field. -/
theorem kGenFibCharPoly_derivative_eval {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {r : K} (hr : (kGenFibCharPoly K k).IsRoot r) :
    (kGenFibCharPoly K k).derivative.eval r =
      (((k + 1 : K) * r - (2 * k : K)) * r ^ (k - 1)) / (r - 1) := by
  have heval := congr_arg (Polynomial.eval r)
    (congr_arg Polynomial.derivative (X_sub_one_mul_kGenFibCharPoly K k))
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul, eval_add,
    hr.eq_zero, zero_add, eval_mul, eval_sub, eval_X, eval_one] at heval
  rw [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_ofNat,
    zero_mul, zero_add, derivative_X_pow, derivative_one, add_zero] at heval
  simp only [eval_sub, eval_mul, eval_C, eval_X_pow, eval_ofNat, Nat.add_sub_cancel] at heval
  have hrk : r ^ k = r * r ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hrk] at heval
  push_cast at heval
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr (kGenFibCharPoly_root_ne_one hk hr)
  rw [eq_div_iff hr1, mul_comm]
  linear_combination heval

/-- For any tuple `lam : Fin k → K` factoring `kGenFibCharPoly K k`, the derivative at `lam m`
equals the product of differences `∏ j ∈ Finset.univ.erase m, (lam m - lam j)`. -/
theorem prod_sub_eq_derivative_eval {K : Type*} [CommRing K] {k : ℕ} {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)))
    (m : Fin k) :
    (kGenFibCharPoly K k).derivative.eval (lam m) =
      ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
  rw [hlam, ← Lagrange.nodal_eq, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ m),
    Lagrange.eval_nodal]

/-- Product identity (Eq. 10) equating `(((k + 1) * lam m - 2 * k) * lam m ^ (k - 1)) / (lam m - 1)`
with `∏ j ∈ Finset.univ.erase m, (lam m - lam j)` for roots of `kGenFibCharPoly K k`. -/
theorem kGenFibCharPoly_product_identity {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)))
    (m : Fin k) :
    (((k + 1 : K) * lam m - (2 * k : K)) * lam m ^ (k - 1)) / (lam m - 1) =
      ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
  have hroot : (kGenFibCharPoly K k).IsRoot (lam m) :=
    ((kGenFibCharPoly_eq_prod_iff lam).mp hlam).2 m
  rw [← kGenFibCharPoly_derivative_eval hk hroot, prod_sub_eq_derivative_eval hlam m]

/-- Bridge between the Lagrange denominator reciprocal and `LinearRecurrence.nBonacciBinetCoeff`. -/
theorem inv_prod_sub_eq_nBonacciBinetCoeff {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)))
    (m : Fin k) :
    (∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹ =
      LinearRecurrence.nBonacciBinetCoeff k (lam m) / lam m ^ (k - 1) := by
  rw [← kGenFibCharPoly_product_identity hk hlam m, inv_div,
    LinearRecurrence.nBonacciBinetCoeff_def, div_div]

/-! ### Lagrange–Vandermonde power sums and initial-condition weight polynomials -/

/-- Lagrange–Vandermonde power-sum vanishing identity for exponents `d` with `d + 1 < k`. -/
theorem sum_pow_div_prod_sub_eq_zero_of_lt {K : Type*} [Field K] {k : ℕ} {lam : Fin k → K}
    (hlam : Function.Injective lam) {d : ℕ} (hd : d + 1 < k) :
    ∑ m : Fin k, lam m ^ d / ∏ j ∈ Finset.univ.erase m, (lam m - lam j) = 0 := by
  have hdeg : ((Polynomial.X : Polynomial K) ^ d).degree < #(Finset.univ : Finset (Fin k)) := by
    rw [Polynomial.degree_X_pow, Finset.card_fin]
    exact Nat.cast_lt.mpr (by omega)
  have hcoeff := Lagrange.coeff_eq_sum hlam.injOn hdeg
  rw [Finset.card_fin, Polynomial.coeff_X_pow, ite_eq_right (fun h ↦ by omega)] at hcoeff
  simpa using hcoeff.symm

/-- Lagrange–Vandermonde power-sum identity for exponent `k - 1` when `1 ≤ k`. -/
theorem sum_pow_div_prod_sub_eq_one {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {lam : Fin k → K} (hlam : Function.Injective lam) :
    ∑ m : Fin k, lam m ^ (k - 1) / ∏ j ∈ Finset.univ.erase m, (lam m - lam j) = 1 := by
  have hdeg : ((Polynomial.X : Polynomial K) ^ (k - 1)).degree <
      #(Finset.univ : Finset (Fin k)) := by
    rw [Polynomial.degree_X_pow, Finset.card_fin]
    exact Nat.cast_lt.mpr (by omega)
  have hcoeff := Lagrange.coeff_eq_sum hlam.injOn hdeg
  rw [Finset.card_fin, Polynomial.coeff_X_pow_self] at hcoeff
  simpa using hcoeff.symm

/-- Weight polynomial $W_{k,r}(x) = x^{k-1-r} - \sum_{i=1}^{k-1-r} x^{k-1-r-i}$ associated with
the $r$-th initial condition of a $k$-generalized Fibonacci-like sequence. -/
@[expose] noncomputable def fibLikeWeightPoly (K : Type*) [CommRing K] (k r : ℕ) : Polynomial K :=
  Polynomial.X ^ (k - 1 - r) -
    ∑ i ∈ Finset.Icc 1 (k - 1 - r), Polynomial.X ^ ((k - 1 - r) - i)

/-- Definitional unfolding lemma for `fibLikeWeightPoly`. -/
theorem fibLikeWeightPoly_def (K : Type*) [CommRing K] (k r : ℕ) :
    fibLikeWeightPoly K k r =
      Polynomial.X ^ (k - 1 - r) -
        ∑ i ∈ Finset.Icc 1 (k - 1 - r), Polynomial.X ^ ((k - 1 - r) - i) :=
  rfl

/-- Evaluation of `fibLikeWeightPoly K k r` at `x : K`. -/
@[simp, grind =]
theorem fibLikeWeightPoly_eval (K : Type*) [CommRing K] (k r : ℕ) (x : K) :
    (fibLikeWeightPoly K k r).eval x =
      x ^ (k - 1 - r) - ∑ i ∈ Finset.Icc 1 (k - 1 - r), x ^ ((k - 1 - r) - i) := by
  simp only [fibLikeWeightPoly, eval_sub, eval_X_pow, eval_finsetSum]

private lemma sum_Icc_one_sub_eq_sum_range {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 d, f (d - i) = ∑ j ∈ Finset.range d, f j := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, Finset.sum_range_succ']
    congr 1
    have hcongr : ∑ i ∈ Finset.Icc 1 d, f (d + 1 - i) =
        ∑ i ∈ Finset.Icc 1 d, f ((d - i) + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.sub_add_comm (Finset.mem_Icc.mp hi).2]
    rw [hcongr, ih (fun j ↦ f (j + 1))]

private lemma degree_sum_X_pow_add_lt (K : Type*) [CommRing K] {a m k : ℕ} (hk : 1 ≤ k)
    (h : a + m ≤ k) :
    (∑ j ∈ Finset.range m, (Polynomial.X : Polynomial K) ^ (a + j)).degree < k := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine lt_of_le_of_lt (Finset.sup_le (a := ((k - 1 : ℕ) : WithBot ℕ)) fun j hj ↦ ?_)
    (Nat.cast_lt.mpr (Nat.sub_lt hk zero_lt_one))
  have hjm : j < m := Finset.mem_range.mp hj
  exact (Polynomial.degree_X_pow_le _).trans (Nat.cast_le.mpr (by omega))

/-- Orthogonality of the initial-condition weight polynomials `fibLikeWeightPoly K k r` against
monomials `lam m ^ n` for `n, r < k` over distinct roots `lam` of `kGenFibCharPoly K k`. -/
theorem sum_X_pow_mul_fibLikeWeightPoly_div_prod_sub {K : Type*} [Field K] {k : ℕ}
    {lam : Fin k → K} (hlam : Function.Injective lam)
    (hroots : ∀ m : Fin k, (kGenFibCharPoly K k).IsRoot (lam m))
    {n r : ℕ} (hn : n < k) (hr : r < k) :
    ∑ m : Fin k, (lam m ^ n * (fibLikeWeightPoly K k r).eval (lam m)) /
        ∏ j ∈ Finset.univ.erase m, (lam m - lam j) =
      if n = r then 1 else 0 := by
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, d = k - 1 - r := ⟨k - 1 - r, rfl⟩
  set Q : Polynomial K :=
    Polynomial.X ^ (n + d) - ∑ j ∈ Finset.range d, Polynomial.X ^ (n + j)
  have hQ_eval : ∀ x : K, Q.eval x = x ^ n * (fibLikeWeightPoly K k r).eval x := by
    intro x
    rw [fibLikeWeightPoly_eval, ← hd_eq, sum_Icc_one_sub_eq_sum_range d (fun j ↦ x ^ j), mul_sub,
      Finset.mul_sum]
    simp only [Q, eval_sub, eval_finsetSum, eval_mul, eval_X_pow, pow_add]
  simp_rw [← hQ_eval (lam _)]
  by_cases hnr : n ≤ r
  · have hnd_lt : n + d < k := by omega
    have hQ_deg : Q.degree < #(Finset.univ : Finset (Fin k)) := by
      rw [Finset.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt ((Polynomial.degree_X_pow_le _).trans_lt (Nat.cast_lt.mpr hnd_lt))
          (degree_sum_X_pow_add_lt K (by omega) (by omega)))
    have hcoeff := Lagrange.coeff_eq_sum hlam.injOn hQ_deg
    rw [Finset.card_fin] at hcoeff
    rw [← hcoeff]
    simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    have hzero : ∑ j ∈ Finset.range d, (if k - 1 = n + j then (1 : K) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        have hjd : j < d := Finset.mem_range.mp hj
        ite_eq_right (fun h ↦ by omega)
    rw [hzero, sub_zero]
    have hiff : k - 1 = n + d ↔ n = r := by omega
    simp only [hiff]
  · have hnr_gt : r < n := Nat.lt_of_not_ge hnr
    rw [ite_eq_right (fun h ↦ by omega)]
    obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, t = n - r - 1 := ⟨n - r - 1, rfl⟩
    set S : Polynomial K := ∑ i ∈ Finset.range (r + 1), Polynomial.X ^ (t + i)
    have hQS_poly : Polynomial.X ^ t * kGenFibCharPoly K k = Q - S := by
      have hsplit : ∑ i ∈ Finset.range k, (Polynomial.X : Polynomial K) ^ (t + i) =
          S + ∑ i ∈ Finset.Ico (r + 1) k, Polynomial.X ^ (t + i) := by
        simpa [S] using (Finset.sum_range_add_sum_Ico
          (fun i ↦ (Polynomial.X : Polynomial K) ^ (t + i)) (by omega : r + 1 ≤ k)).symm
      have hico : ∑ i ∈ Finset.Ico (r + 1) k, (Polynomial.X : Polynomial K) ^ (t + i) =
          ∑ j ∈ Finset.range d, Polynomial.X ^ (n + j) := by
        rw [Finset.sum_Ico_eq_sum_range, show k - (r + 1) = d by omega]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show t + (r + 1 + j) = n + j by omega]
      rw [kGenFibCharPoly_eq, mul_sub, Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      simp_rw [← pow_add]
      rw [show t + k = n + d by omega, hsplit, hico]
      simp only [Q]
      ring
    have hQS_eval : ∀ m : Fin k, Q.eval (lam m) = S.eval (lam m) := fun m ↦ by
      have h0 : (Q - S).eval (lam m) = 0 := by
        rw [← hQS_poly, eval_mul, (hroots m).eq_zero, mul_zero]
      rwa [eval_sub, sub_eq_zero] at h0
    simp_rw [hQS_eval]
    have hS_deg : S.degree < #(Finset.univ : Finset (Fin k)) := by
      rw [Finset.card_fin]
      dsimp only [S]
      exact degree_sum_X_pow_add_lt K (by omega) (by omega)
    have hcoeff := Lagrange.coeff_eq_sum hlam.injOn hS_deg
    rw [Finset.card_fin] at hcoeff
    rw [← hcoeff]
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    exact Finset.sum_eq_zero fun i hi ↦
      have hir : i < r + 1 := Finset.mem_range.mp hi
      ite_eq_right (fun h ↦ by omega)

/-! ### Vandermonde eigenvector linear independence and basis -/

/-- For an injective tuple `lam : Fin k → K` over a field `K`, the Vandermonde eigenvectors
`kGenFibEigenvec lam` are linearly independent in `Fin k → K`. -/
theorem linearIndependent_kGenFibEigenvec {K : Type*} [Field K] {k : ℕ} {lam : Fin k → K}
    (hlam : Function.Injective lam) :
    LinearIndependent K (kGenFibEigenvec lam) := by
  have hdet : (Matrix.vandermonde lam).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  have hrow : LinearIndependent K (fun m : Fin k ↦ Matrix.vandermonde lam m) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  convert hrow using 1
  ext m i
  simp [kGenFibEigenvec_apply, Matrix.vandermonde_apply]

/-- For an injective tuple `lam : Fin k → K` over a field `K`, the Vandermonde eigenvectors
`kGenFibEigenvec lam` form a basis of `Fin k → K`. -/
noncomputable def basis_kGenFibEigenvec {K : Type*} [Field K] {k : ℕ} {lam : Fin k → K}
    (hlam : Function.Injective lam) :
    Module.Basis (Fin k) K (Fin k → K) :=
  match k, lam, hlam with
  | 0, _, _ => Module.Basis.empty (Fin 0 → K)
  | _ + 1, _, hlam =>
    basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_kGenFibEigenvec hlam) (by simp)

/-- The underlying family of vectors of `basis_kGenFibEigenvec hlam` is `kGenFibEigenvec lam`. -/
@[simp]
theorem coe_basis_kGenFibEigenvec {K : Type*} [Field K] {k : ℕ} {lam : Fin k → K}
    (hlam : Function.Injective lam) :
    ⇑(basis_kGenFibEigenvec hlam) = kGenFibEigenvec lam := by
  cases k with
  | zero => ext m; exact Fin.elim0 m
  | succ k => simp [basis_kGenFibEigenvec]

/-! ### Tetrabonacci quartic root separation -/

/-- Any two roots of the tetrabonacci characteristic polynomial `X ^ 4 - X ^ 3 - X ^ 2 - X - 1`
in a characteristic-zero integral domain that have equal derivative values are equal. -/
theorem quartic_root_eq_of_deriv_eq {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    {x y : K}
    (hx : x ^ 4 - x ^ 3 - x ^ 2 - x - 1 = 0)
    (hy : y ^ 4 - y ^ 3 - y ^ 2 - y - 1 = 0)
    (hderiv : 4 * x ^ 3 - 3 * x ^ 2 - 2 * x - 1 = 4 * y ^ 3 - 3 * y ^ 2 - 2 * y - 1) :
    x = y := by
  set gx : K := 4 * x ^ 3 - 3 * x ^ 2 - 2 * x - 1
  set gy : K := 4 * y ^ 3 - 3 * y ^ 2 - 2 * y - 1
  have h20249 : (20249 : K) * x = (20249 : K) * y := by
    linear_combination
      (115 * (gx ^ 2 + gx * gy + gy ^ 2) - 1131 * (gx + gy) - 723) * hderiv -
      (7360 * x ^ 5 - 9200 * x ^ 4 - 460 * x ^ 3 - 12461 * x ^ 2 + 19973 * x + 4044) * hx +
      (7360 * y ^ 5 - 9200 * y ^ 4 - 460 * y ^ 3 - 12461 * y ^ 2 + 19973 * y + 4044) * hy
  have hmul : (20249 : K) * (x - y) = 0 := by linear_combination h20249
  rcases mul_eq_zero.mp hmul with h0 | hxy
  · exact absurd h0 (by norm_num)
  · exact sub_eq_zero.mp hxy

end Papers.arxiv_2209_03165
