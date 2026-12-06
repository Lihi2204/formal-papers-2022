module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic

/-!
# Mahler Coefficients for Partial Fractions

Universal Mahler coefficients `𝕍^m_k ∈ ℚ` and field-valued Mahler coefficients `V^m_k(α) ∈ K`
governing the action of the Mahler endomorphism `σ(f(x)) = f(x^p)` on partial fraction
expansions `(x - α^p)^{-m}`, proven under standard Lean axioms.

## Main declarations

* `cyclotomicSumPoly`: the polynomial `1 + X + ⋯ + X^{p-1} ∈ ℚ[X]`.
* `taylorInvCoeff` and `taylorInvPoly`: constructive truncated power-series inversion of a
  polynomial `Q ∈ ℚ[X]` with nonzero constant term modulo `X^N`.
* `universalMahlerCoeff` and `universalMahlerPoly`: the universal rational coefficients
  `𝕍^m_k ∈ ℚ` defined from the truncated Taylor inverse of `(1 + X + ⋯ + X^{p-1})^m` at `X = 1`.
* `mahlerCoeff`: the Mahler coefficients `V^m_k(α) = 𝕍^m_k · α^{k - p m} ∈ K` for `α ∈ Kˣ`.
* `universalMahlerPoly_modEq` and `universalMahlerCoeff_eq_iterated_deriv`: the truncated Taylor
  congruence `(1 + X + ⋯ + X^{p-1})^m * P(X) ≡ 1 [MOD (X - 1)^m]` and derivative formula.
* `mahlerOp_inv_sub_pow_eq_of_isPrimitiveRoot`, `mahlerOp_inv_sub_pow_eq`, and
  `mahlerOp_inv_sub_pow_inv_eq`: partial fraction expansion of `σ((X - α^p)^{-m})` and
  `σ((X - β)^{-m})`.
* `universalMahlerCoeff_self` and `mahlerCoeff_self`: closed-form top Mahler coefficients
  `𝕍^m_m = p^{-m}` and `V^m_m(α) = p^{-m} α^{m - p m}`.

## Source correspondence

* Section 2.4 (`arXiv:2202.09805v1`, `sec:mahler-coefficients`):
  - Equation `eq:mahler-coefficients`: `mahlerOp_inv_sub_pow_eq`,
    `mahlerOp_inv_sub_pow_eq_of_isPrimitiveRoot`, `mahlerOp_inv_sub_pow_inv_eq`.
  - Lemma `lem:mahler-coefficients` and Equation `eq:taylor-coefficients`:
    `mahlerCoeff_eq_universal_mul`, `universalMahlerPoly_modEq`,
    `universalMahlerCoeff_eq_iterated_deriv`.
  - Corollary `cor:top-coefficient`: `universalMahlerCoeff_self`, `mahlerCoeff_self`.
  - Example `eg:coefficients`: `universalMahlerCoeff_three_two_two`,
    `universalMahlerCoeff_three_two_one`, `mahlerOp_inv_sub_pow_three_two_example`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc

section CyclotomicSum

/-- The geometric sum polynomial `1 + X + ⋯ + X^{p-1} ∈ ℚ[X]`. -/
@[expose] noncomputable def cyclotomicSumPoly (p : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range p, Polynomial.X ^ j

lemma cyclotomicSumPoly_def (p : ℕ) :
    cyclotomicSumPoly p = ∑ j ∈ Finset.range p, Polynomial.X ^ j :=
  rfl

@[simp]
lemma cyclotomicSumPoly_zero : cyclotomicSumPoly 0 = 0 := by
  simp [cyclotomicSumPoly]

@[simp]
lemma cyclotomicSumPoly_one : cyclotomicSumPoly 1 = 1 := by
  simp [cyclotomicSumPoly]

lemma cyclotomicSumPoly_succ (p : ℕ) :
    cyclotomicSumPoly (p + 1) = cyclotomicSumPoly p + Polynomial.X ^ p := by
  simp [cyclotomicSumPoly, Finset.sum_range_succ]

/-- Multiplying `1 + X + ⋯ + X^{p-1}` by `X - 1` yields `X^p - 1`. -/
lemma sub_one_mul_cyclotomicSumPoly (p : ℕ) :
    (Polynomial.X - 1) * cyclotomicSumPoly p = Polynomial.X ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [cyclotomicSumPoly_succ, mul_add, ih, pow_succ']
    ring

/-- Evaluating `1 + X + ⋯ + X^{p-1}` at `1` yields `p`. -/
@[simp]
lemma cyclotomicSumPoly_eval_one (p : ℕ) : (cyclotomicSumPoly p).eval 1 = (p : ℚ) := by
  simp [cyclotomicSumPoly]

/-- The shifted polynomial `(cyclotomicSumPoly p).comp (1 + X)` has constant term `p`. -/
@[simp]
lemma cyclotomicSumPoly_comp_one_add_X_coeff_zero (p : ℕ) :
    ((cyclotomicSumPoly p).comp (1 + Polynomial.X)).coeff 0 = (p : ℚ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

/-- The `m`-th power `((cyclotomicSumPoly p).comp (1 + X))^m` has constant term `p^m`. -/
@[simp]
lemma cyclotomicSumPoly_comp_one_add_X_pow_coeff_zero (p m : ℕ) :
    (((cyclotomicSumPoly p).comp (1 + Polynomial.X)) ^ m).coeff 0 = (p : ℚ) ^ m := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, cyclotomicSumPoly_comp_one_add_X_coeff_zero]

end CyclotomicSum

section TruncatedTaylorInverse

/-- Recursive coefficients `c_r ∈ ℚ` of the formal power-series inverse of `Q ∈ ℚ[X]`,
satisfying `(Q * ∑_{r < N} c_r X^r).coeff r = δ_{r, 0}` whenever `Q.coeff 0 ≠ 0`. -/
def taylorInvCoeff (Q : ℚ[X]) : ℕ → ℚ
  | 0 => (Q.coeff 0)⁻¹
  | r + 1 =>
    -(Q.coeff 0)⁻¹ *
      ∑ j ∈ (Finset.Icc 1 (r + 1)).attach,
        Q.coeff j.1 * taylorInvCoeff Q (r + 1 - j.1)
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).1
  omega

@[simp]
lemma taylorInvCoeff_zero (Q : ℚ[X]) : taylorInvCoeff Q 0 = (Q.coeff 0)⁻¹ := by
  rw [taylorInvCoeff]

lemma taylorInvCoeff_succ (Q : ℚ[X]) (r : ℕ) :
    taylorInvCoeff Q (r + 1) =
      -(Q.coeff 0)⁻¹ *
        ∑ j ∈ Finset.Icc 1 (r + 1), Q.coeff j * taylorInvCoeff Q (r + 1 - j) := by
  rw [taylorInvCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (r + 1)) (fun j ↦ Q.coeff j * taylorInvCoeff Q (r + 1 - j))

/-- The degree `< N` truncated Taylor inverse polynomial `∑_{r < N} taylorInvCoeff Q r * X^r`. -/
@[expose] noncomputable def taylorInvPoly (Q : ℚ[X]) (N : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range N, Polynomial.C (taylorInvCoeff Q r) * Polynomial.X ^ r

lemma taylorInvPoly_def (Q : ℚ[X]) (N : ℕ) :
    taylorInvPoly Q N =
      ∑ r ∈ Finset.range N, Polynomial.C (taylorInvCoeff Q r) * Polynomial.X ^ r :=
  rfl

@[simp]
lemma taylorInvPoly_zero (Q : ℚ[X]) : taylorInvPoly Q 0 = 0 := by
  simp [taylorInvPoly]

lemma taylorInvPoly_coeff (Q : ℚ[X]) (N r : ℕ) :
    (taylorInvPoly Q N).coeff r = if r < N then taylorInvCoeff Q r else 0 := by
  rw [taylorInvPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hr : r < N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Eq.symm h) hbr
    · intro hmem
      exact absurd (Finset.mem_range.mpr hr) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    refine ite_eq_right_iff.mpr fun hbr ↦ ?_
    subst hbr
    exact absurd (Finset.mem_range.mp hb) hr

lemma natDegree_taylorInvPoly_le (Q : ℚ[X]) {N : ℕ} (hN : 1 ≤ N) :
    (taylorInvPoly Q N).natDegree ≤ N - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
  rw [taylorInvPoly_coeff]
  exact ite_eq_right_iff.mpr fun hlt ↦ by omega

/-- For `r < N` and `Q.coeff 0 ≠ 0`, the `r`-th coefficient of `Q * taylorInvPoly Q N` is `1`
if `r = 0` and `0` otherwise. -/
lemma mul_taylorInvPoly_coeff (Q : ℚ[X]) (hQ0 : Q.coeff 0 ≠ 0) {N r : ℕ} (hr : r < N) :
    (Q * taylorInvPoly Q N).coeff r = if r = 0 then 1 else 0 := by
  rw [Polynomial.coeff_mul]
  have hsum :
      (∑ x ∈ Finset.antidiagonal r, Q.coeff x.1 * (taylorInvPoly Q N).coeff x.2) =
        ∑ j ∈ Finset.range (r + 1), Q.coeff j * taylorInvCoeff Q (r - j) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦ Q.coeff j * (taylorInvPoly Q N).coeff k)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt : r - j < N := by omega
    rw [taylorInvPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  rw [hsum]
  cases r with
  | zero =>
    simp [mul_inv_cancel₀ hQ0]
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hrange :
        Finset.range (r + 2) = insert 0 (Finset.Icc 1 (r + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 (r + 1) := by simp
    rw [hrange, Finset.sum_insert hnotmem, Nat.sub_zero, taylorInvCoeff_succ]
    have hcancel : Q.coeff 0 * -(Q.coeff 0)⁻¹ = -1 := by
      rw [mul_neg, mul_inv_cancel₀ hQ0]
    linear_combination
      (∑ j ∈ Finset.Icc 1 (r + 1), Q.coeff j * taylorInvCoeff Q (r + 1 - j)) * hcancel

/-- `X^N` divides `Q * taylorInvPoly Q N - 1` whenever `Q.coeff 0 ≠ 0`. -/
lemma X_pow_dvd_mul_taylorInvPoly_sub_one (Q : ℚ[X]) (hQ0 : Q.coeff 0 ≠ 0) (N : ℕ) :
    Polynomial.X ^ N ∣ Q * taylorInvPoly Q N - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro r hr
  rw [Polynomial.coeff_sub, mul_taylorInvPoly_coeff Q hQ0 hr, Polynomial.coeff_one]
  split_ifs <;> simp

end TruncatedTaylorInverse

section UniversalMahlerCoefficients

/-- The shifted polynomial `Q_{p, m}(t) = (cyclotomicSumPoly p).comp (1 + X) ^ m ∈ ℚ[X]`. -/
@[expose] noncomputable def shiftedCyclotomicPow (p m : ℕ) : ℚ[X] :=
  ((cyclotomicSumPoly p).comp (1 + Polynomial.X)) ^ m

lemma shiftedCyclotomicPow_def (p m : ℕ) :
    shiftedCyclotomicPow p m = ((cyclotomicSumPoly p).comp (1 + Polynomial.X)) ^ m :=
  rfl

lemma shiftedCyclotomicPow_coeff_zero_ne_zero {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (shiftedCyclotomicPow p m).coeff 0 ≠ 0 := by
  rw [shiftedCyclotomicPow, cyclotomicSumPoly_comp_one_add_X_pow_coeff_zero]
  exact pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))

/-- The universal Mahler coefficient `𝕍^m_k ∈ ℚ` for `1 ≤ p`, `1 ≤ m`, and `1 ≤ k ≤ m`,
defined as the coefficient of `(X - 1)^{m - k}` in the truncated Taylor inverse of
`(1 + X + ⋯ + X^{p-1})^m` at `X = 1` (and `0` outside the valid index range). -/
@[expose] noncomputable def universalMahlerCoeff (p m k : ℕ) : ℚ :=
  if 1 ≤ p ∧ 1 ≤ m ∧ 1 ≤ k ∧ k ≤ m then
    taylorInvCoeff (shiftedCyclotomicPow p m) (m - k)
  else 0

lemma universalMahlerCoeff_def (p m k : ℕ) :
    universalMahlerCoeff p m k =
      if 1 ≤ p ∧ 1 ≤ m ∧ 1 ≤ k ∧ k ≤ m then
        taylorInvCoeff (shiftedCyclotomicPow p m) (m - k)
      else 0 :=
  rfl

lemma universalMahlerCoeff_of_valid {p m k : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    universalMahlerCoeff p m k = taylorInvCoeff (shiftedCyclotomicPow p m) (m - k) := by
  simp [universalMahlerCoeff, hp, hm, hk1, hkm]

/-- The truncated Taylor polynomial `∑_{k=1}^m 𝕍^m_k (X - 1)^{m - k} ∈ ℚ[X]`. -/
@[expose] noncomputable def universalMahlerPoly (p m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Icc 1 m, Polynomial.C (universalMahlerCoeff p m k) * (Polynomial.X - 1) ^ (m - k)

lemma universalMahlerPoly_def (p m : ℕ) :
    universalMahlerPoly p m =
      ∑ k ∈ Finset.Icc 1 m,
        Polynomial.C (universalMahlerCoeff p m k) * (Polynomial.X - 1) ^ (m - k) :=
  rfl

lemma natDegree_universalMahlerPoly_le (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (universalMahlerPoly p m).natDegree ≤ m - 1 := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  omega

/-- Substituting `X = 1 + t` into `universalMahlerPoly p m` recovers the truncated Taylor inverse
polynomial `taylorInvPoly (shiftedCyclotomicPow p m) m`. -/
lemma universalMahlerPoly_comp_one_add_X {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (universalMahlerPoly p m).comp (1 + Polynomial.X) =
      taylorInvPoly (shiftedCyclotomicPow p m) m := by
  rw [universalMahlerPoly, Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_left]
  rw [taylorInvPoly]
  refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 : k₁ ≤ m := (Finset.mem_Icc.mp hk₁).2
    have h2 : k₂ ≤ m := (Finset.mem_Icc.mp hk₂).2
    omega
  · intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    refine ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    rw [universalMahlerCoeff_of_valid hp hm hk1 hkm]

/-- `(X - 1)^m` divides `(cyclotomicSumPoly p)^m * universalMahlerPoly p m - 1` in `ℚ[X]`. -/
theorem X_sub_one_pow_dvd_universalMahlerPoly {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (Polynomial.X - 1) ^ m ∣ (cyclotomicSumPoly p) ^ m * universalMahlerPoly p m - 1 := by
  have hdvd : Polynomial.X ^ m ∣
      shiftedCyclotomicPow p m * taylorInvPoly (shiftedCyclotomicPow p m) m - 1 :=
    X_pow_dvd_mul_taylorInvPoly_sub_one (shiftedCyclotomicPow p m)
      (shiftedCyclotomicPow_coeff_zero_ne_zero hp m) m
  have hcomp :
      ((Polynomial.X : ℚ[X]) ^ m).comp (Polynomial.X - 1) ∣
        (shiftedCyclotomicPow p m * taylorInvPoly (shiftedCyclotomicPow p m) m - 1).comp
          (Polynomial.X - 1) := by
    rcases hdvd with ⟨C, hC⟩
    refine ⟨C.comp (Polynomial.X - 1), ?_⟩
    rw [← Polynomial.mul_comp, ← hC]
  rw [Polynomial.pow_comp, Polynomial.X_comp] at hcomp
  have hpoly :
      (shiftedCyclotomicPow p m * taylorInvPoly (shiftedCyclotomicPow p m) m - 1).comp
          (Polynomial.X - 1) =
        (cyclotomicSumPoly p) ^ m * universalMahlerPoly p m - 1 := by
    rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp,
      ← universalMahlerPoly_comp_one_add_X hp hm, shiftedCyclotomicPow, Polynomial.pow_comp,
      Polynomial.comp_assoc, Polynomial.comp_assoc]
    have h1 : (1 + Polynomial.X : ℚ[X]).comp (Polynomial.X - 1) = Polynomial.X := by
      simp
    simp only [h1, Polynomial.comp_X]
  rwa [hpoly] at hcomp

/-- Truncated Taylor congruence in `ℚ[X] / ((X - 1)^m)`:
`(1 + X + ⋯ + X^{p-1})^m * universalMahlerPoly p m = 1` modulo `(X - 1)^m`. -/
theorem universalMahlerPoly_quotient_eq_one {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    Ideal.Quotient.mk (Ideal.span {((Polynomial.X - 1 : ℚ[X]) ^ m)})
      ((cyclotomicSumPoly p) ^ m * universalMahlerPoly p m) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {((Polynomial.X - 1 : ℚ[X]) ^ m)})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact X_sub_one_pow_dvd_universalMahlerPoly hp hm

/-- Evaluating the `n`-th iterated derivative of `(X - C a)^r` at `a` yields `r!` if `n = r`
and `0` otherwise. -/
lemma iterated_deriv_X_sub_C_pow_eval (a : ℚ) (n r : ℕ) :
    ((Polynomial.derivative^[n]) ((Polynomial.X - Polynomial.C a) ^ r)).eval a =
      if n = r then (r.factorial : ℚ) else 0 := by
  induction n generalizing r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self]
    cases r with
    | zero => simp
    | succ r => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | zero =>
      simp
    | succ r =>
      have hderiv :
          Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (r + 1)) =
            Polynomial.C ((r + 1 : ℕ) : ℚ) * (Polynomial.X - Polynomial.C a) ^ r := by
        rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]
        simp
      have hiter :
          ∀ d : ℕ, ∀ P : ℚ[X],
            (Polynomial.derivative^[d]) (Polynomial.C ((r + 1 : ℕ) : ℚ) * P) =
              Polynomial.C ((r + 1 : ℕ) : ℚ) * (Polynomial.derivative^[d]) P := by
        intro d
        induction d with
        | zero => intro P; simp
        | succ d ihd =>
          intro P
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihd,
            Polynomial.derivative_C_mul]
      rw [hderiv, hiter, Polynomial.eval_mul, Polynomial.eval_C, ih r]
      by_cases hnr : n = r
      · subst hnr
        simp [Nat.factorial_succ]
      · simp [hnr]

/-- Derivative formula for universal Mahler coefficients:
`𝕍^m_k = ((derivative^[m - k]) (universalMahlerPoly p m)).eval 1 / (m - k)!`. -/
theorem universalMahlerCoeff_eq_iterated_deriv {p m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    universalMahlerCoeff p m k =
      ((Polynomial.derivative^[m - k]) (universalMahlerPoly p m)).eval 1 /
        ((m - k).factorial : ℚ) := by
  have hiter_add :
      ∀ d : ℕ, ∀ P Q : ℚ[X],
        (Polynomial.derivative^[d]) (P + Q) =
          (Polynomial.derivative^[d]) P + (Polynomial.derivative^[d]) Q := by
    intro d
    induction d with
    | zero => intro P Q; simp
    | succ d ihd =>
      intro P Q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ihd, Polynomial.derivative_add]
  have hiter_sum :
      ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]) (d : ℕ),
        (Polynomial.derivative^[d]) (∑ i ∈ s, f i) =
          ∑ i ∈ s, (Polynomial.derivative^[d]) (f i) := by
    classical
    intro s f d
    induction s using Finset.induction_on with
    | empty =>
      induction d with
      | zero => simp
      | succ _ =>
        simp [Function.iterate_succ_apply']
    | @insert a s ha ihs =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hiter_add, ihs]
  have hiter_C_mul :
      ∀ (d : ℕ) (c : ℚ) (P : ℚ[X]),
        (Polynomial.derivative^[d]) (Polynomial.C c * P) =
          Polynomial.C c * (Polynomial.derivative^[d]) P := by
    intro d
    induction d with
    | zero => intro c P; simp
    | succ d ihd =>
      intro c P
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihd,
        Polynomial.derivative_C_mul]
  rw [universalMahlerPoly, hiter_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have h1 : (1 : ℚ[X]) = Polynomial.C (1 : ℚ) := by simp
  rw [Finset.sum_eq_single k]
  · rw [hiter_C_mul, Polynomial.eval_mul, Polynomial.eval_C, h1,
      iterated_deriv_X_sub_C_pow_eval 1 (m - k) (m - k),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hfac : ((m - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · intro j hj hjk
    rw [hiter_C_mul, Polynomial.eval_mul, Polynomial.eval_C, h1,
      iterated_deriv_X_sub_C_pow_eval 1 (m - k) (m - j)]
    have hne : m - k ≠ m - j := by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      omega
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkm⟩) hmem

/-- Top universal Mahler coefficient: `𝕍^m_m = p^{-m}` for `1 ≤ p` and `1 ≤ m`. -/
theorem universalMahlerCoeff_self {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    universalMahlerCoeff p m m = ((p : ℚ) ^ m)⁻¹ := by
  rw [universalMahlerCoeff_of_valid hp hm hm le_rfl, Nat.sub_self, taylorInvCoeff_zero,
    shiftedCyclotomicPow, cyclotomicSumPoly_comp_one_add_X_pow_coeff_zero]

end UniversalMahlerCoefficients

section FieldMahlerCoefficients

variable {K : Type*} [Field K] [CharZero K]

/-- The Mahler coefficient `V^m_k(α) = 𝕍^m_k · α^{k - p m} ∈ K` for `α ∈ Kˣ`. -/
@[expose] noncomputable def mahlerCoeff (p m k : ℕ) (α : Kˣ) : K :=
  algebraMap ℚ K (universalMahlerCoeff p m k) * ((α : K) ^ ((k : ℤ) - (p * m : ℤ)))

lemma mahlerCoeff_def (p m k : ℕ) (α : Kˣ) :
    mahlerCoeff p m k α =
      algebraMap ℚ K (universalMahlerCoeff p m k) * ((α : K) ^ ((k : ℤ) - (p * m : ℤ))) :=
  rfl

/-- `V^m_k(α) = 𝕍^m_k · α^{k - p m}`. -/
theorem mahlerCoeff_eq_universal_mul (p m k : ℕ) (α : Kˣ) :
    mahlerCoeff p m k α =
      algebraMap ℚ K (universalMahlerCoeff p m k) * ((α : K) ^ ((k : ℤ) - (p * m : ℤ))) :=
  rfl

@[simp]
lemma mahlerCoeff_one (p m k : ℕ) :
    mahlerCoeff p m k (1 : Kˣ) = algebraMap ℚ K (universalMahlerCoeff p m k) := by
  simp [mahlerCoeff]

/-- Top Mahler coefficient: `V^m_m(α) = p^{-m} α^{m - p m}` for `1 ≤ p` and `1 ≤ m`. -/
theorem mahlerCoeff_self {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (α : Kˣ) :
    mahlerCoeff p m m α = ((p : K) ^ m)⁻¹ * ((α : K) ^ ((m : ℤ) - (p * m : ℤ))) := by
  rw [mahlerCoeff, universalMahlerCoeff_self hp hm, map_inv₀, map_pow, map_natCast]

/-- Scaling by a `p`-th root of unity `ζ`: `V^m_k(ζ^i α) = ζ^{i k} V^m_k(α)`. -/
theorem mahlerCoeff_mul_unit_pow_of_pow_eq_one (p m k : ℕ) {ζ : Kˣ} (hζ : ζ ^ p = 1)
    (i : ℕ) (α : Kˣ) :
    mahlerCoeff p m k (ζ ^ i * α) = (ζ : K) ^ (i * k) * mahlerCoeff p m k α := by
  rw [mahlerCoeff, mahlerCoeff, Units.val_mul, mul_zpow]
  have hζ_pow : ((ζ ^ i : Kˣ) : K) ^ ((k : ℤ) - (p * m : ℤ)) = (ζ : K) ^ (i * k) := by
    have hunit : (ζ ^ i) ^ ((k : ℤ) - (p * m : ℤ)) = ζ ^ (i * k) := by
      rw [zpow_sub, zpow_natCast, ← Nat.cast_mul, zpow_natCast, ← pow_mul, ← pow_mul]
      have hpm : ζ ^ (i * (p * m)) = 1 := by
        calc ζ ^ (i * (p * m)) = (ζ ^ p) ^ (i * m) := by
              rw [← pow_mul]
              congr 1
              ring
          _ = 1 ^ (i * m) := by rw [hζ]
          _ = 1 := one_pow _
      rw [hpm, inv_one, mul_one]
    exact_mod_cast hunit
  rw [hζ_pow]
  ring

/-- Specialization of `mahlerCoeff_mul_unit_pow_of_pow_eq_one` to
`sys : CompatibleRootsOfUnity K p`. -/
lemma mahlerCoeff_mul_rootUnit_pow {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 1 ≤ p)
    (m k i : ℕ) (α : Kˣ) :
    mahlerCoeff p m k ((sys.rootUnit hp 1) ^ i * α) =
      (sys.root 1) ^ (i * k) * mahlerCoeff p m k α := by
  have hζ : (sys.rootUnit hp 1) ^ p = 1 := Units.ext (by simpa using sys.root_pow_prime_pow_self 1)
  exact mahlerCoeff_mul_unit_pow_of_pow_eq_one p m k hζ i α

end FieldMahlerCoefficients

section PartialFractionAction

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Factorization `X^p - 1 = ∏_{i < p} (X - C(ζ^i))` in `K[X]` for any primitive `p`-th root of
unity `ζ ∈ K` (`2 ≤ p`). -/
lemma X_pow_sub_one_eq_prod_primitiveRoot {p : ℕ} (hp : 2 ≤ p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    Polynomial.X ^ p - 1 =
      ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i)) := by
  have hp0 : 0 < p := by omega
  have hmonic_lhs : (Polynomial.X ^ p - (1 : K[X])).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hmonic_rhs :
      (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hdeg_lhs : (Polynomial.X ^ p - (1 : K[X])).natDegree = p := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdeg_rhs :
      (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdvd :
      (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))) ∣
        (Polynomial.X ^ p - 1) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      refine IsUnit.mk0 _ (sub_ne_zero.mpr fun h_eq ↦ hij ?_)
      exact hζ.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) h_eq
    · intro i _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm i p,
        pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hdvd_diff :
      (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))) ∣
        (Polynomial.X ^ p - 1 - ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))) :=
    dvd_sub hdvd dvd_rfl
  have hdeg_diff :
      (Polynomial.X ^ p - 1 -
          ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))).natDegree <
        (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))).natDegree := by
    have hle :
        (Polynomial.X ^ p - 1 -
            ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))).natDegree ≤
          p - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [Polynomial.coeff_sub, sub_eq_zero]
      rcases eq_or_lt_of_le (show p ≤ n by omega) with rfl | hgt
      · have h1 : (Polynomial.X ^ p - (1 : K[X])).coeff p = 1 := by
          have h := hmonic_lhs.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg_lhs] at h
        have h2 : (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ i))).coeff p = 1 := by
          have h := hmonic_rhs.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg_rhs] at h
        rw [h1, h2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    omega
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd_diff hdeg_diff)

/-- Cancellation identity for the cyclotomic sum polynomial at `ζ⁻¹ X`:
`(∑_{r < p} X^r).comp (C(ζ⁻¹) X) = C(ζ^i) * ∏_{j ∈ (range p).erase i} (X - C(ζ^j))`
when `ζ` is a primitive `p`-th root of unity and `i < p`. -/
lemma cyclotomicSumPoly_map_comp_inv_root {p : ℕ} (hp : 2 ≤ p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {i : ℕ} (hi : i ∈ Finset.range p) :
    ((cyclotomicSumPoly p).map (algebraMap ℚ K)).comp
        (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X) =
      Polynomial.C (ζ ^ i) *
        ∏ j ∈ (Finset.range p).erase i, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
  have hζ_ne : ζ ≠ 0 := (hζ.isUnit (by omega)).ne_zero
  have hζi_ne : ζ ^ i ≠ 0 := pow_ne_zero i hζ_ne
  have hXsub_ne : (Polynomial.X - Polynomial.C (ζ ^ i) : K[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  refine mul_left_cancel₀ hXsub_ne ?_
  have hlhs :
      (Polynomial.X - Polynomial.C (ζ ^ i)) *
          (((cyclotomicSumPoly p).map (algebraMap ℚ K)).comp
            (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)) =
        Polynomial.C (ζ ^ i) * (Polynomial.X ^ p - 1) := by
    have hmap :
        (Polynomial.X - (1 : K[X])) * ((cyclotomicSumPoly p).map (algebraMap ℚ K)) =
          Polynomial.X ^ p - 1 := by
      have h := congrArg (Polynomial.map (algebraMap ℚ K)) (sub_one_mul_cyclotomicSumPoly p)
      simpa using h
    have hcomp := congrArg (fun P : K[X] ↦ P.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)) hmap
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp] at hcomp
    have hfactor :
        Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X - 1 =
          Polynomial.C ((ζ ^ i)⁻¹) * (Polynomial.X - Polynomial.C (ζ ^ i)) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hζi_ne, map_one]
    have hpow :
        (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X) ^ p - 1 = Polynomial.X ^ p - 1 := by
      rw [mul_pow, ← map_pow, inv_pow, ← pow_mul, mul_comm i p, pow_mul, hζ.pow_eq_one,
        one_pow, inv_one, map_one, one_mul]
    rw [hfactor, hpow, mul_assoc] at hcomp
    have hmul := congrArg (fun P : K[X] ↦ Polynomial.C (ζ ^ i) * P) hcomp
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hζi_ne, map_one, one_mul] at hmul
    exact hmul
  rw [hlhs, X_pow_sub_one_eq_prod_primitiveRoot hp hζ, ← Finset.mul_prod_erase _ _ hi]
  ring

/-- Partial fraction expansion of `σ((X - 1)^{-m}) = (X^p - 1)^{-m}` for a primitive `p`-th root
of unity `ζ ∈ K` (`2 ≤ p`, `1 ≤ m`, `[CharZero K]`). -/
theorem mahlerOp_inv_sub_one_pow_eq_of_isPrimitiveRoot {p m : ℕ}
    (hp : 2 ≤ p) (hm : 1 ≤ m) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    mahlerOp p (by omega) (((RatFunc.X : RatFunc K) - 1)⁻¹ ^ m) =
      ∑ k ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range p,
        RatFunc.C (mahlerCoeff p m k ((hζ.isUnit (by omega)).unit ^ i)) *
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k := by
  have hp1 : 1 ≤ p := by omega
  have hζ_unit : IsUnit ζ := hζ.isUnit (by omega)
  have hζ_ne : ζ ≠ 0 := hζ_unit.ne_zero
  let ζU : Kˣ := hζ_unit.unit
  have hζU_coe : (ζU : K) = ζ := hζ_unit.unit_spec
  let R : K[X] := (universalMahlerPoly p m).map (algebraMap ℚ K)
  let Q : K[X] := (cyclotomicSumPoly p).map (algebraMap ℚ K)
  let L : ℕ → K[X] := fun i ↦
    ∏ j ∈ (Finset.range p).erase i, (Polynomial.X - Polynomial.C (ζ ^ j))
  let S : K[X] :=
    ∑ i ∈ Finset.range p,
      (L i) ^ m * Polynomial.C (ζ ^ (i * m)) *
        (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X))
  have hS_eq_one : S = 1 := by
    have hdvd_all : (Polynomial.X ^ p - (1 : K[X])) ^ m ∣ S - 1 := by
      rw [X_pow_sub_one_eq_prod_primitiveRoot hp hζ, ← Finset.prod_pow]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i hi j hj hij
        refine IsCoprime.pow ?_
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine IsUnit.mk0 _ (sub_ne_zero.mpr fun h_eq ↦ hij ?_)
        exact hζ.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) h_eq
      · intro i hi
        have hsplit :
            S - 1 =
              ((L i) ^ m * Polynomial.C (ζ ^ (i * m)) *
                  (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)) - 1) +
                ∑ j ∈ (Finset.range p).erase i,
                  (L j) ^ m * Polynomial.C (ζ ^ (j * m)) *
                    (R.comp (Polynomial.C ((ζ ^ j)⁻¹) * Polynomial.X)) := by
          dsimp only [S]
          rw [← Finset.add_sum_erase (Finset.range p) _ hi]
          ring
        rw [hsplit]
        refine dvd_add ?_ ?_
        · have hL_pow :
              (L i) ^ m * Polynomial.C (ζ ^ (i * m)) =
                (Q.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)) ^ m := by
            rw [cyclotomicSumPoly_map_comp_inv_root hp hζ hi, mul_pow, ← map_pow, pow_mul,
              mul_comm]
          rw [hL_pow]
          have hdvd_Q :
              (Polynomial.X - 1) ^ m ∣ Q ^ m * R - 1 := by
            have h := map_dvd (Polynomial.mapRingHom (algebraMap ℚ K))
              (X_sub_one_pow_dvd_universalMahlerPoly hp1 hm)
            simpa [Q, R] using h
          have hcomp :
              ((Polynomial.X - (1 : K[X])) ^ m).comp
                  (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X) ∣
                (Q ^ m * R - 1).comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X) := by
            rcases hdvd_Q with ⟨C, hC⟩
            refine ⟨C.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X), ?_⟩
            rw [← Polynomial.mul_comp, ← hC]
          simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.mul_comp,
            Polynomial.X_comp, Polynomial.one_comp] at hcomp
          have hfac :
              (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X - 1) ^ m =
                Polynomial.C (((ζ ^ i)⁻¹) ^ m) * (Polynomial.X - Polynomial.C (ζ ^ i)) ^ m := by
            rw [map_pow, ← mul_pow, mul_sub, ← map_mul,
              inv_mul_cancel₀ (pow_ne_zero i hζ_ne), map_one]
          rw [hfac] at hcomp
          exact dvd_trans (dvd_mul_left _ _) hcomp
        · refine Finset.dvd_sum fun j hj ↦ ?_
          have hij : i ∈ (Finset.range p).erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩
          have hdvd_Lj : (Polynomial.X - Polynomial.C (ζ ^ i)) ∣ L j :=
            Finset.dvd_prod_of_mem _ hij
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdvd_Lj m) _) _
    have hdeg_S_sub : (S - 1).natDegree < ((Polynomial.X ^ p - (1 : K[X])) ^ m).natDegree := by
      have hpm_pos : 0 < p * m := Nat.mul_pos (by omega) (by omega)
      have hdeg_denom : ((Polynomial.X ^ p - (1 : K[X])) ^ m).natDegree = p * m := by
        rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, mul_comm]
      rw [hdeg_denom]
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le S 1) ?_
      rw [Polynomial.natDegree_one, max_lt_iff]
      refine ⟨?_, hpm_pos⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hpm_pos, fun i hi ↦ ?_⟩
      have hdeg_Li : (L i).natDegree = p - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem hi,
          Finset.card_range, smul_eq_mul, mul_one]
      have hdeg_R : R.natDegree ≤ m - 1 :=
        le_trans Polynomial.natDegree_map_le (natDegree_universalMahlerPoly_le p hm)
      have hdeg_Rcomp : (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)).natDegree ≤ m - 1 := by
        refine le_trans Polynomial.natDegree_comp_le ?_
        have hdeg_lin : (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        calc R.natDegree * (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X).natDegree
            ≤ (m - 1) * 1 := Nat.mul_le_mul hdeg_R hdeg_lin
          _ = m - 1 := mul_one _
      have hdeg_Lpow : ((L i) ^ m).natDegree ≤ (p - 1) * m := by
        rw [Polynomial.natDegree_pow, hdeg_Li, mul_comm]
      have hdeg_Cζ : (Polynomial.C (ζ ^ (i * m))).natDegree = 0 := Polynomial.natDegree_C _
      have hdeg_mul1 : ((L i) ^ m * Polynomial.C (ζ ^ (i * m))).natDegree ≤ (p - 1) * m :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have hdeg_mul2 :
          ((L i) ^ m * Polynomial.C (ζ ^ (i * m)) *
              (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X))).natDegree ≤
            (p - 1) * m + (m - 1) :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have hpm : (p - 1) * m + m = p * m := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp1]
      dsimp only [Function.comp_apply]
      omega
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd_all hdeg_S_sub)
  have hdenom_ne :
      algebraMap K[X] (RatFunc K) ((Polynomial.X ^ p - 1) ^ m) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff (algebraMap K[X] (RatFunc K)) (RatFunc.algebraMap_injective K),
      pow_eq_zero_iff (by omega)]
    exact Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  have hlhs :
      mahlerOp p hp1 (((RatFunc.X : RatFunc K) - 1)⁻¹ ^ m) =
        (algebraMap K[X] (RatFunc K) ((Polynomial.X ^ p - 1) ^ m))⁻¹ := by
    rw [map_pow, map_inv₀, map_sub, mahlerOp_X, map_one]
    simp [RatFunc.algebraMap_X]
  refine mul_right_cancel₀ hdenom_ne ?_
  rw [hlhs, inv_mul_cancel₀ hdenom_ne, Finset.sum_comm]
  have hterm :
      ∀ i ∈ Finset.range p,
        (∑ k ∈ Finset.Icc 1 m,
            RatFunc.C (mahlerCoeff p m k (ζU ^ i)) *
              ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k) *
          algebraMap K[X] (RatFunc K) ((Polynomial.X ^ p - 1) ^ m) =
        algebraMap K[X] (RatFunc K)
          ((L i) ^ m * Polynomial.C (ζ ^ (i * m)) *
            (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X))) := by
    intro i hi
    rw [mul_comm]
    have hprod_split :
        (Polynomial.X ^ p - 1) ^ m =
          (Polynomial.X - Polynomial.C (ζ ^ i)) ^ m * (L i) ^ m := by
      rw [X_pow_sub_one_eq_prod_primitiveRoot hp hζ, ← Finset.mul_prod_erase _ _ hi, mul_pow]
    have hlin_ne : (RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, ne_eq,
        map_eq_zero_iff (algebraMap K[X] (RatFunc K)) (RatFunc.algebraMap_injective K)]
      exact Polynomial.X_sub_C_ne_zero _
    rw [hprod_split, map_mul, mul_assoc, Finset.mul_sum]
    have hinner :
        ∑ k ∈ Finset.Icc 1 m,
            algebraMap K[X] (RatFunc K) ((L i) ^ m) *
              (RatFunc.C (mahlerCoeff p m k (ζU ^ i)) *
                ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k) =
          algebraMap K[X] (RatFunc K) ((L i) ^ m) *
            (((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ m *
              algebraMap K[X] (RatFunc K)
                (Polynomial.C (ζ ^ (i * m)) *
                  (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)))) := by
      rw [← Finset.mul_sum]
      congr 1
      have hR_term :
          R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X) =
            ∑ r ∈ Finset.Icc 1 m,
              Polynomial.C (algebraMap ℚ K (universalMahlerCoeff p m r)) *
                (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X - 1) ^ (m - r) := by
        simp only [R, universalMahlerPoly, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_one, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
      rw [map_mul, RatFunc.algebraMap_C, hR_term, map_sum (algebraMap K[X] (RatFunc K)),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      have hζ_pow_eq :
          mahlerCoeff p m k (ζU ^ i) =
            algebraMap ℚ K (universalMahlerCoeff p m k) * ζ ^ (i * k) := by
        have hζU_pow : ζU ^ p = 1 :=
          Units.ext (by rw [Units.val_pow_eq_pow_val, hζU_coe]; exact hζ.pow_eq_one)
        rw [← mul_one (ζU ^ i),
          mahlerCoeff_mul_unit_pow_of_pow_eq_one p m k hζU_pow i 1,
          mahlerCoeff_one, hζU_coe]
        ring
      have hmap_term :
          algebraMap K[X] (RatFunc K)
              (Polynomial.C (algebraMap ℚ K (universalMahlerCoeff p m k)) *
                (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X - 1) ^ (m - k)) =
            RatFunc.C (algebraMap ℚ K (universalMahlerCoeff p m k)) *
              (RatFunc.C ((ζ ^ i)⁻¹) * (RatFunc.X : RatFunc K) - 1) ^ (m - k) := by
        simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [hmap_term, hζ_pow_eq]
      have hsub :
          RatFunc.C ((ζ ^ i)⁻¹) * (RatFunc.X : RatFunc K) - 1 =
            RatFunc.C ((ζ ^ i)⁻¹) * ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i)) := by
        rw [mul_sub, ← map_mul, inv_mul_cancel₀ (pow_ne_zero i hζ_ne), map_one]
      rw [hsub, mul_pow, ← map_pow]
      have hpow_split :
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ m =
            ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k *
              ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      rw [hpow_split]
      have hcancel_X :
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ (m - k) *
            ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i)) ^ (m - k) = 1 := by
        rw [inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero _ hlin_ne)
      have hcancel_ζ :
          RatFunc.C (ζ ^ (i * m)) * RatFunc.C ((ζ ^ i)⁻¹ ^ (m - k)) =
            RatFunc.C (ζ ^ (i * k)) := by
        rw [← map_mul]
        congr 1
        rw [inv_pow, ← pow_mul, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hζ_ne), ← pow_add]
        congr 1
        have hsub_nat : i * k + i * (m - k) = i * m := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hkm]
        exact hsub_nat.symm
      calc RatFunc.C (algebraMap ℚ K (universalMahlerCoeff p m k) * ζ ^ (i * k)) *
              ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k
          = (RatFunc.C (algebraMap ℚ K (universalMahlerCoeff p m k)) *
              (RatFunc.C (ζ ^ (i * m)) * RatFunc.C ((ζ ^ i)⁻¹ ^ (m - k)))) *
              (((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ (m - k) *
                ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i)) ^ (m - k)) *
              ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k := by
            rw [hcancel_ζ, hcancel_X, mul_one, map_mul]
        _ = ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k *
              ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ (m - k) *
              (RatFunc.C (ζ ^ (i * m)) *
                (RatFunc.C (algebraMap ℚ K (universalMahlerCoeff p m k)) *
                  (RatFunc.C ((ζ ^ i)⁻¹ ^ (m - k)) *
                    ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i)) ^ (m - k)))) := by ring
    rw [hinner]
    have hcancel_m :
        algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C (ζ ^ i)) ^ m) *
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ m = 1 := by
      rw [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_pow,
        mul_inv_cancel₀ hlin_ne, one_pow]
    calc algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C (ζ ^ i)) ^ m) *
            (algebraMap K[X] (RatFunc K) ((L i) ^ m) *
              (((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ m *
                algebraMap K[X] (RatFunc K)
                  (Polynomial.C (ζ ^ (i * m)) *
                    (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)))))
        = (algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C (ζ ^ i)) ^ m) *
            ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ m) *
            (algebraMap K[X] (RatFunc K) ((L i) ^ m) *
              algebraMap K[X] (RatFunc K)
                (Polynomial.C (ζ ^ (i * m)) *
                  (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X)))) := by ring
      _ = algebraMap K[X] (RatFunc K)
            ((L i) ^ m * Polynomial.C (ζ ^ (i * m)) *
              (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X))) := by
          rw [hcancel_m, one_mul, ← map_mul, mul_assoc]
  symm
  calc (∑ i ∈ Finset.range p, ∑ k ∈ Finset.Icc 1 m,
          RatFunc.C (mahlerCoeff p m k (ζU ^ i)) *
            ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k) *
        algebraMap K[X] (RatFunc K) ((Polynomial.X ^ p - 1) ^ m)
      = ∑ i ∈ Finset.range p,
          (∑ k ∈ Finset.Icc 1 m,
              RatFunc.C (mahlerCoeff p m k (ζU ^ i)) *
                ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i))⁻¹ ^ k) *
            algebraMap K[X] (RatFunc K) ((Polynomial.X ^ p - 1) ^ m) := Finset.sum_mul _ _ _
    _ = ∑ i ∈ Finset.range p,
          algebraMap K[X] (RatFunc K)
            ((L i) ^ m * Polynomial.C (ζ ^ (i * m)) *
              (R.comp (Polynomial.C ((ζ ^ i)⁻¹) * Polynomial.X))) :=
          Finset.sum_congr rfl hterm
    _ = algebraMap K[X] (RatFunc K) S := (map_sum _ _ _).symm
    _ = 1 := by rw [hS_eq_one, map_one]

/-- Partial fraction expansion of `σ((X - α^p)^{-m}) = (X^p - α^p)^{-m}` for any `α ∈ Kˣ`
and primitive `p`-th root of unity `ζ ∈ K` (`2 ≤ p`, `1 ≤ m`, `[CharZero K]`). -/
theorem mahlerOp_inv_sub_pow_eq_of_isPrimitiveRoot {p m : ℕ}
    (hp : 2 ≤ p) (hm : 1 ≤ m) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α : Kˣ) :
    mahlerOp p (by omega) (((RatFunc.X : RatFunc K) - RatFunc.C ((α : K) ^ p))⁻¹ ^ m) =
      ∑ k ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range p,
        RatFunc.C (mahlerCoeff p m k ((hζ.isUnit (by omega)).unit ^ i * α)) *
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i * (α : K)))⁻¹ ^ k := by
  have hp1 : 1 ≤ p := by omega
  have ha_ne : (α : K) ≠ 0 := α.ne_zero
  let ζU : Kˣ := (hζ.isUnit (by omega)).unit
  have hζU_coe : (ζU : K) = ζ := (hζ.isUnit (by omega)).unit_spec
  let a : K := (α : K)
  let Y : RatFunc K := RatFunc.C a⁻¹ * (RatFunc.X : RatFunc K)
  have hlhs :
      mahlerOp p hp1 (((RatFunc.X : RatFunc K) - RatFunc.C (a ^ p))⁻¹ ^ m) =
        RatFunc.C (a⁻¹ ^ (p * m)) * (Y ^ p - 1)⁻¹ ^ m := by
    rw [map_pow, map_inv₀, map_sub, mahlerOp_X, mahlerOp_C]
    have hXp :
        (RatFunc.X : RatFunc K) ^ p - RatFunc.C (a ^ p) =
          RatFunc.C (a ^ p) * (Y ^ p - 1) := by
      simp only [Y, mul_pow, ← map_pow]
      rw [mul_sub, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ ha_ne, one_pow, map_one,
        one_mul, mul_one]
    rw [hXp, mul_inv, mul_pow, ← map_inv₀, ← inv_pow, ← map_pow, ← pow_mul]
  have hrescaled_one :
      (Y ^ p - 1)⁻¹ ^ m =
        ∑ k ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range p,
          RatFunc.C (mahlerCoeff p m k (ζU ^ i)) *
            (Y - RatFunc.C (ζ ^ i))⁻¹ ^ k := by
    let σ_scale : K[X] →ₐ[K] K[X] :=
      Polynomial.aeval (Polynomial.C a⁻¹ * Polynomial.X)
    let φ : RatFunc K →ₐ[K] RatFunc K :=
      RatFunc.mapAlgHom σ_scale
        (by
          intro q hq
          rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
          rw [mem_nonZeroDivisors_iff_ne_zero] at hq
          intro hzero
          have hcomp_id :
              (σ_scale q).comp (Polynomial.C a * Polynomial.X) = q := by
            clear hq hzero
            induction q using Polynomial.induction_on' with
            | add p₁ p₂ hp₁ hp₂ =>
              rw [map_add, Polynomial.add_comp, hp₁, hp₂]
            | monomial n c =>
              dsimp only [σ_scale]
              simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq,
                Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul,
                Polynomial.C_mul_X_pow_eq_monomial]
          have hcomp2 := congrArg (fun P : K[X] ↦ P.comp (Polynomial.C a * Polynomial.X)) hzero
          rw [hcomp_id, Polynomial.zero_comp] at hcomp2
          exact hq hcomp2)
    have hφ_C : ∀ c : K, φ (RatFunc.C c) = RatFunc.C c :=
      fun c ↦ AlgHom.commutes φ c
    have hφ_X : φ (RatFunc.X : RatFunc K) = Y := by
      dsimp only [φ, σ_scale]
      rw [← RatFunc.algebraMap_X, RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply]
      simp [Y, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have h := congrArg φ (mahlerOp_inv_sub_one_pow_eq_of_isPrimitiveRoot hp hm hζ)
    simpa only [map_pow, map_inv₀, map_sub, mahlerOp_X, map_one, hφ_X, hφ_C, map_sum,
      map_mul] using h
  rw [hlhs, hrescaled_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsubY :
      Y - RatFunc.C (ζ ^ i) =
        RatFunc.C a⁻¹ * ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i * a)) := by
    simp only [Y, mul_sub, ← map_mul]
    congr 2
    calc ζ ^ i = 1 * ζ ^ i := (one_mul _).symm
      _ = (a⁻¹ * a) * ζ ^ i := by rw [inv_mul_cancel₀ ha_ne]
      _ = a⁻¹ * (ζ ^ i * a) := by ring
  rw [hsubY, mul_inv, mul_pow, ← map_inv₀, inv_inv, ← map_pow]
  have hcoeff :
      RatFunc.C (a⁻¹ ^ (p * m)) * (RatFunc.C (mahlerCoeff p m k (ζU ^ i)) * RatFunc.C (a ^ k)) =
        RatFunc.C (mahlerCoeff p m k (ζU ^ i * α)) := by
    rw [← map_mul, ← map_mul]
    congr 1
    dsimp only [a]
    rw [mahlerCoeff, mahlerCoeff, Units.val_mul, mul_zpow, zpow_sub₀ ha_ne, zpow_natCast,
      ← Nat.cast_mul, zpow_natCast, inv_pow, div_eq_mul_inv]
    ring
  calc RatFunc.C (a⁻¹ ^ (p * m)) *
          (RatFunc.C (mahlerCoeff p m k (ζU ^ i)) *
            (RatFunc.C (a ^ k) * ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i * a))⁻¹ ^ k))
      = (RatFunc.C (a⁻¹ ^ (p * m)) * (RatFunc.C (mahlerCoeff p m k (ζU ^ i)) * RatFunc.C (a ^ k))) *
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i * a))⁻¹ ^ k := by ring
    _ = RatFunc.C (mahlerCoeff p m k (ζU ^ i * α)) *
          ((RatFunc.X : RatFunc K) - RatFunc.C (ζ ^ i * a))⁻¹ ^ k := by rw [hcoeff]

/-- Partial fraction expansion of `σ((X - α^p)^{-m}) = (X^p - α^p)^{-m}` using a compatible
system of `p`-power roots of unity `sys : CompatibleRootsOfUnity K p`. -/
theorem mahlerOp_inv_sub_pow_eq {p m : ℕ} (hp : 2 ≤ p)
    (sys : CompatibleRootsOfUnity K p) (hm : 1 ≤ m) (α : Kˣ) :
    mahlerOp p (by omega) (((RatFunc.X : RatFunc K) - RatFunc.C ((α : K) ^ p))⁻¹ ^ m) =
      ∑ k ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range p,
        RatFunc.C (mahlerCoeff p m k ((sys.rootUnit (by omega) 1) ^ i * α)) *
          ((RatFunc.X : RatFunc K) - RatFunc.C ((sys.root 1) ^ i * (α : K)))⁻¹ ^ k := by
  have hζ : IsPrimitiveRoot (sys.root 1) p := by
    simpa using sys.isPrimitiveRoot 1
  have h := mahlerOp_inv_sub_pow_eq_of_isPrimitiveRoot hp hm hζ α
  have hunit : (hζ.isUnit (by omega)).unit = sys.rootUnit (by omega) 1 := by
    ext
    exact (hζ.isUnit (by omega)).unit_spec
  simpa [hunit] using h

/-- Shifted partial fraction expansion of `σ((X - β)^{-m})` whenever `γ^p = β` for `β, γ ∈ Kˣ`. -/
theorem mahlerOp_inv_sub_pow_inv_eq {p m : ℕ} (hp : 2 ≤ p)
    (sys : CompatibleRootsOfUnity K p) (hm : 1 ≤ m) {β γ : Kˣ} (hγ : γ ^ p = β) :
    mahlerOp p (by omega) (((RatFunc.X : RatFunc K) - RatFunc.C (β : K))⁻¹ ^ m) =
      ∑ k ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range p,
        RatFunc.C (mahlerCoeff p m k ((sys.rootUnit (by omega) 1) ^ i * γ)) *
          ((RatFunc.X : RatFunc K) - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ k := by
  have hβ : (β : K) = (γ : K) ^ p := by
    rw [← hγ, Units.val_pow_eq_pow_val]
  rw [hβ]
  exact mahlerOp_inv_sub_pow_eq hp sys hm γ

end PartialFractionAction

section ExplicitExample

/-- Explicit universal Mahler coefficient `𝕍^2_2 = 1/9` for `p = 3` and `m = 2`. -/
theorem universalMahlerCoeff_three_two_two : universalMahlerCoeff 3 2 2 = 1 / 9 := by
  rw [universalMahlerCoeff_self (by omega) (by omega)]
  norm_num

/-- Explicit universal Mahler coefficient `𝕍^2_1 = -2/9` for `p = 3` and `m = 2`. -/
theorem universalMahlerCoeff_three_two_one : universalMahlerCoeff 3 2 1 = -2 / 9 := by
  rw [universalMahlerCoeff_of_valid (by omega) (by omega) (by omega) (by omega)]
  simp only [Nat.reduceSub, taylorInvCoeff_succ, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, taylorInvCoeff_zero, shiftedCyclotomicPow,
    cyclotomicSumPoly_comp_one_add_X_pow_coeff_zero]
  have hbase :
      (cyclotomicSumPoly 3).comp (1 + Polynomial.X) =
        Polynomial.C 3 + Polynomial.C 3 * Polynomial.X + Polynomial.X ^ 2 := by
    simp only [cyclotomicSumPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.pow_comp, map_ofNat]
    ring
  have hcoeff1 : ((cyclotomicSumPoly 3).comp (1 + Polynomial.X) ^ 2).coeff 1 = 18 := by
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hbase, sq, Polynomial.coeff_mul, h1, Finset.sum_pair (by decide)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  rw [hcoeff1]
  norm_num

/-- Explicit partial fraction decomposition of `9 * (X^3 - 1)^{-2}` over any characteristic-zero
field `K` equipped with a primitive cube root of unity `ζ₃`. -/
theorem mahlerOp_inv_sub_pow_three_two_example {K : Type*} [Field K] [CharZero K]
    {ζ₃ : K} (hζ₃ : IsPrimitiveRoot ζ₃ 3) :
    (9 : RatFunc K) * ((RatFunc.X : RatFunc K) ^ 3 - 1)⁻¹ ^ 2 =
      ((RatFunc.X : RatFunc K) - 1)⁻¹ ^ 2 +
        RatFunc.C (ζ₃ ^ 2) * ((RatFunc.X : RatFunc K) - RatFunc.C ζ₃)⁻¹ ^ 2 +
        RatFunc.C ζ₃ * ((RatFunc.X : RatFunc K) - RatFunc.C (ζ₃ ^ 2))⁻¹ ^ 2 +
        RatFunc.C (-2 : K) * ((RatFunc.X : RatFunc K) - 1)⁻¹ +
        RatFunc.C (-2 * ζ₃) * ((RatFunc.X : RatFunc K) - RatFunc.C ζ₃)⁻¹ +
        RatFunc.C (-2 * ζ₃ ^ 2) * ((RatFunc.X : RatFunc K) - RatFunc.C (ζ₃ ^ 2))⁻¹ := by
  have h := mahlerOp_inv_sub_one_pow_eq_of_isPrimitiveRoot (p := 3) (m := 2)
    (by omega) (by omega) hζ₃
  rw [map_pow, map_inv₀, map_sub, mahlerOp_X, map_one] at h
  have h9 : (9 : RatFunc K) = RatFunc.C (9 : K) := by
    simp only [map_ofNat]
  rw [h9, h]
  let ζU : Kˣ := (hζ₃.isUnit (by omega)).unit
  have hζU_coe : (ζU : K) = ζ₃ := (hζ₃.isUnit (by omega)).unit_spec
  have hζ3_pow : ζ₃ ^ 3 = 1 := hζ₃.pow_eq_one
  have hζ4 : ζ₃ ^ 4 = ζ₃ := by
    calc ζ₃ ^ 4 = ζ₃ ^ 3 * ζ₃ := by ring
      _ = 1 * ζ₃ := by rw [hζ3_pow]
      _ = ζ₃ := one_mul _
  have hV2 : ∀ i : ℕ, mahlerCoeff 3 2 2 (ζU ^ i) = ((9 : K)⁻¹) * ζ₃ ^ (2 * i) := by
    intro i
    have hζU_pow : ζU ^ 3 = 1 := Units.ext (by simpa [ζU, hζU_coe] using hζ3_pow)
    rw [← mul_one (ζU ^ i), mahlerCoeff_mul_unit_pow_of_pow_eq_one 3 2 2 hζU_pow i 1,
      mahlerCoeff_one, universalMahlerCoeff_three_two_two, hζU_coe, mul_comm (i : ℕ) 2]
    norm_num
    ring
  have hV1 : ∀ i : ℕ, mahlerCoeff 3 2 1 (ζU ^ i) = (-2 * (9 : K)⁻¹) * ζ₃ ^ i := by
    intro i
    have hζU_pow : ζU ^ 3 = 1 := Units.ext (by simpa [ζU, hζU_coe] using hζ3_pow)
    rw [← mul_one (ζU ^ i), mahlerCoeff_mul_unit_pow_of_pow_eq_one 3 2 1 hζU_pow i 1,
      mahlerCoeff_one, universalMahlerCoeff_three_two_one, hζU_coe, mul_one]
    norm_num
    ring
  have hsum2 : ∀ f : ℕ → RatFunc K, ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
    intro f
    have hIcc : Finset.Icc 1 2 = insert 1 ({2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum3 : ∀ f : ℕ → RatFunc K, ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
    intro f
    have hrange : Finset.range 3 = insert 0 (insert 1 ({2} : Finset ℕ)) := by decide
    rw [hrange, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  rw [hsum2, hsum3, hsum3]
  rw [hV1 0, hV1 1, hV1 2, hV2 0, hV2 1, hV2 2]
  simp only [pow_zero, pow_one, mul_zero, mul_one, hζ4, map_one, map_mul]
  have h9_inv : RatFunc.C (9 : K) * RatFunc.C ((9 : K)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  calc RatFunc.C 9 *
          (RatFunc.C (-2) * RatFunc.C 9⁻¹ * (RatFunc.X - 1)⁻¹ +
              RatFunc.C (-2) * RatFunc.C 9⁻¹ * RatFunc.C ζ₃ * (RatFunc.X - RatFunc.C ζ₃)⁻¹ +
            RatFunc.C (-2) * RatFunc.C 9⁻¹ * RatFunc.C (ζ₃ ^ 2) *
              (RatFunc.X - RatFunc.C (ζ₃ ^ 2))⁻¹ +
          (RatFunc.C 9⁻¹ * (RatFunc.X - 1)⁻¹ ^ 2 +
              RatFunc.C 9⁻¹ * RatFunc.C (ζ₃ ^ 2) * (RatFunc.X - RatFunc.C ζ₃)⁻¹ ^ 2 +
            RatFunc.C 9⁻¹ * RatFunc.C ζ₃ * (RatFunc.X - RatFunc.C (ζ₃ ^ 2))⁻¹ ^ 2))
      = (RatFunc.C 9 * RatFunc.C 9⁻¹) *
          (RatFunc.C (-2) * (RatFunc.X - 1)⁻¹ +
            RatFunc.C (-2) * RatFunc.C ζ₃ * (RatFunc.X - RatFunc.C ζ₃)⁻¹ +
            RatFunc.C (-2) * RatFunc.C (ζ₃ ^ 2) * (RatFunc.X - RatFunc.C (ζ₃ ^ 2))⁻¹ +
            (RatFunc.X - 1)⁻¹ ^ 2 +
            RatFunc.C (ζ₃ ^ 2) * (RatFunc.X - RatFunc.C ζ₃)⁻¹ ^ 2 +
            RatFunc.C ζ₃ * (RatFunc.X - RatFunc.C (ζ₃ ^ 2))⁻¹ ^ 2) := by ring
    _ = (RatFunc.X - 1)⁻¹ ^ 2 +
          RatFunc.C (ζ₃ ^ 2) * (RatFunc.X - RatFunc.C ζ₃)⁻¹ ^ 2 +
          RatFunc.C ζ₃ * (RatFunc.X - RatFunc.C (ζ₃ ^ 2))⁻¹ ^ 2 +
          RatFunc.C (-2) * (RatFunc.X - 1)⁻¹ +
          RatFunc.C (-2) * RatFunc.C ζ₃ * (RatFunc.X - RatFunc.C ζ₃)⁻¹ +
          RatFunc.C (-2) * RatFunc.C (ζ₃ ^ 2) * (RatFunc.X - RatFunc.C (ζ₃ ^ 2))⁻¹ := by
        rw [h9_inv, one_mul]
        ring

end ExplicitExample

attribute [nolint defsWithUnderscore]
  cyclotomicSumPoly taylorInvCoeff taylorInvPoly shiftedCyclotomicPow universalMahlerCoeff
  universalMahlerPoly mahlerCoeff

end Papers.arxiv_2202_09805
