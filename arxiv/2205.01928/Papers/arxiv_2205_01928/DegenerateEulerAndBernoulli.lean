module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   involving degenerate Stirling numbers associated with several degenerate polynomials and
   numbers", arXiv:2205.01928, https://arxiv.org/abs/2205.01928, DOI:
   https://doi.org/10.1134/S1061920823010041. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import Papers.arxiv_2205_01928.DegenerateStirling

/-!
# Degenerate Euler and Bernoulli Polynomials (Kim--Kim Theorems 4--7)

Formalization of Carlitz's degenerate Euler polynomials $\mathcal{E}_{n, \lambda}(x)$ and
degenerate Bernoulli polynomials $\beta_{n, \lambda}(x)$ and numbers $\beta_{n, \lambda}$, their
exponential generating functions, classical specializations at $\lambda = 0$, and their
Stirling-number identities in Theorems 4, 5, 6, and 7 from Sections 1--2 (eqs. (15)--(16),
(27)--(40)) of Taekyun Kim and Dae San Kim, *"Some identities involving degenerate Stirling
numbers associated with several degenerate polynomials and numbers"* (`arXiv:2205.01928`).

## Main declarations

- `Papers.arxiv_2205_01928.degEulerNumber`, `Papers.arxiv_2205_01928.degEulerPoly`,
  `Papers.arxiv_2205_01928.degEulerPoly_generating_function`,
  `Papers.arxiv_2205_01928.degEulerPoly_zero_left`: degenerate Euler polynomials and numbers
  (eq. (16)), generating function, and classical Euler polynomial specialization.
- `Papers.arxiv_2205_01928.sum_stirlingFirst_mul_eval_degEulerPoly`,
  `Papers.arxiv_2205_01928.eval_degEulerPoly_eq_sum_stirlingSecond`,
  `Papers.arxiv_2205_01928.eval_degEulerPoly_half`: Theorem 4 and its $x = 1/2$ specialization
  (eqs. (29), (31), (32)).
- `Papers.arxiv_2205_01928.degBernoulliNumber`,
  `Papers.arxiv_2205_01928.degBernoulliPoly`,
  `Papers.arxiv_2205_01928.eval_degBernoulliPoly_eq_sum_choose`,
  `Papers.arxiv_2205_01928.eval_degBernoulliPoly_add`,
  `Papers.arxiv_2205_01928.degBernoulliPoly_generating_function`,
  `Papers.arxiv_2205_01928.degBernoulliPoly_zero_left`,
  `Papers.arxiv_2205_01928.degBernoulliNumber_eq_sum_stirlingSecond`: degenerate Bernoulli
  polynomials and numbers (eqs. (15), (35), (36)), generating function, and classical Bernoulli
  polynomial specialization.
- `Papers.arxiv_2205_01928.eval_degBernoulliPoly_eq_sum_stirlingSecond_choose`,
  `Papers.arxiv_2205_01928.sum_eval_degBernoulliPoly_mul_stirlingFirst`,
  `Papers.arxiv_2205_01928.eval_degBernoulliPoly_eq_sum_stirlingSecond`,
  `Papers.arxiv_2205_01928.degBernoulliNumber_eq_sum_factorial_stirlingSecond`,
  `Papers.arxiv_2205_01928.exists_degEulerBernoulli_witness`: Theorems 5, 6, and 7
  (eqs. (37)--(40)) and non-vacuity/sharpness witness.

## Source correspondence (`main.tex`)

- Eq. (16): `degEulerNumber`, `degEulerPoly`,
  `degEulerPoly_generating_function`.
- Eqs. (27)--(32) (--) & Theorem 4:
  `sum_stirlingFirst_mul_eval_degEulerPoly`, `eval_degEulerPoly_eq_sum_stirlingSecond`,
  `eval_degEulerPoly_half`.
- Eqs. (15), (33)--(37) (--) & Theorem 5:
  `degBernoulliNumber`, `degBernoulliPoly`, `degBernoulliPoly_generating_function`,
  `degBernoulliNumber_eq_sum_degLogCoeff`, `degBernoulliNumber_eq_sum_stirlingSecond`,
  `eval_degBernoulliPoly_eq_sum_choose`, `eval_degBernoulliPoly_eq_sum_degLogCoeff`,
  `eval_degBernoulliPoly_eq_sum_stirlingSecond_choose`.
- Eqs. (38)--(39) & Theorem 6:
  `sum_eval_degBernoulliPoly_mul_stirlingFirst_all`,
  `sum_eval_degBernoulliPoly_mul_stirlingFirst`.
- Eq. (40) & Theorem 7: `eval_degBernoulliPoly_eq_sum_stirlingSecond_all`,
  `eval_degBernoulliPoly_eq_sum_stirlingSecond`,
  `degBernoulliNumber_eq_sum_factorial_stirlingSecond`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01928

open Finset Polynomial
open scoped PowerSeries

/-! ### Private algebraic helpers -/

section PrivateHelpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_rat_smul_cancel_eb (n : ℕ) (x : R) :
    (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma inv_factorial_rat_smul_mul_factorial_eb (n : ℕ) (x : R) :
    (n.factorial : ℚ)⁻¹ • ((n.factorial : R) * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma inv_factorial_mul_inv_factorial_eb {n k : ℕ} (hk : k ≤ n) :
    (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]; linarith

private lemma isUnit_two_eb : IsUnit (2 : R) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ R (1 / 2), ?_⟩
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
    show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]

private lemma degExp_subst_logOneSubSeries (lam y : R) :
    (PowerSeries.degExp lam y).subst (PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) =
      PowerSeries.rescale (-1 : R) (PowerSeries.oneAddPow y (PowerSeries.X : R⟦X⟧)) := by
  have hL := hasSubst_logOneAddSeries lam
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hres (f : R⟦X⟧) : PowerSeries.rescale (-1 : R) f = f.subst (-PowerSeries.X) := by
    rw [PowerSeries.rescale_eq_subst]; congr 1; ext n; cases n <;> simp [PowerSeries.coeff_X]
  rw [hres, hres, ← PowerSeries.subst_comp_subst_apply hL hneg, degExp_subst_logOneAddSeries]

private lemma egf_mul_degExp_eq (c : ℕ → R) (lam x : R) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • c n) * PowerSeries.degExp lam x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * c k * degenerateDescFactorial lam x (n - k) := by
  ext n
  rw [PowerSeries.coeff_mk, ← inv_factorial_rat_smul_mul_factorial_eb n (PowerSeries.coeff n _)]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def]
  have hq : (n.factorial : R) *
      (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹) =
        (n.choose k : R) := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, ← map_mul,
      inv_factorial_mul_inv_factorial_eb hkn, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul, map_natCast]
  linear_combination c k * degenerateDescFactorial lam x (n - k) * hq

end PrivateHelpers

/-! ### Degenerate Euler polynomials and Theorem 4 (eqs. (16), (27)--(32)) -/

section DegenerateEuler

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Invertibility of $e_\lambda(X) + 1$ in $R\llbracket X \rrbracket$. -/
theorem isUnit_degExp_add_one (lam : R) : IsUnit (PowerSeries.degExp lam 1 + 1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_degExp, map_one,
    one_add_one_eq_two]
  exact isUnit_two_eb

/-- Multiplicative inverse $(e_\lambda(X) + 1)^{-1} \in R\llbracket X \rrbracket$. -/
noncomputable def invDegExpAddOne (lam : R) : R⟦X⟧ :=
  (((isUnit_degExp_add_one lam).unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)

/-- Definitional unfolding of `invDegExpAddOne`. -/
theorem invDegExpAddOne_def (lam : R) :
    invDegExpAddOne lam = (((isUnit_degExp_add_one lam).unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := rfl

@[simp] theorem degExp_add_one_mul_invDegExpAddOne (lam : R) :
    (PowerSeries.degExp lam 1 + 1) * invDegExpAddOne lam = 1 :=
  (isUnit_degExp_add_one lam).mul_val_inv

@[simp] theorem invDegExpAddOne_mul_degExp_add_one (lam : R) :
    invDegExpAddOne lam * (PowerSeries.degExp lam 1 + 1) = 1 :=
  (isUnit_degExp_add_one lam).val_inv_mul

/-- Degenerate Euler number $\mathcal{E}_{n, \lambda} = \mathcal{E}_{n, \lambda}(0)$. -/
noncomputable def degEulerNumber (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (2 * invDegExpAddOne lam)

/-- Definitional unfolding of `degEulerNumber`. -/
theorem degEulerNumber_def (lam : R) (n : ℕ) :
    degEulerNumber lam n = (n.factorial : R) * PowerSeries.coeff n (2 * invDegExpAddOne lam) := rfl

@[simp, grind =] theorem degEulerNumber_zero (lam : R) : degEulerNumber lam 0 = 1 := by
  have h0 := congrArg PowerSeries.constantCoeff (degExp_add_one_mul_invDegExpAddOne lam)
  rw [map_mul, map_add, PowerSeries.constantCoeff_degExp, map_one, one_add_one_eq_two,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  rw [degEulerNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_ofNat_mul]
  exact h0

/-- Carlitz degenerate Euler polynomial $\mathcal{E}_{n, \lambda}(X) \in R[X]$ (eq. (16)). -/
noncomputable def degEulerPoly (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k : R) * degEulerNumber lam k) * degenerateDescPochhammer R lam (n - k)

/-- Definitional unfolding of `degEulerPoly`. -/
theorem degEulerPoly_def (lam : R) (n : ℕ) :
    degEulerPoly lam n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : R) * degEulerNumber lam k) * degenerateDescPochhammer R lam (n - k) :=
  rfl

@[simp, grind =] theorem degEulerPoly_zero (lam : R) : degEulerPoly lam 0 = 1 := by
  simp [degEulerPoly_def]

/-- Evaluation formula $\mathcal{E}_{n, \lambda}(x) =
\sum_{k=0}^n \binom{n}{k} \mathcal{E}_{k, \lambda} (x)_{n - k, \lambda}$. -/
theorem eval_degEulerPoly (lam x : R) (n : ℕ) :
    (degEulerPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degEulerNumber lam k * degenerateDescFactorial lam x (n - k) := by
  simp [degEulerPoly_def, Polynomial.eval_finsetSum, eval_degenerateDescPochhammer]

@[simp, grind =] theorem eval_degEulerPoly_zero (lam : R) (n : ℕ) :
    (degEulerPoly lam n).eval 0 = degEulerNumber lam n := by
  rw [eval_degEulerPoly, Finset.sum_range_succ, Nat.sub_self, degenerateDescFactorial_zero,
    Nat.choose_self, Nat.cast_one, one_mul, mul_one]
  have hz : ∑ k ∈ Finset.range n,
      (n.choose k : R) * degEulerNumber lam k * degenerateDescFactorial lam 0 (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have h1 : 1 ≤ n - k := by have := Finset.mem_range.mp hk; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1
      rw [hm, degenerateDescFactorial_zero_arg_succ, mul_zero]
  rw [hz, zero_add]

/-- Exponential generating series factorization for `degEulerPoly`. -/
theorem egf_eval_degEulerPoly (lam x : R) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degEulerPoly lam n).eval x) =
      2 * invDegExpAddOne lam * PowerSeries.degExp lam x := by
  have h1 : (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degEulerNumber lam n) =
      2 * invDegExpAddOne lam := by
    ext n; rw [PowerSeries.coeff_mk, degEulerNumber_def, inv_factorial_rat_smul_mul_factorial_eb]
  rw [← h1, egf_mul_degExp_eq]
  ext n; simp [eval_degEulerPoly]

/-- **Eq. (16)**: defining exponential generating function
$\frac{2}{e_\lambda(X) + 1} e_\lambda^x(X) = \sum_{n=0}^\infty \mathcal{E}_{n, \lambda}(x)
\frac{X^n}{n!}$. -/
theorem degEulerPoly_generating_function (lam x : R) :
    (PowerSeries.degExp lam 1 + 1) *
        (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degEulerPoly lam n).eval x) =
      2 * PowerSeries.degExp lam x := by
  rw [egf_eval_degEulerPoly, ← mul_assoc, mul_left_comm (PowerSeries.degExp lam 1 + 1) 2,
    degExp_add_one_mul_invDegExpAddOne, mul_one]

/-- Classical specialization at $\lambda = 0$: $\mathcal{E}_{n, 0}(x) = E_n(x)$. -/
theorem eval_degEulerPoly_zero_left (x : R) (n : ℕ) :
    (degEulerPoly (0 : R) n).eval x = Polynomial.aeval x (Polynomial.euler n) := by
  have h1 := degEulerPoly_generating_function (0 : R) x
  rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply,
    PowerSeries.degExp_zero_left] at h1
  have h2 := congrArg (invDegExpAddOne (0 : R) * ·) h1
  have hinv : invDegExpAddOne (0 : R) * (PowerSeries.exp R + 1) = 1 := by
    simpa [PowerSeries.degExp_zero_left] using invDegExpAddOne_mul_degExp_add_one (0 : R)
  rw [← mul_assoc, hinv, one_mul, ← PowerSeries.exp_add_one_mul_eulerPoly x, ← mul_assoc,
    hinv, one_mul] at h2
  have hc := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n f) h2
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_eulerPoly, inv_factorial_rat_smul_cancel_eb,
    inv_factorial_rat_smul_cancel_eb] at hc
  exact hc

/-- **Theorem 4** (first identity, eq. (29)): for all $n \in \mathbb{N}$ over any commutative
$\mathbb{Q}$-algebra $R$ with binomial-ring structure,
$\sum_{k=0}^n S_{1, \lambda}(n, k) \mathcal{E}_{k, \lambda}(x) =
n! \sum_{k=0}^n \binom{x}{k} \left(-\frac{1}{2}\right)^{n - k}$. -/
theorem sum_stirlingFirst_mul_eval_degEulerPoly [BinomialRing R] (lam x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), stirlingFirst lam n k * (degEulerPoly lam k).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1), Ring.choose x k * (algebraMap ℚ R (-1 / 2)) ^ (n - k) := by
  set L : R⟦X⟧ := PowerSeries.rescale (-1 : R) (logOneAddSeries lam)
  have hL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp)
  set Ex : R⟦X⟧ := PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degEulerPoly lam m).eval x
  have hsub := congrArg (PowerSeries.subst L) (degEulerPoly_generating_function lam x)
  have hdeg1 : (PowerSeries.degExp lam 1 + 1).subst L = 2 - PowerSeries.X := by
    rw [PowerSeries.subst_add hL, ← PowerSeries.coe_substAlgHom hL, map_one,
      PowerSeries.coe_substAlgHom, degExp_subst_logOneSubSeries,
      PowerSeries.oneAddPow_one PowerSeries.HasSubst.X', map_add, map_one, PowerSeries.rescale_X]
    simp; ring
  rw [PowerSeries.subst_mul hL, hdeg1,
    show (2 * PowerSeries.degExp lam x).subst L =
        2 * PowerSeries.rescale (-1 : R) (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧)) by
      rw [← PowerSeries.coe_substAlgHom hL, map_mul, map_ofNat, PowerSeries.coe_substAlgHom,
        degExp_subst_logOneSubSeries]] at hsub
  set half : R := algebraMap ℚ R (1 / 2)
  set invHalf : R⟦X⟧ := PowerSeries.rescale half (PowerSeries.invOneSubPow R 1 : R⟦X⟧)
  have hinvHalf : (2 - PowerSeries.X : R⟦X⟧) * invHalf = 2 := by
    have hu : (1 - PowerSeries.X : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = 1 := by
      have h := (PowerSeries.invOneSubPow R 1).inv_val
      rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
    have hr := congrArg (PowerSeries.rescale half) hu
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hr
    have h2 : (2 : R⟦X⟧) * (1 - PowerSeries.C half * PowerSeries.X) = 2 - PowerSeries.X := by
      have h2half : (2 : R) * half = 1 := by
        dsimp [half]
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
          show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
      rw [mul_sub, mul_one, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul, h2half, map_one,
        one_mul]
    calc (2 - PowerSeries.X) * invHalf
        = 2 * ((1 - PowerSeries.C half * PowerSeries.X) * invHalf) := by rw [← h2, mul_assoc]
      _ = 2 := by rw [hr, mul_one]
  have hExL : Ex.subst L =
      invHalf * PowerSeries.rescale (-1 : R) (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧)) := by
    have hmul := congrArg (invHalf * ·) hsub
    rw [← mul_assoc, mul_comm invHalf (2 - PowerSeries.X), hinvHalf,
      ← mul_assoc, mul_comm invHalf 2, mul_assoc] at hmul
    have h2unit : IsUnit (2 : R⟦X⟧) := by
      simpa [map_ofNat] using (isUnit_two_eb (R := R)).map (PowerSeries.C (R := R))
    exact h2unit.mul_left_cancel hmul
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ (-1 : R) ^ n * ((n.factorial : R) * PowerSeries.coeff n f))
    hExL
  rw [factorial_mul_coeff_subst_logOneSubSeries, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul] at hcoef
  have hLHS : ∑ k ∈ Finset.range (n + 1),
      (k.factorial : R) * PowerSeries.coeff k Ex * stirlingFirst lam n k =
        ∑ k ∈ Finset.range (n + 1), stirlingFirst lam n k * (degEulerPoly lam k).eval x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mk, inv_factorial_rat_smul_cancel_eb, mul_comm]
  rw [← hLHS, hcoef, mul_comm invHalf, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hinv1 : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = PowerSeries.mk 1 := by
    ext m; simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_rescale, PowerSeries.oneAddPow_X_eq_binomialSeries,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, PowerSeries.coeff_rescale, hinv1,
    PowerSeries.coeff_mk, Pi.one_apply, mul_one]
  have hneg : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
    have h1 : n + k = n - k + 2 * k := by omega
    rw [← pow_add, h1, pow_add, pow_mul]; simp
  have hhalf_eq : (-1 : R) * half = algebraMap ℚ R (-1 / 2) := by
    dsimp [half]
    rw [← map_one (algebraMap ℚ R), ← map_neg, ← map_mul,
      show (-1 : ℚ) * (1 / 2) = -1 / 2 by norm_num]
  calc (-1 : R) ^ n * ((n.factorial : R) *
        ((-1 : R) ^ k * Ring.choose x k * half ^ (n - k)))
      = (n.factorial : R) *
          (Ring.choose x k * (((-1 : R) ^ n * (-1 : R) ^ k) * half ^ (n - k))) := by ring
    _ = (n.factorial : R) * (Ring.choose x k * (algebraMap ℚ R (-1 / 2)) ^ (n - k)) := by
        rw [hneg, ← mul_pow, hhalf_eq]

/-- **Theorem 4** (second identity, eq. (31)): for all $n \in \mathbb{N}$ over any commutative
$\mathbb{Q}$-algebra $R$ with binomial-ring structure,
$\mathcal{E}_{n, \lambda}(x) = \sum_{k=0}^n k!\, S_{2, \lambda}(n, k) \sum_{j=0}^k \binom{x}{j}
\left(-\frac{1}{2}\right)^{k - j}$. -/
theorem eval_degEulerPoly_eq_sum_stirlingSecond [BinomialRing R] (lam x : R) (n : ℕ) :
    (degEulerPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : R) * stirlingSecond lam n k *
        ∑ j ∈ Finset.range (k + 1), Ring.choose x j * (algebraMap ℚ R (-1 / 2)) ^ (k - j) := by
  have h := (stirling_inversion_iff (M := R) lam
    (fun m ↦ (m.factorial : R) *
      ∑ j ∈ Finset.range (m + 1), Ring.choose x j * (algebraMap ℚ R (-1 / 2)) ^ (m - j))
    (fun m ↦ (degEulerPoly lam m).eval x)).mpr
    (fun m ↦ by
      simpa only [smul_eq_mul] using (sum_stirlingFirst_mul_eval_degEulerPoly lam x m).symm) n
  rw [h]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_eq_mul, mul_left_comm, ← mul_assoc]

private lemma choose_half_eq_centralBinom {K : Type*} [Field K] [CharZero K] (j : ℕ) :
    Ring.choose (1 / 2 : K) j =
      ((-1 : K) ^ j / ((1 - 2 * (j : K)) * (2 : K) ^ (2 * j))) * ((2 * j).choose j : K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj1 : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hrec : Ring.choose (1 / 2 : K) (j + 1) =
        Ring.choose (1 / 2 : K) j * ((1 / 2 : K) - (j : K)) / ((j + 1 : ℕ) : K) := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : K) (j + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : K) j
      have hstep : (descPochhammer ℤ (j + 1)).smeval (1 / 2 : K) =
          (descPochhammer ℤ j).smeval (1 / 2 : K) * ((1 / 2 : K) - (j : K)) := by
        simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast]
      rw [h1, h2, Nat.factorial_succ, mul_smul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hstep
      have hfac : ((j.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hcancel := mul_left_cancel₀ hfac (by
        calc ((j.factorial : ℕ) : K) * (((j + 1 : ℕ) : K) * Ring.choose (1 / 2 : K) (j + 1))
            = ((j + 1 : ℕ) : K) * ((j.factorial : ℕ) : K) * Ring.choose (1 / 2 : K) (j + 1) := by
              ring
          _ = ((j.factorial : ℕ) : K) * (Ring.choose (1 / 2 : K) j * ((1 / 2 : K) - (j : K))) := by
              linear_combination hstep)
      exact (eq_div_iff hj1).mpr (by linear_combination hcancel)
    have hcb : ((2 * (j + 1)).choose (j + 1) : K) * ((j + 1 : ℕ) : K) =
        2 * (2 * (j : K) + 1) * ((2 * j).choose j : K) := by
      have hnat : (2 * (j + 1)).choose (j + 1) * (j + 1) =
          2 * (2 * j + 1) * (2 * j).choose j := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ 2 * (j + 1))
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
        rw [show 2 * (j + 1) - (j + 1) = j + 1 by omega] at h1
        rw [show 2 * j - j = j by omega] at h2
        have hfac : (2 * (j + 1)).factorial = 2 * (2 * j + 1) * (j + 1) * (2 * j).factorial := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ (2 * j + 1),
            Nat.factorial_succ (2 * j)]
          ring
        have hmul :
            ((2 * (j + 1)).choose (j + 1) * (j + 1)) * (j.factorial * j.factorial * (j + 1)) =
              (2 * (2 * j + 1) * (2 * j).choose j) * (j.factorial * j.factorial * (j + 1)) := by
          calc ((2 * (j + 1)).choose (j + 1) * (j + 1)) *
                (j.factorial * j.factorial * (j + 1))
              = ((2 * (j + 1)).choose (j + 1) * (j + 1).factorial * (j + 1).factorial) := by
                rw [Nat.factorial_succ j]; ring
            _ = (2 * (j + 1)).factorial := h1
            _ = 2 * (2 * j + 1) * (j + 1) * (2 * j).factorial := hfac
            _ = 2 * (2 * j + 1) * (j + 1) * ((2 * j).choose j * j.factorial * j.factorial) := by
                rw [h2]
            _ = (2 * (2 * j + 1) * (2 * j).choose j) *
                  (j.factorial * j.factorial * (j + 1)) := by ring
        exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
      exact_mod_cast hnat
    have h12 : (1 - 2 * (j : K)) ≠ 0 := by
      intro h0
      have : (2 : K) * (j : K) = 1 := by linear_combination -h0
      have hnat : (2 * j : ℕ) = 1 := by exact_mod_cast this
      omega
    have h12' : (1 - 2 * ((j + 1 : ℕ) : K)) ≠ 0 := by
      intro h0
      have : (2 : K) * ((j + 1 : ℕ) : K) = 1 := by linear_combination -h0
      have hnat : (2 * (j + 1) : ℕ) = 1 := by exact_mod_cast this
      omega
    have hpow2 : (2 : K) ^ (2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hrec, ih]
    have hcb' : ((2 * (j + 1)).choose (j + 1) : K) =
        2 * (2 * (j : K) + 1) * ((2 * j).choose j : K) / ((j + 1 : ℕ) : K) :=
      (eq_div_iff hj1).mpr hcb
    rw [hcb', pow_succ (-1 : K) j, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add (2 : K) (2 * j) 2]
    push_cast at h12' ⊢
    field_simp [hj1, h12, h12', hpow2]
    ring

/-- **Theorem 4** ($x = 1/2$ specialization, eq. (32)): over any characteristic-zero field $K$,
$\mathcal{E}_{n, \lambda}(1/2) = \sum_{k=0}^n k!\, S_{2, \lambda}(n, k) (-1)^k \sum_{j=0}^k
\binom{2j}{j} \frac{1}{(1 - 2j) 2^{k + j}}$. -/
theorem eval_degEulerPoly_half {K : Type*} [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (degEulerPoly lam n).eval (1 / 2) =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : K) * stirlingSecond lam n k * (-1 : K) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          ((2 * j).choose j : K) * (1 / ((1 - 2 * (j : K)) * (2 : K) ^ (k + j))) := by
  rw [eval_degEulerPoly_eq_sum_stirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc ((k.factorial : K) * stirlingSecond lam n k) ((-1 : K) ^ k)]
  refine congrArg (((k.factorial : K) * stirlingSecond lam n k) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [choose_half_eq_centralBinom j, show algebraMap ℚ K (-1 / 2) = (-1 / 2 : K) by norm_num,
    show (-1 / 2 : K) = (-1 : K) * (2 : K)⁻¹ by ring, mul_pow, inv_pow]
  have hneg : (-1 : K) ^ j * (-1 : K) ^ (k - j) = (-1 : K) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have h2pow : (2 : K) ^ (2 * j) * (2 : K) ^ (k - j) = (2 : K) ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  have h2j : (2 : K) ^ (2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hkj : (2 : K) ^ (k - j) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h12 : (1 - 2 * (j : K)) ≠ 0 := by
    intro h0
    have : (2 : K) * (j : K) = 1 := by linear_combination -h0
    have hnat : (2 * j : ℕ) = 1 := by exact_mod_cast this
    omega
  rw [← h2pow]
  calc ((-1 : K) ^ j / ((1 - 2 * (j : K)) * (2 : K) ^ (2 * j))) * ((2 * j).choose j : K) *
        ((-1 : K) ^ (k - j) * ((2 : K) ^ (k - j))⁻¹)
      = ((-1 : K) ^ j * (-1 : K) ^ (k - j)) * ((2 * j).choose j : K) *
          (1 / ((1 - 2 * (j : K)) * ((2 : K) ^ (2 * j) * (2 : K) ^ (k - j)))) := by
        field_simp [h2j, hkj, h12]
    _ = (-1 : K) ^ k * (((2 * j).choose j : K) *
          (1 / ((1 - 2 * (j : K)) * ((2 : K) ^ (2 * j) * (2 : K) ^ (k - j))))) := by
        rw [hneg]; ring

end DegenerateEuler

/-! ### Degenerate Bernoulli polynomials and Theorems 5--7 (eqs. (15), (33)--(40)) -/

section DegenerateBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Quotient series $(e_\lambda(X) - 1) / X = \sum_{n=0}^\infty \frac{(1)_{n + 1, \lambda}}
{(n + 1)!} X^n \in R\llbracket X \rrbracket$. -/
def degExpDivX (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (n + 1)

/-- Definitional unfolding of `degExpDivX`. -/
theorem degExpDivX_def (lam : R) :
    degExpDivX lam =
      PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (n + 1) :=
  rfl

@[simp, grind =] theorem coeff_degExpDivX (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degExpDivX lam) =
      ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (n + 1) :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_degExpDivX (lam : R) :
    PowerSeries.constantCoeff (degExpDivX lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degExpDivX]; simp

/-- Factorization $X \cdot \mathrm{degExpDivX}(\lambda) = e_\lambda(X) - 1$. -/
theorem X_mul_degExpDivX (lam : R) :
    PowerSeries.X * degExpDivX lam = PowerSeries.degExp lam 1 - 1 := by
  ext n; cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp]

/-- Invertibility of `(e_\lambda(X) - 1) / X` in $R\llbracket X \rrbracket$. -/
theorem isUnit_degExpDivX (lam : R) : IsUnit (degExpDivX lam) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_degExpDivX]; exact isUnit_one

/-- Formal generating series $\frac{X}{e_\lambda(X) - 1} = (\mathrm{degExpDivX}(\lambda))^{-1}
\in R\llbracket X \rrbracket$. -/
noncomputable def invDegExpDivX (lam : R) : R⟦X⟧ :=
  (((isUnit_degExpDivX lam).unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)

/-- Definitional unfolding of `invDegExpDivX`. -/
theorem invDegExpDivX_def (lam : R) :
    invDegExpDivX lam = (((isUnit_degExpDivX lam).unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := rfl

@[simp] theorem degExpDivX_mul_invDegExpDivX (lam : R) :
    degExpDivX lam * invDegExpDivX lam = 1 :=
  (isUnit_degExpDivX lam).mul_val_inv

@[simp] theorem invDegExpDivX_mul_degExpDivX (lam : R) :
    invDegExpDivX lam * degExpDivX lam = 1 :=
  (isUnit_degExpDivX lam).val_inv_mul

@[simp] theorem degExp_sub_one_mul_invDegExpDivX (lam : R) :
    (PowerSeries.degExp lam 1 - 1) * invDegExpDivX lam = PowerSeries.X := by
  rw [← X_mul_degExpDivX, mul_assoc, degExpDivX_mul_invDegExpDivX, mul_one]

@[simp] theorem invDegExpDivX_mul_degExp_sub_one (lam : R) :
    invDegExpDivX lam * (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  rw [mul_comm, degExp_sub_one_mul_invDegExpDivX]

/-- Carlitz degenerate Bernoulli number $\beta_{n, \lambda} = \beta_{n, \lambda}(0)$. -/
noncomputable def degBernoulliNumber (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (invDegExpDivX lam)

/-- Definitional unfolding of `degBernoulliNumber`. -/
theorem degBernoulliNumber_def (lam : R) (n : ℕ) :
    degBernoulliNumber lam n = (n.factorial : R) * PowerSeries.coeff n (invDegExpDivX lam) := rfl

@[simp, grind =] theorem degBernoulliNumber_zero (lam : R) : degBernoulliNumber lam 0 = 1 := by
  have h0 := congrArg PowerSeries.constantCoeff (degExpDivX_mul_invDegExpDivX lam)
  rw [map_mul, constantCoeff_degExpDivX, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] at h0
  rw [degBernoulliNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul, h0]

/-- Carlitz degenerate Bernoulli polynomial $\beta_{n, \lambda}(X) \in R[X]$ (eq. (15)). -/
noncomputable def degBernoulliPoly (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k : R) * degBernoulliNumber lam k) * degenerateDescPochhammer R lam (n - k)

/-- Definitional unfolding of `degBernoulliPoly`. -/
theorem degBernoulliPoly_def (lam : R) (n : ℕ) :
    degBernoulliPoly lam n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : R) * degBernoulliNumber lam k) * degenerateDescPochhammer R lam (n - k) :=
  rfl

@[simp, grind =] theorem degBernoulliPoly_zero (lam : R) : degBernoulliPoly lam 0 = 1 := by
  simp [degBernoulliPoly_def]

/-- **Eq. (36)**: $\beta_{n, \lambda}(x) =
\sum_{k=0}^n \binom{n}{k} \beta_{k, \lambda} (x)_{n - k, \lambda}$. -/
theorem eval_degBernoulliPoly_eq_sum_choose (lam x : R) (n : ℕ) :
    (degBernoulliPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degBernoulliNumber lam k * degenerateDescFactorial lam x (n - k) := by
  simp [degBernoulliPoly_def, Polynomial.eval_finsetSum, eval_degenerateDescPochhammer]

@[simp, grind =] theorem eval_degBernoulliPoly_zero (lam : R) (n : ℕ) :
    (degBernoulliPoly lam n).eval 0 = degBernoulliNumber lam n := by
  rw [eval_degBernoulliPoly_eq_sum_choose, Finset.sum_range_succ, Nat.sub_self,
    degenerateDescFactorial_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
  have hz : ∑ k ∈ Finset.range n,
      (n.choose k : R) * degBernoulliNumber lam k * degenerateDescFactorial lam 0 (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have h1 : 1 ≤ n - k := by have := Finset.mem_range.mp hk; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1
      rw [hm, degenerateDescFactorial_zero_arg_succ, mul_zero]
  rw [hz, zero_add]

/-- Exponential generating series factorization for `degBernoulliPoly`. -/
theorem egf_eval_degBernoulliPoly (lam x : R) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degBernoulliPoly lam n).eval x) =
      invDegExpDivX lam * PowerSeries.degExp lam x := by
  have h1 : (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degBernoulliNumber lam n) =
      invDegExpDivX lam := by
    ext n
    rw [PowerSeries.coeff_mk, degBernoulliNumber_def, inv_factorial_rat_smul_mul_factorial_eb]
  rw [← h1, egf_mul_degExp_eq]
  ext n; simp [eval_degBernoulliPoly_eq_sum_choose]

/-- **Eq. (15)**: defining exponential generating function
$\frac{X}{e_\lambda(X) - 1} e_\lambda^x(X) = \sum_{n=0}^\infty \beta_{n, \lambda}(x)
\frac{X^n}{n!}$. -/
theorem degBernoulliPoly_generating_function (lam x : R) :
    (PowerSeries.degExp lam 1 - 1) *
        (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degBernoulliPoly lam n).eval x) =
      PowerSeries.X * PowerSeries.degExp lam x := by
  rw [egf_eval_degBernoulliPoly, ← mul_assoc, degExp_sub_one_mul_invDegExpDivX]

/-- Addition formula $\beta_{n, \lambda}(x + y) =
\sum_{k=0}^n \binom{n}{k} \beta_{k, \lambda}(x) (y)_{n - k, \lambda}$. -/
theorem eval_degBernoulliPoly_add (lam x y : R) (n : ℕ) :
    (degBernoulliPoly lam n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (degBernoulliPoly lam k).eval x *
          degenerateDescFactorial lam y (n - k) := by
  have hprod :
      (PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degBernoulliPoly lam m).eval x) *
          PowerSeries.degExp lam y =
        PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degBernoulliPoly lam m).eval (x + y) := by
    rw [egf_eval_degBernoulliPoly, egf_eval_degBernoulliPoly, mul_assoc, ← PowerSeries.degExp_add]
  rw [egf_mul_degExp_eq] at hprod
  have hc := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n f) hprod
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, inv_factorial_rat_smul_cancel_eb,
    inv_factorial_rat_smul_cancel_eb] at hc
  exact hc.symm

/-- Classical specialization at $\lambda = 0$: $\beta_{n, 0}(x) = B_n(x)$. -/
theorem eval_degBernoulliPoly_zero_left (x : R) (n : ℕ) :
    (degBernoulliPoly (0 : R) n).eval x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  have h1 := degBernoulliPoly_generating_function (0 : R) x
  rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply,
    PowerSeries.degExp_zero_left] at h1
  have h2 := Polynomial.bernoulli_generating_function (A := R) x
  have hsub : (PowerSeries.exp R - 1) *
      ((PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degBernoulliPoly (0 : R) m).eval x) -
        (PowerSeries.mk fun m ↦
          Polynomial.aeval x ((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m))) = 0 := by
    rw [mul_sub, h1, mul_comm (PowerSeries.exp R - 1), h2, sub_self]
  have hexp0 : PowerSeries.exp R - 1 = PowerSeries.X * degExpDivX (0 : R) := by
    simpa [PowerSeries.degExp_zero_left] using (X_mul_degExpDivX (0 : R)).symm
  rw [hexp0, mul_assoc] at hsub
  have hcancelX : ∀ f : R⟦X⟧, PowerSeries.X * f = 0 → f = 0 := fun f hf ↦ by
    ext m; simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (m + 1)) hf
  have hdiff : (PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degBernoulliPoly (0 : R) m).eval x) =
      (PowerSeries.mk fun m ↦
        Polynomial.aeval x ((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m)) :=
    sub_eq_zero.mp ((isUnit_degExpDivX (0 : R)).mul_right_eq_zero.mp (hcancelX _ hsub))
  have hc := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n f) hdiff
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, inv_factorial_rat_smul_cancel_eb,
    map_smul, one_div, inv_factorial_rat_smul_cancel_eb] at hc
  exact hc

private lemma invDegExpDivX_eq_subst (lam : R) :
    invDegExpDivX lam =
      (PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (n + 1)).subst
        (PowerSeries.degExp lam 1 - 1) := by
  set G : R⟦X⟧ := PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (n + 1)
  have hE : PowerSeries.HasSubst (PowerSeries.degExp lam 1 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog : logOneAddSeries lam = PowerSeries.X * G := by
    ext n; cases n with
    | zero => simp
    | succ n => simp [G, PowerSeries.coeff_succ_X_mul]
  have hsub := congrArg (PowerSeries.subst (PowerSeries.degExp lam 1 - 1)) hlog
  rw [logOneAddSeries_subst_degExp_sub_one, PowerSeries.subst_mul hE,
    PowerSeries.subst_X hE] at hsub
  have hmul := congrArg (invDegExpDivX lam * ·) hsub
  rw [← mul_assoc, invDegExpDivX_mul_degExp_sub_one] at hmul
  ext n; simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hmul

/-- **Eq. (35)** (all-$\lambda$ form):
$\beta_{n, \lambda} = \sum_{k=0}^n \frac{(\lambda - 1)_k}{k + 1} S_{2, \lambda}(n, k)$. -/
theorem degBernoulliNumber_eq_sum_degLogCoeff (lam : R) (n : ℕ) :
    degBernoulliNumber lam n =
      ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℚ)⁻¹ • degLogCoeff lam (k + 1)) * stirlingSecond lam n k) := by
  rw [degBernoulliNumber_def, invDegExpDivX_eq_subst, factorial_mul_coeff_subst_degExp_sub_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk]
  congr 1
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, Nat.factorial_succ]
  congr 2; push_cast; field_simp [hk0, hk1]

/-- **Eq. (35)** (paper form): over any characteristic-zero field $K$ with $\lambda \neq 0$,
$\beta_{n, \lambda} = \sum_{k=0}^n \frac{\lambda^k (1)_{k + 1, 1/\lambda}}{k + 1}
S_{2, \lambda}(n, k)$. -/
theorem degBernoulliNumber_eq_sum_stirlingSecond {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    degBernoulliNumber lam n =
      ∑ k ∈ Finset.range (n + 1),
        (lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / ((k + 1 : ℕ) : K)) *
          stirlingSecond lam n k := by
  rw [degBernoulliNumber_eq_sum_degLogCoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degLogCoeff_eq_pow_mul_descFactorial hlam (by omega : 1 ≤ k + 1), Nat.add_sub_cancel,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

/-- **Theorem 5** (all-$\lambda$ form):
$\beta_{n, \lambda}(x) = \sum_{j=0}^n \frac{(\lambda - 1)_j}{j + 1}
\sum_{k=j}^n \binom{n}{k} S_{2, \lambda}(k, j) (x)_{n - k, \lambda}$. -/
theorem eval_degBernoulliPoly_eq_sum_degLogCoeff (lam x : R) (n : ℕ) :
    (degBernoulliPoly lam n).eval x =
      ∑ j ∈ Finset.range (n + 1),
        ((j + 1 : ℚ)⁻¹ • degLogCoeff lam (j + 1)) *
          ∑ k ∈ Finset.Icc j n,
            (n.choose k : R) * stirlingSecond lam k j * degenerateDescFactorial lam x (n - k) := by
  rw [eval_degBernoulliPoly_eq_sum_choose]
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : R) * degBernoulliNumber lam k * degenerateDescFactorial lam x (n - k) =
        ∑ j ∈ Finset.range (n + 1),
          ((j + 1 : ℚ)⁻¹ • degLogCoeff lam (j + 1)) *
            ((n.choose k : R) * stirlingSecond lam k j *
              degenerateDescFactorial lam x (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [degBernoulliNumber_eq_sum_degLogCoeff, Finset.mul_sum, Finset.sum_mul]
    trans ∑ j ∈ Finset.range (k + 1),
        ((j + 1 : ℚ)⁻¹ • degLogCoeff lam (j + 1)) *
          ((n.choose k : R) * stirlingSecond lam k j * degenerateDescFactorial lam x (n - k))
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j _ hnot ↦ ?_
      have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [stirlingSecond_eq_zero_of_lt lam hkj, mul_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
    fun k hk hnot ↦ ?_
  have hkj : k < j := by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mem_Icc, not_and_or] at hnot
    omega
  rw [stirlingSecond_eq_zero_of_lt lam hkj, mul_zero, zero_mul]

/-- **Theorem 5** (paper form, eq. (37)): over any characteristic-zero field $K$ with
$\lambda \neq 0$,
$\beta_{n, \lambda}(x) = \sum_{j=0}^n \frac{\lambda^j (1)_{j + 1, 1/\lambda}}{j + 1}
\sum_{k=j}^n \binom{n}{k} S_{2, \lambda}(k, j) (x)_{n - k, \lambda}$. -/
theorem eval_degBernoulliPoly_eq_sum_stirlingSecond_choose {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (x : K) (n : ℕ) :
    (degBernoulliPoly lam n).eval x =
      ∑ j ∈ Finset.range (n + 1),
        (lam ^ j * degenerateDescFactorial lam⁻¹ 1 (j + 1) / ((j + 1 : ℕ) : K)) *
          ∑ k ∈ Finset.Icc j n,
            (n.choose k : K) * stirlingSecond lam k j * degenerateDescFactorial lam x (n - k) := by
  rw [eval_degBernoulliPoly_eq_sum_degLogCoeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degLogCoeff_eq_pow_mul_descFactorial hlam (by omega : 1 ≤ j + 1), Nat.add_sub_cancel,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

/-- **Theorem 6** (all-$\lambda$ form):
$\sum_{k=0}^n \beta_{k, \lambda}(x) S_{1, \lambda}(n, k) =
n! \sum_{k=0}^n \binom{x}{k} \frac{(\lambda - 1)_{n - k}}{(n - k + 1)!}$. -/
theorem sum_eval_degBernoulliPoly_mul_stirlingFirst_all [BinomialRing R] (lam x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (degBernoulliPoly lam k).eval x * stirlingFirst lam n k =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose x k * (((n - k + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (n - k + 1)) := by
  set L : R⟦X⟧ := logOneAddSeries lam
  have hL := hasSubst_logOneAddSeries lam
  have hE : PowerSeries.HasSubst (PowerSeries.degExp lam 1 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  set Bx : R⟦X⟧ := PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degBernoulliPoly lam m).eval x
  have hsub := congrArg (PowerSeries.subst L) (egf_eval_degBernoulliPoly lam x)
  rw [PowerSeries.subst_mul hL, invDegExpDivX_eq_subst,
    PowerSeries.subst_comp_subst_apply hE hL, degExp_one_sub_one_subst_logOneAddSeries,
    PowerSeries.X_subst, degExp_subst_logOneAddSeries,
    mul_comm _ (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧))] at hsub
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n f) hsub
  rw [factorial_mul_coeff_subst_logOneAddSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hcoef
  dsimp only at hcoef
  have hLHS : ∑ k ∈ Finset.range (n + 1),
      (k.factorial : R) * PowerSeries.coeff k Bx * stirlingFirst lam n k =
        ∑ k ∈ Finset.range (n + 1), (degBernoulliPoly lam k).eval x * stirlingFirst lam n k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mk, inv_factorial_rat_smul_cancel_eb]
  rw [← hLHS, hcoef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.oneAddPow_X_eq_binomialSeries, PowerSeries.binomialSeries_coeff, smul_eq_mul,
    mul_one, PowerSeries.coeff_mk]

/-- **Theorem 6** (paper form, eq. (39)): over any characteristic-zero field $K$ with
$\lambda \neq 0$,
$\sum_{k=0}^n \beta_{k, \lambda}(x) S_{1, \lambda}(n, k) =
n! \sum_{k=0}^n \binom{x}{k} \frac{\lambda^{n - k} (1)_{n - k + 1, 1/\lambda}}{(n - k + 1)!}$. -/
theorem sum_eval_degBernoulliPoly_mul_stirlingFirst {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (x : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (degBernoulliPoly lam k).eval x * stirlingFirst lam n k =
      (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose x k *
            (lam ^ (n - k) * degenerateDescFactorial lam⁻¹ 1 (n - k + 1) /
              ((n - k + 1).factorial : K)) := by
  rw [sum_eval_degBernoulliPoly_mul_stirlingFirst_all]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degLogCoeff_eq_pow_mul_descFactorial hlam (by omega : 1 ≤ n - k + 1), Nat.add_sub_cancel,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

/-- **Theorem 7** (all-$\lambda$ form):
$\beta_{n, \lambda}(x) = \sum_{k=0}^n k!\, S_{2, \lambda}(n, k) \sum_{j=0}^k \binom{x}{j}
\frac{(\lambda - 1)_{k - j}}{(k - j + 1)!}$. -/
theorem eval_degBernoulliPoly_eq_sum_stirlingSecond_all [BinomialRing R] (lam x : R) (n : ℕ) :
    (degBernoulliPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : R) * stirlingSecond lam n k *
        ∑ j ∈ Finset.range (k + 1),
          Ring.choose x j * (((k - j + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (k - j + 1)) := by
  have h := (stirling_inversion_iff (M := R) lam
    (fun m ↦ (m.factorial : R) *
      ∑ j ∈ Finset.range (m + 1),
        Ring.choose x j * (((m - j + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (m - j + 1)))
    (fun m ↦ (degBernoulliPoly lam m).eval x)).mpr
    (fun m ↦ by
      rw [← sum_eval_degBernoulliPoly_mul_stirlingFirst_all lam x m]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, mul_comm]) n
  rw [h]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_eq_mul, mul_left_comm, ← mul_assoc]

/-- **Theorem 7** (paper form, eq. (40)): over any characteristic-zero field $K$ with
$\lambda \neq 0$,
$\beta_{n, \lambda}(x) = \sum_{k=0}^n k!\, S_{2, \lambda}(n, k) \sum_{j=0}^k \binom{x}{j}
\frac{\lambda^{k - j}}{(k - j + 1)!} (1)_{k - j + 1, 1/\lambda}$. -/
theorem eval_degBernoulliPoly_eq_sum_stirlingSecond {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (x : K) (n : ℕ) :
    (degBernoulliPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : K) * stirlingSecond lam n k *
        ∑ j ∈ Finset.range (k + 1),
          Ring.choose x j *
            (lam ^ (k - j) / ((k - j + 1).factorial : K) *
              degenerateDescFactorial lam⁻¹ 1 (k - j + 1)) := by
  rw [eval_degBernoulliPoly_eq_sum_stirlingSecond_all]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degLogCoeff_eq_pow_mul_descFactorial hlam (by omega : 1 ≤ k - j + 1), Nat.add_sub_cancel,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

/-- **Theorem 7** ($x = 0$ specialization, line 356): over any characteristic-zero field $K$ with
$\lambda \neq 0$,
$\beta_{n, \lambda} = \sum_{k=0}^n k!\, S_{2, \lambda}(n, k) \frac{\lambda^k}{(k + 1)!}
(1)_{k + 1, 1/\lambda}$. -/
theorem degBernoulliNumber_eq_sum_factorial_stirlingSecond {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    degBernoulliNumber lam n =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : K) * stirlingSecond lam n k *
          (lam ^ k / ((k + 1).factorial : K) * degenerateDescFactorial lam⁻¹ 1 (k + 1)) := by
  rw [← eval_degBernoulliPoly_zero, eval_degBernoulliPoly_eq_sum_stirlingSecond hlam 0 n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_range_succ', Nat.sub_zero, Ring.choose_zero_right, one_mul]
  have hz : ∑ j ∈ Finset.range k,
      Ring.choose (0 : K) (j + 1) *
        (lam ^ (k - (j + 1)) / ((k - (j + 1) + 1).factorial : K) *
          degenerateDescFactorial lam⁻¹ 1 (k - (j + 1) + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hc0 : Ring.choose (0 : K) (j + 1) = 0 := by
        have h := Ring.descPochhammer_eq_factorial_smul_choose (0 : K) (j + 1)
        rw [descPochhammer_succ_left, Polynomial.smeval_X_mul, zero_mul, nsmul_eq_mul] at h
        have hfac : ((j + 1).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
        exact (mul_eq_zero.mp h.symm).resolve_left hfac
      rw [hc0, zero_mul]
  rw [hz, zero_add]

end DegenerateBernoulli

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness on $\mathbb{Q}$ verifying `degEulerPoly`, `degBernoulliPoly`,
and Theorems 4, 5, 6, and 7 at $\lambda = 1/3, x = 1/2, n = 2$. -/
theorem exists_degEulerBernoulli_witness :
    Nontrivial ℚ ∧
      (degEulerPoly (1 / 3 : ℚ) 2).eval (1 / 2) = -1 / 4 ∧
      (degBernoulliPoly (1 / 3 : ℚ) 2).eval (1 / 2) = -11 / 108 ∧
      ∑ k ∈ Finset.range 3,
          stirlingFirst (1 / 3 : ℚ) 2 k * (degEulerPoly (1 / 3 : ℚ) k).eval (1 / 2) = -1 / 4 ∧
      ∑ k ∈ Finset.range 3,
          (degBernoulliPoly (1 / 3 : ℚ) k).eval (1 / 2) *
            stirlingFirst (1 / 3 : ℚ) 2 k = -23 / 108 := by
  have hch1 : Ring.choose (1 / 2 : ℚ) 1 = 1 / 2 := Ring.choose_one_right (1 / 2 : ℚ)
  have hch2 : Ring.choose (1 / 2 : ℚ) 2 = -1 / 8 := by
    rw [choose_half_eq_centralBinom (K := ℚ) 2]
    norm_num [Nat.choose]
  have he2 : (degEulerPoly (1 / 3 : ℚ) 2).eval (1 / 2) = -1 / 4 := by
    rw [eval_degEulerPoly_half]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, stirlingSecond_succ_zero,
      stirlingSecond_succ_succ, stirlingSecond_self, Nat.factorial, Nat.choose]
    norm_num
  have hb2 : (degBernoulliPoly (1 / 3 : ℚ) 2).eval (1 / 2) = -11 / 108 := by
    rw [eval_degBernoulliPoly_eq_sum_stirlingSecond (by norm_num) (1 / 2) 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, stirlingSecond_succ_zero,
      stirlingSecond_succ_succ, stirlingSecond_self, Nat.factorial, Ring.choose_zero_right,
      hch1, hch2, degenerateDescFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hthm4 : ∑ k ∈ Finset.range 3,
      stirlingFirst (1 / 3 : ℚ) 2 k * (degEulerPoly (1 / 3 : ℚ) k).eval (1 / 2) = -1 / 4 := by
    rw [sum_stirlingFirst_mul_eval_degEulerPoly]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ring.choose_zero_right,
      hch1, hch2, Nat.factorial]
    norm_num
  have hthm6 : ∑ k ∈ Finset.range 3,
      (degBernoulliPoly (1 / 3 : ℚ) k).eval (1 / 2) * stirlingFirst (1 / 3 : ℚ) 2 k =
        -23 / 108 := by
    rw [sum_eval_degBernoulliPoly_mul_stirlingFirst (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ring.choose_zero_right,
      hch1, hch2, degenerateDescFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.factorial]
    norm_num
  exact ⟨inferInstance, he2, hb2, hthm4, hthm6⟩

end Papers.arxiv_2205_01928
