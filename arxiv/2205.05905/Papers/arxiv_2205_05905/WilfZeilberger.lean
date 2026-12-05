module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2205_05905.ComplexGammaBinomial

/-!
# Wilf–Zeilberger Proof Certificates for Knuth's Old Sum (`arXiv:2205.05905v1`, Remark 1)

This module formalizes under standard Lean axioms Remark 1 (`\eqref{mainFnk}`, lines 245–261) of
Arjun K. Rathie and John M. Campbell, *Generalizations and variants of Knuth's old sum*
(`arXiv:2205.05905v1`): the Wilf–Zeilberger (WZ) kernel $F(n, k)$, rational proof certificate
$R(n, k)$, singularity-free companion $G(n, k)$, telescoping recurrence
$F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)$, constant-sum evaluation
$\sum_{k=0}^{2n} F(n, k) = 1$, deduction of the nonvanishing case of Proposition 1 from the WZ
identity, and the coincidence between the Proposition 1 and Proposition 2 WZ kernels and
certificates.

## Main declarations

* `Papers.arxiv_2205_05905.wzKernel`, `Papers.arxiv_2205_05905.wzKernel_def`,
  `Papers.arxiv_2205_05905.wzKernel_apply`: the WZ summand $F(n, k)$ from `\eqref{mainFnk}`.
* `Papers.arxiv_2205_05905.wzCert`, `Papers.arxiv_2205_05905.wzCert_def`,
  `Papers.arxiv_2205_05905.wzCert_apply`: the rational WZ proof certificate $R(n, k)$.
* `Papers.arxiv_2205_05905.wzCompanion`, `Papers.arxiv_2205_05905.wzCompanion_def`,
  `Papers.arxiv_2205_05905.wzCompanion_apply`: the singularity-free WZ companion $G(n, k)$.
* `Papers.arxiv_2205_05905.wzKernel_prop2_eq`: coincidence between the normalized Proposition 2
  summand/certificate (`main.tex`, line 258) and `wzKernel`/`wzCert`.
* `Papers.arxiv_2205_05905.wzCompanion_eq_mul_wzCert`: $G(n, k) = F(n, k) R(n, k)$ for
  $k \le 2n$.
* `Papers.arxiv_2205_05905.wzKernel_telescope`: WZ telescoping identity
  $F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)$.
* `Papers.arxiv_2205_05905.wzKernel_sum_eq_one`: $\sum_{k=0}^{2n} F(n, k) = 1$ via WZ
  telescoping.
* `Papers.arxiv_2205_05905.prop1_even_via_wz`: the even-index case of Proposition 1 deduced
  directly from `wzKernel_sum_eq_one`.
* `Papers.arxiv_2205_05905.wzKernel_witness`: concrete WZ sum and telescoping check at
  `n = 1, ℓ = 1 / 4`.

## Source correspondence

* `main.tex`, Remark 1 (`\eqref{mainFnk}`, lines 245–261):
  `Papers.arxiv_2205_05905.wzKernel`, `Papers.arxiv_2205_05905.wzCert`,
  `Papers.arxiv_2205_05905.wzCompanion`, `Papers.arxiv_2205_05905.wzKernel_prop2_eq`,
  `Papers.arxiv_2205_05905.wzCompanion_eq_mul_wzCert`,
  `Papers.arxiv_2205_05905.wzKernel_telescope`,
  `Papers.arxiv_2205_05905.wzKernel_sum_eq_one`, `Papers.arxiv_2205_05905.prop1_even_via_wz`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05905

open Finset
open scoped Nat

private lemma add_one_ne_neg_nat {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) (m : ℕ) :
    ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  hℓ (2 * m + 1) (by push_cast; linear_combination 2 * h)

private lemma nat_add_add_one_ne_neg_nat {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) (n m : ℕ) :
    (n : ℂ) + ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  add_one_ne_neg_nat hℓ (n + m) (by push_cast; linear_combination h)

private lemma nat_add_two_mul_add_one_ne_neg_nat {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ))
    (n m : ℕ) : (n : ℂ) + 2 * ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  hℓ (n + m) (by push_cast; linear_combination h)

/-- The Wilf–Zeilberger summand `F(n, k)` of Rathie–Campbell (`\eqref{mainFnk}`, lines 248–250). -/
noncomputable def wzKernel (n k : ℕ) (ℓ : ℂ) : ℂ :=
  gammaChoose (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
    gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) *
    (2 : ℂ) ^ (2 * n) / gammaChoose (2 * (n : ℂ) + ℓ) (n : ℂ) * (-1 / 2 : ℂ) ^ k

/-- Function-level definitional expansion of `wzKernel`. -/
theorem wzKernel_def :
    wzKernel = fun (n k : ℕ) (ℓ : ℂ) ↦
      gammaChoose (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
        gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) *
        (2 : ℂ) ^ (2 * n) / gammaChoose (2 * (n : ℂ) + ℓ) (n : ℂ) *
        (-1 / 2 : ℂ) ^ k := by
  rfl

/-- Pointwise evaluation of `wzKernel`. -/
@[simp, grind =]
theorem wzKernel_apply (n k : ℕ) (ℓ : ℂ) :
    wzKernel n k ℓ =
      gammaChoose (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
        gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) *
        (2 : ℂ) ^ (2 * n) / gammaChoose (2 * (n : ℂ) + ℓ) (n : ℂ) *
        (-1 / 2 : ℂ) ^ k := by
  rfl

/-- The rational Wilf–Zeilberger certificate `R(n, k)` of Rathie–Campbell (`main.tex`, lines
253–254). -/
noncomputable def wzCert (n k : ℕ) (ℓ : ℂ) : ℂ :=
  -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
    ((-2 * (n : ℂ) + (k : ℂ) - 1) * (-2 * (n : ℂ) + (k : ℂ) - 2))

/-- Function-level definitional expansion of `wzCert`. -/
theorem wzCert_def :
    wzCert = fun (n k : ℕ) (ℓ : ℂ) ↦
      -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
        ((-2 * (n : ℂ) + (k : ℂ) - 1) * (-2 * (n : ℂ) + (k : ℂ) - 2)) := by
  rfl

/-- Pointwise evaluation of `wzCert`. -/
@[simp, grind =]
theorem wzCert_apply (n k : ℕ) (ℓ : ℂ) :
    wzCert n k ℓ =
      -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
        ((-2 * (n : ℂ) + (k : ℂ) - 1) * (-2 * (n : ℂ) + (k : ℂ) - 2)) := by
  rfl

/-- The singularity-free WZ companion `G(n, k)` obtained by cancelling the removable boundary
poles `k = 2 * n + 1` and `k = 2 * n + 2` in `wzKernel n k ℓ * wzCert n k ℓ` against
`wzKernel (n + 1) k ℓ`. -/
noncomputable def wzCompanion (n k : ℕ) (ℓ : ℂ) : ℂ :=
  -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
      (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)) *
    wzKernel (n + 1) k ℓ

/-- Function-level definitional expansion of `wzCompanion`. -/
theorem wzCompanion_def :
    wzCompanion = fun (n k : ℕ) (ℓ : ℂ) ↦
      -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
          (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)) *
        wzKernel (n + 1) k ℓ := by
  rfl

/-- Pointwise evaluation of `wzCompanion`. -/
@[simp, grind =]
theorem wzCompanion_apply (n k : ℕ) (ℓ : ℂ) :
    wzCompanion n k ℓ =
      -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
          (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)) *
        wzKernel (n + 1) k ℓ := by
  rfl

/-- Coincidence between the normalized Proposition 2 summand and `wzKernel n k ℓ`, confirming why
Remark 1's second WZ certificate `-k(k + 2ℓ) / ((k - 2n - 2)(k - 2n - 1))` equals `wzCert n k ℓ`. -/
theorem wzKernel_prop2_eq (n k : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    (-1 / 2 : ℂ) ^ k *
        (((2 * n).choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
          gammaChoose ((k : ℂ) + ℓ) (k : ℂ)) /
        ((2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
          gammaChoose ((n : ℂ) + ℓ) (n : ℂ)) =
      wzKernel n k ℓ ∧
      -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
          (((k : ℂ) - 2 * (n : ℂ) - 2) * ((k : ℂ) - 2 * (n : ℂ) - 1)) =
        wzCert n k ℓ := by
  refine ⟨?_, by rw [wzCert_apply]; congr 1; ring⟩
  have hG_2nℓ : Complex.Gamma (2 * (n : ℂ) + ℓ + 1) ≠ 0 := by
    rw [show 2 * (n : ℂ) + ℓ + 1 = ((2 * n : ℕ) : ℂ) + ℓ + 1 by push_cast; ring]
    exact Complex.Gamma_ne_zero (nat_add_add_one_ne_neg_nat hℓ (2 * n))
  have hG_nℓ : Complex.Gamma ((n : ℂ) + ℓ + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (nat_add_add_one_ne_neg_nat hℓ n)
  have hG_kℓ : Complex.Gamma ((k : ℂ) + ℓ + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (nat_add_add_one_ne_neg_nat hℓ k)
  have hG_ℓ : Complex.Gamma (ℓ + 1) ≠ 0 := Complex.Gamma_ne_zero (add_one_ne_neg_nat hℓ)
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2n_ne : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have h2pow : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) two_ne_zero
  have hchoose_n : ((2 * n).choose n : ℂ) = ((2 * n)! : ℂ) / ((n ! : ℂ) * (n ! : ℂ)) := by
    have hch_nat : (2 * n).choose n * n ! * n ! = (2 * n)! := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n two_pos)
      rwa [show 2 * n - n = n by omega] at h
    rw [eq_div_iff (mul_ne_zero hn_ne hn_ne), ← mul_assoc]
    exact_mod_cast hch_nat
  rw [wzKernel_apply, ← gammaChoose_natCast (2 * n) k,
    gammaChoose_def (((2 * n : ℕ) : ℂ)) (k : ℂ),
    gammaChoose_def ((k : ℂ) + ℓ) (k : ℂ),
    gammaChoose_def ((n : ℂ) + ℓ) (n : ℂ),
    gammaChoose_def (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ),
    gammaChoose_def (2 * (n : ℂ) + ℓ) (n : ℂ),
    Complex.Gamma_nat_eq_factorial (2 * n), Complex.Gamma_nat_eq_factorial n,
    Complex.Gamma_nat_eq_factorial k, hchoose_n, inv_pow,
    add_sub_cancel_left, add_sub_cancel_left,
    show ((2 * n : ℕ) : ℂ) - (k : ℂ) + 1 = 2 * (n : ℂ) - (k : ℂ) + 1 by push_cast; ring,
    show 2 * (n : ℂ) + ℓ - ((k : ℂ) + ℓ) + 1 = 2 * (n : ℂ) - (k : ℂ) + 1 by ring,
    show 2 * (n : ℂ) + ℓ - (n : ℂ) + 1 = (n : ℂ) + ℓ + 1 by ring]
  by_cases hG_rem : Complex.Gamma (2 * (n : ℂ) - (k : ℂ) + 1) = 0
  · simp [hG_rem]
  · field_simp [hG_2nℓ, hG_nℓ, hG_kℓ, hG_ℓ, hn_ne, hk_ne, h2n_ne, h2pow, hG_rem]

private lemma wzKernel_eq_explicit (n k : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    wzKernel n k ℓ =
      (n ! : ℂ) * Complex.Gamma ((n : ℂ) + ℓ + 1) * (2 : ℂ) ^ (2 * n) /
        (Complex.Gamma ((k : ℂ) + ℓ + 1) * Complex.Gamma (2 * (n : ℂ) - (k : ℂ) + 1)) *
        gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) * (-1 / 2 : ℂ) ^ k := by
  have hG_2nℓ : Complex.Gamma (2 * (n : ℂ) + ℓ + 1) ≠ 0 := by
    rw [show 2 * (n : ℂ) + ℓ + 1 = ((2 * n : ℕ) : ℂ) + ℓ + 1 by push_cast; ring]
    exact Complex.Gamma_ne_zero (nat_add_add_one_ne_neg_nat hℓ (2 * n))
  have hG_nℓ : Complex.Gamma ((n : ℂ) + ℓ + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (nat_add_add_one_ne_neg_nat hℓ n)
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [wzKernel_apply, gammaChoose_def (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ),
    gammaChoose_def (2 * (n : ℂ) + ℓ) (n : ℂ),
    show 2 * (n : ℂ) + ℓ - ((k : ℂ) + ℓ) + 1 = 2 * (n : ℂ) - (k : ℂ) + 1 by ring,
    show 2 * (n : ℂ) + ℓ - (n : ℂ) + 1 = (n : ℂ) + ℓ + 1 by ring,
    Complex.Gamma_nat_eq_factorial n]
  by_cases hG_kℓ : Complex.Gamma ((k : ℂ) + ℓ + 1) = 0
  · simp [hG_kℓ]
  by_cases hG_rem : Complex.Gamma (2 * (n : ℂ) - (k : ℂ) + 1) = 0
  · simp [hG_rem]
  field_simp [hG_2nℓ, hG_nℓ, hn_ne, hG_kℓ, hG_rem]

private lemma wzKernel_eq_zero_of_gt {n k : ℕ} (hgt : 2 * n < k) (ℓ : ℂ) :
    wzKernel n k ℓ = 0 := by
  rw [wzKernel_apply, gammaChoose_def (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ)]
  have harg : 2 * (n : ℂ) + ℓ - ((k : ℂ) + ℓ) + 1 = -((k - 2 * n - 1 : ℕ) : ℂ) := by
    have hnat : 2 * n + (k - 2 * n - 1) + 1 = k := by omega
    have hcast : ((2 * n : ℕ) : ℂ) + ((k - 2 * n - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
      exact_mod_cast hnat
    push_cast at hcast; linear_combination hcast
  rw [harg, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero, zero_mul, zero_mul, zero_div,
    zero_mul]

private lemma four_mul_wzKernel_eq {n k : ℕ} (hk : k ≤ 2 * n) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) * wzKernel n k ℓ =
      (2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1) * wzKernel (n + 1) k ℓ := by
  rw [wzKernel_eq_explicit n k hℓ, wzKernel_eq_explicit (n + 1) k hℓ]
  have hnℓ1_ne : (n : ℂ) + ℓ + 1 ≠ 0 := by simpa using nat_add_add_one_ne_neg_nat hℓ n 0
  have hG_nℓ1 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + ℓ + 1) =
      ((n : ℂ) + ℓ + 1) * Complex.Gamma ((n : ℂ) + ℓ + 1) := by
    rw [show ((n + 1 : ℕ) : ℂ) + ℓ + 1 = ((n : ℂ) + ℓ + 1) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hnℓ1_ne]
  have hd1 : (2 * (n : ℂ) - (k : ℂ) + 1) ≠ 0 := by
    have hc : ((2 * n - k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
  have hd2 : (2 * (n : ℂ) - (k : ℂ) + 2) ≠ 0 := by
    have hc : ((2 * n - k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hG_rem : Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - (k : ℂ) + 1) =
      (2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1) *
        Complex.Gamma (2 * (n : ℂ) - (k : ℂ) + 1) := by
    rw [show 2 * ((n + 1 : ℕ) : ℂ) - (k : ℂ) + 1 = (2 * (n : ℂ) - (k : ℂ) + 2) + 1 by
        push_cast; ring,
      Complex.Gamma_add_one _ hd2,
      show 2 * (n : ℂ) - (k : ℂ) + 2 = (2 * (n : ℂ) - (k : ℂ) + 1) + 1 by ring,
      Complex.Gamma_add_one _ hd1, ← mul_assoc]
  rw [hG_nℓ1, hG_rem, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc _ = ((2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1)) *
          (((2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1))⁻¹ *
            (4 * ((n : ℂ) + 1) * (n ! : ℂ) * ((n : ℂ) + ℓ + 1) *
              Complex.Gamma ((n : ℂ) + ℓ + 1) * (2 : ℂ) ^ (2 * n) *
              (Complex.Gamma (2 * (n : ℂ) - (k : ℂ) + 1))⁻¹ *
              (Complex.Gamma ((k : ℂ) + ℓ + 1))⁻¹ *
              gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) * (-1 / 2 : ℂ) ^ k)) := by
        rw [mul_inv_cancel_left₀ (mul_ne_zero hd2 hd1)]; ring
    _ = _ := by rw [mul_inv]; ring

/-- For every `k ≤ 2 * n`, `wzCompanion n k ℓ = wzKernel n k ℓ * wzCert n k ℓ`. -/
theorem wzCompanion_eq_mul_wzCert {n k : ℕ} (hk : k ≤ 2 * n) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    wzCompanion n k ℓ = wzKernel n k ℓ * wzCert n k ℓ := by
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnℓ1_ne : (n : ℂ) + ℓ + 1 ≠ 0 := by simpa using nat_add_add_one_ne_neg_nat hℓ n 0
  have h4_ne : (4 : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hn1_ne) hnℓ1_ne
  have hd1 : (2 * (n : ℂ) - (k : ℂ) + 1) ≠ 0 := by
    have hc : ((2 * n - k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
  have hd2 : (2 * (n : ℂ) - (k : ℂ) + 2) ≠ 0 := by
    have hc : ((2 * n - k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hd_prod : (-2 * (n : ℂ) + (k : ℂ) - 1) * (-2 * (n : ℂ) + (k : ℂ) - 2) =
      (2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1) := by ring
  rw [wzCompanion_apply, wzCert_apply, hd_prod]
  apply mul_left_cancel₀ h4_ne
  apply mul_left_cancel₀ (mul_ne_zero hd2 hd1)
  have hrel := four_mul_wzKernel_eq hk hℓ
  calc ((2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1)) *
        (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) *
          (-((k : ℂ) * ((k : ℂ) + 2 * ℓ)) / (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)) *
            wzKernel (n + 1) k ℓ))
      = -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) *
          (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) * wzKernel n k ℓ) := by
        rw [← mul_assoc (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)), mul_div_cancel₀ _ h4_ne]
        linear_combination -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) * hrel.symm
    _ = ((2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1)) *
          (-((k : ℂ) * ((k : ℂ) + 2 * ℓ)) /
            ((2 * (n : ℂ) - (k : ℂ) + 2) * (2 * (n : ℂ) - (k : ℂ) + 1))) *
          (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) * wzKernel n k ℓ) := by
        rw [mul_div_cancel₀ _ (mul_ne_zero hd2 hd1)]
    _ = _ := by ring

/-- **Wilf–Zeilberger telescoping identity (`\eqref{mainFnk}`)**: for every `n, k : ℕ` and `ℓ : ℂ`
with `2 * ℓ + 1 ∉ -ℕ`,
`wzKernel (n + 1) k ℓ - wzKernel n k ℓ = wzCompanion n (k + 1) ℓ - wzCompanion n k ℓ`. -/
theorem wzKernel_telescope (n k : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    wzKernel (n + 1) k ℓ - wzKernel n k ℓ = wzCompanion n (k + 1) ℓ - wzCompanion n k ℓ := by
  by_cases hk_gt : 2 * n + 2 < k
  · rw [wzKernel_eq_zero_of_gt (by omega), wzKernel_eq_zero_of_gt (by omega),
      wzCompanion_apply, wzCompanion_apply, wzKernel_eq_zero_of_gt (by omega),
      wzKernel_eq_zero_of_gt hk_gt]; ring
  · have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnℓ1_ne : (n : ℂ) + ℓ + 1 ≠ 0 := by simpa using nat_add_add_one_ne_neg_nat hℓ n 0
    have h4_ne : (4 : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hn1_ne) hnℓ1_ne
    have hFn_eq : 4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) * wzKernel n k ℓ =
        (2 * (n : ℂ) + 2 - (k : ℂ)) * (2 * (n : ℂ) + 1 - (k : ℂ)) * wzKernel (n + 1) k ℓ := by
      by_cases hkn : k ≤ 2 * n
      · rw [four_mul_wzKernel_eq hkn hℓ]; ring
      · rw [wzKernel_eq_zero_of_gt (Nat.lt_of_not_ge hkn), mul_zero]
        rcases (by omega : k = 2 * n + 1 ∨ k = 2 * n + 2) with rfl | rfl <;> { push_cast; ring }
    have hGk1_eq : 4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) * wzCompanion n (k + 1) ℓ =
        (2 * (n : ℂ) + 2 - (k : ℂ)) * (2 * (k : ℂ) + 2 * ℓ + 1) * wzKernel (n + 1) k ℓ := by
      rw [wzCompanion_apply, ← mul_assoc (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)),
        mul_div_cancel₀ _ h4_ne]
      by_cases hk2 : k = 2 * n + 2
      · subst hk2; rw [wzKernel_eq_zero_of_gt (by omega)]; push_cast; ring
      · rw [wzKernel_eq_explicit (n + 1) (k + 1) hℓ, wzKernel_eq_explicit (n + 1) k hℓ]
        have hkℓ1_ne : (k : ℂ) + ℓ + 1 ≠ 0 := by simpa using nat_add_add_one_ne_neg_nat hℓ k 0
        have hG_k1ℓ : Complex.Gamma (((k + 1 : ℕ) : ℂ) + ℓ + 1) =
            ((k : ℂ) + ℓ + 1) * Complex.Gamma ((k : ℂ) + ℓ + 1) := by
          rw [show ((k + 1 : ℕ) : ℂ) + ℓ + 1 = ((k : ℂ) + ℓ + 1) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ hkℓ1_ne]
        have hd_sub : 2 * (n : ℂ) + 2 - (k : ℂ) ≠ 0 := by
          have hc : ((2 * n + 2 - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
        have hd_rem : 2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
          rwa [show 2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) + 2 - (k : ℂ) by
            push_cast; ring]
        have hG_rem_step : Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - (k : ℂ) + 1) =
            (2 * (n : ℂ) + 2 - (k : ℂ)) *
              Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1) := by
          rw [show 2 * ((n + 1 : ℕ) : ℂ) - (k : ℂ) + 1 =
              (2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ hd_rem]
          congr 1; push_cast; ring
        have hchoose_step : ((k : ℂ) + 1) * ((k : ℂ) + 2 * ℓ + 1) *
            gammaChoose (2 * ((k + 1 : ℕ) : ℂ) + 2 * ℓ) ((k + 1 : ℕ) : ℂ) =
            2 * (2 * (k : ℂ) + 2 * ℓ + 1) * ((k : ℂ) + ℓ + 1) *
              gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) := by
          have h2k2_ne : 2 * (k : ℂ) + 2 * ℓ + 2 ≠ 0 := by
            rw [show 2 * (k : ℂ) + 2 * ℓ + 2 = 2 * ((k : ℂ) + ℓ + 1) by ring]
            exact mul_ne_zero two_ne_zero hkℓ1_ne
          have h2k1_ne : 2 * (k : ℂ) + 2 * ℓ + 1 ≠ 0 := by
            simpa [Nat.cast_mul] using nat_add_two_mul_add_one_ne_neg_nat hℓ (2 * k) 0
          have hk2l1_ne : (k : ℂ) + 2 * ℓ + 1 ≠ 0 := by
            simpa using nat_add_two_mul_add_one_ne_neg_nat hℓ k 0
          have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hG_2k : Complex.Gamma (2 * (k : ℂ) + 2 * ℓ + 1) ≠ 0 := by
            rw [show 2 * (k : ℂ) + 2 * ℓ + 1 = ((2 * k : ℕ) : ℂ) + 2 * ℓ + 1 by push_cast; ring]
            exact Complex.Gamma_ne_zero (nat_add_two_mul_add_one_ne_neg_nat hℓ (2 * k))
          have hG_k2l : Complex.Gamma ((k : ℂ) + 2 * ℓ + 1) ≠ 0 :=
            Complex.Gamma_ne_zero (nat_add_two_mul_add_one_ne_neg_nat hℓ k)
          rw [gammaChoose_def, gammaChoose_def,
            show 2 * ((k + 1 : ℕ) : ℂ) + 2 * ℓ + 1 = (2 * (k : ℂ) + 2 * ℓ + 2) + 1 by
              push_cast; ring,
            Complex.Gamma_add_one _ h2k2_ne,
            show 2 * (k : ℂ) + 2 * ℓ + 2 = (2 * (k : ℂ) + 2 * ℓ + 1) + 1 by ring,
            Complex.Gamma_add_one _ h2k1_ne,
            show 2 * ((k + 1 : ℕ) : ℂ) + 2 * ℓ - ((k + 1 : ℕ) : ℂ) + 1 =
              ((k : ℂ) + 2 * ℓ + 1) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ hk2l1_ne,
            show 2 * (k : ℂ) + 2 * ℓ - (k : ℂ) + 1 = (k : ℂ) + 2 * ℓ + 1 by ring,
            Complex.Gamma_nat_eq_factorial (k + 1), Complex.Gamma_nat_eq_factorial k,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hk1_ne, hk_fac, hG_2k, hG_k2l]; ring
        rw [hG_k1ℓ, hG_rem_step, pow_succ (-1 / 2 : ℂ)]
        have hk_cast : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
        have hrearr : -(((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + 2 * ℓ)) *
            (((n + 1)! : ℂ) * Complex.Gamma (((n + 1 : ℕ) : ℂ) + ℓ + 1) *
              (2 : ℂ) ^ (2 * (n + 1)) /
              (((k : ℂ) + ℓ + 1) * Complex.Gamma ((k : ℂ) + ℓ + 1) *
                Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1)) *
              gammaChoose (2 * ((k + 1 : ℕ) : ℂ) + 2 * ℓ) ((k + 1 : ℕ) : ℂ) *
              ((-1 / 2 : ℂ) ^ k * (-1 / 2))) =
            (((n + 1)! : ℂ) * Complex.Gamma (((n + 1 : ℕ) : ℂ) + ℓ + 1) *
              (2 : ℂ) ^ (2 * (n + 1)) * (-1 / 2 : ℂ) ^ k * (1 / 2 : ℂ)) *
              (((k : ℂ) + ℓ + 1) * Complex.Gamma ((k : ℂ) + ℓ + 1) *
                Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1))⁻¹ *
              (((k : ℂ) + 1) * ((k : ℂ) + 2 * ℓ + 1) *
                gammaChoose (2 * ((k + 1 : ℕ) : ℂ) + 2 * ℓ) ((k + 1 : ℕ) : ℂ)) := by
          simp only [div_eq_mul_inv]
          conv_lhs =>
            arg 1; arg 1; rw [hk_cast, show (k : ℂ) + 1 + 2 * ℓ = (k : ℂ) + 2 * ℓ + 1 by ring]
          ring
        rw [hrearr, hchoose_step]; simp only [div_eq_mul_inv, mul_inv_rev]
        calc _ = (((k : ℂ) + ℓ + 1) * ((k : ℂ) + ℓ + 1)⁻¹) *
                (((n + 1)! : ℂ) * Complex.Gamma (((n + 1 : ℕ) : ℂ) + ℓ + 1) *
                  (2 : ℂ) ^ (2 * (n + 1)) * (-1 / 2 : ℂ) ^ k *
                  (Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1))⁻¹ *
                  (Complex.Gamma ((k : ℂ) + ℓ + 1))⁻¹ * (2 * (k : ℂ) + 2 * ℓ + 1) *
                  gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ)) := by ring
          _ = (((2 * (n : ℂ) + 2 - (k : ℂ)) * (2 * (n : ℂ) + 2 - (k : ℂ))⁻¹) *
                (((n + 1)! : ℂ) * Complex.Gamma (((n + 1 : ℕ) : ℂ) + ℓ + 1) *
                  (2 : ℂ) ^ (2 * (n + 1)) * (-1 / 2 : ℂ) ^ k *
                  (Complex.Gamma (2 * ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) + 1))⁻¹ *
                  (Complex.Gamma ((k : ℂ) + ℓ + 1))⁻¹ * (2 * (k : ℂ) + 2 * ℓ + 1) *
                  gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ))) := by
              rw [mul_inv_cancel₀ hkℓ1_ne, mul_inv_cancel₀ hd_sub]
          _ = _ := by ring
    have hGk_eq : 4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1) * wzCompanion n k ℓ =
        -((k : ℂ) * ((k : ℂ) + 2 * ℓ)) * wzKernel (n + 1) k ℓ := by
      rw [wzCompanion_apply, ← mul_assoc (4 * ((n : ℂ) + 1) * ((n : ℂ) + ℓ + 1)),
        mul_div_cancel₀ _ h4_ne]
    apply mul_left_cancel₀ h4_ne
    linear_combination -hFn_eq - hGk1_eq + hGk_eq

/-- **Wilf–Zeilberger constant-sum evaluation (`\eqref{mainFnk}`)**: summing
`wzKernel_telescope` over `k` and inducting on `n` yields `∑_{k=0}^{2n} F(n, k) = 1` whenever
`2 * ℓ + 1 ∉ -ℕ`. -/
theorem wzKernel_sum_eq_one (n : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (2 * n + 1), wzKernel n k ℓ = 1 := by
  induction n with
  | zero =>
    simp only [mul_zero, zero_add, range_one, sum_singleton, wzKernel_apply, Nat.cast_zero,
      pow_zero, mul_one,
      gammaChoose_self (Complex.Gamma_ne_zero (add_one_ne_neg_nat hℓ)),
      gammaChoose_zero_right (Complex.Gamma_ne_zero (add_one_ne_neg_nat hℓ)),
      gammaChoose_zero_right (Complex.Gamma_ne_zero hℓ), div_one]
  | succ n ih =>
    have hpad : ∑ k ∈ range (2 * (n + 1) + 1), wzKernel n k ℓ =
        ∑ k ∈ range (2 * n + 1), wzKernel n k ℓ :=
      (sum_subset (range_mono (by omega)) fun k _ hk ↦
        wzKernel_eq_zero_of_gt (by rw [mem_range, not_lt] at hk; omega) ℓ).symm
    have hdiff : ∑ k ∈ range (2 * (n + 1) + 1), wzKernel (n + 1) k ℓ -
        ∑ k ∈ range (2 * (n + 1) + 1), wzKernel n k ℓ =
        wzCompanion n (2 * (n + 1) + 1) ℓ - wzCompanion n 0 ℓ := by
      rw [← sum_sub_distrib, sum_congr rfl (fun k _ ↦ wzKernel_telescope n k hℓ),
        sum_range_sub (fun k ↦ wzCompanion n k ℓ) (2 * (n + 1) + 1)]
    have hG0 : wzCompanion n 0 ℓ = 0 := by simp [wzCompanion_apply]
    have hGtop : wzCompanion n (2 * (n + 1) + 1) ℓ = 0 := by
      rw [wzCompanion_apply, wzKernel_eq_zero_of_gt (by omega), mul_zero]
    rw [hpad, ih, hGtop, hG0, sub_zero] at hdiff
    linear_combination hdiff

/-- **Wilf–Zeilberger proof of the nonvanishing case of Proposition 1 (`main.tex`, Remark 1)**:
multiplying `wzKernel_sum_eq_one` by `gammaChoose (2 * n + ℓ) n / 2 ^ (2 * n)` recovers the
even-index identity of Proposition 1. -/
theorem prop1_even_via_wz (n : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (2 * n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose (2 * (n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      gammaChoose (2 * (n : ℂ) + ℓ) (n : ℂ) / (2 : ℂ) ^ (2 * n) := by
  have h2pow : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) two_ne_zero
  have hchoose_ne : gammaChoose (2 * (n : ℂ) + ℓ) (n : ℂ) ≠ 0 := by
    refine gammaChoose_ne_zero ?_ ?_ ?_
    · intro m hm
      rw [show 2 * (n : ℂ) + ℓ + 1 = ((2 * n : ℕ) : ℂ) + ℓ + 1 by push_cast; ring] at hm
      exact nat_add_add_one_ne_neg_nat hℓ (2 * n) m hm
    · intro m hm
      have hre := congrArg Complex.re hm; norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    · intro m hm
      rw [show 2 * (n : ℂ) + ℓ - (n : ℂ) + 1 = (n : ℂ) + ℓ + 1 by ring] at hm
      exact nat_add_add_one_ne_neg_nat hℓ n m hm
  have h1 := congrArg
    (fun s : ℂ ↦ s * (gammaChoose (2 * (n : ℂ) + ℓ) (n : ℂ) / (2 : ℂ) ^ (2 * n)))
    (wzKernel_sum_eq_one n hℓ)
  rw [one_mul, sum_mul] at h1
  refine (sum_congr rfl fun k _ ↦ ?_).trans h1
  rw [wzKernel_apply]
  field_simp [h2pow, hchoose_ne]

/-- Concrete non-degenerate WZ check at `n = 1, ℓ = 1 / 4`: `∑_{k=0}^2 F(1, k) = 1` and
`F(2, 1) - F(1, 1) = G(1, 2) - G(1, 1)`. -/
theorem wzKernel_witness :
    (∑ k ∈ range 3, wzKernel 1 k (1 / 4)) = 1 ∧
      wzKernel 2 1 (1 / 4) - wzKernel 1 1 (1 / 4) =
        wzCompanion 1 2 (1 / 4) - wzCompanion 1 1 (1 / 4) := by
  have hℓ : ∀ m : ℕ, 2 * (1 / 4 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨wzKernel_sum_eq_one 1 hℓ, wzKernel_telescope 1 1 hℓ⟩

end Papers.arxiv_2205_05905
