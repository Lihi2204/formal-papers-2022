module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10010.DegPolyQ
public import Papers.arxiv_2205_10010.Hyperharmonic

/-!
# Formal Higher Derivatives and Theorem 2 (Section 2)

Formalization of the formal $k$-th derivative formulas (Equations `(19)`--`(28)`) and **Theorem 2**
over any commutative $\mathbb{Q}$-algebra from Section 2 of Taekyun Kim and Dae San Kim,
*Some identities on degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.coeff_iterate_derivative_degHyperHarmonicSeries`: Equation `(19)`
  coefficient extraction formula
  $[X^n]\, \frac{\mathrm{d}^k}{\mathrm{d}X^k}\left(\sum_{m=0}^\infty H_{m,\lambda}^{(r)} X^m\right)
  = k!\binom{n+k}{k} H_{n+k,\lambda}^{(r)}$.
- `Papers.arxiv_2205_10010.derivative_degHyperHarmonicSeries`: formal Equation `(20)` first
  derivative formula for $-\frac{\log_\lambda(1 - X)}{(1 - X)^r}$ (via `PowerSeries.compDegLog`).
- `Papers.arxiv_2205_10010.iterate_derivative_degHyperHarmonicSeries`: formal $k$-th derivative
  formula (Equations `(25)`--`(28)`) in terms of `degPolyQ`.
- `Papers.arxiv_2205_10010.choose_mul_degHyperHarmonic_add`: **Theorem 2** expressing
  $\binom{n+k}{k} H_{n+k,\lambda}^{(r)}$ in terms of `Harmonic.hyperharmonic r k` ($H_k^{(r)}$),
  $H_{n,\lambda}^{(k+r)}$, and $q_l(\lambda)$.

## Source correspondence

- `main.tex`, Section 2 (Equations `(19)`--`(28)` and Theorem 2).

## Formalization Notes

- Equation `(21)` (line 190 of `main.tex`) prints $(1 - r/\lambda)$ instead of $(1 - \lambda/r)$ in
  an intermediate step; the subsequent derivations (Equations `(22)`--`(28)`) and Theorem 2 use the
  correct factor $(1 - \lambda/r)$. See `README.md#formalization-notes`.
- Theorem 2 assumes $r \ge 1$ (positive integer convention $\mathbb{N} = \{1, 2, \dots\}$ in
  `main.tex`, line 181); this is recorded explicitly as `(hr : 1 ≤ r)`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset Polynomial PowerSeries
open scoped PowerSeries
open PaperLib

section FormalDerivative

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
private lemma coeff_derivative_rescale (a : A) (f : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (d⁄dX (PowerSeries.rescale a f)) =
      a * PowerSeries.coeff n (PowerSeries.rescale a (d⁄dX f)) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_derivative, pow_succ]
  ring

omit [Algebra ℚ A] in
private lemma derivative_rescale (a : A) (f : A⟦X⟧) :
    d⁄dX (PowerSeries.rescale a f) = PowerSeries.C a * PowerSeries.rescale a (d⁄dX f) := by
  ext n; rw [PowerSeries.coeff_C_mul, coeff_derivative_rescale]

omit [Algebra ℚ A] in
private lemma deriv_C_mul (a : A) (f : A⟦X⟧) :
    d⁄dX (PowerSeries.C a * f) = PowerSeries.C a * d⁄dX f := by
  rw [d⁄dX.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]

omit [Algebra ℚ A] in
private lemma derivative_invOneSubPow (r : ℕ) :
    d⁄dX ((invOneSubPow A r).val) = PowerSeries.C (r : A) * (invOneSubPow A (r + 1)).val := by
  have hmul : (1 - PowerSeries.X : A⟦X⟧) ^ r * (invOneSubPow A r).val = 1 :=
    (invOneSubPow_inv_eq_one_sub_pow A r).symm ▸ (invOneSubPow A r).inv_val
  have hd := congrArg (d⁄dX) hmul
  rw [d⁄dX.leibniz, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_X] at hd
  have hone : (d⁄dX (1 : A⟦X⟧)) = 0 := d⁄dX.map_one_eq_zero
  rw [hone, zero_sub] at hd
  simp only [smul_eq_mul] at hd
  have h1 : (1 - PowerSeries.X : A⟦X⟧) ^ r * d⁄dX ((invOneSubPow A r).val) =
      PowerSeries.C (r : A) *
        ((1 - PowerSeries.X : A⟦X⟧) ^ (r - 1) * (invOneSubPow A r).val) := by
    rcases r with _ | r
    · simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_tsub, zero_mul, mul_zero,
        add_zero] at hd ⊢
      exact hd
    · simp only [Nat.add_sub_cancel, Nat.cast_succ] at hd ⊢
      have h1' : -((r : A⟦X⟧) + 1) * (1 - PowerSeries.X) ^ r * (invOneSubPow A (r + 1)).val +
          (1 - PowerSeries.X) ^ (r + 1) * d⁄dX ((invOneSubPow A (r + 1)).val) = 0 := by
        linear_combination hd
      have h2 : (1 - PowerSeries.X) ^ (r + 1) * d⁄dX ((invOneSubPow A (r + 1)).val) =
          PowerSeries.C ((r : A) + 1) *
            ((1 - PowerSeries.X) ^ r * (invOneSubPow A (r + 1)).val) := by
        rw [map_add, map_one, show PowerSeries.C (r : A) = (r : A⟦X⟧) by simp]
        linear_combination h1'
      exact h2
  have hd2 := congrArg ((invOneSubPow A r).val * ·) h1
  have hinv_cancel : (invOneSubPow A r).val * (1 - PowerSeries.X : A⟦X⟧) ^ r = 1 :=
    (invOneSubPow_inv_eq_one_sub_pow A r).symm ▸ (invOneSubPow A r).val_inv
  rw [← mul_assoc, hinv_cancel, one_mul] at hd2
  rcases r with _ | r
  · simp only [Nat.cast_zero, map_zero, zero_add, zero_mul, mul_zero] at hd2 ⊢
    exact hd2
  · have hr_nat : ((r + 1 : ℕ) : A) = (r : A) + 1 := Nat.cast_succ r
    rw [hr_nat, hd2]
    have hinv1 : (invOneSubPow A (r + 1 + 1)).val =
        (invOneSubPow A (r + 1)).val *
          ((invOneSubPow A (r + 1)).val * (1 - PowerSeries.X) ^ r) := by
      have h_eq : (invOneSubPow A 1).val =
          (invOneSubPow A (r + 1)).val * (1 - PowerSeries.X) ^ r := by
        have h1' : (1 - PowerSeries.X : A⟦X⟧) *
            ((invOneSubPow A (r + 1)).val * (1 - PowerSeries.X) ^ r) = 1 := by
          calc
            (1 - PowerSeries.X) * ((invOneSubPow A (r + 1)).val * (1 - PowerSeries.X) ^ r)
                = ((1 - PowerSeries.X) ^ r * (1 - PowerSeries.X)) *
                    (invOneSubPow A (r + 1)).val := by ring
            _ = (1 - PowerSeries.X) ^ (r + 1) * (invOneSubPow A (r + 1)).val := by rw [← pow_succ]
            _ = 1 := (invOneSubPow_inv_eq_one_sub_pow A (r + 1)).symm ▸
                (invOneSubPow A (r + 1)).inv_val
        have h2 := congrArg ((invOneSubPow A 1).val * ·) h1'
        have hv : (invOneSubPow A 1).val * (1 - PowerSeries.X : A⟦X⟧) = 1 := by
          have := (invOneSubPow A 1).val_inv
          rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at this
          exact this
        rw [← mul_assoc, hv, one_mul, mul_one] at h2
        exact h2.symm
      rw [← h_eq, invOneSubPow_add, Units.val_mul]
    rw [hinv1, Nat.add_sub_cancel]
    push_cast; ring

/-- Coefficient formula for the $k$-th formal derivative of `degHyperHarmonicSeries`
(Equation `(19)` of `arXiv:2205.10010`):
$[X^n]\, \frac{\mathrm{d}^k}{\mathrm{d}X^k}\left(\sum_{m=0}^\infty H_{m,\lambda}^{(r)} X^m\right)
= k! \binom{n + k}{k} H_{n + k, \lambda}^{(r)}$. -/
theorem coeff_iterate_derivative_degHyperHarmonicSeries (lam : A) (r k n : ℕ) :
    PowerSeries.coeff n (d⁄dX^[k] (degHyperHarmonicSeries lam r)) =
      (k.factorial : A) * ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r := by
  rw [PowerSeries.coeff_iterate_derivative, coeff_degHyperHarmonicSeries]
  have hnat : (n + 1).ascFactorial k = k.factorial * (n + k).choose k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.ascFactorial_succ, ih]
      have h1 := Nat.add_one_mul_choose_eq (n + k) k
      have h2 : (n + k + 1) * (n + k).choose k = (n + (k + 1)).choose (k + 1) * (k + 1) := by
        simpa [Nat.add_assoc] using h1
      rw [Nat.factorial_succ]
      calc
        (n + 1 + k) * (k.factorial * (n + k).choose k)
            = k.factorial * ((n + k + 1) * (n + k).choose k) := by ring
        _ = k.factorial * ((n + (k + 1)).choose (k + 1) * (k + 1)) := by rw [h2]
        _ = (k + 1) * k.factorial * (n + (k + 1)).choose (k + 1) := by ring
  rw [hnat, Nat.cast_mul, mul_assoc]

/-- First formal derivative of `degHyperHarmonicSeries` (polynomial-cleared Equation `(20)`):
$\frac{\mathrm{d}}{\mathrm{d}X}\left(-\frac{\log_\lambda(1 - X)}{(1 - X)^r}\right) =
\frac{1}{(1 - X)^{r+1}} + (r - \lambda)\left(-\frac{\log_\lambda(1 - X)}{(1 - X)^{r+1}}\right)$. -/
theorem derivative_degHyperHarmonicSeries (lam : A) (r : ℕ) :
    d⁄dX (degHyperHarmonicSeries lam r) =
      (invOneSubPow A (r + 1)).val +
        PowerSeries.C ((r : A) - lam) * degHyperHarmonicSeries lam (r + 1) := by
  let L : A⟦X⟧ := -PowerSeries.rescale (-1 : A) (PowerSeries.compDegLog lam)
  have hG : ∀ m : ℕ, degHyperHarmonicSeries lam m = L * (invOneSubPow A m).val := fun m ↦
    (neg_compDegLog_neg_X_mul_invOneSubPow lam m).symm
  have hderiv_raw : (1 + PowerSeries.X : A⟦X⟧) * d⁄dX (PowerSeries.compDegLog lam) =
      1 + PowerSeries.C lam * PowerSeries.compDegLog lam := by
    rw [derivative_compDegLog_eq_oneAddPow, C_mul_compDegLog_eq_oneAddPow_sub_one, add_sub_cancel]
    have hmul : (1 + PowerSeries.X : A⟦X⟧) * oneAddPow (lam - 1) (PowerSeries.X : A⟦X⟧) =
        oneAddPow 1 (PowerSeries.X : A⟦X⟧) * oneAddPow (lam - 1) (PowerSeries.X : A⟦X⟧) := by
      rw [PowerSeries.oneAddPow_one PowerSeries.HasSubst.X']
    rw [hmul, ← PowerSeries.oneAddPow_add 1 (lam - 1) PowerSeries.HasSubst.X']
    congr 1; ring
  have hres := congrArg (PowerSeries.rescale (-1 : A)) hderiv_raw
  have hdL_mul : (1 - PowerSeries.X : A⟦X⟧) * d⁄dX L = 1 - PowerSeries.C lam * L := by
    have hdL : d⁄dX L = PowerSeries.rescale (-1 : A) (d⁄dX (PowerSeries.compDegLog lam)) := by
      dsimp [L]
      rw [map_neg, derivative_rescale]
      have hCneg : PowerSeries.C (-1 : A) = -(1 : A⟦X⟧) := by rw [map_neg, map_one]
      rw [hCneg, neg_mul, one_mul, neg_neg]
    rw [hdL]
    have h1 : (1 - PowerSeries.X : A⟦X⟧) =
        PowerSeries.rescale (-1 : A) (1 + PowerSeries.X : A⟦X⟧) := by
      rw [map_add, map_one, PowerSeries.rescale_X]
      have hCneg : PowerSeries.C (-1 : A) = -(1 : A⟦X⟧) := by rw [map_neg, map_one]
      rw [hCneg]; ring
    have h2 : 1 - PowerSeries.C lam * L =
        PowerSeries.rescale (-1 : A) (1 + PowerSeries.C lam * PowerSeries.compDegLog lam) := by
      dsimp [L]
      rw [map_add, map_one, map_mul]
      have hC : (PowerSeries.rescale (-1 : A)) (PowerSeries.C lam) = PowerSeries.C lam := by
        ext n; cases n <;> simp [PowerSeries.coeff_rescale]
      rw [hC]; ring
    rw [h1, h2]
    simpa only [map_mul] using hres
  have hdL : d⁄dX L = (1 - PowerSeries.C lam * L) * (invOneSubPow A 1).val := by
    have hinv : (invOneSubPow A 1).val * (1 - PowerSeries.X : A⟦X⟧) = 1 := by
      have hv := (invOneSubPow A 1).val_inv
      rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at hv
    calc
      d⁄dX L = ((invOneSubPow A 1).val * (1 - PowerSeries.X)) * d⁄dX L := by rw [hinv, one_mul]
      _ = (invOneSubPow A 1).val * ((1 - PowerSeries.X) * d⁄dX L) := by ring
      _ = (invOneSubPow A 1).val * (1 - PowerSeries.C lam * L) := by rw [hdL_mul]
      _ = (1 - PowerSeries.C lam * L) * (invOneSubPow A 1).val := by ring
  rw [hG r, hG (r + 1), d⁄dX.leibniz, hdL, derivative_invOneSubPow]
  have hinv_add : (invOneSubPow A 1).val * (invOneSubPow A r).val =
      (invOneSubPow A (r + 1)).val := by
    rw [add_comm r 1, invOneSubPow_add, Units.val_mul]
  simp only [smul_eq_mul]
  calc
    L * (PowerSeries.C (r : A) * (invOneSubPow A (r + 1)).val) +
        (invOneSubPow A r).val * ((1 - PowerSeries.C lam * L) * (invOneSubPow A 1).val)
        = (1 - PowerSeries.C lam * L) * ((invOneSubPow A 1).val * (invOneSubPow A r).val) +
            L * (PowerSeries.C (r : A) * (invOneSubPow A (r + 1)).val) := by ring
    _ = (1 - PowerSeries.C lam * L) * (invOneSubPow A (r + 1)).val +
          PowerSeries.C (r : A) * (L * (invOneSubPow A (r + 1)).val) := by rw [hinv_add]; ring
    _ = (invOneSubPow A (r + 1)).val +
          (PowerSeries.C (r : A) - PowerSeries.C lam) * (L * (invOneSubPow A (r + 1)).val) := by
          ring
    _ = (invOneSubPow A (r + 1)).val +
          PowerSeries.C ((r : A) - lam) * (L * (invOneSubPow A (r + 1)).val) := by
          rw [map_sub]

private lemma iterate_deriv_coeff_U (lam : A) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    let Hdiff : ℚ := harmonic (r + k - 1) - harmonic (r - 1)
    let Ssum : A := ∑ l ∈ Finset.Icc 2 k,
      algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) * Polynomial.aeval lam (degPolyQ r (l - 1))
    let qk : A := Polynomial.aeval lam (degPolyQ r k)
    (algebraMap ℚ A Hdiff + lam * Ssum) * ((r + k : ℕ) : A) + (1 + lam * qk) =
      ((r + k : ℕ) : A) * (algebraMap ℚ A (harmonic (r + (k + 1) - 1) - harmonic (r - 1)) +
        lam * ∑ l ∈ Finset.Icc 2 (k + 1),
          algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
            Polynomial.aeval lam (degPolyQ r (l - 1))) := by
  intro Hdiff Ssum qk
  have hrk_ne : ((r + k : ℕ) : ℚ) ≠ 0 := by positivity
  have hhar_succ : harmonic (r + (k + 1) - 1) - harmonic (r - 1) =
      Hdiff + (((r + k : ℕ) : ℚ))⁻¹ := by
    have heq : r + (k + 1) - 1 = (r + k - 1) + 1 := by omega
    rw [heq, harmonic_succ, show (r + k - 1) + 1 = r + k by omega]
    dsimp [Hdiff]; ring
  have hsum_succ :
      (∑ l ∈ Finset.Icc 2 (k + 1),
        algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
          Polynomial.aeval lam (degPolyQ r (l - 1))) =
        Ssum + if k = 0 then 0 else
          algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) * qk := by
    rcases k with _ | m
    · simp [Ssum]
    · have hle : 2 ≤ m + 1 + 1 := by omega
      rw [Finset.sum_Icc_succ_top hle]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rfl
  rw [hhar_succ, hsum_succ, map_add, show ((r + k : ℕ) : A) = algebraMap ℚ A ((r + k : ℕ) : ℚ)
    by simp]
  have h1 : algebraMap ℚ A ((r + k : ℕ) : ℚ) * algebraMap ℚ A (((r + k : ℕ) : ℚ))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hrk_ne, map_one]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, add_zero] at qk Ssum h1 ⊢
    have hS0 : Ssum = 0 := by simp [Ssum]
    have hq0 : qk = 0 := by simp [qk, degPolyQ_zero]
    simp only [hS0, hq0, mul_zero, add_zero]
    rw [mul_add, h1]; ring
  · simp only [hk, ↓reduceIte]
    have h2 : algebraMap ℚ A ((r + k : ℕ) : ℚ) *
        algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) = 1 := by
      rw [one_div]; exact h1
    calc
      (algebraMap ℚ A Hdiff + lam * Ssum) * algebraMap ℚ A ((r + k : ℕ) : ℚ) +
          (1 + lam * qk)
          = algebraMap ℚ A ((r + k : ℕ) : ℚ) * (algebraMap ℚ A Hdiff + lam * Ssum) +
              (1 + lam * (1 * qk)) := by ring
      _ = algebraMap ℚ A ((r + k : ℕ) : ℚ) * (algebraMap ℚ A Hdiff + lam * Ssum) +
            (algebraMap ℚ A ((r + k : ℕ) : ℚ) * algebraMap ℚ A (((r + k : ℕ) : ℚ))⁻¹ +
              lam * (algebraMap ℚ A ((r + k : ℕ) : ℚ) *
                algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) * qk)) := by rw [h1, h2]
      _ = algebraMap ℚ A ((r + k : ℕ) : ℚ) *
            (algebraMap ℚ A Hdiff + algebraMap ℚ A (((r + k : ℕ) : ℚ))⁻¹ +
              lam * (Ssum + algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) * qk)) := by ring

private lemma iterate_deriv_coeff_G (lam : A) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (1 + lam * Polynomial.aeval lam (degPolyQ r k)) * (((r + k : ℕ) : A) - lam) =
      ((r + k : ℕ) : A) * (1 + lam * Polynomial.aeval lam (degPolyQ r (k + 1))) := by
  have hq_succ : 1 + lam * Polynomial.aeval lam (degPolyQ r (k + 1)) =
      (1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
        (1 - algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) * lam) := by
    have h := congrArg (Polynomial.aeval lam) (degPolyQ_succ r k)
    simp only [map_sub, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X] at h
    rw [h]; ring
  rw [hq_succ]
  have hrk_ne : ((r + k : ℕ) : ℚ) ≠ 0 := by positivity
  have h1 : ((r + k : ℕ) : A) * algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) = 1 := by
    rw [show ((r + k : ℕ) : A) = algebraMap ℚ A ((r + k : ℕ) : ℚ) by simp, ← map_mul,
      mul_one_div_cancel hrk_ne, map_one]
  calc
    (1 + lam * Polynomial.aeval lam (degPolyQ r k)) * (((r + k : ℕ) : A) - lam)
        = (1 + lam * Polynomial.aeval lam (degPolyQ r k)) * (((r + k : ℕ) : A) -
            ((r + k : ℕ) : A) * algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) * lam) := by
          rw [h1, one_mul]
    _ = ((r + k : ℕ) : A) *
          ((1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
            (1 - algebraMap ℚ A (1 / ((r + k : ℕ) : ℚ)) * lam)) := by ring

/-- Formal $k$-th derivative of `degHyperHarmonicSeries` in terms of `degPolyQ`
(Equations `(25)`--`(28)` of `arXiv:2205.10010`): for $r \ge 1$ and $k \in \mathbb{N}$,
$$\frac{\mathrm{d}^k}{\mathrm{d}X^k}\left(-\frac{\log_\lambda(1 - X)}{(1 - X)^r}\right)
= \frac{(r + k - 1)!}{(r - 1)!}\left(\left(H_{r+k-1} - H_{r-1} + \lambda\sum_{l=2}^k
\frac{q_{l-1}(\lambda)}{r + l - 1}\right)\frac{1}{(1-X)^{r+k}} +
(1 + \lambda q_k(\lambda))\left(-\frac{\log_\lambda(1-X)}{(1-X)^{r+k}}\right)\right).$$ -/
theorem iterate_derivative_degHyperHarmonicSeries (lam : A) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    d⁄dX^[k] (degHyperHarmonicSeries lam r) =
      PowerSeries.C (algebraMap ℚ A (((r + k - 1).factorial : ℚ) / ((r - 1).factorial : ℚ))) *
        (PowerSeries.C (algebraMap ℚ A (harmonic (r + k - 1) - harmonic (r - 1)) +
            lam * ∑ l ∈ Finset.Icc 2 k,
              algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                Polynomial.aeval lam (degPolyQ r (l - 1))) *
          (invOneSubPow A (r + k)).val +
        PowerSeries.C (1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
          degHyperHarmonicSeries lam (r + k)) := by
  induction k with
  | zero =>
    have hr0 : ((r - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have heq : (Finset.Icc 2 0 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp only [Function.iterate_zero, id_eq, add_zero, div_self hr0, map_one, sub_self, heq,
      Finset.sum_empty, mul_zero, map_zero, degPolyQ_zero, one_mul, zero_mul, zero_add]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, deriv_C_mul, map_add, deriv_C_mul, deriv_C_mul,
      derivative_invOneSubPow, derivative_degHyperHarmonicSeries]
    set fac : ℚ := ((r + k - 1).factorial : ℚ) / ((r - 1).factorial : ℚ)
    set Hdiff : ℚ := harmonic (r + k - 1) - harmonic (r - 1)
    set Ssum : A := ∑ l ∈ Finset.Icc 2 k,
      algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) * Polynomial.aeval lam (degPolyQ r (l - 1))
    set qk : A := Polynomial.aeval lam (degPolyQ r k)
    have hfac_succ : (((r + (k + 1) - 1).factorial : ℚ) / ((r - 1).factorial : ℚ)) =
        fac * ((r + k : ℕ) : ℚ) := by
      have heq : r + (k + 1) - 1 = (r + k - 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, show (r + k - 1) + 1 = r + k by omega]
      dsimp [fac]; push_cast; ring
    have hcoeff_U := iterate_deriv_coeff_U lam hr k
    have hcoeff_G := iterate_deriv_coeff_G lam hr k
    rw [hfac_succ, map_mul, show r + (k + 1) = r + k + 1 by omega]
    have hG_step :
        PowerSeries.C (algebraMap ℚ A Hdiff + lam * Ssum) *
            (PowerSeries.C ((r + k : ℕ) : A) * (invOneSubPow A (r + k + 1)).val) +
          PowerSeries.C (1 + lam * qk) *
            ((invOneSubPow A (r + k + 1)).val +
              PowerSeries.C (((r + k : ℕ) : A) - lam) *
                degHyperHarmonicSeries lam (r + k + 1)) =
          PowerSeries.C ((r + k : ℕ) : A) *
            (PowerSeries.C (algebraMap ℚ A (harmonic (r + (k + 1) - 1) - harmonic (r - 1)) +
                lam * ∑ l ∈ Finset.Icc 2 (k + 1),
                  algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                    Polynomial.aeval lam (degPolyQ r (l - 1))) *
              (invOneSubPow A (r + k + 1)).val +
            PowerSeries.C (1 + lam * Polynomial.aeval lam (degPolyQ r (k + 1))) *
              degHyperHarmonicSeries lam (r + k + 1)) := by
      have h1 :
          PowerSeries.C (algebraMap ℚ A Hdiff + lam * Ssum) *
              (PowerSeries.C ((r + k : ℕ) : A) * (invOneSubPow A (r + k + 1)).val) +
            PowerSeries.C (1 + lam * qk) *
              ((invOneSubPow A (r + k + 1)).val +
                PowerSeries.C (((r + k : ℕ) : A) - lam) *
                  degHyperHarmonicSeries lam (r + k + 1)) =
            PowerSeries.C ((algebraMap ℚ A Hdiff + lam * Ssum) * ((r + k : ℕ) : A) +
                (1 + lam * qk)) *
              (invOneSubPow A (r + k + 1)).val +
            PowerSeries.C ((1 + lam * qk) * (((r + k : ℕ) : A) - lam)) *
              degHyperHarmonicSeries lam (r + k + 1) := by
        simp only [map_add, map_mul, map_sub]; ring
      rw [h1, hcoeff_U, hcoeff_G]
      simp only [map_mul]; ring
    have hmul_c := congrArg (PowerSeries.C (algebraMap ℚ A fac) * ·) hG_step
    rw [show r + (k + 1) - 1 = r + k + 1 - 1 by omega] at hmul_c
    rw [map_mul PowerSeries.C,
      show algebraMap ℚ A ((r + k : ℕ) : ℚ) = ((r + k : ℕ) : A) by simp, mul_assoc]
    exact hmul_c

/-- **Theorem 2** of `arXiv:2205.10010`: for $r \ge 1$ and $k, n \in \mathbb{N}$ over any
commutative $\mathbb{Q}$-algebra $A$,
$$\binom{n + k}{k} H_{n + k, \lambda}^{(r)} = \binom{n + r + k - 1}{n} H_k^{(r)} +
\binom{r + k - 1}{k} H_{n,\lambda}^{(k + r)} + \lambda \left\{
\binom{n + r + k - 1}{n}\binom{r + k - 1}{k}\sum_{l=2}^k \frac{q_{l-1}(\lambda)}{r + l - 1}
+ \binom{r + k - 1}{k} q_k(\lambda) H_{n,\lambda}^{(k + r)} \right\}.$$ -/
theorem choose_mul_degHyperHarmonic_add (lam : A) {r : ℕ} (hr : 1 ≤ r) (k n : ℕ) :
    ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r =
      ((n + r + k - 1).choose n : A) * algebraMap ℚ A (Harmonic.hyperharmonic r k) +
        ((r + k - 1).choose k : A) * degHyperHarmonic lam n (k + r) +
        lam * (((n + r + k - 1).choose n : A) * ((r + k - 1).choose k : A) *
            ∑ l ∈ Finset.Icc 2 k,
              algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                Polynomial.aeval lam (degPolyQ r (l - 1)) +
          ((r + k - 1).choose k : A) * Polynomial.aeval lam (degPolyQ r k) *
            degHyperHarmonic lam n (k + r)) := by
  have hser := congrArg (PowerSeries.coeff n) (iterate_derivative_degHyperHarmonicSeries lam hr k)
  rw [coeff_iterate_derivative_degHyperHarmonicSeries, PowerSeries.coeff_C_mul, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_degHyperHarmonicSeries] at hser
  have hinv_coeff : PowerSeries.coeff n ((invOneSubPow A (r + k)).val) =
      ((n + r + k - 1).choose n : A) := by
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos A (r + k) (by omega), PowerSeries.coeff_mk]
    have heq : (r + k - 1 + n).choose (r + k - 1) = (n + r + k - 1).choose n := by
      rw [show r + k - 1 + n = n + r + k - 1 by omega,
        ← Nat.choose_symm (by omega : n ≤ n + r + k - 1),
        show n + r + k - 1 - n = r + k - 1 by omega]
    rw [heq]
  rw [hinv_coeff] at hser
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul := congrArg (algebraMap ℚ A (1 / (k.factorial : ℚ)) * ·) hser
  have hleft :
      algebraMap ℚ A (1 / (k.factorial : ℚ)) *
          ((k.factorial : A) * ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r) =
        ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r := by
    rw [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ A) k.factorial, ← map_mul,
      one_div_mul_cancel hkf, map_one, one_mul]
  have hchoose_rat :
      algebraMap ℚ A (1 / (k.factorial : ℚ)) *
          algebraMap ℚ A (((r + k - 1).factorial : ℚ) / ((r - 1).factorial : ℚ)) =
        ((r + k - 1).choose k : A) := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ A) ((r + k - 1).choose k)]
    congr 1
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ r + k - 1)
    rw [show r + k - 1 - k = r - 1 by omega] at hnat
    have hnat_q : ((r + k - 1).choose k : ℚ) * (k.factorial : ℚ) * ((r - 1).factorial : ℚ) =
        ((r + k - 1).factorial : ℚ) := by
      exact_mod_cast hnat
    have hr1 : ((r - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linarith [hnat_q]
  have hright :
      algebraMap ℚ A (1 / (k.factorial : ℚ)) *
          (algebraMap ℚ A (((r + k - 1).factorial : ℚ) / ((r - 1).factorial : ℚ)) *
            ((algebraMap ℚ A (harmonic (r + k - 1) - harmonic (r - 1)) +
                lam * ∑ l ∈ Finset.Icc 2 k,
                  algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                    Polynomial.aeval lam (degPolyQ r (l - 1))) *
              ((n + r + k - 1).choose n : A) +
            (1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
              degHyperHarmonic lam n (r + k))) =
        ((n + r + k - 1).choose n : A) * algebraMap ℚ A (Harmonic.hyperharmonic r k) +
          ((r + k - 1).choose k : A) * degHyperHarmonic lam n (k + r) +
          lam * (((n + r + k - 1).choose n : A) * ((r + k - 1).choose k : A) *
              ∑ l ∈ Finset.Icc 2 k,
                algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                  Polynomial.aeval lam (degPolyQ r (l - 1)) +
            ((r + k - 1).choose k : A) * Polynomial.aeval lam (degPolyQ r k) *
              degHyperHarmonic lam n (k + r)) := by
    rw [← mul_assoc, hchoose_rat]
    have hhyp : ((r + k - 1).choose k : A) *
        algebraMap ℚ A (harmonic (r + k - 1) - harmonic (r - 1)) =
        algebraMap ℚ A (Harmonic.hyperharmonic r k) := by
      rw [Harmonic.hyperharmonic_eq_choose_mul_sub_harmonic hr k,
        show k + r - 1 = r + k - 1 by omega,
        ← Nat.choose_symm (by omega : r - 1 ≤ r + k - 1),
        show r + k - 1 - (r - 1) = k by omega,
        ← map_natCast (algebraMap ℚ A), ← map_mul]
    have hkr : degHyperHarmonic lam n (r + k) = degHyperHarmonic lam n (k + r) := by
      rw [add_comm r k]
    rw [hkr]
    calc
      ((r + k - 1).choose k : A) *
          ((algebraMap ℚ A (harmonic (r + k - 1) - harmonic (r - 1)) +
              lam * ∑ l ∈ Finset.Icc 2 k,
                algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                  Polynomial.aeval lam (degPolyQ r (l - 1))) *
            ((n + r + k - 1).choose n : A) +
          (1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
            degHyperHarmonic lam n (k + r))
          = ((n + r + k - 1).choose n : A) *
              (((r + k - 1).choose k : A) *
                algebraMap ℚ A (harmonic (r + k - 1) - harmonic (r - 1))) +
              ((r + k - 1).choose k : A) * degHyperHarmonic lam n (k + r) +
              lam * (((n + r + k - 1).choose n : A) * ((r + k - 1).choose k : A) *
                  ∑ l ∈ Finset.Icc 2 k,
                    algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                      Polynomial.aeval lam (degPolyQ r (l - 1)) +
                ((r + k - 1).choose k : A) * Polynomial.aeval lam (degPolyQ r k) *
                  degHyperHarmonic lam n (k + r)) := by ring
      _ = _ := by rw [hhyp]
  rw [hleft, hright] at hmul
  exact hmul

end FormalDerivative

end Papers.arxiv_2205_10010
