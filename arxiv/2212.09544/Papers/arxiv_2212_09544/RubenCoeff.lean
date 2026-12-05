module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09544.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.Analytic.Binomial

/-!
# Ruben (1962) Coefficient Recurrence and Generating Function

Formalizes absolute summability and the generating-function identity for Ruben's recursive
coefficients `c_k` (`appendices.tex` §B) from Gardini, Greco, and Trivisano (`arXiv:2212.09544v1`)
under standard Lean axioms.

## Main results

* `summable_norm_rubenCoeff`, `hasSum_rubenCoeff_mul_pow`: absolute summability and
  power-series generating function of Ruben's recursive coefficients `c_k`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Real Set Filter

/-! ### Ruben (1962) recursive coefficients (`appendices.tex` §B) -/

section RubenCoeff

private def rubenFactorSeries (d : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ Ring.multichoose (1 / 2 : ℝ) n * d ^ n

private lemma coeff_rubenFactorSeries (d : ℝ) (n : ℕ) :
    PowerSeries.coeff n (rubenFactorSeries d) = Ring.multichoose (1 / 2 : ℝ) n * d ^ n :=
  PowerSeries.coeff_mk n _

private lemma summable_norm_coeff_rubenFactorSeries {d : ℝ} (hd : |d| < 1) :
    Summable fun n ↦ ‖PowerSeries.coeff n (rubenFactorSeries d)‖ := by
  simp_rw [coeff_rubenFactorSeries]
  have hs := (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by simpa using hd)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hs; exact hs.norm

private lemma hasSum_coeff_rubenFactorSeries_mul {d z : ℝ} (hd : |d| < 1) (hz : |z| ≤ 1) :
    HasSum (fun n ↦ PowerSeries.coeff n (rubenFactorSeries d) * z ^ n)
      ((1 - d * z) ^ (-1 / 2 : ℝ)) := by
  have hdz : |d * z| < 1 := by
    rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (abs_nonneg d)) (by simpa)
  have h1dz : 0 < 1 - d * z := by linarith [(abs_lt.mp hdz).2]
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hdz
  rw [show 1 / (1 - d * z) ^ (1 / 2 : ℝ) = (1 - d * z) ^ (-1 / 2 : ℝ) by
    rw [one_div, ← Real.rpow_neg h1dz.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]] at h
  exact h.congr_fun fun n ↦ by rw [coeff_rubenFactorSeries, mul_pow, mul_assoc]

private lemma multichoose_half_succ (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (n + 1) =
      Ring.multichoose (1 / 2 : ℝ) n * (1 / 2 + n) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) (n + 1)
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [nsmul_eq_mul, _root_.ascPochhammer_succ_right, Polynomial.smeval_mul,
    ← h0, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  simp only [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_zero, pow_one, nsmul_one] at h
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc ((n : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (n + 1)
      = ((n.factorial : ℝ))⁻¹ * (((n : ℝ) + 1) * (n.factorial : ℝ) *
          Ring.multichoose (1 / 2 : ℝ) (n + 1)) := by field_simp
    _ = ((n.factorial : ℝ))⁻¹ * ((n.factorial : ℝ) * Ring.multichoose (1 / 2 : ℝ) n *
          (1 / 2 + (n : ℝ))) := by rw [h]
    _ = Ring.multichoose (1 / 2 : ℝ) n * (1 / 2 + n) := by field_simp

private lemma two_mul_X_mul_deriv_rubenFactorSeries (d : ℝ) :
    (2 : ℝ) • (PowerSeries.X * PowerSeries.derivative (rubenFactorSeries d)) =
      rubenFactorSeries d * PowerSeries.mk (fun k ↦ if k = 0 then 0 else d ^ k) := by
  have hode : (2 : ℝ) • ((1 - PowerSeries.C d * PowerSeries.X) *
      PowerSeries.derivative (rubenFactorSeries d)) =
      PowerSeries.C d * rubenFactorSeries d := by
    ext n
    simp only [PowerSeries.coeff_smul, smul_eq_mul, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
    rcases n with _ | m
    · simp [coeff_rubenFactorSeries]
    · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, coeff_rubenFactorSeries, coeff_rubenFactorSeries]
      push_cast
      have h1 := multichoose_half_succ (m + 1)
      have h2 := multichoose_half_succ m
      push_cast at h1 h2
      calc 2 * (Ring.multichoose (1 / 2 : ℝ) (m + 2) * d ^ (m + 2) * ((m : ℝ) + 1 + 1) -
            d * (Ring.multichoose (1 / 2 : ℝ) (m + 1) * d ^ (m + 1) * ((m : ℝ) + 1)))
          = 2 * (((m : ℝ) + 1 + 1) * Ring.multichoose (1 / 2 : ℝ) (m + 2)) * d ^ (m + 2) -
              2 * (((m : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (m + 1)) * d ^ (m + 2) := by ring
        _ = 2 * (Ring.multichoose (1 / 2 : ℝ) (m + 1) * (1 / 2 + ((m : ℝ) + 1))) * d ^ (m + 2) -
              2 * (Ring.multichoose (1 / 2 : ℝ) m * (1 / 2 + (m : ℝ))) * d ^ (m + 2) := by
            rw [h1, h2]
        _ = d * (Ring.multichoose (1 / 2 : ℝ) (m + 1) * d ^ (m + 1)) := by
            rw [← h2]; ring
  let geom : PowerSeries ℝ := PowerSeries.mk fun k ↦ d ^ k
  have hgeom : (1 - PowerSeries.C d * PowerSeries.X) * geom = 1 := by
    ext n
    simp only [sub_mul, one_mul, map_sub, geom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | m
    · simp
    · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      simp [pow_succ']
  have hstep : (2 : ℝ) • PowerSeries.derivative (rubenFactorSeries d) =
      rubenFactorSeries d * (PowerSeries.C d * geom) := by
    calc (2 : ℝ) • PowerSeries.derivative (rubenFactorSeries d)
        = (1 - PowerSeries.C d * PowerSeries.X) *
            ((2 : ℝ) • PowerSeries.derivative (rubenFactorSeries d)) * geom := by
          rw [mul_right_comm, hgeom, one_mul]
      _ = ((2 : ℝ) • ((1 - PowerSeries.C d * PowerSeries.X) *
            PowerSeries.derivative (rubenFactorSeries d))) * geom := by
          rw [mul_smul_comm]
      _ = rubenFactorSeries d * (PowerSeries.C d * geom) := by rw [hode]; ring
  have hXgeom : PowerSeries.X * (PowerSeries.C d * geom) =
      PowerSeries.mk (fun k ↦ if k = 0 then 0 else d ^ k) := by
    ext n; rcases n with _ | m
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]; simp [pow_succ']
  rw [← mul_smul_comm, hstep, ← mul_assoc, mul_comm PowerSeries.X, mul_assoc, hXgeom]

private lemma finsetProd_rubenFactorSeries_props {r : ℕ} (d : Fin r → ℝ)
    (hd : ∀ i, |d i| < 1) (s : Finset (Fin r)) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (∏ i ∈ s, rubenFactorSeries (d i))‖) ∧
      (∀ z : ℝ, |z| ≤ 1 →
        HasSum (fun n ↦ PowerSeries.coeff n (∏ i ∈ s, rubenFactorSeries (d i)) * z ^ n)
          (∏ i ∈ s, (1 - d i * z) ^ (-1 / 2 : ℝ))) ∧
      (2 : ℝ) • (PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, rubenFactorSeries (d i))) =
        (∏ i ∈ s, rubenFactorSeries (d i)) *
          PowerSeries.mk (fun k ↦ if k = 0 then 0 else ∑ i ∈ s, d i ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.prod_empty, PowerSeries.coeff_one]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
    · intro z _; simp only [Finset.prod_empty, PowerSeries.coeff_one]
      have h0 : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) * z ^ n)
          ((if (0 : ℕ) = 0 then (1 : ℝ) else 0) * z ^ 0) :=
        hasSum_single 0 fun n hn ↦ by simp [hn]
      simpa using h0
    · simp only [Finset.prod_empty, Finset.sum_empty, ite_self, one_mul]; ext k; simp
  | @insert a s ha ih =>
    rcases ih with ⟨hsumm, hhas, hode⟩
    rw [Finset.prod_insert ha]
    have ha_summ := summable_norm_coeff_rubenFactorSeries (hd a)
    refine ⟨?_, ?_, ?_⟩
    · refine (summable_norm_sum_mul_range_of_summable_norm ha_summ hsumm).congr fun n ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (rubenFactorSeries (d a)) *
          PowerSeries.coeff j (∏ i ∈ s, rubenFactorSeries (d i))) n]
    · intro z hz
      have hmul_b : ∀ (f : ℕ → ℝ), Summable (fun n ↦ ‖f n‖) →
          Summable fun n ↦ ‖f n * z ^ n‖ := fun f hf ↦
        hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg z) (by simpa using hz))
      have hcauchy : HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (rubenFactorSeries (d a)) * z ^ k) *
            (PowerSeries.coeff (n - k) (∏ i ∈ s, rubenFactorSeries (d i)) * z ^ (n - k)))
          ((1 - d a * z) ^ (-1 / 2 : ℝ) * ∏ i ∈ s, (1 - d i * z) ^ (-1 / 2 : ℝ)) := by
        simpa only [(hasSum_coeff_rubenFactorSeries_mul (hd a) hz).tsum_eq,
          (hhas z hz).tsum_eq] using
          hasSum_sum_range_mul_of_summable_norm (hmul_b _ ha_summ) (hmul_b _ hsumm)
      have hfun_eq : (fun n ↦ ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (rubenFactorSeries (d a)) * z ^ k) *
            (PowerSeries.coeff (n - k) (∏ i ∈ s, rubenFactorSeries (d i)) * z ^ (n - k))) =
          fun n ↦ PowerSeries.coeff n
            (rubenFactorSeries (d a) * ∏ x ∈ s, rubenFactorSeries (d x)) * z ^ n := by
        funext n
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (rubenFactorSeries (d a)) *
            PowerSeries.coeff j (∏ i ∈ s, rubenFactorSeries (d i))) n, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc PowerSeries.coeff k (rubenFactorSeries (d a)) * z ^ k *
                (PowerSeries.coeff (n - k) (∏ i ∈ s, rubenFactorSeries (d i)) * z ^ (n - k))
            = PowerSeries.coeff k (rubenFactorSeries (d a)) *
                PowerSeries.coeff (n - k) (∏ i ∈ s, rubenFactorSeries (d i)) *
                (z ^ k * z ^ (n - k)) := by ring
          _ = PowerSeries.coeff k (rubenFactorSeries (d a)) *
                PowerSeries.coeff (n - k) (∏ i ∈ s, rubenFactorSeries (d i)) * z ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
      rw [Finset.prod_insert ha]
      exact hfun_eq ▸ hcauchy
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, smul_add]
      have hleft : (2 : ℝ) • (PowerSeries.X *
          (rubenFactorSeries (d a) * PowerSeries.derivative (∏ i ∈ s, rubenFactorSeries (d i)))) =
          (rubenFactorSeries (d a) * ∏ i ∈ s, rubenFactorSeries (d i)) *
            PowerSeries.mk (fun k ↦ if k = 0 then 0 else ∑ i ∈ s, d i ^ k) := by
        rw [← mul_assoc, mul_comm PowerSeries.X, mul_assoc, ← mul_smul_comm, hode]; ring
      have hright : (2 : ℝ) • (PowerSeries.X *
          ((∏ i ∈ s, rubenFactorSeries (d i)) *
            PowerSeries.derivative (rubenFactorSeries (d a)))) =
          (rubenFactorSeries (d a) * ∏ i ∈ s, rubenFactorSeries (d i)) *
            PowerSeries.mk (fun k ↦ if k = 0 then 0 else d a ^ k) := by
        calc (2 : ℝ) • (PowerSeries.X *
              ((∏ i ∈ s, rubenFactorSeries (d i)) *
                PowerSeries.derivative (rubenFactorSeries (d a))))
            = (2 : ℝ) • ((∏ i ∈ s, rubenFactorSeries (d i)) *
                (PowerSeries.X * PowerSeries.derivative (rubenFactorSeries (d a)))) := by
              congr 1; ring
          _ = (∏ i ∈ s, rubenFactorSeries (d i)) *
                ((2 : ℝ) • (PowerSeries.X * PowerSeries.derivative (rubenFactorSeries (d a)))) := by
              rw [← mul_smul_comm]
          _ = (rubenFactorSeries (d a) * ∏ i ∈ s, rubenFactorSeries (d i)) *
                PowerSeries.mk (fun k ↦ if k = 0 then 0 else d a ^ k) := by
              rw [two_mul_X_mul_deriv_rubenFactorSeries]; ring
      rw [hleft, hright, ← mul_add]; congr 1; ext k
      simp [Finset.sum_insert ha]; split_ifs <;> ring

private lemma coeff_finsetProd_rubenFactorSeries_eq_rubenCoeff {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ)
    (hconv : ∀ i, |1 - ρ / lam i| < 1) (n : ℕ) :
    (∏ i : Fin r, √(ρ / lam i)) *
        PowerSeries.coeff n (∏ i : Fin r, rubenFactorSeries (1 - ρ / lam i)) =
      rubenCoeff lam ρ n := by
  let P : PowerSeries ℝ := ∏ i : Fin r, rubenFactorSeries (1 - ρ / lam i)
  have hode :=
    (finsetProd_rubenFactorSeries_props (fun i ↦ 1 - ρ / lam i) hconv Finset.univ).2.2
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · rw [rubenCoeff_zero]
      have h0 : PowerSeries.coeff 0 P = 1 := by
        simp [P, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
        simp [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rubenFactorSeries]
      rw [h0, mul_one]
    · rw [rubenCoeff_succ]
      have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hode
      simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_mul, PowerSeries.coeff_mk] at hcoeff
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i PowerSeries.X *
          (PowerSeries.coeff (j + 1) P * ((j : ℝ) + 1))) (m + 1),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i P *
            (if j = 0 then (0 : ℝ) else ∑ k : Fin r, (1 - ρ / lam k) ^ j)) (m + 1)] at hcoeff
      conv_rhs at hcoeff => rw [Finset.sum_range_succ]; simp
      have hlhs : ∑ k ∈ Finset.range (m + 1).succ,
          PowerSeries.coeff k PowerSeries.X *
            (PowerSeries.coeff (m + 1 - k + 1) P * (((m + 1 - k : ℕ) : ℝ) + 1)) =
          PowerSeries.coeff (m + 1) P * ((m : ℝ) + 1) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hk; simp [PowerSeries.coeff_X, hk]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
      rw [hlhs] at hcoeff
      have hsum : ∑ l : Fin (m + 1), rubenG lam ρ (m + 1 - l.1) * rubenCoeff lam ρ l.1 =
          (∏ i : Fin r, √(ρ / lam i)) *
            (2 * (PowerSeries.coeff (m + 1) P * ((m : ℝ) + 1))) := by
        rw [hcoeff, Finset.mul_sum, Finset.sum_range]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.sub_ne_zero_of_lt l.2)),
          ← ih l.1 l.2, rubenG_def]; ring
      change (∏ i : Fin r, √(ρ / lam i)) * PowerSeries.coeff (m + 1) P = _
      rw [hsum]
      have hm1 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
      field_simp

/-- Absolute summability of Ruben's series coefficients `∑' k, ‖c_k‖ < ∞` when
`|1 - ρ / λ_i| < 1` for all `i`. -/
theorem summable_norm_rubenCoeff {r : ℕ} {lam : Fin r → ℝ} {ρ : ℝ}
    (hconv : ∀ i, |1 - ρ / lam i| < 1) :
    Summable fun k : ℕ ↦ ‖rubenCoeff lam ρ k‖ := by
  have hs := (finsetProd_rubenFactorSeries_props (fun i ↦ 1 - ρ / lam i) hconv Finset.univ).1
  refine (hs.mul_left ‖∏ i : Fin r, √(ρ / lam i)‖).congr fun k ↦ ?_
  rw [← norm_mul, coeff_finsetProd_rubenFactorSeries_eq_rubenCoeff lam ρ hconv k]

/-- Generating-function identity for Ruben's coefficients on `|z| ≤ 1`:
`∑_{k=0}^∞ c_k z^k = (∏_i √(ρ / λ_i)) ∏_i (1 - (1 - ρ / λ_i) z)^(-1/2)` (`appendices.tex` §B). -/
theorem hasSum_rubenCoeff_mul_pow {r : ℕ} {lam : Fin r → ℝ} {ρ z : ℝ}
    (hconv : ∀ i, |1 - ρ / lam i| < 1) (hz : |z| ≤ 1) :
    HasSum (fun k : ℕ ↦ rubenCoeff lam ρ k * z ^ k)
      ((∏ i : Fin r, √(ρ / lam i)) *
        ∏ i : Fin r, (1 - (1 - ρ / lam i) * z) ^ (-1 / 2 : ℝ)) := by
  have h :=
    (finsetProd_rubenFactorSeries_props (fun i ↦ 1 - ρ / lam i) hconv Finset.univ).2.1 z hz
  refine (h.mul_left (∏ i : Fin r, √(ρ / lam i))).congr_fun fun k ↦ ?_
  rw [← coeff_finsetProd_rubenFactorSeries_eq_rubenCoeff lam ρ hconv k, mul_assoc]

end RubenCoeff

end Papers.arxiv_2212_09544
