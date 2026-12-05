module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Liptaj, "Approximation by Power
   Series of Functions", arXiv:2211.13256 (v1), https://arxiv.org/abs/2211.13256. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Data.Nat.DoubleFactorial
public import Papers.arxiv_2211_13256.Defs
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp

/-!
# Bell Polynomial Identities for Expansions `A₁₀`–`A₁₃` and Cases 1–2

This module proves the closed-form incomplete exponential Bell polynomial identities appearing in
Section 2.1 (`A₁₀`–`A₁₃`) and Section 2.2 (Cases 1–2) of Andrej Liptaj, *Approximation by Power
Series of Functions* (`arXiv:2211.13256v1`, `gPowers.tex:205-276`), using formal exponential
generating series under standard Lean axioms.

All declarations live in `namespace Papers.«arxiv-2211.13256»`.
-/

namespace Papers.arxiv_2211_13256

open scoped PowerSeries

/-! ### Common formal power series utilities -/

private theorem incompleteBellPoly_eq_factorial_mul_coeff (n k : ℕ) (x : ℕ → ℝ) :
    Combinatorics.incompleteBellPoly n k x =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k) := by
  have h := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k x
  simp only [PowerSeries.coeff_smul, smul_eq_mul, map_inv₀, map_natCast] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn] at h ⊢; linarith

private theorem cast_choose_real {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
  have hcast : (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) =
      (a.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hab : ((a - b).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hb, hab]; linarith

private theorem smul_eq_C_mul (c : ℝ) (f : ℝ⟦X⟧) : c • f = PowerSeries.C c * f := by
  rw [Algebra.smul_def, PowerSeries.C_eq_algebraMap]

private theorem rescale_smul (a c : ℝ) (f : ℝ⟦X⟧) :
    PowerSeries.rescale a (c • f) = c • PowerSeries.rescale a f := by
  ext n; simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]; ring

private theorem coeff_X_pow_mul_add (m n : ℕ) (f : ℝ⟦X⟧) :
    PowerSeries.coeff (n + m) (PowerSeries.X ^ m * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_X_pow_mul']; simp

private theorem coeff_X_pow_mul_of_le {m n : ℕ} (h : m ≤ n) (f : ℝ⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) = PowerSeries.coeff (n - m) f := by
  rw [PowerSeries.coeff_X_pow_mul']; simp [h]

private theorem coeff_stirlingSecondPow_real (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.stirlingSecondPow ℝ k) =
      (Nat.stirlingSecond n k : ℝ) / (n.factorial : ℝ) := by
  rw [PowerSeries.coeff_stirlingSecondPow]; simp

private theorem coeff_stirlingFirstPow_real (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.stirlingFirstPow ℝ k) =
      (Nat.signedStirlingFirst n k : ℝ) / (n.factorial : ℝ) := by
  rw [PowerSeries.coeff_stirlingFirstPow]; simp

private theorem coeff_exp_real (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp ℝ) = 1 / (n.factorial : ℝ) := by
  rw [PowerSeries.coeff_exp]; simp

private theorem coeff_rescale_real (a : ℝ) (n : ℕ) (f : ℝ⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.rescale a f) = a ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_rescale f a n

/-! ### Expansion `A₁₀` (`gPowers.tex:205-209`) -/

private theorem expGenSeries_A10 (w : ℝ) :
    PowerSeries.expGenSeries (fun j ↦ w + (j : ℝ) - 1) =
      PowerSeries.C (w - 1) * (PowerSeries.exp ℝ - 1) + PowerSeries.X * PowerSeries.exp ℝ := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_expGenSeries_zero]
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, map_add, PowerSeries.coeff_C_mul, map_sub,
      coeff_exp_real, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, coeff_exp_real]
    simp only [map_inv₀, map_natCast, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp; ring

private theorem exp_sub_one_pow_mul_exp_pow {k l : ℕ} (hl : l ≤ k) :
    (PowerSeries.exp ℝ - 1) ^ l * (PowerSeries.exp ℝ) ^ (k - l) =
      ((-1 : ℝ) ^ l * (l.factorial : ℝ)) •
        (PowerSeries.rescale (k : ℝ) (PowerSeries.exp ℝ) *
          PowerSeries.rescale (-1 : ℝ) (PowerSeries.stirlingSecondPow ℝ l)) := by
  have h1 : PowerSeries.exp ℝ - 1 =
      -(PowerSeries.exp ℝ * (PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) - 1)) := by
    have hinv : PowerSeries.exp ℝ * PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) = 1 := by
      simpa using PowerSeries.rescale_exp_mul_rescale_neg_exp (R := ℝ) 1
    linear_combination hinv
  have h2 : (PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) - 1) ^ l =
      (l.factorial : ℝ) • PowerSeries.rescale (-1 : ℝ) (PowerSeries.stirlingSecondPow ℝ l) := by
    have hmap : PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ - 1) =
        PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) - 1 := by simp
    rw [← hmap, ← map_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      rescale_smul]
  have hneg : PowerSeries.C ((-1 : ℝ) ^ l) = (-1 : ℝ⟦X⟧) ^ l := by rw [map_pow, map_neg, map_one]
  calc (PowerSeries.exp ℝ - 1) ^ l * (PowerSeries.exp ℝ) ^ (k - l)
      = (-1 : ℝ⟦X⟧) ^ l * ((PowerSeries.exp ℝ) ^ l * (PowerSeries.exp ℝ) ^ (k - l)) *
          (PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) - 1) ^ l := by
        rw [h1, neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
    _ = (-1 : ℝ) ^ l • ((PowerSeries.exp ℝ) ^ k *
          ((l.factorial : ℝ) •
            PowerSeries.rescale (-1 : ℝ) (PowerSeries.stirlingSecondPow ℝ l))) := by
        rw [← pow_add, Nat.add_sub_of_le hl, h2, ← hneg, mul_assoc, ← smul_eq_C_mul]
    _ = ((-1 : ℝ) ^ l * (l.factorial : ℝ)) •
          (PowerSeries.rescale (k : ℝ) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (-1 : ℝ) (PowerSeries.stirlingSecondPow ℝ l)) := by
        rw [PowerSeries.exp_pow_eq_rescale_exp, mul_smul_comm, smul_smul]

public section

/-- Bell polynomial identity for expansion `A₁₀` (`gPowers.tex:205-209`). -/
theorem bell_A10 (w : ℝ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ w + (j : ℝ) - 1) =
      (k : ℝ) ^ (n - k) * (n.choose k : ℝ) *
        ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) *
          (∑ q ∈ Finset.range (n - k + 1),
            ((-1 : ℝ) ^ q / (k : ℝ) ^ q) * ((n - k).choose q : ℝ) *
              ((Nat.stirlingSecond (l + q) l : ℝ) / ((l + q).choose l : ℝ))) *
          (w - 1) ^ l := by
  rw [incompleteBellPoly_eq_factorial_mul_coeff, expGenSeries_A10, add_pow, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  let E : ℝ⟦X⟧ := PowerSeries.rescale (k : ℝ) (PowerSeries.exp ℝ)
  let S : ℝ⟦X⟧ := PowerSeries.rescale (-1 : ℝ) (PowerSeries.stirlingSecondPow ℝ l)
  have hterm :
      (PowerSeries.C (w - 1) * (PowerSeries.exp ℝ - 1)) ^ l *
          (PowerSeries.X * PowerSeries.exp ℝ) ^ (k - l) * (k.choose l : ℝ⟦X⟧) =
        PowerSeries.C ((k.choose l : ℝ) * (w - 1) ^ l * ((-1 : ℝ) ^ l * (l.factorial : ℝ))) *
          (PowerSeries.X ^ (k - l) * (E * S)) := by
    rw [mul_pow, mul_pow, ← map_pow]
    have hrearr :
        PowerSeries.C ((w - 1) ^ l) * (PowerSeries.exp ℝ - 1) ^ l *
            (PowerSeries.X ^ (k - l) * PowerSeries.exp ℝ ^ (k - l)) * (k.choose l : ℝ⟦X⟧) =
          PowerSeries.C ((k.choose l : ℝ) * (w - 1) ^ l) *
            (PowerSeries.X ^ (k - l) *
              ((PowerSeries.exp ℝ - 1) ^ l * PowerSeries.exp ℝ ^ (k - l))) := by
      rw [map_mul, PowerSeries.C_eq_algebraMap, map_natCast]; ring
    rw [hrearr, exp_sub_one_pow_mul_exp_pow hlk, mul_smul_comm, smul_eq_C_mul, ← mul_assoc,
      ← map_mul]
  rw [hterm, PowerSeries.coeff_C_mul, coeff_X_pow_mul_of_le (by omega),
    show n - (k - l) = n - k + l by omega, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i E * PowerSeries.coeff j S)]
  have hsum :
      ∑ p ∈ Finset.range (n - k + l + 1),
          PowerSeries.coeff p E * PowerSeries.coeff (n - k + l - p) S =
        ∑ q ∈ Finset.range (n - k + 1),
          PowerSeries.coeff (n - k - q) E * PowerSeries.coeff (l + q) S := by
    rw [show n - k + l + 1 = (n - k + 1) + l by omega, Finset.sum_range_add]
    have htail :
        ∑ x ∈ Finset.range l,
            PowerSeries.coeff (n - k + 1 + x) E *
              PowerSeries.coeff (n - k + l - (n - k + 1 + x)) S = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxl : x < l := Finset.mem_range.mp hx
      simp only [S, coeff_rescale_real, coeff_stirlingSecondPow_real,
        Nat.stirlingSecond_eq_zero_of_lt (by omega : n - k + l - (n - k + 1 + x) < l),
        Nat.cast_zero, zero_div, mul_zero]
    rw [htail, add_zero, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqle : q ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show n - k + 1 - 1 - q = n - k - q by omega,
      show n - k + l - (n - k - q) = l + q by omega]
  rw [hsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqle : q ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  simp only [E, S]
  rw [coeff_rescale_real, coeff_rescale_real, coeff_exp_real, coeff_stirlingSecondPow_real,
    cast_choose_real hkn, cast_choose_real hqle,
    cast_choose_real (Nat.le_add_right l q), Nat.add_sub_cancel_left]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpow : (k : ℝ) ^ (n - k - q) = (k : ℝ) ^ (n - k) / (k : ℝ) ^ q := by
    rw [eq_div_iff (pow_ne_zero q hk0), ← pow_add, Nat.sub_add_cancel hqle]
  have hl2 : ((-1 : ℝ) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hkpow, pow_add (-1 : ℝ) l q]
  field_simp [hk0]
  rw [hl2]; ring

end

/-! ### Expansion `A₁₁` (`gPowers.tex:216-219`) -/

private noncomputable def LSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

private theorem X_mul_LSeries :
    PowerSeries.X * LSeries = -PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ) := by
  ext n
  cases n with
  | zero => simp [LSeries]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, map_neg, coeff_rescale_real, PowerSeries.coeff_log]
    simp only [LSeries, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, map_div₀, map_pow, map_neg, map_one, map_natCast]
    have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1 + 1) = -1 := by
      rw [pow_succ _ (m + 1), ← mul_assoc, ← mul_pow]; norm_num
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm]; linarith [hsign]

private theorem expGenSeries_A11 :
    PowerSeries.expGenSeries (fun j ↦ (j.factorial : ℝ) / ((j + 1 : ℕ) : ℝ)) = LSeries - 1 := by
  ext n
  cases n with
  | zero => simp [LSeries, PowerSeries.coeff_expGenSeries_zero]
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one]
    simp only [LSeries, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, sub_zero, map_inv₀, map_natCast]
    field_simp

private theorem coeff_LSeries_pow (n m : ℕ) :
    PowerSeries.coeff n (LSeries ^ m) =
      (-1 : ℝ) ^ n * (m.factorial : ℝ) * (Nat.signedStirlingFirst (n + m) m : ℝ) /
        ((n + m).factorial : ℝ) := by
  have hneg : (-1 : ℝ⟦X⟧) ^ m = PowerSeries.C ((-1 : ℝ) ^ m) := by rw [map_pow, map_neg, map_one]
  rw [← coeff_X_pow_mul_add m n (LSeries ^ m), ← mul_pow, X_mul_LSeries, neg_eq_neg_one_mul,
    mul_pow, ← map_pow, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, rescale_smul,
    hneg, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul, coeff_rescale_real,
    coeff_stirlingFirstPow_real, pow_add]
  have hm2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination
    ((m.factorial : ℝ) * (-1 : ℝ) ^ n * (Nat.signedStirlingFirst (n + m) m : ℝ) /
      ((n + m).factorial : ℝ)) * hm2

public section

/-- Bell polynomial identity for expansion `A₁₁` (`gPowers.tex:216-219`). -/
theorem bell_A11 {n k : ℕ} (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k
        (fun j ↦ (j.factorial : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      ((-1 : ℝ) ^ (n - k) / (k.factorial : ℝ)) *
        ∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ m * (k.choose m : ℝ) *
          ((Nat.signedStirlingFirst (n + m) m : ℝ) / ((n + m).choose m : ℝ)) := by
  rw [incompleteBellPoly_eq_factorial_mul_coeff, expGenSeries_A11, sub_eq_add_neg, add_pow,
    map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hterm :
      LSeries ^ m * (-1 : ℝ⟦X⟧) ^ (k - m) * (k.choose m : ℝ⟦X⟧) =
        PowerSeries.C ((-1 : ℝ) ^ (k - m) * (k.choose m : ℝ)) * LSeries ^ m := by
    rw [map_mul, map_pow, map_neg, map_one, PowerSeries.C_eq_algebraMap, map_natCast]; ring
  rw [hterm, PowerSeries.coeff_C_mul, coeff_LSeries_pow,
    cast_choose_real (Nat.le_add_left m n), Nat.add_sub_cancel]
  have hsign : (-1 : ℝ) ^ (k - m) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ m := by
    rw [← pow_add, show (k - m) + n = (n - k) + m + 2 * (k - m) by omega, pow_add, pow_mul]
    norm_num [pow_add]
  field_simp
  linear_combination (k.choose m : ℝ) * (Nat.signedStirlingFirst (n + m) m : ℝ) * hsign

end

/-! ### Expansion `A₁₂` (`gPowers.tex:230-233`) -/

private noncomputable def ESeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun j ↦ (1 : ℝ) / ((j + 1).factorial : ℝ)

private theorem X_mul_ESeries : PowerSeries.X * ESeries = PowerSeries.exp ℝ - 1 := by
  ext n
  cases n with
  | zero => simp [ESeries]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_exp_real, PowerSeries.coeff_one]
    simp [ESeries]

private theorem expGenSeries_A12 :
    PowerSeries.expGenSeries (fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) = ESeries - 1 := by
  ext n
  cases n with
  | zero => simp [ESeries, PowerSeries.coeff_expGenSeries_zero]
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one]
    simp only [ESeries, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, sub_zero, map_inv₀, map_natCast]
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul]; field_simp

private theorem coeff_ESeries_pow (n l : ℕ) :
    PowerSeries.coeff n (ESeries ^ l) =
      (l.factorial : ℝ) * (Nat.stirlingSecond (n + l) l : ℝ) / ((n + l).factorial : ℝ) := by
  rw [← coeff_X_pow_mul_add l n (ESeries ^ l), ← mul_pow, X_mul_ESeries,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    smul_eq_mul, coeff_stirlingSecondPow_real]; ring

public section

/-- Bell polynomial identity for expansion `A₁₂` (`gPowers.tex:230-233`). -/
theorem bell_A12 (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      ((n.factorial : ℝ) / ((n + k).factorial : ℝ)) *
        ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) *
          ((n + k).choose (k - l) : ℝ) * (Nat.stirlingSecond (n + l) l : ℝ) := by
  rw [incompleteBellPoly_eq_factorial_mul_coeff, expGenSeries_A12, sub_eq_add_neg, add_pow,
    map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hterm :
      ESeries ^ l * (-1 : ℝ⟦X⟧) ^ (k - l) * (k.choose l : ℝ⟦X⟧) =
        PowerSeries.C ((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) * ESeries ^ l := by
    rw [map_mul, map_pow, map_neg, map_one, PowerSeries.C_eq_algebraMap, map_natCast]; ring
  rw [hterm, PowerSeries.coeff_C_mul, coeff_ESeries_pow, cast_choose_real hlk,
    cast_choose_real (show k - l ≤ n + k by omega), show n + k - (k - l) = n + l by omega]
  field_simp

end

/-! ### Expansion `A₁₃` (`gPowers.tex:243-248`) -/

private noncomputable def xA13 (j : ℕ) : ℝ :=
  if Odd j then (Int.doubleFactorial ((j : ℤ) - 2) : ℝ) ^ 2 else 0

private noncomputable def A13Series : ℝ⟦X⟧ :=
  PowerSeries.expGenSeries xA13

private theorem coeff_ode_operator (G : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * d⁄dX (d⁄dX G) - PowerSeries.X * d⁄dX G) =
      ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * PowerSeries.coeff (n + 2) G -
        (n : ℝ) ^ 2 * PowerSeries.coeff n G := by
  have hX1 : PowerSeries.coeff n (PowerSeries.X * d⁄dX G) = (n : ℝ) * PowerSeries.coeff n G := by
    cases n with
    | zero => simp
    | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * d⁄dX (d⁄dX G)) =
      (n : ℝ) * ((n : ℝ) - 1) * PowerSeries.coeff n G := by
    cases n with
    | zero => rw [PowerSeries.coeff_X_pow_mul']; simp
    | succ m =>
      cases m with
      | zero => rw [PowerSeries.coeff_X_pow_mul']; simp
      | succ r =>
        rw [coeff_X_pow_mul_add 2 r (d⁄dX (d⁄dX G)), PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative]; push_cast; ring
  have hsplit : (1 - PowerSeries.X ^ 2) * d⁄dX (d⁄dX G) - PowerSeries.X * d⁄dX G =
      d⁄dX (d⁄dX G) - PowerSeries.X ^ 2 * d⁄dX (d⁄dX G) - PowerSeries.X * d⁄dX G := by ring
  rw [hsplit, map_sub, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    hX2, hX1]
  push_cast; ring

private theorem ode_A13Series :
    (1 - PowerSeries.X ^ 2) * d⁄dX (d⁄dX A13Series) - PowerSeries.X * d⁄dX A13Series = 0 := by
  ext n
  rw [coeff_ode_operator, map_zero]
  cases n with
  | zero => simp [A13Series, xA13, PowerSeries.coeff_expGenSeries_succ]
  | succ m =>
    simp only [A13Series]
    rw [PowerSeries.coeff_expGenSeries_succ (m + 2), PowerSeries.coeff_expGenSeries_succ m]
    simp only [xA13, map_inv₀, map_natCast]
    by_cases hodd : Odd (m + 1)
    · have hodd2 : Odd (m + 3) := by rcases hodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      simp only [hodd, hodd2, ↓reduceIte]
      have hdf : (Int.doubleFactorial (((m + 3 : ℕ) : ℤ) - 2) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Int.doubleFactorial (((m + 1 : ℕ) : ℤ) - 2) : ℝ) := by
        rw [show (((m + 3 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 2 by omega,
          Int.cast_doubleFactorial_add_two (by omega)]; push_cast; ring
      have hfac : ((m + 3).factorial : ℝ) =
          ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]; push_cast; ring
      rw [hdf, hfac]; field_simp; push_cast; ring
    · have hodd2 : ¬ Odd (m + 3) := fun ⟨t, ht⟩ ↦ hodd ⟨t - 1, by omega⟩
      simp [hodd, hodd2]

private theorem one_sub_X_sq_mul_dA13_sq :
    (1 - PowerSeries.X ^ 2) * (d⁄dX A13Series) ^ 2 = 1 := by
  have hd : d⁄dX ((1 - PowerSeries.X ^ 2) * (d⁄dX A13Series) ^ 2) = 0 := by
    have hd1 : d⁄dX (1 - PowerSeries.X ^ 2 : ℝ⟦X⟧) = -(2 * PowerSeries.X) := by simp [mul_comm]
    have hd2 : d⁄dX ((d⁄dX A13Series) ^ 2) = 2 * d⁄dX A13Series * d⁄dX (d⁄dX A13Series) := by
      simp [mul_assoc]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd1, hd2]
    linear_combination (2 * d⁄dX A13Series) * ode_A13Series
  ext n
  cases n with
  | zero =>
    have h1 : PowerSeries.constantCoeff (d⁄dX A13Series) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]
      simp [A13Series, xA13, PowerSeries.coeff_expGenSeries_succ, Int.doubleFactorial_neg_one]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, h1]
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    have h := congrArg (PowerSeries.coeff m) hd
    rw [PowerSeries.coeff_derivative, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity : ((m : ℝ) + 1) ≠ 0)

private noncomputable def F13 (k : ℕ) : ℝ⟦X⟧ := ((k.factorial : ℝ)⁻¹) • A13Series ^ k

private theorem derivative_F13_succ (k : ℕ) :
    d⁄dX (F13 (k + 1)) = F13 k * d⁄dX A13Series := by
  rw [F13, F13, Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, smul_eq_C_mul,
    smul_eq_C_mul]
  have hfac : (((k + 1).factorial : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
  have hC : PowerSeries.C (((k + 1).factorial : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ⟦X⟧) =
      PowerSeries.C ((k.factorial : ℝ)⁻¹) := by
    rw [PowerSeries.C_eq_algebraMap, ← map_natCast (algebraMap ℝ ℝ⟦X⟧), ← map_mul, hfac,
      ← PowerSeries.C_eq_algebraMap]
  linear_combination (A13Series ^ k * d⁄dX A13Series) * hC

private theorem ode_F13 (k : ℕ) :
    (1 - PowerSeries.X ^ 2) * d⁄dX (d⁄dX (F13 (k + 2))) - PowerSeries.X * d⁄dX (F13 (k + 2)) =
      F13 k := by
  rw [derivative_F13_succ (k + 1), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_F13_succ k]
  linear_combination F13 k * one_sub_X_sq_mul_dA13_sq + F13 (k + 1) * ode_A13Series

private theorem coeff_F13 (n k : ℕ) :
    PowerSeries.coeff n (F13 k) =
      (n.factorial : ℝ)⁻¹ * Combinatorics.incompleteBellPoly n k xA13 := by
  simpa [F13, A13Series] using PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k xA13

private theorem bell_A13_recurrence (n k : ℕ) :
    Combinatorics.incompleteBellPoly (n + 2) (k + 2) xA13 =
      (n : ℝ) ^ 2 * Combinatorics.incompleteBellPoly n (k + 2) xA13 +
        Combinatorics.incompleteBellPoly n k xA13 := by
  have h := congrArg (PowerSeries.coeff n) (ode_F13 k)
  rw [coeff_ode_operator, coeff_F13, coeff_F13, coeff_F13,
    show ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring] at h
  field_simp at h; linarith

private theorem bell_A13_recurrence_one (n : ℕ) :
    Combinatorics.incompleteBellPoly (n + 2) 1 xA13 =
      (n : ℝ) ^ 2 * Combinatorics.incompleteBellPoly n 1 xA13 := by
  have hA : A13Series = F13 1 := by simp [F13]
  have h := congrArg (PowerSeries.coeff n) (hA ▸ ode_A13Series)
  rw [coeff_ode_operator, map_zero, coeff_F13, coeff_F13,
    show ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring] at h
  field_simp at h; linarith

private noncomputable def P13 (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C (Complex.ofReal (Combinatorics.incompleteBellPoly n (j + 1) xA13)) *
      Polynomial.X ^ j

private theorem coeff_P13 (n j : ℕ) :
    (P13 n).coeff j = Complex.ofReal (Combinatorics.incompleteBellPoly n (j + 1) xA13) := by
  rw [P13, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < n
  · simp [hj]
  · simp only [Finset.mem_range, hj, ↓reduceIte]
    rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega)]; simp

private theorem P13_add_two {n : ℕ} (hn : 1 ≤ n) :
    P13 (n + 2) = (Polynomial.X ^ 2 + Polynomial.C ((n : ℂ) ^ 2)) * P13 n := by
  ext j
  rw [coeff_P13, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_C_mul]
  cases j with
  | zero =>
    simp only [show ¬ (2 : ℕ) ≤ 0 by omega, ↓reduceIte, zero_add, coeff_P13]
    simpa using congrArg Complex.ofReal (bell_A13_recurrence_one n)
  | succ m =>
    cases m with
    | zero =>
      simp only [show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, zero_add, coeff_P13]
      have h := bell_A13_recurrence n 0
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Combinatorics.incompleteBellPoly_succ_zero r xA13, add_zero] at h
      simpa using congrArg Complex.ofReal h
    | succ r =>
      simp only [show 2 ≤ r + 2 by omega, ↓reduceIte, coeff_P13, show r + 2 - 2 = r by omega]
      have hc := congrArg Complex.ofReal (bell_A13_recurrence n (r + 1))
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast] at hc
      rw [hc, add_comm]

private theorem descPochhammer_add_two_comp_add_one (m : ℕ) :
    (descPochhammer ℂ (m + 2)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (m : ℂ)) * descPochhammer ℂ m := by
  have h1 : (descPochhammer ℂ (m + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * descPochhammer ℂ m := by
    rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
      show (Polynomial.X - 1 : Polynomial ℂ).comp (Polynomial.X + 1) = Polynomial.X by simp,
      Polynomial.comp_X]
  rw [descPochhammer_succ_right, Polynomial.mul_comp, h1, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.natCast_comp, show Polynomial.X + 1 - ((m + 1 : ℕ) : Polynomial ℂ) =
      Polynomial.X - Polynomial.C (m : ℂ) by push_cast; simp only [map_natCast]; ring]
  ring

private theorem P13_eq_descPochhammer {n : ℕ} (hn : 1 ≤ n) :
    P13 n =
      Polynomial.C ((-Complex.I) ^ (n - 1) * (2 : ℂ) ^ (n - 1)) *
        (descPochhammer ℂ (n - 1)).comp
          (Polynomial.C (Complex.I / 2) * Polynomial.X + Polynomial.C (((n : ℂ) - 2) / 2)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have h1 : P13 1 = 1 := by
        ext j; rw [coeff_P13]
        cases j with
        | zero =>
          rw [Combinatorics.incompleteBellPoly_one (le_refl 1)]
          simp [xA13, Int.doubleFactorial_neg_one]
        | succ m =>
          rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega)]
          simp [Polynomial.coeff_one]
      simp [h1]
    | 2 =>
      have h2 : P13 2 = Polynomial.X := by
        ext j; rw [coeff_P13]
        cases j with
        | zero => rw [Combinatorics.incompleteBellPoly_one (by omega)]; simp [xA13]
        | succ m =>
          cases m with
          | zero =>
            rw [Combinatorics.incompleteBellPoly_self]; simp [xA13, Int.doubleFactorial_neg_one]
          | succ r =>
            rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega)]
            simp [Polynomial.coeff_X]
      rw [h2]
      change Polynomial.X =
        Polynomial.C ((-Complex.I) ^ 1 * (2 : ℂ) ^ 1) *
          (descPochhammer ℂ 1).comp
            (Polynomial.C (Complex.I / 2) * Polynomial.X + Polynomial.C (((2 : ℂ) - 2) / 2))
      rw [pow_one, pow_one, descPochhammer_one, Polynomial.X_comp]
      simp only [sub_self, zero_div, map_zero, add_zero, ← mul_assoc, ← map_mul]
      have hmul : (-Complex.I * 2) * (Complex.I / 2) = 1 := by
        linear_combination -Complex.I_mul_I
      rw [hmul, map_one, one_mul]
    | m + 3 =>
      rw [P13_add_two (by omega), ih (m + 1) (by omega) (by omega),
        show m + 1 - 1 = m from rfl, show m + 3 - 1 = m + 2 from rfl]
      set u : Polynomial ℂ :=
        Polynomial.C (Complex.I / 2) * Polynomial.X + Polynomial.C ((((m + 1 : ℕ) : ℂ) - 2) / 2)
      have hu1 :
          Polynomial.C (Complex.I / 2) * Polynomial.X + Polynomial.C ((((m + 3 : ℕ) : ℂ) - 2) / 2) =
            u + 1 := by
        simp only [u]
        rw [show ((((m + 3 : ℕ) : ℂ) - 2) / 2) = ((((m + 1 : ℕ) : ℂ) - 2) / 2) + 1 by
          push_cast; ring, map_add, map_one]; ring
      have hcomp :
          (descPochhammer ℂ (m + 2)).comp (u + 1) =
            (u + 1) * (u - Polynomial.C (m : ℂ)) * (descPochhammer ℂ m).comp u := by
        simpa [Polynomial.comp_assoc] using
          congrArg (fun p ↦ p.comp u) (descPochhammer_add_two_comp_add_one m)
      have ha : u + 1 =
          Polynomial.C (Complex.I / 2) * Polynomial.X + Polynomial.C (((m + 1 : ℕ) : ℂ) / 2) := by
        simp only [u]; rw [add_assoc, ← map_one Polynomial.C, ← map_add]; congr 2; push_cast; ring
      have hb : u - Polynomial.C (m : ℂ) =
          Polynomial.C (Complex.I / 2) * Polynomial.X - Polynomial.C (((m + 1 : ℕ) : ℂ) / 2) := by
        simp only [u]
        rw [add_sub_assoc, ← map_sub, sub_eq_add_neg (Polynomial.C (Complex.I / 2) * Polynomial.X),
          ← map_neg]
        congr 2; push_cast; ring
      have hquad :
          (u + 1) * (u - Polynomial.C (m : ℂ)) =
            Polynomial.C (-1 / 4 : ℂ) *
              (Polynomial.X ^ 2 + Polynomial.C (((m + 1 : ℕ) : ℂ) ^ 2)) := by
        rw [ha, hb]
        have hI2 : Polynomial.C (Complex.I / 2) ^ 2 = Polynomial.C (-1 / 4 : ℂ) := by
          rw [← map_pow, div_pow, Complex.I_sq]; norm_num
        have hc : Polynomial.C (((m + 1 : ℕ) : ℂ) / 2) ^ 2 =
            -(Polynomial.C (-1 / 4 : ℂ) * Polynomial.C (((m + 1 : ℕ) : ℂ) ^ 2)) := by
          rw [← map_pow, ← map_mul, ← map_neg]; congr 1; ring
        linear_combination Polynomial.X ^ 2 * hI2 - hc
      have hpref : (-Complex.I) ^ (m + 2) * (2 : ℂ) ^ (m + 2) * (-1 / 4 : ℂ) =
          (-Complex.I) ^ m * (2 : ℂ) ^ m := by
        rw [pow_add, pow_add, show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]; ring
      rw [hu1, hcomp, hquad, ← hpref, map_mul]; ring

private theorem re_neg_I_pow (d : ℕ) :
    ((-Complex.I) ^ d).re = (if d % 2 = 0 then (1 : ℝ) else 0) * (-1 : ℝ) ^ (d / 2) := by
  have hpow : (-Complex.I) ^ d = (-Complex.I) ^ (2 * (d / 2) + d % 2) := by rw [Nat.div_add_mod]
  have hsq : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
  have hr : ((-1 : ℂ) ^ (d / 2)) = (((-1 : ℝ) ^ (d / 2) : ℝ) : ℂ) := by push_cast; rfl
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · rw [hpow, h0, add_zero, pow_mul, hsq, hr, Complex.ofReal_re]; simp
  · rw [hpow, h1, pow_add, pow_mul, hsq, pow_one, hr, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    simp

public section

/-- Bell polynomial identity for expansion `A₁₃` (`gPowers.tex:243-248`). -/
theorem bell_A13 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k
        (fun j ↦ if Odd j then ((Int.doubleFactorial ((j : ℤ) - 2) : ℝ) ^ 2) else 0) =
      (if (n - k) % 2 = 0 then (1 : ℝ) else 0) * (-1 : ℝ) ^ ((n - k) / 2) * (2 : ℝ) ^ (n - k) *
        ∑ l ∈ Finset.range (n - k + 1),
          ((k + l - 1).choose (k - 1) : ℝ) *
            (Nat.signedStirlingFirst (n - 1) (k + l - 1) : ℝ) *
            (((n : ℝ) - 2) / 2) ^ l := by
  change Combinatorics.incompleteBellPoly n k xA13 = _
  have hP := congrArg (fun p ↦ p.coeff (k - 1)) (P13_eq_descPochhammer (by omega : 1 ≤ n))
  rw [coeff_P13, Nat.sub_add_cancel hk, descPochhammer_eq_sum_C_signedStirlingFirst,
    Polynomial.sum_comp, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum] at hP
  simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.coeff_C_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hP
  set c : ℂ := ((n : ℂ) - 2) / 2
  have hcoeff_pow : ∀ r : ℕ,
      ((Polynomial.C (Complex.I / 2) * Polynomial.X + Polynomial.C c) ^ r).coeff (k - 1) =
        if k - 1 ≤ r then
          (r.choose (k - 1) : ℂ) * (Complex.I / 2) ^ (k - 1) * c ^ (r - (k - 1))
        else 0 := by
    intro r
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
    have hterm : ∀ i : ℕ,
        Polynomial.lcoeff ℂ (k - 1)
            ((Polynomial.C (Complex.I / 2) * Polynomial.X) ^ i *
              Polynomial.C c ^ (r - i) * (r.choose i : Polynomial ℂ)) =
          if i = k - 1 then
            (r.choose (k - 1) : ℂ) * (Complex.I / 2) ^ (k - 1) * c ^ (r - (k - 1))
          else 0 := by
      intro i
      rw [Polynomial.lcoeff_apply, mul_pow, ← map_pow, ← map_pow,
        show Polynomial.C ((Complex.I / 2) ^ i) * Polynomial.X ^ i * Polynomial.C (c ^ (r - i)) *
            (r.choose i : Polynomial ℂ) =
          Polynomial.C ((r.choose i : ℂ) * (Complex.I / 2) ^ i * c ^ (r - i)) *
            Polynomial.X ^ i by simp only [map_mul, map_natCast]; ring,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    by_cases hkr : k - 1 ≤ r
    · simp [hkr, show k - 1 ∈ Finset.range (r + 1) from Finset.mem_range.mpr (by omega)]
    · simp [hkr, show k - 1 ∉ Finset.range (r + 1) by simp; omega]
  simp_rw [hcoeff_pow] at hP
  have hsum_eq :
      ∑ r ∈ Finset.range n,
          (Nat.signedStirlingFirst (n - 1) r : ℂ) *
            (if k - 1 ≤ r then
              (r.choose (k - 1) : ℂ) * (Complex.I / 2) ^ (k - 1) * c ^ (r - (k - 1))
            else 0) =
        (Complex.I / 2) ^ (k - 1) *
          ∑ l ∈ Finset.range (n - k + 1),
            ((k + l - 1).choose (k - 1) : ℂ) *
              (Nat.signedStirlingFirst (n - 1) (k + l - 1) : ℂ) * c ^ l := by
    rw [show Finset.range n = Finset.range ((k - 1) + (n - k + 1)) by congr 1; omega,
      Finset.sum_range_add]
    have hlow : ∑ x ∈ Finset.range (k - 1),
        (Nat.signedStirlingFirst (n - 1) x : ℂ) *
          (if k - 1 ≤ x then
            (x.choose (k - 1) : ℂ) * (Complex.I / 2) ^ (k - 1) * c ^ (x - (k - 1))
          else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [show ¬ k - 1 ≤ x by simp only [Finset.mem_range] at hx; omega]
    rw [hlow, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hle : k - 1 ≤ k - 1 + l := Nat.le_add_right _ _
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show k - 1 + l = k + l - 1 by omega]; ring
  rw [hsum_eq] at hP
  have hpref :
      ((-Complex.I) ^ (n - 1) * (2 : ℂ) ^ (n - 1)) * (Complex.I / 2) ^ (k - 1) =
        (-Complex.I) ^ (n - k) * (2 : ℂ) ^ (n - k) := by
    rw [show n - 1 = (n - k) + (k - 1) by omega, pow_add, pow_add, div_pow]
    have hII : (-Complex.I) ^ (k - 1) * Complex.I ^ (k - 1) = 1 := by
      rw [← mul_pow, show -Complex.I * Complex.I = 1 by simp [Complex.I_mul_I], one_pow]
    have h2 : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    calc ((-Complex.I) ^ (n - k) * (-Complex.I) ^ (k - 1) *
            ((2 : ℂ) ^ (n - k) * (2 : ℂ) ^ (k - 1))) *
            (Complex.I ^ (k - 1) / (2 : ℂ) ^ (k - 1))
        = (-Complex.I) ^ (n - k) * (2 : ℂ) ^ (n - k) *
            ((-Complex.I) ^ (k - 1) * Complex.I ^ (k - 1)) *
            ((2 : ℂ) ^ (k - 1) / (2 : ℂ) ^ (k - 1)) := by ring
      _ = (-Complex.I) ^ (n - k) * (2 : ℂ) ^ (n - k) := by rw [hII, div_self h2]; ring
  rw [← mul_assoc, hpref] at hP
  set S : ℝ := ∑ l ∈ Finset.range (n - k + 1),
      ((k + l - 1).choose (k - 1) : ℝ) *
        (Nat.signedStirlingFirst (n - 1) (k + l - 1) : ℝ) * (((n : ℝ) - 2) / 2) ^ l
  have hS : (∑ l ∈ Finset.range (n - k + 1),
      ((k + l - 1).choose (k - 1) : ℂ) *
        (Nat.signedStirlingFirst (n - 1) (k + l - 1) : ℂ) * c ^ l) = (S : ℂ) := by
    simp only [S, c, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_intCast,
      Complex.ofReal_ofNat]
  rw [hS] at hP
  have hre := congrArg Complex.re hP
  rw [Complex.ofReal_re, mul_assoc,
    show (2 : ℂ) ^ (n - k) * (S : ℂ) = (((2 : ℝ) ^ (n - k) * S : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, re_neg_I_pow] at hre
  simpa [S, mul_assoc] using hre

end

/-! ### Section 2.2 Case 1 (`eq:app14`, `gPowers.tex:265`) -/

private theorem expGenSeries_case1 (w : ℝ) :
    PowerSeries.expGenSeries (fun j ↦ if j = 1 then w else (j : ℝ)) =
      PowerSeries.X * (PowerSeries.C (w - 1) + PowerSeries.exp ℝ) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_expGenSeries_zero]
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_succ_X_mul, map_add, coeff_exp_real]
    cases m with
    | zero => simp
    | succ r =>
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)),
        zero_add, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      simp only [map_inv₀, map_natCast]
      rw [Nat.factorial_succ (r + 1), Nat.cast_mul]; field_simp

public section

/-- Bell polynomial identity for Section 2.2 Case 1 (`eq:app14`, `gPowers.tex:265`). -/
theorem bell_case1 (w : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ if j = 1 then w else (j : ℝ)) =
      (n.choose k : ℝ) * ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * ((k - r : ℕ) : ℝ) ^ (n - k) * (w - 1) ^ r := by
  rw [incompleteBellPoly_eq_factorial_mul_coeff, expGenSeries_case1, mul_pow, add_pow,
    Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm :
      PowerSeries.X ^ k *
          (PowerSeries.C (w - 1) ^ r * PowerSeries.exp ℝ ^ (k - r) * (k.choose r : ℝ⟦X⟧)) =
        PowerSeries.C ((k.choose r : ℝ) * (w - 1) ^ r) *
          (PowerSeries.X ^ k * PowerSeries.rescale ((k - r : ℕ) : ℝ) (PowerSeries.exp ℝ)) := by
    rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, map_mul, PowerSeries.C_eq_algebraMap,
      map_natCast]; ring
  rw [hterm, PowerSeries.coeff_C_mul, coeff_X_pow_mul_of_le hkn, coeff_rescale_real,
    coeff_exp_real, cast_choose_real hkn]
  field_simp

end

/-! ### Section 2.2 Case 2 (`eq:app15`, `gPowers.tex:272-275`) -/

private theorem expGenSeries_case2 :
    PowerSeries.expGenSeries (fun j ↦ if j = 1 then (-2 : ℝ) else (j : ℝ) - 2) =
      (PowerSeries.X + PowerSeries.C (-2 : ℝ)) * (PowerSeries.exp ℝ - 1) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_expGenSeries_zero]
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, add_mul, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        map_sub, coeff_exp_real, PowerSeries.coeff_one, sub_zero, map_inv₀, map_natCast]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.factorial_succ (r + 1), Nat.cast_mul]
      field_simp; push_cast; ring

public section

/-- Bell polynomial identity for Section 2.2 Case 2 (`eq:app15`, `gPowers.tex:272-275`). -/
theorem bell_case2 (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k
        (fun j ↦ if j = 1 then (-2 : ℝ) else (j : ℝ) - 2) =
      ∑ r ∈ Finset.range (n + 1),
        (r.factorial : ℝ) * (n.choose r : ℝ) * (k.choose r : ℝ) *
          (-2 : ℝ) ^ (k - r) * (Nat.stirlingSecond (n - r) k : ℝ) := by
  rw [incompleteBellPoly_eq_factorial_mul_coeff, expGenSeries_case2, mul_pow, add_pow,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, mul_smul_comm,
    PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (k.factorial : ℝ) ≠ 0), Finset.sum_mul, map_sum,
    Finset.mul_sum]
  let g : ℕ → ℝ := fun r ↦
    (r.factorial : ℝ) * (n.choose r : ℝ) * (k.choose r : ℝ) *
      (-2 : ℝ) ^ (k - r) * (Nat.stirlingSecond (n - r) k : ℝ)
  have hterm : ∀ r : ℕ,
      (n.factorial : ℝ) *
          PowerSeries.coeff n
            (PowerSeries.X ^ r * PowerSeries.C (-2 : ℝ) ^ (k - r) * (k.choose r : ℝ⟦X⟧) *
              PowerSeries.stirlingSecondPow ℝ k) = if r ≤ n then g r else 0 := by
    intro r
    have hre :
        PowerSeries.X ^ r * PowerSeries.C (-2 : ℝ) ^ (k - r) * (k.choose r : ℝ⟦X⟧) *
            PowerSeries.stirlingSecondPow ℝ k =
          PowerSeries.C ((k.choose r : ℝ) * (-2 : ℝ) ^ (k - r)) *
            (PowerSeries.X ^ r * PowerSeries.stirlingSecondPow ℝ k) := by
      rw [← map_pow, map_mul, PowerSeries.C_eq_algebraMap, map_natCast]; ring
    rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hrn
    · simp only [g]; rw [coeff_stirlingSecondPow_real, cast_choose_real hrn]; field_simp
    · simp
  simp_rw [hterm]
  have hle : ∑ r ∈ Finset.range (k + 1), (if r ≤ n then g r else 0) =
      ∑ r ∈ Finset.range (max k n + 1), (if r ≤ n then g r else 0) := by
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (le_max_left k n))) fun r _ hr ↦ ?_
    have hkr : k.choose r = 0 :=
      Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hr; omega)
    simp [g, hkr]
  rw [hle]
  symm
  change ∑ r ∈ Finset.range (n + 1), g r = _
  rw [Finset.sum_congr rfl fun r hr ↦
    (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h).symm]
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (le_max_right k n))) fun r _ hr ↦ ?_
  simp [show ¬ r ≤ n by simp only [Finset.mem_range] at hr; omega]

end

end Papers.arxiv_2211_13256
