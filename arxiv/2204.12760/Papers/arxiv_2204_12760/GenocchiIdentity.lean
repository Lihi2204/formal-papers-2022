module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "The integrality of the
   Genocchi numbers obtained through a new identity and other results", arXiv:2204.12760,
   https://arxiv.org/abs/2204.12760. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12760.Sequence

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Generating Function of $a_n$, Stirling Inversion, and Genocchi Identity

This module formalizes the exponential generating function and analytic power series expansion of
the auxiliary sequence $a_n = \sum_{k=0}^{n-1} k!(n - 1 - k)!$, its signed Stirling expansion in
terms of Genocchi numbers $G_n$, bidirectional Stirling linear inversion over $\mathbb{R}$ and
$\mathbb{Q}$, the main identity expressing $G_n$ via Stirling numbers of the second kind, and the
resulting integrality of $G_n$ from Bakir Farhi's paper `arXiv:2204.12760`, under standard Lean
axioms.

## Main declarations

- `seqAEgf`, `seqAEgf_def`, `coeff_seqAEgf`, `constantCoeff_seqAEgf`, `two_sub_X_mul_seqAEgf`:
  formal exponential generating series of $a_n$ and its functional equation
  $(2 - X) A(X) = -2 \log(1 - X)$.
- `hasSum_seqA_div_factorial`, `tsum_seqA_div_factorial`, `hasFPowerSeriesOnBall_seqA`,
  `hasFPowerSeriesAt_seqA`: convergent real exponential generating series of $a_n$ on $(-1, 1)$
  and power series expansion at $0$.
- `neg_two_mul_log_div_two_sub_eq`, `seqAEgf_eq_neg_subst_genocchi`,
  `seqA_rat_eq_signed_sum_genocchi_mul_signedStirlingFirst`,
  `seqA_real_eq_signed_sum_genocchi_mul_signedStirlingFirst`: composition with the Genocchi
  generating series and the dual formula $a_n = (-1)^{n-1} \sum_{k=0}^{n} G_k s(n, k)$.
- `stirling_inversion_real_iff`, `stirling_inversion_rat_iff`: bidirectional Stirling linear
  inversion over $\mathbb{R}$ and $\mathbb{Q}$.
- `genocchiNumber_eq_sum_seqA_mul_stirlingSecond`,
  `genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond`,
  `genocchiNumber_eq_sum_triangle_factorial_mul_stirlingSecond`, `genocchiInt`, `genocchiInt_def`,
  `cast_genocchiInt`, `exists_int_eq_genocchiNumber`, `genocchiNumber_den`,
  `genocchiNumber_identity_and_integrality`, `genocchiInt_six`: main Genocchi--Stirling identity,
  integer witness $G_n \in \mathbb{Z}$, and benchmark evaluation $G_6 = -3$.

## Source correspondence

- `main.tex` (Section 2):
  - ,  (lines 201--218): `seqAEgf`, `seqAEgf_def`, `coeff_seqAEgf`,
    `constantCoeff_seqAEgf`, `two_sub_X_mul_seqAEgf`, `hasSum_seqA_div_factorial`,
    `tsum_seqA_div_factorial`, `hasFPowerSeriesOnBall_seqA`, `hasFPowerSeriesAt_seqA`.
  - , ,  (lines 222--253):
    `neg_two_mul_log_div_two_sub_eq`, `seqAEgf_eq_neg_subst_genocchi`,
    `seqA_rat_eq_signed_sum_genocchi_mul_signedStirlingFirst`,
    `seqA_real_eq_signed_sum_genocchi_mul_signedStirlingFirst`.
  -  (lines 257--263): `stirling_inversion_real_iff`, `stirling_inversion_rat_iff`.
  - ,  (lines 143--149, 269--281):
    `genocchiNumber_eq_sum_seqA_mul_stirlingSecond`,
    `genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond`,
    `genocchiNumber_eq_sum_triangle_factorial_mul_stirlingSecond`, `genocchiInt`,
    `genocchiInt_def`, `cast_genocchiInt`, `exists_int_eq_genocchiNumber`, `genocchiNumber_den`,
    `genocchiNumber_identity_and_integrality`, `genocchiInt_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12760

/-! ### Exponential generating function of $a_n$ -/

/-- Formal exponential generating series $\sum_{n=0}^{\infty} a_n \frac{X^n}{n!}$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def seqAEgf (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((seqA n : ℚ) / (n.factorial : ℚ))

/-- Definitional expansion of `seqAEgf`. -/
theorem seqAEgf_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    seqAEgf R = PowerSeries.mk fun n ↦ algebraMap ℚ R ((seqA n : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- The $n$-th coefficient of `seqAEgf R` is the image of $a_n / n!$ in $R$. -/
@[simp, grind =]
theorem coeff_seqAEgf {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (seqAEgf R) = algebraMap ℚ R ((seqA n : ℚ) / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `seqAEgf R` vanishes since $a_0 = 0$. -/
@[simp]
theorem constantCoeff_seqAEgf (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (seqAEgf R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seqAEgf, seqA_zero]
  simp

private lemma two_sub_X_mul_seqAEgf_rat :
    (2 - PowerSeries.X) * seqAEgf ℚ =
      -(2 • PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, sub_zero, map_neg, map_nsmul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_log]
    simp [seqA_zero]
  | succ n =>
    rw [sub_mul, map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_seqAEgf, coeff_seqAEgf,
      map_neg, map_nsmul, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat]
    have hrec : (2 : ℚ) * (seqA (n + 1) : ℚ) =
        ((n : ℚ) + 1) * (seqA n : ℚ) + 2 * (n.factorial : ℚ) := by
      exact_mod_cast two_mul_seqA (Nat.succ_pos n)
    have hpow : (-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (n + 1 + 1) / ((n : ℚ) + 1)) =
        -1 / ((n : ℚ) + 1) := by
      rw [← mul_div_assoc, ← pow_add, show n + 1 + (n + 1 + 1) = 2 * (n + 1) + 1 by ring,
        pow_add, pow_mul]
      norm_num
    rw [Nat.factorial_succ n]
    push_cast
    rw [hpow]
    field_simp
    linarith

/-- Formal generating function identity $(2 - X) A(X) = -2 \log(1 - X)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem two_sub_X_mul_seqAEgf (R : Type*) [CommRing R] [Algebra ℚ R] :
    (2 - PowerSeries.X) * seqAEgf R =
      -(2 • PowerSeries.rescale (-1 : R) (PowerSeries.log R)) := by
  have hmap := congr_arg (PowerSeries.map (algebraMap ℚ R)) two_sub_X_mul_seqAEgf_rat
  have hseq : PowerSeries.map (algebraMap ℚ R) (seqAEgf ℚ) = seqAEgf R := by
    ext n
    simp
  have hresc :
      PowerSeries.map (algebraMap ℚ R) (PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)) =
        PowerSeries.rescale (-1 : R) (PowerSeries.log R) := by
    rw [← PowerSeries.rescale_map (algebraMap ℚ R) (-1 : ℚ) (PowerSeries.log ℚ),
      map_neg, map_one, PowerSeries.map_log]
  simpa only [map_mul, map_sub, map_ofNat, PowerSeries.map_X, hseq, map_neg, map_nsmul,
    hresc] using hmap

/-- Real exponential generating series $\sum_{n=0}^{\infty} a_n \frac{x^n}{n!} =
\frac{-2\log(1 - x)}{2 - x}$ for $\lvert x \rvert < 1$. -/
theorem hasSum_seqA_div_factorial {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (seqA n : ℝ) * x ^ n / (n.factorial : ℝ))
      (-2 * Real.log (1 - x) / (2 - x)) := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else x ^ k / (k : ℝ)
  let g : ℕ → ℝ := fun m ↦ (x / 2) ^ m
  have hf_sum : HasSum f (-Real.log (1 - x)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx
    simpa [f] using hlog
  have hf_norm : Summable fun k ↦ ‖f k‖ := by
    refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    cases k with
    | zero => simp [f]
    | succ k =>
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Real.norm_eq_abs,
        abs_div, abs_pow, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      exact div_le_self (by positivity) hk1
  have hx2 : |x / 2| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hg_sum : HasSum g (1 - x / 2)⁻¹ := hasSum_geometric_of_abs_lt_one hx2
  have hg_norm : Summable fun m ↦ ‖g m‖ := by
    refine (summable_geometric_of_lt_one (abs_nonneg (x / 2)) hx2).congr fun m ↦ ?_
    simp only [g, Real.norm_eq_abs, abs_pow]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  have hconv : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
        (seqA n : ℝ) * x ^ n / (n.factorial : ℝ) := by
    intro n
    rw [seqA_real_eq_factorial_div_two_pow_mul_sum n]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hrhs :
        (n.factorial : ℝ) / (2 : ℝ) ^ n * (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ)) * x ^ n /
            (n.factorial : ℝ) =
          (x ^ n / (2 : ℝ) ^ n) * ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ) := by
      field_simp
    rw [hrhs, Finset.mul_sum]
    cases n with
    | zero => simp [f]
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [f, ↓reduceIte, zero_mul, add_zero]
      have hbij : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hk
          exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [hbij, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ_eq_sub m k
      rw [div_pow, ← pow_sub_mul_pow x (by omega : k + 1 ≤ m + 1),
        ← pow_sub_mul_pow (2 : ℝ) (by omega : k + 1 ≤ m + 1), hsub]
      have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have h2mk : (2 : ℝ) ^ (m - k) ≠ 0 := by positivity
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  have hlim : (∑' k, f k) * (∑' m, g m) = -2 * Real.log (1 - x) / (2 - x) := by
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq]
    have h2x : 2 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    field_simp
  rw [hlim] at hprod
  exact hprod.congr_fun fun n ↦ (hconv n).symm

/-- Evaluated real exponential generating series sum
$\sum_{n=0}^{\infty} a_n \frac{x^n}{n!} = \frac{-2\log(1 - x)}{2 - x}$ for
$\lvert x \rvert < 1$. -/
theorem tsum_seqA_div_factorial {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (seqA n : ℝ) * x ^ n / (n.factorial : ℝ)) =
      -2 * Real.log (1 - x) / (2 - x) :=
  (hasSum_seqA_div_factorial hx).tsum_eq

/-- Power series expansion of $x \mapsto \frac{-2\log(1 - x)}{2 - x}$ on the open unit ball
around $0$. -/
theorem hasFPowerSeriesOnBall_seqA :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ -2 * Real.log (1 - x) / (2 - x))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (seqA n : ℝ) / (n.factorial : ℝ)) 0 1 where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hxr : |(r : ℝ)| < 1 := by
      rw [abs_of_nonneg r.coe_nonneg]
      exact hr1
    have hsum := (hasSum_seqA_div_factorial hxr).summable
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ (hsum.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (seqA n : ℝ) / (n.factorial : ℝ))]
    ring
  r_pos := zero_lt_one
  hasSum {y} hy := by
    have hy1 : |y| < 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
      exact hy
    rw [zero_add]
    refine (hasSum_seqA_div_factorial hy1).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring

/-- Power series expansion of $x \mapsto \frac{-2\log(1 - x)}{2 - x}$ at $0$. -/
theorem hasFPowerSeriesAt_seqA :
    HasFPowerSeriesAt (fun x : ℝ ↦ -2 * Real.log (1 - x) / (2 - x))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (seqA n : ℝ) / (n.factorial : ℝ)) 0 :=
  hasFPowerSeriesOnBall_seqA.hasFPowerSeriesAt

/-! ### Composition with the Genocchi EGF and signed Stirling expansion of $a_n$ -/

/-- Algebraic factorization $\frac{-2\log(1 - x)}{2 - x} =
-\frac{2\log(1 - x)}{\exp(\log(1 - x)) + 1}$ for $x < 1$. -/
theorem neg_two_mul_log_div_two_sub_eq {x : ℝ} (hx : x < 1) :
    -2 * Real.log (1 - x) / (2 - x) =
      -(2 * Real.log (1 - x) / (Real.exp (Real.log (1 - x)) + 1)) := by
  rw [Real.exp_log (sub_pos.mpr hx)]
  ring

/-- Formal composition identity $A(X) = -G(\log(1 - X))$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem seqAEgf_eq_neg_subst_genocchi :
    seqAEgf ℚ =
      -(PowerSeries.genocchi ℚ).subst (PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)) := by
  let L : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)
  have hL_const : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [L]
  have hL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL_const
  have h_exp_L : (PowerSeries.exp ℚ).subst L = 1 - PowerSeries.X := by
    have hmX : PowerSeries.HasSubst ((-1 : ℚ) • PowerSeries.X : PowerSeries ℚ) :=
      PowerSeries.HasSubst.smul_X' (-1 : ℚ)
    dsimp [L]
    rw [PowerSeries.rescale_eq_subst,
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hmX (PowerSeries.exp ℚ),
      PowerSeries.subst_exp_log ℚ, PowerSeries.subst_add hmX,
      ← PowerSeries.coe_substAlgHom hmX, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hmX, neg_one_smul, ← sub_eq_add_neg]
  have hsub := congr_arg (PowerSeries.substAlgHom hL) exp_add_one_mul_genocchi_rat
  rw [map_mul, map_add, map_one, map_nsmul, PowerSeries.coe_substAlgHom, h_exp_L,
    PowerSeries.subst_X hL] at hsub
  have hfun : (2 - PowerSeries.X) * (-(PowerSeries.genocchi ℚ).subst L) = -(2 • L) := by
    have h1 : (1 - PowerSeries.X + 1) * (PowerSeries.genocchi ℚ).subst L = 2 • L := hsub
    calc
      (2 - PowerSeries.X) * (-(PowerSeries.genocchi ℚ).subst L)
          = -((1 - PowerSeries.X + 1) * (PowerSeries.genocchi ℚ).subst L) := by ring
      _ = -(2 • L) := by rw [h1]
  have h2X : (2 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h0 := congr_arg PowerSeries.constantCoeff h
    rw [map_sub, map_ofNat, PowerSeries.constantCoeff_X, sub_zero, map_zero] at h0
    norm_num at h0
  exact mul_left_cancel₀ h2X ((two_sub_X_mul_seqAEgf ℚ).trans hfun.symm)

/-- Signed Stirling expansion $a_n = (-1)^{n - 1} \sum_{k=0}^{n} G_k s(n, k)$ over
$\mathbb{Q}$. -/
theorem seqA_rat_eq_signed_sum_genocchi_mul_signedStirlingFirst (n : ℕ) :
    (seqA n : ℚ) =
      (-1 : ℚ) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range (n + 1), genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ) := by
  let L : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)
  have hL_const : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [L]
  have hL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL_const
  have hc := congr_arg (PowerSeries.coeff n) seqAEgf_eq_neg_subst_genocchi
  rw [coeff_seqAEgf, map_neg, PowerSeries.coeff_subst' hL] at hc
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
    PowerSeries.coeff_genocchi] at hc
  have hL_pow : ∀ k : ℕ,
      PowerSeries.coeff n (L ^ k) =
        (-1 : ℚ) ^ n * (k.factorial : ℚ) *
          ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) := by
    intro k
    have hpow : L ^ k = PowerSeries.rescale (-1 : ℚ) ((PowerSeries.log ℚ) ^ k) := by
      simp [L, map_pow]
    rw [hpow, PowerSeries.coeff_rescale, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
      map_smul, PowerSeries.coeff_stirlingFirstPow]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    ring
  have hterm : ∀ k : ℕ,
      genocchiNumber k / (k.factorial : ℚ) * PowerSeries.coeff n (L ^ k) =
        (-1 : ℚ) ^ n *
          (genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ)) / (n.factorial : ℚ) := by
    intro k
    rw [hL_pow k]
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  simp_rw [hterm] at hc
  have hsupp :
      Function.support (fun k : ℕ ↦
          (-1 : ℚ) ^ n * (genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ)) /
            (n.factorial : ℚ)) ⊆
        Finset.range (n + 1) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnk
    have hlt : n < k := by omega
    simp [Nat.signedStirlingFirst_eq_zero_of_lt hlt] at hk
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hc
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congr_arg (· * (n.factorial : ℚ)) hc
  rw [div_mul_cancel₀ _ hfac_ne] at hmul
  have hsum_simp :
      -(∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ n * (genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ)) /
            (n.factorial : ℚ)) *
          (n.factorial : ℚ) =
        (-((-1 : ℚ) ^ n)) *
          ∑ k ∈ Finset.range (n + 1), genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ) := by
    rw [neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_cancel₀ _ hfac_ne]
    ring
  have hsign : (-((-1 : ℚ) ^ n)) = (-1 : ℚ) ^ ((n : ℤ) - 1) := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_natCast, zpow_one]
    ring
  rw [hmul, hsum_simp, hsign]

/-- Signed Stirling expansion $a_n = (-1)^{n - 1} \sum_{k=0}^{n} G_k s(n, k)$ over
$\mathbb{R}$. -/
theorem seqA_real_eq_signed_sum_genocchi_mul_signedStirlingFirst (n : ℕ) :
    (seqA n : ℝ) =
      (-1 : ℝ) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range (n + 1), (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ) := by
  have h := congr_arg ((↑) : ℚ → ℝ) (seqA_rat_eq_signed_sum_genocchi_mul_signedStirlingFirst n)
  push_cast at h
  exact h

/-! ### Stirling linear inversion -/

/-- Bidirectional Stirling linear inversion for real sequences:
$u_n = \sum_{k=0}^{n} v_k s(n, k)$ for all $n$ if and only if
$v_n = \sum_{k=0}^{n} u_k S(n, k)$ for all $n$. -/
theorem stirling_inversion_real_iff (u v : ℕ → ℝ) :
    (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), v k * (Nat.signedStirlingFirst n k : ℝ)) ↔
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), u k * (Nat.stirlingSecond n k : ℝ)) := by
  simpa only [zsmul_eq_mul, nsmul_eq_mul, mul_comm] using (Nat.stirling_inversion_iff u v).symm

/-- Bidirectional Stirling linear inversion for rational sequences:
$u_n = \sum_{k=0}^{n} v_k s(n, k)$ for all $n$ if and only if
$v_n = \sum_{k=0}^{n} u_k S(n, k)$ for all $n$. -/
theorem stirling_inversion_rat_iff (u v : ℕ → ℚ) :
    (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), v k * (Nat.signedStirlingFirst n k : ℚ)) ↔
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), u k * (Nat.stirlingSecond n k : ℚ)) := by
  simpa only [zsmul_eq_mul, nsmul_eq_mul, mul_comm] using (Nat.stirling_inversion_iff u v).symm

/-! ### Main Genocchi identity and integrality -/

/-- Inverted Genocchi--Stirling identity in terms of $a_k$:
$G_n = \sum_{k=0}^{n} (-1)^{k - 1} a_k S(n, k)$. -/
theorem genocchiNumber_eq_sum_seqA_mul_stirlingSecond (n : ℕ) :
    genocchiNumber n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ ((k : ℤ) - 1) * (seqA k : ℚ) * (Nat.stirlingSecond n k : ℚ) := by
  let u : ℕ → ℚ := fun k ↦ (-1 : ℚ) ^ ((k : ℤ) - 1) * (seqA k : ℚ)
  have hu : ∀ m : ℕ,
      u m = ∑ k ∈ Finset.range (m + 1), genocchiNumber k * (Nat.signedStirlingFirst m k : ℚ) := by
    intro m
    dsimp [u]
    rw [seqA_rat_eq_signed_sum_genocchi_mul_signedStirlingFirst m, ← mul_assoc, ← mul_zpow]
    norm_num
  exact (stirling_inversion_rat_iff u genocchiNumber).mp hu n

/-- Explicit double-sum identity for Genocchi numbers:
$G_n = \sum_{k=1}^{n} \sum_{\ell=1}^{k} (-1)^{k - 1} (\ell - 1)! (k - \ell)! S(n, k)$. -/
theorem genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond (n : ℕ) :
    genocchiNumber n =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ l ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (k - 1) * ((l - 1).factorial : ℚ) * ((k - l).factorial : ℚ) *
            (Nat.stirlingSecond n k : ℚ) := by
  rw [genocchiNumber_eq_sum_seqA_mul_stirlingSecond n, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [seqA_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  rw [Nat.succ_eq_add_one, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hexp : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast, seqA_eq_sum_Icc k, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_mul]
  ring

/-- Triangular product-index identity for Genocchi numbers:
$G_n = \sum_{1 \le \ell \le k \le n} (-1)^{k - 1} (\ell - 1)! (k - \ell)! S(n, k)$. -/
theorem genocchiNumber_eq_sum_triangle_factorial_mul_stirlingSecond (n : ℕ) :
    genocchiNumber n =
      ∑ lk ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun lk ↦ lk.1 ≤ lk.2),
        (-1 : ℚ) ^ (lk.2 - 1) * ((lk.1 - 1).factorial : ℚ) * ((lk.2 - lk.1).factorial : ℚ) *
          (Nat.stirlingSecond n lk.2 : ℚ) := by
  rw [genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond n, Finset.sum_filter,
    Finset.sum_product_right]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hsub : (Finset.Icc 1 n).filter (fun l ↦ l ≤ k) = Finset.Icc 1 k := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hsub]

/-- Explicit integer expression
$\sum_{k=1}^{n} \sum_{\ell=1}^{k} (-1)^{k - 1} (\ell - 1)! (k - \ell)! S(n, k) \in \mathbb{Z}$
representing the $n$-th Genocchi number $G_n$. -/
@[expose] def genocchiInt (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n,
    ∑ l ∈ Finset.Icc 1 k,
      (-1 : ℤ) ^ (k - 1) * ((l - 1).factorial : ℤ) * ((k - l).factorial : ℤ) *
        (Nat.stirlingSecond n k : ℤ)

/-- Definitional expansion of `genocchiInt`. -/
theorem genocchiInt_def (n : ℕ) :
    genocchiInt n =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ l ∈ Finset.Icc 1 k,
          (-1 : ℤ) ^ (k - 1) * ((l - 1).factorial : ℤ) * ((k - l).factorial : ℤ) *
            (Nat.stirlingSecond n k : ℤ) :=
  rfl

/-- Casting `genocchiInt n` to $\mathbb{Q}$ yields `genocchiNumber n`. -/
@[simp, grind =]
theorem cast_genocchiInt (n : ℕ) : (genocchiInt n : ℚ) = genocchiNumber n := by
  rw [genocchiInt_def, genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond]
  push_cast
  rfl

/-- Integrality of Genocchi numbers: for every $n \in \mathbb{N}$, there exists $z \in \mathbb{Z}$
with $(z : \mathbb{Q}) = G_n$. -/
theorem exists_int_eq_genocchiNumber (n : ℕ) : ∃ z : ℤ, (z : ℚ) = genocchiNumber n :=
  ⟨genocchiInt n, cast_genocchiInt n⟩

/-- The denominator of the rational number `genocchiNumber n` is $1$. -/
theorem genocchiNumber_den (n : ℕ) : (genocchiNumber n).den = 1 := by
  rw [← cast_genocchiInt n, Rat.den_intCast]

/-- Combined identity and integrality theorem for Genocchi numbers: $G_n$ equals the double
factorial-Stirling sum over $1 \le \ell \le k \le n$ and is an integer for every
$n \in \mathbb{N}$. -/
theorem genocchiNumber_identity_and_integrality (n : ℕ) :
    genocchiNumber n =
      (∑ k ∈ Finset.Icc 1 n,
        ∑ l ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (k - 1) * ((l - 1).factorial : ℚ) * ((k - l).factorial : ℚ) *
            (Nat.stirlingSecond n k : ℚ)) ∧
      ∃ z : ℤ, (z : ℚ) = genocchiNumber n :=
  ⟨genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond n, exists_int_eq_genocchiNumber n⟩

/-- Benchmark evaluation of the integer Genocchi representative at $n = 6$: $G_6 = -3$. -/
theorem genocchiInt_six : genocchiInt 6 = -3 := by
  have h : ((genocchiInt 6 : ℤ) : ℚ) = ((-3 : ℤ) : ℚ) := by
    rw [cast_genocchiInt, genocchiNumber_six]
    norm_num
  exact Int.cast_injective h

end Papers.arxiv_2204_12760
