module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Sharp
   Indistinguishability Bounds from Non-Uniform Approximations", lipics-stacs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2022_59.DiscreteChebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monomials in the Discrete Chebyshev Basis and Discrete Approximations

This module formalizes Sections 3, 4, and 5 of the paper:
- **Lemma 7** (`lemma7_exact`, `lemma7_bounds`): exact formula and polynomial-factor bounds for
  the leading coefficient $C$ of $x^k$ in the discrete Chebyshev basis with parameter $n$.
- **Corollary 8** (`corollary8_monomial_approx`, `corollary8_monomial_approx_sharp`): degree
  $\le k - 1$ discrete polynomial approximation to $x^k$ over $D_n^{\text{out}}$.
- **Lemma 10** (`lemma10_hardness_in`): lower bound $|C|$ on degree $\le k - 1$ approximation error
  to a degree-$k$ polynomial over $D_n^{\text{in}}$.
- **Lemma 11** (`lemma11_transfer_in_to_out`): transfer of approximation hardness from
  $D_n^{\text{in}}$ to $D_n^{\text{out}}$.
- **Corollary 9** (`corollary9_monomial_hardness`): exact lower bound
  $(2 n)^{-k} \sqrt{(n + k)! / (n - k)!}$ on degree $\le k - 1$ approximation error to $x^k$ over
  $D_n^{\text{out}}$.
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset Polynomial
open scoped BigOperators Nat

/-! ### Section 3: Lemma 7 (leading coefficient of $x^k$ in the discrete Chebyshev basis) -/

/-- The leading coefficient $C$ of $x^k$ in the discrete Chebyshev basis with parameter $n$. -/
@[expose] noncomputable def monomialGramCoeff (n k : ℕ) : ℝ :=
  gramInner n (X ^ k) (gramPoly n k)

lemma monomialGramCoeff_eq_gramInner (n k : ℕ) :
    monomialGramCoeff n k = gramInner n (X ^ k) (gramPoly n k) := rfl

/-- Equation (12): $C = 2^{-k} \prod_{i=0}^{k-1} \alpha_i^{-1}$. -/
theorem monomialGramCoeff_eq_prod_inv_alpha {n k : ℕ} (hk : k < n) :
    monomialGramCoeff n k = (1 / (2 : ℝ) ^ k) * ∏ i ∈ Finset.range k, (gramAlpha n i)⁻¹ := by
  rw [monomialGramCoeff, gramInner_eq_coeff_div_leadingCoeff hk (X ^ k) (by simp),
    coeff_X_pow_self]
  -- Prove `(gramPoly n k).leadingCoeff = 2^k * ∏ i ∈ range k, gramAlpha n i` by induction on `k`
  suffices hlc : (gramPoly n k).leadingCoeff =
      (2 : ℝ) ^ k * ∏ i ∈ Finset.range k, gramAlpha n i by
    rw [hlc, Finset.prod_inv_distrib]
    field_simp
  induction k with
  | zero =>
    rw [gramPoly_zero (by omega), leadingCoeff_one]
    simp
  | succ m ih =>
    have hm : m < n := by omega
    have hratio := gramPoly_leadingCoeff_ratio (n := n) (d := m + 1) (by omega) hk
    rw [Nat.add_sub_cancel] at hratio
    have hpos_m : (gramPoly n m).leadingCoeff ≠ 0 := (gramPoly_leadingCoeff_pos hm).ne'
    have hstep : (gramPoly n (m + 1)).leadingCoeff =
        2 * gramAlpha n m * (gramPoly n m).leadingCoeff := by
      exact (div_eq_iff hpos_m).mp hratio
    rw [hstep, ih hm, Finset.prod_range_succ, pow_succ]
    ring

/-- Exact closed form for `monomialGramCoeff n k` (for `k < n`):
$$C = \frac{1}{(2 n)^k} \sqrt{\frac{n - k}{n \cdot v_k}} \sqrt{\frac{(n + k)!}{(n - k)!}}.$$ -/
theorem lemma7_exact {n k : ℕ} (hk : k < n) :
    monomialGramCoeff n k =
      (1 / (2 * (n : ℝ)) ^ k) *
        Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
        Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by
  have hn : 0 < n := by omega
  have hpos_lhs : 0 < monomialGramCoeff n k := by
    rw [monomialGramCoeff, gramInner_eq_coeff_div_leadingCoeff hk (X ^ k) (by simp),
      coeff_X_pow_self]
    exact div_pos one_pos (gramPoly_leadingCoeff_pos hk)
  have hvpos : 0 < wallisInvProd k := wallisInvProd_pos k
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hpos_rhs : 0 < (1 / (2 * (n : ℝ)) ^ k) *
      Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
      Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by
    positivity
  have hsq : (monomialGramCoeff n k) ^ 2 =
      ((1 / (2 * (n : ℝ)) ^ k) *
        Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
        Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) ^ 2 := by
    rw [monomialGramCoeff, gramInner_eq_coeff_div_leadingCoeff hk (X ^ k) (by simp),
      coeff_X_pow_self, div_pow, one_pow, gramPoly_leadingCoeff_sq hk]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [wallisInvProd_eq_inv_wallis, Real.Wallis.W_eq_factorial_ratio]
    have hfac_sub : ((n - k)! : ℝ) = ((n - k : ℕ) : ℝ) * ((n - k - 1)! : ℝ) := by
      have h1 : n - k = (n - k - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.factorial_succ, Nat.cast_mul, ← h1]
    rw [hfac_sub]
    have h2n : ((2 * (n : ℝ)) ^ k) ^ 2 = (4 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have h24k : (2 : ℝ) ^ (4 * k) = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
      rw [show 4 * k = 2 * k + 2 * k by omega, pow_add, pow_mul]; norm_num
    have hn2k : (n : ℝ) ^ (2 * k + 1) = (n : ℝ) ^ (2 * k) * (n : ℝ) := pow_succ (n : ℝ) (2 * k)
    rw [div_pow, one_pow, h2n, h24k, hn2k]
    have hne1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((n + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : ((n - k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne6 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hne7 : ((n - k : ℕ) : ℝ) ≠ 0 := hnk_pos.ne'
    have hne8 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hne9 : (n : ℝ) ^ (2 * k) ≠ 0 := by positivity
    field_simp
  nlinarith [sq_nonneg (monomialGramCoeff n k -
    (1 / (2 * (n : ℝ)) ^ k) *
      Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
      Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)))]

/-- **Lemma 7**: For $k < n$, the leading coefficient $C$ of $x^k$ in the discrete Chebyshev
basis with parameter $n$ satisfies
$$\frac{1}{\sqrt{n}} \cdot \frac{1}{(2n)^k}\sqrt{\frac{(n+k)!}{(n-k)!}} \le C \le
  (2 k + 1) \cdot \frac{1}{(2n)^k}\sqrt{\frac{(n+k)!}{(n-k)!}}.$$ -/
theorem lemma7_bounds {n k : ℕ} (hk : k < n) :
    (1 / Real.sqrt (n : ℝ)) *
        ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) ≤
      monomialGramCoeff n k ∧
    monomialGramCoeff n k ≤
      (2 * (k : ℝ) + 1) *
        ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) := by
  rw [lemma7_exact hk]
  have hbase_nonneg : 0 ≤ (1 / (2 * (n : ℝ)) ^ k) *
      Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv_pos : 0 < wallisInvProd k := wallisInvProd_pos k
  have hv_le : wallisInvProd k ≤ 1 := claim20_le_one k
  have hnk_ge1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  constructor
  · have hlow : 1 / Real.sqrt (n : ℝ) ≤
        Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) := by
      rw [one_div, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
    calc
      (1 / Real.sqrt (n : ℝ)) *
          ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)))
        ≤ Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
          ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) :=
          mul_le_mul_of_nonneg_right hlow hbase_nonneg
      _ = (1 / (2 * (n : ℝ)) ^ k) *
          Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
          Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by ring
  · have hhigh : Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) ≤
        2 * (k : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [wallisInvProd_eq_prod]
      · have hclaim := claim20_lower hkpos
        have hstep : (n : ℝ) * ((3 : ℝ) / (4 * (k : ℝ) ^ 2)) ≤ (n : ℝ) * wallisInvProd k :=
          mul_le_mul_of_nonneg_left hclaim hn_pos.le
        have h34 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 * ((3 : ℝ) / (4 * (k : ℝ) ^ 2)) := by
          have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
          have h1 : (4 * (k : ℝ) ^ 2) / (3 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
            nlinarith
          have h2 : (0 : ℝ) < 3 / (4 * (k : ℝ) ^ 2) := by positivity
          calc
            (1 : ℝ) = ((4 * (k : ℝ) ^ 2) / 3) * (3 / (4 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ (2 * (k : ℝ) + 1) ^ 2 * (3 / (4 * (k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right h1 h2.le
        nlinarith [mul_le_mul_of_nonneg_left hstep (sq_nonneg (2 * (k : ℝ) + 1))]
    calc
      (1 / (2 * (n : ℝ)) ^ k) *
          Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
          Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))
        = Real.sqrt (((n - k : ℕ) : ℝ) / ((n : ℝ) * wallisInvProd k)) *
          ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) := by ring
      _ ≤ (2 * (k : ℝ) + 1) *
          ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) :=
          mul_le_mul_of_nonneg_right hhigh hbase_nonneg

/-! ### Section 4: Corollary 8 (discrete approximations for the monomial $x^k$) -/

/-- Sharp form of **Corollary 8**: for $1 \le k < n$, there exists a polynomial $q$ of degree
$< k$ approximating $x^k$ on $D_n^{\text{out}}$ with error at most
$$\frac{1}{(2 n)^k} \sqrt{\frac{n + k + 1}{v_k}} \sqrt{\frac{(n + k)!}{(n - k)!}}.$$ -/
theorem corollary8_monomial_approx_sharp {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ q : ℝ[X], q.natDegree < k ∧
      ∀ t ∈ gridOut n,
        |t ^ k - q.eval t| ≤
          (1 / (2 * (n : ℝ)) ^ k) *
            Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
            Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by
  have hn : 0 < n := by omega
  have hkn1 : k < n + 1 := by omega
  let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
  have hs_pos : 0 < s := by positivity
  let p_full : ℝ[X] := C (s ^ k) * X ^ k
  let p_trunc : ℝ[X] :=
    ∑ i ∈ Finset.range k, C (gramInner (n + 1) p_full (gramPoly (n + 1) i)) * gramPoly (n + 1) i
  let q : ℝ[X] := p_trunc.comp (C s⁻¹ * X)
  have hp_trunc_deg : p_trunc.natDegree < k := by
    have hle : p_trunc.natDegree ≤ k - 1 := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi => ?_⟩
      have hik : i < k := Finset.mem_range.mp hi
      exact (natDegree_C_mul_le _ _).trans (by rw [gramPoly_natDegree (by omega)]; omega)
    omega
  have hq_deg : q.natDegree < k := by
    refine lt_of_le_of_lt ?_ hp_trunc_deg
    rw [natDegree_comp]
    have hlin : (C s⁻¹ * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero hs_pos.ne')
    rw [hlin, mul_one]
  refine ⟨q, hq_deg, fun t ht => ?_⟩
  rw [gridOut_eq_image_gridIn hn, Finset.mem_image] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  have hx_eq : ((n + 1 : ℝ) / (n : ℝ)) * x = s * x := by simp [s]
  rw [hx_eq]
  have hp_full_deg : p_full.natDegree ≤ k := (natDegree_C_mul_le _ _).trans (by simp)
  have hexp := gramPoly_expansion hkn1 p_full hp_full_deg
  rw [Finset.sum_range_succ] at hexp
  have hdiff : p_full - p_trunc =
      C (gramInner (n + 1) p_full (gramPoly (n + 1) k)) * gramPoly (n + 1) k := by
    linear_combination hexp
  have hcoeff : gramInner (n + 1) p_full (gramPoly (n + 1) k) =
      s ^ k * monomialGramCoeff (n + 1) k := by
    rw [monomialGramCoeff, gramInner_C_mul_left]
  have heval : (s * x) ^ k - q.eval (s * x) =
      s ^ k * monomialGramCoeff (n + 1) k * (gramPoly (n + 1) k).eval x := by
    have hq_eval : q.eval (s * x) = p_trunc.eval x := by
      simp only [q, eval_comp, eval_mul, eval_C, eval_X]
      congr 1
      field_simp [hs_pos.ne']
    have hp_eval : p_full.eval x = (s * x) ^ k := by
      simp [p_full, mul_pow]
    have hsub := congrArg (fun r : ℝ[X] => r.eval x) hdiff
    simp only [eval_sub, eval_mul, eval_C] at hsub
    rw [hq_eval, ← hp_eval, hsub, hcoeff]
  rw [heval, abs_mul, abs_mul]
  have hgram_bnd : |(gramPoly (n + 1) k).eval x| ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    abs_eval_gramPoly_le_sqrt hkn1 hx
  have hm_nonneg : 0 ≤ monomialGramCoeff (n + 1) k := by
    rw [lemma7_exact hkn1]; positivity
  rw [abs_of_nonneg (pow_nonneg hs_pos.le k), abs_of_nonneg hm_nonneg]
  calc
    s ^ k * monomialGramCoeff (n + 1) k * |(gramPoly (n + 1) k).eval x|
        ≤ s ^ k * monomialGramCoeff (n + 1) k * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hgram_bnd (by positivity)
    _ = (1 / (2 * (n : ℝ)) ^ k) *
          Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
          Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by
          rw [lemma7_exact hkn1]
          have hsub1 : n + 1 - k = (n - k) + 1 := by omega
          have hadd1 : n + 1 + k = (n + k) + 1 := by omega
          have hfac_add : (((n + 1 + k)! : ℕ) : ℝ) =
              ((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) := by
            rw [hadd1, Nat.factorial_succ, Nat.cast_mul]
          have hfac_sub : (((n + 1 - k)! : ℕ) : ℝ) =
              ((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ) := by
            rw [hsub1, Nat.factorial_succ, Nat.cast_mul]
          rw [hfac_add, hfac_sub]
          have hs_cancel : s ^ k * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) =
              1 / (2 * (n : ℝ)) ^ k := by
            simp only [s, div_pow, mul_pow]
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
          have hsqrt_eq :
              Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
                Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
                  (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ))) *
                Real.sqrt ((n + 1 : ℕ) : ℝ) =
              Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
                Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by
            have hv := wallisInvProd_pos k
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
              ← Real.sqrt_mul (by positivity)]
            congr 1
            have hne1 : ((n + 1 - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 - k ≠ 0)
            have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne3 : wallisInvProd k ≠ 0 := hv.ne'
            have hne4 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp
          calc
            s ^ k * ((1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
                Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
                Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
                  (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ)))) *
                Real.sqrt ((n + 1 : ℕ) : ℝ)
              = (s ^ k * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k)) *
                (Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
                  Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
                    (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ))) *
                  Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
            _ = (1 / (2 * (n : ℝ)) ^ k) *
                (Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
                  Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) := by rw [hs_cancel, hsqrt_eq]
            _ = _ := by ring

/-- **Corollary 8**: For $1 \le k < n$, there exists a polynomial $q$ of degree at most $k - 1$
approximating $x^k$ over $D_n^{\text{out}}$ with error
$\le e (2 k + 1) \sqrt{n + 1} (2 (n + 1))^{-k} \sqrt{(n + k + 1)! / (n - k + 1)!}$. -/
theorem corollary8_monomial_approx {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ q : ℝ[X], q.natDegree ≤ k - 1 ∧
      ∀ t ∈ gridOut n,
        |t ^ k - q.eval t| ≤
          Real.exp 1 * (2 * (k : ℝ) + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
            (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
            Real.sqrt (((n + k + 1)! : ℝ) / ((n - k + 1)! : ℝ)) := by
  obtain ⟨q, hq_deg, hq_err⟩ := corollary8_monomial_approx_sharp hk1 hkn
  refine ⟨q, by omega, fun t ht => (hq_err t ht).trans ?_⟩
  have hn : 0 < n := by omega
  have hv_pos : 0 < wallisInvProd k := wallisInvProd_pos k
  have hv_lo : (3 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ wallisInvProd k := claim20_lower hk1
  have h1 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ k ≤ Real.exp 1 := by
    have hstep : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      have h := Real.add_one_le_exp (1 / (n : ℝ))
      have heq : 1 / (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        push_cast; field_simp; ring
      linarith
    calc
      (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ k ≤ (Real.exp (1 / (n : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) hstep k
      _ = Real.exp ((k : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_one_div, div_le_one (by exact_mod_cast hn)]
        exact_mod_cast hkn.le
  have h2 : 1 / (2 * (n : ℝ)) ^ k =
      (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ k * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) := by
    rw [div_pow, mul_pow, mul_pow]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have h3 : Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
      Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) ≤
      (2 * (k : ℝ) + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
        Real.sqrt (((n + k + 1)! : ℝ) / ((n - k + 1)! : ℝ)) := by
    have hfac_add : ((n + k + 1)! : ℝ) = ((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_sub : ((n - k + 1)! : ℝ) = ((n - k + 1 : ℕ) : ℝ) * ((n - k)! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_add, hfac_sub]
    have hnk1_le : ((n - k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - k + 1 ≤ n + 1)
    have hinv_v : 1 / wallisInvProd k ≤ (2 * (k : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ hv_pos]
      have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h43 : (4 * (k : ℝ) ^ 2) / 3 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
      calc
        (1 : ℝ) = (4 * (k : ℝ) ^ 2 / 3) * (3 / (4 * (k : ℝ) ^ 2)) := by field_simp
        _ ≤ (2 * (k : ℝ) + 1) ^ 2 * wallisInvProd k :=
          mul_le_mul h43 hv_lo (by positivity) (by positivity)
    rw [← Real.sqrt_mul (by positivity)]
    have hrhs_eq :
        (2 * (k : ℝ) + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
          Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
            (((n - k + 1 : ℕ) : ℝ) * ((n - k)! : ℝ))) =
        Real.sqrt ((2 * (k : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) *
          (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
            (((n - k + 1 : ℕ) : ℝ) * ((n - k)! : ℝ)))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [hrhs_eq]
    refine Real.sqrt_le_sqrt ?_
    have hne_nk1 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
    have hratio_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ) :=
      (one_le_div hne_nk1).mpr hnk1_le
    have hcomb : 1 / wallisInvProd k ≤
        (2 * (k : ℝ) + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) := by
      calc
        1 / wallisInvProd k ≤ (2 * (k : ℝ) + 1) ^ 2 := hinv_v
        _ = (2 * (k : ℝ) + 1) ^ 2 * 1 := by ring
        _ ≤ (2 * (k : ℝ) + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_ge1 (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (show (0 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) / ((n - k)! : ℝ) by positivity)
    refine le_trans (le_of_eq ?_) (hmul.trans (le_of_eq ?_))
    · ring
    · ring
  rw [h2]
  calc
    (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ k * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
        Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
        Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))
      = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ k * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
        (Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
          Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) := by ring
    _ ≤ Real.exp 1 * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
        ((2 * (k : ℝ) + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
          Real.sqrt (((n + k + 1)! : ℝ) / ((n - k + 1)! : ℝ))) := by
        refine mul_le_mul ?_ h3 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-! ### Section 5: Lemmas 10, 11, and Corollary 9 (hardness of discrete approximations) -/

/-- **Lemma 10**: Let $p$ be a polynomial of degree $\le k < n$ with degree-$k$ discrete Chebyshev
coefficient $C = (p, \phi_k)$. Then any polynomial $q$ of degree $< k$ has approximation error
at least $|C|$ at some point $t \in D_n^{\text{in}}$. -/
theorem lemma10_hardness_in {n k : ℕ} (hk : k < n) (p q : ℝ[X])
    (hp : p.natDegree ≤ k) (hq : q.natDegree < k) :
    ∃ t ∈ gridIn n, |gramInner n p (gramPoly n k)| ≤ |p.eval t - q.eval t| := by
  have hn : 0 < n := by omega
  have hne : (gridIn n).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := card_gridIn hn
    rw [h, Finset.card_empty] at this
    omega
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image (gridIn n) (fun t => |p.eval t - q.eval t|) hne
  refine ⟨t₀, ht₀, ?_⟩
  have hr_deg : (p - q).natDegree ≤ k := by simpa using natDegree_sub_le_of_le hp hq.le
  have hexp := gramPoly_expansion hk (p - q) hr_deg
  have hparseval :
      gramInner n (p - q) (p - q) =
        ∑ d ∈ Finset.range (k + 1), (gramInner n (p - q) (gramPoly n d)) ^ 2 := by
    conv_lhs => arg 2; rw [hexp]
    rw [gramInner_sum_left]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [gramInner_C_mul_left, gramInner_comm n (gramPoly n d), sq]
  have hck : gramInner n (p - q) (gramPoly n k) = gramInner n p (gramPoly n k) := by
    rw [gramInner_sub_left, gramInner_comm n q,
      gramInner_gramPoly_eq_zero_of_natDegree_lt hk q hq, sub_zero]
  have hlb_sq : (gramInner n p (gramPoly n k)) ^ 2 ≤ gramInner n (p - q) (p - q) := by
    rw [hparseval, ← hck]
    exact Finset.single_le_sum
      (f := fun d => gramInner n (p - q) (gramPoly n d) ^ 2)
      (fun d _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hub_sq : gramInner n (p - q) (p - q) ≤ |p.eval t₀ - q.eval t₀| ^ 2 := by
    rw [gramInner_eq_avg]
    have hsum : ∑ x ∈ gridIn n, (p - q).eval x * (p - q).eval x ≤
        ∑ _x ∈ gridIn n, |p.eval t₀ - q.eval t₀| ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [eval_sub, ← sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (p.eval x - q.eval x), hmax x hx]) (hmax x hx)
    rw [Finset.sum_const, card_gridIn hn, nsmul_eq_mul] at hsum
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    calc
      (1 / (n : ℝ)) * ∑ x ∈ gridIn n, (p - q).eval x * (p - q).eval x
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * |p.eval t₀ - q.eval t₀| ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = |p.eval t₀ - q.eval t₀| ^ 2 := by field_simp
  have hsq : |gramInner n p (gramPoly n k)| ^ 2 ≤ |p.eval t₀ - q.eval t₀| ^ 2 := by
    rw [sq_abs]
    exact hlb_sq.trans hub_sq
  nlinarith [abs_nonneg (gramInner n p (gramPoly n k)), abs_nonneg (p.eval t₀ - q.eval t₀)]

private lemma coeff_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- Helper: for any polynomial $p$ of degree $\le k$ ($k \ge 1$) and any shift $c$, the difference
$p(X) - p(X + c)$ has degree $< k$. -/
private lemma natDegree_sub_comp_X_add_C_lt {k : ℕ} (hk : 1 ≤ k) (p : ℝ[X])
    (hp : p.natDegree ≤ k) (c : ℝ) :
    (p - p.comp (X + C c)).natDegree < k := by
  have hle : (p - p.comp (X + C c)).natDegree ≤ k - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hmk : k ≤ m := by omega
    rw [coeff_sub]
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · have hcomp : (p.comp (X + C c)).coeff k = p.coeff k := by
        have hsum : p.comp (X + C c) =
            ∑ i ∈ Finset.range (p.natDegree + 1), (C (p.coeff i) * X ^ i).comp (X + C c) := by
          conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
          exact Polynomial.sum_comp _ _ _
        rw [hsum, coeff_finset_sum']
        have hlin : ∀ i ∈ Finset.range (p.natDegree + 1),
            ((C (p.coeff i) * X ^ i).comp (X + C c)).coeff k =
              if i = k then p.coeff k else 0 := by
          intro i hi
          have hi_le : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp
          rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
          rcases eq_or_lt_of_le hi_le with heq | hilt
          · subst heq
            simp only [↓reduceIte]
            have hmon : ((X + C c : ℝ[X]) ^ i).Monic := (monic_X_add_C c).pow i
            have hdeg : ((X + C c : ℝ[X]) ^ i).natDegree = i := by
              rw [natDegree_pow, natDegree_X_add_C, mul_one]
            have hlc : ((X + C c : ℝ[X]) ^ i).coeff i = ((X + C c : ℝ[X]) ^ i).leadingCoeff := by
              rw [leadingCoeff, hdeg]
            rw [hlc, hmon.leadingCoeff, mul_one]
          · simp only [hilt.ne, ↓reduceIte]
            have hdeg : ((X + C c : ℝ[X]) ^ i).natDegree = i := by
              rw [natDegree_pow, natDegree_X_add_C, mul_one]
            have h0 : ((X + C c : ℝ[X]) ^ i).coeff k = 0 :=
              coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hilt)
            rw [h0, mul_zero]
        rw [Finset.sum_congr rfl hlin]
        by_cases hmem : k ∈ Finset.range (p.natDegree + 1)
        · rw [Finset.sum_ite_eq' _ k]; simp [hmem]
        · rw [Finset.sum_ite_eq' _ k]
          simp only [hmem, ↓reduceIte]
          have hlt_p : p.natDegree < k := by
            rw [Finset.mem_range] at hmem; omega
          exact (coeff_eq_zero_of_natDegree_lt hlt_p).symm
      rw [hcomp, sub_self]
    · have hdeg_comp : (p.comp (X + C c)).natDegree ≤ k := by
        rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hp
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_comp hlt), sub_self]
  omega

/-- **Lemma 11**: Hardness of polynomial approximation transfers from $D_n^{\text{in}}$ to
$D_n^{\text{out}}$. If every degree $< k$ polynomial $q$ has $\max_{t \in D_n^{\text{in}}}
|p(t) - q(t)| \ge \epsilon$, then every degree $< k$ polynomial $q'$ has
$\max_{t \in D_n^{\text{out}}} |p(t) - q'(t)| \ge \epsilon$. -/
theorem lemma11_transfer_in_to_out {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (p : ℝ[X])
    (hp : p.natDegree ≤ k) {ε : ℝ}
    (hin : ∀ q : ℝ[X], q.natDegree < k → ∃ t ∈ gridIn n, ε ≤ |p.eval t - q.eval t|) :
    ∀ q' : ℝ[X], q'.natDegree < k → ∃ t ∈ gridOut n, ε ≤ |p.eval t - q'.eval t| := by
  intro q' hq'
  by_contra hcontra
  push Not at hcontra
  let q : ℝ[X] := q'.comp (X + C (1 / (n : ℝ))) + (p - p.comp (X + C (1 / (n : ℝ))))
  have hq_deg : q.natDegree < k := by
    have h1 : (q'.comp (X + C (1 / (n : ℝ)))).natDegree < k := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hq'
    have h2 : (p - p.comp (X + C (1 / (n : ℝ)))).natDegree < k :=
      natDegree_sub_comp_X_add_C_lt hk p hp (1 / (n : ℝ))
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)
  obtain ⟨t, ht, hterr⟩ := hin q hq_deg
  have ht_shift : t + 1 / (n : ℝ) ∈ gridOut n := by
    have hmem := gridIn_subset_shift_gridOut hn ht
    rw [Finset.mem_image] at hmem
    obtain ⟨x, hx, hxt⟩ := hmem
    have : t + 1 / (n : ℝ) = x := by linarith
    rwa [this]
  have hlt := hcontra (t + 1 / (n : ℝ)) ht_shift
  have heq : p.eval t - q.eval t = p.eval (t + 1 / (n : ℝ)) - q'.eval (t + 1 / (n : ℝ)) := by
    simp only [q, eval_add, eval_sub, eval_comp, eval_X, eval_C]
    ring
  rw [heq] at hterr
  linarith

/-- **Corollary 9**: For $1 \le k < n$, any polynomial $q$ of degree at most $k - 1$ approximating
$x^k$ over $D_n^{\text{out}}$ must have pointwise error at least
$$(2 n)^{-k} \sqrt{\frac{(n + k)!}{(n - k)!}}.$$ -/
theorem corollary9_monomial_hardness {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (q : ℝ[X]) (hq : q.natDegree < k) :
    ∃ t ∈ gridOut n,
      (1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) ≤
        |t ^ k - q.eval t| := by
  have hn : 0 < n := by omega
  have hkn1 : k < n + 1 := by omega
  let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
  have hs_pos : 0 < s := by positivity
  let p_sc : ℝ[X] := C (s ^ k) * X ^ k
  let q_sc : ℝ[X] := q.comp (C s * X)
  have hp_deg : p_sc.natDegree ≤ k := (natDegree_C_mul_le _ _).trans (by simp)
  have hq_deg : q_sc.natDegree < k := by
    rw [natDegree_comp, natDegree_C_mul_X _ hs_pos.ne', mul_one]; exact hq
  obtain ⟨x, hx, hx_err⟩ := lemma10_hardness_in hkn1 p_sc q_sc hp_deg hq_deg
  have ht_mem : s * x ∈ gridOut n := by
    rw [gridOut_eq_image_gridIn hn, Finset.mem_image]
    exact ⟨x, hx, by simp [s]⟩
  refine ⟨s * x, ht_mem, ?_⟩
  have heval : |p_sc.eval x - q_sc.eval x| = |(s * x) ^ k - q.eval (s * x)| := by
    simp [p_sc, q_sc, eval_comp, mul_pow]
  rw [← heval]
  refine le_trans ?_ hx_err
  have hcoeff : gramInner (n + 1) p_sc (gramPoly (n + 1) k) =
      s ^ k * monomialGramCoeff (n + 1) k := by
    rw [monomialGramCoeff, gramInner_C_mul_left]
  rw [hcoeff, abs_of_nonneg (mul_nonneg (pow_nonneg hs_pos.le k)
    (by rw [lemma7_exact hkn1]; positivity))]
  rw [lemma7_exact hkn1]
  have hsub1 : n + 1 - k = (n - k) + 1 := by omega
  have hadd1 : n + 1 + k = (n + k) + 1 := by omega
  have hfac_add : (((n + 1 + k)! : ℕ) : ℝ) = ((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) := by
    rw [hadd1, Nat.factorial_succ, Nat.cast_mul]
  have hfac_sub : (((n + 1 - k)! : ℕ) : ℝ) = ((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ) := by
    rw [hsub1, Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_add, hfac_sub]
  have hs_cancel : s ^ k * (1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) = 1 / (2 * (n : ℝ)) ^ k := by
    simp only [s, div_pow, mul_pow]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hv_pos : 0 < wallisInvProd k := wallisInvProd_pos k
  have hv_le : wallisInvProd k ≤ 1 := claim20_le_one k
  have hfactor_ge1 : (1 : ℝ) ≤
      Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow,
      le_div_iff₀ (by positivity), one_mul]
    have hnk : ((n + 1 : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + k + 1)
    nlinarith
  have hsqrt_id :
      Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
        Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
          (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ))) =
      Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
        Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    have hne1 : ((n + 1 - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 - k ≠ 0)
    have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : wallisInvProd k ≠ 0 := hv_pos.ne'
    have hne4 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  calc
    (1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))
      = (1 / (2 * (n : ℝ)) ^ k) * (1 * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) := by ring
    _ ≤ (1 / (2 * (n : ℝ)) ^ k) *
          (Real.sqrt (((n + k + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
            Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hfactor_ge1 (Real.sqrt_nonneg _)
    _ = s ^ k * ((1 / (2 * ((n + 1 : ℕ) : ℝ)) ^ k) *
          Real.sqrt (((n + 1 - k : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * wallisInvProd k)) *
          Real.sqrt (((n + k + 1 : ℕ) : ℝ) * ((n + k)! : ℝ) /
            (((n + 1 - k : ℕ) : ℝ) * ((n - k)! : ℝ)))) := by
        rw [← hsqrt_id, ← hs_cancel]; ring

end Papers.lipics_stacs_2022_59
