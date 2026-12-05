module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.LyapunovPhi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Scaling and Recursive Procedure for Lyapunov Operator $\varphi$-Functions

This module formalizes the addition/scaling identities for $\varphi$-functions, the exact
scaling-and-recursive sequence, the truncated Taylor polynomials $T_m^{(l)}$, $T_{j,m}^{(l)}$,
and $T_{0,m}^{(l)}$, and Algorithm 1 (`\label{alg2.1}`) of `arXiv:2212.02408`.

## Main declarations

- `phiSeries_add_smul_cleared` and `phiSeries_add_smul`: the general $\varphi$-function
  addition identity `\label{2.1}`.
- `muCoeff` and `lyapunovPhi_nsmul_succ`: the integer-scaling recurrence `\label{2.2}` and
  `\label{2.3}`.
- `exactC`, `exactPhi`, and `exactPhi_self`: exact recursive evaluation of
  $\varphi_l(\mathcal{L}_A)[Q]$ via scaled operators $\mathcal{L}_{A_s}$ (`\label{2.3b}`,
  `\label{2.4}`).
- `taylorPhi`, `taylorPhiRec`, and `taylorExp`: truncated Taylor polynomials `\label{2.5}`,
  `\label{2.6}`, `\label{2.7}`, together with the degree characterization
  `taylorPhiRec_eq_taylorPhi` and polynomial remainder identity
  `taylorExp_eq_pow_mul_taylorPhiRec`.
- `alg1B`, `alg1C`, `alg1Phi`, and `alg1Solve`: the scaling-and-recursive approximation
  algorithm (`\label{alg2.1}`).

## Source correspondence

- `arXiv:2212.02408v2`, Section 2.1 (`\label{sec:2.1}`): Equations `\label{2.1}`, `\label{2.2}`,
  `\label{2.3}`, `\label{2.3b}`, `\label{2.4}`, `\label{2.5}`, `\label{2.6}`, `\label{2.7}`,
  and the scaling-and-recursive procedure (`\label{alg2.1}`).
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix
open NumericalAnalysis

section AdditionIdentity

private lemma choose_cast_eq_div (n k : ℕ) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h1 : ((n.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h2 : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  exact eq_div_of_mul_eq h2 h1

private lemma binom_coeff_add_pow (l n : ℕ) (a b : ℝ) :
    (a + b) ^ l * ((a + b) ^ n / ((n + l).factorial : ℝ)) =
      ∑ r ∈ Finset.range (n + 1),
        (a ^ (r + l) / ((r + l).factorial : ℝ)) * (b ^ (n - r) / ((n - r).factorial : ℝ)) +
      ∑ j ∈ Finset.Icc 1 l,
        (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) *
          (b ^ n / ((n + j).factorial : ℝ)) := by
  have h1 : (a + b) ^ l * ((a + b) ^ n / ((n + l).factorial : ℝ)) =
      (a + b) ^ (n + l) / ((n + l).factorial : ℝ) := by
    rw [← mul_div_assoc, ← pow_add, add_comm l n]
  rw [h1, add_pow, Finset.sum_div]
  have hsplit : Finset.range (n + l + 1) =
      Finset.range l ∪ Finset.Ico l (n + l + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le l) (by omega)]
  have hdisj : Disjoint (Finset.range l) (Finset.Ico l (n + l + 1)) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 l (n + l + 1)
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  · refine Finset.sum_bij (fun k _ ↦ k - l) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨r + l, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hkl : k - l + l = k := Nat.sub_add_cancel hk.1
      have hsub : n + l - k = n - (k - l) := by omega
      rw [hkl, hsub, choose_cast_eq_div (n + l) k (by omega), hsub]
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h1_ne : ((k - l).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - l))
      have h2_ne : ((n - (k - l)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (k - l)))
      field_simp [hk_ne, h1_ne, h2_ne]
  · refine Finset.sum_bij (fun p _ ↦ l - p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_range] at hp₁ hp₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨l - j, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro p hp
      rw [Finset.mem_range] at hp
      have hlp : l - (l - p) = p := Nat.sub_sub_self (Nat.le_of_lt hp)
      have hsub : n + l - p = n + (l - p) := by omega
      rw [hlp, hsub, choose_cast_eq_div (n + l) p (by omega), hsub]
      have hnl_ne : ((n + l).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + l))
      have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have h2_ne : ((n + (l - p)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + (l - p)))
      have hpow : b ^ (n + (l - p)) = b ^ (l - p) * b ^ n := by
        rw [add_comm, pow_add]
      rw [hpow]
      field_simp [hnl_ne, hp_ne, h2_ne]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private lemma norm_pow_le_max_one (x : 𝔸) (k : ℕ) :
    ‖x ^ k‖ ≤ max 1 ‖(1 : 𝔸)‖ * ‖x‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      ‖x ^ k * x‖ ≤ ‖x ^ k‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ (max 1 ‖(1 : 𝔸)‖ * ‖x‖ ^ k) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = max 1 ‖(1 : 𝔸)‖ * (‖x‖ ^ k * ‖x‖) := by ring

omit [CompleteSpace 𝔸] in
private lemma summable_norm_phiSeries_real (j : ℕ) (c : ℝ) (L : 𝔸) :
    Summable fun k : ℕ ↦ ‖(((k + j).factorial : ℝ)⁻¹) • ((c • L) ^ k)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((Real.summable_pow_div_factorial ‖c • L‖).mul_left (max 1 ‖(1 : 𝔸)‖))
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  have hfac : (k.factorial : ℝ) ≤ ((k + j).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right k j))
  calc
    ‖(c • L) ^ k‖ / ((k + j).factorial : ℝ)
      ≤ (max 1 ‖(1 : 𝔸)‖ * ‖c • L‖ ^ k) / ((k + j).factorial : ℝ) :=
        div_le_div_of_nonneg_right (norm_pow_le_max_one _ _) (Nat.cast_nonneg _)
    _ ≤ (max 1 ‖(1 : 𝔸)‖ * ‖c • L‖ ^ k) / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg (norm_nonneg _) _))
          (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
    _ = max 1 ‖(1 : 𝔸)‖ * (‖c • L‖ ^ k / (k.factorial : ℝ)) := by ring

private lemma hasSum_exp_mul_phiSeries_term (l : ℕ) (a b : ℝ) (L : 𝔸) :
    HasSum
      (fun n : ℕ ↦ (∑ r ∈ Finset.range (n + 1),
        (a ^ (r + l) / ((r + l).factorial : ℝ)) *
          (b ^ (n - r) / ((n - r).factorial : ℝ))) • (L ^ n))
      ((a ^ l) • (NormedSpace.exp (b • L) * phiSeries l (a • L))) := by
  let g : ℕ → 𝔸 := fun q ↦ (b ^ q / (q.factorial : ℝ)) • (L ^ q)
  let f : ℕ → 𝔸 := fun r ↦ (a ^ r / ((r + l).factorial : ℝ)) • (L ^ r)
  have hg : Summable fun q : ℕ ↦ ‖g q‖ := by
    refine (summable_norm_phiSeries_real 0 b L).congr fun q ↦ ?_
    dsimp [g]
    rw [smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
  have hf : Summable fun r : ℕ ↦ ‖f r‖ := by
    refine (summable_norm_phiSeries_real l a L).congr fun r ↦ ?_
    dsimp [f]
    rw [smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
  have htsum_g : (∑' q : ℕ, g q) = NormedSpace.exp (b • L) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun q ↦ ?_
    dsimp [g]
    rw [smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
  have htsum_f : (∑' r : ℕ, f r) = phiSeries l (a • L) := by
    rw [phiSeries_eq_tsum ℝ l (a • L)]
    refine tsum_congr fun r ↦ ?_
    dsimp [f]
    rw [smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
  have hprod := hasSum_sum_range_mul_of_summable_norm hg hf
  rw [htsum_g, htsum_f] at hprod
  refine (hprod.const_smul (a ^ l)).congr_fun fun n ↦ ?_
  rw [← Finset.sum_range_reflect (fun r ↦ g r * f (n - r)) (n + 1),
    Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : n + 1 - 1 - r = n - r := by omega
  have hsub2 : n - (n - r) = r := Nat.sub_sub_self hrn
  rw [hsub, hsub2]
  dsimp [f, g]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_smul, ← pow_add,
    Nat.sub_add_cancel hrn]
  congr 1
  rw [pow_add]
  ring

/-- Cleared-denominator addition/scaling identity for entire $\varphi$-functions (`\label{2.1}`):
$(a + b)^l \varphi_l((a + b) L) =
  a^l e^{b L} \varphi_l(a L) + \sum_{j=1}^l \frac{a^{l-j} b^j}{(l-j)!} \varphi_j(b L)$. -/
theorem phiSeries_add_smul_cleared (l : ℕ) (a b : ℝ) (L : 𝔸) :
    ((a + b) ^ l) • phiSeries l ((a + b) • L) =
      (a ^ l) • (NormedSpace.exp (b • L) * phiSeries l (a • L)) +
        ∑ j ∈ Finset.Icc 1 l,
          (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) • phiSeries j (b • L) := by
  have hLHS : HasSum
      (fun n : ℕ ↦ (((a + b) ^ l) * (((n + l).factorial : ℝ)⁻¹ * (a + b) ^ n)) • (L ^ n))
      (((a + b) ^ l) • phiSeries l ((a + b) • L)) := by
    have h0 : HasSum (fun n : ℕ ↦ (((n + l).factorial : ℝ)⁻¹) • (((a + b) • L) ^ n))
        (phiSeries l ((a + b) • L)) := by
      rw [phiSeries_eq_tsum ℝ l ((a + b) • L)]
      exact (summable_norm_phiSeries_real l (a + b) L).of_norm.hasSum
    refine (h0.const_smul ((a + b) ^ l)).congr_fun fun n ↦ ?_
    rw [smul_pow, smul_smul, smul_smul]
    ring_nf
  have hTerm1 := hasSum_exp_mul_phiSeries_term l a b L
  have hEachJ : ∀ j ∈ Finset.Icc 1 l, HasSum
      (fun n : ℕ ↦ ((a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) *
        (b ^ n / ((n + j).factorial : ℝ))) • (L ^ n))
      ((a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) • phiSeries j (b • L)) := by
    intro j _
    have h0 : HasSum (fun n : ℕ ↦ (b ^ n / ((n + j).factorial : ℝ)) • (L ^ n))
        (phiSeries j (b • L)) := by
      rw [phiSeries_eq_tsum ℝ j (b • L)]
      refine ((summable_norm_phiSeries_real j b L).of_norm.hasSum).congr_fun fun n ↦ ?_
      rw [smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
    refine (h0.const_smul (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ))).congr_fun fun n ↦ ?_
    rw [smul_smul]
  have hTerm2 : HasSum
      (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 l,
        (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) *
          (b ^ n / ((n + j).factorial : ℝ))) • (L ^ n))
      (∑ j ∈ Finset.Icc 1 l,
        (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) • phiSeries j (b • L)) := by
    refine (hasSum_sum hEachJ).congr_fun fun n ↦ ?_
    rw [Finset.sum_smul]
  have hRHS := hTerm1.add hTerm2
  have hfun :
      (fun n : ℕ ↦ (((a + b) ^ l) * (((n + l).factorial : ℝ)⁻¹ * (a + b) ^ n)) • (L ^ n)) =
      (fun n : ℕ ↦
        (∑ r ∈ Finset.range (n + 1),
          (a ^ (r + l) / ((r + l).factorial : ℝ)) *
            (b ^ (n - r) / ((n - r).factorial : ℝ))) • (L ^ n) +
        (∑ j ∈ Finset.Icc 1 l,
          (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) *
            (b ^ n / ((n + j).factorial : ℝ))) • (L ^ n)) := by
    ext n
    rw [← add_smul]
    congr 1
    have hb := binom_coeff_add_pow l n a b
    rw [div_eq_inv_mul] at hb
    exact hb
  rw [hfun] at hLHS
  exact hLHS.unique hRHS

/-- Equation `\label{2.1}`: addition/scaling formula for $\varphi_l((a + b) L)$ when
$a + b \ne 0$. -/
theorem phiSeries_add_smul (l : ℕ) {a b : ℝ} (hab : a + b ≠ 0) (L : 𝔸) :
    phiSeries l ((a + b) • L) =
      (((a + b) ^ l)⁻¹) •
        ((a ^ l) • (NormedSpace.exp (b • L) * phiSeries l (a • L)) +
          ∑ j ∈ Finset.Icc 1 l,
            (a ^ (l - j) * b ^ j / ((l - j).factorial : ℝ)) • phiSeries j (b • L)) := by
  rw [← phiSeries_add_smul_cleared, smul_smul, inv_mul_cancel₀ (pow_ne_zero l hab), one_smul]

end AdditionIdentity

section ScalingRecurrence

/-- Scaling recurrence coefficients $\mu_{k,j}^{(l)} = (1 - \frac{1}{k})^{l-j} (\frac{1}{k})^j
\frac{1}{(l-j)!}$ from Equation `\label{2.3}`. -/
@[expose]
noncomputable def muCoeff (l k j : ℕ) : ℝ :=
  (1 - (k : ℝ)⁻¹) ^ (l - j) * ((k : ℝ)⁻¹) ^ j * (((l - j).factorial : ℝ)⁻¹)

theorem muCoeff_def (l k j : ℕ) :
    muCoeff l k j =
      (1 - (k : ℝ)⁻¹) ^ (l - j) * ((k : ℝ)⁻¹) ^ j * (((l - j).factorial : ℝ)⁻¹) := rfl

variable {n : Type*} [Fintype n]

/-- Equation `\label{2.2}`: recurrence relating $\varphi_l(k \mathcal{L}_A)$ and
$\varphi_l((k-1)\mathcal{L}_A)$ for $k \ge 1$. -/
theorem lyapunovPhi_nsmul_succ (l : ℕ) {k : ℕ} (hk : 1 ≤ k) (A : Matrix n n ℝ) :
    lyapunovPhi l ((k : ℝ) • A) =
      ((1 - (k : ℝ)⁻¹) ^ l) •
          (NormedSpace.exp (lyapunovCLM A) * lyapunovPhi l (((k - 1 : ℕ) : ℝ) • A)) +
        ∑ j ∈ Finset.Icc 1 l, muCoeff l k j • lyapunovPhi j A := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
  have hab : (((k - 1 : ℕ) : ℝ) + 1) ≠ 0 := hsum ▸ hk_ne
  have h1 := phiSeries_add_smul l hab (lyapunovCLM A)
  rw [hsum, one_smul] at h1
  have hdiv : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (k : ℝ)⁻¹ := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_div, div_self hk_ne, one_div]
  simp only [lyapunovPhi_def, lyapunovCLM_smul]
  rw [h1, smul_add, smul_smul, mul_comm (((k : ℝ) ^ l)⁻¹),
    ← div_eq_mul_inv (((k - 1 : ℕ) : ℝ) ^ l) ((k : ℝ) ^ l), ← div_pow, hdiv, Finset.smul_sum]
  refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
  rw [smul_smul, muCoeff_def]
  congr 1
  have hpow : ((k : ℝ) ^ l)⁻¹ = ((k : ℝ)⁻¹) ^ (l - j) * ((k : ℝ)⁻¹) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjl, inv_pow]
  have h1' : ((k : ℝ)⁻¹) ^ (l - j) * ((k - 1 : ℕ) : ℝ) ^ (l - j) =
      (1 - (k : ℝ)⁻¹) ^ (l - j) := by
    rw [← mul_pow, inv_mul_eq_div, hdiv]
  rw [one_pow, mul_one, div_eq_mul_inv _ ((l - j).factorial : ℝ), hpow]
  calc
    ((k : ℝ)⁻¹) ^ (l - j) * ((k : ℝ)⁻¹) ^ j *
        (((k - 1 : ℕ) : ℝ) ^ (l - j) * (((l - j).factorial : ℝ)⁻¹))
      = (((k : ℝ)⁻¹) ^ (l - j) * ((k - 1 : ℕ) : ℝ) ^ (l - j)) *
          ((k : ℝ)⁻¹) ^ j * (((l - j).factorial : ℝ)⁻¹) := by ring
    _ = (1 - (k : ℝ)⁻¹) ^ (l - j) * ((k : ℝ)⁻¹) ^ j * (((l - j).factorial : ℝ)⁻¹) := by
        rw [h1']

/-- Exact right-hand side forcing terms $C_k^{(l)}$ in Equation `\label{2.3b}`. -/
@[expose]
noncomputable def exactC (l : ℕ) (A Q : Matrix n n ℝ) (s k : ℕ) : Matrix n n ℝ :=
  ∑ j ∈ Finset.Icc 1 l, muCoeff l k j • lyapunovPhiApply j ((s : ℝ)⁻¹ • A) Q

/-- Exact scaling-and-recursive sequence $\Phi_k^{(l)}$ in Equations `\label{2.3b}` and
`\label{2.4}`. -/
@[expose]
noncomputable def exactPhi (l : ℕ) (A Q : Matrix n n ℝ) (s : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | 1 => lyapunovPhiApply l ((s : ℝ)⁻¹ • A) Q
  | k + 2 =>
      ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
          lyapunovPhiApply 0 ((s : ℝ)⁻¹ • A) (exactPhi l A Q s (k + 1)) +
        exactC l A Q s (k + 2)

@[simp]
theorem exactPhi_one (l : ℕ) (A Q : Matrix n n ℝ) (s : ℕ) :
    exactPhi l A Q s 1 = lyapunovPhiApply l ((s : ℝ)⁻¹ • A) Q := rfl

theorem exactPhi_succ_succ (l : ℕ) (A Q : Matrix n n ℝ) (s k : ℕ) :
    exactPhi l A Q s (k + 2) =
      ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
          lyapunovPhiApply 0 ((s : ℝ)⁻¹ • A) (exactPhi l A Q s (k + 1)) +
        exactC l A Q s (k + 2) := rfl

/-- Exactness of the scaling-and-recursive sequence: for every $k \ge 1$,
$\Phi_k^{(l)} = \varphi_l(k \mathcal{L}_{A_s})[Q]$. -/
theorem exactPhi_eq (l : ℕ) (A Q : Matrix n n ℝ) (s : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    exactPhi l A Q s k = lyapunovPhiApply l ((k : ℝ) • ((s : ℝ)⁻¹ • A)) Q := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [exactPhi_one]
    | succ k =>
      rw [exactPhi_succ_succ, ih (by omega)]
      apply (matrixEuclideanEquiv n).injective
      have h := congr_arg (fun T ↦ T (matrixEuclideanEquiv n Q))
        (lyapunovPhi_nsmul_succ l (by omega : 1 ≤ k + 2) ((s : ℝ)⁻¹ • A))
      simp only [add_apply, smul_apply, sum_apply, mul_apply_eq_comp] at h
      rw [matrixEuclideanEquiv_lyapunovPhiApply, h, map_add, map_smul,
        matrixEuclideanEquiv_lyapunovPhiApply, exactC, map_sum]
      congr 1
      · simp [lyapunovPhiApply_def, lyapunovPhi_zero]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, matrixEuclideanEquiv_lyapunovPhiApply]

/-- Recovering $\varphi_l(\mathcal{L}_A)[Q]$ at step $k = s$ (`\label{2.4}`). -/
theorem exactPhi_self (l : ℕ) (A Q : Matrix n n ℝ) {s : ℕ} (hs : 1 ≤ s) :
    exactPhi l A Q s s = lyapunovPhiApply l A Q := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exactPhi_eq l A Q s hs, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]

end ScalingRecurrence

section TruncatedTaylor

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- Order-$m$ truncated Taylor polynomial $T_m^{(l)}(L) = \sum_{k=0}^m \frac{1}{(k+l)!} L^k$
from Equation `\label{2.5}`. -/
@[expose]
noncomputable def taylorPhi (l m : ℕ) (L : 𝔸) : 𝔸 :=
  ∑ k ∈ Finset.range (m + 1), (((k + l).factorial : ℝ)⁻¹) • (L ^ k)

/-- Downward-indexed auxiliary recurrence for $T_{l - d, m}^{(l)}(L)$. -/
@[expose]
noncomputable def taylorPhiDown (l m : ℕ) : ℕ → 𝔸 → 𝔸
  | 0, L => taylorPhi l m L
  | d + 1, L => L * taylorPhiDown l m d L + ((((l - (d + 1)).factorial : ℝ)⁻¹)) • (1 : 𝔸)

/-- Recursive truncated Taylor polynomials $T_{j,m}^{(l)}(L)$ from Equation `\label{2.6}`. -/
@[expose]
noncomputable def taylorPhiRec (l m j : ℕ) (L : 𝔸) : 𝔸 :=
  taylorPhiDown l m (l - j) L

/-- Order-$(m+l)$ truncated exponential polynomial
$T_{0,m}^{(l)}(L) = \sum_{k=0}^{m+l} \frac{1}{k!} L^k$ from Equation `\label{2.7}`. -/
@[expose]
noncomputable def taylorExp (l m : ℕ) (L : 𝔸) : 𝔸 :=
  ∑ k ∈ Finset.range (m + l + 1), ((k.factorial : ℝ)⁻¹) • (L ^ k)

@[simp]
theorem taylorPhiRec_self (l m : ℕ) (L : 𝔸) :
    taylorPhiRec l m l L = taylorPhi l m L := by
  simp [taylorPhiRec, taylorPhiDown]

theorem taylorPhiRec_step (l m : ℕ) {j : ℕ} (hj : j < l) (L : 𝔸) :
    taylorPhiRec l m j L =
      L * taylorPhiRec l m (j + 1) L + ((j.factorial : ℝ)⁻¹) • (1 : 𝔸) := by
  have h1 : l - j = (l - (j + 1)) + 1 := by omega
  have h2 : l - ((l - (j + 1)) + 1) = j := by omega
  simp only [taylorPhiRec, h1, taylorPhiDown, h2]

/-- Degree characterization (Section 2.1, line 292):
$T_{j,m}^{(l)}(L)$ equals the degree-$(m + l - j)$ truncated Taylor polynomial of $\varphi_j(L)$. -/
theorem taylorPhiRec_eq_taylorPhi (l m : ℕ) {j : ℕ} (hj : j ≤ l) (L : 𝔸) :
    taylorPhiRec l m j L = taylorPhi j (m + l - j) L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d generalizing j with
  | zero =>
    simp
  | succ d ih =>
    have hlt : j < j + (d + 1) := by omega
    have heq : j + (d + 1) = (j + 1) + d := by omega
    rw [taylorPhiRec_step (j + (d + 1)) m hlt L, heq, ih (j := j + 1) (Nat.le_add_right _ _)]
    have hidx : m + (j + 1 + d) - (j + 1) + 1 = m + (j + 1 + d) - j := by omega
    have hrhs : taylorPhi j (m + (j + 1 + d) - j) L =
        (∑ k ∈ Finset.range (m + (j + 1 + d) - j),
          ((((k + 1) + j).factorial : ℝ)⁻¹) • (L ^ (k + 1))) +
          ((j.factorial : ℝ)⁻¹) • (1 : 𝔸) := by
      rw [taylorPhi, Finset.sum_range_succ', pow_zero, zero_add]
    rw [hrhs, taylorPhi, Finset.mul_sum, hidx]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl
    rw [Algebra.mul_smul_comm, ← pow_succ', show k + (j + 1) = k + 1 + j by omega]

/-- Identification $T_{0,m}^{(l)}(L) = T_{0, m+l}^{(0)}(L)$ (`\label{2.7}`). -/
theorem taylorPhiRec_zero (l m : ℕ) (L : 𝔸) :
    taylorPhiRec l m 0 L = taylorExp l m L := by
  rw [taylorPhiRec_eq_taylorPhi l m (Nat.zero_le l) L, taylorPhi, taylorExp, Nat.sub_zero]
  simp only [Nat.add_zero]

/-- Algebraic relation connecting $T_{0,m}^{(l)}(L)$ and $T_{i,m}^{(l)}(L)$ (`\label{2.13}`
cleared of denominators):
$T_{0,m}^{(l)}(L) = L^i T_{i,m}^{(l)}(L) + \sum_{j=0}^{i-1} \frac{1}{j!} L^j$. -/
theorem taylorExp_eq_pow_mul_taylorPhiRec (l m : ℕ) {i : ℕ} (hi : i ≤ l) (L : 𝔸) :
    taylorExp l m L =
      L ^ i * taylorPhiRec l m i L +
        ∑ j ∈ Finset.range i, ((j.factorial : ℝ)⁻¹) • (L ^ j) := by
  induction i with
  | zero =>
    simp [taylorPhiRec_zero]
  | succ i ih =>
    rw [ih (Nat.le_of_succ_le hi), taylorPhiRec_step l m (Nat.lt_of_succ_le hi) L,
      mul_add, ← mul_assoc, ← pow_succ, Algebra.mul_smul_comm, mul_one,
      Finset.sum_range_succ]
    abel

end TruncatedTaylor

section Algorithm1

variable {n : Type*} [Fintype n]

/-- Matrices $B_j = T_{j,m}^{(l)}(\mathcal{L}_{A_s})[Q]$ in Algorithm 1 (`\label{alg2.1}`). -/
@[expose]
noncomputable def alg1B (l m s : ℕ) (A Q : Matrix n n ℝ) (j : ℕ) : Matrix n n ℝ :=
  (matrixEuclideanEquiv n).symm
    (taylorPhiRec l m j (lyapunovCLM ((s : ℝ)⁻¹ • A)) (matrixEuclideanEquiv n Q))

/-- Forcing matrices $C_k^{(l)} = \sum_{j=1}^l \mu_{k,j}^{(l)} B_j$ in Algorithm 1
(`\label{alg2.1}`, line 12). -/
@[expose]
noncomputable def alg1C (l m s : ℕ) (A Q : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  ∑ j ∈ Finset.Icc 1 l, muCoeff l k j • alg1B l m s A Q j

/-- Recursive iterates $\Phi_k^{(l)}$ in Algorithm 1 (`\label{alg2.1}`, lines 8–14). -/
@[expose]
noncomputable def alg1Phi (l m s : ℕ) (A Q : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | 1 => alg1B l m s A Q l
  | k + 2 =>
      ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
          ((matrixEuclideanEquiv n).symm
            (taylorExp l m (lyapunovCLM ((s : ℝ)⁻¹ • A))
              (matrixEuclideanEquiv n (alg1Phi l m s A Q (k + 1))))) +
        alg1C l m s A Q (k + 2)

/-- Output $\Phi_s^{(l)}$ of Algorithm 1 (`\label{alg2.1}`). -/
@[expose]
noncomputable def alg1Solve (l m s : ℕ) (A Q : Matrix n n ℝ) : Matrix n n ℝ :=
  alg1Phi l m s A Q s

@[simp]
theorem alg1Phi_one (l m s : ℕ) (A Q : Matrix n n ℝ) :
    alg1Phi l m s A Q 1 = alg1B l m s A Q l := rfl

theorem alg1Phi_succ_succ (l m s : ℕ) (A Q : Matrix n n ℝ) (k : ℕ) :
    alg1Phi l m s A Q (k + 2) =
      ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
          ((matrixEuclideanEquiv n).symm
            (taylorExp l m (lyapunovCLM ((s : ℝ)⁻¹ • A))
              (matrixEuclideanEquiv n (alg1Phi l m s A Q (k + 1))))) +
        alg1C l m s A Q (k + 2) := rfl

/-- When $s = 1$, Algorithm 1 returns $B_l = T_m^{(l)}(\mathcal{L}_A)[Q]$. -/
theorem alg1Solve_one (l m : ℕ) (A Q : Matrix n n ℝ) :
    alg1Solve l m 1 A Q = alg1B l m 1 A Q l := rfl

/-- Recurrence relation satisfied by $B_j$ in lines 5–7 of Algorithm 1 (`\label{alg2.1}`). -/
theorem alg1B_step (l m s : ℕ) (A Q : Matrix n n ℝ) {j : ℕ} (hj : j < l) :
    alg1B l m s A Q j =
      lyapunovLinearMap ((s : ℝ)⁻¹ • A) (alg1B l m s A Q (j + 1)) +
        ((j.factorial : ℝ)⁻¹) • Q := by
  apply (matrixEuclideanEquiv n).injective
  simp only [alg1B, LinearEquiv.apply_symm_apply, taylorPhiRec_step l m hj,
    add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_add, map_smul,
    lyapunovCLM_apply]

end Algorithm1

end Papers.arxiv_2212_02408
