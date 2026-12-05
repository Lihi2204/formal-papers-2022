module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas PD Sawaya, Joonsuk Huh, "Improved
   resource-tunable near-term quantum algorithms for transition probabilities, with applications
   in physics and variational quantum linear algebra", arXiv:2206.14213,
   https://arxiv.org/abs/2206.14213, DOI: https://doi.org/10.1002/qute.202300042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.NumericalAnalysis.RichardsonExtrapolation
public import Papers.arxiv_2206_14213.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Matrix Exponential Products, Trotterization, and Symmetrized Even Series (`arXiv:2206.14213`)

Shared analytical foundation for both **NOTraP-HD** (Section 3.2--3.3) and **NOTraP-T**
(Section 3.4) of Nicolas PD Sawaya and Joonsuk Huh (`arXiv:2206.14213`):

- Unitarity of Hermitian exponentials `exp (∓ i τ A)` and 1st-order Suzuki--Trotter products
  `∏_k exp (-i τ dot G_k)`.
- Globally convergent Cauchy-convolution power series `expProdCoeff` for any finite product of
  matrix exponentials, yielding simultaneously the quantitative and asymptotic 1st-order
  Suzuki--Trotter error bound `‖exp(-i τ dot A) - Ũ(τ)‖ = O(τ²)` (`main.tex:414`) and exact
  all-orders even power series `symmEvenCoeff` for symmetrized transition probabilities
  `|⟨acute a | U(τ) | grave b⟩|² + |⟨acute a | U(-τ) | grave b⟩|²`.
- Unified arbitrary-order truncation `evenSeries_truncation_isBigO` and bridge
  `evenSeries_richardsonCombine_isBigO` to `PaperLib.NumericalAnalysis.RichardsonExtrapolation`.

## Main definitions

- `trotterFirstOrder`: 1st-order Suzuki--Trotter product `∏_k exp (-i τ dot G_k)`.
- `expProdCoeff`: Cauchy-product power-series coefficients for `∏_k exp (τ • B_k)`.
- `symmEvenCoeff`: even-order Taylor coefficients of `|⟨acute a | U(τ) | grave b⟩|² +
  |⟨acute a | U(-τ) | grave b⟩|²`.

## Main results

- `exp_neg_I_smul_mem_unitaryGroup`, `exp_pos_I_smul_mem_unitaryGroup`,
  `trotterFirstOrder_mem_unitaryGroup`.
- `hasSum_expProdCoeff`, `norm_exp_sub_trotterFirstOrder_le`, `trotterFirstOrder_sub_exp_isBigO`.
- `hasSum_symmTransProb`, `evenSeries_truncation_isBigO`, `evenSeries_richardsonCombine_isBigO`.
-/

public section

namespace Papers.arxiv_2206_14213

open Asymptotics Complex Filter Matrix NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Topology

/-! ### Unitarity of Hermitian Exponentials and Trotter Products -/

section MatrixExpUnitarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian matrix `A` and real `τ`, `exp (-i τ A)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    NormedSpace.exp ((-Complex.I * (τ : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  set M : Matrix ι ι ℂ := (-Complex.I * (τ : ℂ)) • A
  have hMconj : Mᴴ = -M := by
    rw [Matrix.conjTranspose_smul, hA.eq, ← neg_smul]
    congr 1
    simp [Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hMconj,
    ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl M)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- For a Hermitian matrix `A` and real `τ`, `exp (+i τ A)` is unitary. -/
theorem exp_pos_I_smul_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ := by
  have h := exp_neg_I_smul_mem_unitaryGroup hA (-τ)
  simpa using h

/-- First-order Suzuki--Trotter product `Ũ(τ) = ∏_k exp (-i τ dot G_k)` for a list of
Hermitian terms `Gs` (`main.tex:414`). -/
noncomputable def trotterFirstOrder (Gs : List (Matrix ι ι ℂ)) (τ : ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Gs.map fun G ↦ NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp G)).prod

/-- The 1st-order Suzuki--Trotter product of Hermitian terms is unitary for all `τ : ℝ`. -/
theorem trotterFirstOrder_mem_unitaryGroup {Gs : List (Matrix ι ι ℂ)}
    (hGs : ∀ G ∈ Gs, G.IsHermitian) (τ : ℝ) :
    trotterFirstOrder Gs τ ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  unfold trotterFirstOrder
  induction Gs with
  | nil => exact (Matrix.unitaryGroup (Bool × ι) ℂ).one_mem
  | cons G rest ih =>
    simp only [List.map_cons, List.prod_cons]
    refine (Matrix.unitaryGroup (Bool × ι) ℂ).mul_mem ?_ ?_
    · exact exp_neg_I_smul_mem_unitaryGroup (dotOp_isHermitian (hGs G (by simp))) τ
    · exact ih fun H hH ↦ hGs H (by simp [hH])

/-- Two-factor specialization of `trotterFirstOrder`. -/
theorem trotterFirstOrder_two (Gu Gv : Matrix ι ι ℂ) (τ : ℝ) :
    trotterFirstOrder [Gu, Gv] τ =
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gu) *
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gv) := by
  simp [trotterFirstOrder]

end MatrixExpUnitarity

/-! ### Power-Series Expansion of Products of Matrix Exponentials -/

section ExpProdSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Power-series coefficients `D_n` of `∏_k exp (τ • B_k) = ∑_{n=0}^∞ τ^n • D_n`, defined
recursively by Cauchy convolution over the list `Bs`. -/
noncomputable def expProdCoeff : List (Matrix ι ι ℂ) → ℕ → Matrix ι ι ℂ
  | [], n => if n = 0 then 1 else 0
  | B :: Bs, n =>
      ∑ j ∈ Finset.range (n + 1), (((j.factorial : ℂ)⁻¹ • B ^ j) * expProdCoeff Bs (n - j))

/-- The constant (`n = 0`) coefficient of `expProdCoeff Bs` is the identity matrix. -/
@[simp]
theorem expProdCoeff_zero (Bs : List (Matrix ι ι ℂ)) :
    expProdCoeff Bs 0 = 1 := by
  induction Bs with
  | nil => simp [expProdCoeff]
  | cons B rest ih => simp [expProdCoeff, ih]

/-- The linear (`n = 1`) coefficient of `expProdCoeff Bs` is the sum `Bs.sum`. -/
@[simp]
theorem expProdCoeff_one (Bs : List (Matrix ι ι ℂ)) :
    expProdCoeff Bs 1 = Bs.sum := by
  induction Bs with
  | nil => simp [expProdCoeff]
  | cons B rest ih =>
    simp [expProdCoeff, Finset.sum_range_succ, ih, add_comm]

/-- Singleton list: `expProdCoeff [B] n = (n ! : ℂ)⁻¹ • B ^ n`. -/
theorem expProdCoeff_singleton (B : Matrix ι ι ℂ) (n : ℕ) :
    expProdCoeff [B] n = (n.factorial : ℂ)⁻¹ • B ^ n := by
  simp only [expProdCoeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    have hsub : n - j ≠ 0 := by
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    simp [hsub]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Operator-norm factorial bound: `‖expProdCoeff Bs n‖ ≤ (∑_{B ∈ Bs} ‖B‖)^n / n!`. -/
theorem norm_expProdCoeff_le (Bs : List (Matrix ι ι ℂ)) (n : ℕ) :
    ‖expProdCoeff Bs n‖ ≤ (Bs.map fun B ↦ ‖B‖).sum ^ n / (n.factorial : ℝ) := by
  induction Bs generalizing n with
  | nil =>
    cases n with
    | zero =>
      simpa [expProdCoeff] using (Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ))
    | succ k =>
      simp [expProdCoeff]
  | cons B rest ih =>
    simp only [expProdCoeff, List.map_cons, List.sum_cons]
    set S : ℝ := (rest.map fun M ↦ ‖M‖).sum
    have hS : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨M, _, rfl⟩
      exact norm_nonneg M
    have hpow : ∀ j : ℕ, ‖B ^ j‖ ≤ ‖B‖ ^ j := by
      intro j
      cases j with
      | zero => simpa using (Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ))
      | succ k => exact norm_pow_le' B (Nat.succ_pos k)
    calc ‖∑ j ∈ Finset.range (n + 1), (((j.factorial : ℂ)⁻¹ • B ^ j) * expProdCoeff rest (n - j))‖
        ≤ ∑ j ∈ Finset.range (n + 1),
            ‖(((j.factorial : ℂ)⁻¹ • B ^ j) * expProdCoeff rest (n - j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            ((‖B‖ ^ j / (j.factorial : ℝ)) * (S ^ (n - j) / ((n - j).factorial : ℝ))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : ‖(j.factorial : ℂ)⁻¹ • B ^ j‖ ≤ ‖B‖ ^ j / (j.factorial : ℝ) := by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (hpow j) (by positivity)
          calc ‖(((j.factorial : ℂ)⁻¹ • B ^ j) * expProdCoeff rest (n - j))‖
              ≤ ‖(j.factorial : ℂ)⁻¹ • B ^ j‖ * ‖expProdCoeff rest (n - j)‖ :=
                norm_mul_le _ _
            _ ≤ (‖B‖ ^ j / (j.factorial : ℝ)) * (S ^ (n - j) / ((n - j).factorial : ℝ)) :=
                mul_le_mul h1 (ih (n - j)) (norm_nonneg _) (by positivity)
      _ = (‖B‖ + S) ^ n / (n.factorial : ℝ) := by
          rw [add_pow, Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hfac : ((n.choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
              (n.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
          have hjpos : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hnjpos : ((n - j).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
          have hnpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [hjpos, hnjpos, hnpos]
          rw [← hfac]
          ring

/-- Absolute summability of `n ↦ ‖(τ : ℂ) ^ n • expProdCoeff Bs n‖` for every `τ : ℝ`. -/
theorem summable_norm_expProdCoeff (Bs : List (Matrix ι ι ℂ)) (τ : ℝ) :
    Summable fun n : ℕ ↦ ‖(τ : ℂ) ^ n • expProdCoeff Bs n‖ := by
  set S : ℝ := (Bs.map fun B ↦ ‖B‖).sum
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (|τ| * S))
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_expProdCoeff_le Bs n) (pow_nonneg (abs_nonneg τ) n)

/-- Exact globally convergent power series for any finite product of matrix exponentials:
`∑_{n=0}^∞ τ^n • expProdCoeff Bs n = ∏_{B ∈ Bs} exp (τ • B)`. -/
theorem hasSum_expProdCoeff (Bs : List (Matrix ι ι ℂ)) (τ : ℝ) :
    HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff Bs n)
      ((Bs.map fun B ↦ NormedSpace.exp ((τ : ℂ) • B)).prod) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  induction Bs with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    have h0 : (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff ([] : List (Matrix ι ι ℂ)) n) =
        fun n ↦ if n = 0 then (1 : Matrix ι ι ℂ) else 0 := by
      ext n i j
      cases n <;> simp [expProdCoeff]
    rw [h0]
    exact hasSum_ite_eq 0 (1 : Matrix ι ι ℂ)
  | cons B rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hexp_eq : NormedSpace.exp ((τ : ℂ) • B) =
        ∑' j : ℕ, (τ : ℂ) ^ j • ((j.factorial : ℂ)⁻¹ • B ^ j) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      dsimp only
      congr 1
      ext j
      rw [smul_pow, smul_smul, smul_smul, mul_comm]
    have hf_norm : Summable fun j : ℕ ↦ ‖(τ : ℂ) ^ j • ((j.factorial : ℂ)⁻¹ • B ^ j)‖ := by
      simpa [expProdCoeff_singleton] using summable_norm_expProdCoeff [B] τ
    have hg_norm : Summable fun n : ℕ ↦ ‖(τ : ℂ) ^ n • expProdCoeff rest n‖ :=
      summable_norm_expProdCoeff rest τ
    have hmul := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [← hexp_eq, ih.tsum_eq] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    simp only [expProdCoeff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, smul_smul, smul_smul]
    congr 1
    calc (τ : ℂ) ^ n * (j.factorial : ℂ)⁻¹
        = ((τ : ℂ) ^ (n - j) * (τ : ℂ) ^ j) * (j.factorial : ℂ)⁻¹ := by
            rw [← pow_add, Nat.sub_add_cancel hle]
      _ = (τ : ℂ) ^ (n - j) * (τ : ℂ) ^ j * (j.factorial : ℂ)⁻¹ := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Helper: mapping `(-i) • dotOp` over a list sums to `(-i) • dotOp Gs.sum`. -/
theorem sum_map_neg_I_dotOp (Gs : List (Matrix ι ι ℂ)) :
    (Gs.map fun G ↦ (-Complex.I) • dotOp G).sum = (-Complex.I) • dotOp Gs.sum := by
  induction Gs with
  | nil => simp [dotOp_zero]
  | cons G rest ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih, dotOp_add, smul_add]

/-- Helper: `trotterFirstOrder Gs τ` equals the exponential product of `Gs.map (-i • dotOp ·)`. -/
theorem trotterFirstOrder_eq_prod_exp (Gs : List (Matrix ι ι ℂ)) (τ : ℝ) :
    trotterFirstOrder Gs τ =
      ((Gs.map fun G ↦ (-Complex.I) • dotOp G).map fun B ↦ NormedSpace.exp ((τ : ℂ) • B)).prod := by
  unfold trotterFirstOrder
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun G _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_smul, mul_comm]

/-- **First-order Suzuki--Trotter quantitative norm bound** (`main.tex:414`):
for any list of matrices `Gs` and `|τ| ≤ 1`,
`‖exp (-i τ dot (Gs.sum)) - trotterFirstOrder Gs τ‖ ≤ 2 * exp (∑ ‖G‖) * τ²`. -/
theorem norm_exp_sub_trotterFirstOrder_le (Gs : List (Matrix ι ι ℂ)) {τ : ℝ} (hτ : |τ| ≤ 1) :
    ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gs.sum) - trotterFirstOrder Gs τ‖ ≤
      (2 * Real.exp (Gs.map fun G ↦ ‖G‖).sum) * τ ^ 2 := by
  set Bs : List (Matrix (Bool × ι) (Bool × ι) ℂ) := Gs.map fun G ↦ (-Complex.I) • dotOp G
  have hBsum : Bs.sum = (-Complex.I) • dotOp Gs.sum := sum_map_neg_I_dotOp Gs
  have hBnorm : (Bs.map fun B ↦ ‖B‖).sum = (Gs.map fun G ↦ ‖G‖).sum := by
    simp only [Bs, List.map_map]
    congr 1
    refine List.map_congr_left fun G _ ↦ ?_
    simp [norm_smul, norm_dotOp]
  have h1 : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff [Bs.sum] n)
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gs.sum)) := by
    have h := hasSum_expProdCoeff [Bs.sum] τ
    simp only [List.map_singleton, List.prod_singleton] at h
    convert h using 2
    rw [hBsum, smul_smul, mul_comm]
  have h2 : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff Bs n) (trotterFirstOrder Gs τ) := by
    rw [trotterFirstOrder_eq_prod_exp]
    exact hasSum_expProdCoeff Bs τ
  have hdiff : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • (expProdCoeff [Bs.sum] n - expProdCoeff Bs n))
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gs.sum) - trotterFirstOrder Gs τ) := by
    simpa [smul_sub] using h1.sub h2
  have hnorm_sum_bs : ‖Bs.sum‖ ≤ (Bs.map fun B ↦ ‖B‖).sum := by
    induction Bs with
    | nil => simp
    | cons B rest ih =>
      simp only [List.sum_cons, List.map_cons]
      exact le_trans (norm_add_le _ _) (add_le_add_right ih _)
  set S : ℝ := (Gs.map fun G ↦ ‖G‖).sum
  have hS : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨G, _, rfl⟩
    exact norm_nonneg G
  have hterm : ∀ n : ℕ,
      ‖(τ : ℂ) ^ n • (expProdCoeff [Bs.sum] n - expProdCoeff Bs n)‖ ≤
        (2 * τ ^ 2) * (S ^ n / (n.factorial : ℝ)) := by
    intro n
    match n with
    | 0 =>
      rw [expProdCoeff_zero, expProdCoeff_zero, sub_self, smul_zero, norm_zero]
      positivity
    | 1 =>
      rw [expProdCoeff_one, expProdCoeff_one, List.sum_singleton, sub_self, smul_zero, norm_zero]
      positivity
    | k + 2 =>
      have h1le : ‖expProdCoeff [Bs.sum] (k + 2)‖ ≤ S ^ (k + 2) / ((k + 2).factorial : ℝ) := by
        refine le_trans (norm_expProdCoeff_le [Bs.sum] (k + 2)) ?_
        simp only [List.map_singleton, List.sum_singleton]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hBnorm ▸ hnorm_sum_bs) _) (by positivity)
      have h2le : ‖expProdCoeff Bs (k + 2)‖ ≤ S ^ (k + 2) / ((k + 2).factorial : ℝ) := by
        simpa [hBnorm] using norm_expProdCoeff_le Bs (k + 2)
      have htau : |τ| ^ (k + 2) ≤ τ ^ 2 := by
        rw [pow_add, pow_two, ← sq_abs]
        have hk : |τ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg τ) hτ
        nlinarith [sq_nonneg |τ|]
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc |τ| ^ (k + 2) * ‖expProdCoeff [Bs.sum] (k + 2) - expProdCoeff Bs (k + 2)‖
          ≤ τ ^ 2 * (‖expProdCoeff [Bs.sum] (k + 2)‖ + ‖expProdCoeff Bs (k + 2)‖) :=
            mul_le_mul htau (norm_sub_le _ _) (norm_nonneg _) (sq_nonneg τ)
        _ ≤ τ ^ 2 * (S ^ (k + 2) / ((k + 2).factorial : ℝ) +
              S ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1le h2le) (sq_nonneg τ)
        _ = (2 * τ ^ 2) * (S ^ (k + 2) / ((k + 2).factorial : ℝ)) := by ring
  have hs_rhs : HasSum (fun n : ℕ ↦ (2 * τ ^ 2) * (S ^ n / (n.factorial : ℝ)))
      ((2 * τ ^ 2) * Real.exp S) := by
    have hexp : ∑' n : ℕ, S ^ n / (n.factorial : ℝ) = Real.exp S := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← hexp]
    exact (Real.summable_pow_div_factorial S).hasSum.mul_left (2 * τ ^ 2)
  have hle := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    hs_rhs.summable)
  rw [hdiff.tsum_eq] at hle
  calc ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gs.sum) - trotterFirstOrder Gs τ‖
      ≤ ∑' n : ℕ, ‖(τ : ℂ) ^ n • (expProdCoeff [Bs.sum] n - expProdCoeff Bs n)‖ := hle
    _ ≤ ∑' n : ℕ, (2 * τ ^ 2) * (S ^ n / (n.factorial : ℝ)) :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs_rhs.summable)
          hs_rhs.summable
    _ = (2 * Real.exp S) * τ ^ 2 := by rw [hs_rhs.tsum_eq]; ring

/-- **First-order Suzuki--Trotter asymptotic error** (`main.tex:414`):
`‖exp (-i τ dot A) - Ũ(τ)‖ = O(τ²)` as `τ → 0`. -/
theorem trotterFirstOrder_sub_exp_isBigO (Gs : List (Matrix ι ι ℂ)) :
    (fun τ : ℝ ↦ NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gs.sum) -
      trotterFirstOrder Gs τ) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.exp (Gs.map fun G ↦ ‖G‖).sum, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  have habs : |τ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ
  have hle := norm_exp_sub_trotterFirstOrder_le Gs habs
  simpa [Real.norm_of_nonneg (sq_nonneg τ)] using hle

end ExpProdSeries

/-! ### Symmetrized Transition-Probability Even Power Series -/

section SymmEvenSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Even-order Taylor coefficients `K_{2m}` of the symmetrized transition probability
`f̃(τ) = |⟨acute a | U(τ) | grave b⟩|² + |⟨acute a | U(-τ) | grave b⟩|²` associated with a matrix
power series `U(τ) = ∑_n τ^n • D_n`. -/
noncomputable def symmEvenCoeff (a b : EuclideanSpace ℂ ι)
    (D : ℕ → Matrix (Bool × ι) (Bool × ι) ℂ) (m : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.range (2 * m + 1),
    (transAmp (acuteState a) (graveState b) (D j) *
      star (transAmp (acuteState a) (graveState b) (D (2 * m - j)))).re

/-- When `D 0 = 1`, the `m = 0` coefficient vanishes (`⟨acute a | grave b⟩ = 0`). -/
theorem symmEvenCoeff_zero (a b : EuclideanSpace ℂ ι)
    {D : ℕ → Matrix (Bool × ι) (Bool × ι) ℂ} (hD0 : D 0 = 1) :
    symmEvenCoeff a b D 0 = 0 := by
  simp [symmEvenCoeff, hD0, inner_acuteState_graveState]

/-- When `D 0 = 1` and `D 1 = (-i) • dot A`, the leading quadratic (`m = 1`, i.e., `τ²`)
coefficient equals `2 * |⟨a | A | b⟩|²` regardless of `D 2`. -/
theorem symmEvenCoeff_one (a b : EuclideanSpace ℂ ι) {A : Matrix ι ι ℂ}
    {D : ℕ → Matrix (Bool × ι) (Bool × ι) ℂ}
    (hD0 : D 0 = 1) (hD1 : D 1 = (-Complex.I) • dotOp A) :
    symmEvenCoeff a b D 1 = 2 * transProb a b A := by
  simp only [symmEvenCoeff, Nat.mul_one, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have hc0 : transAmp (acuteState a) (graveState b) (D 0) = 0 := by
    rw [hD0, transAmp_one, inner_acuteState_graveState]
  have hc1 : transAmp (acuteState a) (graveState b) (D 1) = -Complex.I * transAmp a b A := by
    rw [hD1, transAmp_smul, transAmp_dotOp]
  rw [hc0, hc1]
  simp [transProb_eq_norm_sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]

/-- When the even-order amplitudes at `j = 0, 2, 4` vanish (as holds for `exp (-i τ dot A)`),
the `m = 2` (`τ⁴`) coefficient reduces to the `j = 1, 3` cross terms. -/
theorem symmEvenCoeff_two (a b : EuclideanSpace ℂ ι)
    {D : ℕ → Matrix (Bool × ι) (Bool × ι) ℂ}
    (hc0 : transAmp (acuteState a) (graveState b) (D 0) = 0)
    (hc2 : transAmp (acuteState a) (graveState b) (D 2) = 0)
    (hc4 : transAmp (acuteState a) (graveState b) (D 4) = 0) :
    symmEvenCoeff a b D 2 =
      2 * ((transAmp (acuteState a) (graveState b) (D 1) *
            star (transAmp (acuteState a) (graveState b) (D 3))).re +
        (transAmp (acuteState a) (graveState b) (D 3) *
            star (transAmp (acuteState a) (graveState b) (D 1))).re) := by
  unfold symmEvenCoeff
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hc0, hc2, hc4]
  simp

/-- Helper: splitting a summable series `∑'_k u_k` into even and odd indices gives
`∑'_k u_k + ∑'_k (-1)^k u_k = 2 ∑'_m u_{2m}`. -/
theorem hasSum_symm_even_part {u : ℕ → ℝ} (hu : Summable u) :
    HasSum (fun m : ℕ ↦ 2 * u (2 * m)) ((∑' k : ℕ, u k) + ∑' k : ℕ, (-1 : ℝ) ^ k * u k) := by
  have hu_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * u k := by
    refine Summable.of_norm ?_
    simpa [norm_mul] using hu.abs
  have h1 : HasSum (fun k : ℕ ↦ u k + (-1 : ℝ) ^ k * u k)
      ((∑' k : ℕ, u k) + ∑' k : ℕ, (-1 : ℝ) ^ k * u k) :=
    hu.hasSum.add hu_alt.hasSum
  have heven : Function.Injective (fun m : ℕ ↦ 2 * m) := by
    intro a b h
    dsimp only at h
    omega
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 2 * m) → u k + (-1 : ℝ) ^ k * u k = 0 := by
    intro k hk
    have hodd : k % 2 = 1 := by
      by_contra h
      have h0 : k % 2 = 0 := by omega
      exact hk ⟨k / 2, by dsimp only; omega⟩
    have hpow : (-1 : ℝ) ^ k = -1 := by
      have hk' : k = 2 * (k / 2) + 1 := by omega
      rw [hk', pow_succ, pow_mul]
      norm_num
    rw [hpow]; ring
  have hcomp := (heven.hasSum_iff hsupp).mpr h1
  refine hcomp.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, pow_mul]
  norm_num
  ring

/-- Helper: Cauchy-product series for `|∑_n τ^n c_n|² + |∑_n (-τ)^n c_n|²`. -/
theorem hasSum_symm_norm_sq_series {c : ℕ → ℂ} {zPos zNeg : ℂ} {τ : ℝ}
    (hpos : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n * c n) zPos)
    (hneg : HasSum (fun n : ℕ ↦ ((-τ : ℝ) : ℂ) ^ n * c n) zNeg)
    (hnorm : Summable fun n : ℕ ↦ ‖(τ : ℂ) ^ n * c n‖) :
    HasSum (fun m : ℕ ↦
        (2 * ∑ j ∈ Finset.range (2 * m + 1), (c j * star (c (2 * m - j))).re) * τ ^ (2 * m))
      (‖zPos‖ ^ 2 + ‖zNeg‖ ^ 2) := by
  have hpos_star_norm : Summable fun n : ℕ ↦ ‖star ((τ : ℂ) ^ n * c n)‖ := by
    simpa [norm_star] using hnorm
  have hpos_star : HasSum (fun n : ℕ ↦ star ((τ : ℂ) ^ n * c n)) (star zPos) :=
    (hpos.map (starAddEquiv : ℂ ≃+ ℂ) continuous_star).congr_fun fun _ ↦ rfl
  have hprod_pos := hasSum_sum_range_mul_of_summable_norm hnorm hpos_star_norm
  rw [hpos.tsum_eq, hpos_star.tsum_eq] at hprod_pos
  have hre_pos : HasSum
      (fun k : ℕ ↦ (∑ j ∈ Finset.range (k + 1), (c j * star (c (k - j))).re) * τ ^ k)
      (‖zPos‖ ^ 2) := by
    have hre := hprod_pos.map Complex.reAddGroupHom Complex.continuous_re
    have hval : Complex.reAddGroupHom (zPos * star zPos) = ‖zPos‖ ^ 2 := by
      change (zPos * star zPos).re = ‖zPos‖ ^ 2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hval] at hre
    refine hre.congr_fun fun k ↦ ?_
    symm
    change (∑ j ∈ Finset.range (k + 1),
        (τ : ℂ) ^ j * c j * star ((τ : ℂ) ^ (k - j) * c (k - j))).re =
      (∑ j ∈ Finset.range (k + 1), (c j * star (c (k - j))).re) * τ ^ k
    rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have htau : (τ : ℂ) ^ j * c j * star ((τ : ℂ) ^ (k - j) * c (k - j)) =
        ((τ ^ k : ℝ) : ℂ) * (c j * star (c (k - j))) := by
      rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
      push_cast
      have hpow : (τ : ℂ) ^ j * (τ : ℂ) ^ (k - j) = (τ : ℂ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      calc (τ : ℂ) ^ j * c j * (star (c (k - j)) * (τ : ℂ) ^ (k - j))
          = ((τ : ℂ) ^ j * (τ : ℂ) ^ (k - j)) * (c j * star (c (k - j))) := by ring
        _ = (τ : ℂ) ^ k * (c j * star (c (k - j))) := by rw [hpow]
    rw [htau, Complex.re_ofReal_mul, mul_comm]
  have hneg_norm : Summable fun n : ℕ ↦ ‖((-τ : ℝ) : ℂ) ^ n * c n‖ := by
    refine hnorm.congr fun n ↦ ?_
    simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hneg_star_norm : Summable fun n : ℕ ↦ ‖star (((-τ : ℝ) : ℂ) ^ n * c n)‖ := by
    simpa [norm_star] using hneg_norm
  have hneg_star : HasSum (fun n : ℕ ↦ star (((-τ : ℝ) : ℂ) ^ n * c n)) (star zNeg) :=
    (hneg.map (starAddEquiv : ℂ ≃+ ℂ) continuous_star).congr_fun fun _ ↦ rfl
  have hprod_neg := hasSum_sum_range_mul_of_summable_norm hneg_norm hneg_star_norm
  rw [hneg.tsum_eq, hneg_star.tsum_eq] at hprod_neg
  have hre_neg : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k *
        ((∑ j ∈ Finset.range (k + 1), (c j * star (c (k - j))).re) * τ ^ k))
      (‖zNeg‖ ^ 2) := by
    have hre := hprod_neg.map Complex.reAddGroupHom Complex.continuous_re
    have hval : Complex.reAddGroupHom (zNeg * star zNeg) = ‖zNeg‖ ^ 2 := by
      change (zNeg * star zNeg).re = ‖zNeg‖ ^ 2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hval] at hre
    refine hre.congr_fun fun k ↦ ?_
    symm
    change (∑ j ∈ Finset.range (k + 1),
        ((-τ : ℝ) : ℂ) ^ j * c j * star (((-τ : ℝ) : ℂ) ^ (k - j) * c (k - j))).re =
      (-1 : ℝ) ^ k * ((∑ j ∈ Finset.range (k + 1), (c j * star (c (k - j))).re) * τ ^ k)
    rw [Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have htau : ((-τ : ℝ) : ℂ) ^ j * c j * star (((-τ : ℝ) : ℂ) ^ (k - j) * c (k - j)) =
        (((-1 : ℝ) ^ k * τ ^ k : ℝ) : ℂ) * (c j * star (c (k - j))) := by
      rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
      push_cast
      have hpow : (-(τ : ℂ)) ^ j * (-(τ : ℂ)) ^ (k - j) = (-1 : ℂ) ^ k * (τ : ℂ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hle, neg_eq_neg_one_mul, mul_pow]
      calc (-(τ : ℂ)) ^ j * c j * (star (c (k - j)) * (-(τ : ℂ)) ^ (k - j))
          = ((-(τ : ℂ)) ^ j * (-(τ : ℂ)) ^ (k - j)) * (c j * star (c (k - j))) := by ring
        _ = (-1 : ℂ) ^ k * (τ : ℂ) ^ k * (c j * star (c (k - j))) := by rw [hpow]
    rw [htau, Complex.re_ofReal_mul]
    ring
  have hsymm := hasSum_symm_even_part hre_pos.summable
  rw [hre_pos.tsum_eq, hre_neg.tsum_eq] at hsymm
  refine hsymm.congr_fun fun m ↦ ?_
  ring

/-- For a matrix power series `U(τ) = ∑_n τ^n • D_n` whose coefficients satisfy
`Summable (fun n ↦ ‖D n‖ * |τ| ^ n)`, the symmetrized transition probability
`|⟨acute a | U(τ) | grave b⟩|² + |⟨acute a | U(-τ) | grave b⟩|²` equals the exact even power
series `∑'_{m=0}^∞ symmEvenCoeff a b D m * τ^(2m)`. -/
theorem hasSum_symmTransProb (a b : EuclideanSpace ℂ ι)
    {D : ℕ → Matrix (Bool × ι) (Bool × ι) ℂ}
    {U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ}
    {τ : ℝ}
    (hsum_pos : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • D n) (U τ))
    (hsum_neg : HasSum (fun n : ℕ ↦ ((-τ : ℝ) : ℂ) ^ n • D n) (U (-τ)))
    (hnorm : Summable fun n : ℕ ↦ ‖D n‖ * |τ| ^ n) :
    HasSum (fun m : ℕ ↦ symmEvenCoeff a b D m * τ ^ (2 * m))
      (transProb (acuteState a) (graveState b) (U τ) +
        transProb (acuteState a) (graveState b) (U (-τ))) := by
  set L := transAmpCLM (acuteState a) (graveState b)
  set c : ℕ → ℂ := fun n ↦ transAmp (acuteState a) (graveState b) (D n)
  have hc_pos : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n * c n)
      (transAmp (acuteState a) (graveState b) (U τ)) := by
    have h := hsum_pos.map L L.continuous
    rw [transAmpCLM_apply] at h
    exact h.congr_fun fun n ↦ by
      simp [L, c, map_smul, smul_eq_mul]
  have hc_neg : HasSum (fun n : ℕ ↦ ((-τ : ℝ) : ℂ) ^ n * c n)
      (transAmp (acuteState a) (graveState b) (U (-τ))) := by
    have h := hsum_neg.map L L.continuous
    rw [transAmpCLM_apply] at h
    exact h.congr_fun fun n ↦ by
      simp [L, c, map_smul, smul_eq_mul]
  have hc_pos_norm : Summable fun n : ℕ ↦ ‖(τ : ℂ) ^ n * c n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hnorm.mul_left (‖a‖ * ‖b‖))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hle := norm_transAmp_le (acuteState a) (graveState b) (D n)
    rw [norm_acuteState, norm_graveState] at hle
    calc |τ| ^ n * ‖c n‖ ≤ |τ| ^ n * (‖a‖ * ‖D n‖ * ‖b‖) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg τ) n)
      _ = ‖a‖ * ‖b‖ * (‖D n‖ * |τ| ^ n) := by ring
  simpa [symmEvenCoeff, transProb_eq_norm_sq, c] using
    hasSum_symm_norm_sq_series hc_pos hc_neg hc_pos_norm

/-- General asymptotic truncation of any absolutely convergent symmetrized power series:
if `f(τ) = ∑'_{m=0}^∞ K_m τ^(2m)` for `|τ| ≤ 1` with `K_0 = 0` and `∑' |K_m| < ∞`, then for every
order `M : ℕ`, `f(τ) - ∑_{m=1}^M K_m τ^(2m) = O(τ^(2M+2))` as `τ → 0`. -/
theorem evenSeries_truncation_isBigO {f : ℝ → ℝ} {K : ℕ → ℝ}
    (hK0 : K 0 = 0)
    (hKsum : Summable fun m : ℕ ↦ |K m|)
    (hhas : ∀ τ : ℝ, |τ| ≤ 1 → HasSum (fun m : ℕ ↦ K m * τ ^ (2 * m)) (f τ))
    (M : ℕ) :
    (fun τ : ℝ ↦ f τ - ∑ m ∈ Finset.Icc 1 M, K m * τ ^ (2 * m)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ (2 * M + 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨∑' m : ℕ, |K m|, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  have habs : |τ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ
  have hhasτ := hhas τ habs
  have hrange : ∑ m ∈ Finset.range (M + 1), K m * τ ^ (2 * m) =
      ∑ m ∈ Finset.Icc 1 M, K m * τ ^ (2 * m) := by
    have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp), hK0, zero_mul, zero_add]
  have htail := (hasSum_nat_add_iff' (M + 1)).mpr hhasτ
  rw [hrange] at htail
  have hbound : ∀ k : ℕ, ‖K (k + (M + 1)) * τ ^ (2 * (k + (M + 1)))‖ ≤
      |K (k + (M + 1))| * |τ ^ (2 * M + 2)| := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have hpow : |τ| ^ (2 * (k + (M + 1))) ≤ |τ| ^ (2 * M + 2) := by
      have hexp : 2 * (k + (M + 1)) = 2 * k + (2 * M + 2) := by ring
      rw [hexp, pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg τ) _) (pow_le_one₀ (abs_nonneg τ) habs)
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hsum_tail_rhs : Summable fun k : ℕ ↦ |K (k + (M + 1))| * |τ ^ (2 * M + 2)| :=
    ((summable_nat_add_iff (M + 1)).mpr hKsum).mul_right _
  have hsum_tail_norm : Summable fun k : ℕ ↦ ‖K (k + (M + 1)) * τ ^ (2 * (k + (M + 1)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_tail_rhs
  have hle1 := norm_tsum_le_tsum_norm hsum_tail_norm
  rw [htail.tsum_eq] at hle1
  have hle2 : ∑' k : ℕ, |K (k + (M + 1))| ≤ ∑' m : ℕ, |K m| := by
    have hsplit := ((hasSum_nat_add_iff' (M + 1)).mpr hKsum.hasSum).tsum_eq
    have hfin_nonneg : 0 ≤ ∑ m ∈ Finset.range (M + 1), |K m| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  calc ‖f τ - ∑ m ∈ Finset.Icc 1 M, K m * τ ^ (2 * m)‖
      ≤ ∑' k : ℕ, ‖K (k + (M + 1)) * τ ^ (2 * (k + (M + 1)))‖ := hle1
    _ ≤ ∑' k : ℕ, |K (k + (M + 1))| * |τ ^ (2 * M + 2)| :=
        Summable.tsum_le_tsum hbound hsum_tail_norm hsum_tail_rhs
    _ = (∑' k : ℕ, |K (k + (M + 1))|) * |τ ^ (2 * M + 2)| := tsum_mul_right
    _ ≤ (∑' m : ℕ, |K m|) * ‖τ ^ (2 * M + 2)‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hle2 (abs_nonneg _)

/-- Summability of `|symmEvenCoeff a b D m|` whenever `∑_n ‖D n‖ < ∞`. -/
theorem summable_abs_symmEvenCoeff (a b : EuclideanSpace ℂ ι)
    {D : ℕ → Matrix (Bool × ι) (Bool × ι) ℂ} (hD : Summable fun n : ℕ ↦ ‖D n‖) :
    Summable fun m : ℕ ↦ |symmEvenCoeff a b D m| := by
  set c : ℕ → ℂ := fun n ↦ transAmp (acuteState a) (graveState b) (D n)
  have hc_norm : Summable fun n : ℕ ↦ ‖c n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hD.mul_left (‖a‖ * ‖b‖))
    have h := norm_transAmp_le (acuteState a) (graveState b) (D n)
    rw [norm_acuteState, norm_graveState] at h
    linarith
  have hc_norm' : Summable fun n : ℕ ↦ ‖‖c n‖‖ := by simpa using hc_norm
  have hconv := (hasSum_sum_range_mul_of_summable_norm (f := fun n ↦ ‖c n‖)
    (g := fun n ↦ ‖c n‖) hc_norm' hc_norm').summable
  have heven : Function.Injective (fun m : ℕ ↦ 2 * m) := by
    intro x y h
    dsimp only at h
    omega
  have hconv_even : Summable fun m : ℕ ↦
      2 * ∑ j ∈ Finset.range (2 * m + 1), ‖c j‖ * ‖c (2 * m - j)‖ :=
    (hconv.comp_injective heven).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hconv_even
  rw [symmEvenCoeff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |∑ j ∈ Finset.range (2 * m + 1), (c j * star (c (2 * m - j))).re|
      ≤ ∑ j ∈ Finset.range (2 * m + 1), |(c j * star (c (2 * m - j))).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), ‖c j‖ * ‖c (2 * m - j)‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc |(c j * star (c (2 * m - j))).re|
            ≤ ‖c j * star (c (2 * m - j))‖ := Complex.abs_re_le_norm _
          _ = ‖c j‖ * ‖c (2 * m - j)‖ := by rw [norm_mul, norm_star]

/-- **Unified `PaperLib.NumericalAnalysis.RichardsonExtrapolation` bridge**: for any function
`f : ℝ → ℝ` with an asymptotic even expansion
`f(τ) - ∑_{k=1}^m K_k τ^(2k) = O(τ^(2m+2))` (`τ → 0`) and `K_1 = 2 Q`, applying `m`-point
geometric-ratio Richardson extrapolation (`NumericalAnalysis.richardsonCombine r m`) to
`N(h) = f(√h) / (2h)` at `h = τ²` eliminates all error terms up to `O(τ^(2m))` as `τ → 0⁺`. -/
theorem evenSeries_richardsonCombine_isBigO {f : ℝ → ℝ} {K : ℕ → ℝ} {Q : ℝ}
    {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    (hK1 : K 1 = 2 * Q)
    (htrunc : (fun τ : ℝ ↦ f τ - ∑ k ∈ Finset.Icc 1 m, K k * τ ^ (2 * k)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ (2 * m + 2))) :
    (fun τ : ℝ ↦
      NumericalAnalysis.richardsonCombine r m (fun h ↦ f (Real.sqrt h) / (2 * h)) (τ ^ 2) - Q)
      =O[𝓝[>] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ (2 * m)) := by
  have hN : (fun h : ℝ ↦ f (Real.sqrt h) / (2 * h) -
      (Q + ∑ j ∈ Finset.Icc 1 (m - 1), (K (j + 1) / 2) * h ^ j))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := by
    have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := Real.continuous_sqrt.tendsto (0 : ℝ)
      rw [Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hcomp := htrunc.comp_tendsto hsqrt_tend
    rw [Asymptotics.isBigO_iff] at hcomp ⊢
    rcases hcomp with ⟨C, hC⟩
    refine ⟨C / 2, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with h hhC hhpos
    have hhpos' : (0 : ℝ) < h := hhpos
    have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hhpos'.le
    have hpow_even : ∀ k : ℕ, Real.sqrt h ^ (2 * k) = h ^ k := fun k ↦ by
      rw [pow_mul, hsq]
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 m, K k * Real.sqrt h ^ (2 * k) =
        (2 * h) * (Q + ∑ j ∈ Finset.Icc 1 (m - 1), (K (j + 1) / 2) * h ^ j) := by
      have hIcc_split : Finset.Icc 1 m = insert 1 ((Finset.Icc 1 (m - 1)).image (· + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨hk1, hkm⟩
          by_cases h1 : k = 1
          · exact Or.inl h1
          · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j, ⟨hj1, hjm⟩, rfl⟩) <;> omega
      have h1notmem : (1 : ℕ) ∉ (Finset.Icc 1 (m - 1)).image (· + 1) := by
        simp only [Finset.mem_image, Finset.mem_Icc]
        rintro ⟨j, ⟨hj1, _⟩, h⟩
        omega
      have hinj : ∀ a ∈ Finset.Icc 1 (m - 1), ∀ b ∈ Finset.Icc 1 (m - 1),
          (fun x ↦ x + 1) a = (fun x ↦ x + 1) b → a = b := by
        intro a _ b _ hab
        dsimp only at hab
        omega
      rw [hIcc_split, Finset.sum_insert h1notmem, Finset.sum_image hinj,
        hK1, hpow_even 1, pow_one, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpow_even (j + 1), pow_succ']
        ring
    have hdiv : f (Real.sqrt h) / (2 * h) -
        (Q + ∑ j ∈ Finset.Icc 1 (m - 1), (K (j + 1) / 2) * h ^ j) =
        (f (Real.sqrt h) - ∑ k ∈ Finset.Icc 1 m, K k * Real.sqrt h ^ (2 * k)) / (2 * h) := by
      rw [hsum_eq]
      field_simp [hhpos'.ne']
    rw [hdiv, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h)]
    have hpow2 : ‖Real.sqrt h ^ (2 * m + 2)‖ = h * ‖h ^ m‖ := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, hpow_even (m + 1), pow_succ',
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hC' : ‖f (Real.sqrt h) - ∑ k ∈ Finset.Icc 1 m, K k * Real.sqrt h ^ (2 * k)‖ ≤
        C * (h * ‖h ^ m‖) := by
      simpa [Function.comp_apply, hpow2] using hhC
    calc ‖f (Real.sqrt h) - ∑ k ∈ Finset.Icc 1 m, K k * Real.sqrt h ^ (2 * k)‖ / (2 * h)
        ≤ (C * (h * ‖h ^ m‖)) / (2 * h) :=
          div_le_div_of_nonneg_right hC' (by positivity)
      _ = C / 2 * ‖h ^ m‖ := by field_simp [hhpos'.ne']
  have hrich := NumericalAnalysis.richardsonCombine_isBigO_nhdsGT hm hr0 hr1 hN
  have hsq_tend : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sq_pos_of_pos hτ
  have hcomp := hrich.comp_tendsto hsq_tend
  refine hcomp.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun τ ↦ ?_)
  simp only [Function.comp_apply, ← pow_mul]

end SymmEvenSeries

end Papers.arxiv_2206_14213
