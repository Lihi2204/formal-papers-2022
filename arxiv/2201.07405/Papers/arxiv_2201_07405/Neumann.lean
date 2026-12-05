module

public import Papers.arxiv_2201_07405.Tame

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Neumann-Series Inversion, Diagonal Homological Contraction, and Commutator Solver

Neumann-series inversion (`Lemma \label{neulem}`), uniqueness of two-sided inverses, fixed-point
diagonal homological contraction (`Lemma \label{fixlem}`), and the distal diagonal-commutator
homological solver (`[diag(p), W] + H = 0`) on Sobolev Toeplitz spaces `ℳ^s`.

## Main declarations

- **Neumann-series inversion (`Lemma \label{neulem}`)**:
  `Papers.«arxiv-2201.07405».neumannInv`, `Papers.«arxiv-2201.07405».memSobolev_neumannInv`,
  `mulMatrix_idMatrix_add_neumannInv`,
  `mulMatrix_neumannInv_idMatrix_add`,
  `Papers.«arxiv-2201.07405».sobolevNorm_neumannInv_sub_idMatrix_le`,
  `Papers.«arxiv-2201.07405».sobolevNorm_neumannInv_le`,
  `Papers.«arxiv-2201.07405».sobolevNorm_neumannInv_base_le`,
  `Papers.«arxiv-2201.07405».isRealMatrix_neumannInv`,
  `Papers.«arxiv-2201.07405».transposeMatrix_neumannInv`,
  `mulMatrix_inv_unique`.
- **Diagonal homological contraction (`Lemma \label{fixlem}`)**:
  `Papers.«arxiv-2201.07405».existsUnique_diag_homological`,
  `Papers.«arxiv-2201.07405».sobolevNorm_of_diag_homological`,
  `Papers.«arxiv-2201.07405».sobolevNorm_zero_of_diag_homological`,
  `Papers.«arxiv-2201.07405».isRealMatrix_of_diag_homological`.
- **Distal diagonal-commutator solver (`[diag(p), W] + H = 0`)**:
  `Papers.«arxiv-2201.07405».solveCommDiag`, `Papers.«arxiv-2201.07405».mainDiag_solveCommDiag`,
  `Papers.«arxiv-2201.07405».isRealMatrix_solveCommDiag`,
  `Papers.«arxiv-2201.07405».commMatrix_diagMatrix_solveCommDiag`,
  `Papers.«arxiv-2201.07405».commMatrix_diagMatrix_solveCommDiag_eq_neg`,
  `Papers.«arxiv-2201.07405».solveCommDiag_unique`,
  `Papers.«arxiv-2201.07405».memToeplitz_solveCommDiag`,
  `Papers.«arxiv-2201.07405».diagElem_solveCommDiag`,
  `Papers.«arxiv-2201.07405».memSobolev_solveCommDiag`,
  `Papers.«arxiv-2201.07405».sobolevNorm_solveCommDiag_le`,
  `Papers.«arxiv-2201.07405».memSobolevInf_solveCommDiag_smoothOp`,
  `Papers.«arxiv-2201.07405».sobolevNorm_solveCommDiag_smoothOp_le`,
  `Papers.«arxiv-2201.07405».memSobolev_commMatrix_diagMatrix_solveCommDiag`.
- **Non-degenerate `[Nontrivial]` witnesses**:
  `Papers.«arxiv-2201.07405».exists_neumannInv_witness_fin1`,
  `Papers.«arxiv-2201.07405».exists_diag_homological_witness_fin1`,
  `Papers.«arxiv-2201.07405».exists_solveCommDiag_witness_fin1`.

## Source correspondence

- `main.tex`:
  - Section 4.1, Lemma `\label{fixlem}`, Eqs. `\eqref{fixpc}`–`\eqref{fixse}`:
    `existsUnique_diag_homological`, `sobolevNorm_zero_of_diag_homological`,
    `isRealMatrix_of_diag_homological`.
  - Section 4.1, Lemma `\label{Wk1lem}` (`\eqref{Wk1for}`) and Section 4.2 (`\label{prop0}`):
    `solveCommDiag`, `commMatrix_diagMatrix_solveCommDiag`, `solveCommDiag_unique`,
    `memSobolev_solveCommDiag`, `sobolevNorm_solveCommDiag_le`,
    `memSobolevInf_solveCommDiag_smoothOp`.
  - Section 4.1, Lemma `\label{neulem}`, Eq. `\eqref{w0s}`: `neumannInv`,
    `memSobolev_neumannInv`, `mulMatrix_idMatrix_add_neumannInv`,
    `mulMatrix_neumannInv_idMatrix_add`, `sobolevNorm_neumannInv_le`,
    `sobolevNorm_neumannInv_base_le`, `sobolevNorm_neumannInv_sub_idMatrix_le`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BoundedContinuousFunction

namespace Papers.arxiv_2201_07405

private lemma alpha0_pos' {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) : 0 < α₀ :=
  lt_of_le_of_lt (by positivity) hα₀

/-! ### 1. Neumann-series inversion (`Lemma \label{neulem}`) -/

section NeumannInversion

variable {d : ℕ}

/-- Formal Neumann inverse `∑' n, (-1)^n • W^n` of `I + W`. -/
noncomputable def neumannInv (d : ℕ) (W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  matrixSeries fun n : ℕ ↦ ((-1 : ℂ) ^ n) • powMatrix d W n

theorem neumannInv_def (d : ℕ) (W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    neumannInv d W = matrixSeries fun n : ℕ ↦ ((-1 : ℂ) ^ n) • powMatrix d W n := rfl

section NeumannAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma nat_sq_le_four_pow_pred {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n - 1) := by
  have hnat : n ^ 2 ≤ 4 ^ (n - 1) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hpow : 4 ^ k = 4 * 4 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      rw [Nat.add_sub_cancel, hpow]; nlinarith
  exact_mod_cast hnat

private lemma neumann_term_bound {α₀ s : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hW : MemSobolev B s W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) {n : ℕ} (hn : 2 ≤ n) :
    sobolevNorm B s (((-1 : ℂ) ^ n) • powMatrix d W n) ≤
      (1 / 2 : ℝ) ^ (n - 1) * (tameK1 d α₀ s * sobolevNorm B s W) := by
  have hs : 0 < s := lt_of_lt_of_le (alpha0_pos' hα₀) hα₀s
  rw [sobolevNorm_smul, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, one_mul]
  have hpow := sobolevNorm_powMatrix_le hα₀ hα₀s hW (by omega : 1 ≤ n)
  have hC0_pow : tameC0 d α₀ ^ n ≤ (tameC0 d α₀ ^ 2) ^ (n - 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (one_lt_tameC0 hα₀).le (by omega)
  have hK1W_nn : 0 ≤ tameK1 d α₀ s * sobolevNorm B s W :=
    mul_nonneg (tameK1_pos hα₀ hs).le (sobolevNorm_nonneg _ _)
  have h1 : (n : ℝ) ^ 2 * tameC0 d α₀ ^ n ≤ (4 * tameC0 d α₀ ^ 2) ^ (n - 1) := by
    rw [mul_pow]
    exact mul_le_mul (nat_sq_le_four_pow_pred hn) hC0_pow (pow_nonneg (tameC0_pos hα₀).le _)
      (by positivity)
  have h2 : (4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sobolevNorm_nonneg _ _)) hsmall (n - 1)
  calc
    sobolevNorm B s (powMatrix d W n)
        ≤ ((n : ℝ) ^ 2 * tameC0 d α₀ ^ n) * sobolevNorm B α₀ W ^ (n - 1) *
            (tameK1 d α₀ s * sobolevNorm B s W) := by linarith
    _ ≤ (4 * tameC0 d α₀ ^ 2) ^ (n - 1) * sobolevNorm B α₀ W ^ (n - 1) *
          (tameK1 d α₀ s * sobolevNorm B s W) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (pow_nonneg (sobolevNorm_nonneg _ _) _)) hK1W_nn
    _ = (4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W) ^ (n - 1) *
          (tameK1 d α₀ s * sobolevNorm B s W) := by rw [← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ (n - 1) * (tameK1 d α₀ s * sobolevNorm B s W) :=
      mul_le_mul_of_nonneg_right h2 hK1W_nn

private lemma summable_neumann_terms {α₀ s : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hW : MemSobolev B s W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    Summable fun n : ℕ ↦ sobolevNorm B s (((-1 : ℂ) ^ n) • powMatrix d W n) := by
  rw [← summable_nat_add_iff 2]
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (tameK1 d α₀ s * sobolevNorm B s W) :=
    (((summable_geometric_two).mul_left (1 / 2 : ℝ)).congr fun n ↦ by rw [pow_succ']).mul_right _
  refine Summable.of_nonneg_of_le (fun _ ↦ sobolevNorm_nonneg _ _) (fun n ↦ ?_) hgeom
  simpa only [show n + 2 - 1 = n + 1 by omega] using
    neumann_term_bound hα₀ hα₀s hW hsmall (by omega : 2 ≤ n + 2)

/-- Under `4 * C₀^2 * ‖W‖_{α₀} ≤ 1 / 2`, the Neumann series `neumannInv d W` belongs to `ℳ^s`. -/
theorem memSobolev_neumannInv {α₀ s : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hW : MemSobolev B s W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    MemSobolev B s (neumannInv d W) :=
  memSobolev_matrixSeries (fun n ↦ (memSobolev_powMatrix hα₀ hα₀s hW n).smul _)
    (summable_neumann_terms hα₀ hα₀s hW hsmall)

/-- Right inverse identity `(I + W) * neumannInv d W = I` on `ℳ^{α₀}`. -/
theorem mulMatrix_idMatrix_add_neumannInv {α₀ : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hW : MemSobolev B α₀ W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    mulMatrix (idMatrix d + W) (neumannInv d W) = idMatrix d := by
  have hF : ∀ n, MemSobolev B α₀ (((-1 : ℂ) ^ n) • powMatrix d W n) :=
    fun n ↦ (memSobolev_powMatrix hα₀ le_rfl hW n).smul _
  have hsum := summable_neumann_terms hα₀ le_rfl hW hsmall
  rw [mulMatrix_add_left hα₀ (memSobolev_idMatrix (alpha0_pos' hα₀).le) hW
    (memSobolev_neumannInv hα₀ le_rfl hW hsmall), mulMatrix_idMatrix_left, neumannInv_def,
    mulMatrix_matrixSeries_left hα₀ hW hF hsum]
  ext i j
  have hsplit := (summable_entry_of_summable_sobolevNorm hF hsum i j).tsum_eq_zero_add
  have hshift :
      (∑' n : ℕ, mulMatrix W (((-1 : ℂ) ^ n) • powMatrix d W n) i j) =
        -(∑' n : ℕ, (((-1 : ℂ) ^ (n + 1)) • powMatrix d W (n + 1)) i j) := by
    rw [← tsum_neg]
    exact tsum_congr fun n ↦ by
      rw [mulMatrix_smul_right, ← powMatrix_succ]; simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
  simp only [Pi.add_apply, matrixSeries_apply]; rw [hsplit, hshift]; simp

/-- Left inverse identity `neumannInv d W * (I + W) = I` on `ℳ^{α₀}`. -/
theorem mulMatrix_neumannInv_idMatrix_add {α₀ : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hW : MemSobolev B α₀ W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    mulMatrix (neumannInv d W) (idMatrix d + W) = idMatrix d := by
  have hF : ∀ n, MemSobolev B α₀ (((-1 : ℂ) ^ n) • powMatrix d W n) :=
    fun n ↦ (memSobolev_powMatrix hα₀ le_rfl hW n).smul _
  have hsum := summable_neumann_terms hα₀ le_rfl hW hsmall
  rw [mulMatrix_add_right hα₀ (memSobolev_neumannInv hα₀ le_rfl hW hsmall)
    (memSobolev_idMatrix (alpha0_pos' hα₀).le) hW, mulMatrix_idMatrix_right, neumannInv_def,
    mulMatrix_matrixSeries_right hα₀ hF hsum hW]
  ext i j
  have hsplit := (summable_entry_of_summable_sobolevNorm hF hsum i j).tsum_eq_zero_add
  have hshift :
      (∑' n : ℕ, mulMatrix (((-1 : ℂ) ^ n) • powMatrix d W n) W i j) =
        -(∑' n : ℕ, (((-1 : ℂ) ^ (n + 1)) • powMatrix d W (n + 1)) i j) := by
    rw [← tsum_neg]
    exact tsum_congr fun n ↦ by
      rw [mulMatrix_smul_left, ← powMatrix_succ' hα₀ hW n]
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  simp only [Pi.add_apply, matrixSeries_apply]; rw [hsplit, hshift]; simp

/-- High-regularity perturbation bound `‖(I + W)^{-1} - I‖_s ≤ 2 * K₁(s) * ‖W‖_s` for
`d / 2 < α₀ ≤ s` and `4 * C₀^2 * ‖W‖_{α₀} ≤ 1 / 2`. -/
theorem sobolevNorm_neumannInv_sub_idMatrix_le {α₀ s : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hW : MemSobolev B s W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    sobolevNorm B s (neumannInv d W - idMatrix d) ≤
      2 * tameK1 d α₀ s * sobolevNorm B s W := by
  have hs : 0 < s := lt_of_lt_of_le (alpha0_pos' hα₀) hα₀s
  have hF : ∀ n, MemSobolev B s (((-1 : ℂ) ^ n) • powMatrix d W n) :=
    fun n ↦ (memSobolev_powMatrix hα₀ hα₀s hW n).smul _
  have hsum := summable_neumann_terms hα₀ hα₀s hW hsmall
  have hsub : neumannInv d W - idMatrix d =
      neumannInv d W - ∑ n ∈ Finset.range 1, (((-1 : ℂ) ^ n) • powMatrix d W n) := by simp
  rw [hsub, neumannInv_def]
  have htail := sobolevNorm_matrixSeries_sub_sum_range_le hF hsum 1
  have hshift : (∑' n : ℕ, sobolevNorm B s (((-1 : ℂ) ^ (1 + n)) • powMatrix d W (1 + n))) =
      ∑' n : ℕ, sobolevNorm B s (((-1 : ℂ) ^ (n + 1)) • powMatrix d W (n + 1)) :=
    tsum_congr fun n ↦ by rw [add_comm]
  rw [hshift, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add] at htail
  have hgeom : Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (n + 1) * (tameK1 d α₀ s * sobolevNorm B s W) :=
    (((summable_geometric_two).mul_left (1 / 2 : ℝ)).congr fun n ↦ by rw [pow_succ']).mul_right _
  have htail2 := Summable.tsum_le_tsum (fun n ↦ by
      simpa only [show n + 1 + 1 - 1 = n + 1 by omega] using
        neumann_term_bound hα₀ hα₀s hW hsmall (by omega : 2 ≤ n + 1 + 1))
    ((summable_nat_add_iff 2).mpr hsum) hgeom
  have hgeom_val : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (tameK1 d α₀ s * sobolevNorm B s W)) =
      tameK1 d α₀ s * sobolevNorm B s W := by
    rw [tsum_mul_right,
      tsum_congr fun n ↦ show (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by
        rw [pow_succ'], tsum_mul_left, tsum_geometric_two]
    norm_num
  have hterm1 : sobolevNorm B s (((-1 : ℂ) ^ (0 + 1)) • powMatrix d W (0 + 1)) =
      sobolevNorm B s W := by simp
  have hK1_gt1 := one_lt_tameK1 hα₀ hs
  rw [hterm1] at htail; rw [hgeom_val] at htail2
  nlinarith [sobolevNorm_nonneg (B := B) s W]

/-- High-regularity norm bound `‖(I + W)^{-1}‖_s ≤ 1 + 2 * K₁(s) * ‖W‖_s` for `d / 2 < α₀ ≤ s`
and `4 * C₀^2 * ‖W‖_{α₀} ≤ 1 / 2`. -/
theorem sobolevNorm_neumannInv_le {α₀ s : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hW : MemSobolev B s W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    sobolevNorm B s (neumannInv d W) ≤ 1 + 2 * tameK1 d α₀ s * sobolevNorm B s W := by
  have hid := memSobolev_idMatrix (B := B) (le_trans (alpha0_pos' hα₀).le hα₀s)
  have htri := sobolevNorm_add_le hid ((memSobolev_neumannInv hα₀ hα₀s hW hsmall).sub hid)
  rw [show idMatrix d + (neumannInv d W - idMatrix d) = neumannInv d W by abel,
    sobolevNorm_idMatrix] at htri
  linarith [sobolevNorm_neumannInv_sub_idMatrix_le hα₀ hα₀s hW hsmall]

/-- Base Sobolev norm bound `‖(I + W)^{-1}‖_{α₀} ≤ 2` when `4 * C₀^2 * ‖W‖_{α₀} ≤ 1 / 2`. -/
theorem sobolevNorm_neumannInv_base_le {α₀ : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hW : MemSobolev B α₀ W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) :
    sobolevNorm B α₀ (neumannInv d W) ≤ 2 := by
  have h1 := sobolevNorm_neumannInv_le hα₀ le_rfl hW hsmall
  have hcoeff : 2 * tameK1 d α₀ α₀ ≤ 4 * tameC0 d α₀ ^ 2 := by
    nlinarith [tameK1_lt_tameC0 hα₀, one_lt_tameC0 hα₀]
  have h2 := mul_le_mul_of_nonneg_right hcoeff (sobolevNorm_nonneg (B := B) α₀ W)
  linarith

/-- Real-valuedness of `neumannInv d W` whenever `W ∈ ℳ^{α₀}` is real. -/
theorem isRealMatrix_neumannInv {α₀ : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hW : MemSobolev B α₀ W)
    (hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2) (hWr : IsRealMatrix W) :
    IsRealMatrix (neumannInv d W) := by
  have hF : ∀ n, MemSobolev B α₀ (((-1 : ℂ) ^ n) • powMatrix d W n) :=
    fun n ↦ (memSobolev_powMatrix hα₀ le_rfl hW n).smul _
  have hsum := summable_neumann_terms hα₀ le_rfl hW hsmall
  intro i j; rw [neumannInv_def, matrixSeries_apply]
  have hhas := (summable_entry_of_summable_sobolevNorm hF hsum i j).hasSum.map
    Complex.imCLM Complex.imCLM.continuous
  have hzero : (Complex.imCLM ∘ fun n : ℕ ↦ (((-1 : ℂ) ^ n) • powMatrix d W n) i j) = 0 := by
    ext n; change (((-1 : ℂ) ^ n) * powMatrix d W n i j).im = 0
    have hsign : ((-1 : ℂ) ^ n).im = 0 := by
      rw [show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    rw [Complex.mul_im, hsign, hWr.powMatrix hα₀ hW n i j]; ring
  rw [hzero] at hhas; simpa using hhas.tsum_eq.symm

/-- Transpose commutes with matrix powers on `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem transposeMatrix_powMatrix {α₀ : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hW : MemSobolev B α₀ W) (n : ℕ) :
    transposeMatrix (powMatrix d W n) = powMatrix d (transposeMatrix W) n := by
  induction n with
  | zero => exact isSymmMatrix_idMatrix
  | succ n ih =>
    rw [powMatrix_succ, transposeMatrix_mulMatrix, ih,
      powMatrix_succ' hα₀ (memSobolev_transposeMatrix_iff.mpr hW) n]

/-- Transpose commutes with `neumannInv` on `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem transposeMatrix_neumannInv {α₀ : ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hW : MemSobolev B α₀ W) :
    transposeMatrix (neumannInv d W) = neumannInv d (transposeMatrix W) := by
  ext i j
  simp only [transposeMatrix_apply, neumannInv_def, matrixSeries_apply]
  refine tsum_congr fun n ↦ ?_
  have ht := congrFun (congrFun (transposeMatrix_powMatrix hα₀ hW n) i) j
  simp only [Pi.smul_apply, smul_eq_mul, ← ht, transposeMatrix_apply]

/-- Uniqueness of two-sided inverses in `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem mulMatrix_inv_unique {α₀ : ℝ} {A B₁ B₂ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hB₁ : MemSobolev B α₀ B₁)
    (hB₂ : MemSobolev B α₀ B₂) (hLA : mulMatrix B₁ A = idMatrix d)
    (hAR : mulMatrix A B₂ = idMatrix d) : B₁ = B₂ := by
  calc
    B₁ = mulMatrix B₁ (idMatrix d) := (mulMatrix_idMatrix_right B₁).symm
    _ = mulMatrix B₁ (mulMatrix A B₂) := by rw [hAR]
    _ = mulMatrix (mulMatrix B₁ A) B₂ := (mulMatrix_assoc hα₀ hB₁ hA hB₂).symm
    _ = mulMatrix (idMatrix d) B₂ := by rw [hLA]
    _ = B₂ := mulMatrix_idMatrix_left B₂

end NeumannAPI

end NeumannInversion

/-! ### 2. Diagonal homological contraction (`Lemma \label{fixlem}`) -/

section HomologicalContraction

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private noncomputable def evalToSeqCLM'' (i : Fin d → ℤ) : B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ TransInvSeqBanachAlgebra.toSeq b i
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    1 fun b ↦ by
      change ‖TransInvSeqBanachAlgebra.toSeq b i‖ ≤ 1 * ‖b‖
      simpa only [one_mul] using norm_toSeq_le b i

private lemma homological_identity {α₀ : ℝ} {Q Qinv Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hY : MemSobolev B α₀ Y) :
    Y - mulMatrix (mulMatrix Qinv Y) Q =
      -(mulMatrix (mulMatrix (Qinv - idMatrix d) Y) (Q - idMatrix d) +
        mulMatrix (Qinv - idMatrix d) Y + mulMatrix Y (Q - idMatrix d)) := by
  have hI : MemSobolev B α₀ (idMatrix d) := memSobolev_idMatrix (alpha0_pos' hα₀).le
  have h1 : mulMatrix (Qinv - idMatrix d) Y = mulMatrix Qinv Y - Y := by
    rw [mulMatrix_sub_left hα₀ hQinv hI hY, mulMatrix_idMatrix_left]
  have h2 : mulMatrix Y (Q - idMatrix d) = mulMatrix Y Q - Y := by
    rw [mulMatrix_sub_right hα₀ hY hQ hI, mulMatrix_idMatrix_right]
  have h3 : mulMatrix (mulMatrix (Qinv - idMatrix d) Y) (Q - idMatrix d) =
      mulMatrix (mulMatrix Qinv Y) Q - mulMatrix Qinv Y - mulMatrix Y Q + Y := by
    rw [h1, mulMatrix_sub_right hα₀ ((memSobolev_mulMatrix hα₀ le_rfl hQinv hY).sub hY) hQ hI,
      mulMatrix_idMatrix_right,
      mulMatrix_sub_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hQinv hY) hY hQ]
    abel
  rw [h3, h1, h2]; abel

private lemma homological_contraction_norm {α₀ : ℝ} {Q Qinv Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hY : MemSobolev B α₀ Y)
    (hQ_sm : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 10)
    (hQinv_sm : tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d) ≤ 1 / 10) :
    sobolevNorm B α₀ (Y - mulMatrix (mulMatrix Qinv Y) Q) ≤
      (1 / 2 : ℝ) * sobolevNorm B α₀ Y := by
  have hI : MemSobolev B α₀ (idMatrix d) := memSobolev_idMatrix (alpha0_pos' hα₀).le
  have hQd := hQ.sub hI; have hQinvd := hQinv.sub hI
  have hB := memSobolev_mulMatrix hα₀ le_rfl hQinvd hY
  have hA := memSobolev_mulMatrix hα₀ le_rfl hB hQd
  have hC := memSobolev_mulMatrix hα₀ le_rfl hY hQd
  rw [homological_identity hα₀ hQ hQinv hY, sobolevNorm_neg]
  have htri1 := sobolevNorm_add_le (hA.add hB) hC
  have htri2 := sobolevNorm_add_le hA hB
  have hB_le := sobolevNorm_mulMatrix_base_le hα₀ hQinvd hY
  have hC_le := sobolevNorm_mulMatrix_base_le hα₀ hY hQd
  have hA_le : sobolevNorm B α₀ (mulMatrix (mulMatrix (Qinv - idMatrix d) Y) (Q - idMatrix d)) ≤
      (tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d)) *
        (tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d)) * sobolevNorm B α₀ Y := by
    have h1 := sobolevNorm_mulMatrix_base_le hα₀ hB hQd
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB_le (tameC0_pos hα₀).le)
      (sobolevNorm_nonneg (B := B) α₀ (Q - idMatrix d))
    linarith
  have hY_nn : 0 ≤ sobolevNorm B α₀ Y := sobolevNorm_nonneg _ _
  have hprod_le : (tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d)) *
      (tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d)) ≤ (1 / 10 : ℝ) * (1 / 10) :=
    mul_le_mul hQinv_sm hQ_sm (mul_nonneg (tameC0_pos hα₀).le (sobolevNorm_nonneg _ _))
      (by norm_num)
  nlinarith

private lemma homological_contracting {α₀ : ℝ} {Q Qinv P P' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hP : MemSobolev B α₀ P) (hP' : MemSobolev B α₀ P')
    (hQ_sm : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 10)
    (hQinv_sm : tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d) ≤ 1 / 10) :
    ContractingWith (1 / 2 : NNReal) (fun b : B ↦
      b - diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b + P)) Q + P') 0) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun b₁ b₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hb1 := memSobolev_diagOfElem (B := B) (alpha0_pos' hα₀).le b₁
  have hb2 := memSobolev_diagOfElem (B := B) (alpha0_pos' hα₀).le b₂
  have hbd_eq : diagOfElem B (b₁ - b₂) = diagOfElem B b₁ - diagOfElem B b₂ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hbd := memSobolev_diagOfElem (B := B) (alpha0_pos' hα₀).le (b₁ - b₂)
  have hM1 := (memSobolev_mulMatrix hα₀ le_rfl
    (memSobolev_mulMatrix hα₀ le_rfl hQinv (hb1.add hP)) hQ).add hP'
  have hM2 := (memSobolev_mulMatrix hα₀ le_rfl
    (memSobolev_mulMatrix hα₀ le_rfl hQinv (hb2.add hP)) hQ).add hP'
  have hsubM :
      (mulMatrix (mulMatrix Qinv (diagOfElem B b₁ + P)) Q + P') -
        (mulMatrix (mulMatrix Qinv (diagOfElem B b₂ + P)) Q + P') =
      mulMatrix (mulMatrix Qinv (diagOfElem B (b₁ - b₂))) Q := by
    rw [add_sub_add_right_eq_sub,
      ← mulMatrix_sub_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hQinv (hb1.add hP))
        (memSobolev_mulMatrix hα₀ le_rfl hQinv (hb2.add hP)) hQ,
      ← mulMatrix_sub_right hα₀ hQinv (hb1.add hP) (hb2.add hP),
      add_sub_add_right_eq_sub, ← hbd_eq]
  have hdiff :
      (b₁ - diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b₁ + P)) Q + P') 0) -
        (b₂ - diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b₂ + P)) Q + P') 0) =
      diagElem B (diagOfElem B (b₁ - b₂) -
        mulMatrix (mulMatrix Qinv (diagOfElem B (b₁ - b₂))) Q) 0 := by
    have hsub_diag := diagElem_sub hbd.memToeplitz
      (memSobolev_mulMatrix hα₀ le_rfl
        (memSobolev_mulMatrix hα₀ le_rfl hQinv hbd) hQ).memToeplitz 0
    have hdb : diagElem B (diagOfElem B (b₁ - b₂)) 0 = b₁ - b₂ := by simp
    rw [hsub_diag, hdb, ← hsubM, diagElem_sub hM1.memToeplitz hM2.memToeplitz]; abel
  rw [hdiff]
  have hM := hbd.sub (memSobolev_mulMatrix hα₀ le_rfl
    (memSobolev_mulMatrix hα₀ le_rfl hQinv hbd) hQ)
  have hle1 : ‖diagElem B (diagOfElem B (b₁ - b₂) -
      mulMatrix (mulMatrix Qinv (diagOfElem B (b₁ - b₂))) Q) 0‖ ≤
      sobolevNorm B α₀ (diagOfElem B (b₁ - b₂) -
        mulMatrix (mulMatrix Qinv (diagOfElem B (b₁ - b₂))) Q) := by
    simpa only [japaneseBracket_zero, Real.one_rpow, mul_one] using
      norm_diagElem_le_sobolevNorm hM 0
  have hle2 := homological_contraction_norm hα₀ hQ hQinv hbd hQ_sm hQinv_sm
  rw [sobolevNorm_diagOfElem] at hle2
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hle1.trans hle2

/-- Diagonal homological fixed-point equation: if `Q, Qinv, P, P' ∈ ℳ^{α₀}` with
`C₀ ‖Q - I‖_{α₀} ≤ 1 / 10` and `C₀ ‖Qinv - I‖_{α₀} ≤ 1 / 10`, then there exists a unique
diagonal matrix `X ∈ ℳ_0^∞` solving `mainDiag (Qinv (X + P) Q + P') = 0`, and it satisfies
`‖X‖_{α₀} ≤ 2 * (‖Qinv P Q‖_{α₀} + ‖P'‖_{α₀})`. -/
theorem existsUnique_diag_homological {α₀ : ℝ} {Q Qinv P P' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hP : MemSobolev B α₀ P) (hP' : MemSobolev B α₀ P')
    (hQ_sm : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 10)
    (hQinv_sm : tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d) ≤ 1 / 10) :
    ∃! X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemDiagInf B X ∧
        mainDiag (mulMatrix (mulMatrix Qinv (X + P)) Q + P') = 0 ∧
        sobolevNorm B α₀ X ≤
          2 * (sobolevNorm B α₀ (mulMatrix (mulMatrix Qinv P) Q) + sobolevNorm B α₀ P') := by
  let f : B → B := fun b ↦
    b - diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b + P)) Q + P') 0
  have hcontr : ContractingWith (1 / 2 : NNReal) f :=
    homological_contracting hα₀ hQ hQinv hP hP' hQ_sm hQinv_sm
  have hQ_P_Q := memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hQinv hP) hQ
  have hsol_iff : ∀ X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      (MemDiagInf B X ∧ mainDiag (mulMatrix (mulMatrix Qinv (X + P)) Q + P') = 0) ↔
      ∃ b : B, X = diagOfElem B b ∧ f b = b := fun X ↦ by
    constructor
    · rintro ⟨hXdiag, hXeq⟩
      obtain ⟨b, rfl⟩ := memDiagInf_iff_exists_diagOfElem.mp hXdiag
      refine ⟨b, rfl, ?_⟩
      have h0 : diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b + P)) Q + P') 0 = 0 := by
        have := congrArg (fun M ↦ diagElem B M 0) hXeq
        simpa only [diagElem_mainDiag, ↓reduceIte, diagElem_zero] using this
      simp only [f, h0, sub_zero]
    · rintro ⟨b, rfl, hfb⟩
      refine ⟨memDiagInf_iff_exists_diagOfElem.mpr ⟨b, rfl⟩, ?_⟩
      have h0 : diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b + P)) Q + P') 0 = 0 :=
        sub_eq_self.mp hfb
      have hM := (memSobolev_mulMatrix hα₀ le_rfl
        (memSobolev_mulMatrix hα₀ le_rfl hQinv
          ((memSobolev_diagOfElem (alpha0_pos' hα₀).le b).add hP)) hQ).add hP'
      rw [mainDiag_eq_diagOfElem hM.memToeplitz, h0]
      ext i j; by_cases hij : i = j <;> simp [hij]
  have hbound : ∀ X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemDiagInf B X → mainDiag (mulMatrix (mulMatrix Qinv (X + P)) Q + P') = 0 →
      sobolevNorm B α₀ X ≤
        2 * (sobolevNorm B α₀ (mulMatrix (mulMatrix Qinv P) Q) + sobolevNorm B α₀ P') := by
    intro X hXdiag hXeq
    have hXα : MemSobolev B α₀ X := hXdiag.1 α₀ (alpha0_pos' hα₀).le
    have hQXQ := memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hQinv hXα) hQ
    have hsplit : mulMatrix (mulMatrix Qinv (X + P)) Q + P' =
        mulMatrix (mulMatrix Qinv X) Q + (mulMatrix (mulMatrix Qinv P) Q + P') := by
      rw [mulMatrix_add_right hα₀ hQinv hXα hP,
        mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hQinv hXα)
          (memSobolev_mulMatrix hα₀ le_rfl hQinv hP) hQ, add_assoc]
    have hX_eq_main : X = mainDiag ((X - mulMatrix (mulMatrix Qinv X) Q) -
        (mulMatrix (mulMatrix Qinv P) Q + P')) := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hz : (mulMatrix (mulMatrix Qinv (X + P)) Q + P') i i = 0 := by
          simpa only [mainDiag_apply, ↓reduceIte, Pi.zero_apply] using
            congrFun (congrFun hXeq i) i
        rw [hsplit] at hz
        simp only [mainDiag_apply, ↓reduceIte, Pi.sub_apply, Pi.add_apply]
        have hz' : mulMatrix (mulMatrix Qinv X) Q i i +
            (mulMatrix (mulMatrix Qinv P) Q i i + P' i i) = 0 := hz
        linear_combination hz'
      · have hx0 : X i j = 0 := by
          simpa only [mainDiag_apply, hij, ↓reduceIte] using (congrFun (congrFun hXdiag.2 i) j).symm
        simp [hij, hx0]
    have hle1 : sobolevNorm B α₀ X ≤
        sobolevNorm B α₀ ((X - mulMatrix (mulMatrix Qinv X) Q) -
          (mulMatrix (mulMatrix Qinv P) Q + P')) := by
      conv_lhs => rw [hX_eq_main]
      exact sobolevNorm_mainDiag_le ((hXα.sub hQXQ).sub (hQ_P_Q.add hP'))
    have hle2 := sobolevNorm_sub_le (hXα.sub hQXQ) (hQ_P_Q.add hP')
    have hle3 := sobolevNorm_add_le hQ_P_Q hP'
    have hle4 := homological_contraction_norm hα₀ hQ hQinv hXα hQ_sm hQinv_sm
    linarith
  refine ⟨diagOfElem B (hcontr.fixedPoint f), ?_, ?_⟩
  · have hpair := (hsol_iff (diagOfElem B (hcontr.fixedPoint f))).mpr
      ⟨hcontr.fixedPoint f, rfl, hcontr.fixedPoint_isFixedPt⟩
    exact ⟨hpair.1, hpair.2, hbound _ hpair.1 hpair.2⟩
  · rintro X ⟨hXdiag, hXeq, _⟩
    obtain ⟨b, rfl, hfb⟩ := (hsol_iff X).mp ⟨hXdiag, hXeq⟩
    rw [hcontr.fixedPoint_unique hfb]

/-- Any `r`-Sobolev norm of the diagonal homological solution `X ∈ ℳ_0^∞` satisfies the same bound
`‖X‖_r ≤ 2 * (‖Qinv P Q‖_{α₀} + ‖P'‖_{α₀})`. -/
theorem sobolevNorm_of_diag_homological {α₀ : ℝ} {Q Qinv P P' X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hP : MemSobolev B α₀ P) (hP' : MemSobolev B α₀ P')
    (hQ_sm : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 10)
    (hQinv_sm : tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d) ≤ 1 / 10)
    (hXdiag : MemDiagInf B X)
    (hXeq : mainDiag (mulMatrix (mulMatrix Qinv (X + P)) Q + P') = 0) (r : ℝ) :
    sobolevNorm B r X ≤
      2 * (sobolevNorm B α₀ (mulMatrix (mulMatrix Qinv P) Q) + sobolevNorm B α₀ P') := by
  obtain ⟨X₀, ⟨h0d, h0eq, h0bd⟩, _⟩ :=
    existsUnique_diag_homological hα₀ hQ hQinv hP hP' hQ_sm hQinv_sm
  have hcontr := homological_contracting hα₀ hQ hQinv hP hP' hQ_sm hQinv_sm
  obtain ⟨b, rfl⟩ := memDiagInf_iff_exists_diagOfElem.mp hXdiag
  obtain ⟨b₀, rfl⟩ := memDiagInf_iff_exists_diagOfElem.mp h0d
  have hfp : ∀ a : B, mainDiag (mulMatrix (mulMatrix Qinv (diagOfElem B a + P)) Q + P') = 0 →
      a - diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B a + P)) Q + P') 0 = a := fun a ha ↦ by
    have h0 : diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B a + P)) Q + P') 0 = 0 := by
      have := congrArg (fun M ↦ diagElem B M 0) ha
      simpa only [diagElem_mainDiag, ↓reduceIte, diagElem_zero] using this
    rw [h0, sub_zero]
  have hb_eq : diagOfElem B b = diagOfElem B b₀ := by
    rw [hcontr.fixedPoint_unique (hfp b hXeq), ← hcontr.fixedPoint_unique (hfp b₀ h0eq)]
  rw [sobolevNorm_eq_of_memDiagInf hXdiag r, ← sobolevNorm_eq_of_memDiagInf hXdiag α₀, hb_eq]
  exact h0bd

/-- Specialization of `sobolevNorm_of_diag_homological` to the `0`-Sobolev norm. -/
theorem sobolevNorm_zero_of_diag_homological {α₀ : ℝ}
    {Q Qinv P P' X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv) (hP : MemSobolev B α₀ P)
    (hP' : MemSobolev B α₀ P')
    (hQ_sm : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 10)
    (hQinv_sm : tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d) ≤ 1 / 10)
    (hXdiag : MemDiagInf B X)
    (hXeq : mainDiag (mulMatrix (mulMatrix Qinv (X + P)) Q + P') = 0) :
    sobolevNorm B 0 X ≤
      2 * (sobolevNorm B α₀ (mulMatrix (mulMatrix Qinv P) Q) + sobolevNorm B α₀ P') :=
  sobolevNorm_of_diag_homological hα₀ hQ hQinv hP hP' hQ_sm hQinv_sm hXdiag hXeq 0

/-- Reality preservation for the unique diagonal homological solution: if `Q, Qinv, P, P'` are
real, then the solution `X` of `mainDiag (Qinv (X + P) Q + P') = 0` is real. -/
theorem isRealMatrix_of_diag_homological {α₀ : ℝ} {Q Qinv P P' X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hP : MemSobolev B α₀ P) (hP' : MemSobolev B α₀ P')
    (hQ_sm : tameC0 d α₀ * sobolevNorm B α₀ (Q - idMatrix d) ≤ 1 / 10)
    (hQinv_sm : tameC0 d α₀ * sobolevNorm B α₀ (Qinv - idMatrix d) ≤ 1 / 10)
    (hQr : IsRealMatrix Q) (hQinvr : IsRealMatrix Qinv) (hPr : IsRealMatrix P)
    (hP'r : IsRealMatrix P') (hXdiag : MemDiagInf B X)
    (hXeq : mainDiag (mulMatrix (mulMatrix Qinv (X + P)) Q + P') = 0) :
    IsRealMatrix X := by
  let f : B → B := fun b ↦
    b - diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b + P)) Q + P') 0
  have hcontr : ContractingWith (1 / 2 : NNReal) f :=
    homological_contracting hα₀ hQ hQinv hP hP' hQ_sm hQinv_sm
  obtain ⟨b, rfl⟩ := memDiagInf_iff_exists_diagOfElem.mp hXdiag
  have hfb : f b = b := by
    have h0 : diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B b + P)) Q + P') 0 = 0 := by
      have := congrArg (fun M ↦ diagElem B M 0) hXeq
      simpa only [diagElem_mainDiag, ↓reduceIte, diagElem_zero] using this
    simp only [f, h0, sub_zero]
  have hreal_step : ∀ a : B, (∀ i, (TransInvSeqBanachAlgebra.toSeq a i).im = 0) →
      ∀ i, (TransInvSeqBanachAlgebra.toSeq (f a) i).im = 0 := fun a ha i ↦ by
    have hda_mem := memSobolev_diagOfElem (B := B) (alpha0_pos' hα₀).le a
    have hda_real : IsRealMatrix (diagOfElem B a) := fun u v ↦ by
      by_cases huv : u = v <;> simp [huv, ha v]
    have hM_mem := (memSobolev_mulMatrix hα₀ le_rfl
      (memSobolev_mulMatrix hα₀ le_rfl hQinv (hda_mem.add hP)) hQ).add hP'
    have hM_real : IsRealMatrix (mulMatrix (mulMatrix Qinv (diagOfElem B a + P)) Q + P') :=
      ((hQinvr.mulMatrix hα₀ hQinv (hda_mem.add hP) (hda_real.add hPr)).mulMatrix hα₀
        (memSobolev_mulMatrix hα₀ le_rfl hQinv (hda_mem.add hP)) hQ hQr).add hP'r
    have hdiag_im :
        (TransInvSeqBanachAlgebra.toSeq
          (diagElem B (mulMatrix (mulMatrix Qinv (diagOfElem B a + P)) Q + P') 0) i).im = 0 := by
      rw [toSeq_diagElem_apply hM_mem.memToeplitz, diagSeq_apply, sub_zero]; exact hM_real i i
    simp only [f, map_sub, Pi.sub_apply, Complex.sub_im, ha i, hdiag_im, sub_self]
  have hiter_real : ∀ n : ℕ, ∀ i, (TransInvSeqBanachAlgebra.toSeq (f^[n] 0) i).im = 0 := by
    intro n; induction n with
    | zero => intro i; simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact hreal_step (f^[n] 0) ih
  have hb_real : ∀ i, (TransInvSeqBanachAlgebra.toSeq b i).im = 0 := fun i ↦ by
    have htend : Filter.Tendsto (fun n ↦ f^[n] (0 : B)) Filter.atTop (nhds b) := by
      rw [hcontr.fixedPoint_unique hfb]; exact hcontr.tendsto_iterate_fixedPoint 0
    have hcont : Continuous fun a : B ↦ (TransInvSeqBanachAlgebra.toSeq a i).im :=
      Complex.imCLM.continuous.comp (evalToSeqCLM'' (B := B) i).continuous
    have hlim := (hcont.tendsto b).comp htend
    rw [Function.comp_def, show (fun n : ℕ ↦ (TransInvSeqBanachAlgebra.toSeq (f^[n] 0) i).im) =
      fun _ ↦ 0 from funext fun n ↦ hiter_real n i] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  intro i j; by_cases hij : i = j <;> simp [hij, hb_real j]

end HomologicalContraction

/-! ### 3. Distal diagonal-commutator solver (`[diag(p), W] + H = 0`) -/

section CommutatorSolver

variable {d : ℕ}

/-- Explicit off-diagonal solution `W_{i, j} = H_{i, j} / (p j - p i)` (`i ≠ j`), `W_{i, i} = 0`
of the homological commutator equation `[diag(p), W] + H = 0`. -/
noncomputable def solveCommDiag (d : ℕ) (p : (Fin d → ℤ) → ℂ)
    (H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  fun i j ↦ if i = j then 0 else H i j / (p j - p i)

theorem solveCommDiag_def (d : ℕ) (p : (Fin d → ℤ) → ℂ) (H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    solveCommDiag d p H = fun i j ↦ if i = j then 0 else H i j / (p j - p i) := rfl

@[simp, grind =] theorem solveCommDiag_apply (p : (Fin d → ℤ) → ℂ)
    (H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    solveCommDiag d p H i j = if i = j then 0 else H i j / (p j - p i) := rfl

@[simp, grind =] theorem mainDiag_solveCommDiag (p : (Fin d → ℤ) → ℂ)
    (H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : mainDiag (solveCommDiag d p H) = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Reality preservation for `solveCommDiag`: if `p` and `H` are real, then so is
`solveCommDiag d p H`. -/
theorem isRealMatrix_solveCommDiag {p : (Fin d → ℤ) → ℂ} {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hp : ∀ i, (p i).im = 0) (hH : IsRealMatrix H) : IsRealMatrix (solveCommDiag d p H) := by
  intro i j; by_cases hij : i = j
  · simp [hij]
  · simp only [solveCommDiag_apply, hij, ↓reduceIte]
    have hnum : (H i j).im = 0 := hH i j
    have hden : (p j - p i).im = 0 := by simp [hp j, hp i]
    rw [div_eq_mul_inv, Complex.mul_im, hnum, Complex.inv_im, hden]; ring

section CommutatorSolverAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- For any `(τ, γ)`-distal sequence `p` and off-diagonal matrix `H` (`mainDiag H = 0`),
`solveCommDiag d p H` satisfies `[diag(p), W] + H = 0`. -/
theorem commMatrix_diagMatrix_solveCommDiag {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH0 : mainDiag H = 0) :
    commMatrix (diagMatrix p) (solveCommDiag d p H) + H = 0 := by
  ext i j
  simp only [Pi.add_apply, Pi.zero_apply, commMatrix_diagMatrix_left, solveCommDiag_apply]
  by_cases hij : i = j
  · subst hij
    have hz : H i i = 0 := by
      simpa only [mainDiag_apply, ↓reduceIte, Pi.zero_apply] using congrFun (congrFun hH0 i) i
    simp [hz]
  · simp only [hij, ↓reduceIte]
    have hne : p j - p i ≠ 0 := hp.sub_ne_zero (Ne.symm hij)
    rw [show p i - p j = -(p j - p i) by ring, neg_mul, mul_div_cancel₀ _ hne, neg_add_cancel]

/-- Equivalent form `[diag(p), solveCommDiag d p H] = -H` when `mainDiag H = 0`. -/
theorem commMatrix_diagMatrix_solveCommDiag_eq_neg {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH0 : mainDiag H = 0) :
    commMatrix (diagMatrix p) (solveCommDiag d p H) = -H :=
  eq_neg_of_add_eq_zero_left (commMatrix_diagMatrix_solveCommDiag hp hH0)

/-- Uniqueness of the off-diagonal solution to `[diag(p), W] + H = 0` when `p` is distal. -/
theorem solveCommDiag_unique {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {W H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hW0 : mainDiag W = 0)
    (heq : commMatrix (diagMatrix p) W + H = 0) : W = solveCommDiag d p H := by
  ext i j; by_cases hij : i = j
  · subst hij
    have hw : W i i = 0 := by
      simpa only [mainDiag_apply, ↓reduceIte, Pi.zero_apply] using congrFun (congrFun hW0 i) i
    simp [hw]
  · simp only [solveCommDiag_apply, hij, ↓reduceIte]
    have hpt : (p i - p j) * W i j + H i j = 0 := by
      simpa only [Pi.add_apply, Pi.zero_apply, commMatrix_diagMatrix_left] using
        congrFun (congrFun heq i) j
    exact eq_div_of_mul_eq (hp.sub_ne_zero (Ne.symm hij)) (by linear_combination -hpt)

private lemma toSeq_solveCommDiag_offdiag {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH : MemToeplitz B H)
    {k : Fin d → ℤ} (hk : k ≠ 0) (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (-(diagElem B H k * hp.invElem hk)) i =
      diagSeq (solveCommDiag d p H) k i := by
  have hne : i ≠ i - k := fun heq ↦ hk (by simpa using congrArg (i - ·) heq.symm)
  simp only [map_neg, map_mul, Pi.neg_apply, Pi.mul_apply, toSeq_diagElem_apply hH,
    hp.toSeq_invElem_apply hk, diagSeq_apply, solveCommDiag_apply, hne, ↓reduceIte]
  rw [div_eq_mul_inv, show p (i - k) - p i = -(p i - p (i - k)) by ring, inv_neg, mul_neg]

/-- Toeplitz closure: `solveCommDiag d p H ∈ ℳ` for any distal `p` and `H ∈ ℳ`. -/
theorem memToeplitz_solveCommDiag {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH : MemToeplitz B H) :
    MemToeplitz B (solveCommDiag d p H) := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; exact ⟨0, fun i ↦ by simp⟩
  · exact ⟨-(diagElem B H k * hp.invElem hk), toSeq_solveCommDiag_offdiag hp hH hk⟩

/-- Diagonal formula for `solveCommDiag d p H`: `0` on the main diagonal (`k = 0`) and
`-(H_k * (p - σ_k p)⁻¹)` on each off-diagonal `k ≠ 0`. -/
theorem diagElem_solveCommDiag {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH : MemToeplitz B H)
    (k : Fin d → ℤ) :
    diagElem B (solveCommDiag d p H) k =
      if hk : k = 0 then 0 else -(diagElem B H k * hp.invElem hk) := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceDIte]; exact diagElem_eq_of_toSeq fun i ↦ by simp
  · simp only [hk, ↓reduceDIte]; exact diagElem_eq_of_toSeq (toSeq_solveCommDiag_offdiag hp hH hk)

private lemma solveCommDiag_pointwise_sq {τ γ s : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH : MemToeplitz B H)
    (k : Fin d → ℤ) :
    ‖diagElem B (solveCommDiag d p H) k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
      (γ⁻¹) ^ 2 * (‖diagElem B H k‖ ^ 2 * japaneseBracket k ^ (2 * (s + τ))) := by
  rw [diagElem_solveCommDiag hp hH k]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceDIte, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
  · simp only [hk, ↓reduceDIte, norm_neg]
    have hnorm : ‖diagElem B H k * hp.invElem hk‖ ≤
        γ⁻¹ * ‖diagElem B H k‖ * japaneseBracket k ^ τ := by
      have h1 := (norm_mul_le (diagElem B H k) (hp.invElem hk)).trans
        (mul_le_mul_of_nonneg_left (hp.norm_invElem_le_japaneseBracket hk) (norm_nonneg _))
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hmul := mul_le_mul_of_nonneg_right hsq
      (Real.rpow_nonneg (japaneseBracket_nonneg k) (2 * s))
    have hexp : (japaneseBracket k ^ τ) ^ 2 * japaneseBracket k ^ (2 * s) =
        japaneseBracket k ^ (2 * (s + τ)) := by
      rw [← Real.rpow_natCast (japaneseBracket k ^ τ) 2,
        ← Real.rpow_mul (japaneseBracket_nonneg k),
        ← Real.rpow_add (japaneseBracket_pos k)]
      congr 1; push_cast; ring
    have hrhs : (γ⁻¹ * ‖diagElem B H k‖ * japaneseBracket k ^ τ) ^ 2 *
        japaneseBracket k ^ (2 * s) =
        (γ⁻¹) ^ 2 * (‖diagElem B H k‖ ^ 2 * japaneseBracket k ^ (2 * (s + τ))) := by
      rw [mul_pow, mul_pow, mul_assoc, mul_assoc, hexp]
    linarith

/-- Sobolev regularity for `solveCommDiag`: if `p` is `(τ, γ)`-distal, `0 ≤ s`, and
`H ∈ ℳ^{s + τ}`, then `solveCommDiag d p H ∈ ℳ^s`. -/
theorem memSobolev_solveCommDiag {τ γ s : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hs : 0 ≤ s)
    (hH : MemSobolev B (s + τ) H) : MemSobolev B s (solveCommDiag d p H) :=
  ⟨hs, memToeplitz_solveCommDiag hp hH.memToeplitz,
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
      (solveCommDiag_pointwise_sq hp hH.memToeplitz)
      (hH.summable.mul_left _)⟩

/-- Quantitative small-divisor Sobolev estimate: if `p` is `(τ, γ)`-distal, `0 ≤ s`, and
`H ∈ ℳ^{s + τ}`, then `‖solveCommDiag d p H‖_s ≤ γ⁻¹ * ‖H‖_{s + τ}`. -/
theorem sobolevNorm_solveCommDiag_le {τ γ s : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hs : 0 ≤ s)
    (hH : MemSobolev B (s + τ) H) :
    sobolevNorm B s (solveCommDiag d p H) ≤ γ⁻¹ * sobolevNorm B (s + τ) H := by
  have hW := memSobolev_solveCommDiag hp hs hH
  have htsum := Summable.tsum_le_tsum (solveCommDiag_pointwise_sq hp hH.memToeplitz)
    hW.summable (hH.summable.mul_left _)
  rw [tsum_mul_left, ← sobolevNorm_sq (B := B), ← sobolevNorm_sq (B := B), ← mul_pow] at htsum
  exact le_of_sq_le_sq htsum (mul_nonneg (inv_nonneg.mpr hp.gamma_pos.le) (sobolevNorm_nonneg _ _))

/-- Smoothed homological solutions belong to `ℳ^∞` for any cutoff `θ` and `H ∈ ℳ`. -/
theorem memSobolevInf_solveCommDiag_smoothOp {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (θ : ℝ)
    (hH : MemToeplitz B H) : MemSobolevInf B (solveCommDiag d p (smoothOp θ H)) := fun s hs ↦
  memSobolev_solveCommDiag hp hs (memSobolevInf_smoothOp θ hH (s + τ) (by linarith [hp.tau_pos]))

/-- Quantitative Sobolev estimate for a smoothed homological solution `solveCommDiag d p (S_θ H)`.
-/
theorem sobolevNorm_solveCommDiag_smoothOp_le {τ γ s : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (θ : ℝ) (hs : 0 ≤ s)
    (hH : MemToeplitz B H) :
    sobolevNorm B s (solveCommDiag d p (smoothOp θ H)) ≤
      γ⁻¹ * sobolevNorm B (s + τ) (smoothOp θ H) :=
  sobolevNorm_solveCommDiag_le hp hs
    (memSobolevInf_smoothOp θ hH (s + τ) (by linarith [hp.tau_pos]))

/-- Commutator regularity: `[diag(p), solveCommDiag d p H] ∈ ℳ^s` whenever `H ∈ ℳ^s` with
`mainDiag H = 0`. -/
theorem memSobolev_commMatrix_diagMatrix_solveCommDiag {τ γ s : ℝ} {p : (Fin d → ℤ) → ℂ}
    {H : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ γ p) (hH : MemSobolev B s H)
    (hH0 : mainDiag H = 0) :
    MemSobolev B s (commMatrix (diagMatrix p) (solveCommDiag d p H)) := by
  rw [commMatrix_diagMatrix_solveCommDiag_eq_neg hp hH0]
  exact hH.neg

end CommutatorSolverAPI

end CommutatorSolver

/-! ### 4. Non-degenerate `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for Neumann inversion on `(Fin 1 → ℤ) →ᵇ ℂ`: a nonzero real
perturbation `W ∈ ℳ^1` satisfying `4 * C₀^2 * ‖W‖_1 ≤ 1 / 2` with nontrivial real two-sided
Neumann inverse `neumannInv 1 W ≠ idMatrix 1`. -/
theorem exists_neumannInv_witness_fin1 :
    ∃ W : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      W ≠ 0 ∧ IsRealMatrix W ∧
      MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 1 W ∧
      4 * tameC0 1 1 ^ 2 * sobolevNorm ((Fin 1 → ℤ) →ᵇ ℂ) 1 W ≤ 1 / 2 ∧
      mulMatrix (idMatrix 1 + W) (neumannInv 1 W) = idMatrix 1 ∧
      mulMatrix (neumannInv 1 W) (idMatrix 1 + W) = idMatrix 1 ∧
      IsRealMatrix (neumannInv 1 W) ∧
      neumannInv 1 W ≠ idMatrix 1 := by
  have hα₀ : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
  have hC0_pos : 0 < tameC0 1 1 := tameC0_pos hα₀
  let c : ℝ := (8 * tameC0 1 1 ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let W : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := (c : ℂ) • idMatrix 1
  have hW_mem : MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 1 W :=
    (memSobolev_idMatrix (by norm_num)).smul _
  have hW_norm : sobolevNorm ((Fin 1 → ℤ) →ᵇ ℂ) 1 W = c := by
    rw [sobolevNorm_smul, sobolevNorm_idMatrix, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
  have hsmall : 4 * tameC0 1 1 ^ 2 * sobolevNorm ((Fin 1 → ℤ) →ᵇ ℂ) 1 W ≤ 1 / 2 := by
    rw [hW_norm]; change 4 * tameC0 1 1 ^ 2 * (8 * tameC0 1 1 ^ 2)⁻¹ ≤ 1 / 2
    have hne : tameC0 1 1 ^ 2 ≠ 0 := pow_ne_zero 2 hC0_pos.ne'
    have heq : 4 * tameC0 1 1 ^ 2 * (8 * tameC0 1 1 ^ 2)⁻¹ = 1 / 2 := by field_simp; ring
    linarith
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 0
    simp only [W, Pi.smul_apply, idMatrix_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Pi.zero_apply, Complex.ofReal_eq_zero] at hval
    exact hc_pos.ne' hval
  have hW_real : IsRealMatrix W := fun i j ↦ by
    by_cases hij : i = j <;> simp [W, hij]
  have hright := mulMatrix_idMatrix_add_neumannInv hα₀ hW_mem hsmall
  have hleft := mulMatrix_neumannInv_idMatrix_add hα₀ hW_mem hsmall
  have hneu_ne : neumannInv 1 W ≠ idMatrix 1 := fun heq ↦ by
    rw [heq, mulMatrix_idMatrix_right] at hright
    exact hW_ne (add_eq_left.mp hright)
  exact ⟨W, hW_ne, hW_real, hW_mem, hsmall, hright, hleft,
    isRealMatrix_neumannInv hα₀ hW_mem hsmall hW_real, hneu_ne⟩

/-- Positive `[Nontrivial]` witness for `existsUnique_diag_homological` on `(Fin 1 → ℤ) →ᵇ ℂ`:
taking `Q = Qinv = P = I` and `P' = 0` yields the unique nonzero real solution `X = -I`. -/
theorem exists_diag_homological_witness_fin1 :
    ∃ X : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      X ≠ 0 ∧ IsRealMatrix X ∧ MemDiagInf ((Fin 1 → ℤ) →ᵇ ℂ) X ∧
      mainDiag (mulMatrix (mulMatrix (idMatrix 1) (X + idMatrix 1)) (idMatrix 1) + 0) = 0 := by
  have hα₀ : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
  have hI : MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 1 (idMatrix 1) := memSobolev_idMatrix (by norm_num)
  have hsm : tameC0 1 1 * sobolevNorm ((Fin 1 → ℤ) →ᵇ ℂ) 1 (idMatrix 1 - idMatrix 1) ≤ 1 / 10 := by
    rw [sub_self, sobolevNorm_zero, mul_zero]; norm_num
  obtain ⟨X, ⟨hXd, hXeq, _⟩, _⟩ :=
    existsUnique_diag_homological hα₀ hI hI hI (MemSobolev.zero (by norm_num)) hsm hsm
  have hXr : IsRealMatrix X := isRealMatrix_of_diag_homological hα₀ hI hI hI
    (MemSobolev.zero (by norm_num)) hsm hsm isRealMatrix_idMatrix isRealMatrix_idMatrix
    isRealMatrix_idMatrix isRealMatrix_zero hXd hXeq
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    rw [h0, zero_add, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right, add_zero] at hXeq
    have h00 := congrFun (congrFun hXeq 0) 0
    simp at h00
  exact ⟨X, hX_ne, hXr, hXd, hXeq⟩

/-- Positive `[Nontrivial]` witness for `solveCommDiag` on `(Fin 1 → ℤ) →ᵇ ℂ` with the `(1, 1)`-
distal linear sequence `p i = (i 0 : ℂ)` and a nonzero off-diagonal matrix `H`. -/
theorem exists_solveCommDiag_witness_fin1 :
    ∃ H : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      H ≠ 0 ∧ mainDiag H = 0 ∧ IsRealMatrix H ∧ MemSobolevInf ((Fin 1 → ℤ) →ᵇ ℂ) H ∧
      solveCommDiag 1 (fun i : Fin 1 → ℤ ↦ (i 0 : ℂ)) H ≠ 0 ∧
      commMatrix (diagMatrix fun i : Fin 1 → ℤ ↦ (i 0 : ℂ))
        (solveCommDiag 1 (fun i : Fin 1 → ℤ ↦ (i 0 : ℂ)) H) + H = 0 := by
  let e1 : Fin 1 → ℤ := fun _ ↦ 1
  let H : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := fun i j ↦ if i - j = e1 then 1 else 0
  have he1_ne : e1 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [e1] at this
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 e1) 0
    simp [H] at hval
  have hH0 : mainDiag H = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [H, sub_self, he1_ne.symm]
    · simp [hij]
  have hHr : IsRealMatrix H := fun i j ↦ by by_cases h : i - j = e1 <;> simp [H, h]
  have hHT : MemToeplitz ((Fin 1 → ℤ) →ᵇ ℂ) H := fun k ↦ by
    by_cases hk : k = e1
    · subst hk; exact ⟨1, fun i ↦ by simp [H]⟩
    · exact ⟨0, fun i ↦ by simp [H, hk]⟩
  have hH_inf : MemSobolevInf ((Fin 1 → ℤ) →ᵇ ℂ) H := fun s hs ↦ by
    refine ⟨hs, hHT, summable_of_ne_finset_zero (s := {e1}) fun k hk ↦ ?_⟩
    have hne : k ≠ e1 := Finset.notMem_singleton.mp hk
    have hdk : diagElem ((Fin 1 → ℤ) →ᵇ ℂ) H k = 0 :=
      diagElem_eq_of_toSeq fun i ↦ by simp [H, hne]
    simp [hdk]
  have hW_ne : solveCommDiag 1 (fun i : Fin 1 → ℤ ↦ (i 0 : ℂ)) H ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 e1) 0
    simp [solveCommDiag_apply, H, he1_ne, e1] at hval
  exact ⟨H, hH_ne, hH0, hHr, hH_inf, hW_ne,
    commMatrix_diagMatrix_solveCommDiag isDistalSeq_linear_fin1 hH0⟩

end Witnesses

end Papers.arxiv_2201_07405
end
