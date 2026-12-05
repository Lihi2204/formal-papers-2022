module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.ContinuousTimeRegion
public import Papers.arxiv_2210_08480.ContinuousTimeApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Continuous-Time Reachable Volume (Theorem 7, Section 6.3)

This module completes the formalization of Theorem 7 (`\label{th:t22020107}`, `\label{eq:e220293}`–
`\label{eq:e220296}`) from Section 6.3 of `arXiv:2210.08480v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 7 (`volumeReal_ctSingleInputReachableRegion_diagonal_eq`,
  `volumeReal_ctSingleInputReachableRegion_eq`)**:
  for any diagonalizable continuous-time system `(A, b)` (`W * A * W⁻¹ = Matrix.diagonal lam`,
  `IsUnit W.det`) over `0 < T` with distinct, nonzero real eigenvalues satisfying `λ_i + λ_j ≠ 0`
  (`i < j`), `volume.real (ctSingleInputReachableRegion A b T) =
    2 ^ n * |(W⁻¹).det * ∏ i, (W *ᵥ b) i| * |ctSignedVolumeSum T lam|`.
- **Joint satisfiability witness (`thm7_nondiagonal_fin2_witness`)**: verifies all hypotheses and
  Theorem 7 on a non-diagonal `2 × 2` system `(A, b)`.
- **Sign discrepancy counterexamples (`errata_thm7_pair_abs_counterexample`,
  `errata_thm7_n1_sign_counterexample`, `errata_thm7_n2_sign_counterexample`,
  `errata_eq99_ctSideLength_sign_counterexample`)**: demonstrate that `\label{eq:e220296}` cannot
  carry `|·|` on the pairwise ratio alone, `\label{eq:e220293}` omits the outer `|·|`,
  `\label{eq:e220294}` omits the `(-1)^{|J| |Jᶜ|}` pair-limit parity, and `\label{eq:e220299}`
  divides by `λ_i` instead of `|λ_i|`.

## Main declarations

- `Papers.arxiv_2210_08480.volumeReal_ctSingleInputReachableRegion_diagonal_eq`,
  `Papers.arxiv_2210_08480.volumeReal_ctSingleInputReachableRegion_eq`: Theorem 7.
- `Papers.arxiv_2210_08480.thm7_nondiagonal_fin2_witness`: non-diagonal `n = 2` witness.
- `Papers.arxiv_2210_08480.errata_thm7_pair_abs_counterexample`,
  `Papers.arxiv_2210_08480.errata_thm7_n1_sign_counterexample`,
  `Papers.arxiv_2210_08480.errata_thm7_n2_sign_counterexample`,
  `Papers.arxiv_2210_08480.errata_eq99_ctSideLength_sign_counterexample`: counterexamples to
  unguarded signs in `\label{eq:e220293}`–`\label{eq:e220296}` and `\label{eq:e220299}`.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`), Section 6.3
(`\label{th:t22020107}`, `\label{eq:e220293}`–`\label{eq:e220296}`).

## Formalization Notes

- In Theorem 7 (`\label{th:t22020107}`, `\label{eq:e220293}`–`\label{eq:e220296}`), three sign
  discrepancies appear: (1) `\label{eq:e220293}` omits the outer `|·|` around
  `V_T^{λ_1 ⋯ λ_n}`, yielding `-2 * (exp 1 - 1) < 0` on `n = 1, A = 1, b = 1, T = 1`
  (`errata_thm7_n1_sign_counterexample`); (2) `\label{eq:e220296}` wraps the pairwise product
  `∏_{i < k} (λ_{j_k} - λ_{j_i}) / (λ_{j_i} + λ_{j_k})` in `|·|`, disagreeing with
  `ctSignedPhiFactor ![-2, 1] {0, 1} = 3 / 2` (`errata_thm7_pair_abs_counterexample`); and
  (3) `\label{eq:e220294}` omits the `(-1)^{|J| |Jᶜ|}` pair-limit parity from
  `1 - exp((λ_i + λ_k) Δ) ~ -(λ_i + λ_k) Δ`, causing `4 * ctPaperVolumeSum` and
  `4 * |ctPaperVolumeSum|` (`> 24`) to disagree with `volume.real < 4` on
  `n = 2, A = Matrix.diagonal ![-1, 2], b = ![1, 1], T = 1` (`errata_thm7_n2_sign_counterexample`).
- In `\label{eq:e220299}`, the side-length formula divides by `λ_i` rather than `|λ_i|`, turning
  negative for `λ_i < 0` (`errata_eq99_ctSideLength_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology

/-- **Theorem 7 (diagonal eigenvalue form)**:
for a diagonal continuous-time system `(Matrix.diagonal lam, beta)` over `0 < T` with distinct
nonzero real eigenvalues `lam` satisfying `λ_i + λ_j ≠ 0` for `i < j`,
`volume.real (ctSingleInputReachableRegion (Matrix.diagonal lam) beta T) =
  2 ^ n * |∏ i, beta i| * |ctSignedVolumeSum T lam|`. -/
theorem volumeReal_ctSingleInputReachableRegion_diagonal_eq {n : ℕ} {lam : Fin n → ℝ}
    (beta : Fin n → ℝ) (hlam_ne : ∀ i, lam i ≠ 0) (hlam_inj : Function.Injective lam)
    (hlam_sum : ∀ i j, i < j → lam i + lam j ≠ 0) {T : ℝ} (hT : 0 < T) :
    volume.real (ctSingleInputReachableRegion (Matrix.diagonal lam) beta T) =
      2 ^ n * |∏ i : Fin n, beta i| * |ctSignedVolumeSum T lam| := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort lam
  have hσ_ne : ∀ i, (lam ∘ σ) i ≠ 0 := fun i ↦ hlam_ne (σ i)
  have hσ_mono : StrictMono (lam ∘ σ) :=
    (Tuple.monotone_sort lam).strictMono_of_injective (hlam_inj.comp σ.injective)
  have hσ_sum : ∀ i j, i < j → (lam ∘ σ) i + (lam ∘ σ) j ≠ 0 := fun i j hij ↦ by
    rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · exact hlam_sum (σ i) (σ j) hlt
    · exact absurd (σ.injective heq) (ne_of_lt hij)
    · rw [Function.comp_apply, Function.comp_apply, add_comm]
      exact hlam_sum (σ j) (σ i) hgt
  let W : Matrix (Fin n) (Fin n) ℝ := σ.permMatrix ℝ
  have hW_inv : W * (σ⁻¹).permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hW_unit : IsUnit W.det :=
    isUnit_iff_exists_inv.mpr
      ⟨((σ⁻¹).permMatrix ℝ).det, by rw [← Matrix.det_mul, hW_inv, Matrix.det_one]⟩
  have hW_inv_eq : W⁻¹ = (σ⁻¹).permMatrix ℝ := Matrix.inv_eq_right_inv hW_inv
  have hW_det : |(W⁻¹).det| = 1 := by
    rw [hW_inv_eq, Equiv.Perm.permMatrix, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with h | h <;> simp [h]
  have hdiag : W * Matrix.diagonal lam * W⁻¹ = Matrix.diagonal (lam ∘ σ) := by
    have hvec : ∀ v : Fin n → ℝ,
        (W * Matrix.diagonal lam * W⁻¹) *ᵥ v = Matrix.diagonal (lam ∘ σ) *ᵥ v := fun v ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW_inv_eq]
      dsimp only [W]
      simp only [Matrix.permMatrix_mulVec]
      ext i
      simp [Matrix.mulVec_diagonal]
    ext i j
    have h := congrFun (hvec (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h
    exact h
  have hvol_perm : volume.real (ctSingleInputReachableRegion (Matrix.diagonal lam) beta T) =
      2 ^ n * |∏ i : Fin n, beta i| * |ctSignedVolumeSum T (lam ∘ σ)| := by
    rw [volumeReal_ctSingleInputReachableRegion_of_conj W _ beta (le_of_lt hT) hW_unit,
      hW_det, one_mul, hdiag,
      volumeReal_ctSingleInputReachableRegion_diagonal_of_strictMono (W *ᵥ beta)
        hσ_ne hσ_mono hσ_sum hT]
    have hbeta_prod : (∏ i : Fin n, (W *ᵥ beta) i) = ∏ i : Fin n, beta i := by
      simp only [W, Matrix.permMatrix_mulVec]; exact Equiv.prod_comp σ beta
    rw [hbeta_prod]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hσ_eq : lam ∘ σ = lam := funext fun i ↦ i.elim0
    rwa [hσ_eq] at hvol_perm
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have habs_ct : |ctSignedVolumeSum T (lam ∘ σ)| = |ctSignedVolumeSum T lam| := by
    let Δ : ℕ → ℝ := fun m ↦ T / (((m + 1) * n : ℕ) : ℝ)
    have hlim1 := tendsto_prod_mul_volumeFactorSum_ctSignedVolumeSum hn hσ_ne hσ_sum hT
    have hlim2 := tendsto_prod_mul_volumeFactorSum_ctSignedVolumeSum hn hlam_ne hlam_sum hT
    have heq : ∀ m : ℕ,
        (∏ i : Fin n, |Real.exp ((lam ∘ σ) i * Δ m) - 1| / |(lam ∘ σ) i|) *
          |volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp ((lam ∘ σ) i * Δ m))| =
        (∏ i : Fin n, |Real.exp (lam i * Δ m) - 1| / |lam i|) *
          |volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp (lam i * Δ m))| := fun m ↦ by
      have hp : (∏ i : Fin n, |Real.exp ((lam ∘ σ) i * Δ m) - 1| / |(lam ∘ σ) i|) =
          ∏ i : Fin n, |Real.exp (lam i * Δ m) - 1| / |lam i| :=
        Equiv.prod_comp σ (fun i ↦ |Real.exp (lam i * Δ m) - 1| / |lam i|)
      have hv : volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp ((lam ∘ σ) i * Δ m)) =
          (Equiv.Perm.sign σ : ℝ) *
            volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp (lam i * Δ m)) := by
        rw [volumeFactorSum_def, volumeFactorSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        have hmat : quasiVandermondeMatrix (fun i ↦ Real.exp ((lam ∘ σ) i * Δ m))
            (fun j ↦ (ι j : ℕ)) =
            (quasiVandermondeMatrix (fun i ↦ Real.exp (lam i * Δ m))
              (fun j ↦ (ι j : ℕ))).submatrix σ id := by
          ext i j; simp [quasiVandermondeMatrix_apply]
        rw [quasiVandermondeDet_def, quasiVandermondeDet_def, hmat, Matrix.det_permute]
      have habs_sign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hp, hv, abs_mul, habs_sign, one_mul]
    exact tendsto_nhds_unique (hlim1.congr heq) hlim2
  rw [hvol_perm, habs_ct]

/-- **Theorem 7 (diagonalizable LCT system)**:
for `W * A * W⁻¹ = Matrix.diagonal lam` (`IsUnit W.det`) over `0 < T` with distinct, nonzero real
eigenvalues satisfying `λ_i + λ_j ≠ 0` (`i < j`),
`volume.real (ctSingleInputReachableRegion A b T) =
  2 ^ n * |(W⁻¹).det * ∏ i, (W *ᵥ b) i| * |ctSignedVolumeSum T lam|`. -/
theorem volumeReal_ctSingleInputReachableRegion_eq {n : ℕ}
    {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hlam_ne : ∀ i, lam i ≠ 0) (hlam_inj : Function.Injective lam)
    (hlam_sum : ∀ i j, i < j → lam i + lam j ≠ 0) {T : ℝ} (hT : 0 < T) :
    volume.real (ctSingleInputReachableRegion A b T) =
      2 ^ n * |(W⁻¹).det * ∏ i : Fin n, (W *ᵥ b) i| * |ctSignedVolumeSum T lam| := by
  rw [volumeReal_ctSingleInputReachableRegion_of_conj W A b (le_of_lt hT) hW, hdiag,
    volumeReal_ctSingleInputReachableRegion_diagonal_eq (W *ᵥ b) hlam_ne hlam_inj hlam_sum hT,
    abs_mul]
  ring

/-- **Joint satisfiability witness for Theorem 7 (`n = 2`)**: exhibits a non-diagonal `2 × 2`
matrix `A`, invertible eigenvector matrix `W`, eigenvalues `lam = ![1, 2]`, `b = ![0, 1]`, and
`T = 1` satisfying every hypothesis and conclusion of Theorem 7. -/
theorem thm7_nondiagonal_fin2_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
    let b : Fin 2 → ℝ := ![0, 1]
    A ≠ Matrix.diagonal (fun i ↦ A i i) ∧
      IsUnit W.det ∧
      W * A * W⁻¹ = Matrix.diagonal lam ∧
      (∀ i, lam i ≠ 0) ∧
      Function.Injective lam ∧
      (∀ i j, i < j → lam i + lam j ≠ 0) ∧
      volume.real (ctSingleInputReachableRegion A b 1) =
        2 ^ 2 * |(W⁻¹).det * ∏ i : Fin 2, (W *ᵥ b) i| * |ctSignedVolumeSum 1 lam| := by
  intro lam W A b
  let Winv : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  have hW_Winv : W * Winv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Winv, Matrix.mul_apply, Fin.sum_univ_two]
  have hWinv_eq : W⁻¹ = Winv := Matrix.inv_eq_right_inv hW_Winv
  have hW_det : IsUnit W.det := by
    have h1 := congrArg Matrix.det hW_Winv
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨Winv.det, h1⟩
  have hdiag : W * A * W⁻¹ = Matrix.diagonal lam := by
    rw [hWinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, A, Winv, lam, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hnon_diag : A ≠ Matrix.diagonal (fun i ↦ A i i) := by
    intro h; have h01 := congrFun (congrFun h 0) 1; simp [A] at h01
  have hne : ∀ i, lam i ≠ 0 := fun i ↦ by fin_cases i <;> simp [lam]
  have hinj : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij <;> rfl
  have hsum : ∀ i j, i < j → lam i + lam j ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> simp [lam]; norm_num
  exact ⟨hnon_diag, hW_det, hdiag, hne, hinj, hsum,
    volumeReal_ctSingleInputReachableRegion_eq b hW_det hdiag hne hinj hsum zero_lt_one⟩

/-- **Counterexample to the pairwise `|·|` in `\label{eq:e220296}`**:
for `lam = ![-2, 1]` and `J = {0, 1}`, `ctSignedPhiFactor lam J = 3 / 2`, whereas
`ctPaperPhiFactor lam J = -3 / 2 ≠ 3 / 2`. -/
theorem errata_thm7_pair_abs_counterexample :
    ctSignedPhiFactor (![-2, 1] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) = 3 / 2 ∧
      ctPaperPhiFactor (![-2, 1] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) = -3 / 2 ∧
      ctSignedPhiFactor (![-2, 1] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) ≠
        ctPaperPhiFactor (![-2, 1] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) := by
  have hflt0 : ({0, 1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = {1} := by
    decide
  have hflt1 : ({0, 1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by
    decide
  have h1 : ctSignedPhiFactor (![-2, 1] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) = 3 / 2 := by
    rw [ctSignedPhiFactor_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hflt0, hflt1, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
    norm_num
  have h2 : ctPaperPhiFactor (![-2, 1] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) = -3 / 2 := by
    rw [ctPaperPhiFactor_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hflt0, hflt1, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; norm_num

/-- **Counterexample to the unguarded sign in `\label{eq:e220293}` (`n = 1`)**:
for `n = 1, A = [[1]], b = [1], T = 1`, `volume.real (ctSingleInputReachableRegion A b 1) =
  2 * (Real.exp 1 - 1) > 0`, whereas `2 * ctPaperVolumeSum 1 ![1] = 2 * (1 - Real.exp 1) < 0`. -/
theorem errata_thm7_n1_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := ![1]
    volume.real (ctSingleInputReachableRegion A b 1) = 2 * (Real.exp 1 - 1) ∧
      (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det *
        ∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| *
        ctPaperVolumeSum 1 ![1] = 2 * (1 - Real.exp 1) ∧
      volume.real (ctSingleInputReachableRegion A b 1) ≠
        (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det *
          ∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| *
          ctPaperVolumeSum 1 ![1] := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  set b : Fin 1 → ℝ := ![1]
  have hA_diag : A = Matrix.diagonal ![1] := by ext r c; fin_cases r; fin_cases c; simp [A]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hc0 : (∅ : Finset (Fin 1))ᶜ = {0} := by decide
  have hc1 : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  have hflt : ({0} : Finset (Fin 1)).filter (fun k : Fin 1 ↦ (0 : Fin 1) < k) = ∅ := by decide
  have hs_eq : ctSignedVolumeSum 1 ![1] = 1 - Real.exp 1 := by
    rw [ctSignedVolumeSum_def, huniv, Finset.sum_pair (by decide), hc0, hc1]
    simp [ctSignCoeff_def, signCoeff_def, ctUpsilonExp_def, hc0, hc1]
    ring
  have hp_eq : ctPaperVolumeSum 1 ![1] = 1 - Real.exp 1 := by
    rw [ctPaperVolumeSum_def, huniv, Finset.sum_pair (by decide), hc0, hc1]
    simp [signCoeff_def, ctUpsilonExp_def, ctPaperPhiFactor_def, hflt]
    ring
  have hexp_gt : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hvol : volume.real (ctSingleInputReachableRegion A b 1) = 2 * (Real.exp 1 - 1) := by
    rw [hA_diag, volumeReal_ctSingleInputReachableRegion_diagonal_eq b
      (fun i ↦ by fin_cases i; norm_num)
      (fun i j _ ↦ Subsingleton.elim i j)
      (fun i j h ↦ by fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ h)) zero_lt_one,
      hs_eq, abs_of_neg (sub_neg.mpr hexp_gt), neg_sub]
    simp [b]
  have hrhs : (2 : ℝ) ^ 1 * |(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.det *
      ∏ i : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b) i| *
      ctPaperVolumeSum 1 ![1] = 2 * (1 - Real.exp 1) := by
    rw [hp_eq]; simp [b]
  refine ⟨hvol, hrhs, ?_⟩
  rw [hvol, hrhs]; linarith

/-- **Counterexample to `\label{eq:e220293}`–`\label{eq:e220294}` (`n = 2`)**:
for `n = 2, A = Matrix.diagonal ![-1, 2], b = ![1, 1], T = 1`, `volume.real < 4` whereas both
`4 * ctPaperVolumeSum` and `4 * |ctPaperVolumeSum|` exceed `24`. -/
theorem errata_thm7_n2_sign_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
    let b : Fin 2 → ℝ := ![1, 1]
    let rhsSigned := (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det *
        ∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
        ctPaperVolumeSum 1 ![-1, 2]
    let rhsAbs := (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det *
        ∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
        |ctPaperVolumeSum 1 ![-1, 2]|
    volume.real (ctSingleInputReachableRegion A b 1) < 4 ∧
      24 < rhsSigned ∧
      volume.real (ctSingleInputReachableRegion A b 1) ≠ rhsSigned ∧
      volume.real (ctSingleInputReachableRegion A b 1) ≠ rhsAbs := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
  set b : Fin 2 → ℝ := ![1, 1]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hc_empty : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hc01 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  have hflt01 : ({0, 1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = {1} := by
    decide
  have hflt11 : ({0, 1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by
    decide
  have hflt0 : ({0} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = ∅ := by decide
  have hflt1 : ({1} : Finset (Fin 2)).filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by decide
  have hs_pair : ctSignedPhiFactor (![-1, 2] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) = -3 / 2 := by
    rw [ctSignedPhiFactor_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hflt01, hflt11, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
    norm_num
  have hp_pair : ctPaperPhiFactor (![-1, 2] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) = -3 / 2 := by
    rw [ctPaperPhiFactor_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hflt01, hflt11, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
    norm_num
  have hs_0 : ctSignedPhiFactor (![-1, 2] : Fin 2 → ℝ) {0} = -1 := by
    rw [ctSignedPhiFactor_singleton]; norm_num
  have hs_1 : ctSignedPhiFactor (![-1, 2] : Fin 2 → ℝ) {1} = 1 / 2 := by
    rw [ctSignedPhiFactor_singleton]; norm_num
  have hp_0 : ctPaperPhiFactor (![-1, 2] : Fin 2 → ℝ) {0} = -1 := by
    rw [ctPaperPhiFactor_def, Finset.prod_singleton, Finset.prod_singleton, hflt0,
      Finset.prod_empty, abs_one, one_mul]
    norm_num
  have hp_1 : ctPaperPhiFactor (![-1, 2] : Fin 2 → ℝ) {1} = 1 / 2 := by
    rw [ctPaperPhiFactor_def, Finset.prod_singleton, Finset.prod_singleton, hflt1,
      Finset.prod_empty, abs_one, one_mul]
    norm_num
  have hc_sums :
      ctSignedVolumeSum 1 (![-1, 2] : Fin 2 → ℝ) =
        -3 / 2 + Real.exp (-1) / 2 - Real.exp 2 / 2 + 3 * Real.exp 1 / 2 ∧
      ctPaperVolumeSum 1 (![-1, 2] : Fin 2 → ℝ) =
        -3 / 2 - Real.exp (-1) / 2 + Real.exp 2 / 2 + 3 * Real.exp 1 / 2 := by
    have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    have hups0 : ctUpsilonExp (![-1, 2] : Fin 2 → ℝ) ({0} : Finset (Fin 2)) 1 = Real.exp (-1) := by
      simp [ctUpsilonExp_def]
    have hups1 : ctUpsilonExp (![-1, 2] : Fin 2 → ℝ) ({1} : Finset (Fin 2)) 1 = Real.exp 2 := by
      simp [ctUpsilonExp_def]
    have hups01 : ctUpsilonExp (![-1, 2] : Fin 2 → ℝ) ({0, 1} : Finset (Fin 2)) 1 = Real.exp 1 := by
      rw [ctUpsilonExp_def, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      norm_num
    constructor
    · rw [ctSignedVolumeSum_def, huniv, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hc_empty, hc0, hc1, hc01, ctSignCoeff_empty, ctUpsilonExp_empty, ctSignedPhiFactor_empty,
        hs_pair, hs_0, hs_1, hups0, hups1, hups01]
      simp [ctSignCoeff_def, signCoeff_def, hc0, hc1, hcard01]
      ring
    · rw [ctPaperVolumeSum_def, huniv, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hc_empty, hc0, hc1, hc01, signCoeff_empty, ctUpsilonExp_empty, ctPaperPhiFactor_empty,
        hp_pair, hp_0, hp_1, hups0, hups1, hups01]
      simp [signCoeff_def, hcard01]
      ring
  have he1_lo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (2.719 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hem1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hem1_prod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [hem1, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos 1))]
  have hem1_hi : Real.exp (-1) < 0.37 := by
    rw [hem1, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hem1_lo : (0.36 : ℝ) < Real.exp (-1) := by
    rw [hem1, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
  have hs_abs_lt : |ctSignedVolumeSum 1 (![-1, 2] : Fin 2 → ℝ)| < 1 := by
    rw [hc_sums.1, abs_lt]
    constructor <;> nlinarith [Real.exp_pos 1]
  have hp_gt : 6 < ctPaperVolumeSum 1 (![-1, 2] : Fin 2 → ℝ) := by
    rw [hc_sums.2]; nlinarith [Real.exp_pos 1]
  have hvol_lt : volume.real (ctSingleInputReachableRegion A b 1) < 4 := by
    rw [volumeReal_ctSingleInputReachableRegion_diagonal_eq b
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso; simp at hij; norm_num at hij
        · exfalso; simp at hij; norm_num at hij
        · rfl)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> simp; norm_num)
      zero_lt_one]
    have hpref : (2 : ℝ) ^ 2 * |∏ i : Fin 2, b i| = 4 := by
      simp [b, Fin.prod_univ_two]; norm_num
    rw [hpref]; linarith
  have hrhs_pre : (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det *
      ∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| = 4 := by
    simp [b, Fin.prod_univ_two]; norm_num
  have hrhs_gt : 24 < (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det *
      ∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
      ctPaperVolumeSum 1 ![-1, 2] := by
    rw [hrhs_pre]; linarith
  have habs_gt : 24 < (2 : ℝ) ^ 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det *
      ∏ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i| *
      |ctPaperVolumeSum 1 ![-1, 2]| := by
    rw [hrhs_pre, abs_of_pos (by linarith : 0 < ctPaperVolumeSum 1 ![-1, 2])]; linarith
  refine ⟨hvol_lt, hrhs_gt, ?_, ?_⟩ <;> linarith

/-- **Counterexample to the unguarded denominator in `\label{eq:e220299}`**:
for `n = 1, W = 1, b = [1], lam = [-1], T = 1`, `ctCircumscribedSideLength W b lam 1 0 =
  1 - Real.exp (-1) > 0`, whereas dividing by `lam 0` instead of `|lam 0|` yields the negative
value `-(1 - Real.exp (-1)) < 0`. -/
theorem errata_eq99_ctSideLength_sign_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let lam : Fin 1 → ℝ := ![-1]
    0 < ctCircumscribedSideLength W b lam 1 0 ∧
      |dotProduct (W.row 0) b| * |1 - Real.exp (lam 0 * 1)| / lam 0 < 0 ∧
      |dotProduct (W.row 0) b| * (1 - Real.exp (lam 0 * 1)) / lam 0 < 0 ∧
      ctCircumscribedSideLength W b lam 1 0 ≠
        |dotProduct (W.row 0) b| * |1 - Real.exp (lam 0 * 1)| / lam 0 ∧
      ctCircumscribedSideLength W b lam 1 0 ≠
        |dotProduct (W.row 0) b| * (1 - Real.exp (lam 0 * 1)) / lam 0 := by
  dsimp only
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 < ctCircumscribedSideLength 1 ![1] ![-1] 1 0 := by
    rw [ctCircumscribedSideLength_def]
    simp [abs_of_pos (sub_pos.mpr hexp_lt), dotProduct]
  have hval1 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
      |1 - Real.exp ((![-1] : Fin 1 → ℝ) 0 * 1)| / (![-1] : Fin 1 → ℝ) 0 =
      -(1 - Real.exp (-1 : ℝ)) := by
    simp [abs_of_pos (sub_pos.mpr hexp_lt), dotProduct]; ring
  have hval2 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
      (1 - Real.exp ((![-1] : Fin 1 → ℝ) 0 * 1)) / (![-1] : Fin 1 → ℝ) 0 =
      -(1 - Real.exp (-1 : ℝ)) := by
    simp [dotProduct]; ring
  have hneg1 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
      |1 - Real.exp ((![-1] : Fin 1 → ℝ) 0 * 1)| / (![-1] : Fin 1 → ℝ) 0 < 0 := by
    rw [hval1]; linarith
  have hneg2 : |dotProduct ((1 : Matrix (Fin 1) (Fin 1) ℝ).row 0) ![1]| *
      (1 - Real.exp ((![-1] : Fin 1 → ℝ) 0 * 1)) / (![-1] : Fin 1 → ℝ) 0 < 0 := by
    rw [hval2]; linarith
  exact ⟨hpos, hneg1, hneg2, ne_of_gt (lt_trans hneg1 hpos), ne_of_gt (lt_trans hneg2 hpos)⟩

end Papers.arxiv_2210_08480
