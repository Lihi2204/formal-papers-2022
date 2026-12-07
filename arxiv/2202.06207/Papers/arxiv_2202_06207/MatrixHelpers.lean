module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems",
   arXiv:2202.06207 (v2), https://arxiv.org/abs/2202.06207. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Inequalities and MIMO Water-Filling Helpers

This module establishes the complex positive-semidefinite determinant inequalities, dirty-paper
coding (DPC) outer-product determinant bounds, and multiple-input multiple-output (MIMO)
water-filling optimization and high-SNR asymptotics used in the downlink and uplink ISAC
performance analysis of Ouyang, Liu, and Yang (arXiv:2202.06207v2), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2202_06207.posSemidef_det_le_prod_diag` — Hadamard's determinant inequality
  $\mathrm{Re}(\det A) \le \prod_i \mathrm{Re}(A_{ii})$ for complex positive-semidefinite matrices.
* `Papers.arxiv_2202_06207.posSemidef_det_le_trace_div_pow` — trace-determinant AM-GM bound
  $\mathrm{Re}(\det A) \le (\mathrm{Re}(\mathrm{tr}\, A) / n)^n$.
* `Papers.arxiv_2202_06207.one_add_trace_le_det_one_add` — spectral lower bound
  $1 + \mathrm{Re}(\mathrm{tr}\, A) \le \mathrm{Re}(\det(I + A))$.
* `Papers.arxiv_2202_06207.posSemidef_eigenvalues_le_trace`,
  `Papers.arxiv_2202_06207.posSemidef_le_trace_smul_one`, and
  `Papers.arxiv_2202_06207.posSemidef_det_le_of_le` — spectral and Loewner order bounds.
* `Papers.arxiv_2202_06207.posDef_inv_trace_le` — inverse trace bound
  $\mathrm{Re}(\mathrm{tr}(W^{-1})) \le K \cdot \mathrm{Re}(\mathrm{tr}\, W)^{K-1} /
  \mathrm{Re}(\det W)$.
* `Papers.arxiv_2202_06207.sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose`,
  `Papers.arxiv_2202_06207.det_one_add_sum_outer_ge_equal_power`, and
  `Papers.arxiv_2202_06207.det_one_add_sum_outer_le_hadamard` — lower and upper bounds on
  $\mathrm{Re}\det(I_M + \sum_{k=1}^K p_k \mathbf{h}_k \mathbf{h}_k^{\mathsf{H}})$ for DPC.
* `Papers.arxiv_2202_06207.waterFillingTotalPower`,
  `Papers.arxiv_2202_06207.waterFillingTotalPower_def`,
  `Papers.arxiv_2202_06207.existsUnique_waterLevel`,
  `Papers.arxiv_2202_06207.waterLevel`,
  `Papers.arxiv_2202_06207.waterLevel_pos`,
  `Papers.arxiv_2202_06207.waterFillingTotalPower_waterLevel`,
  `Papers.arxiv_2202_06207.waterLevel_eq_of_eq`,
  `Papers.arxiv_2202_06207.waterFillingAlloc`,
  `Papers.arxiv_2202_06207.waterFillingAlloc_def`,
  `Papers.arxiv_2202_06207.waterFillingAlloc_nonneg`,
  `Papers.arxiv_2202_06207.waterFillingAlloc_zero_right`, and
  `Papers.arxiv_2202_06207.sum_waterFillingAlloc` — water-level existence, uniqueness, and
  power allocation properties.
* `Papers.arxiv_2202_06207.sum_logb_waterFilling_le`,
  `Papers.arxiv_2202_06207.logb_det_one_add_smul_conjTranspose_mul_le_waterFilling`,
  `Papers.arxiv_2202_06207.exists_waveform_eq_waterFilling`, and
  `Papers.arxiv_2202_06207.tendsto_waterFilling_sub_highSNR` — optimality of water-filling
  for MIMO mutual information, achieving waveform construction, and high-SNR slope limit.

## Source correspondence

* Appendix A and Appendix B (high-SNR downlink DPC sum-rate asymptotics):
  `det_one_add_sum_outer_ge_equal_power`, `det_one_add_sum_outer_le_hadamard`, and
  `posDef_inv_trace_le`.
* Section III-B and Appendix D (downlink sensing mutual information maximization via
  water-filling and its high-SNR limit):
  `logb_det_one_add_smul_conjTranspose_mul_le_waterFilling`,
  `exists_waveform_eq_waterFilling`, and `tendsto_waterFilling_sub_highSNR`.
* Section IV-B (uplink sensing mutual information maximization):
  specialized from the same water-filling results at unit noise scaling.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2202_06207

private lemma eigenvectorUnitary_mul_conjTranspose {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) :
    (hR.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
      (hR.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem hR.eigenvectorUnitary.2

private lemma eigenvectorUnitary_conjTranspose_mul {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) :
    (hR.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *
      (hR.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem hR.eigenvectorUnitary.2

/-! ### Hadamard's inequality and determinant bounds for complex `PosSemidef` matrices -/

/-- Hadamard's determinant inequality for complex positive-semidefinite matrices: the real part
of the determinant is at most the product of the real parts of the diagonal entries. -/
theorem posSemidef_det_le_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    A.det.re ≤ ∏ i : Fin n, (A i i).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := A.submatrix e e
    have hB : B.PosSemidef := hA.submatrix e
    have hB_blocks : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂
        B.toBlocks₁₂ᴴ B.toBlocks₂₂ := by
      have h21 : B.toBlocks₂₁ = B.toBlocks₁₂ᴴ := by
        ext i j
        exact (hB.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
      rw [← h21, Matrix.fromBlocks_toBlocks]
    have hdet_le : B.det ≤ B.toBlocks₁₁.det * B.toBlocks₂₂.det := by
      rw [hB_blocks]
      exact (hB_blocks ▸ hB).det_fromBlocks_le
    have hB₁₁ : B.toBlocks₁₁.PosSemidef := hB.toBlocks₁₁
    have hB₂₂ : B.toBlocks₂₂.PosSemidef := hB.toBlocks₂₂
    have hdet_re : B.det.re ≤ B.toBlocks₁₁.det.re * B.toBlocks₂₂.det.re := by
      have hre := (Complex.le_def.mp hdet_le).1
      rw [← hB₁₁.isHermitian.ofReal_re_det, ← hB₂₂.isHermitian.ofReal_re_det] at hre
      simpa [← Complex.ofReal_mul] using hre
    have hdet22 : B.toBlocks₂₂.det.re = (A (Fin.last n) (Fin.last n)).re := by
      rw [Matrix.det_unique]
      have hlast : e (Sum.inr 0) = Fin.last n := Fin.ext (Nat.add_zero n)
      simp [B, Matrix.toBlocks₂₂, hlast]
    have hB11_eq : B.toBlocks₁₁ = A.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      rfl
    have hih : B.toBlocks₁₁.det.re ≤ ∏ i : Fin n, (A i.castSucc i.castSucc).re := by
      rw [hB11_eq]
      exact ih (hB11_eq ▸ hB₁₁)
    rw [← Matrix.det_submatrix_equiv_self e A]
    change B.det.re ≤ _
    rw [Fin.prod_univ_castSucc]
    calc B.det.re ≤ B.toBlocks₁₁.det.re * B.toBlocks₂₂.det.re := hdet_re
      _ ≤ (∏ i : Fin n, (A i.castSucc i.castSucc).re) * (A (Fin.last n) (Fin.last n)).re := by
        rw [hdet22]
        exact mul_le_mul_of_nonneg_right hih (hdet22 ▸ hB₂₂.re_det_nonneg)

/-- The determinant-trace inequality for complex positive-semidefinite matrices:
$\mathrm{Re}(\det A) \le (\mathrm{Re}(\mathrm{tr}\, A) / n)^n$. -/
theorem posSemidef_det_le_trace_div_pow {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    A.det.re ≤ (A.trace.re / (n : ℝ)) ^ n := by
  let d : Fin n → ℝ := fun i ↦ (A i i).re
  have hd : ∀ i : Fin n, 0 ≤ d i := fun i ↦ (Complex.le_def.mp hA.diag_nonneg).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ ↦ (1 : ℝ)) d
    (fun _ _ ↦ zero_le_one) (by simp [hn_pos]) (fun i _ ↦ hd i)
  have hsum_w : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  have htr : ∑ i : Fin n, 1 * d i = A.trace.re := by
    simp [d, Matrix.trace, Complex.re_sum]
  rw [hsum_w, htr] at hamgm
  have hprod_eq : ∏ i : Fin n, d i ^ (1 : ℝ) = ∏ i : Fin n, d i :=
    Finset.prod_congr rfl fun i _ ↦ Real.rpow_one (d i)
  rw [hprod_eq] at hamgm
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, d i := Finset.prod_nonneg fun i _ ↦ hd i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hamgm n
  rw [Real.rpow_inv_natCast_pow hprod_nonneg hn_ne] at hpow
  exact (posSemidef_det_le_prod_diag hA).trans hpow

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- For a complex positive-semidefinite matrix $A$,
$1 + \mathrm{Re}(\mathrm{tr}\, A) \le \mathrm{Re}(\det(I + A))$. -/
theorem one_add_trace_le_det_one_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    1 + A.trace.re ≤ (1 + A).det.re := by
  have h1 : 1 + A = 1 - (-1 : ℂ) • A := by simp
  have hdet : (1 + A).det.re = ∏ i : Fin n, (1 + hA.isHermitian.eigenvalues i) := by
    rw [h1, hA.isHermitian.det_one_sub_smul (-1)]
    have hprod : (∏ j : Fin n, (1 - (-1 : ℂ) * (hA.isHermitian.eigenvalues j : ℂ))) =
        ((∏ i : Fin n, (1 + hA.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)
  have htr : A.trace.re = ∑ i : Fin n, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum]
  rw [hdet, htr]
  exact one_add_sum_le_prod_one_add Finset.univ fun i _ ↦ hA.eigenvalues_nonneg i

/-- Each eigenvalue of a complex positive-semidefinite matrix is bounded above by the real part
of its trace. -/
theorem posSemidef_eigenvalues_le_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i : Fin n) :
    hA.isHermitian.eigenvalues i ≤ A.trace.re := by
  have htr : A.trace.re = ∑ j : Fin n, hA.isHermitian.eigenvalues j := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum]
  rw [htr]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Every complex positive-semidefinite matrix $A$ satisfies $A \le \mathrm{Re}(\mathrm{tr}\, A) I$
in the Loewner order. -/
theorem posSemidef_le_trace_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    A ≤ (A.trace.re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.le_iff]
  have hdiag : (Matrix.diagonal fun i ↦ ((A.trace.re - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      (A.trace.re : ℂ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdiff : (A.trace.re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A =
      Unitary.conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((A.trace.re - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hdiag, map_sub, map_smul, map_one, ← hA.isHermitian.spectral_theorem]
  have hunit : IsUnit (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) :=
    Unitary.isUnit_coe
  rw [hdiff, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff hunit,
    Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.le_def.mpr ⟨sub_nonneg.mpr (posSemidef_eigenvalues_le_trace hA i), rfl⟩

/-- Monotonicity of the real part of the determinant under the Loewner order on complex
positive-semidefinite matrices. -/
theorem posSemidef_det_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hAB : A ≤ B) :
    A.det.re ≤ B.det.re :=
  (Complex.le_def.mp (hA.det_le_det hAB)).1

/-- For a $K \times K$ ($K \ge 1$) complex positive-definite matrix $W$,
$\mathrm{Re}(\mathrm{tr}(W^{-1})) \le K \cdot \mathrm{Re}(\mathrm{tr}\, W)^{K - 1} /
\mathrm{Re}(\det W)$. -/
theorem posDef_inv_trace_le {K : ℕ} (hK : 1 ≤ K) {W : Matrix (Fin K) (Fin K) ℂ} (hW : W.PosDef) :
    W⁻¹.trace.re ≤ (K : ℝ) * (W.trace.re) ^ (K - 1) / W.det.re := by
  let U : Matrix (Fin K) (Fin K) ℂ := hW.isHermitian.eigenvectorUnitary
  let μ : Fin K → ℝ := hW.isHermitian.eigenvalues
  let Dinv : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ))
  have hU_mem := hW.isHermitian.eigenvectorUnitary.2
  have hW_spec : W = U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hW.isHermitian.spectral_theorem
  have hW_inv : W⁻¹ = U * Dinv * star U := by
    apply Matrix.inv_eq_right_inv
    rw [hW_spec]
    have hmul : U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U * (U * Dinv * star U) =
        U * (Matrix.diagonal (RCLike.ofReal ∘ μ) * (star U * U) * Dinv) * star U := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Unitary.star_mul_self_of_mem hU_mem, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have hd1 : Matrix.diagonal (fun i ↦ (RCLike.ofReal ∘ μ) i * (((μ i)⁻¹ : ℝ) : ℂ)) =
        (1 : Matrix (Fin K) (Fin K) ℂ) := by
      rw [← Matrix.diagonal_one]
      congr 1
      ext i
      dsimp only [Function.comp_apply]
      rw [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (hW.eigenvalues_pos i).ne', RCLike.ofReal_one]
    rw [hd1, Matrix.mul_one, Unitary.mul_star_self_of_mem hU_mem]
  have htr_inv : W⁻¹.trace.re = ∑ i : Fin K, (μ i)⁻¹ := by
    rw [hW_inv, Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hU_mem, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp [Complex.re_sum]
  have hdet_eq : W.det.re = ∏ j : Fin K, μ j := by
    rw [hW.isHermitian.det_eq_prod_eigenvalues]
    simp [μ, ← Complex.ofReal_prod]
  have hdet_pos : 0 < W.det.re := by
    rw [hdet_eq]
    exact Finset.prod_pos fun j _ ↦ hW.eigenvalues_pos j
  have hterm (i : Fin K) : (μ i)⁻¹ ≤ (W.trace.re) ^ (K - 1) / W.det.re := by
    have hprod_split : W.det.re = μ i * ∏ j ∈ Finset.univ.erase i, μ j := by
      rw [hdet_eq, ← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i)]
    have hinv_eq : (μ i)⁻¹ = (∏ j ∈ Finset.univ.erase i, μ j) / W.det.re := by
      have hμ_ne : μ i ≠ 0 := (hW.eigenvalues_pos i).ne'
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, μ j) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ hW.eigenvalues_pos j).ne'
      rw [hprod_split]
      field_simp
    rw [hinv_eq]
    refine div_le_div_of_nonneg_right ?_ hdet_pos.le
    calc ∏ j ∈ Finset.univ.erase i, μ j
        ≤ ∏ _j ∈ Finset.univ.erase i, W.trace.re :=
          Finset.prod_le_prod₀ (fun j _ ↦ (hW.eigenvalues_pos j).le)
            (fun j _ ↦ posSemidef_eigenvalues_le_trace hW.posSemidef j)
      _ = (W.trace.re) ^ (K - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [htr_inv]
  calc ∑ i : Fin K, (μ i)⁻¹
      ≤ ∑ _i : Fin K, ((W.trace.re) ^ (K - 1) / W.det.re) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (K : ℝ) * ((W.trace.re) ^ (K - 1) / W.det.re) := by simp
    _ = (K : ℝ) * (W.trace.re) ^ (K - 1) / W.det.re := by
        have hK_nonneg : 0 ≤ (K : ℝ) := hK_pos.le
        exact (mul_div_assoc (K : ℝ) _ W.det.re).symm

/-! ### DPC outer-product determinant bounds -/

/-- Weighted sum of column rank-one outer products equals $H \mathrm{diag}(p) H^{\mathsf{H}}$. -/
theorem sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose {M K : ℕ}
    (H : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → ℝ) :
    ∑ k : Fin K, (p k : ℂ) •
      Matrix.vecMulVec (fun i ↦ H i k) (star fun i ↦ H i k) =
      H * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Hᴴ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.conjTranspose_apply]
  ring

/-- Equal-power lower bound on the dirty-paper coding determinant:
$(p_{\mathrm{c}} / K)^K \mathrm{Re}(\det(H^{\mathsf{H}} H)) \le
\mathrm{Re}(\det(I_M + \sum_{k=1}^K (p_{\mathrm{c}} / K)
\mathbf{h}_k \mathbf{h}_k^{\mathsf{H}}))$. -/
theorem det_one_add_sum_outer_ge_equal_power {M K : ℕ} (hK : 1 ≤ K)
    (H : Matrix (Fin M) (Fin K) ℂ) {p_c : ℝ} (hpc : 0 ≤ p_c) :
    (p_c / (K : ℝ)) ^ K * (Hᴴ * H).det.re ≤
      (1 + ∑ k : Fin K, ((p_c / (K : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (fun i ↦ H i k) (star fun i ↦ H i k)).det.re := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set q : ℝ := p_c / (K : ℝ)
  have hq : 0 ≤ q := div_nonneg hpc hK_pos.le
  have hsum_eq : ∑ k : Fin K, (q : ℂ) •
      Matrix.vecMulVec (fun i ↦ H i k) (star fun i ↦ H i k) = ((q : ℂ) • H) * Hᴴ := by
    rw [sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose H (fun _ ↦ q)]
    have hdiag : Matrix.diagonal (fun _ : Fin K ↦ (q : ℂ)) =
        (q : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hsylv : (1 + ((q : ℂ) • H) * Hᴴ).det = (1 + (q : ℂ) • (Hᴴ * H)).det := by
    rw [Matrix.det_one_add_mul_comm, Matrix.mul_smul]
  have hA : ((q : ℂ) • (Hᴴ * H)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self H).smul (Complex.le_def.mpr ⟨hq, rfl⟩)
  have hle : (q : ℂ) • (Hᴴ * H) ≤ 1 + (q : ℂ) • (Hᴴ * H) := by
    rw [Matrix.le_iff]
    simpa using Matrix.PosSemidef.one
  have hdet_le := posSemidef_det_le_of_le hA hle
  have hdet_smul : ((q : ℂ) • (Hᴴ * H)).det.re = q ^ K * (Hᴴ * H).det.re := by
    have hherm : (Hᴴ * H).det = ((Hᴴ * H).det.re : ℂ) :=
      (Matrix.isHermitian_conjTranspose_mul_self H).ofReal_re_det.symm
    conv_lhs =>
      rw [Matrix.det_smul, Fintype.card_fin, hherm, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
  rw [hsum_eq, hsylv]
  linarith

/-- Hadamard upper bound on the dirty-paper coding determinant under total power budget
$\sum_{k=1}^K p_k \le p_{\mathrm{c}}$ when $H^{\mathsf{H}} H \succ 0$. -/
theorem det_one_add_sum_outer_le_hadamard {M K : ℕ} (hK : 1 ≤ K)
    {H : Matrix (Fin M) (Fin K) ℂ} (hW : (Hᴴ * H).PosDef)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) {p_c : ℝ} (hpc : 0 < p_c)
    (hsum : ∑ k : Fin K, p k ≤ p_c) :
    (1 + ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (fun i ↦ H i k) (star fun i ↦ H i k)).det.re ≤
      (p_c / (K : ℝ)) ^ K * (Hᴴ * H).det.re * (1 + (Hᴴ * H)⁻¹.trace.re / p_c) ^ K := by
  set W : Matrix (Fin K) (Fin K) ℂ := Hᴴ * H
  set P : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal (fun k ↦ (p k : ℂ))
  have hsum_eq : 1 + ∑ k : Fin K, (p k : ℂ) •
      Matrix.vecMulVec (fun i ↦ H i k) (star fun i ↦ H i k) = 1 + (H * P) * Hᴴ := by
    rw [sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose, Matrix.mul_assoc]
  have hsylv : (1 + (H * P) * Hᴴ).det = (1 + W * P).det := by
    rw [Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
  have hW_unit : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hfactor : 1 + W * P = W * (W⁻¹ + P) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv W hW_unit]
  have hP : P.PosSemidef :=
    Matrix.PosSemidef.diagonal fun k ↦ Complex.le_def.mpr ⟨hp k, rfl⟩
  have hWP : (W⁻¹ + P).PosSemidef := hW.inv.posSemidef.add hP
  have hdet_prod : (1 + W * P).det.re = W.det.re * (W⁻¹ + P).det.re := by
    have hW_re : W.det = (W.det.re : ℂ) := hW.isHermitian.ofReal_re_det.symm
    have hWP_re : (W⁻¹ + P).det = ((W⁻¹ + P).det.re : ℂ) := hWP.isHermitian.ofReal_re_det.symm
    conv_lhs =>
      rw [hfactor, Matrix.det_mul, hW_re, hWP_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hhadamard := posSemidef_det_le_trace_div_pow hK hWP
  have htr_le : (W⁻¹ + P).trace.re ≤ W⁻¹.trace.re + p_c := by
    have htrP : P.trace.re = ∑ k : Fin K, p k := by
      simp [P, Matrix.trace_diagonal, Complex.re_sum]
    rw [Matrix.trace_add, Complex.add_re, htrP]
    linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htr_nonneg : 0 ≤ (W⁻¹ + P).trace.re := (Complex.le_def.mp hWP.trace_nonneg).1
  have hdiv_le : (W⁻¹ + P).trace.re / (K : ℝ) ≤ (p_c / (K : ℝ)) * (1 + W⁻¹.trace.re / p_c) := by
    have hrhs : (p_c / (K : ℝ)) * (1 + W⁻¹.trace.re / p_c) = (W⁻¹.trace.re + p_c) / (K : ℝ) := by
      have hpc_ne : p_c ≠ 0 := hpc.ne'
      field_simp
      ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right htr_le hK_pos.le
  have hpow_le : ((W⁻¹ + P).trace.re / (K : ℝ)) ^ K ≤
      (p_c / (K : ℝ)) ^ K * (1 + W⁻¹.trace.re / p_c) ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (div_nonneg htr_nonneg hK_pos.le) hdiv_le K
  rw [hsum_eq, hsylv, hdet_prod]
  calc W.det.re * (W⁻¹ + P).det.re
      ≤ W.det.re * ((W⁻¹ + P).trace.re / (K : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_left hhadamard hW.posSemidef.re_det_nonneg
    _ ≤ W.det.re * ((p_c / (K : ℝ)) ^ K * (1 + W⁻¹.trace.re / p_c) ^ K) :=
        mul_le_mul_of_nonneg_left hpow_le hW.posSemidef.re_det_nonneg
    _ = (p_c / (K : ℝ)) ^ K * W.det.re * (1 + W⁻¹.trace.re / p_c) ^ K := by ring

/-! ### MIMO water-filling optimization and high-SNR asymptotics -/

/-- Total allocated power $\sum_{m=1}^M \max(0, w - g_m^{-1})$ as a function of water level $w$. -/
@[expose] def waterFillingTotalPower {M : ℕ} (g : Fin M → ℝ) (w : ℝ) : ℝ :=
  ∑ m : Fin M, max 0 (w - (g m)⁻¹)

/-- Unfolding lemma for `waterFillingTotalPower`. -/
theorem waterFillingTotalPower_def {M : ℕ} (g : Fin M → ℝ) (w : ℝ) :
    waterFillingTotalPower g w = ∑ m : Fin M, max 0 (w - (g m)⁻¹) :=
  rfl

private lemma continuous_waterFillingTotalPower {M : ℕ} (g : Fin M → ℝ) :
    Continuous (waterFillingTotalPower g) := by
  unfold waterFillingTotalPower
  have hsum (s : Finset (Fin M)) : Continuous (fun w : ℝ ↦ ∑ m ∈ s, max 0 (w - (g m)⁻¹)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.max (continuous_id.sub continuous_const)).add ih
  exact hsum Finset.univ

private lemma waterFillingTotalPower_zero_of_pos {M : ℕ} {g : Fin M → ℝ} (hg : ∀ m, 0 < g m) :
    waterFillingTotalPower g 0 = 0 := by
  unfold waterFillingTotalPower
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  exact max_eq_left (by linarith [inv_pos.mpr (hg m)])

/-- Existence and uniqueness of the positive water level achieving total power $P > 0$. -/
theorem existsUnique_waterLevel {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ} (hg : ∀ m, 0 < g m)
    {P : ℝ} (hP : 0 < P) :
    ∃! w : ℝ, 0 < w ∧ waterFillingTotalPower g w = P := by
  let f : ℝ → ℝ := waterFillingTotalPower g
  let w₁ : ℝ := P + ∑ m : Fin M, (g m)⁻¹
  have hw₁_pos : 0 < w₁ := by
    have hsum_nonneg : 0 ≤ ∑ m : Fin M, (g m)⁻¹ :=
      Finset.sum_nonneg fun m _ ↦ (inv_pos.mpr (hg m)).le
    linarith
  have hP_le_fw₁ : P ≤ f w₁ := by
    let m₀ : Fin M := ⟨0, hM⟩
    have hm₀_le : (g m₀)⁻¹ ≤ ∑ m : Fin M, (g m)⁻¹ :=
      Finset.single_le_sum (fun m _ ↦ (inv_pos.mpr (hg m)).le) (Finset.mem_univ m₀)
    have hterm_le : P ≤ max 0 (w₁ - (g m₀)⁻¹) :=
      le_max_of_le_right (by dsimp [w₁]; linarith)
    exact hterm_le.trans (Finset.single_le_sum
      (fun m _ ↦ le_max_left 0 (w₁ - (g m)⁻¹)) (Finset.mem_univ m₀))
  have hivt := intermediate_value_Icc hw₁_pos.le (continuous_waterFillingTotalPower g).continuousOn
  obtain ⟨w, hw_mem, hw_eq⟩ := hivt ⟨by linarith [waterFillingTotalPower_zero_of_pos hg], hP_le_fw₁⟩
  have hw_pos : 0 < w := by
    rcases hw_mem.1.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, waterFillingTotalPower_zero_of_pos hg] at hw_eq
      linarith
    · exact hpos
  refine ⟨w, ⟨hw_pos, hw_eq⟩, ?_⟩
  rintro w' ⟨_, hw'_eq⟩
  by_contra hne
  rcases lt_trichotomy w' w with hlt | rfl | hgt
  · have hex_pos : ∃ m : Fin M, 0 < max 0 (w' - (g m)⁻¹) := by
      by_contra! hall
      have hzero : f w' = 0 := Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (le_max_left 0 _)
      linarith
    obtain ⟨m₀, hm₀⟩ := hex_pos
    have hm₀_gt : 0 < w' - (g m₀)⁻¹ := by
      rcases lt_max_iff.mp hm₀ with h0 | hpos
      · exact absurd h0 (lt_irrefl 0)
      · exact hpos
    have hlt_sum : f w' < f w := by
      refine Finset.sum_lt_sum (fun m _ ↦ max_le_max_left 0 (by linarith))
        ⟨m₀, Finset.mem_univ m₀, ?_⟩
      rw [max_eq_right hm₀_gt.le]
      exact lt_max_of_lt_right (by linarith)
    linarith
  · exact hne rfl
  · have hex_pos : ∃ m : Fin M, 0 < max 0 (w - (g m)⁻¹) := by
      by_contra! hall
      have hzero : f w = 0 := Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (le_max_left 0 _)
      linarith
    obtain ⟨m₀, hm₀⟩ := hex_pos
    have hm₀_gt : 0 < w - (g m₀)⁻¹ := by
      rcases lt_max_iff.mp hm₀ with h0 | hpos
      · exact absurd h0 (lt_irrefl 0)
      · exact hpos
    have hlt_sum : f w < f w' := by
      refine Finset.sum_lt_sum (fun m _ ↦ max_le_max_left 0 (by linarith))
        ⟨m₀, Finset.mem_univ m₀, ?_⟩
      rw [max_eq_right hm₀_gt.le]
      exact lt_max_of_lt_right (by linarith)
    linarith

/-- The water level $w > 0$ solving $\sum_{m=1}^M \max(0, w - g_m^{-1}) = P$, or $0$ when no
such positive water level exists. -/
@[expose] noncomputable def waterLevel {M : ℕ} (g : Fin M → ℝ) (P : ℝ) : ℝ := by
  classical
  exact if h : ∃ w : ℝ, 0 < w ∧ waterFillingTotalPower g w = P then Classical.choose h else 0

/-- The water level is strictly positive whenever $M \ge 1$, $g > 0$, and $P > 0$. -/
theorem waterLevel_pos {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ} (hg : ∀ m, 0 < g m)
    {P : ℝ} (hP : 0 < P) :
    0 < waterLevel g P := by
  rw [waterLevel]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact absurd (existsUnique_waterLevel hM hg hP).exists h

/-- The water level satisfies the total power constraint
$\sum_{m=1}^M \max(0, w - g_m^{-1}) = P$. -/
theorem waterFillingTotalPower_waterLevel {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ} (hg : ∀ m, 0 < g m)
    {P : ℝ} (hP : 0 < P) :
    waterFillingTotalPower g (waterLevel g P) = P := by
  rw [waterLevel]
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact absurd (existsUnique_waterLevel hM hg hP).exists h

/-- Any positive water level achieving total power $P$ equals `waterLevel g P`. -/
theorem waterLevel_eq_of_eq {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ} (hg : ∀ m, 0 < g m)
    {P : ℝ} (hP : 0 < P) {w : ℝ} (hw : 0 < w) (heq : waterFillingTotalPower g w = P) :
    waterLevel g P = w :=
  (existsUnique_waterLevel hM hg hP).unique
    ⟨waterLevel_pos hM hg hP, waterFillingTotalPower_waterLevel hM hg hP⟩ ⟨hw, heq⟩

/-- Optimal water-filling power allocation
$s_m^\star = \max(0, \mathrm{waterLevel}(g, P) - g_m^{-1})$. -/
@[expose] noncomputable def waterFillingAlloc {M : ℕ} (g : Fin M → ℝ) (P : ℝ) (m : Fin M) : ℝ :=
  max 0 (waterLevel g P - (g m)⁻¹)

/-- Unfolding lemma for `waterFillingAlloc`. -/
theorem waterFillingAlloc_def {M : ℕ} (g : Fin M → ℝ) (P : ℝ) (m : Fin M) :
    waterFillingAlloc g P m = max 0 (waterLevel g P - (g m)⁻¹) :=
  rfl

/-- Water-filling power allocations are nonnegative. -/
theorem waterFillingAlloc_nonneg {M : ℕ} (g : Fin M → ℝ) (P : ℝ) (m : Fin M) :
    0 ≤ waterFillingAlloc g P m :=
  le_max_left 0 _

/-- At zero total power budget, every water-filling allocation vanishes when $g > 0$. -/
theorem waterFillingAlloc_zero_right {M : ℕ} {g : Fin M → ℝ} (hg : ∀ m, 0 < g m) (m : Fin M) :
    waterFillingAlloc g 0 m = 0 := by
  rw [waterFillingAlloc_def, waterLevel]
  split_ifs with h
  · have hsum := (Classical.choose_spec h).2
    unfold waterFillingTotalPower at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ le_max_left 0 _).mp
      hsum m (Finset.mem_univ m)
  · exact max_eq_left (by linarith [inv_pos.mpr (hg m)])

/-- The water-filling power allocations sum to the total power budget $P$. -/
theorem sum_waterFillingAlloc {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ} (hg : ∀ m, 0 < g m)
    {P : ℝ} (hP : 0 < P) :
    ∑ m : Fin M, waterFillingAlloc g P m = P :=
  waterFillingTotalPower_waterLevel hM hg hP

/-- Optimality of water-filling for parallel Gaussian channels: for any nonnegative allocation
$s_m \ge 0$ with $\sum_{m=1}^M s_m \le P$,
$\sum_{m=1}^M \log_2(1 + g_m s_m) \le \sum_{m=1}^M \log_2(1 + g_m s_m^\star)$. -/
theorem sum_logb_waterFilling_le {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ} (hg : ∀ m, 0 < g m)
    {P : ℝ} (hP : 0 < P) {s : Fin M → ℝ} (hs : ∀ m, 0 ≤ s m) (hsum : ∑ m : Fin M, s m ≤ P) :
    ∑ m : Fin M, Real.logb 2 (1 + g m * s m) ≤
      ∑ m : Fin M, Real.logb 2 (1 + g m * waterFillingAlloc g P m) := by
  set w : ℝ := waterLevel g P
  have hw : 0 < w := waterLevel_pos hM hg hP
  set sOpt : Fin M → ℝ := waterFillingAlloc g P
  have hsOpt_nonneg : ∀ m, 0 ≤ sOpt m := waterFillingAlloc_nonneg g P
  have hsOpt_sum : ∑ m : Fin M, sOpt m = P := sum_waterFillingAlloc hM hg hP
  have hpoint (m : Fin M) :
      Real.log (1 + g m * s m) - Real.log (1 + g m * sOpt m) ≤ w⁻¹ * (s m - sOpt m) := by
    have h1 : 0 < 1 + g m * s m := by nlinarith [hg m, hs m]
    have h2 : 0 < 1 + g m * sOpt m := by nlinarith [hg m, hsOpt_nonneg m]
    rw [← Real.log_div h1.ne' h2.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    refine hlog.trans ?_
    rcases le_or_gt w (g m)⁻¹ with hle | hgt
    · have hsOpt0 : sOpt m = 0 := max_eq_left (sub_nonpos.mpr hle)
      rw [hsOpt0, mul_zero, add_zero, div_one, add_sub_cancel_left, sub_zero]
      have hg_le : g m ≤ w⁻¹ := by
        have := inv_anti₀ hw hle
        rwa [inv_inv] at this
      exact mul_le_mul_of_nonneg_right hg_le (hs m)
    · have hsOpt_eq : sOpt m = w - (g m)⁻¹ := max_eq_right (sub_pos.mpr hgt).le
      have hden : 1 + g m * sOpt m = g m * w := by
        rw [hsOpt_eq]
        have hg_ne : g m ≠ 0 := (hg m).ne'
        field_simp
        ring
      rw [hden]
      have hg_ne : g m ≠ 0 := (hg m).ne'
      have hw_ne : w ≠ 0 := hw.ne'
      have halg : (1 + g m * s m) / (g m * w) - 1 = w⁻¹ * (s m - sOpt m) := by
        rw [hsOpt_eq]
        field_simp
        ring
      exact le_of_eq halg
  have hsum_log : ∑ m : Fin M, Real.log (1 + g m * s m) ≤
      ∑ m : Fin M, Real.log (1 + g m * sOpt m) := by
    have hdiff : ∑ m : Fin M, (Real.log (1 + g m * s m) - Real.log (1 + g m * sOpt m)) ≤ 0 := by
      calc ∑ m : Fin M, (Real.log (1 + g m * s m) - Real.log (1 + g m * sOpt m))
          ≤ ∑ m : Fin M, w⁻¹ * (s m - sOpt m) := Finset.sum_le_sum fun m _ ↦ hpoint m
        _ = w⁻¹ * (∑ m : Fin M, s m - ∑ m : Fin M, sOpt m) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hw).le (by linarith)
    rw [Finset.sum_sub_distrib, sub_nonpos] at hdiff
    exact hdiff
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Real.logb, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hsum_log hlog2.le

private lemma det_one_add_smul_conjTranspose_mul_eq {M L : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) {c : ℝ} (hc : 0 < c)
    (S : Matrix (Fin M) (Fin L) ℂ) :
    (1 + (c : ℂ) • (Sᴴ * R * S)).det =
      (1 + Matrix.diagonal (fun m ↦ (Real.sqrt (c * hR.isHermitian.eigenvalues m) : ℂ)) *
        ((hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ * (S * Sᴴ) *
          (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)) *
        Matrix.diagonal (fun m ↦ (Real.sqrt (c * hR.isHermitian.eigenvalues m) : ℂ))).det := by
  let U : Matrix (Fin M) (Fin M) ℂ := hR.isHermitian.eigenvectorUnitary
  let eig : Fin M → ℝ := hR.isHermitian.eigenvalues
  let G : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun m ↦ (Real.sqrt (c * eig m) : ℂ))
  have hG_herm : Gᴴ = G := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hG_sq : G * G = (c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ eig) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hm : 0 ≤ c * eig i := mul_nonneg hc.le (hR.posSemidef.eigenvalues_nonneg i)
      simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply, Function.comp_apply,
        smul_eq_mul]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm]
      exact Complex.ofReal_mul c (eig i)
    · simp [hij]
  have hR_spec : R = U * Matrix.diagonal (RCLike.ofReal ∘ eig) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, eig, Unitary.conjStarAlgAut_apply] using hR.isHermitian.spectral_theorem
  have hinner : (c : ℂ) • (Sᴴ * R * S) = (G * (Uᴴ * S))ᴴ * (G * (Uᴴ * S)) := by
    rw [hR_spec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hG_herm]
    have hreassoc : (Sᴴ * U * G) * (G * (Uᴴ * S)) =
        Sᴴ * U * (G * G) * Uᴴ * S := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hG_sq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hinner, Matrix.det_one_add_mul_comm]
  have hprod : (G * (Uᴴ * S)) * (G * (Uᴴ * S))ᴴ = G * (Uᴴ * (S * Sᴴ) * U) * G := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hG_herm]
    simp only [Matrix.mul_assoc]
  rw [hprod]

/-- Matrix MIMO capacity upper bound via water-filling: for any $R \succ 0$, $c > 0$, and
$S \in \mathbb{C}^{M \times L}$ with $\mathrm{Re}(\mathrm{tr}(S S^{\mathsf{H}})) \le P$,
$\log_2 \det(I_L + c S^{\mathsf{H}} R S)$ is bounded above by the water-filling sum rate. -/
theorem logb_det_one_add_smul_conjTranspose_mul_le_waterFilling {M L : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) {c : ℝ} (hc : 0 < c)
    {P : ℝ} {S : Matrix (Fin M) (Fin L) ℂ} (hS : (S * Sᴴ).trace.re ≤ P) :
    Real.logb 2 (1 + (c : ℂ) • (Sᴴ * R * S)).det.re ≤
      ∑ m : Fin M, Real.logb 2 (1 + c * hR.isHermitian.eigenvalues m *
        waterFillingAlloc (fun m ↦ c * hR.isHermitian.eigenvalues m) P m) := by
  let g : Fin M → ℝ := fun m ↦ c * hR.isHermitian.eigenvalues m
  have hg : ∀ m, 0 < g m := fun m ↦ mul_pos hc (hR.eigenvalues_pos m)
  by_cases hM : 1 ≤ M
  · let U : Matrix (Fin M) (Fin M) ℂ := hR.isHermitian.eigenvectorUnitary
    let G : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (Real.sqrt (g m) : ℂ))
    let Q : Matrix (Fin M) (Fin M) ℂ := Uᴴ * (S * Sᴴ) * U
    have hQ : Q.PosSemidef :=
      (Matrix.posSemidef_self_mul_conjTranspose S).conjTranspose_mul_mul_same U
    have hG_herm : Gᴴ = G := by
      ext i j
      simp only [G, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hGQG : (G * Q * G).PosSemidef := by
      simpa only [hG_herm] using hQ.mul_mul_conjTranspose_same G
    have h1GQG : (1 + G * Q * G).PosSemidef := Matrix.PosSemidef.one.add hGQG
    have hdet_eq : (1 + (c : ℂ) • (Sᴴ * R * S)).det.re = (1 + G * Q * G).det.re := by
      rw [det_one_add_smul_conjTranspose_mul_eq hR hc S]
    have hdet_pos : 0 < (1 + G * Q * G).det.re := by
      have htr_nonneg : 0 ≤ (G * Q * G).trace.re := (Complex.le_def.mp hGQG.trace_nonneg).1
      linarith [one_add_trace_le_det_one_add hGQG]
    let s : Fin M → ℝ := fun m ↦ (Q m m).re
    have hs : ∀ m, 0 ≤ s m := fun m ↦ (Complex.le_def.mp hQ.diag_nonneg).1
    have hsum_s : ∑ m : Fin M, s m ≤ P := by
      have htrQ : Q.trace = (S * Sᴴ).trace := by
        dsimp [Q]
        rw [Matrix.trace_mul_cycle, eigenvectorUnitary_mul_conjTranspose hR.isHermitian,
          Matrix.one_mul]
      have hsum_eq : ∑ m : Fin M, s m = Q.trace.re := by
        simp [s, Matrix.trace, Complex.re_sum]
      rw [hsum_eq, htrQ]
      exact hS
    have hdiag_re (m : Fin M) : ((1 + G * Q * G) m m).re = 1 + g m * s m := by
      have hQ_im : (Q m m).im = 0 := (Complex.le_def.mp hQ.diag_nonneg).2.symm
      have hQ_eq : Q m m = (s m : ℂ) := Complex.ext rfl hQ_im
      simp only [Matrix.add_apply, Matrix.one_apply_eq, G, Matrix.mul_diagonal,
        Matrix.diagonal_mul, hQ_eq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm (Real.sqrt (g m)),
        Real.mul_self_sqrt (hg m).le, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_re]
    have hhadamard : (1 + G * Q * G).det.re ≤ ∏ m : Fin M, (1 + g m * s m) := by
      refine (posSemidef_det_le_prod_diag h1GQG).trans_eq ?_
      exact Finset.prod_congr rfl fun m _ ↦ hdiag_re m
    by_cases hP_pos : 0 < (S * Sᴴ).trace.re
    · have hP : 0 < P := lt_of_lt_of_le hP_pos hS
      rw [hdet_eq]
      calc Real.logb 2 (1 + G * Q * G).det.re
          ≤ Real.logb 2 (∏ m : Fin M, (1 + g m * s m)) :=
            Real.logb_le_logb_of_le one_lt_two hdet_pos hhadamard
        _ = ∑ m : Fin M, Real.logb 2 (1 + g m * s m) := by
            rw [Real.logb_prod]
            intro m _
            nlinarith [hg m, hs m]
        _ ≤ ∑ m : Fin M, Real.logb 2 (1 + g m * waterFillingAlloc g P m) :=
            sum_logb_waterFilling_le hM hg hP hs hsum_s
    · push Not at hP_pos
      have hSS_nonneg : 0 ≤ (S * Sᴴ).trace.re :=
        (Complex.le_def.mp (Matrix.posSemidef_self_mul_conjTranspose S).trace_nonneg).1
      have hSS_re0 : (S * Sᴴ).trace.re = 0 := le_antisymm hP_pos hSS_nonneg
      have hSS_im0 : (S * Sᴴ).trace.im = 0 := by
        rw [(Matrix.posSemidef_self_mul_conjTranspose S).isHermitian.trace_eq_sum_eigenvalues]
        simp [Complex.im_sum]
      have hSS_tr0 : (S * Sᴴ).trace = 0 := Complex.ext hSS_re0 hSS_im0
      have hS0 : S = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hSS_tr0
      rw [hS0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
        Matrix.det_one, Complex.one_re, Real.logb_one]
      refine Finset.sum_nonneg fun m _ ↦ ?_
      exact Real.logb_nonneg one_lt_two (by nlinarith [hg m, waterFillingAlloc_nonneg g P m])
  · have hM0 : M = 0 := by omega
    subst hM0
    have hS0 : S = 0 := Subsingleton.elim S 0
    rw [hS0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
      Matrix.det_one, Complex.one_re, Real.logb_one]
    simp

/-- Existence of an optimal waveform $S \in \mathbb{C}^{M \times L}$ ($1 \le M \le L$, $P \ge 0$)
achieving the water-filling covariance $U \mathrm{diag}(s^\star) U^{\mathsf{H}}$ and the
water-filling maximum of $\log_2 \det(I_L + c S^{\mathsf{H}} R S)$. -/
theorem exists_waveform_eq_waterFilling {M L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) {c : ℝ} (hc : 0 < c)
    {P : ℝ} (hP : 0 ≤ P) :
    ∃ S : Matrix (Fin M) (Fin L) ℂ,
      (S * Sᴴ).trace.re = P ∧
      S * Sᴴ = (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun m ↦
          (waterFillingAlloc (fun m ↦ c * hR.isHermitian.eigenvalues m) P m : ℂ)) *
        (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ ∧
      Real.logb 2 (1 + (c : ℂ) • (Sᴴ * R * S)).det.re =
        ∑ m : Fin M, Real.logb 2 (1 + c * hR.isHermitian.eigenvalues m *
          waterFillingAlloc (fun m ↦ c * hR.isHermitian.eigenvalues m) P m) := by
  let g : Fin M → ℝ := fun m ↦ c * hR.isHermitian.eigenvalues m
  have hg : ∀ m, 0 < g m := fun m ↦ mul_pos hc (hR.eigenvalues_pos m)
  let U : Matrix (Fin M) (Fin M) ℂ := hR.isHermitian.eigenvectorUnitary
  let sOpt : Fin M → ℝ := waterFillingAlloc g P
  have hsOpt_nonneg : ∀ m, 0 ≤ sOpt m := waterFillingAlloc_nonneg g P
  have hsOpt_sum : ∑ m : Fin M, sOpt m = P := by
    rcases hP.eq_or_lt with rfl | hP_pos
    · simp [sOpt, waterFillingAlloc_zero_right hg]
    · exact sum_waterFillingAlloc hM hg hP_pos
  let embed : Matrix (Fin M) (Fin L) ℂ :=
    Matrix.of fun i j ↦ if j = Fin.castLE hML i then (Real.sqrt (sOpt i) : ℂ) else 0
  have hembed_mul : embed * embedᴴ = Matrix.diagonal (fun m ↦ (sOpt m : ℂ)) := by
    ext i k
    rw [Matrix.mul_apply]
    by_cases hik : i = k
    · subst hik
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (Fin.castLE hML i)]
      · simp only [embed, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte,
          Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hsOpt_nonneg i)]
      · intro j _ hj
        simp [embed, hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [Matrix.diagonal_apply, hik, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = Fin.castLE hML i
      · simp [embed, hj, hik]
      · simp [embed, hj]
  let S : Matrix (Fin M) (Fin L) ℂ := U * embed
  have hSS : S * Sᴴ = U * Matrix.diagonal (fun m ↦ (sOpt m : ℂ)) * Uᴴ := by
    dsimp [S]
    rw [Matrix.conjTranspose_mul]
    have hreassoc : U * embed * (embedᴴ * Uᴴ) = U * (embed * embedᴴ) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hembed_mul]
  refine ⟨S, ?_, hSS, ?_⟩
  · rw [hSS, Matrix.trace_mul_cycle, eigenvectorUnitary_conjTranspose_mul hR.isHermitian,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp [Complex.re_sum, hsOpt_sum]
  · rw [det_one_add_smul_conjTranspose_mul_eq hR hc S, hSS]
    have hconj : Uᴴ * (U * Matrix.diagonal (fun m ↦ (sOpt m : ℂ)) * Uᴴ) * U =
        Matrix.diagonal (fun m ↦ (sOpt m : ℂ)) := by
      have hreassoc : Uᴴ * (U * Matrix.diagonal (fun m ↦ (sOpt m : ℂ)) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (fun m ↦ (sOpt m : ℂ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [hreassoc, eigenvectorUnitary_conjTranspose_mul hR.isHermitian, Matrix.one_mul,
        Matrix.mul_one]
    rw [hconj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_add, Matrix.det_diagonal]
    have hprod_eq : (∏ m : Fin M, (1 +
        (Real.sqrt (g m) : ℂ) * (sOpt m : ℂ) * (Real.sqrt (g m) : ℂ))) =
        ((∏ m : Fin M, (1 + g m * sOpt m) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm (Real.sqrt (g m)),
        Real.mul_self_sqrt (hg m).le, ← Complex.ofReal_one, ← Complex.ofReal_add]
    have hre_eq : (∏ i : Fin M, (1 +
        (Real.sqrt (g i) : ℂ) * (sOpt i : ℂ) * (Real.sqrt (g i) : ℂ))).re =
        ∏ m : Fin M, (1 + g m * sOpt m) :=
      (congrArg Complex.re hprod_eq).trans (Complex.ofReal_re _)
    rw [hre_eq, Real.logb_prod]
    intro m _
    nlinarith [hg m, hsOpt_nonneg m]

/-- High-SNR asymptotic limit of the water-filling sum rate: as $P \to \infty$, the difference
between $\sum_{m=1}^M \log_2(1 + g_m s_m^\star)$ and
$M (\log_2 P + \frac{1}{M} \sum_{m=1}^M \log_2(g_m / M))$ tends to $0$. -/
theorem tendsto_waterFilling_sub_highSNR {M : ℕ} (hM : 1 ≤ M) {g : Fin M → ℝ}
    (hg : ∀ m, 0 < g m) :
    Filter.Tendsto
      (fun P : ℝ ↦
        (∑ m : Fin M, Real.logb 2 (1 + g m * waterFillingAlloc g P m)) -
          (M : ℝ) * (Real.logb 2 P + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (g m / (M : ℝ))))
      Filter.atTop (nhds 0) := by
  let C : ℝ := ∑ m : Fin M, (g m)⁻¹
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hC_pos : 0 < C := by
    let m₀ : Fin M := ⟨0, hM⟩
    exact lt_of_lt_of_le (inv_pos.mpr (hg m₀))
      (Finset.single_le_sum (fun m _ ↦ (inv_pos.mpr (hg m)).le) (Finset.mem_univ m₀))
  let B : ℝ := (M : ℝ) * C
  have hB_pos : 0 < B := mul_pos hM_pos hC_pos
  have hev : ∀ᶠ P : ℝ in Filter.atTop,
      (∑ m : Fin M, Real.logb 2 (1 + g m * waterFillingAlloc g P m)) -
        (M : ℝ) * (Real.logb 2 P + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (g m / (M : ℝ))) =
      (M : ℝ) * Real.logb 2 (1 + C * P⁻¹) := by
    filter_upwards [Filter.eventually_gt_atTop B] with P hP_gt
    have hP_pos : 0 < P := hB_pos.trans hP_gt
    let w₀ : ℝ := (P + C) / (M : ℝ)
    have hw₀_pos : 0 < w₀ := div_pos (add_pos hP_pos hC_pos) hM_pos
    have hw₀_gt (m : Fin M) : (g m)⁻¹ < w₀ := by
      have hm_le : (g m)⁻¹ ≤ C :=
        Finset.single_le_sum (fun k _ ↦ (inv_pos.mpr (hg k)).le) (Finset.mem_univ m)
      have hMC_lt : (M : ℝ) * C < P + C := by linarith
      rw [lt_div_iff₀ hM_pos]
      exact (mul_le_mul_of_nonneg_right hm_le hM_pos.le).trans_lt (by linarith)
    have htot_w₀ : waterFillingTotalPower g w₀ = P := by
      unfold waterFillingTotalPower
      have hmax (m : Fin M) : max 0 (w₀ - (g m)⁻¹) = w₀ - (g m)⁻¹ :=
        max_eq_right (sub_pos.mpr (hw₀_gt m)).le
      simp_rw [hmax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp [w₀, C]
      field_simp
      ring
    have hw_eq : waterLevel g P = w₀ := waterLevel_eq_of_eq hM hg hP_pos hw₀_pos htot_w₀
    have hsum_logb : ∑ m : Fin M, Real.logb 2 (1 + g m * waterFillingAlloc g P m) =
        (∑ m : Fin M, Real.logb 2 (g m / (M : ℝ))) + (M : ℝ) * Real.logb 2 (P + C) := by
      have hterm (m : Fin M) :
          Real.logb 2 (1 + g m * waterFillingAlloc g P m) =
            Real.logb 2 (g m / (M : ℝ)) + Real.logb 2 (P + C) := by
        rw [waterFillingAlloc_def, hw_eq, max_eq_right (sub_pos.mpr (hw₀_gt m)).le]
        have hg_ne : g m ≠ 0 := (hg m).ne'
        have halg : 1 + g m * (w₀ - (g m)⁻¹) = (g m / (M : ℝ)) * (P + C) := by
          dsimp [w₀]
          field_simp
          ring
        rw [halg, Real.logb_mul (div_pos (hg m) hM_pos).ne' (add_pos hP_pos hC_pos).ne']
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_logb, mul_add, ← mul_assoc, mul_one_div_cancel hM_ne, one_mul,
      add_comm (∑ m : Fin M, Real.logb 2 (g m / (M : ℝ))), add_sub_add_right_eq_sub,
      ← mul_sub, ← Real.logb_div (add_pos hP_pos hC_pos).ne' hP_pos.ne']
    congr 2
    have hP_ne : P ≠ 0 := hP_pos.ne'
    field_simp
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have hlim_arg : Filter.Tendsto (fun P : ℝ ↦ 1 + C * P⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul C)
  have hlim_logb :
      Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 (1 + C * P⁻¹)) Filter.atTop (nhds 0) := by
    simpa [Real.logb_one] using hlim_arg.logb one_ne_zero
  simpa using hlim_logb.const_mul (M : ℝ)

end Papers.arxiv_2202_06207
