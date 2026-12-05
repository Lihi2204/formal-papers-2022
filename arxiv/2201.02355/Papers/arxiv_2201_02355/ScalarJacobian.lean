module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2201_02355.MatrixMaps

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Projective Embedding of Dynamical Systems: Scalar Jacobians, Spectra, and Gershgorin Bounds

Section 3.4.1 (Proposition 3.8 , Corollary 3.9 ,
, and `Draft_JNS.tex:972-1003`) of Caravelli, Traversa, Bonnin, and Bonani,
*Projective Embedding of Dynamical Systems: uniform mean field equations* (`arXiv:2201.02355v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02355.jacobianMatrix_scalarPedsCommField`,
  `Papers.arxiv_2201_02355.jacobianMatrix_scalarPedsNoncommField`,
  `Papers.arxiv_2201_02355.jacobianMatrix_scalarPedsCommField_uniformMeanField`,
  `Papers.arxiv_2201_02355.jacobianMatrix_scalarPedsNoncommField_uniformMeanField`.
- `Papers.arxiv_2201_02355.charpoly_uniformMeanFieldProj`,
  `Papers.arxiv_2201_02355.charpoly_scalarMeanFieldJacobian`,
  `Papers.arxiv_2201_02355.spectrum_scalarMeanFieldJacobian`,
  `Papers.arxiv_2201_02355.scalarMeanFieldJacobian_stable_of_deriv_neg`,
  `Papers.arxiv_2201_02355.scalarMeanFieldJacobian_neutral_of_deriv_eq_zero`,
  `Papers.arxiv_2201_02355.scalarMeanFieldJacobian_saddle_of_deriv_pos`.
- `Papers.arxiv_2201_02355.genAFixedPointJac`, `Papers.arxiv_2201_02355.genBFixedPointJac`,
  `Papers.arxiv_2201_02355.ker_genBDecayMat_eq_range`,
  `Papers.arxiv_2201_02355.genBFixedPointJac_eigenvalue_bounds_on_ker`,
  `Papers.arxiv_2201_02355.genA_eigenvalue_mem_rowGershgorin`,
  `Papers.arxiv_2201_02355.genA_eigenvalue_mem_colGershgorin`,
  `Papers.arxiv_2201_02355.genA_eigenvalue_mem_uniformGershgorin`,
  `Papers.arxiv_2201_02355.not_mem_unrepaired_gershgorin_disks_genA`.

## Source correspondence

- `Draft_JNS.tex:823-914` (Proposition 3.8 , Corollary 3.9
  ): `differentiable_scalarPedsCommField`,
  `jacobianMatrix_scalarPedsCommField`, `differentiable_scalarPedsNoncommField`,
  `jacobianMatrix_scalarPedsNoncommField`, `jacobianMatrix_scalarPedsCommField_uniformMeanField`,
  `jacobianMatrix_scalarPedsNoncommField_uniformMeanField`, `jacobianMatrix_scalarMeanField_apply`.
- `Draft_JNS.tex:923-948`: `charpoly_uniformMeanFieldProj`,
  `charpoly_scalarMeanFieldJacobian`, `spectrum_scalarMeanFieldJacobian`,
  `spectrum_scalarMeanFieldJacobian_of_two_le`, `scalarMeanFieldJacobian_stable_of_deriv_neg`,
  `scalarMeanFieldJacobian_neutral_of_deriv_eq_zero`,
  `scalarMeanFieldJacobian_saddle_of_deriv_pos`.
- `Draft_JNS.tex:972-1003`: `genAFixedPointJac`, `genBFixedPointJac`,
  `jacobianMatrix_scalarPedsCommField_genA`, `jacobianMatrix_scalarPedsNoncommField_genA`,
  `jacobianMatrix_scalarPedsCommField_genB`, `jacobianMatrix_scalarPedsNoncommField_genB`,
  `commute_smul_idempotent_genBDecayMat`, `ker_genBDecayMat_eq_range`,
  `genBDecayMat_eigenvalue_bounds_of_sub_mulVec_eq`, `genBFixedPointJac_eigenvalue_bounds_on_ker`,
  `genA_eigenvalue_mem_rowGershgorin`, `genA_eigenvalue_mem_colGershgorin`,
  `genA_eigenvalue_mem_uniformGershgorin`, `not_mem_unrepaired_gershgorin_disks_genA`.

## Formalization Notes

In `Draft_JNS.tex:1001-1002`, the uniform Gershgorin radius for Generalization A requires adding
`\bar{D} = \max_i |D_{ii}|`, giving `((N - 1) / N) * (|f'(x*)| + \bar{D})`
(`genA_eigenvalue_mem_uniformGershgorin`; counterexample `not_mem_unrepaired_gershgorin_disks_genA`;
see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Polynomial Filter
open scoped BigOperators Topology

/-! ### Entire scalar power series and matrix power derivatives -/

private abbrev EntireSeries (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤
private lemma hasSum_of_entire {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a) (x : ℝ) :
    HasSum (fun k : ℕ ↦ a k * x ^ k) (f x) := by
  have hsum := hf.hasSum (by simp : x ∈ Metric.eball (0 : ℝ) ⊤); rw [zero_add] at hsum
  exact hsum.congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
private lemma summable_abs_mul_pow {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a) {R : ℝ}
    (hR : 0 ≤ R) : Summable (fun k : ℕ ↦ |a k| * R ^ k) := by
  let r : NNReal := ⟨R, hR⟩
  have hr := lt_of_lt_of_le (a := (r : ENNReal)) ENNReal.coe_lt_top hf.r_le
  exact ((FormalMultilinearSeries.ofScalars ℝ a).summable_norm_mul_pow hr).congr fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]; rfl
private lemma summable_succ_mul_abs_mul_pow {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a)
    {R : ℝ} (hR : 0 ≤ R) : Summable (fun z : ℕ ↦ |a (z + 1)| * ((z + 1 : ℝ) * R ^ z)) := by
  let M : ℝ := max R 1
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_)
    ((summable_nat_add_iff 1).mpr (summable_abs_mul_pow hf (by positivity : 0 ≤ 2 * M)))
  have hz : (z + 1 : ℝ) ≤ (2 : ℝ) ^ (z + 1) := mod_cast (Nat.lt_two_pow_self (n := z + 1)).le
  have hRp : R ^ z ≤ M ^ (z + 1) := (pow_le_pow_left₀ hR (le_max_left R 1) z).trans
    (by simpa [pow_succ] using mul_le_mul_of_nonneg_left (le_max_right R 1) (by positivity))
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hz hRp (by positivity) (by positivity)).trans_eq
    (mul_pow 2 M (z + 1)).symm) (abs_nonneg _)
private lemma hasDerivAt_tsum_of_entire {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a) (x : ℝ) :
    HasDerivAt f (∑' z : ℕ, (z + 1 : ℝ) * a (z + 1) * x ^ z) x := by
  let B : ℝ := |x| + 1; have hB : 0 < B := by positivity
  let u : ℕ → ℝ | 0 => 0 | z + 1 => |a (z + 1)| * ((z + 1 : ℝ) * B ^ z)
  have hu : Summable u := (summable_nat_add_iff 1).mp (summable_succ_mul_abs_mul_pow hf hB.le)
  have hg' : ∀ k, ∀ y ∈ Metric.ball (0 : ℝ) B, ‖a k * ((k : ℝ) * y ^ (k - 1))‖ ≤ u k := by
    rintro (_ | z) y hy; · simp [u]
    have hyB : |y| ≤ B := by simpa [dist_zero_right] using (Metric.mem_ball.mp hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.add_sub_cancel, abs_pow, Nat.cast_add, Nat.cast_one,
      abs_of_pos (by positivity : 0 < (z : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) hyB z) (by positivity)) (abs_nonneg _)
  have hx : x ∈ Metric.ball (0 : ℝ) B := by simp [Metric.mem_ball, dist_zero_right, B]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) B).isPreconnected (fun k y _ ↦ (hasDerivAt_pow k y).const_mul (a k))
    hg' (Metric.mem_ball_self hB) (hasSum_of_entire hf 0).summable hx
  rw [show (fun z : ℝ ↦ ∑' k, a k * z ^ k) = f from funext fun z ↦ (hasSum_of_entire hf z).tsum_eq,
    (Summable.of_norm_bounded hu fun k ↦ hg' k x hx).tsum_eq_zero_add] at htsum
  simpa [mul_assoc, mul_left_comm (a _)] using htsum
private noncomputable def matL1Norm {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ u : Fin N, ∑ v : Fin N, |Ω u v|
private lemma matL1Norm_nonneg {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ matL1Norm Ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma abs_pow_mul_diagMat_apply_le {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) {X : Fin N → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hX : ‖X‖ ≤ B) :
    ∀ (k : ℕ) (l j : Fin N), |((Ω * diagMat X) ^ k) l j| ≤ (matL1Norm Ω * B) ^ k
  | 0, l, j => by by_cases h : l = j <;> simp [h]
  | k + 1, l, j => by
      have hXj : |X j| ≤ B := (Real.norm_eq_abs (X j) ▸ norm_le_pi_norm X j).trans hX
      have hCB : 0 ≤ matL1Norm Ω * B := mul_nonneg (matL1Norm_nonneg Ω) hB
      have hcol : ∑ s : Fin N, |Ω s j| ≤ matL1Norm Ω := Finset.sum_le_sum fun s _ ↦
        Finset.single_le_sum (fun v _ ↦ abs_nonneg (Ω s v)) (Finset.mem_univ j)
      rw [pow_succ, Matrix.mul_apply]
      calc |∑ s : Fin N, ((Ω * diagMat X) ^ k) l s * (Ω * diagMat X) s j|
          ≤ ∑ s : Fin N, (matL1Norm Ω * B) ^ k * (|Ω s j| * B) :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
              rw [mul_diagMat_apply, abs_mul, abs_mul]
              exact mul_le_mul (abs_pow_mul_diagMat_apply_le Ω hB hX k l s)
                (mul_le_mul_of_nonneg_left hXj (abs_nonneg _)) (by positivity) (pow_nonneg hCB k)
        _ = (matL1Norm Ω * B) ^ k * B * ∑ s : Fin N, |Ω s j| := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ (matL1Norm Ω * B) ^ (k + 1) :=
            (mul_le_mul_of_nonneg_left hcol (by positivity)).trans_eq (by rw [pow_succ]; ring)
private abbrev coordCLM {N : ℕ} (r : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r
private noncomputable def matrixPowEntryFDeriv {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) (m : ℕ) (l j : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ := ∑ k ∈ Finset.range m,
  ∑ s : Fin N, ∑ r : Fin N,
    (((Ω * diagMat X) ^ k) l s * Ω s r * ((Ω * diagMat X) ^ (m - 1 - k)) r j) • coordCLM r
private lemma clm_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι) (L : ι → (Fin N → ℝ) →L[ℝ] ℝ)
    (H : Fin N → ℝ) : (∑ k ∈ s, L k) H = ∑ k ∈ s, L k H :=
  map_sum (ContinuousLinearMap.apply ℝ ℝ H) L s
private lemma matrixPowEntryFDeriv_apply_single {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) (z : ℕ) (l j r : Fin N) :
    matrixPowEntryFDeriv Ω X (z + 1) l j (Pi.single r 1) = ∑ k ∈ Finset.range (z + 1),
      ∑ s : Fin N, ((Ω * diagMat X) ^ k) l s * Ω s r * ((Ω * diagMat X) ^ (z - k)) r j := by
  rw [matrixPowEntryFDeriv, Nat.add_sub_cancel, clm_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [clm_sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [clm_sum_apply, Finset.sum_eq_single r
    (fun r' _ hr' ↦ by simp [coordCLM, Pi.single_eq_of_ne hr'])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp [coordCLM]
private lemma hasFDerivAt_pow_mul_diagMat_apply {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) : ∀ (m : ℕ) (l j : Fin N), HasFDerivAt
      (fun Y : Fin N → ℝ ↦ ((Ω * diagMat Y) ^ m) l j) (matrixPowEntryFDeriv Ω X m l j) X
  | 0, l, j => by
      simpa [matrixPowEntryFDeriv] using hasFDerivAt_const (((1 : Matrix (Fin N) (Fin N) ℝ)) l j) X
  | m + 1, l, j => by
      rw [show (fun Y : Fin N → ℝ ↦ ((Ω * diagMat Y) ^ (m + 1)) l j) =
          fun Y ↦ ∑ t ∈ Finset.univ, ((Ω * diagMat Y) ^ m) l t * (Ω t j * Y j) from
        funext fun Y ↦ by rw [pow_succ, Matrix.mul_apply]; simp_rw [mul_diagMat_apply]]
      refine (HasFDerivAt.fun_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin N))) ↦
        (hasFDerivAt_pow_mul_diagMat_apply Ω X m l t).mul
          ((coordCLM j).hasFDerivAt.const_mul (Ω t j))).congr_fderiv ?_
      ext H; dsimp only [matrixPowEntryFDeriv, coordCLM]
      rw [Nat.add_sub_cancel, clm_sum_apply, clm_sum_apply]
      simp_rw [add_apply, smul_apply, clm_sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]; rw [Finset.sum_add_distrib, add_comm, Finset.sum_range_succ]; congr 1
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsub : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hsub, pow_succ, Matrix.mul_apply]
        simp_rw [mul_diagMat_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Nat.sub_self, pow_zero, Finset.sum_eq_single j
          (fun r _ hrj ↦ by simp [hrj]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp; ring
private lemma norm_matrixPowEntryFDeriv_le {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) {X : Fin N → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hX : ‖X‖ ≤ B) (z : ℕ) (l j : Fin N) :
    ‖matrixPowEntryFDeriv Ω X (z + 1) l j‖ ≤ (z + 1 : ℝ) * matL1Norm Ω * (matL1Norm Ω * B) ^ z := by
  have hCB : 0 ≤ matL1Norm Ω * B := mul_nonneg (matL1Norm_nonneg Ω) hB
  have hterm (k : ℕ) (hk : k ∈ Finset.range (z + 1)) (s r : Fin N) :
      ‖(((Ω * diagMat X) ^ k) l s * Ω s r * ((Ω * diagMat X) ^ (z - k)) r j) • coordCLM r‖ ≤
        |Ω s r| * (matL1Norm Ω * B) ^ z := by
    have hcr : ‖coordCLM r‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ by
      simpa [coordCLM] using norm_le_pi_norm H r
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
    refine ((mul_le_of_le_one_right (by positivity) hcr).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (abs_pow_mul_diagMat_apply_le Ω hB hX k l s) (abs_nonneg _))
      (abs_pow_mul_diagMat_apply_le Ω hB hX (z - k) r j) (abs_nonneg _)
      (mul_nonneg (pow_nonneg hCB k) (abs_nonneg _)))).trans_eq ?_
    rw [mul_right_comm, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_comm]
  rw [matrixPowEntryFDeriv, Nat.add_sub_cancel]
  refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum (g := fun _ ↦
      matL1Norm Ω * (matL1Norm Ω * B) ^ z) fun k hk ↦ ?_).trans_eq ?_
  · refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum (g := fun s ↦ ∑ r : Fin N,
        |Ω s r| * (matL1Norm Ω * B) ^ z) fun s _ ↦
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦ hterm k hk s r).trans_eq ?_
    simp only [← Finset.sum_mul]; rfl
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
private lemma hasFDerivAt_scalarNoncommMatrixMap_apply {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : EntireSeries f a) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) (l j : Fin N) :
    HasFDerivAt (fun Y : Fin N → ℝ ↦ scalarNoncommMatrixMap a Ω Y l j)
      (∑' m : ℕ, a m • matrixPowEntryFDeriv Ω X m l j) X ∧
    Summable (fun m : ℕ ↦ a m • matrixPowEntryFDeriv Ω X m l j) := by
  have htsum_eq (Y : Fin N → ℝ) :
      scalarNoncommMatrixMap a Ω Y l j = ∑' m : ℕ, a m * ((Ω * diagMat Y) ^ m) l j := by
    have hs (u v : Fin N) : Summable (fun m : ℕ ↦ a m * ((Ω * diagMat Y) ^ m) u v) :=
      Summable.of_norm_bounded
        (summable_abs_mul_pow hf (mul_nonneg (matL1Norm_nonneg Ω) (norm_nonneg Y))) fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left
            (abs_pow_mul_diagMat_apply_le Ω (norm_nonneg Y) le_rfl m u v) (abs_nonneg _)
    have hhas : HasSum (fun m : ℕ ↦ a m • (Ω * diagMat Y) ^ m)
        (fun u v : Fin N ↦ ∑' m : ℕ, a m * ((Ω * diagMat Y) ^ m) u v) :=
      Pi.hasSum.mpr fun u ↦ Pi.hasSum.mpr fun v ↦ (hs u v).hasSum
    rw [scalarNoncommMatrixMap_def, hhas.tsum_eq]
  let B : ℝ := ‖X‖ + 1; have hB : 0 < B := by positivity
  let u : ℕ → ℝ
    | 0 => 0
    | z + 1 => matL1Norm Ω * (|a (z + 1)| * ((z + 1 : ℝ) * (matL1Norm Ω * B) ^ z))
  have hu : Summable u := (summable_nat_add_iff 1).mp <|
    (summable_succ_mul_abs_mul_pow hf (mul_nonneg (matL1Norm_nonneg Ω) hB.le)).mul_left _
  have hg' : ∀ m, ∀ Y ∈ Metric.ball (0 : Fin N → ℝ) B,
      ‖a m • matrixPowEntryFDeriv Ω Y m l j‖ ≤ u m := by
    rintro (_ | z) Y hY; · simp [u, matrixPowEntryFDeriv]
    have hYB : ‖Y‖ ≤ B := by simpa [dist_zero_right] using (Metric.mem_ball.mp hY).le
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left
      (norm_matrixPowEntryFDeriv_le Ω hB.le hYB z l j) (abs_nonneg _)).trans_eq (by simp [u]; ring)
  have hX_mem : X ∈ Metric.ball (0 : Fin N → ℝ) B := by simp [Metric.mem_ball, dist_zero_right, B]
  have hf0 : Summable (fun m : ℕ ↦ a m * ((Ω * diagMat (0 : Fin N → ℝ)) ^ m) l j) :=
    Summable.of_norm_bounded (summable_abs_mul_pow hf le_rfl) fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul]; simpa using mul_le_mul_of_nonneg_left
        (abs_pow_mul_diagMat_apply_le Ω le_rfl (by simp : ‖(0 : Fin N → ℝ)‖ ≤ 0) m l j)
        (abs_nonneg _)
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : Fin N → ℝ) B).isPreconnected
    (fun m Y _ ↦ (hasFDerivAt_pow_mul_diagMat_apply Ω Y m l j).const_mul (a m))
    hg' (Metric.mem_ball_self hB) hf0 hX_mem
  rw [show (fun Y ↦ ∑' m, a m * ((Ω * diagMat Y) ^ m) l j) =
      fun Y ↦ scalarNoncommMatrixMap a Ω Y l j from funext fun Y ↦ (htsum_eq Y).symm] at htsum
  exact ⟨htsum, Summable.of_norm_bounded hu fun m ↦ hg' m X hX_mem⟩

/-! ### One-dimensional PEDS Jacobians for arbitrary projectors -/

private lemma hasFDerivAt_pedsComm_coord {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a)
    (Ω M : Matrix (Fin N) (Fin N) ℝ) {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : ∀ Y, G Y = -(M *ᵥ Y))
    (b X : Fin N → ℝ) (i : Fin N) : HasFDerivAt (fun Y ↦ scalarPedsCommField a Ω G b Y i)
      (∑ r ∈ Finset.univ, (Ω i r * deriv f (X r) * b r - M i r) • coordCLM r) X := by
  rw [show (fun Y ↦ scalarPedsCommField a Ω G b Y i) =
      fun Y ↦ ∑ r ∈ Finset.univ, (Ω i r * (f (Y r) * b r) - M i r * Y r) by
    ext Y; rw [scalarPedsCommField_apply, hG Y, Pi.add_apply, Pi.neg_apply,
      scalarCommMatrixMap_eq_diagMat (fun s ↦ hasSum_of_entire hf (Y s)), diagMat_def]
    simp [mulVec, dotProduct, diagonal_apply, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]]
  refine (HasFDerivAt.fun_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin N))) ↦
    ((((hasDerivAt_tsum_of_entire hf (X r)).differentiableAt.hasDerivAt.comp_hasFDerivAt X
      (coordCLM r).hasFDerivAt).mul_const (b r)).const_mul (Ω i r)).sub
      ((coordCLM r).hasFDerivAt.const_mul (M i r))).congr_fderiv ?_
  ext H; simp only [clm_sum_apply, sub_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring
private lemma hasFDerivAt_pedsNoncomm_coord {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a)
    (Ω M : Matrix (Fin N) (Fin N) ℝ) {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : ∀ Y, G Y = -(M *ᵥ Y))
    (b X : Fin N → ℝ) (i : Fin N) : HasFDerivAt (fun Y ↦ scalarPedsNoncommField a Ω G b Y i)
      ((∑ j ∈ Finset.univ, ∑ l ∈ Finset.univ, (Ω i l * b j) •
        (∑' m : ℕ, a m • matrixPowEntryFDeriv Ω X m l j)) -
        ∑ r ∈ Finset.univ, M i r • coordCLM r) X := by
  rw [show (fun Y ↦ scalarPedsNoncommField a Ω G b Y i) = fun Y ↦ (∑ j ∈ Finset.univ,
      ∑ l ∈ Finset.univ, (Ω i l * b j) * scalarNoncommMatrixMap a Ω Y l j) -
      ∑ r ∈ Finset.univ, M i r * Y r by
    ext Y; rw [scalarPedsNoncommField_apply, hG Y, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    congr 1; simp only [mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring]
  exact (HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun l _ ↦
    (hasFDerivAt_scalarNoncommMatrixMap_apply hf Ω X l j).1.const_mul (Ω i l * b j)).sub
    (HasFDerivAt.fun_sum fun r _ ↦ (coordCLM r).hasFDerivAt.const_mul (M i r))
private lemma jacobianMatrix_pedsCommLinear {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : EntireSeries f a)
    (Ω M : Matrix (Fin N) (Fin N) ℝ) {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : ∀ Y, G Y = -(M *ᵥ Y))
    (b X : Fin N → ℝ) (i r : Fin N) :
    jacobianMatrix (scalarPedsCommField a Ω G b) X i r = Ω i r * deriv f (X r) * b r - M i r := by
  rw [jacobianMatrix_apply,
    (hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_pedsComm_coord hf Ω M hG b X k).fderiv,
    ContinuousLinearMap.pi_apply, clm_sum_apply, Finset.sum_eq_single r
      (fun r' _ hr' ↦ by simp [coordCLM, Pi.single_eq_of_ne hr'])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp [coordCLM]
private lemma jacobianMatrix_pedsNoncommLinear {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : EntireSeries f a) (Ω M : Matrix (Fin N) (Fin N) ℝ) {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : ∀ Y, G Y = -(M *ᵥ Y)) (b X : Fin N → ℝ) (i r : Fin N) :
    jacobianMatrix (scalarPedsNoncommField a Ω G b) X i r = (∑ j : Fin N, ∑ l : Fin N, Ω i l *
      (∑' z : ℕ, a (z + 1) * ∑ k ∈ Finset.range (z + 1), ∑ s : Fin N,
        ((Ω * diagMat X) ^ k) l s * Ω s r * ((Ω * diagMat X) ^ (z - k)) r j) * b j) - M i r := by
  rw [jacobianMatrix_apply,
    (hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_pedsNoncomm_coord hf Ω M hG b X k).fderiv,
    ContinuousLinearMap.pi_apply, sub_apply, clm_sum_apply, clm_sum_apply]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [smul_apply, smul_eq_mul]
    let p : Fin N → ℝ := Pi.single r 1; let ev := ContinuousLinearMap.apply ℝ ℝ p
    have hslj := (hasFDerivAt_scalarNoncommMatrixMap_apply hf Ω X l j).2
    have hval : (∑' m : ℕ, a m • matrixPowEntryFDeriv Ω X m l j) p = ∑' z : ℕ, a (z + 1) *
        ∑ k ∈ Finset.range (z + 1), ∑ s : Fin N,
          ((Ω * diagMat X) ^ k) l s * Ω s r * ((Ω * diagMat X) ^ (z - k)) r j := by
      rw [show (∑' m : ℕ, a m • matrixPowEntryFDeriv Ω X m l j) p =
          ev (∑' m : ℕ, a m • matrixPowEntryFDeriv Ω X m l j) from rfl,
        ev.map_tsum hslj, (ev.summable hslj).tsum_eq_zero_add,
        show ev (a 0 • matrixPowEntryFDeriv Ω X 0 l j) = 0 by simp [ev, matrixPowEntryFDeriv],
        zero_add]
      exact tsum_congr fun z ↦ by
        simp [ev, p, ContinuousLinearMap.apply_apply, matrixPowEntryFDeriv_apply_single]
    exact hval ▸ by ring
  · rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [coordCLM, Pi.single_eq_of_ne hr'])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp [coordCLM]
private lemma standardDecay_eq {N : ℕ} (α : ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ) (Y : Fin N → ℝ) :
    standardDecay α Ω Y = -((α • (1 - Ω)) *ᵥ Y) := by rw [standardDecay_def, smul_mulVec, neg_smul]

/-- For an entire scalar field `f`, `scalarPedsCommField` with standard decay is differentiable. -/
theorem differentiable_scalarPedsCommField {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (b : Fin N → ℝ) :
    Differentiable ℝ (scalarPedsCommField a Ω (standardDecay α Ω) b) := fun X ↦
  (hasFDerivAt_pi.mpr fun i ↦
    hasFDerivAt_pedsComm_coord hf Ω (α • (1 - Ω)) (standardDecay_eq α Ω) b X i).differentiableAt

/-- Entrywise Jacobian `Ω_{ir} f'(X_r) b_r - α (1 - Ω)_{ir}` of `scalarPedsCommField`. -/
theorem jacobianMatrix_scalarPedsCommField {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (b X : Fin N → ℝ) (i r : Fin N) :
    jacobianMatrix (scalarPedsCommField a Ω (standardDecay α Ω) b) X i r =
      Ω i r * deriv f (X r) * b r - α * (1 - Ω) i r := by
  simpa using jacobianMatrix_pedsCommLinear hf Ω (α • (1 - Ω)) (standardDecay_eq α Ω) b X i r

/-- `scalarPedsNoncommField` with standard decay is differentiable for entire scalar `f`. -/
theorem differentiable_scalarPedsNoncommField {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (b : Fin N → ℝ) :
    Differentiable ℝ (scalarPedsNoncommField a Ω (standardDecay α Ω) b) := fun X ↦
  (hasFDerivAt_pi.mpr fun i ↦
    hasFDerivAt_pedsNoncomm_coord hf Ω (α • (1 - Ω)) (standardDecay_eq α Ω) b X i).differentiableAt

/-- Entrywise Jacobian formula for `scalarPedsNoncommField` with standard decay. -/
theorem jacobianMatrix_scalarPedsNoncommField {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (b X : Fin N → ℝ) (i r : Fin N) :
    jacobianMatrix (scalarPedsNoncommField a Ω (standardDecay α Ω) b) X i r =
      (∑ j : Fin N, ∑ l : Fin N, Ω i l * (∑' z : ℕ, a (z + 1) * ∑ k ∈ Finset.range (z + 1),
        ∑ s : Fin N, ((Ω * diagMat X) ^ k) l s * Ω s r * ((Ω * diagMat X) ^ (z - k)) r j) * b j) -
        α * (1 - Ω) i r := by
  simpa using jacobianMatrix_pedsNoncommLinear hf Ω (α • (1 - Ω)) (standardDecay_eq α Ω) b X i r

/-! ### Uniform mean-field 1D fixed-point Jacobian -/

private lemma noncommCore_fderiv_uniformMeanField {N : ℕ} [NeZero N] {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : EntireSeries f a) (xStar : ℝ) (i r : Fin N) :
    (∑ j : Fin N, ∑ l : Fin N, uniformMeanFieldProj N i l * (∑' z : ℕ, a (z + 1) *
      ∑ k ∈ Finset.range (z + 1), ∑ s : Fin N,
        ((uniformMeanFieldProj N * diagMat (xStar • onesVec N)) ^ k) l s *
          uniformMeanFieldProj N s r *
          ((uniformMeanFieldProj N * diagMat (xStar • onesVec N)) ^ (z - k)) r j) * onesVec N j) =
      deriv f xStar * uniformMeanFieldProj N i r := by
  set Ω₁ := uniformMeanFieldProj N; set A := Ω₁ * diagMat (xStar • onesVec N)
  let term (l j : Fin N) (z : ℕ) : ℝ :=
    a (z + 1) * ∑ k ∈ Finset.range (z + 1), ∑ s : Fin N, (A ^ k) l s * Ω₁ s r * (A ^ (z - k)) r j
  have hAk_mul (k : ℕ) (l : Fin N) : ∑ s : Fin N, (A ^ k) l s * Ω₁ s r = xStar ^ k * Ω₁ l r := by
    have hmat : A ^ k * Ω₁ = xStar ^ k • Ω₁ := by
      rcases k with _ | k'; · simp
      rw [show A = xStar • Ω₁ by dsimp only [A]; rw [diagMat_smul_ones, mul_smul_comm, mul_one],
        smul_pow, smul_mul_assoc, uniformMeanFieldProj_pow_succ, uniformMeanFieldProj_mul_self]
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hmat l) r
  have hvec_pow (m : ℕ) : ∑ j : Fin N, (A ^ m) r j = xStar ^ m := by
    simpa [A, Ω₁, mulVec, dotProduct, meanVal_smul_ones] using
      congr_fun (pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones (xStar • onesVec N) m) r
  have hΩ₂ : ∑ l : Fin N, Ω₁ i l * Ω₁ l r = Ω₁ i r := by
    simpa [Matrix.mul_apply, Ω₁] using congr_fun (congr_fun (uniformMeanFieldProj_mul_self N) i) r
  have htsum_lj (j l : Fin N) : Summable (fun z ↦ Ω₁ i l * term l j z) :=
    Summable.mul_left (Ω₁ i l) (((summable_nat_add_iff 1).mpr
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))).summable
        (hasFDerivAt_scalarNoncommMatrixMap_apply hf Ω₁ (xStar • onesVec N) l j).2)).congr
      fun z ↦ by simp [term, A, ContinuousLinearMap.apply_apply, matrixPowEntryFDeriv_apply_single])
  change (∑ j : Fin N, ∑ l : Fin N, Ω₁ i l * (∑' z : ℕ, term l j z) * onesVec N j) = _
  simp only [onesVec_apply, mul_one]; simp_rw [← tsum_mul_left,
    show ∀ j, (∑ l, ∑' z, Ω₁ i l * term l j z) = ∑' z, ∑ l, Ω₁ i l * term l j z from
      fun j ↦ (Summable.tsum_finsetSum fun l _ ↦ htsum_lj j l).symm]
  rw [(Summable.tsum_finsetSum fun j _ ↦ summable_sum fun l _ ↦ htsum_lj j l).symm,
    (hasDerivAt_tsum_of_entire hf xStar).deriv, ← tsum_mul_right]
  refine tsum_congr fun z ↦ ?_
  have hterm_eq (l j : Fin N) : term l j z =
      a (z + 1) * ∑ k ∈ Finset.range (z + 1), xStar ^ k * Ω₁ l r * (A ^ (z - k)) r j := by
    dsimp only [term]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, hAk_mul]
  simp_rw [hterm_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  trans ∑ l : Fin N, ∑ k ∈ Finset.range (z + 1),
    a (z + 1) * xStar ^ k * (Ω₁ i l * Ω₁ l r) * xStar ^ (z - k)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← hvec_pow (z - k), Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun k hk ↦ by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hΩ₂]
      rw [mul_right_comm (a (z + 1) * xStar ^ k) (Ω₁ i r), mul_assoc (a (z + 1)), ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))],
      Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Uniform mean-field fixed-point Jacobian for `scalarPedsCommField` at `xStar • onesVec N`. -/
theorem jacobianMatrix_scalarPedsCommField_uniformMeanField {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (α xStar : ℝ) :
    jacobianMatrix (scalarPedsCommField a (uniformMeanFieldProj N)
        (standardDecay α (uniformMeanFieldProj N)) (onesVec N)) (xStar • onesVec N) =
      -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N := by
  ext i r; rw [jacobianMatrix_scalarPedsCommField hf]
  simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply]; ring

/-- Uniform mean-field fixed-point Jacobian for `scalarPedsNoncommField` at `xStar • onesVec N`. -/
theorem jacobianMatrix_scalarPedsNoncommField_uniformMeanField {N : ℕ} [NeZero N] {f : ℝ → ℝ}
    {a : ℕ → ℝ} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (α xStar : ℝ) : jacobianMatrix (scalarPedsNoncommField a (uniformMeanFieldProj N)
        (standardDecay α (uniformMeanFieldProj N)) (onesVec N)) (xStar • onesVec N) =
      -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N := by
  ext i r; rw [jacobianMatrix_scalarPedsNoncommField hf, noncommCore_fderiv_uniformMeanField hf]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- Entrywise form `-α * δ_{ir} + N⁻¹ * (df + α)` of the uniform mean-field 1D Jacobian. -/
theorem jacobianMatrix_scalarMeanField_apply {N : ℕ} (α df : ℝ) (i r : Fin N) :
    (-α • (1 : Matrix (Fin N) (Fin N) ℝ) + (df + α) • uniformMeanFieldProj N) i r =
      -α * (if i = r then 1 else 0) + (N : ℝ)⁻¹ * (df + α) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, uniformMeanFieldProj_apply,
    smul_eq_mul]; ring

/-! ### Characteristic polynomial and stability classification of 1D PEDS equilibria -/

private lemma charpoly_smul_uniformMeanFieldProj {N : ℕ} [NeZero N] (c : ℝ) :
    (c • uniformMeanFieldProj N).charpoly = (X - C c) * X ^ (N - 1) := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show c • uniformMeanFieldProj N = vecMulVec (fun _ : Fin N ↦ c * (N : ℝ)⁻¹) (onesVec N) by
      ext i j; simp [vecMulVec_apply], charpoly_vecMulVec, Fintype.card_fin]
  have hdot : dotProduct (fun _ : Fin N ↦ c * (N : ℝ)⁻¹) (onesVec N) = c := by
    simp only [dotProduct, onesVec_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hN]
  rw [hdot, smul_eq_C_mul,
    show (X : ℝ[X]) ^ N = X * X ^ (N - 1) by rw [← pow_succ', Nat.sub_add_cancel hN1]]; ring

/-- Exact characteristic polynomial `(X - 1) * X ^ (N - 1)` of `uniformMeanFieldProj N`. -/
theorem charpoly_uniformMeanFieldProj (N : ℕ) [NeZero N] :
    (uniformMeanFieldProj N).charpoly = (X - 1) * X ^ (N - 1) := by
  simpa using charpoly_smul_uniformMeanFieldProj (N := N) 1

/-- Exact characteristic polynomial of the uniform mean-field 1D fixed-point Jacobian. -/
theorem charpoly_scalarMeanFieldJacobian {N : ℕ} [NeZero N] (f : ℝ → ℝ) (α xStar : ℝ) :
    (-α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N).charpoly =
      (X - C (deriv f xStar)) * (X + C α) ^ (N - 1) := by
  rw [show -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N =
      (deriv f xStar + α) • uniformMeanFieldProj N - Matrix.scalar (Fin N) α by
      ext i j; simp [Matrix.scalar_apply, diagonal_apply, Matrix.one_apply, sub_eq_neg_add],
    charpoly_sub_scalar, charpoly_smul_uniformMeanFieldProj]
  simp only [mul_comp, sub_comp, pow_comp, X_comp, C_comp]; rw [map_add]; ring

/-- Real spectrum of the uniform mean-field 1D fixed-point Jacobian for `N ≠ 0`. -/
theorem spectrum_scalarMeanFieldJacobian {N : ℕ} [NeZero N] (f : ℝ → ℝ) (α xStar : ℝ) :
    spectrum ℝ (-α • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (deriv f xStar + α) • uniformMeanFieldProj N) =
      (if 2 ≤ N then {-α} else ∅) ∪ {deriv f xStar} := by
  ext μ; rw [mem_spectrum_iff_isRoot_charpoly, charpoly_scalarMeanFieldJacobian]
  split_ifs with hN2
  · simp [IsRoot.def, show N - 1 ≠ 0 by omega, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · have hN1 : N - 1 = 0 := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
    simp [IsRoot.def, hN1, sub_eq_zero]

/-- For `2 ≤ N`, the real spectrum of the 1D fixed-point Jacobian is `{-α, deriv f xStar}`. -/
theorem spectrum_scalarMeanFieldJacobian_of_two_le {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ) (α xStar : ℝ) :
    spectrum ℝ (-α • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (deriv f xStar + α) • uniformMeanFieldProj N) = {-α, deriv f xStar} := by
  let _ : NeZero N := ⟨by omega⟩
  rw [spectrum_scalarMeanFieldJacobian, ite_eq_left_iff.mpr fun h ↦ absurd hN h,
    Set.singleton_union]
private lemma complex_spectrum_scalarMeanFieldJacobian_of_two_le {N : ℕ} (hN : 2 ≤ N)
    (f : ℝ → ℝ) (α xStar : ℝ) : spectrum ℂ ((-α • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (deriv f xStar + α) • uniformMeanFieldProj N).map Complex.ofReal) =
      {(-(α : ℂ)), Complex.ofReal (deriv f xStar)} := by
  let _ : NeZero N := ⟨by omega⟩; have hN1 : N - 1 ≠ 0 := by omega
  let J := -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N
  ext μ; rw [show J.map Complex.ofReal = J.map (algebraMap ℝ ℂ) from rfl,
    mem_spectrum_iff_isRoot_charpoly, J.charpoly_map, charpoly_scalarMeanFieldJacobian]
  simp [IsRoot.def, hN1, sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm]
private lemma rootMultiplicity_neg_alpha_of_ne {N : ℕ} [NeZero N] {f : ℝ → ℝ} {α xStar : ℝ}
    (hne : deriv f xStar ≠ -α) : (-α • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (deriv f xStar + α) • uniformMeanFieldProj N).charpoly.rootMultiplicity (-α) = N - 1 := by
  rw [charpoly_scalarMeanFieldJacobian, show X + C α = X - C (-α) by rw [map_neg, sub_neg_eq_add]]
  have h0 : (X - C (deriv f xStar)) * (X - C (-α)) ^ (N - 1) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero (-α)))
  rw [rootMultiplicity_mul h0, rootMultiplicity_eq_zero
    (by simp [IsRoot.def, sub_eq_zero, hne.symm]), zero_add, rootMultiplicity_X_sub_C_pow]

/-- For `2 ≤ N`, `0 < α`, and `deriv f xStar < 0`, all eigenvalues are strictly stable. -/
theorem scalarMeanFieldJacobian_stable_of_deriv_neg {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} {α xStar : ℝ}
    (hα : 0 < α) (hdf : deriv f xStar < 0) :
    let J := -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N
    (∀ μ ∈ spectrum ℝ J, μ < 0) ∧ (∀ μ ∈ spectrum ℂ (J.map Complex.ofReal), μ.re < 0) := by
  dsimp only; refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [spectrum_scalarMeanFieldJacobian_of_two_le hN] at hμ; rcases hμ with rfl | rfl <;> linarith
  · rw [complex_spectrum_scalarMeanFieldJacobian_of_two_le hN] at hμ
    rcases hμ with rfl | rfl <;> simp [hα, hdf]

/-- For `2 ≤ N`, `0 < α`, and `deriv f xStar = 0`, `J` has eigenvalues `0` and `-α`
(multiplicity `N - 1`). -/
theorem scalarMeanFieldJacobian_neutral_of_deriv_eq_zero {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ}
    {α xStar : ℝ} (hα : 0 < α) (hdf : deriv f xStar = 0) :
    let J := -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N
    0 ∈ spectrum ℝ J ∧ -α ∈ spectrum ℝ J ∧ -α < 0 ∧ J.charpoly.rootMultiplicity (-α) = N - 1 := by
  let _ : NeZero N := ⟨by omega⟩
  have hspec := spectrum_scalarMeanFieldJacobian_of_two_le hN f α xStar
  exact ⟨by rw [hspec, hdf]; exact Or.inr rfl, by rw [hspec]; exact Or.inl rfl, by linarith,
    rootMultiplicity_neg_alpha_of_ne (by linarith)⟩

/-- For `2 ≤ N`, `0 < α`, and `0 < deriv f xStar`, `J` is a saddle (`f'(x*) > 0`, `-α < 0`). -/
theorem scalarMeanFieldJacobian_saddle_of_deriv_pos {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} {α xStar : ℝ}
    (hα : 0 < α) (hdf : 0 < deriv f xStar) :
    let J := -α • (1 : Matrix (Fin N) (Fin N) ℝ) + (deriv f xStar + α) • uniformMeanFieldProj N
    deriv f xStar ∈ spectrum ℝ J ∧ 0 < deriv f xStar ∧ -α ∈ spectrum ℝ J ∧ -α < 0 ∧
      J.charpoly.rootMultiplicity (-α) = N - 1 := by
  let _ : NeZero N := ⟨by omega⟩
  have hspec := spectrum_scalarMeanFieldJacobian_of_two_le hN f α xStar
  exact ⟨by rw [hspec]; exact Or.inr rfl, hdf, by rw [hspec]; exact Or.inl rfl, by linarith,
    rootMultiplicity_neg_alpha_of_ne (by linarith)⟩

/-! ### Generalized decay Jacobians and Generalization B spectral theory -/

/-- Fixed-point Jacobian `f'(x*) Ω₁ - D (1 - Ω₁)` under `generalizedDecayA`. -/
noncomputable def genAFixedPointJac {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  deriv f xStar • uniformMeanFieldProj N - diagMat D * (1 - uniformMeanFieldProj N)
theorem genAFixedPointJac_def {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    genAFixedPointJac f xStar D =
      deriv f xStar • uniformMeanFieldProj N - diagMat D * (1 - uniformMeanFieldProj N) := by rfl

/-- Fixed-point Jacobian `f'(x*) Ω₁ - (1 - Ω₁) D (1 - Ω₁)` under `generalizedDecayB`. -/
noncomputable def genBFixedPointJac {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := deriv f xStar • uniformMeanFieldProj N -
  (1 - uniformMeanFieldProj N) * diagMat D * (1 - uniformMeanFieldProj N)
theorem genBFixedPointJac_def {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    genBFixedPointJac f xStar D = deriv f xStar • uniformMeanFieldProj N -
      (1 - uniformMeanFieldProj N) * diagMat D * (1 - uniformMeanFieldProj N) := by rfl

/-- Commuting PEDS Jacobian at `xStar • onesVec N` under `generalizedDecayA`. -/
theorem jacobianMatrix_scalarPedsCommField_genA {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (D : Fin N → ℝ)
    (xStar : ℝ) : jacobianMatrix (scalarPedsCommField a (uniformMeanFieldProj N)
      (generalizedDecayA D (uniformMeanFieldProj N)) (onesVec N)) (xStar • onesVec N) =
      genAFixedPointJac f xStar D := by
  ext i r; rw [jacobianMatrix_pedsCommLinear hf (uniformMeanFieldProj N)
    (diagMat D * (1 - uniformMeanFieldProj N)) (fun Y ↦ generalizedDecayA_def D _ Y),
    genAFixedPointJac_def]; simp [mul_comm (deriv f xStar)]

/-- Non-commuting PEDS Jacobian at `xStar • onesVec N` under `generalizedDecayA` (`[NeZero N]`). -/
theorem jacobianMatrix_scalarPedsNoncommField_genA {N : ℕ} [NeZero N] {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (D : Fin N → ℝ)
    (xStar : ℝ) : jacobianMatrix (scalarPedsNoncommField a (uniformMeanFieldProj N)
      (generalizedDecayA D (uniformMeanFieldProj N)) (onesVec N)) (xStar • onesVec N) =
      genAFixedPointJac f xStar D := by
  ext i r; rw [jacobianMatrix_pedsNoncommLinear hf (uniformMeanFieldProj N)
    (diagMat D * (1 - uniformMeanFieldProj N)) (fun Y ↦ generalizedDecayA_def D _ Y),
    noncommCore_fderiv_uniformMeanField hf, genAFixedPointJac_def]; simp

/-- Commuting PEDS Jacobian at `xStar • onesVec N` under `generalizedDecayB`. -/
theorem jacobianMatrix_scalarPedsCommField_genB {N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (D : Fin N → ℝ)
    (xStar : ℝ) : jacobianMatrix (scalarPedsCommField a (uniformMeanFieldProj N)
      (generalizedDecayB D (uniformMeanFieldProj N)) (onesVec N)) (xStar • onesVec N) =
      genBFixedPointJac f xStar D := by
  ext i r; rw [jacobianMatrix_pedsCommLinear hf (uniformMeanFieldProj N)
    ((1 - uniformMeanFieldProj N) * diagMat D * (1 - uniformMeanFieldProj N))
    (fun Y ↦ generalizedDecayB_def D _ Y), genBFixedPointJac_def]; simp [mul_comm (deriv f xStar)]

/-- Non-commuting PEDS Jacobian at `xStar • onesVec N` under `generalizedDecayB` (`[NeZero N]`). -/
theorem jacobianMatrix_scalarPedsNoncommField_genB {N : ℕ} [NeZero N] {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (D : Fin N → ℝ)
    (xStar : ℝ) : jacobianMatrix (scalarPedsNoncommField a (uniformMeanFieldProj N)
      (generalizedDecayB D (uniformMeanFieldProj N)) (onesVec N)) (xStar • onesVec N) =
      genBFixedPointJac f xStar D := by
  ext i r; rw [jacobianMatrix_pedsNoncommLinear hf (uniformMeanFieldProj N)
    ((1 - uniformMeanFieldProj N) * diagMat D * (1 - uniformMeanFieldProj N))
    (fun Y ↦ generalizedDecayB_def D _ Y), noncommCore_fderiv_uniformMeanField hf,
    genBFixedPointJac_def]; simp

/-- For any idempotent `Ω`, `deriv f xStar • Ω` commutes with `(1 - Ω) * diagMat D * (1 - Ω)`. -/
theorem commute_smul_idempotent_genBDecayMat {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    Commute (deriv f xStar • Ω) ((1 - Ω) * diagMat D * (1 - Ω)) := by
  have h1 : Ω * (1 - Ω) = 0 := by rw [mul_sub, mul_one, hΩ.eq, sub_self]
  have h2 : (1 - Ω) * Ω = 0 := by rw [sub_mul, one_mul, hΩ.eq, sub_self]
  change (deriv f xStar • Ω) * ((1 - Ω) * diagMat D * (1 - Ω)) =
    ((1 - Ω) * diagMat D * (1 - Ω)) * (deriv f xStar • Ω)
  rw [smul_mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, zero_mul, zero_mul, smul_zero,
    mul_smul_comm, Matrix.mul_assoc, h2, mul_zero, smul_zero]

/-- The Generalization B fixed-point Jacobian `genBFixedPointJac f xStar D` is symmetric. -/
theorem isSymm_genBFixedPointJac {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    (genBFixedPointJac f xStar D).IsSymm := by
  rw [IsSymm, genBFixedPointJac_def, transpose_sub, transpose_smul, transpose_uniformMeanFieldProj]
  congr 1; rw [transpose_mul, transpose_mul, transpose_sub, transpose_one,
    transpose_uniformMeanFieldProj, (isSymm_diagMat D).eq, Matrix.mul_assoc]

/-- For `N ≠ 0`, `onesVec N` is an eigenvector of `genBFixedPointJac` with eigenvalue `f'(x*)`. -/
theorem genBFixedPointJac_mulVec_ones {N : ℕ} [NeZero N] (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) :
    genBFixedPointJac f xStar D *ᵥ onesVec N = deriv f xStar • onesVec N := by
  rw [genBFixedPointJac_def, sub_mulVec, smul_mulVec, uniformMeanFieldProj_mulVec_ones,
    ← mulVec_mulVec, one_sub_uniformMeanFieldProj_mulVec_ones, mulVec_zero, sub_zero]
private lemma dotProduct_genBDecayMat {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.IsSymm)
    (D v : Fin N → ℝ) : dotProduct v (((1 - Ω) * diagMat D * (1 - Ω)) *ᵥ v) =
      ∑ i : Fin N, D i * (((1 - Ω) *ᵥ v) i) ^ 2 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_sub, transpose_one, hΩ.eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [diagMat_def, mulVec_diagonal]; ring

/-- For symmetric idempotent `Ω` and positive `D`, `ker((1 - Ω) D (1 - Ω)) = range Ω`. -/
theorem ker_genBDecayMat_eq_range {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ_idem : IsIdempotentElem Ω) (hΩ_symm : Ω.IsSymm) {D : Fin N → ℝ} (hD : ∀ i, 0 < D i) :
    LinearMap.ker (((1 - Ω) * diagMat D * (1 - Ω)).mulVecLin) = LinearMap.range Ω.mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨fun hv ↦ ⟨v, ?_⟩, ?_⟩
  · have hquad : ∑ i : Fin N, D i * (((1 - Ω) *ᵥ v) i) ^ 2 = 0 := by
      rw [← dotProduct_genBDecayMat hΩ_symm, hv, dotProduct_zero]
    have hu0 (i : Fin N) : ((1 - Ω) *ᵥ v) i = 0 :=
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hD j).le (sq_nonneg _)).mp hquad i (Finset.mem_univ i))).elim
        (fun hDi ↦ absurd hDi (hD i).ne') sq_eq_zero_iff.mp
    exact (sub_eq_zero.mp (_root_.funext fun i ↦ by simpa [sub_mulVec] using hu0 i)).symm
  · rintro ⟨w, rfl⟩; rw [mulVec_mulVec, Matrix.mul_assoc ((1 - Ω) * diagMat D),
      show (1 - Ω) * Ω = 0 by rw [sub_mul, one_mul, hΩ_idem.eq, sub_self], mul_zero, zero_mulVec]

/-- Positive Rayleigh bounds `min_i D_i ≤ μ ≤ max_i D_i` on `(1 - Ω₁) *ᵥ v = v`. -/
theorem genBDecayMat_eigenvalue_bounds_of_sub_mulVec_eq {N : ℕ} [NeZero N] {D : Fin N → ℝ}
    (hD : ∀ i : Fin N, 0 < D i) {v : Fin N → ℝ} {μ : ℝ} (hv : v ≠ 0)
    (hproj : (1 - uniformMeanFieldProj N) *ᵥ v = v)
    (heig : ((1 - uniformMeanFieldProj N) * diagMat D * (1 - uniformMeanFieldProj N)) *ᵥ v =
      μ • v) :
    (0 < μ ∧ μ ≤ Finset.univ.sup' Finset.univ_nonempty D) ∧
      Finset.univ.inf' Finset.univ_nonempty D ≤ μ := by
  have hquad : ∑ i : Fin N, D i * (v i) ^ 2 = μ * ∑ i : Fin N, (v i) ^ 2 := by
    have hdot := congr_arg (dotProduct v) heig
    rw [dotProduct_genBDecayMat (by rw [IsSymm, transpose_uniformMeanFieldProj]), hproj,
      dotProduct_smul, smul_eq_mul,
      show dotProduct v v = ∑ i, (v i) ^ 2 from Finset.sum_congr rfl fun i _ ↦ by ring] at hdot
    exact hdot
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hv_pos : 0 < ∑ i : Fin N, (v i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hμ_le : μ ≤ Finset.univ.sup' Finset.univ_nonempty D := le_of_mul_le_mul_right
    (by rw [← hquad, Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' D hi) (sq_nonneg (v i))) hv_pos
  have hμ_ge : Finset.univ.inf' Finset.univ_nonempty D ≤ μ := le_of_mul_le_mul_right
    (by rw [← hquad, Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le D hi) (sq_nonneg (v i))) hv_pos
  exact ⟨⟨((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hD i).trans_le hμ_ge, hμ_le⟩,
    hμ_ge⟩

/-- On `ker Ω₁`, eigenvalues of `genBFixedPointJac` (`D > 0`) lie in
`[-(max D), -(min D)] ⊂ (-∞, 0)`. -/
theorem genBFixedPointJac_eigenvalue_bounds_on_ker {N : ℕ} [NeZero N] {f : ℝ → ℝ} {xStar : ℝ}
    {D : Fin N → ℝ} (hD : ∀ i : Fin N, 0 < D i) {v : Fin N → ℝ} {ν : ℝ} (hv : v ≠ 0)
    (hker : uniformMeanFieldProj N *ᵥ v = 0) (heig : genBFixedPointJac f xStar D *ᵥ v = ν • v) :
    -Finset.univ.sup' Finset.univ_nonempty D ≤ ν ∧
      ν ≤ -Finset.univ.inf' Finset.univ_nonempty D ∧ ν < 0 := by
  have hproj : (1 - uniformMeanFieldProj N) *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, hker, sub_zero]
  have hB : ((1 - uniformMeanFieldProj N) * diagMat D * (1 - uniformMeanFieldProj N)) *ᵥ v =
      (-ν) • v := by
    rw [genBFixedPointJac_def, sub_mulVec, smul_mulVec, hker, smul_zero, zero_sub] at heig
    rw [neg_smul, ← heig, neg_neg]
  obtain ⟨⟨_, hle⟩, hge⟩ := genBDecayMat_eigenvalue_bounds_of_sub_mulVec_eq hD hv hproj hB
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Generalization A: Gershgorin localization and counterexample -/

/-- Closed-form diagonal entry `N⁻¹ * f'(x*) - ((N - 1) / N) * D_i` of `genAFixedPointJac`. -/
theorem genAFixedPointJac_diag_apply {N : ℕ} [NeZero N] (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ)
    (i : Fin N) : genAFixedPointJac f xStar D i i =
      (N : ℝ)⁻¹ * deriv f xStar - ((N - 1 : ℝ) / N) * D i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [genAFixedPointJac_def, Matrix.sub_apply, Matrix.smul_apply, uniformMeanFieldProj_apply,
    diagMat_mul_apply, Matrix.sub_apply, one_apply_eq, uniformMeanFieldProj_apply, smul_eq_mul]
  field_simp [hN]
private lemma genAFixedPointJac_apply_of_ne {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    genAFixedPointJac f xStar D i j = (N : ℝ)⁻¹ * (deriv f xStar + D i) := by
  rw [genAFixedPointJac_def, Matrix.sub_apply, Matrix.smul_apply, uniformMeanFieldProj_apply,
    diagMat_mul_apply, Matrix.sub_apply, one_apply_ne hij, uniformMeanFieldProj_apply, smul_eq_mul]
  ring

/-- Row off-diagonal sum `((N - 1) / N) * |f'(x*) + D_i|` of complexified `genAFixedPointJac`. -/
theorem genAFixedPointJac_offDiagRowSum {N : ℕ} [NeZero N] (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ)
    (i : Fin N) : ((genAFixedPointJac f xStar D).map (algebraMap ℝ ℂ)).offDiagRowSum i =
      ((N - 1 : ℝ) / N) * |deriv f xStar + D i| := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : ∀ j ∈ Finset.univ.erase i,
      ‖((genAFixedPointJac f xStar D).map (algebraMap ℝ ℂ)) i j‖ =
        (N : ℝ)⁻¹ * |deriv f xStar + D i| := fun j hj ↦ by
    rw [Matrix.map_apply, genAFixedPointJac_apply_of_ne f xStar D (Finset.mem_erase.mp hj).1.symm]
    change ‖Complex.ofReal ((N : ℝ)⁻¹ * (deriv f xStar + D i))‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
  rw [offDiagRowSum_def, Finset.sum_congr rfl hc, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hN1, Nat.cast_one]; ring

/-- Column off-diagonal sum `N⁻¹ * ∑_{k ≠ i} |f'(x*) + D_k|` of complexified `genAFixedPointJac`. -/
theorem genAFixedPointJac_offDiagColSum {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ)
    (i : Fin N) : ((genAFixedPointJac f xStar D).map (algebraMap ℝ ℂ)).offDiagColSum i =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i, |deriv f xStar + D k| := by
  rw [offDiagColSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.map_apply, genAFixedPointJac_apply_of_ne f xStar D (Finset.mem_erase.mp hk).1]
  change ‖Complex.ofReal ((N : ℝ)⁻¹ * (deriv f xStar + D k))‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
private lemma hasEigenvalue_of_mem_spectrum_complex {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A) : Module.End.HasEigenvalue (toLin' A) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
  exact mem_spectrum_iff_isRoot_charpoly.mp hμ

/-- **Exact row Gershgorin localization for Generalization A**. -/
theorem genA_eigenvalue_mem_rowGershgorin {N : ℕ} [NeZero N] (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((genAFixedPointJac f xStar D).map (algebraMap ℝ ℂ))) :
    ∃ i : Fin N, ‖μ - (genAFixedPointJac f xStar D i i : ℂ)‖ ≤
      ((N - 1 : ℝ) / N) * |deriv f xStar + D i| := by
  obtain ⟨i, hi⟩ := exists_mem_gershgorinRowDisk_of_hasEigenvalue
    (hasEigenvalue_of_mem_spectrum_complex _ hμ)
  rw [mem_gershgorinRowDisk_iff, genAFixedPointJac_offDiagRowSum] at hi; exact ⟨i, hi⟩

/-- **Exact column Gershgorin localization for Generalization A**. -/
theorem genA_eigenvalue_mem_colGershgorin {N : ℕ} (f : ℝ → ℝ) (xStar : ℝ) (D : Fin N → ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((genAFixedPointJac f xStar D).map (algebraMap ℝ ℂ))) :
    ∃ i : Fin N, ‖μ - (genAFixedPointJac f xStar D i i : ℂ)‖ ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i, |deriv f xStar + D k| := by
  obtain ⟨i, hi⟩ := exists_norm_sub_diag_le_offDiagColSum_of_hasEigenvalue
    (hasEigenvalue_of_mem_spectrum_complex _ hμ)
  rw [genAFixedPointJac_offDiagColSum] at hi; exact ⟨i, hi⟩

/-- **Repaired uniform Gershgorin bound for Generalization A**. -/
theorem genA_eigenvalue_mem_uniformGershgorin {N : ℕ} [NeZero N] (f : ℝ → ℝ) (xStar : ℝ)
    (D : Fin N → ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((genAFixedPointJac f xStar D).map (algebraMap ℝ ℂ))) :
    ∃ i : Fin N, ‖μ - (genAFixedPointJac f xStar D i i : ℂ)‖ ≤ ((N - 1 : ℝ) / N) *
      (|deriv f xStar| + Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |D k|)) := by
  obtain ⟨i, hi⟩ := genA_eigenvalue_mem_rowGershgorin f xStar D hμ
  have hN1 : 1 ≤ (N : ℝ) := mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact ⟨i, hi.trans <| mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_right (Finset.le_sup' (fun k : Fin N ↦ |D k|) (Finset.mem_univ i)) _))
    (div_nonneg (by linarith) (by linarith))⟩

/-- Counterexample to omitting `+\bar{D}` in the uniform Generalization A radius (`N = 2`,
`f(x) = x^2`, `x* = 0`, `D = ![1, 3]`): eigenvalues `0, -2` miss the radius-`0` disks. -/
theorem not_mem_unrepaired_gershgorin_disks_genA :
    let f : ℝ → ℝ := fun x ↦ x ^ 2; let a : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let D : Fin 2 → ℝ := ![1, 3]; let J_A := genAFixedPointJac f 0 D
    let R_unrep : ℝ := ((2 - 1 : ℝ) / 2) * |deriv f 0|
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ ∧ f 0 = 0 ∧
      (∀ i : Fin 2, 0 < D i) ∧
      jacobianMatrix (scalarPedsCommField a (uniformMeanFieldProj 2)
        (generalizedDecayA D (uniformMeanFieldProj 2)) (onesVec 2)) ((0 : ℝ) • onesVec 2) = J_A ∧
      jacobianMatrix (scalarPedsNoncommField a (uniformMeanFieldProj 2)
        (generalizedDecayA D (uniformMeanFieldProj 2)) (onesVec 2)) ((0 : ℝ) • onesVec 2) = J_A ∧
      (0 : ℝ) ∈ spectrum ℝ J_A ∧ (-2 : ℝ) ∈ spectrum ℝ J_A ∧
      (0 : ℂ) ∈ spectrum ℂ (J_A.map (algebraMap ℝ ℂ)) ∧
      (-2 : ℂ) ∈ spectrum ℂ (J_A.map (algebraMap ℝ ℂ)) ∧ R_unrep = 0 ∧
      Metric.closedBall (J_A 0 0) R_unrep = {-1 / 2} ∧
      Metric.closedBall (J_A 1 1) R_unrep = {-3 / 2} ∧
      (0 : ℝ) ∉ (⋃ i : Fin 2, Metric.closedBall (J_A i i) R_unrep) ∧
      (-2 : ℝ) ∉ (⋃ i : Fin 2, Metric.closedBall (J_A i i) R_unrep) ∧
      (0 : ℂ) ∉ (⋃ i : Fin 2, Metric.closedBall (J_A i i : ℂ) R_unrep) ∧
      (-2 : ℂ) ∉ (⋃ i : Fin 2, Metric.closedBall (J_A i i : ℂ) R_unrep) := by
  intro f a D J_A R_unrep
  have hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ := by
    refine ⟨top_le_iff.mpr (FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero _ ?_),
      ENNReal.zero_lt_top, fun {y} _ ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop 2] with k hk
      exact FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ
        (ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne')
    · rw [zero_add, show f y = (FormalMultilinearSeries.ofScalars ℝ a 2) (fun _ ↦ y) by simp [f, a]]
      exact hasSum_single 2 fun k hk ↦ by simp [a, hk]
  have hdf0 : deriv f 0 = 0 := by rw [(hasDerivAt_pow 2 (0 : ℝ)).deriv]; norm_num
  have hR0 : R_unrep = 0 := by simp [R_unrep, hdf0]
  have hJ00 : J_A 0 0 = -1 / 2 := by simp [J_A, genAFixedPointJac_diag_apply, hdf0, D]; norm_num
  have hJ11 : J_A 1 1 = -3 / 2 := by simp [J_A, genAFixedPointJac_diag_apply, hdf0, D]; norm_num
  have hJ01 : J_A 0 1 = 1 / 2 := by
    simpa [J_A, hdf0, D] using genAFixedPointJac_apply_of_ne f 0 D (i := 0) (j := 1) (by decide)
  have hJ10 : J_A 1 0 = 3 / 2 := by
    rw [show J_A = genAFixedPointJac f 0 D from rfl,
      genAFixedPointJac_apply_of_ne f 0 D (by decide), hdf0]; simp [D]; norm_num
  have hchar : J_A.charpoly = X * (X + C 2) := by
    rw [charpoly_fin_two, trace_fin_two, det_fin_two, hJ00, hJ01, hJ10, hJ11]; norm_num; ring
  have hball_r : (⋃ i : Fin 2, Metric.closedBall (J_A i i) R_unrep) = {-1 / 2, -3 / 2} := by
    ext x; simp [Fin.exists_fin_two, hR0, hJ00, hJ11, eq_comm]
  have hball_c : (⋃ i : Fin 2, Metric.closedBall (J_A i i : ℂ) R_unrep) =
      {(-1 / 2 : ℂ), -3 / 2} := by ext z; simp [Fin.exists_fin_two, hR0, hJ00, hJ11, eq_comm]
  have hr (x : ℝ) : x ∈ spectrum ℝ J_A ↔ x = 0 ∨ x = -2 := by
    rw [mem_spectrum_iff_isRoot_charpoly, hchar]; simp [IsRoot.def, add_eq_zero_iff_eq_neg]
  have hc (z : ℂ) : z ∈ spectrum ℂ (J_A.map (algebraMap ℝ ℂ)) ↔ z = 0 ∨ z = -2 := by
    rw [mem_spectrum_iff_isRoot_charpoly, J_A.charpoly_map, hchar]
    simp [IsRoot.def, add_eq_zero_iff_eq_neg]
  exact ⟨hf, by simp [f], fun i ↦ by fin_cases i <;> simp [D],
    jacobianMatrix_scalarPedsCommField_genA hf D 0,
    jacobianMatrix_scalarPedsNoncommField_genA hf D 0,
    (hr 0).mpr (.inl rfl), (hr (-2)).mpr (.inr rfl),
    (hc 0).mpr (.inl rfl), (hc (-2)).mpr (.inr rfl), hR0,
    by rw [hR0, Metric.closedBall_zero, hJ00], by rw [hR0, Metric.closedBall_zero, hJ11],
    by rw [hball_r]; norm_num, by rw [hball_r]; norm_num,
    by rw [hball_c]; simp [Complex.ext_iff]; norm_num,
    by rw [hball_c]; simp [Complex.ext_iff]; norm_num⟩

end Papers.arxiv_2201_02355
