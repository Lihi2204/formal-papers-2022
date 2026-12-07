module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v2, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_06753.BipartiteSpectralGap
public import Papers.arxiv_2209_06753.HSSInstability

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Spectral Links and Global Laminar Pattern Convergence

Formalizes non-bipartite semi-regular diffusive bilayers achieving the laminar quotient spectral
extrema in polarised regimes, large-scale laminar eigenvector lifting, block-transformed auxiliary
Jacobians, cooperative and strongly monotone flows in pure-interlayer bilayers, laminar-subspace
invariance, and global forward convergence to contrasting laminar steady states under standard
Lean axioms (re-exporting bipartite symmetry, non-minimality, staggered contact bilayers, and
symmetric biadjacency spectral gaps from `BipartiteSpectralGap`).

## Main declarations

* `Papers.«arxiv-2209.06753».staggeredFourBlock`, `staggeredDiffusiveBilayer`,
  `isConnectivityMatrix_staggeredDiffusiveBilayer`, `not_isBipartite_staggeredDiffusiveBilayer`,
  `isLeast_spectrum_staggeredDiffusiveBilayer`.
* `Papers.«arxiv-2209.06753».reducedLaminarEigenvector`,
  `mulVec_bilayerLiftMatrix_reducedLaminarEigenvector`, `bilayerSignDiag_mulVec_laminarLift_pos`,
  `bilayerSignDiag_conj_auxiliaryJacobian`,
  `offDiag_rowSum_bilayerSignDiag_conj_auxiliaryJacobian`, `IsPureInterlayer`,
  `isMetzler_transformedLargeAuxiliaryJacobian_pureInterlayer`,
  `isIrreducibleMetzler_transformedLargeAuxiliaryJacobian_pureInterlayer`,
  `monotone_flow_largeAuxiliary_pureInterlayer`, `bilayerLiftState`,
  `auxiliaryVectorField_bilayerLiftState`, `exists_global_laminar_convergence_pureInterlayer`,
  `IOSystem.exists_global_laminar_convergence_pureInterlayer`,
  `equitable_polarised_spectral_dominance_and_laminar_convergence`.

## Source correspondence

* `arXiv:2209.06753v2`, Sec. 3.3 (`\label{sec:spec_links}`, lines 886–937): non-bipartite
  semi-regular diffusive bilayer spectral extrema (family `G₃`, degrees `(2, 4, 2, 4)`, in
  Table 2 `\label{tab:non_bi_summary}`; family `G₁` is in `BipartiteSpectralGap`).
* `arXiv:2209.06753v2`, Sec. 3.4 (`\label{sec:global_convergence}`, lines 941–1043): Lemma 3.6
  (`\label{lemma:large_scale_mono}`, `\label{eqn:large_aux}`, `\label{eqn:quo_to_large_map}`,
  `\label{eqn:aux_large_jac_trans}`) and Theorem 3.2 (`\label{thm:global_convergence}`).

## Formalization notes

* Lemma 3.6 and Theorem 3.2 (`arXiv:2209.06753v2`, lines 945–1042): nonnegative off-diagonal row
  sums (lines 1022–1030) do not imply Type K monotonicity on `(L₁ ⊕ L₂)` when `w₁ > 0`
  (`counterexample_lemma_large_scale_mono_pos_w1` in `ErrataMonotoneCounterexamples.lean`).
  Full-space
  `Matrix.IsMetzler` / `Matrix.IsIrreducibleMetzler` monotonicity holds in the pure-interlayer
  (`w₁ = 0`) regime, while for general `w₁, w₂ > 0` the equitable laminar subspace
  `bilayerLiftState` is flow-invariant and preserves unique global forward laminar convergence.
-/

public section

namespace Papers.arxiv_2209_06753

open Filter Matrix Polynomial Set
open scoped Kronecker Matrix NNReal Topology

/-! ### 1. Non-bipartite staggered diffusive bilayers achieving laminar spectral extrema -/

/-- Staggered four-neighbor interlayer block `B_{i, j} = w` for shifts `{-1, 0, 1, 2} mod m`. -/
def staggeredFourBlock (m : ℕ) (w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (i.val + m - 1) % m = j.val ∨ j.val = i.val ∨
    (i.val + 1) % m = j.val ∨ (i.val + 2) % m = j.val then w else 0

theorem staggeredFourBlock_def (m : ℕ) (w : ℝ) : staggeredFourBlock m w =
    Matrix.of fun i j ↦ if (i.val + m - 1) % m = j.val ∨ j.val = i.val ∨
      (i.val + 1) % m = j.val ∨ (i.val + 2) % m = j.val then w else 0 := by rfl

@[simp] theorem staggeredFourBlock_apply (m : ℕ) (w : ℝ) (i j : Fin m) :
    staggeredFourBlock m w i j = if (i.val + m - 1) % m = j.val ∨ j.val = i.val ∨
      (i.val + 1) % m = j.val ∨ (i.val + 2) % m = j.val then w else 0 := by rfl

private lemma staggeredFourBlock_eq_shiftMat {m : ℕ} (hm : 5 ≤ m) (w : ℝ) :
    staggeredFourBlock m w =
      w • (shiftMat m (m - 1) + shiftMat m 0 + shiftMat m 1 + shiftMat m 2) := by
  ext i j; simp only [staggeredFourBlock_apply, Matrix.smul_apply, Matrix.add_apply,
    shiftMat_apply, smul_eq_mul]
  have h0 : (i.val + m - 1) % m = j.val ↔ j = finShift m (m - 1) i := by
    rw [Fin.ext_iff, finShift_val, show i.val + m - 1 = i.val + (m - 1) by omega, eq_comm]
  have h1 : j.val = i.val ↔ j = finShift m 0 i := by rw [finShift_zero, Fin.ext_iff]
  have h2 : (i.val + 1) % m = j.val ↔ j = finShift m 1 i := by
    rw [Fin.ext_iff, finShift_val, eq_comm]
  have h3 : (i.val + 2) % m = j.val ↔ j = finShift m 2 i := by
    rw [Fin.ext_iff, finShift_val, eq_comm]
  simp only [h0, h1, h2, h3]
  have ne01 := finShift_ne_of_lt (by omega : m - 1 < m) (by omega : 0 < m) (by omega) i
  have ne02 := finShift_ne_of_lt (by omega : m - 1 < m) (by omega : 1 < m) (by omega) i
  have ne03 := finShift_ne_of_lt (by omega : m - 1 < m) (by omega : 2 < m) (by omega) i
  have ne12 := finShift_ne_of_lt (by omega : 0 < m) (by omega : 1 < m) (by omega) i
  have ne13 := finShift_ne_of_lt (by omega : 0 < m) (by omega : 2 < m) (by omega) i
  have ne23 := finShift_ne_of_lt (by omega : 1 < m) (by omega : 2 < m) (by omega) i
  by_cases c0 : j = finShift m (m - 1) i
  · subst c0; simp [-finShift_zero, ne01, ne02, ne03]
  · by_cases c1 : j = finShift m 0 i
    · subst c1; simp [-finShift_zero, ne01.symm, ne12, ne13]
    · by_cases c2 : j = finShift m 1 i
      · subst c2; simp [-finShift_zero, ne02.symm, ne12.symm, ne23]
      · by_cases c3 : j = finShift m 2 i
        · subst c3; simp [-finShift_zero, ne03.symm, ne13.symm, ne23.symm]
        · simp [-finShift_zero, c0, c1, c2, c3]

/-- Non-bipartite staggered diffusive bilayer adjacency matrix (`n₁ = 2, n₂ = 4`) on
`Fin m ⊕ Fin m`. -/
noncomputable def staggeredDiffusiveBilayer (m : ℕ) (w₁ w₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let s := 2 * w₁ + 4 * w₂
  bilayerBlockMatrix (cycleBlock m (w₁ / s)) (staggeredFourBlock m (w₂ / s))
    (cycleBlock m (w₁ / s))

theorem staggeredDiffusiveBilayer_def (m : ℕ) (w₁ w₂ : ℝ) :
    staggeredDiffusiveBilayer m w₁ w₂ =
      bilayerBlockMatrix (cycleBlock m (w₁ / (2 * w₁ + 4 * w₂)))
        (staggeredFourBlock m (w₂ / (2 * w₁ + 4 * w₂)))
        (cycleBlock m (w₁ / (2 * w₁ + 4 * w₂))) := by rfl

@[simp] theorem isSymm_staggeredDiffusiveBilayer (m : ℕ) (w₁ w₂ : ℝ) :
    (staggeredDiffusiveBilayer m w₁ w₂).IsSymm := by
  rw [staggeredDiffusiveBilayer_def, isSymm_bilayerBlockMatrix_iff]
  exact ⟨isSymm_cycleBlock _ _, isSymm_cycleBlock _ _⟩

/-- Equitable partition of `staggeredDiffusiveBilayer m w₁ w₂` with quotient parameter
`w₁ / (w₁ + 2 * w₂)` and laminar eigenvalue `(w₁ - 2 * w₂) / (w₁ + 2 * w₂)`. -/
theorem isEquitablePartition_staggeredDiffusiveBilayer {m : ℕ} (hm : 5 ≤ m) {w₁ w₂ : ℝ}
    (hs : w₁ + 2 * w₂ ≠ 0) :
    Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (w₁ / (w₁ + 2 * w₂)) (w₁ / (w₁ + 2 * w₂)))
      (staggeredDiffusiveBilayer m w₁ w₂) ∧
      polarityFraction 2 4 w₁ w₂ = w₁ / (w₁ + 2 * w₂) ∧
      laminarEigenvalue (w₁ / (w₁ + 2 * w₂)) (w₁ / (w₁ + 2 * w₂)) =
        (w₁ - 2 * w₂) / (w₁ + 2 * w₂) := by
  have hs2 : 2 * w₁ + 4 * w₂ ≠ 0 := fun h ↦ hs (by linarith)
  have hrow4 (w : ℝ) (i : Fin m) : (∑ j : Fin m, staggeredFourBlock m w i j) = 4 * w := by
    rw [staggeredFourBlock_eq_shiftMat hm]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_shiftMat_row]; ring
  have hcol4 (w : ℝ) (j : Fin m) : (∑ i : Fin m, staggeredFourBlock m w i j) = 4 * w := by
    rw [staggeredFourBlock_eq_shiftMat hm]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_shiftMat_col]; ring
  have h1sub : 1 - w₁ / (w₁ + 2 * w₂) = 2 * w₂ / (w₁ + 2 * w₂) := by rw [one_sub_div hs]; ring
  refine ⟨isEquitablePartition_bilayerPartition_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    by rw [polarityFraction_def]; push_cast; rw [div_eq_div_iff hs2 hs]; ring,
    by rw [laminarEigenvalue_def]; field_simp; ring⟩
  · simp only [staggeredDiffusiveBilayer_def, bilayerBlockMatrix_inl_inl,
      bilayerBlockMatrix_inl_inr, sum_cycleBlock_row (by omega : 3 ≤ m), hrow4,
      reducedBilayerMatrix_zero_zero, reducedBilayerMatrix_zero_one, h1sub]
    constructor <;> rw [mul_div_assoc', div_eq_div_iff hs2 hs] <;> ring
  · simp only [staggeredDiffusiveBilayer_def, bilayerBlockMatrix_inr_inl,
      bilayerBlockMatrix_inr_inr, sum_cycleBlock_row (by omega : 3 ≤ m), hcol4,
      reducedBilayerMatrix_one_zero, reducedBilayerMatrix_one_one, h1sub]
    constructor <;> rw [mul_div_assoc', div_eq_div_iff hs2 hs] <;> ring

/-- For `5 ≤ m` and `0 < w₁, 0 < w₂`, `staggeredDiffusiveBilayer m w₁ w₂` is a connectivity
matrix. -/
theorem isConnectivityMatrix_staggeredDiffusiveBilayer {m : ℕ} (hm : 5 ≤ m) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) : IsConnectivityMatrix (staggeredDiffusiveBilayer m w₁ w₂) := by
  have hs : 0 < 2 * w₁ + 4 * w₂ := by linarith
  have hEq := (isEquitablePartition_staggeredDiffusiveBilayer (w₁ := w₁) (w₂ := w₂) hm
    (by linarith)).1
  rw [staggeredDiffusiveBilayer_def] at hEq ⊢
  exact isConnectivityMatrix_bilayer_cycle (div_pos hw₁ hs)
    (fun _ _ ↦ by rw [staggeredFourBlock_apply]; split_ifs <;> positivity)
    (fun _ ↦ by rw [staggeredFourBlock_apply]; simp [div_pos hw₂ hs]) hEq

/-- For `5 ≤ m` and `0 < w₁, 0 < w₂`, `staggeredDiffusiveBilayer m w₁ w₂` has a non-bipartite
support graph. -/
theorem not_isBipartite_staggeredDiffusiveBilayer {m : ℕ} (hm : 5 ≤ m) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) : ¬ (matrixSupportGraph (staggeredDiffusiveBilayer m w₁ w₂)).IsBipartite := by
  have hs : 0 < 2 * w₁ + 4 * w₂ := by linarith
  refine not_isBipartite_of_triangle (a := (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin m))
    (b := Sum.inl ⟨1, by omega⟩) (c := Sum.inr ⟨1, by omega⟩) ?_ ?_ ?_
  · rw [matrixSupportGraph_adj]; refine ⟨by simp, Or.inl ?_⟩
    simp [staggeredDiffusiveBilayer_def, Nat.mod_eq_of_lt (by omega : 1 < m),
      (div_pos hw₁ hs).ne']
  · rw [matrixSupportGraph_adj]; refine ⟨by simp, Or.inl ?_⟩
    simp [staggeredDiffusiveBilayer_def, (div_pos hw₂ hs).ne']
  · rw [matrixSupportGraph_adj]; refine ⟨by simp, Or.inr ?_⟩
    simp [staggeredDiffusiveBilayer_def, Nat.mod_eq_of_lt (by omega : 1 < m),
      (div_pos hw₂ hs).ne']

/-- For `5 ≤ m`, `0 < w₁`, and `2 * w₁ ≤ w₂`, `spectrum ℝ (staggeredDiffusiveBilayer m w₁ w₂)` has
least element `(w₁ - 2 * w₂) / (w₁ + 2 * w₂)` and greatest element `1`. -/
theorem isLeast_spectrum_staggeredDiffusiveBilayer {m : ℕ} (hm : 5 ≤ m) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 2 * w₁ ≤ w₂) :
    IsLeast (spectrum ℝ (staggeredDiffusiveBilayer m w₁ w₂)) ((w₁ - 2 * w₂) / (w₁ + 2 * w₂)) ∧
      IsGreatest (spectrum ℝ (staggeredDiffusiveBilayer m w₁ w₂)) 1 := by
  have hw₂_pos : 0 < w₂ := by linarith
  have hs : 0 < 2 * w₁ + 4 * w₂ := by linarith
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hEq, _, hlam⟩ := isEquitablePartition_staggeredDiffusiveBilayer (w₁ := w₁) (w₂ := w₂) hm
    (by linarith)
  have hstoch := (isConnectivityMatrix_iff.mp
    (isConnectivityMatrix_staggeredDiffusiveBilayer hm hw₁ hw₂_pos)).1
  have hmem : (w₁ - 2 * w₂) / (w₁ + 2 * w₂) ∈ spectrum ℝ (staggeredDiffusiveBilayer m w₁ w₂) := by
    rw [← hlam, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact isRoot_charpoly_laminarEigenvalue hEq
  refine ⟨isLeast_spectrum_of_rayleigh hmem fun x ↦ ?_,
    isGreatest_spectrum_one_of_mem_rowStochastic hstoch⟩
  let u : Fin m → ℝ := fun i ↦ x (Sum.inl i); let v : Fin m → ℝ := fun i ↦ x (Sum.inr i)
  let S : ℕ → ℝ := fun d ↦ ∑ i : Fin m, (u i + v (finShift m d i)) ^ 2
  have hquad_exp : (2 * w₁ + 4 * w₂) *
      (x ⬝ᵥ (staggeredDiffusiveBilayer m w₁ w₂ *ᵥ x) -
        ((w₁ - 2 * w₂) / (w₁ + 2 * w₂)) * (x ⬝ᵥ x)) =
      -w₁ * ((∑ i, (u i - u (finShift m 1 i)) ^ 2) + ∑ i, (v i - v (finShift m 1 i)) ^ 2) +
      w₂ * (S (m - 1) + S 0 + S 1 + S 2) := by
    have hxx : x ⬝ᵥ x = (∑ i, u i ^ 2) + ∑ i, v i ^ 2 := by
      simp only [dotProduct, Fintype.sum_sum_type, u, v, sq]
    have hxWx := dotProduct_bilayer_symm (cycleBlock m (w₁ / (2 * w₁ + 4 * w₂)))
      (staggeredFourBlock m (w₂ / (2 * w₁ + 4 * w₂))) x
    rw [← staggeredDiffusiveBilayer_def] at hxWx
    have huB : u ⬝ᵥ (staggeredFourBlock m (w₂ / (2 * w₁ + 4 * w₂)) *ᵥ v) =
        (w₂ / (2 * w₁ + 4 * w₂)) *
          ((∑ i, u i * v (finShift m (m - 1) i)) + (∑ i, u i * v (finShift m 0 i)) +
            (∑ i, u i * v (finShift m 1 i)) + ∑ i, u i * v (finShift m 2 i)) := by
      rw [staggeredFourBlock_eq_shiftMat hm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [Matrix.add_mulVec, dotProduct_add]; simp only [dotProduct, shiftMat_mulVec]
    rw [hxWx, dotProduct_cycleBlock_mulVec (by omega : 3 ≤ m),
      dotProduct_cycleBlock_mulVec (by omega : 3 ≤ m), huB, hxx, sum_sub_finShift_sq m 1 u,
      sum_sub_finShift_sq m 1 v]
    simp only [S, sum_add_finShift_sq]
    have : w₁ + 2 * w₂ ≠ 0 := by linarith
    field_simp; ring
  have h1m (i : Fin m) : finShift m (m - 1) (finShift m 1 i) = i := by
    rw [finShift_finShift, show 1 + (m - 1) = m by omega, finShift_self]
  have hm1 (i : Fin m) : finShift m 1 (finShift m (m - 1) i) = i := by
    rw [finShift_finShift, show m - 1 + 1 = m by omega, finShift_self]
  have hm2 (i : Fin m) : finShift m 2 (finShift m (m - 1) i) = finShift m 1 i := by
    rw [finShift_finShift, show m - 1 + 2 = m + 1 by omega, ← finShift_finShift, finShift_self]
  have hu1 : (∑ i, (u i - u (finShift m 1 i)) ^ 2) ≤ 2 * S (m - 1) + 2 * S 0 := by
    have h := sum_sub_sq_le_two_sum_sq u
      (fun i ↦ u (finShift m 1 i) + v (finShift m (m - 1) (finShift m 1 i)))
      (fun i ↦ u i + v (finShift m 0 i)) fun i ↦ by
        rw [h1m i, finShift_zero]
        nlinarith [sq_nonneg ((u i + v i) + (u (finShift m 1 i) + v i))]
    rwa [sum_finShift m 1 (fun x ↦ (u x + v (finShift m (m - 1) x)) ^ 2)] at h
  have hu2 : (∑ i, (u i - u (finShift m 1 i)) ^ 2) ≤ 2 * S 1 + 2 * S 2 := by
    have h := sum_sub_sq_le_two_sum_sq u
      (fun i ↦ u (finShift m 1 i) + v (finShift m 1 (finShift m 1 i)))
      (fun i ↦ u i + v (finShift m 2 i)) fun i ↦ by
        rw [finShift_finShift]
        nlinarith [sq_nonneg ((u i + v (finShift m 2 i)) +
          (u (finShift m 1 i) + v (finShift m 2 i)))]
    rwa [sum_finShift m 1 (fun x ↦ (u x + v (finShift m 1 x)) ^ 2)] at h
  have hv1 : (∑ i, (v i - v (finShift m 1 i)) ^ 2) ≤ 2 * S (m - 1) + 2 * S 0 := by
    have h := sum_sub_sq_le_two_sum_sq v
      (fun i ↦ u (finShift m 1 i) + v (finShift m (m - 1) (finShift m 1 i)))
      (fun i ↦ u (finShift m 1 i) + v (finShift m 0 (finShift m 1 i))) fun i ↦ by
        rw [h1m i, finShift_zero]
        nlinarith [sq_nonneg ((u (finShift m 1 i) + v i) +
          (u (finShift m 1 i) + v (finShift m 1 i)))]
    rwa [sum_finShift m 1 (fun x ↦ (u x + v (finShift m (m - 1) x)) ^ 2),
      sum_finShift m 1 (fun x ↦ (u x + v (finShift m 0 x)) ^ 2)] at h
  have hv2 : (∑ i, (v i - v (finShift m 1 i)) ^ 2) ≤ 2 * S 1 + 2 * S 2 := by
    have h := sum_sub_sq_le_two_sum_sq v
      (fun i ↦ u (finShift m (m - 1) i) + v (finShift m 1 (finShift m (m - 1) i)))
      (fun i ↦ u (finShift m (m - 1) i) + v (finShift m 2 (finShift m (m - 1) i))) fun i ↦ by
        rw [hm1 i, hm2 i]
        nlinarith [sq_nonneg ((u (finShift m (m - 1) i) + v i) +
          (u (finShift m (m - 1) i) + v (finShift m 1 i)))]
    rwa [sum_finShift m (m - 1) (fun x ↦ (u x + v (finShift m 1 x)) ^ 2),
      sum_finShift m (m - 1) (fun x ↦ (u x + v (finShift m 2 x)) ^ 2)] at h
  have hS_nn : 0 ≤ S (m - 1) + S 0 + S 1 + S 2 :=
    add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [hquad_exp]; nlinarith) hs)

/-! ### 2. Large-scale laminar eigenvector, transformed Jacobian, and global convergence -/

/-- Reduced two-cell eigenvector `![1, (b - 1) / (1 - a)]` for `laminarEigenvalue a b`. -/
noncomputable def reducedLaminarEigenvector (a b : ℝ) : Fin 2 → ℝ := ![1, (b - 1) / (1 - a)]

theorem reducedLaminarEigenvector_def (a b : ℝ) :
    reducedLaminarEigenvector a b = ![1, (b - 1) / (1 - a)] := by rfl

@[simp] theorem reducedLaminarEigenvector_zero (a b : ℝ) :
    reducedLaminarEigenvector a b 0 = 1 := by rfl

@[simp] theorem reducedLaminarEigenvector_one (a b : ℝ) :
    reducedLaminarEigenvector a b 1 = (b - 1) / (1 - a) := by rfl

/-- When `a ≠ 1`, `reducedLaminarEigenvector a b` has eigenvalue `laminarEigenvalue a b`. -/
theorem reducedBilayerMatrix_mulVec_reducedLaminarEigenvector {a b : ℝ} (ha : a ≠ 1) :
    reducedBilayerMatrix a b *ᵥ reducedLaminarEigenvector a b =
      laminarEigenvalue a b • reducedLaminarEigenvector a b := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, laminarEigenvalue_def] <;>
    field_simp [h1a] <;> ring

/-- Under an equitable `bilayerPartition`, the lifted laminar vector is an eigenvector of `W`. -/
theorem mulVec_bilayerLiftMatrix_reducedLaminarEigenvector {L₁ L₂ : Type*} [Fintype L₁]
    [Fintype L₂] {a b : ℝ} (ha : a ≠ 1) {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : Matrix.IsEquitablePartition bilayerPartition (reducedBilayerMatrix a b) W) :
    W *ᵥ (bilayerLiftMatrix L₁ L₂ *ᵥ reducedLaminarEigenvector a b) =
      laminarEigenvalue a b • (bilayerLiftMatrix L₁ L₂ *ᵥ reducedLaminarEigenvector a b) := by
  rw [Matrix.mulVec_mulVec, mul_bilayerLiftMatrix_iff.mpr hEq, ← Matrix.mulVec_mulVec,
    reducedBilayerMatrix_mulVec_reducedLaminarEigenvector ha, Matrix.mulVec_smul]

@[simp] theorem transpose_bilayerSignDiag (L₁ L₂ : Type*) [DecidableEq L₁] [DecidableEq L₂] :
    (bilayerSignDiag L₁ L₂)ᵀ = bilayerSignDiag L₁ L₂ := by
  rw [bilayerSignDiag_def, Matrix.diagonal_transpose]

@[simp] theorem bilayerSignDiag_mul_self (L₁ L₂ : Type*) [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] : bilayerSignDiag L₁ L₂ * bilayerSignDiag L₁ L₂ = 1 := by
  rw [bilayerSignDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext (x | y) <;> simp

/-- For `a, b < 1`, `bilayerSignDiag L₁ L₂` orients the lifted laminar eigenvector into the
strictly positive orthant. -/
theorem bilayerSignDiag_mulVec_laminarLift_pos {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] {a b : ℝ} (ha : a < 1) (hb : b < 1) (u : L₁ ⊕ L₂) :
    0 < (bilayerSignDiag L₁ L₂ *ᵥ
      (bilayerLiftMatrix L₁ L₂ *ᵥ reducedLaminarEigenvector a b)) u := by
  rw [bilayerSignDiag_def, Matrix.mulVec_diagonal]
  cases u with
  | inl _ => simp
  | inr _ =>
    simp only [bilayerLiftMatrix_mulVec, Function.comp_apply, bilayerPartition_inr,
      reducedLaminarEigenvector_one]
    rw [show (-1 : ℝ) * ((b - 1) / (1 - a)) = (1 - b) / (1 - a) by ring]
    exact div_pos (sub_pos.mpr hb) (sub_pos.mpr ha)

/-- Conjugating `bilayerBlockMatrix W₁₁ W₁₂ W₂₂` by `bilayerSignDiag L₁ L₂` negates off-diagonal
interlayer blocks while preserving intralayer diagonal blocks. -/
theorem bilayerSignDiag_conj_bilayerBlockMatrix {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ)
    (W₂₂ : Matrix L₂ L₂ ℝ) :
    bilayerSignDiag L₁ L₂ * bilayerBlockMatrix W₁₁ W₁₂ W₂₂ * bilayerSignDiag L₁ L₂ =
      Matrix.fromBlocks W₁₁ (-W₁₂) (-W₁₂ᵀ) W₂₂ := by
  ext (x | y) (x' | y') <;> simp [bilayerSignDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma bilayerSignDiag_kronecker_diag_conj_auxiliaryJacobian {L₁ L₂ Chan : Type*}
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype Chan] [DecidableEq Chan]
    (W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ) (DT : (Chan → ℝ) → Matrix Chan Chan ℝ)
    {s : Chan → ℝ} (hs_sq : ∀ i, s i * s i = 1) (z : (L₁ ⊕ L₂) × Chan → ℝ) :
    (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) * auxiliaryJacobian W DT z *
      (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) =
      -1 + interwovenMatrix (fun k ↦ bilayerSignDiag L₁ L₂ * W k * bilayerSignDiag L₁ L₂) *
        cellBlockDiag fun u ↦ Matrix.diagonal s * DT (fun j ↦ z (u, j)) * Matrix.diagonal s := by
  let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
  have hDD : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2; ext i; exact hs_sq i
  have hRR : R * R = 1 := by
    dsimp [R]; rw [← Matrix.mul_kronecker_mul, bilayerSignDiag_mul_self, hDD,
      Matrix.one_kronecker_one]
  have hR_diag : R = Matrix.diagonal fun p : (L₁ ⊕ L₂) × Chan ↦
      Sum.casesOn p.1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) * s p.2 := by
    ext ⟨u, i⟩ ⟨v, j⟩; by_cases huv : u = v <;> by_cases hij : i = j <;>
      simp [R, Matrix.kroneckerMap_apply, bilayerSignDiag_def, Prod.ext_iff, huv, hij]
  have hexp : R * auxiliaryJacobian W DT z * R =
      -(R * R) + R * (interwovenMatrix W * cellBlockDiag fun u ↦ DT (fun j ↦ z (u, j))) * R := by
    simp [auxiliaryJacobian_def, Matrix.mul_add, Matrix.add_mul]
  change R * auxiliaryJacobian W DT z * R = _
  rw [hexp, hRR]; congr 1; ext ⟨u, i⟩ ⟨v, j⟩
  simp only [hR_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    interwovenMatrix_mul_cellBlockDiag_apply, bilayerSignDiag_def]
  ring

/-- Conjugation of `auxiliaryJacobian W DT z` by `bilayerSignDiag L₁ L₂ ⊗ₖ 1`. -/
theorem bilayerSignDiag_conj_auxiliaryJacobian {L₁ L₂ Chan : Type*} [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] [Fintype Chan] [DecidableEq Chan]
    (W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ) (DT : (Chan → ℝ) → Matrix Chan Chan ℝ)
    (z : (L₁ ⊕ L₂) × Chan → ℝ) :
    (bilayerSignDiag L₁ L₂ ⊗ₖ (1 : Matrix Chan Chan ℝ)) * auxiliaryJacobian W DT z *
      (bilayerSignDiag L₁ L₂ ⊗ₖ (1 : Matrix Chan Chan ℝ)) =
      -1 + interwovenMatrix (fun k ↦ bilayerSignDiag L₁ L₂ * W k * bilayerSignDiag L₁ L₂) *
        cellBlockDiag fun u ↦ DT (fun j ↦ z (u, j)) := by
  simpa [Matrix.diagonal_one] using
    bilayerSignDiag_kronecker_diag_conj_auxiliaryJacobian W DT (fun _ : Chan ↦ mul_one (1 : ℝ)) z

/-- Off-diagonal row-sum decomposition of the `bilayerSignDiag ⊗ₖ 1`-transformed large-scale
auxiliary Jacobian across both cell layers. -/
theorem offDiag_rowSum_bilayerSignDiag_conj_auxiliaryJacobian {L₁ L₂ Chan : Type*} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype Chan] [DecidableEq Chan]
    (W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ) (DT : (Chan → ℝ) → Matrix Chan Chan ℝ)
    (z : (L₁ ⊕ L₂) × Chan → ℝ) (i : Chan) :
    let J := (bilayerSignDiag L₁ L₂ ⊗ₖ (1 : Matrix Chan Chan ℝ)) * auxiliaryJacobian W DT z *
      (bilayerSignDiag L₁ L₂ ⊗ₖ (1 : Matrix Chan Chan ℝ))
    (∀ x : L₁, ∑ q ∈ Finset.univ.erase (Sum.inl x, i), J (Sum.inl x, i) q =
      (∑ x' : L₁, W i (Sum.inl x) (Sum.inl x') * ∑ j : Chan, DT (fun c ↦ z (Sum.inl x', c)) i j) -
        W i (Sum.inl x) (Sum.inl x) * DT (fun c ↦ z (Sum.inl x, c)) i i -
        ∑ y' : L₂, W i (Sum.inl x) (Sum.inr y') *
          ∑ j : Chan, DT (fun c ↦ z (Sum.inr y', c)) i j) ∧
    (∀ y : L₂, ∑ q ∈ Finset.univ.erase (Sum.inr y, i), J (Sum.inr y, i) q =
      -(∑ x' : L₁, W i (Sum.inr y) (Sum.inl x') *
          ∑ j : Chan, DT (fun c ↦ z (Sum.inl x', c)) i j) +
        (∑ y' : L₂, W i (Sum.inr y) (Sum.inr y') *
          ∑ j : Chan, DT (fun c ↦ z (Sum.inr y', c)) i j) -
        W i (Sum.inr y) (Sum.inr y) * DT (fun c ↦ z (Sum.inr y, c)) i i) := by
  intro J
  let M := interwovenMatrix (fun k ↦ bilayerSignDiag L₁ L₂ * W k * bilayerSignDiag L₁ L₂) *
    cellBlockDiag fun u ↦ DT (fun j ↦ z (u, j))
  have hJ : J = -1 + M := bilayerSignDiag_conj_auxiliaryJacobian W DT z
  have hrow (u : L₁ ⊕ L₂) : ∑ q ∈ Finset.univ.erase (u, i), J (u, i) q =
      (∑ v : L₁ ⊕ L₂, ∑ j : Chan, M (u, i) (v, j)) - M (u, i) (u, i) := by
    have herase : ∑ q ∈ Finset.univ.erase (u, i), J (u, i) q =
        ∑ q ∈ Finset.univ.erase (u, i), M (u, i) q :=
      Finset.sum_congr rfl fun q hq ↦ by simp [hJ, (Finset.ne_of_mem_erase hq).symm]
    rw [herase, ← Finset.sum_product, Finset.univ_product_univ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (u, i))]; ring
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hrow (Sum.inl x), Fintype.sum_sum_type]
    simp only [M, interwovenMatrix_mul_cellBlockDiag_apply, bilayerSignDiag_def,
      Matrix.diagonal_mul, Matrix.mul_diagonal, one_mul, mul_one, mul_neg, neg_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  · rw [hrow (Sum.inr y), Fintype.sum_sum_type]
    simp only [M, interwovenMatrix_mul_cellBlockDiag_apply, bilayerSignDiag_def,
      Matrix.diagonal_mul, Matrix.mul_diagonal, one_mul, mul_one, mul_neg, neg_mul, neg_neg,
      Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Pure-interlayer bilayer matrix predicate: all same-layer entries vanish. -/
def IsPureInterlayer {L₁ L₂ : Type*} (W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ) : Prop :=
  (∀ x₁ x₂ : L₁, W (Sum.inl x₁) (Sum.inl x₂) = 0) ∧
    (∀ y₁ y₂ : L₂, W (Sum.inr y₁) (Sum.inr y₂) = 0)

theorem isPureInterlayer_def {L₁ L₂ : Type*} (W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ) :
    IsPureInterlayer W ↔ (∀ x₁ x₂ : L₁, W (Sum.inl x₁) (Sum.inl x₂) = 0) ∧
      (∀ y₁ y₂ : L₂, W (Sum.inr y₁) (Sum.inr y₂) = 0) := by rfl

@[simp] theorem isPureInterlayer_iff {L₁ L₂ : Type*} {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} :
    IsPureInterlayer W ↔ (∀ x₁ x₂ : L₁, W (Sum.inl x₁) (Sum.inl x₂) = 0) ∧
      (∀ y₁ y₂ : L₂, W (Sum.inr y₁) (Sum.inr y₂) = 0) := by rfl

theorem isPureInterlayer_bilayerBlockMatrix_zero {L₁ L₂ : Type*} (W₁₂ : Matrix L₁ L₂ ℝ) :
    IsPureInterlayer (bilayerBlockMatrix 0 W₁₂ 0) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma isEquitablePartition_of_isPureInterlayer_rowStochastic {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hPure : IsPureInterlayer W) (hStoch : W ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂)) :
    Matrix.IsEquitablePartition bilayerPartition (reducedBilayerMatrix 0 0) W := by
  obtain ⟨h₁, h₂⟩ := isPureInterlayer_iff.mp hPure
  have hrow := (Matrix.mem_rowStochastic.mp hStoch).2
  rw [isEquitablePartition_bilayerPartition_iff]; refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx := congr_fun hrow (Sum.inl x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.one_apply, mul_one, h₁,
      Finset.sum_const_zero, zero_add] at hx
    simp [h₁, hx]
  · have hy := congr_fun hrow (Sum.inr y)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.one_apply, mul_one, h₂,
      Finset.sum_const_zero, add_zero] at hy
    simp [h₂, hy]

private lemma transformedLargeAuxiliaryJacobian_pureInterlayer_eq {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {r : ℕ}
    {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} (hPure : ∀ k, IsPureInterlayer (W k))
    (DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ) {s : Fin r → ℝ} (hs_sq : ∀ i, s i * s i = 1)
    (z : (L₁ ⊕ L₂) × Fin r → ℝ) :
    (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) * auxiliaryJacobian W DT z *
      (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) =
      -1 + interwovenMatrix W * cellBlockDiag fun u ↦
        -(Matrix.diagonal s * DT (fun j ↦ z (u, j)) * Matrix.diagonal s) := by
  rw [bilayerSignDiag_kronecker_diag_conj_auxiliaryJacobian W DT hs_sq z]; congr 1
  ext ⟨u, i⟩ ⟨v, j⟩; obtain ⟨h₁, h₂⟩ := isPureInterlayer_iff.mp (hPure i)
  simp only [interwovenMatrix_mul_cellBlockDiag_apply, bilayerSignDiag_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.neg_apply]
  cases u <;> cases v <;> simp [h₁, h₂]

private lemma exists_sign_conj_pureInterlayer_metzler {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {r : ℕ}
    {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} (hPure : ∀ k, IsPureInterlayer (W k))
    {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ} (hcomp : IsCompetitiveTransfer DT Set.univ) :
    ∃ s : Fin r → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, s i * s i = 1) ∧
      let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
      R * R = 1 ∧
      ((∀ k, (W k).IsEntrywiseNonneg) →
        ∀ z, (R * auxiliaryJacobian W DT z * R).IsMetzler) ∧
      ((∀ k, (W k).IsIrreducible) → (∀ u i, DT u i i ≠ 0) →
        ∀ z, (R * auxiliaryJacobian W DT z * R).IsIrreducibleMetzler) := by
  obtain ⟨s, hs_or, hs_sq, hDS2⟩ : ∃ s : Fin r → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i, s i * s i = 1) ∧
        ∀ u, HasSignPatternS2 (Matrix.diagonal s * DT u * Matrix.diagonal s) :=
    by rcases isCompetitiveTransfer_iff.mp hcomp with hS1 | hS2
       · have hsq (i : Fin r) : ((-1 : ℝ) ^ (i.val + 1)) * ((-1 : ℝ) ^ (i.val + 1)) = 1 := by
           rw [← pow_add, show i.val + 1 + (i.val + 1) = 2 * (i.val + 1) by omega, pow_mul]
           norm_num
         exact ⟨fun i ↦ (-1 : ℝ) ^ (i.val + 1), fun i ↦ mul_self_eq_one_iff.mp (hsq i), hsq,
           fun u ↦ by rw [← altSignDiag_def, hasSignPatternS2_altSignDiag_conj_iff]
                      exact hS1 u trivial⟩
       · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ mul_one 1,
           fun u ↦ by simpa [Matrix.diagonal_one] using hS2 u trivial⟩
  have hDD : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2; ext i; exact hs_sq i
  have hRR : (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) *
      (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) = 1 := by
    rw [← Matrix.mul_kronecker_mul, bilayerSignDiag_mul_self, hDD, Matrix.one_kronecker_one]
  refine ⟨s, hs_or, hs_sq, hRR, fun hnn z p q hpq ↦ ?_, fun hIrr hdiag z ↦ ?_⟩
  · rw [transformedLargeAuxiliaryJacobian_pureInterlayer_eq hPure DT hs_sq z, Matrix.add_apply,
      Matrix.neg_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h),
      neg_zero, zero_add, interwovenMatrix_mul_cellBlockDiag_apply, Matrix.neg_apply]
    exact mul_nonneg (hnn p.2 p.1 q.1)
      (neg_nonneg.mpr ((hasSignPatternS2_iff.mp (hDS2 _)).1 p.2 q.2))
  · rw [Matrix.isIrreducibleMetzler_iff_exists_add_smul_one_isIrreducible]
    refine ⟨1, zero_le_one, ?_⟩
    have hsh : (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) * auxiliaryJacobian W DT z *
          (bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s) + (1 : ℝ) • 1 =
        interwovenMatrix W * cellBlockDiag fun u ↦
          -(Matrix.diagonal s * DT (fun j ↦ z (u, j)) * Matrix.diagonal s) := by
      rw [transformedLargeAuxiliaryJacobian_pureInterlayer_eq hPure DT hs_sq z, one_smul]
      ext p q; simp
    rw [hsh]; refine isIrreducible_interwovenMatrix_mul_cellBlockDiag hIrr
      (fun u ↦ (hasSignPatternS2_iff.mp (hDS2 _)).2) (Or.inr fun u i ↦ ?_)
    have hle := (hasSignPatternS2_iff.mp (hDS2 (fun j ↦ z (u, j)))).1 i i
    have hne : (Matrix.diagonal s * DT (fun j ↦ z (u, j)) * Matrix.diagonal s) i i ≠ 0 := by
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [show s i * DT (fun j ↦ z (u, j)) i i * s i =
        (s i * s i) * DT (fun j ↦ z (u, j)) i i by ring, hs_sq i, one_mul]
      exact hdiag _ i
    rw [Matrix.neg_apply]; exact neg_pos.mpr (lt_of_le_of_ne hle hne)

/-- For pure-interlayer entrywise nonnegative connectivity matrices `W` and competitive transfer
`DT`, some involutive sign matrix `R = bilayerSignDiag L₁ L₂ ⊗ₖ diagonal s` renders
`R * auxiliaryJacobian W DT z * R` Metzler at every state `z`. -/
theorem isMetzler_transformedLargeAuxiliaryJacobian_pureInterlayer {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {r : ℕ}
    {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} (hPure : ∀ k, IsPureInterlayer (W k))
    (hnn : ∀ k, (W k).IsEntrywiseNonneg) {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    (hcomp : IsCompetitiveTransfer DT Set.univ) :
    ∃ s : Fin r → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
      R * R = 1 ∧ ∀ z : (L₁ ⊕ L₂) × Fin r → ℝ, (R * auxiliaryJacobian W DT z * R).IsMetzler := by
  obtain ⟨s, hs_or, _, hRR, hMetz, _⟩ := exists_sign_conj_pureInterlayer_metzler hPure hcomp
  exact ⟨s, hs_or, hRR, hMetz hnn⟩

/-- When every pure-interlayer matrix `W k` is irreducible and `DT` has nonzero diagonal entries,
the transformed large-scale auxiliary Jacobian satisfies `Matrix.IsIrreducibleMetzler`
everywhere. -/
theorem isIrreducibleMetzler_transformedLargeAuxiliaryJacobian_pureInterlayer {L₁ L₂ : Type*}
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {r : ℕ}
    {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} (hPure : ∀ k, IsPureInterlayer (W k))
    (hIrr : ∀ k, (W k).IsIrreducible) {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    (hcomp : IsCompetitiveTransfer DT Set.univ) (hdiag : ∀ u i, DT u i i ≠ 0) :
    ∃ s : Fin r → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
      R * R = 1 ∧
        ∀ z : (L₁ ⊕ L₂) × Fin r → ℝ, (R * auxiliaryJacobian W DT z * R).IsIrreducibleMetzler := by
  obtain ⟨s, hs_or, _, hRR, _, hIrrM⟩ := exists_sign_conj_pureInterlayer_metzler hPure hcomp
  exact ⟨s, hs_or, hRR, hIrrM hIrr hdiag⟩

/-- Forward-time order preservation and strong monotonicity on `(0, ∞)` for arbitrary full-space
solutions of `auxiliaryVectorField W T` in the pure-interlayer regime. -/
theorem monotone_flow_largeAuxiliary_pureInterlayer {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] {r : ℕ} {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hPure : ∀ k, IsPureInterlayer (W k)) (hnn : ∀ k, (W k).IsEntrywiseNonneg)
    {T : (Fin r → ℝ) → Fin r → ℝ} {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    (hDT : ∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (Matrix.toLin' (DT u))) u)
    (hDT_cont : Continuous DT) (hcomp : IsCompetitiveTransfer DT Set.univ) :
    ∃ s : Fin r → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
      R * R = 1 ∧
      (∀ z₁ z₂ : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ),
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z₁ (auxiliaryVectorField W T (z₁ t)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z₂ (auxiliaryVectorField W T (z₂ t)) (Ici 0) t) →
        R *ᵥ z₁ 0 ≤ R *ᵥ z₂ 0 → ∀ t ∈ Ici (0 : ℝ), R *ᵥ z₁ t ≤ R *ᵥ z₂ t) ∧
      ((∀ k, (W k).IsIrreducible) → (∀ u i, DT u i i ≠ 0) →
        ∀ z₁ z₂ : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ),
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z₁ (auxiliaryVectorField W T (z₁ t)) (Ici 0) t) →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z₂ (auxiliaryVectorField W T (z₂ t)) (Ici 0) t) →
          R *ᵥ z₁ 0 ≤ R *ᵥ z₂ 0 → z₁ 0 ≠ z₂ 0 →
          ∀ t > (0 : ℝ), ∀ p, (R *ᵥ z₁ t) p < (R *ᵥ z₂ t) p) := by
  obtain ⟨s, hs_or, hs_sq, hRR, hMetz, hIrrM⟩ :=
    exists_sign_conj_pureInterlayer_metzler hPure hcomp
  let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
  change R * R = 1 at hRR
  have hR_inv : ∀ x, R *ᵥ (R *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  let LS : ((L₁ ⊕ L₂) × Fin r → ℝ) →L[ℝ] ((L₁ ⊕ L₂) × Fin r → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' R)
  let g := fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w)
  let J := fun w ↦ R * auxiliaryJacobian W DT (R *ᵥ w) * R
  have hg : ∀ w ∈ (univ : Set ((L₁ ⊕ L₂) × Fin r → ℝ)),
      HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J w))) univ w :=
    fun w _ ↦ ((LS.hasFDerivAt.comp w ((hasFDerivAt_auxiliaryVectorField W fun _ ↦ hDT _).comp w
      LS.hasFDerivAt)).congr_fderiv
        (by ext u p; simp [LS, J, Matrix.toLin'_apply, Matrix.mulVec_mulVec])).hasFDerivWithinAt
  have hJ_cont : Continuous J := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    have hfun : (fun w ↦ J w p q) = fun w ↦ -(if p = q then (1 : ℝ) else 0) +
        W p.2 p.1 q.1 * (-(s p.2 * DT (fun j ↦ (LS w) (q.1, j)) p.2 q.2 * s q.2)) := by
      ext w
      have hJeq := congr_fun (congr_fun
        (transformedLargeAuxiliaryJacobian_pureInterlayer_eq hPure DT hs_sq (R *ᵥ w)) p) q
      have hLS : R *ᵥ w = LS w := rfl
      change (R * auxiliaryJacobian W DT (R *ᵥ w) * R) p q = _
      dsimp only [R] at hJeq ⊢
      rw [hJeq, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
        interwovenMatrix_mul_cellBlockDiag_apply, Matrix.neg_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, ← hLS]
    rw [hfun]
    have hdt : Continuous fun w ↦ DT (fun j ↦ (LS w) (q.1, j)) p.2 q.2 :=
      (continuous_apply q.2).comp ((continuous_apply p.2).comp
        (hDT_cont.comp (continuous_pi fun j ↦ (continuous_apply (q.1, j)).comp LS.continuous)))
    exact continuous_const.add (continuous_const.mul ((continuous_const.mul hdt).mul
      continuous_const).neg)
  have hsol {z : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ)}
      (hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (auxiliaryVectorField W T (z t)) (Ici 0) t) :
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ R *ᵥ z s) (g (R *ᵥ z t)) (Ici 0) t :=
    fun t ht ↦ (LS.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).congr_deriv
      (by simp [LS, Matrix.toLin'_apply, g, hR_inv])
  exact ⟨s, hs_or, hRR, fun z₁ z₂ hz₁ hz₂ h0 ↦
    monotone_flow_Ici_of_jacobian_isMetzler convex_univ hg (fun w _ ↦ hMetz hnn (R *ᵥ w))
      hJ_cont.continuousOn (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (hsol hz₁) (hsol hz₂) h0,
    fun hIrr hdiag z₁ z₂ hz₁ hz₂ h0 hne ↦
      strict_monotone_flow_Ioi_of_jacobian_isIrreducibleMetzler convex_univ hg
        (fun w _ ↦ hIrrM hIrr hdiag (R *ᵥ w)) hJ_cont.continuousOn (fun _ _ ↦ trivial)
        (fun _ _ ↦ trivial) (hsol hz₁) (hsol hz₂) h0 fun hEq ↦ hne (by
          have h := congrArg (R *ᵥ ·) hEq; rwa [hR_inv, hR_inv] at h)⟩

/-- Layer-wise laminar state lifting `fun (u, j) ↦ z̄ (bilayerPartition u, j)`. -/
def bilayerLiftState {L₁ L₂ α : Type*} (z : Fin 2 × α → ℝ) : (L₁ ⊕ L₂) × α → ℝ :=
  fun p ↦ z (bilayerPartition p.1, p.2)

theorem bilayerLiftState_def {L₁ L₂ α : Type*} (z : Fin 2 × α → ℝ) :
    bilayerLiftState (L₁ := L₁) (L₂ := L₂) z = fun p ↦ z (bilayerPartition p.1, p.2) := by rfl

@[simp] theorem bilayerLiftState_apply {L₁ L₂ α : Type*} (z : Fin 2 × α → ℝ) (p : (L₁ ⊕ L₂) × α) :
    bilayerLiftState (L₁ := L₁) (L₂ := L₂) z p = z (bilayerPartition p.1, p.2) := by rfl

@[simp] theorem bilayerLiftState_homogeneousVec {L₁ L₂ α : Type*} (u : α → ℝ) :
    bilayerLiftState (L₁ := L₁) (L₂ := L₂) (homogeneousVec (Fin 2) u) =
      homogeneousVec (L₁ ⊕ L₂) u := by ext ⟨v, j⟩; simp

/-- Under a simultaneously equitable `bilayerPartition`, `auxiliaryMap` commutes with
`bilayerLiftState`. -/
theorem auxiliaryMap_bilayerLiftState {L₁ L₂ Chan : Type*} [Fintype L₁] [Fintype L₂]
    [Fintype Chan] [DecidableEq Chan] {M : Chan → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition (M k) (W k))
    (T : (Chan → ℝ) → Chan → ℝ) (z : Fin 2 × Chan → ℝ) :
    auxiliaryMap W T (bilayerLiftState z) = bilayerLiftState (auxiliaryMap M T z) := by
  ext ⟨u, j⟩
  simpa [auxiliaryMap_apply, Matrix.mulVec, dotProduct] using
    congr_fun ((hEq j).mulVec_comp (fun c ↦ T (fun l ↦ z (c, l)) j)) u

/-- Under a simultaneously equitable `bilayerPartition`, `auxiliaryVectorField` commutes with
`bilayerLiftState`, making the laminar subspace flow-invariant. -/
theorem auxiliaryVectorField_bilayerLiftState {L₁ L₂ Chan : Type*} [Fintype L₁] [Fintype L₂]
    [Fintype Chan] [DecidableEq Chan] {M : Chan → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition (M k) (W k))
    (T : (Chan → ℝ) → Chan → ℝ) (z : Fin 2 × Chan → ℝ) :
    auxiliaryVectorField W T (bilayerLiftState z) =
      bilayerLiftState (auxiliaryVectorField M T z) := by
  ext ⟨u, j⟩; simp only [auxiliaryVectorField_apply, bilayerLiftState_apply]
  rw [auxiliaryMap_bilayerLiftState hEq T z]; rfl

/-- Under a simultaneously equitable `bilayerPartition`, `IOSystem.vectorField` commutes with
`bilayerLiftState`. -/
theorem IOSystem.vectorField_bilayerLiftState {L₁ L₂ State Chan : Type*} [Fintype L₁] [Fintype L₂]
    [Fintype Chan] [DecidableEq Chan] (sys : IOSystem State Chan)
    {M : Chan → Matrix (Fin 2) (Fin 2) ℝ} {W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition (M k) (W k))
    (x : Fin 2 × State → ℝ) :
    sys.vectorField W (bilayerLiftState x) = bilayerLiftState (sys.vectorField M x) :=
  sys.vectorField_lift_bilayerPartition hEq x

private lemma contDiff_auxiliaryVectorField {Cell Chan : Type*} [Fintype Cell]
    [Fintype Chan] [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ)
    {T : (Chan → ℝ) → Chan → ℝ} (hT_c1 : ContDiff ℝ 1 T) :
    ContDiff ℝ 1 (auxiliaryVectorField W T) := by
  classical
  have hst : ContDiff ℝ 1 (stackedTransfer Cell T) := by
    rw [funext (stackedTransfer_def Cell T)]
    exact contDiff_pi.mpr fun ⟨c, j⟩ ↦
      (contDiff_apply ℝ _ j).comp (hT_c1.comp (contDiff_pi.mpr fun l ↦ contDiff_apply ℝ _ (c, l)))
  let LP : (Cell × Chan → ℝ) →L[ℝ] (Cell × Chan → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (interwovenMatrix W))
  have hvf_eq : auxiliaryVectorField W T = fun z ↦ -z + LP (stackedTransfer Cell T z) := by
    ext z p; simp [auxiliaryMap_def, LP, Matrix.toLin'_apply]
  rw [hvf_eq]; exact contDiff_id.neg.add (LP.contDiff.comp hst)

private lemma involutive_monotone_branch_large {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F G : (ι → ℝ) → (ι → ℝ)} (hFG : ∀ z, F z = -z + G z) (hF_c1 : ContDiff ℝ 1 F)
    {JF : (ι → ℝ) → Matrix ι ι ℝ}
    (hJF : ∀ z, HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' (JF z))) z)
    {zStar : ι → ℝ} (hFz : F zStar = 0) {M : ℝ} (hG_bdd : ∀ z p, |G z p| ≤ M)
    (hzStar_bdd : ∀ p, |zStar p| ≤ M) {S : Matrix ι ι ℝ} (hSS : S * S = 1)
    (hS_abs : ∀ x p, |(S *ᵥ x) p| = |x p|)
    (hJS : ∀ w, (S * JF (S *ᵥ w) * S).IsIrreducibleMetzler) {ρ : ℝ} {v : ι → ℝ}
    (hρ_pos : 0 < ρ) (hv_pos : ∀ p, 0 < v p) (hSv : (S * JF zStar * S) *ᵥ v = ρ • v) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁,
      ∃ (z : ℝ → (ι → ℝ)) (zInf : ι → ℝ),
        z 0 = zStar + ε • (S *ᵥ v) ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivAt z (F (z t)) t) ∧
        (∀ δ : ℝ → (ι → ℝ), δ 0 = zStar + ε • (S *ᵥ v) →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (F (δ t)) (Ici 0) t) → EqOn δ z (Ici 0)) ∧
        (∀ p, StrictMonoOn (fun t ↦ (S *ᵥ z t) p) (Ici 0)) ∧
        Tendsto z atTop (𝓝 zInf) ∧ F zInf = 0 ∧ ∀ p, (S *ᵥ zStar) p < (S *ᵥ zInf) p := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have hS_inv : ∀ x, S *ᵥ (S *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
  let LS : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' S)
  let g : (ι → ℝ) → (ι → ℝ) := fun w ↦ S *ᵥ F (S *ᵥ w)
  have hg_c1 : ContDiff ℝ 1 g := LS.contDiff.comp (hF_c1.comp LS.contDiff)
  have hg_fd : ∀ w, HasFDerivAt g
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (S * JF (S *ᵥ w) * S))) w := fun w ↦
    (LS.hasFDerivAt.comp w ((hJF (S *ᵥ w)).comp w LS.hasFDerivAt)).congr_fderiv
      (by ext u p; simp [LS, Matrix.toLin'_apply, Matrix.mulVec_mulVec])
  let wStar := S *ᵥ zStar
  have hgwStar : g wStar = 0 := by simp [g, wStar, hS_inv, hFz]
  have hslope_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ p : ι, 0 < t⁻¹ * g (wStar + t • v) p := by
    rw [Filter.eventually_all]; intro p
    have hdline : HasDerivAt (fun t : ℝ ↦ wStar + t • v) v 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add wStar).congr_deriv (one_smul ℝ v)
    have hg_at0 : HasFDerivAt g
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (S * JF zStar * S)))
        (wStar + (0 : ℝ) • v) := by simpa [wStar, hS_inv] using hg_fd wStar
    let projP : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj p
    have hcomp1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg_at0 hdline
    have hcomp2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) projP.hasFDerivAt hcomp1
    have hdg : HasDerivAt (fun t : ℝ ↦ g (wStar + t • v) p) (ρ * v p) 0 :=
      hcomp2.congr_deriv (by
        simp only [projP, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, hSv, Pi.smul_apply, smul_eq_mul])
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp hdg).eventually
      (Ioi_mem_nhds (mul_pos hρ_pos (hv_pos p)))] with t ht
    simpa [hgwStar, smul_eq_mul] using ht
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope_ev)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hzStar_bdd p₀)
  let B : ℝ := 2 * M + 1
  have hgb : g (wStar + B • (1 : ι → ℝ)) ≤ 0 := fun p ↦ by
    have hexp : g (wStar + B • 1) p =
        -(wStar + B • (1 : ι → ℝ)) p + (S *ᵥ G (S *ᵥ (wStar + B • 1))) p := by
      dsimp [g]; rw [hFG, Matrix.mulVec_add, Matrix.mulVec_neg, hS_inv]; rfl
    rw [hexp]
    have h1 : -M ≤ wStar p := (abs_le.mp (by rw [hS_abs]; exact hzStar_bdd p)).1
    have h2 : (S *ᵥ G (S *ᵥ (wStar + B • 1))) p ≤ M :=
      (le_abs_self _).trans (by rw [hS_abs]; exact hG_bdd _ p)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply]
    dsimp [B]; linarith
  refine ⟨min δ₁ (B / (1 + ‖v‖)),
    lt_min hδ₁_pos (div_pos (by dsimp [B]; linarith) (by positivity)), fun ε hε ↦ ?_⟩
  have hεv_le : ∀ p, ε * v p ≤ B := fun p ↦ by
    have hmul := (lt_div_iff₀ (show (0 : ℝ) < 1 + ‖v‖ by positivity)).mp
      (hε.2.trans_le (min_le_right _ _))
    have hvp : v p ≤ ‖v‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm v p)
    nlinarith [norm_nonneg v, hε.1, mul_le_mul_of_nonneg_left hvp hε.1.le]
  have hg₀ : ∀ p, 0 < g (wStar + ε • v) p := fun p ↦
    pos_of_mul_pos_right
      (hδ₁ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε.1]
               exact hε.2.trans_le (min_le_left _ _))
        (Set.mem_compl_singleton_iff.mpr hε.1.ne') p) (inv_nonneg.mpr hε.1.le)
  have hw₀_mem : wStar + ε • v ∈ Icc wStar (wStar + B • (1 : ι → ℝ)) :=
    ⟨fun p ↦ by simp [mul_nonneg hε.1.le (hv_pos p).le], fun p ↦ by simp [hεv_le p]⟩
  obtain ⟨w, hw0, hw_sol, huniq, hsm, wInf, _, htend, hgwInf, hlt_inf⟩ :=
    ODE.existsUnique_globalForward_strict_tendsto_of_isIrreducibleMetzler isOpen_univ convex_univ
      hg_c1.contDiffOn (fun u _ ↦ hg_fd u) (fun u _ ↦ hJS u) (subset_univ _)
      (by rw [hgwStar]) hgb hw₀_mem (fun p ↦ (hg₀ p).le) (fun h0 ↦ (hg₀ p₀).ne' (congr_fun h0 p₀))
  refine ⟨fun t ↦ S *ᵥ w t, S *ᵥ wInf,
    by dsimp only; rw [hw0, Matrix.mulVec_add, Matrix.mulVec_smul, hS_inv],
    fun t ht ↦ (LS.hasFDerivAt.comp_hasDerivAt t (hw_sol t ht).2).congr_deriv
      (by simp [LS, Matrix.toLin'_apply, g, hS_inv]),
    fun δ hδ0 hδ t ht ↦ ?_, fun p ↦ by simpa [hS_inv] using hsm p,
    (LS.continuous.tendsto wInf).comp htend, by simpa [g, hS_inv] using congrArg (S *ᵥ ·) hgwInf,
    fun p ↦ ?_⟩
  · have hSδ0 : S *ᵥ δ 0 = wStar + ε • v := by
      rw [hδ0, Matrix.mulVec_add, Matrix.mulVec_smul, hS_inv]
    simpa [hS_inv] using congrArg (S *ᵥ ·) (huniq (fun s ↦ S *ᵥ δ s) hSδ0 (fun s hs ↦ ⟨trivial,
      (LS.hasFDerivAt.comp_hasDerivWithinAt s (hδ s hs)).congr_deriv
        (by simp [LS, Matrix.toLin'_apply, g, hS_inv])⟩) ht)
  · rw [hS_inv]; have hw0p : w 0 p = wStar p + ε * v p := by simp [hw0]
    exact (lt_add_of_pos_right (wStar p) (mul_pos hε.1 (hv_pos p))).trans
      (hw0p ▸ hlt_inf 0 le_rfl p)

private lemma interwovenMatrix_mul_one_kronecker_mulVec {Cell Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan] (Wc : Chan → Matrix Cell Cell ℝ)
    (K : Matrix Chan Chan ℝ) (z : Cell × Chan → ℝ) (x : Cell) (i : Chan) :
    ((interwovenMatrix Wc * ((1 : Matrix Cell Cell ℝ) ⊗ₖ K)) *ᵥ z) (x, i) =
      ∑ y : Cell, Wc i x y * (K *ᵥ fun j ↦ z (y, j)) i := by
  rw [← cellBlockDiag_const, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp_rw [interwovenMatrix_mul_cellBlockDiag_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      mul_assoc]

private lemma exists_pos_root_charpoly_largeAuxiliaryJacobian_pureInterlayer {L₁ L₂ : Type*}
    [Fintype L₁] [DecidableEq L₁] [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty L₂]
    {r : ℕ} {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} (hPure : ∀ k, IsPureInterlayer (W k))
    (hStoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂))
    {K : Matrix (Fin r) (Fin r) ℝ} (hdet : (1 - (-1 : ℝ) • K).det < 0) :
    ∃ μ > 0, (-1 + interwovenMatrix W *
      ((1 : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ) ⊗ₖ K)).charpoly.IsRoot μ := by
  have hlam : laminarDiag (0 : Fin r → ℝ) 0 * K = (-1 : ℝ) • K := by
    ext i j; simp [laminarDiag_def, laminarEigenvalue_def]
  obtain ⟨μ, hμ_pos, hμ_root⟩ := exists_pos_root_charpoly_reducedAuxiliaryJacobian
    (a := (0 : Fin r → ℝ)) (b := 0) (K := K) (by rwa [hlam])
  obtain ⟨w, hw0, hMw⟩ := (isRoot_charpoly_iff_exists_mulVec _ μ).mp hμ_root
  obtain ⟨c₀, j₀, hcj⟩ : ∃ c j, w (c, j) ≠ 0 := by
    by_contra! hall; exact hw0 (funext fun ⟨c, j⟩ ↦ hall c j)
  obtain ⟨v₀, hv₀⟩ := surjective_bilayerPartition (L₁ := L₁) (L₂ := L₂) c₀
  have hu0 : bilayerLiftState (L₁ := L₁) (L₂ := L₂) w ≠ 0 := fun h ↦
    hcj (by simpa [hv₀] using congr_fun h (v₀, j₀))
  refine ⟨μ, hμ_pos, (isRoot_charpoly_iff_exists_mulVec _ μ).mpr ⟨bilayerLiftState w, hu0, ?_⟩⟩
  ext ⟨v, i⟩
  have hEq := isEquitablePartition_of_isPureInterlayer_rowStochastic (hPure i) (hStoch i)
  have hinter := congr_fun (hEq.mulVec_comp (fun c ↦ (K *ᵥ fun j ↦ w (c, j)) i)) v
  have hMw_v := congr_fun hMw (bilayerPartition v, i)
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, reducedInterwovenMatrix_def,
    interwovenMatrix_mul_one_kronecker_mulVec, Pi.zero_apply] at hMw_v ⊢
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply,
    bilayerLiftState_apply] at hinter hMw_v ⊢
  linarith

/-- **Global full-space cooperative laminar convergence in pure-interlayer bilayers**:
for irreducible row-stochastic pure-interlayer bilayers `W k`, bounded `C¹` transfer `T`
(`T u₀ = u₀`) with competitive Jacobian `DT` having nonzero diagonals and
`(1 - (-1 : ℝ) • DT u₀).det < 0`, both perturbed initial states `z* ± ε • (R *ᵥ v)` admit unique
global forward solutions on `[0, ∞)` converging strictly monotonically in `R`-coordinates to
distinct contrasting equilibria `zInfPos`, `zInfNeg`. -/
theorem exists_global_laminar_convergence_pureInterlayer {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty L₂] {r : ℕ}
    {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} (hPure : ∀ k, IsPureInterlayer (W k))
    (hStoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂)) (hIrr : ∀ k, (W k).IsIrreducible)
    {T : (Fin r → ℝ) → Fin r → ℝ} {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    (hT_c1 : ContDiff ℝ 1 T)
    (hDT : ∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (Matrix.toLin' (DT u))) u)
    (hT_bdd : ∃ M ≥ 0, ∀ u, ‖T u‖ ≤ M) {u₀ : Fin r → ℝ} (hu₀ : T u₀ = u₀)
    (hcomp : IsCompetitiveTransfer DT Set.univ) (hdiag : ∀ u i, DT u i i ≠ 0)
    (hinstab : (1 - (-1 : ℝ) • DT u₀).det < 0) :
    let zStar : (L₁ ⊕ L₂) × Fin r → ℝ := homogeneousVec (L₁ ⊕ L₂) u₀
    ∃ (R : Matrix ((L₁ ⊕ L₂) × Fin r) ((L₁ ⊕ L₂) × Fin r) ℝ)
      (v : (L₁ ⊕ L₂) × Fin r → ℝ) (ε₀ : ℝ),
      R * R = 1 ∧ (∀ p, 0 < v p) ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        (∃ (zPos : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ)) (zInfPos : (L₁ ⊕ L₂) × Fin r → ℝ),
          zPos 0 = zStar + ε • (R *ᵥ v) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivAt zPos (auxiliaryVectorField W T (zPos t)) t) ∧
          (∀ δ : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ), δ 0 = zStar + ε • (R *ᵥ v) →
            (∀ t ∈ Ici (0 : ℝ),
              HasDerivWithinAt δ (auxiliaryVectorField W T (δ t)) (Ici 0) t) →
            EqOn δ zPos (Ici 0)) ∧
          (∀ p, StrictMonoOn (fun t ↦ (R *ᵥ zPos t) p) (Ici 0)) ∧
          Tendsto zPos atTop (𝓝 zInfPos) ∧ auxiliaryMap W T zInfPos = zInfPos ∧
          (∀ (u₁ : L₁) (u₂ : L₂) (j : Fin r),
            zInfPos (Sum.inl u₁, j) ≠ zInfPos (Sum.inr u₂, j)) ∧
        ∃ (zNeg : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ)) (zInfNeg : (L₁ ⊕ L₂) × Fin r → ℝ),
          zNeg 0 = zStar - ε • (R *ᵥ v) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivAt zNeg (auxiliaryVectorField W T (zNeg t)) t) ∧
          (∀ δ : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ), δ 0 = zStar - ε • (R *ᵥ v) →
            (∀ t ∈ Ici (0 : ℝ),
              HasDerivWithinAt δ (auxiliaryVectorField W T (δ t)) (Ici 0) t) →
            EqOn δ zNeg (Ici 0)) ∧
          (∀ p, StrictAntiOn (fun t ↦ (R *ᵥ zNeg t) p) (Ici 0)) ∧
          Tendsto zNeg atTop (𝓝 zInfNeg) ∧ auxiliaryMap W T zInfNeg = zInfNeg ∧
          (∀ (u₁ : L₁) (u₂ : L₂) (j : Fin r),
            zInfNeg (Sum.inl u₁, j) ≠ zInfNeg (Sum.inr u₂, j)) ∧
          zInfPos ≠ zInfNeg) := by
  intro zStar
  have hne_r : Nonempty (Fin r) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    rw [Matrix.det_isEmpty] at hinstab; linarith
  obtain ⟨s, hs_or, hRR, hJR_all⟩ :=
    isIrreducibleMetzler_transformedLargeAuxiliaryJacobian_pureInterlayer hPure hIrr hcomp hdiag
  let R := bilayerSignDiag L₁ L₂ ⊗ₖ Matrix.diagonal s
  change R * R = 1 at hRR
  have hR_apply : ∀ (x : (L₁ ⊕ L₂) × Fin r → ℝ) (u : L₁ ⊕ L₂) (j : Fin r),
      (R *ᵥ x) (u, j) = bilayerSignDiag L₁ L₂ u u * s j * x (u, j) := by
    intro x u j; rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (u, j)]
    · simp [R, Matrix.kroneckerMap_apply, mul_assoc]
    · rintro ⟨u', j'⟩ hne; by_cases hu : u = u'
      · subst hu
        simp [R, Matrix.kroneckerMap_apply, show j ≠ j' from fun h ↦ hne (Prod.ext rfl h.symm)]
      · simp [R, Matrix.kroneckerMap_apply, bilayerSignDiag_def, hu]
  have hR_abs : ∀ (x : (L₁ ⊕ L₂) × Fin r → ℝ) (p : (L₁ ⊕ L₂) × Fin r),
      |(R *ᵥ x) p| = |x p| := by
    rintro x ⟨u, j⟩
    have hu_abs : |bilayerSignDiag L₁ L₂ u u| = 1 := by cases u <;> simp
    have hsj_abs : |s j| = 1 := by rcases hs_or j with h | h <;> simp [h]
    rw [hR_apply, abs_mul, abs_mul, hu_abs, hsj_abs, one_mul, one_mul]
  let F := auxiliaryVectorField W T
  have hF_c1 : ContDiff ℝ 1 F := contDiff_auxiliaryVectorField W hT_c1
  have hFzStar : F zStar = 0 := by
    simp only [F, zStar, auxiliaryVectorField_def]
    rw [auxiliaryMap_homogeneousVec (fun k ↦ (Matrix.mem_rowStochastic.mp (hStoch k)).2), hu₀,
      neg_add_cancel]
  have hroot_JR : ∃ μ > 0, (R * auxiliaryJacobian W DT zStar * R).charpoly.IsRoot μ := by
    obtain ⟨μ, hμ_pos, hμ_root⟩ :=
      exists_pos_root_charpoly_largeAuxiliaryJacobian_pureInterlayer hPure hStoch hinstab
    refine ⟨μ, hμ_pos, ?_⟩
    rw [Matrix.charpoly_mul_comm (R * auxiliaryJacobian W DT zStar) R, ← Matrix.mul_assoc, hRR,
      Matrix.one_mul]
    simpa [zStar] using hμ_root
  obtain ⟨ρ, v, hρ_pos, hv_pos, hJv⟩ :=
    exists_pos_eigenvector_of_isIrreducibleMetzler (hJR_all zStar) hroot_JR
  obtain ⟨M, _, hM⟩ := hT_bdd
  have haux_bdd : ∀ (z : (L₁ ⊕ L₂) × Fin r → ℝ) (p : (L₁ ⊕ L₂) × Fin r),
      |auxiliaryMap W T z p| ≤ M := by
    rintro z ⟨u, j⟩; have hnn := (Matrix.mem_rowStochastic.mp (hStoch j)).1
    have hrow : ∑ k : L₁ ⊕ L₂, W j u k = 1 := by
      simpa [Matrix.mulVec, dotProduct] using
        congr_fun (Matrix.mem_rowStochastic.mp (hStoch j)).2 u
    rw [auxiliaryMap_apply]
    calc |∑ k : L₁ ⊕ L₂, W j u k * T (fun l ↦ z (k, l)) j|
        ≤ ∑ k : L₁ ⊕ L₂, |W j u k * T (fun l ↦ z (k, l)) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : L₁ ⊕ L₂, W j u k * |T (fun l ↦ z (k, l)) j| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hnn u k)]
      _ ≤ ∑ k : L₁ ⊕ L₂, W j u k * M := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (T _) j).trans (hM _)) (hnn u k)
      _ = M := by rw [← Finset.sum_mul, hrow, one_mul]
  have hzStar_bdd : ∀ p : (L₁ ⊕ L₂) × Fin r, |zStar p| ≤ M := fun ⟨_, j⟩ ↦ by
    dsimp [zStar]; rw [homogeneousVec_apply, ← hu₀, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (T u₀) j).trans (hM u₀)
  have hFG : ∀ z, F z = -z + auxiliaryMap W T z := fun z ↦ by
    dsimp [F]; rw [auxiliaryVectorField_def]
  have hJF : ∀ z, HasFDerivAt F
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (auxiliaryJacobian W DT z))) z :=
    fun z ↦ hasFDerivAt_auxiliaryVectorField W fun _ ↦ hDT _
  obtain ⟨ε₁, hε₁_pos, hBranchPos⟩ := involutive_monotone_branch_large hFG hF_c1 hJF hFzStar
    haux_bdd hzStar_bdd hRR hR_abs (fun w ↦ hJR_all (R *ᵥ w)) hρ_pos hv_pos hJv
  have hnegJR (u : (L₁ ⊕ L₂) × Fin r → ℝ) :
      ((-R) * auxiliaryJacobian W DT ((-R) *ᵥ u) * (-R)).IsIrreducibleMetzler := by
    have heq : (-R) * auxiliaryJacobian W DT ((-R) *ᵥ u) * (-R) =
        R * auxiliaryJacobian W DT (R *ᵥ (-u)) * R := by
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_neg]; simp
    rw [heq]; exact hJR_all _
  obtain ⟨ε₂, hε₂_pos, hBranchNeg⟩ := involutive_monotone_branch_large hFG hF_c1 hJF hFzStar
    haux_bdd hzStar_bdd (by rw [neg_mul_neg, hRR])
    (fun x p ↦ by rw [Matrix.neg_mulVec, Pi.neg_apply, abs_neg, hR_abs])
    hnegJR hρ_pos hv_pos (by simpa using hJv)
  refine ⟨R, v, min ε₁ ε₂, hRR, hv_pos, lt_min hε₁_pos hε₂_pos, fun ε hε ↦ ?_⟩
  have hcontrast : ∀ z : (L₁ ⊕ L₂) × Fin r → ℝ,
      ((∀ p, (R *ᵥ zStar) p < (R *ᵥ z) p) ∨ (∀ p, (R *ᵥ z) p < (R *ᵥ zStar) p)) →
      ∀ (u₁ : L₁) (u₂ : L₂) (j : Fin r), z (Sum.inl u₁, j) ≠ z (Sum.inr u₂, j) := by
    intro z hz u₁ u₂ j hEq
    have h0 : (R *ᵥ zStar) (Sum.inl u₁, j) = s j * u₀ j := by simp [zStar, hR_apply]
    have h1 : (R *ᵥ zStar) (Sum.inr u₂, j) = -s j * u₀ j := by simp [zStar, hR_apply]
    have hz0 : (R *ᵥ z) (Sum.inl u₁, j) = s j * z (Sum.inl u₁, j) := by simp [hR_apply]
    have hz1 : (R *ᵥ z) (Sum.inr u₂, j) = -s j * z (Sum.inr u₂, j) := by simp [hR_apply]
    rcases hz with hgt | hlt
    · linarith [hgt (Sum.inl u₁, j), hgt (Sum.inr u₂, j), congrArg (s j * ·) hEq]
    · linarith [hlt (Sum.inl u₁, j), hlt (Sum.inr u₂, j), congrArg (s j * ·) hEq]
  have haux_of_F : ∀ z, F z = 0 → auxiliaryMap W T z = z := fun z hz ↦ by
    ext p; have hp := congr_fun hz p; dsimp [F] at hp
    rw [auxiliaryVectorField_apply] at hp; linarith
  obtain ⟨zPos, zInfPos, hzPos0, hzPos_sol, hzPos_uniq, hzPos_sm, hzPos_tend, hFzInfPos,
      hzInfPos_gt⟩ := hBranchPos ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨zNeg, zInfNeg, hzNeg0, hzNeg_sol, hzNeg_uniq, hzNeg_sm, hzNeg_tend, hFzInfNeg,
      hzInfNeg_gt⟩ := hBranchNeg ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hzNeg_eq : zStar + ε • ((-R) *ᵥ v) = zStar - ε • (R *ᵥ v) := by
    rw [Matrix.neg_mulVec, smul_neg, sub_eq_add_neg]
  have hzInfNeg_lt : ∀ p, (R *ᵥ zInfNeg) p < (R *ᵥ zStar) p := fun p ↦
    neg_lt_neg_iff.mp (by simpa [Matrix.neg_mulVec] using hzInfNeg_gt p)
  refine ⟨zPos, zInfPos, hzPos0, hzPos_sol, hzPos_uniq, hzPos_sm, hzPos_tend,
    haux_of_F zInfPos hFzInfPos, hcontrast zInfPos (Or.inl hzInfPos_gt), zNeg, zInfNeg,
    hzNeg_eq ▸ hzNeg0, hzNeg_sol, fun δ hδ0 ↦ hzNeg_uniq δ (hzNeg_eq.symm ▸ hδ0),
    fun p s hs t ht hst ↦
      neg_lt_neg_iff.mp (by simpa [Matrix.neg_mulVec] using hzNeg_sm p hs ht hst),
    hzNeg_tend, haux_of_F zInfNeg hFzInfNeg, hcontrast zInfNeg (Or.inr hzInfNeg_lt), ?_⟩
  intro hEq; obtain ⟨x₀⟩ := ‹Nonempty L₁›; obtain ⟨j₀⟩ := hne_r
  linarith [hzInfPos_gt (Sum.inl x₀, j₀), hzInfNeg_lt (Sum.inl x₀, j₀),
    congr_fun (congrArg (R *ᵥ ·) hEq) (Sum.inl x₀, j₀)]

/-- **Large-scale contrasting IO steady-state existence induced by pure-interlayer cooperative
convergence**: under an intracellular root map `S` (`f(S u, u) = 0`, `T u = h(S u)`), the
pure-interlayer cooperative bilayer IO system admits distinct contrasting steady states
`xPos ≠ xNeg` whose layer-1 and layer-2 states differ for every pair `(u₁, u₂) : L₁ × L₂`. -/
theorem IOSystem.exists_global_laminar_convergence_pureInterlayer {L₁ L₂ State : Type*}
    [Fintype L₁] [DecidableEq L₁] [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty L₂]
    {r : ℕ} (sys : IOSystem State (Fin r)) {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hPure : ∀ k, IsPureInterlayer (W k)) (hStoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂))
    {S : (Fin r → ℝ) → State → ℝ} {T : (Fin r → ℝ) → Fin r → ℝ}
    {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ u, sys.f (S u) u = 0)
    (hT_eq : ∀ u, T u = sys.h (S u)) (hT_c1 : ContDiff ℝ 1 T)
    (hDT : ∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (Matrix.toLin' (DT u))) u)
    (hT_bdd : ∃ M ≥ 0, ∀ u, ‖T u‖ ≤ M) {u₀ : Fin r → ℝ} (hu₀ : T u₀ = u₀)
    (hcomp : IsCompetitiveTransfer DT Set.univ) (hdiag : ∀ u i, DT u i i ≠ 0)
    (hinstab : (1 - (-1 : ℝ) • DT u₀).det < 0) :
    ∃ (xPos xNeg : (L₁ ⊕ L₂) × State → ℝ),
      xPos ≠ xNeg ∧ sys.IsSteadyState W xPos ∧ sys.IsSteadyState W xNeg ∧
      (∀ (u₁ : L₁) (u₂ : L₂),
        (fun s ↦ xPos (Sum.inl u₁, s)) ≠ (fun s ↦ xPos (Sum.inr u₂, s))) ∧
      (∀ (u₁ : L₁) (u₂ : L₂),
        (fun s ↦ xNeg (Sum.inl u₁, s)) ≠ (fun s ↦ xNeg (Sum.inr u₂, s))) := by
  have hEq : ∀ k : Fin r,
      Matrix.IsEquitablePartition bilayerPartition (reducedBilayerMatrix 0 0) (W k) :=
    fun k ↦ isEquitablePartition_of_isPureInterlayer_rowStochastic (hPure k) (hStoch k)
  have hlamDiag : laminarDiag (0 : Fin r → ℝ) 0 * DT u₀ = (-1 : ℝ) • DT u₀ := by
    ext i j; simp [laminarDiag_def, laminarEigenvalue_def]
  obtain ⟨xRedPos, xRedNeg, xBilPos, xBilNeg, hxRedNe, _, _, _, _, hxBilPosEq, hxBilNegEq,
      hBilPos, hBilNeg, hBilPosNe, hBilNegNe⟩ :=
    sys.exists_laminar_convergence_bilayer hS hT_eq hT_c1 hDT hT_bdd hu₀ hcomp
      (by rwa [hlamDiag]) (Or.inr ⟨rfl, rfl, hdiag⟩) hEq
  refine ⟨xBilPos, xBilNeg, fun hEqBil ↦ hxRedNe ?_, hBilPos, hBilNeg, hBilPosNe, hBilNegNe⟩
  obtain ⟨u₁⟩ := ‹Nonempty L₁›; obtain ⟨u₂⟩ := ‹Nonempty L₂›
  ext ⟨c, s⟩; fin_cases c
  · simpa [hxBilPosEq, hxBilNegEq] using congr_fun hEqBil (Sum.inl u₁, s)
  · simpa [hxBilPosEq, hxBilNegEq] using congr_fun hEqBil (Sum.inr u₂, s)

/-- **Equitable polarised spectral dominance and lifted global laminar convergence**:
for any simultaneously equitable row-stochastic bilayer family `W k` with quotient parameters
`a k, b k < 1` whose least real eigenvalue is `laminarEigenvalue (a k) (b k)`, `1` is the greatest
eigenvalue, `laminarEigenvalue (a k) (b k)` is the global minimum attained on the positively
oriented lifted laminar eigenvector, and every global forward `C¹` reduced laminar trajectory
lifts uniquely via `bilayerLiftState` to `(L₁ ⊕ L₂)`, inducing a contrasting IO steady state. -/
theorem equitable_polarised_spectral_dominance_and_laminar_convergence {L₁ L₂ State : Type*}
    [Fintype L₁] [DecidableEq L₁] [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty L₂]
    {r : ℕ} (sys : IOSystem State (Fin r)) {a b : Fin r → ℝ}
    (hab : ∀ k, a k < 1 ∧ b k < 1) {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hStoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂))
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (a k) (b k)) (W k))
    (hMin : ∀ k, IsLeast (spectrum ℝ (W k)) (laminarEigenvalue (a k) (b k)))
    {S : (Fin r → ℝ) → State → ℝ} {T : (Fin r → ℝ) → Fin r → ℝ}
    (hS : ∀ u, sys.f (S u) u = 0) (hT_eq : ∀ u, T u = sys.h (S u)) (hT_c1 : ContDiff ℝ 1 T)
    {zRed : ℝ → (Fin 2 × Fin r → ℝ)} {zInfRed : Fin 2 × Fin r → ℝ}
    (hzRed_sol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt zRed
        (auxiliaryVectorField (fun k ↦ reducedBilayerMatrix (a k) (b k)) T (zRed t)) t)
    (hzRed_tend : Tendsto zRed atTop (𝓝 zInfRed))
    (hzInfRed_fix : auxiliaryMap (fun k ↦ reducedBilayerMatrix (a k) (b k)) T zInfRed = zInfRed)
    (hzInfRed_ne : ∀ j : Fin r, zInfRed (0, j) ≠ zInfRed (1, j)) :
    (∀ k, IsGreatest (spectrum ℝ (W k)) 1 ∧
      sInf (spectrum ℝ (W k)) = laminarEigenvalue (a k) (b k) ∧
      W k *ᵥ (bilayerLiftMatrix L₁ L₂ *ᵥ reducedLaminarEigenvector (a k) (b k)) =
        laminarEigenvalue (a k) (b k) •
          (bilayerLiftMatrix L₁ L₂ *ᵥ reducedLaminarEigenvector (a k) (b k)) ∧
      ∀ u : L₁ ⊕ L₂,
        0 < (bilayerSignDiag L₁ L₂ *ᵥ
          (bilayerLiftMatrix L₁ L₂ *ᵥ reducedLaminarEigenvector (a k) (b k))) u) ∧
    let zLift : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ) := fun t ↦ bilayerLiftState (zRed t)
    let zInfLift : (L₁ ⊕ L₂) × Fin r → ℝ := bilayerLiftState zInfRed
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt zLift (auxiliaryVectorField W T (zLift t)) t) ∧
    (∀ δ : ℝ → ((L₁ ⊕ L₂) × Fin r → ℝ), δ 0 = zLift 0 →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (auxiliaryVectorField W T (δ t)) (Ici 0) t) →
      EqOn δ zLift (Ici 0)) ∧
    Tendsto zLift atTop (𝓝 zInfLift) ∧
    auxiliaryMap W T zInfLift = zInfLift ∧
    (∀ (u₁ : L₁) (u₂ : L₂) (j : Fin r), zInfLift (Sum.inl u₁, j) ≠ zInfLift (Sum.inr u₂, j)) ∧
    (Nonempty (Fin r) →
      let xLift : (L₁ ⊕ L₂) × State → ℝ := fun p ↦ S (fun j ↦ zInfLift (p.1, j)) p.2
      sys.IsSteadyState W xLift ∧
      ∀ (u₁ : L₁) (u₂ : L₂),
        (fun s ↦ xLift (Sum.inl u₁, s)) ≠ (fun s ↦ xLift (Sum.inr u₂, s))) := by
  refine ⟨fun k ↦ ⟨isGreatest_spectrum_one_of_mem_rowStochastic (hStoch k),
    csInf_eq_of_isLeast (hMin k),
    mulVec_bilayerLiftMatrix_reducedLaminarEigenvector (hab k).1.ne (hEq k),
    bilayerSignDiag_mulVec_laminarLift_pos (hab k).1 (hab k).2⟩, ?_⟩
  let W_red : Fin r → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ reducedBilayerMatrix (a k) (b k)
  let liftL : (Fin 2 × Fin r → ℝ) →L[ℝ] ((L₁ ⊕ L₂) × Fin r → ℝ) :=
    ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (bilayerPartition p.1, p.2)
  have hliftL : ∀ z, liftL z = bilayerLiftState (L₁ := L₁) (L₂ := L₂) z := fun z ↦ by
    ext ⟨u, j⟩; rfl
  have hzLift_sol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ bilayerLiftState (L₁ := L₁) (L₂ := L₂) (zRed s))
        (auxiliaryVectorField W T (bilayerLiftState (zRed t))) t := fun t ht ↦ by
    have hcomp : HasDerivAt (fun s ↦ liftL (zRed s))
        (liftL (auxiliaryVectorField W_red T (zRed t))) t :=
      liftL.hasFDerivAt.comp_hasDerivAt t (hzRed_sol t ht)
    rw [show (fun s ↦ liftL (zRed s)) = fun s ↦ bilayerLiftState (zRed s) from
      funext fun s ↦ hliftL (zRed s)] at hcomp
    exact hcomp.congr_deriv (by rw [hliftL, auxiliaryVectorField_bilayerLiftState hEq])
  have hF_c1 : ContDiff ℝ 1 (auxiliaryVectorField W T) := contDiff_auxiliaryVectorField W hT_c1
  refine ⟨hzLift_sol, fun δ hδ0 hδ ↦
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hF_c1.contDiffOn
      (fun t ht ↦ ⟨trivial, hδ t ht⟩)
      (fun t ht ↦ ⟨trivial, (hzLift_sol t ht).hasDerivWithinAt⟩) hδ0,
    by simpa [Function.comp_def, hliftL] using (liftL.continuous.tendsto zInfRed).comp hzRed_tend,
    by rw [auxiliaryMap_bilayerLiftState hEq T zInfRed, hzInfRed_fix],
    fun u₁ u₂ j ↦ by simpa using hzInfRed_ne j, fun ⟨j₀⟩ ↦ ?_⟩
  let xRed : Fin 2 × State → ℝ := fun p ↦ S (fun j ↦ zInfRed (p.1, j)) p.2
  have hxRed_ss := sys.isSteadyState_of_auxiliaryMap_eq W_red hS hT_eq hzInfRed_fix
  have hxRed_ne : (fun s ↦ xRed (0, s)) ≠ (fun s ↦ xRed (1, s)) := fun hSeq ↦ by
    have hTeq : T (fun j ↦ zInfRed (0, j)) = T (fun j ↦ zInfRed (1, j)) := by
      rw [hT_eq, hT_eq, show S (fun j ↦ zInfRed (0, j)) = S (fun j ↦ zInfRed (1, j)) from hSeq]
    have hst : stackedTransfer (Fin 2) T zInfRed =
        homogeneousVec (Fin 2) (T (fun j ↦ zInfRed (0, j))) := by
      ext ⟨c, j⟩; fin_cases c <;> simp [hTeq]
    have hhom : zInfRed = homogeneousVec (Fin 2) (T (fun j ↦ zInfRed (0, j))) := by
      conv_lhs => rw [← hzInfRed_fix, auxiliaryMap_def, hst, homogeneousVec_def]
      rw [interwovenMatrix_mulVec_const_fst (fun k ↦ reducedBilayerMatrix_mulVec_one (a k) (b k)),
        homogeneousVec_def]
    exact hzInfRed_ne j₀ (by rw [hhom]; simp)
  simpa [xRed, bilayerLiftState_apply] using
    sys.contrasting_steadyState_lift_reducedBilayerMatrix hEq hxRed_ss hxRed_ne

end Papers.arxiv_2209_06753
