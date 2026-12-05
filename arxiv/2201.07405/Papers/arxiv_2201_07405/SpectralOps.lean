module

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Papers.arxiv_2201_07405.Tame

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Hilbert-Space Operators, Pure Point Spectrum, and Polynomial Long-Range Hopping

Realization of Sobolev Toeplitz matrices as bounded operators on `ℓ²(ℤ^d)` (`lp (fun _ ↦ ℂ) 2`)
via Schur's test, unitary and similarity conjugation of unbounded perturbed diagonal operators
`H = T + D`, complete sets of polynomially decaying eigenfunctions, exact spectrum and point
spectrum identification for both bounded and unbounded (possibly non-normal) potentials, and the
polynomial long-range hopping operator `T_φ`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2201.07405»`:

- **Bounded Toeplitz operators on `ℓ²(ℤ^d)`**: `tsum_norm_diagElem_le`, `summable_norm_entry_row`,
  `tsum_norm_entry_row_le`, `summable_norm_entry_col`, `tsum_norm_entry_col_le`, `toL2CLM`,
  `toL2CLM_apply`, `norm_toL2CLM_le`, `toL2CLM_single_apply`, `toL2CLM_idMatrix`, `toL2CLM_add`,
  `toL2CLM_sub`, `toL2CLM_mulMatrix`, `toL2CLM_adjoint_of_real`,
  `isSelfAdjoint_toL2CLM_of_real_symm`, `toL2ContinuousLinearEquiv`, `toL2UnitaryEquiv`.
- **Diagonal spectrum and similarity invariance**: `mem_resolventSet_lpDiagonalOp_iff`,
  `spectrum_lpDiagonalOp`, `pointSpectrum_lpDiagonalOp`, `spectrum_lpDiagonalOp_ofReal`,
  `realSpectrum_lpDiagonalOp_ofReal`, `realPointSpectrum_lpDiagonalOp_ofReal`,
  `resolventSet_eq_of_sim`, `spectrum_eq_of_sim`, `pointSpectrum_eq_of_sim`,
  `spectrum_unitaryConj`, `pointSpectrum_unitaryConj`.
- **Perturbed diagonal operators, completeness, and algebraic-to-spectral bridge**:
  `perturbedDiagPMap`, `isSelfAdjoint_perturbedDiagPMap`,
  `mem_resolventSet_perturbedDiagPMap_of_dist`, `HasCompleteEigenfunctions`,
  `hasCompleteEigenfunctions_iff_topologicalClosure_span`, `intertwine_iff_entrywise`,
  `intertwine_perturbedDiagPMap_forward`, `hasCompleteEigenfunctions_perturbedDiagPMap`,
  `norm_eigenfunction_apply_le`, `perturbedDiagPMap_eq_unitaryConj`,
  `spectrum_perturbedDiagPMap_of_unitary`, `pointSpectrum_perturbedDiagPMap_of_unitary`,
  `realSpectrum_perturbedDiagPMap_of_unitary_ofReal`, `isSelfAdjoint_perturbedDiagPMap_of_unitary`,
  `spectrum_perturbedDiagPMap_of_common_resolvent`,
  `pointSpectrum_perturbedDiagPMap_of_common_resolvent`, `spectrum_perturbedDiagPMap_of_real`,
  `pointSpectrum_perturbedDiagPMap_of_real`, `spectrum_perturbedDiagPMap_of_bdd`,
  `pointSpectrum_perturbedDiagPMap_of_bdd`.
- **Polynomial long-range hopping operator `T_φ` and witnesses**: `hoppingMatrix`,
  `isRealMatrix_hoppingMatrix`, `isSymmMatrix_hoppingMatrix_iff`, `mainDiag_hoppingMatrix_of_zero`,
  `memToeplitz_hoppingMatrix`, `diagElem_hoppingMatrix`, `norm_diagElem_hoppingMatrix`,
  `memSobolev_hoppingMatrix_of_polyDecay`, `toL2CLM_hoppingMatrix_apply`,
  `exists_hasCompleteEigenfunctions_witnesses_fin1`, `exists_hoppingMatrix_witnesses_fin1`.

## Source correspondence

- `main.tex`:
  - Section 2.5, Eqs. `\eqref{tphi}`, `\eqref{phi}`: `hoppingMatrix`,
    `memSobolev_hoppingMatrix_of_polyDecay`, `toL2CLM_hoppingMatrix_apply`.
  - Section 2.5, Corollaries `\label{mthm3}`, `\label{mthm4}`: `toL2CLM`, `toL2UnitaryEquiv`,
    `perturbedDiagPMap`, `HasCompleteEigenfunctions`, `hasCompleteEigenfunctions_perturbedDiagPMap`,
    `norm_eigenfunction_apply_le`, `perturbedDiagPMap_eq_unitaryConj`,
    `spectrum_perturbedDiagPMap_of_unitary`, `realSpectrum_perturbedDiagPMap_of_unitary_ofReal`.
  - Section 2.6, non-normal pure point spectrum remark and almost-periodic corollaries:
    `HasCompleteEigenfunctions`, `pointSpectrum_perturbedDiagPMap_of_real`,
    `pointSpectrum_perturbedDiagPMap_of_bdd`, `spectrum_perturbedDiagPMap_of_real`,
    `spectrum_perturbedDiagPMap_of_bdd`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BoundedContinuousFunction InnerProductSpace ENNReal

namespace Papers.arxiv_2201_07405

local notation "ℓ²(" d ")" => lp (fun _ : Fin d → ℤ ↦ ℂ) 2

/-! ### 1. Schur's test and bounded Toeplitz operators on `ℓ²(ℤ^d)` -/

section BoundedToeplitzOps

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma lp_norm_sq_eq_tsum {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' i : ι, ‖u i‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
  simpa [inner_self_eq_norm_sq_to_K] using lp.inner_eq_tsum (𝕜 := ℂ) u u

private lemma summable_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i : ι ↦ ‖u i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u)

private lemma norm_lp_apply_le_norm {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    ‖u i‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [lp_norm_sq_eq_tsum]
  exact Summable.le_tsum (summable_lp_norm_sq u) i fun _ _ ↦ sq_nonneg _

private lemma cauchy_schwarz_tsum {ι : Type*} {u v : ι → ℝ}
    (hu : Summable fun k ↦ u k ^ 2) (hv : Summable fun k ↦ v k ^ 2) :
    (∑' k, u k * v k) ^ 2 ≤ (∑' k, u k ^ 2) * (∑' k, v k ^ 2) := by
  have hmem : ∀ w : ι → ℝ, Summable (fun k ↦ w k ^ 2) → Memℓp w 2 := fun w hw ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hw
  let u' : lp (fun _ : ι ↦ ℝ) 2 := ⟨u, hmem u hu⟩
  let v' : lp (fun _ : ι ↦ ℝ) 2 := ⟨v, hmem v hv⟩
  have hinner : inner ℝ u' v' = ∑' k, u k * v k := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun k ↦ mul_comm (v k) (u k)
  have hu_sq : ‖u'‖ ^ 2 = ∑' k, u k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]; exact tsum_congr fun k ↦ (sq (u k)).symm
  have hv_sq : ‖v'‖ ^ 2 = ∑' k, v k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]; exact tsum_congr fun k ↦ (sq (v k)).symm
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u' v') 2
  rwa [sq_abs, mul_pow, hinner, hu_sq, hv_sq] at hcs

private lemma clm_ext_single {ι : Type*} [DecidableEq ι]
    {S T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ k : ι, S (lp.single (E := fun _ : ι ↦ ℂ) 2 k (1 : ℂ)) =
      T (lp.single (E := fun _ : ι ↦ ℂ) 2 k (1 : ℂ))) : S = T := by
  ext1 u
  have hu : HasSum (fun k : ι ↦ u k • lp.single (E := fun _ : ι ↦ ℂ) 2 k (1 : ℂ)) u :=
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) u).congr_fun fun k ↦ by
      ext j; by_cases hjk : j = k
      · subst hjk; simp [lp.single_apply]
      · simp [lp.single_apply, hjk]
  have hS := hu.map S S.continuous
  have hT := hu.map T T.continuous
  have heq : (S ∘ fun k : ι ↦ u k • lp.single (E := fun _ : ι ↦ ℂ) 2 k (1 : ℂ)) =
      (T ∘ fun k : ι ↦ u k • lp.single (E := fun _ : ι ↦ ℂ) 2 k (1 : ℂ)) := by
    ext k : 1; simp only [Function.comp_apply, map_smul, h k]
  rw [heq] at hS; exact hS.unique hT

/-- Cauchy-Schwarz diagonal `ℓ¹` bound for `A ∈ ℳ^{α₀}` (`α₀ > d / 2`):
`∑' k, ‖A_k‖_B ≤ √(∑' k, ⟨k⟩ ^ (-2 α₀)) * ‖A‖_{α₀}`. -/
theorem tsum_norm_diagElem_le {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) :
    (∑' k : Fin d → ℤ, ‖diagElem B A k‖) ≤
      Real.sqrt (tameWeightSum d α₀) * sobolevNorm B α₀ A := by
  have hsq_pos : ∀ k : Fin d → ℤ,
      (‖diagElem B A k‖ * japaneseBracket k ^ α₀) ^ 2 =
        ‖diagElem B A k‖ ^ 2 * japaneseBracket k ^ (2 * α₀) := fun k ↦ by
    rw [mul_pow, ← Real.rpow_natCast (japaneseBracket k ^ α₀) 2,
      ← Real.rpow_mul (japaneseBracket_nonneg k)]; ring_nf
  have hsq_neg : ∀ k : Fin d → ℤ,
      (japaneseBracket k ^ (-α₀)) ^ 2 = japaneseBracket k ^ (-(2 * α₀)) := fun k ↦ by
    rw [← Real.rpow_natCast (japaneseBracket k ^ (-α₀)) 2,
      ← Real.rpow_mul (japaneseBracket_nonneg k)]; ring_nf
  have hcs := cauchy_schwarz_tsum (hA.summable.congr fun k ↦ (hsq_pos k).symm)
    ((summable_japaneseBracket_rpow_neg_two_mul hα₀).congr fun k ↦ (hsq_neg k).symm)
  have hprod : (fun k : Fin d → ℤ ↦
      ‖diagElem B A k‖ * japaneseBracket k ^ α₀ * japaneseBracket k ^ (-α₀)) =
      fun k ↦ ‖diagElem B A k‖ := by
    ext k; rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos k), add_neg_cancel, Real.rpow_zero,
      mul_one]
  rw [hprod, tsum_congr hsq_pos, ← sobolevNorm_sq (B := B), tsum_congr hsq_neg,
    ← tameWeightSum_def] at hcs
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (sobolevNorm_nonneg _ _))
  rw [mul_pow, Real.sq_sqrt (tameWeightSum_pos hα₀).le, mul_comm]; exact hcs

private lemma norm_entry_le_norm_diagElem {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : MemToeplitz B A) (i j : Fin d → ℤ) : ‖A i j‖ ≤ ‖diagElem B A (i - j)‖ := by
  rw [entry_eq_diagSeq A i j, ← toSeq_diagElem_apply hA]; exact norm_toSeq_le _ _

/-- Every row of `A ∈ ℳ^{α₀}` (`α₀ > d / 2`) is absolutely summable. -/
theorem summable_norm_entry_row {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (i : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ ‖A i j‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_entry_le_norm_diagElem hA.memToeplitz i j)
    ((Equiv.subLeft i).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hA))

/-- Uniform `ℓ¹` row-sum bound for `A ∈ ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem tsum_norm_entry_row_le {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (i : Fin d → ℤ) :
    (∑' j : Fin d → ℤ, ‖A i j‖) ≤ ∑' k : Fin d → ℤ, ‖diagElem B A k‖ :=
  (Summable.tsum_le_tsum (fun j ↦ norm_entry_le_norm_diagElem hA.memToeplitz i j)
    (summable_norm_entry_row hα₀ hA i)
    ((Equiv.subLeft i).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hA))).trans_eq
    ((Equiv.subLeft i).tsum_eq fun k ↦ ‖diagElem B A k‖)

/-- Every column of `A ∈ ℳ^{α₀}` (`α₀ > d / 2`) is absolutely summable. -/
theorem summable_norm_entry_col {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (j : Fin d → ℤ) :
    Summable fun i : Fin d → ℤ ↦ ‖A i j‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ norm_entry_le_norm_diagElem hA.memToeplitz i j)
    ((Equiv.subRight j).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hA))

/-- Uniform `ℓ¹` column-sum bound for `A ∈ ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem tsum_norm_entry_col_le {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (j : Fin d → ℤ) :
    (∑' i : Fin d → ℤ, ‖A i j‖) ≤ ∑' k : Fin d → ℤ, ‖diagElem B A k‖ :=
  (Summable.tsum_le_tsum (fun i ↦ norm_entry_le_norm_diagElem hA.memToeplitz i j)
    (summable_norm_entry_col hα₀ hA j)
    ((Equiv.subRight j).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hA))).trans_eq
    ((Equiv.subRight j).tsum_eq fun k ↦ ‖diagElem B A k‖)

/-- For `A ∈ ℳ^{α₀}` (`α₀ > d / 2`) and `u ∈ ℓ²(ℤ^d)`, each row series `j ↦ A i j * u j` is
summable. -/
theorem summable_entry_mul_lp {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (u : ℓ²(d)) (i : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ A i j * u j :=
  Summable.of_norm_bounded ((summable_norm_entry_row hα₀ hA i).mul_right ‖u‖) fun j ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_lp_apply_le_norm u j) (norm_nonneg _)

private lemma schur_finset_sum_sq_le {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (u : ℓ²(d)) (I : Finset (Fin d → ℤ)) :
    ∑ i ∈ I, ‖∑' j : Fin d → ℤ, A i j * u j‖ ^ 2 ≤
      ((∑' k : Fin d → ℤ, ‖diagElem B A k‖) * ‖u‖) ^ 2 := by
  set M : ℝ := ∑' k : Fin d → ℤ, ‖diagElem B A k‖
  have hrow_sq : ∀ i : Fin d → ℤ, Summable fun j : Fin d → ℤ ↦ ‖A i j‖ * ‖u j‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_lp_apply_le_norm u j) 2) (norm_nonneg _))
      ((summable_norm_entry_row hα₀ hA i).mul_right (‖u‖ ^ 2))
  have hper_i : ∀ i : Fin d → ℤ,
      ‖∑' j : Fin d → ℤ, A i j * u j‖ ^ 2 ≤ M * ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 := by
    intro i
    have hcs := cauchy_schwarz_tsum
      (u := fun j : Fin d → ℤ ↦ Real.sqrt ‖A i j‖)
      (v := fun j : Fin d → ℤ ↦ Real.sqrt ‖A i j‖ * ‖u j‖)
      ((summable_norm_entry_row hα₀ hA i).congr fun j ↦ (Real.sq_sqrt (norm_nonneg _)).symm)
      ((hrow_sq i).congr fun j ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)])
    have hprod_eq : (fun j : Fin d → ℤ ↦ Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖u j‖)) =
        fun j ↦ ‖A i j * u j‖ := by
      ext j; rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), norm_mul]
    have hu_eq : (∑' j : Fin d → ℤ, Real.sqrt ‖A i j‖ ^ 2) = ∑' j : Fin d → ℤ, ‖A i j‖ :=
      tsum_congr fun j ↦ Real.sq_sqrt (norm_nonneg _)
    have hv_eq : (∑' j : Fin d → ℤ, (Real.sqrt ‖A i j‖ * ‖u j‖) ^ 2) =
        ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 :=
      tsum_congr fun j ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hprod_eq, hu_eq, hv_eq] at hcs
    calc
      ‖∑' j : Fin d → ℤ, A i j * u j‖ ^ 2 ≤ (∑' j : Fin d → ℤ, ‖A i j * u j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_tsum_le_tsum_norm (summable_entry_mul_lp hα₀ hA u i).norm) 2
      _ ≤ (∑' j : Fin d → ℤ, ‖A i j‖) * ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 := hcs
      _ ≤ M * ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (tsum_norm_entry_row_le hα₀ hA i)
          (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hswap : ∑ i ∈ I, ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 ≤ M * ‖u‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun i _ ↦ hrow_sq i]
    have hdom : Summable fun j : Fin d → ℤ ↦ M * ‖u j‖ ^ 2 := (summable_lp_norm_sq u).mul_left M
    have hle_j : ∀ j : Fin d → ℤ, (∑ i ∈ I, ‖A i j‖ * ‖u j‖ ^ 2) ≤ M * ‖u j‖ ^ 2 := fun j ↦ by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((Summable.sum_le_tsum I (fun _ _ ↦ norm_nonneg _)
          (summable_norm_entry_col hα₀ hA j)).trans (tsum_norm_entry_col_le hα₀ hA j))
        (sq_nonneg _)
    refine (Summable.tsum_le_tsum hle_j
      (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (sq_nonneg _)) hle_j hdom) hdom).trans_eq ?_
    rw [tsum_mul_left, ← lp_norm_sq_eq_tsum]
  calc
    ∑ i ∈ I, ‖∑' j : Fin d → ℤ, A i j * u j‖ ^ 2
        ≤ ∑ i ∈ I, M * ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hper_i i
    _ = M * ∑ i ∈ I, ∑' j : Fin d → ℤ, ‖A i j‖ * ‖u j‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ M * (M * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hswap (tsum_nonneg fun _ ↦ norm_nonneg _)
    _ = (M * ‖u‖) ^ 2 := by ring

/-- Schur's test `ℓ²` membership: any `A ∈ ℳ^{α₀}` (`α₀ > d / 2`) maps `ℓ²(ℤ^d)` into `ℓ²(ℤ^d)`. -/
theorem memℓp_matrix_mul_lp {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (u : ℓ²(d)) :
    Memℓp (fun i : Fin d → ℤ ↦ ∑' j : Fin d → ℤ, A i j * u j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (schur_finset_sum_sq_le hα₀ hA u)

/-- Bounded Toeplitz matrix operator on `ℓ²(ℤ^d)` associated to `A ∈ ℳ^{α₀}` (`α₀ > d / 2`),
constructed via Schur's test. -/
noncomputable def toL2CLM {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) : ℓ²(d) →L[ℂ] ℓ²(d) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ ∑' j : Fin d → ℤ, A i j * u j, memℓp_matrix_mul_lp hα₀ hA u⟩
      map_add' := fun u v ↦ by
        ext i
        change (∑' j : Fin d → ℤ, A i j * (u j + v j)) =
          (∑' j : Fin d → ℤ, A i j * u j) + ∑' j : Fin d → ℤ, A i j * v j
        rw [← (summable_entry_mul_lp hα₀ hA u i).tsum_add (summable_entry_mul_lp hα₀ hA v i)]
        exact tsum_congr fun j ↦ mul_add (A i j) (u j) (v j)
      map_smul' := fun c u ↦ by
        ext i
        change (∑' j : Fin d → ℤ, A i j * (c * u j)) = c * ∑' j : Fin d → ℤ, A i j * u j
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring }
    (∑' k : Fin d → ℤ, ‖diagElem B A k‖)
    fun u ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg u))
      rw [lp_norm_sq_eq_tsum]
      exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (schur_finset_sum_sq_le hα₀ hA u)

@[simp, grind =] theorem toL2CLM_apply {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (u : ℓ²(d)) (i : Fin d → ℤ) :
    toL2CLM hα₀ hA u i = ∑' j : Fin d → ℤ, A i j * u j := rfl

/-- Schur operator norm bound by the diagonal `ℓ¹` sum. -/
theorem norm_toL2CLM_le_tsum_diagElem {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) :
    ‖toL2CLM hα₀ hA‖ ≤ ∑' k : Fin d → ℤ, ‖diagElem B A k‖ :=
  LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun _ ↦ norm_nonneg _) _

/-- Operator norm bound `‖toL2CLM hα₀ hA‖ ≤ √(tameWeightSum d α₀) * sobolevNorm B α₀ A`. -/
theorem norm_toL2CLM_le {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) :
    ‖toL2CLM hα₀ hA‖ ≤ Real.sqrt (tameWeightSum d α₀) * sobolevNorm B α₀ A :=
  (norm_toL2CLM_le_tsum_diagElem hα₀ hA).trans (tsum_norm_diagElem_le hα₀ hA)

/-- Action of `toL2CLM hα₀ hA` on a standard basis vector `lp.single 2 k 1` extracts column `k`. -/
theorem toL2CLM_single_apply {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (k i : Fin d → ℤ) :
    toL2CLM hα₀ hA (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ)) i = A i k := by
  rw [toL2CLM_apply, tsum_eq_single k]
  · simp [lp.single_apply]
  · intro j hj; simp [lp.single_apply, hj]

/-- `toL2CLM` sends the zero matrix to `0`. -/
theorem toL2CLM_zero {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (h0 : 0 ≤ α₀ := by positivity) :
    toL2CLM (B := B) hα₀ (MemSobolev.zero h0) = 0 := by ext u i; simp

/-- `toL2CLM` respects matrix negation. -/
theorem toL2CLM_neg {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) :
    toL2CLM hα₀ hA.neg = -toL2CLM hα₀ hA := by ext u i; simp [tsum_neg]

/-- `toL2CLM` respects scalar multiplication. -/
theorem toL2CLM_smul {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (c : ℂ) (hA : MemSobolev B α₀ A) :
    toL2CLM hα₀ (hA.smul c) = c • toL2CLM hα₀ hA := by
  ext u i
  simp only [toL2CLM_apply, Pi.smul_apply, smul_eq_mul, smul_apply, lp.coeFn_smul]
  rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring

/-- `toL2CLM` respects matrix addition. -/
theorem toL2CLM_add {α₀ : ℝ} {A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hC : MemSobolev B α₀ C) :
    toL2CLM hα₀ (hA.add hC) = toL2CLM hα₀ hA + toL2CLM hα₀ hC := by
  ext u i
  simp only [toL2CLM_apply, Pi.add_apply, add_apply, lp.coeFn_add, add_mul]
  exact (summable_entry_mul_lp hα₀ hA u i).tsum_add (summable_entry_mul_lp hα₀ hC u i)

/-- `toL2CLM` respects matrix subtraction. -/
theorem toL2CLM_sub {α₀ : ℝ} {A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hC : MemSobolev B α₀ C) :
    toL2CLM hα₀ (hA.sub hC) = toL2CLM hα₀ hA - toL2CLM hα₀ hC := by
  ext u i
  simp only [toL2CLM_apply, Pi.sub_apply, sub_apply, lp.coeFn_sub, sub_mul]
  exact (summable_entry_mul_lp hα₀ hA u i).tsum_sub (summable_entry_mul_lp hα₀ hC u i)

/-- `toL2CLM` sends the identity matrix to the identity operator on `ℓ²(ℤ^d)`. -/
theorem toL2CLM_idMatrix {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (h0 : 0 ≤ α₀ := by positivity) :
    toL2CLM (B := B) hα₀ (memSobolev_idMatrix h0) = ContinuousLinearMap.id ℂ ℓ²(d) := by
  ext u i
  rw [toL2CLM_apply, ContinuousLinearMap.id_apply, tsum_eq_single i]
  · simp
  · intro j hj; simp [hj.symm]

/-- Action of `toL2CLM` on a Sobolev diagonal matrix `diagMatrix q`. -/
theorem toL2CLM_diagMatrix_apply {α₀ : ℝ} {q : (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hq : MemSobolev B α₀ (diagMatrix q)) (u : ℓ²(d)) (i : Fin d → ℤ) :
    toL2CLM hα₀ hq u i = q i * u i := by
  rw [toL2CLM_apply, tsum_eq_single i]
  · simp
  · intro j hj; simp [hj.symm]

/-- `toL2CLM` is multiplicative: `mulMatrix A C` corresponds to operator composition. -/
theorem toL2CLM_mulMatrix {α₀ : ℝ} {A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hC : MemSobolev B α₀ C) :
    toL2CLM hα₀ (memSobolev_mulMatrix hα₀ le_rfl hA hC) =
      (toL2CLM hα₀ hA).comp (toL2CLM hα₀ hC) := by
  refine clm_ext_single fun k ↦ ?_
  ext i
  rw [toL2CLM_single_apply, mulMatrix_apply, ContinuousLinearMap.comp_apply, toL2CLM_apply]
  exact tsum_congr fun m ↦ by rw [toL2CLM_single_apply]

/-- If `mulMatrix A C = idMatrix d` in `ℳ^{α₀}` (`α₀ > d / 2`), then
`(toL2CLM hα₀ hA).comp (toL2CLM hα₀ hC) = id`. -/
theorem toL2CLM_comp_eq_id {α₀ : ℝ} {A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hC : MemSobolev B α₀ C)
    (hAC : mulMatrix A C = idMatrix d) :
    (toL2CLM hα₀ hA).comp (toL2CLM hα₀ hC) = ContinuousLinearMap.id ℂ ℓ²(d) := by
  rw [← toL2CLM_mulMatrix hα₀ hA hC, ← toL2CLM_idMatrix (B := B) hα₀ hA.nonneg]
  ext u i; simp only [toL2CLM_apply]
  exact tsum_congr fun j ↦ by rw [congrFun (congrFun hAC i) j]

/-- For a real-valued matrix `A ∈ ℳ^{α₀}` (`α₀ > d / 2`), the Hilbert-space adjoint of
`toL2CLM hα₀ hA` is `toL2CLM hα₀` of its transpose `transposeMatrix A`. -/
theorem toL2CLM_adjoint_of_real {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hAr : IsRealMatrix A) :
    ContinuousLinearMap.adjoint (toL2CLM hα₀ hA) =
      toL2CLM hα₀ (memSobolev_transposeMatrix_iff.mpr hA) := by
  refine clm_ext_single fun k ↦ ?_
  ext j
  have h1 : inner ℂ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 j (1 : ℂ))
      (ContinuousLinearMap.adjoint (toL2CLM hα₀ hA)
        (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ))) =
      ContinuousLinearMap.adjoint (toL2CLM hα₀ hA)
        (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ)) j := by
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right,
    toL2CLM_single_apply, toL2CLM_single_apply, transposeMatrix_apply, RCLike.inner_apply,
    one_mul, Complex.conj_eq_iff_im.mpr (hAr k j)]

/-- A real symmetric matrix in `ℳ^{α₀}` (`α₀ > d / 2`) defines a bounded self-adjoint operator on
`ℓ²(ℤ^d)`. -/
theorem isSelfAdjoint_toL2CLM_of_real_symm {α₀ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hA : MemSobolev B α₀ A) (hAr : IsRealMatrix A)
    (hAs : IsSymmMatrix A) : IsSelfAdjoint (toL2CLM hα₀ hA) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', toL2CLM_adjoint_of_real hα₀ hA hAr]
  ext u i; simp only [toL2CLM_apply]
  have hAt : transposeMatrix A = A := hAs
  exact tsum_congr fun j ↦ by rw [congrFun (congrFun hAt i) j]

/-- Bounded invertible operator `ℓ²(ℤ^d) ≃L[ℂ] ℓ²(ℤ^d)` induced by a two-sided invertible pair
`Q, Qinv ∈ ℳ^{α₀}` (`α₀ > d / 2`). -/
noncomputable def toL2ContinuousLinearEquiv {α₀ : ℝ}
    {Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d) :
    ℓ²(d) ≃L[ℂ] ℓ²(d) :=
  ContinuousLinearEquiv.equivOfInverse (toL2CLM hα₀ hQ) (toL2CLM hα₀ hQinv)
    (fun u ↦ DFunLike.congr_fun (toL2CLM_comp_eq_id hα₀ hQinv hQ hQinvQ) u)
    (fun u ↦ DFunLike.congr_fun (toL2CLM_comp_eq_id hα₀ hQ hQinv hQQinv) u)

@[simp, grind =] theorem toL2ContinuousLinearEquiv_apply {α₀ : ℝ}
    {Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d) (u : ℓ²(d)) :
    toL2ContinuousLinearEquiv hα₀ hQ hQinv hQinvQ hQQinv u = toL2CLM hα₀ hQ u := rfl

@[simp, grind =] theorem toL2ContinuousLinearEquiv_symm_apply {α₀ : ℝ}
    {Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d) (u : ℓ²(d)) :
    (toL2ContinuousLinearEquiv hα₀ hQ hQinv hQinvQ hQQinv).symm u = toL2CLM hα₀ hQinv u := rfl

/-- Unitary equivalence `ℓ²(ℤ^d) ≃ₗᵢ[ℂ] ℓ²(ℤ^d)` induced by a real orthogonal Sobolev matrix
`U ∈ ℳ^{α₀}` (`α₀ > d / 2`, `U^t U = I`, `U U^t = I`). -/
noncomputable def toL2UnitaryEquiv {α₀ : ℝ} {U : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d) : ℓ²(d) ≃ₗᵢ[ℂ] ℓ²(d) :=
  let hUt : MemSobolev B α₀ (transposeMatrix U) := memSobolev_transposeMatrix_iff.mpr hU
  let e := toL2ContinuousLinearEquiv hα₀ hU hUt hUtU hUUt
  { toLinearEquiv := e.toLinearEquiv
    norm_map' := fun u ↦ by
      have hsq : ‖e u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_pow]
        have h1 : inner ℂ (e u) (e u) = ((‖e u‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (e u)
        have h2 : inner ℂ u u = ((‖u‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K u
        rw [← h1, ← h2]
        change inner ℂ (toL2CLM hα₀ hU u) (toL2CLM hα₀ hU u) = inner ℂ u u
        rw [← ContinuousLinearMap.adjoint_inner_right, toL2CLM_adjoint_of_real hα₀ hU hUr]
        have hlu : toL2CLM hα₀ hUt (toL2CLM hα₀ hU u) = u := e.symm_apply_apply u
        rw [hlu]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
        (le_of_sq_le_sq hsq.ge (norm_nonneg (e u))) }

@[simp, grind =] theorem toL2UnitaryEquiv_apply {α₀ : ℝ} {U : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d) (u : ℓ²(d)) :
    toL2UnitaryEquiv hα₀ hU hUr hUtU hUUt u = toL2CLM hα₀ hU u := rfl

@[simp, grind =] theorem toL2UnitaryEquiv_symm_apply {α₀ : ℝ}
    {U : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d) (u : ℓ²(d)) :
    (toL2UnitaryEquiv hα₀ hU hUr hUtU hUUt).symm u =
      toL2CLM hα₀ (memSobolev_transposeMatrix_iff.mpr hU) u := rfl

end BoundedToeplitzOps

/-! ### 2. Spectrum and point spectrum of diagonal operators and similarity invariance -/

section DiagonalAndSimSpectrum

private noncomputable def boundedDiagCLM {ι : Type*} (m : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i : ι, ‖m i‖ ≤ C) : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ m i * u i, by
        have hmem : Memℓp (fun i : ι ↦ m i * u i) 2 := by
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
          exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (fun i ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
              (sq_nonneg _))
            ((summable_lp_norm_sq u).mul_left (C ^ 2))
        exact hmem⟩
      map_add' := fun u v ↦ by ext i; exact mul_add (m i) (u i) (v i)
      map_smul' := fun c u ↦ by ext i; change m i * (c * u i) = c * (m i * u i); ring }
    C
    fun u ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg u))
      rw [lp_norm_sq_eq_tsum, mul_pow, lp_norm_sq_eq_tsum, ← tsum_mul_left]
      have hlhs : Summable fun i : ι ↦ ‖m i * u i‖ ^ 2 := by
        simpa only [norm_mul, mul_pow] using Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun i ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
            (sq_nonneg _))
          ((summable_lp_norm_sq u).mul_left (C ^ 2))
      refine Summable.tsum_le_tsum (fun i ↦ ?_) hlhs ((summable_lp_norm_sq u).mul_left (C ^ 2))
      change ‖m i * u i‖ ^ 2 ≤ C ^ 2 * ‖u i‖ ^ 2
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)

private lemma lpDiagonalOp_isResolventAt_of_dist {ι : Type*} (Λ : ι → ℂ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hdist : ∀ i : ι, δ ≤ ‖z - Λ i‖) :
    ∃ R : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2,
      (MeasureTheory.lpDiagonalOp Λ).IsResolventAt z R ∧ ‖R‖ ≤ δ⁻¹ := by
  have hne : ∀ i : ι, z - Λ i ≠ 0 := fun i h0 ↦ by
    have h := hdist i; rw [h0, norm_zero] at h; linarith
  have hinv_le : ∀ i : ι, ‖(z - Λ i)⁻¹‖ ≤ δ⁻¹ := fun i ↦ by
    rw [norm_inv]; exact inv_anti₀ hδ (hdist i)
  let R := boundedDiagCLM (fun i : ι ↦ (z - Λ i)⁻¹) (inv_nonneg.mpr hδ.le) hinv_le
  have hmem : ∀ y : lp (fun _ : ι ↦ ℂ) 2, R y ∈ (MeasureTheory.lpDiagonalOp Λ).domain := by
    intro y
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
    have heq : (fun i : ι ↦ Λ i * (R y) i) = ((z • R y - y : lp (fun _ : ι ↦ ℂ) 2) : ι → ℂ) := by
      ext i; change Λ i * ((z - Λ i)⁻¹ * y i) = z * ((z - Λ i)⁻¹ * y i) - y i
      calc
        Λ i * ((z - Λ i)⁻¹ * y i) = (z * (z - Λ i)⁻¹ - (z - Λ i) * (z - Λ i)⁻¹) * y i := by ring
        _ = z * ((z - Λ i)⁻¹ * y i) - y i := by rw [mul_inv_cancel₀ (hne i)]; ring
    rw [heq]; exact lp.memℓp _
  refine ⟨R, ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩,
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hδ.le) _⟩
  · ext i; change z * ((z - Λ i)⁻¹ * y i) - Λ i * ((z - Λ i)⁻¹ * y i) = y i
    calc
      z * ((z - Λ i)⁻¹ * y i) - Λ i * ((z - Λ i)⁻¹ * y i) =
          ((z - Λ i) * (z - Λ i)⁻¹) * y i := by ring
      _ = y i := by rw [mul_inv_cancel₀ (hne i), one_mul]
  · ext i
    change (z - Λ i)⁻¹ * (z * (x : lp (fun _ : ι ↦ ℂ) 2) i - Λ i * (x : lp (fun _ : ι ↦ ℂ) 2) i) =
      (x : lp (fun _ : ι ↦ ℂ) 2) i
    calc
      (z - Λ i)⁻¹ * (z * (x : lp (fun _ : ι ↦ ℂ) 2) i - Λ i * (x : lp (fun _ : ι ↦ ℂ) 2) i) =
          ((z - Λ i)⁻¹ * (z - Λ i)) * (x : lp (fun _ : ι ↦ ℂ) 2) i := by ring
      _ = (x : lp (fun _ : ι ↦ ℂ) 2) i := by rw [inv_mul_cancel₀ (hne i), one_mul]

/-- Exact resolvent-set characterization for any (possibly unbounded, complex) diagonal operator
`MeasureTheory.lpDiagonalOp Λ` on `ℓ²(ι, ℂ)`. -/
theorem mem_resolventSet_lpDiagonalOp_iff {ι : Type*} (Λ : ι → ℂ) (z : ℂ) :
    z ∈ (MeasureTheory.lpDiagonalOp Λ).resolventSet ↔ z ∉ closure (Set.range Λ) := by
  classical
  constructor
  · intro hz hcl
    let R := (MeasureTheory.lpDiagonalOp Λ).resolvent z
    have hε : 0 < (‖R‖ + 1)⁻¹ := inv_pos.mpr (by linarith [norm_nonneg R])
    obtain ⟨w, ⟨i, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hcl (‖R‖ + 1)⁻¹ hε
    rw [dist_eq_norm] at hw
    let δi : lp (fun _ : ι ↦ ℂ) 2 := lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ)
    have hmem := MeasureTheory.lpDiagonalOp_single_mem Λ i 1
    have hleft := LinearPMap.resolvent_smul_sub_apply hz ⟨δi, hmem⟩
    rw [MeasureTheory.lpDiagonalOp_single Λ i 1, ← sub_smul] at hleft
    have hnormδ : ‖δi‖ = 1 := by simp [δi, lp.norm_single]
    have hge : (1 : ℝ) ≤ ‖R‖ * ‖z - Λ i‖ := calc
      (1 : ℝ) = ‖δi‖ := hnormδ.symm
      _ = ‖R ((z - Λ i) • δi)‖ := by rw [hleft]
      _ ≤ ‖R‖ * ‖(z - Λ i) • δi‖ := R.le_opNorm _
      _ = ‖R‖ * ‖z - Λ i‖ := by rw [norm_smul, hnormδ, mul_one]
    have hlt : ‖R‖ * ‖z - Λ i‖ < 1 := calc
      ‖R‖ * ‖z - Λ i‖ ≤ (‖R‖ + 1) * ‖z - Λ i‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖R‖ + 1) * (‖R‖ + 1)⁻¹ := mul_lt_mul_of_pos_left hw (by linarith [norm_nonneg R])
      _ = 1 := mul_inv_cancel₀ (by linarith [norm_nonneg R])
    linarith
  · intro hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hz
    have hdist : ∀ i : ι, δ ≤ ‖z - Λ i‖ := fun i ↦ by
      by_contra! hlt
      exact hball (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]) (subset_closure ⟨i, rfl⟩)
    obtain ⟨_, hR, _⟩ := lpDiagonalOp_isResolventAt_of_dist Λ hδ hdist
    exact hR.mem_resolventSet

/-- The spectrum of any (possibly unbounded, complex) diagonal operator `lpDiagonalOp Λ` equals
`closure (Set.range Λ)`. -/
theorem spectrum_lpDiagonalOp {ι : Type*} (Λ : ι → ℂ) :
    (MeasureTheory.lpDiagonalOp Λ).spectrum = closure (Set.range Λ) := by
  ext z; rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_lpDiagonalOp_iff, not_not]

/-- The point spectrum of any diagonal operator `lpDiagonalOp Λ` equals `Set.range Λ`. -/
theorem pointSpectrum_lpDiagonalOp {ι : Type*} (Λ : ι → ℂ) :
    (MeasureTheory.lpDiagonalOp Λ).pointSpectrum = Set.range Λ := by
  classical
  ext z; rw [LinearPMap.mem_pointSpectrum_iff]
  constructor
  · rintro ⟨x, hx0, hAx⟩
    have hex : ∃ i : ι, (x : lp (fun _ : ι ↦ ℂ) 2) i ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (lp.ext (funext h))
    obtain ⟨i, hi⟩ := hex
    have hcoord := congrArg (fun u : lp (fun _ : ι ↦ ℂ) 2 ↦ u i) hAx
    simp only [MeasureTheory.lpDiagonalOp_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at hcoord
    exact ⟨i, mul_right_cancel₀ hi hcoord⟩
  · rintro ⟨i, rfl⟩
    let δi : lp (fun _ : ι ↦ ℂ) 2 := lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ)
    refine ⟨⟨δi, MeasureTheory.lpDiagonalOp_single_mem Λ i 1⟩, fun h0 ↦ ?_,
      MeasureTheory.lpDiagonalOp_single Λ i 1⟩
    have h1 : (1 : ℝ) = 0 := by simpa [δi, lp.norm_single] using congrArg norm h0
    norm_num at h1

/-- Spectrum of a real-valued diagonal operator as the image of `closure (Set.range r)` in `ℂ`. -/
theorem spectrum_lpDiagonalOp_ofReal {ι : Type*} (r : ι → ℝ) :
    (MeasureTheory.lpDiagonalOp (fun i ↦ (r i : ℂ))).spectrum =
      Complex.ofReal '' closure (Set.range r) := by
  rw [spectrum_lpDiagonalOp]
  have hrange : Set.range (fun i : ι ↦ (r i : ℂ)) = Complex.ofReal '' Set.range r := by
    ext z; simp [Set.mem_image, Set.mem_range]
  rw [hrange, Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq]

/-- Real slice of the spectrum of a real-valued diagonal operator equals `closure (Set.range r)`. -/
theorem realSpectrum_lpDiagonalOp_ofReal {ι : Type*} (r : ι → ℝ) :
    {t : ℝ | (t : ℂ) ∈ (MeasureTheory.lpDiagonalOp (fun i ↦ (r i : ℂ))).spectrum} =
      closure (Set.range r) := by
  ext t
  simp only [Set.mem_ofPred_eq, spectrum_lpDiagonalOp_ofReal, Set.mem_image]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ (Complex.ofReal_injective hst) ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩

/-- Real point spectrum of a real-valued diagonal operator equals `Set.range r`. -/
theorem realPointSpectrum_lpDiagonalOp_ofReal {ι : Type*} (r : ι → ℝ) :
    (MeasureTheory.lpDiagonalOp (fun i ↦ (r i : ℂ))).realPointSpectrum = Set.range r := by
  ext t; rw [LinearPMap.mem_realPointSpectrum_iff, pointSpectrum_lpDiagonalOp]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Complex.ofReal_injective hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, congrArg _ hi⟩⟩

private theorem isResolventAt_of_sim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H₁ H₂ : E →ₗ.[ℂ] E} (Q : E ≃L[ℂ] E)
    (hdom : ∀ x : E, x ∈ H₂.domain ↔ Q x ∈ H₁.domain)
    (hinter : ∀ x : H₂.domain, H₁ ⟨Q x, (hdom x).mp x.2⟩ = Q (H₂ x))
    {z : ℂ} {R : E →L[ℂ] E} (hR : H₂.IsResolventAt z R) :
    H₁.IsResolventAt z (Q.toContinuousLinearMap.comp (R.comp Q.symm.toContinuousLinearMap)) := by
  have hmem : ∀ y : E, Q (R (Q.symm y)) ∈ H₁.domain := fun y ↦ (hdom _).mp (hR.mem_domain _)
  refine ⟨hmem, fun y ↦ ?_, fun y ↦ ?_⟩
  · change z • Q (R (Q.symm y)) - H₁ ⟨Q (R (Q.symm y)), hmem y⟩ = y
    rw [hinter ⟨R (Q.symm y), hR.mem_domain _⟩, ← map_smul, ← map_sub,
      hR.smul_sub_apply (Q.symm y), Q.apply_symm_apply]
  · have hxmem : Q.symm (y : E) ∈ H₂.domain :=
      (hdom (Q.symm (y : E))).mpr (by simpa only [Q.apply_symm_apply] using y.2)
    have hHy : H₁ y = Q (H₂ ⟨Q.symm (y : E), hxmem⟩) :=
      (congrArg H₁ (Subtype.ext (Q.apply_symm_apply _).symm)).trans
        (hinter ⟨Q.symm (y : E), hxmem⟩)
    change Q (R (Q.symm (z • (y : E) - H₁ y))) = (y : E)
    rw [hHy, map_sub, map_smul, Q.symm_apply_apply,
      hR.apply_smul_sub ⟨Q.symm (y : E), hxmem⟩, Q.apply_symm_apply]

/-- Similarity invariance of `LinearPMap.resolventSet` under a bounded linear equivalence `Q`
preserving domains and intertwining `H₂` with `H₁`. -/
theorem resolventSet_eq_of_sim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H₁ H₂ : E →ₗ.[ℂ] E} (Q : E ≃L[ℂ] E)
    (hdom : ∀ x : E, x ∈ H₂.domain ↔ Q x ∈ H₁.domain)
    (hinter : ∀ x : H₂.domain, H₁ ⟨Q x, (hdom x).mp x.2⟩ = Q (H₂ x)) :
    H₁.resolventSet = H₂.resolventSet := by
  have hdom' : ∀ y : E, y ∈ H₁.domain ↔ Q.symm y ∈ H₂.domain := fun y ↦ by
    rw [hdom, Q.apply_symm_apply]
  have hinter' : ∀ y : H₁.domain, H₂ ⟨Q.symm y, (hdom' y).mp y.2⟩ = Q.symm (H₁ y) := fun y ↦ by
    have harg : H₁ y = H₁ ⟨Q (Q.symm (y : E)), (hdom _).mp ((hdom' y).mp y.2)⟩ :=
      congrArg H₁ (Subtype.ext (Q.apply_symm_apply _).symm)
    rw [harg, hinter ⟨Q.symm (y : E), (hdom' y).mp y.2⟩, Q.symm_apply_apply]
  ext z
  rw [LinearPMap.mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  exact ⟨fun ⟨_, hR⟩ ↦ ⟨_, isResolventAt_of_sim Q.symm hdom' hinter' hR⟩,
    fun ⟨_, hR⟩ ↦ ⟨_, isResolventAt_of_sim Q hdom hinter hR⟩⟩

/-- Similarity invariance of `LinearPMap.spectrum`. -/
theorem spectrum_eq_of_sim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H₁ H₂ : E →ₗ.[ℂ] E} (Q : E ≃L[ℂ] E)
    (hdom : ∀ x : E, x ∈ H₂.domain ↔ Q x ∈ H₁.domain)
    (hinter : ∀ x : H₂.domain, H₁ ⟨Q x, (hdom x).mp x.2⟩ = Q (H₂ x)) :
    H₁.spectrum = H₂.spectrum := by
  ext z
  rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_spectrum_iff,
    resolventSet_eq_of_sim Q hdom hinter]

/-- Similarity invariance of `LinearPMap.pointSpectrum`. -/
theorem pointSpectrum_eq_of_sim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H₁ H₂ : E →ₗ.[ℂ] E} (Q : E ≃L[ℂ] E)
    (hdom : ∀ x : E, x ∈ H₂.domain ↔ Q x ∈ H₁.domain)
    (hinter : ∀ x : H₂.domain, H₁ ⟨Q x, (hdom x).mp x.2⟩ = Q (H₂ x)) :
    H₁.pointSpectrum = H₂.pointSpectrum := by
  ext z; rw [LinearPMap.mem_pointSpectrum_iff, LinearPMap.mem_pointSpectrum_iff]
  constructor
  · rintro ⟨y, hy0, hHy⟩
    have hxmem : Q.symm (y : E) ∈ H₂.domain :=
      (hdom _).mpr (by simpa only [Q.apply_symm_apply] using y.2)
    refine ⟨⟨Q.symm (y : E), hxmem⟩, fun h0 ↦ hy0 ?_, ?_⟩
    · have h := congrArg Q h0; simpa only [Q.apply_symm_apply, map_zero] using h
    · have harg : H₁ y = H₁ ⟨Q (Q.symm (y : E)), (hdom _).mp hxmem⟩ :=
        congrArg H₁ (Subtype.ext (Q.apply_symm_apply _).symm)
      have h1 : z • (y : E) = Q (H₂ ⟨Q.symm (y : E), hxmem⟩) :=
        hHy.symm.trans (harg.trans (hinter ⟨Q.symm (y : E), hxmem⟩))
      simpa only [Q.symm_apply_apply, map_smul] using congrArg Q.symm h1.symm
  · rintro ⟨x, hx0, hHx⟩
    refine ⟨⟨Q (x : E), (hdom (x : E)).mp x.2⟩, fun h0 ↦ hx0 ?_, ?_⟩
    · have h := congrArg Q.symm h0; simpa only [Q.symm_apply_apply, map_zero] using h
    · rw [hinter x, hHx, map_smul]

/-- Unitary invariance of `LinearPMap.spectrum` under `LinearPMap.unitaryConj`. -/
theorem spectrum_unitaryConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).spectrum = A.spectrum :=
  spectrum_eq_of_sim U.toContinuousLinearEquiv
    (fun x ↦ by
      simp only [LinearPMap.mem_unitaryConj_domain_iff,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, U.symm_apply_apply])
    (fun x ↦ LinearPMap.unitaryConj_apply_map U A x)

/-- Unitary invariance of `LinearPMap.pointSpectrum` under `LinearPMap.unitaryConj`. -/
theorem pointSpectrum_unitaryConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).pointSpectrum = A.pointSpectrum :=
  pointSpectrum_eq_of_sim U.toContinuousLinearEquiv
    (fun x ↦ by
      simp only [LinearPMap.mem_unitaryConj_domain_iff,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, U.symm_apply_apply])
    (fun x ↦ LinearPMap.unitaryConj_apply_map U A x)

end DiagonalAndSimSpectrum

/-! ### 3. Perturbed diagonal operator, completeness, and algebraic-to-spectral bridge -/

section PerturbedDiagOp

/-- The unbounded perturbed diagonal operator `H = T + D_p` on `ℓ²(ℤ^d)`, realized as the bounded
perturbation `T.toLinearMap +ᵥ MeasureTheory.lpDiagonalOp p` with maximal domain
`MeasureTheory.lpDiagonalOpDomain p`. -/
noncomputable def perturbedDiagPMap {d : ℕ} (T : ℓ²(d) →L[ℂ] ℓ²(d)) (p : (Fin d → ℤ) → ℂ) :
    ℓ²(d) →ₗ.[ℂ] ℓ²(d) :=
  T.toLinearMap +ᵥ MeasureTheory.lpDiagonalOp p

theorem perturbedDiagPMap_def {d : ℕ} (T : ℓ²(d) →L[ℂ] ℓ²(d)) (p : (Fin d → ℤ) → ℂ) :
    perturbedDiagPMap T p = T.toLinearMap +ᵥ MeasureTheory.lpDiagonalOp p := rfl

@[simp, grind =] theorem perturbedDiagPMap_domain {d : ℕ} (T : ℓ²(d) →L[ℂ] ℓ²(d))
    (p : (Fin d → ℤ) → ℂ) :
    (perturbedDiagPMap T p).domain = MeasureTheory.lpDiagonalOpDomain p := rfl

@[simp, grind =] theorem perturbedDiagPMap_apply {d : ℕ} (T : ℓ²(d) →L[ℂ] ℓ²(d))
    (p : (Fin d → ℤ) → ℂ) (x : (perturbedDiagPMap T p).domain) :
    perturbedDiagPMap T p x = T (x : ℓ²(d)) + MeasureTheory.lpDiagonalOp p ⟨x.1, x.2⟩ := rfl

/-- Coordinatewise action `(perturbedDiagPMap T p x) i = (T x) i + p i * x i`. -/
theorem perturbedDiagPMap_apply_coord {d : ℕ} (T : ℓ²(d) →L[ℂ] ℓ²(d))
    (p : (Fin d → ℤ) → ℂ) (x : (perturbedDiagPMap T p).domain) (i : Fin d → ℤ) :
    perturbedDiagPMap T p x i = T (x : ℓ²(d)) i + p i * (x : ℓ²(d)) i := rfl

/-- Bounded Kato-Rellich self-adjointness: if `T` is bounded self-adjoint and `p` is real-valued,
then `perturbedDiagPMap T p` is self-adjoint. -/
theorem isSelfAdjoint_perturbedDiagPMap {d : ℕ} {T : ℓ²(d) →L[ℂ] ℓ²(d)}
    {p : (Fin d → ℤ) → ℂ} (hT : IsSelfAdjoint T) (hp : ∀ i, (p i).im = 0) :
    IsSelfAdjoint (perturbedDiagPMap T p) :=
  LinearPMap.isSelfAdjoint_perturb_bounded
    ((MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff p).mpr hp) hT

/-- Neumann resolvent criterion for `perturbedDiagPMap T p`: any `z` at distance `≥ δ > ‖T‖` from
`Set.range p` belongs to `(perturbedDiagPMap T p).resolventSet`. -/
theorem mem_resolventSet_perturbedDiagPMap_of_dist {d : ℕ} {T : ℓ²(d) →L[ℂ] ℓ²(d)}
    {p : (Fin d → ℤ) → ℂ} {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hT : ‖T‖ < δ)
    (hdist : ∀ i : Fin d → ℤ, δ ≤ ‖z - p i‖) :
    z ∈ (perturbedDiagPMap T p).resolventSet := by
  obtain ⟨R₀, hR₀, hR₀_norm⟩ := lpDiagonalOp_isResolventAt_of_dist p hδ hdist
  have hTR₀_lt : ‖T.comp R₀‖ < 1 := calc
    ‖T.comp R₀‖ ≤ ‖T‖ * ‖R₀‖ := ContinuousLinearMap.opNorm_comp_le T R₀
    _ ≤ ‖T‖ * δ⁻¹ := mul_le_mul_of_nonneg_left hR₀_norm (norm_nonneg T)
    _ < δ * δ⁻¹ := mul_lt_mul_of_pos_right hT (inv_pos.mpr hδ)
    _ = 1 := mul_inv_cancel₀ hδ.ne'
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hTR₀_lt
  let Uinv : ℓ²(d) →L[ℂ] ℓ²(d) := ↑u⁻¹
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R₀.comp Uinv)
    ⟨fun y ↦ hR₀.mem_domain (Uinv y), fun y ↦ ?_, fun x ↦ ?_⟩
  · change z • R₀ (Uinv y) - (T (R₀ (Uinv y)) +
      MeasureTheory.lpDiagonalOp p ⟨R₀ (Uinv y), hR₀.mem_domain (Uinv y)⟩) = y
    have hrearr : z • R₀ (Uinv y) - (T (R₀ (Uinv y)) +
        MeasureTheory.lpDiagonalOp p ⟨R₀ (Uinv y), hR₀.mem_domain (Uinv y)⟩) =
        (z • R₀ (Uinv y) - MeasureTheory.lpDiagonalOp p ⟨R₀ (Uinv y), hR₀.mem_domain (Uinv y)⟩) -
          T (R₀ (Uinv y)) := by abel
    rw [hrearr, hR₀.smul_sub_apply (Uinv y)]
    have hmul : (1 - T.comp R₀) * Uinv = 1 := hu ▸ u.mul_inv
    exact DFunLike.congr_fun hmul y
  · set v : ℓ²(d) := z • (x : ℓ²(d)) - MeasureTheory.lpDiagonalOp p ⟨x.1, x.2⟩
    have hv : R₀ v = (x : ℓ²(d)) := hR₀.apply_smul_sub ⟨x.1, x.2⟩
    have hw : z • (x : ℓ²(d)) - perturbedDiagPMap T p x = (1 - T.comp R₀) v := by
      change z • (x : ℓ²(d)) - (T (x : ℓ²(d)) + MeasureTheory.lpDiagonalOp p ⟨x.1, x.2⟩) =
        v - T (R₀ v)
      rw [hv]; simp only [v]; abel
    rw [hw]
    change R₀ (Uinv ((1 - T.comp R₀) v)) = (x : ℓ²(d))
    have hmul : Uinv * (1 - T.comp R₀) = 1 := hu ▸ u.inv_mul
    have hv' : Uinv ((1 - T.comp R₀) v) = v := DFunLike.congr_fun hmul v
    rw [hv', hv]

/-- Pure point spectrum via a complete set of eigenfunctions on `ℓ²(ℤ^d)` (covering both normal
and non-normal operators): each `e k` is a nonzero eigenvector in `H.domain` with eigenvalue
`ev k`, and the only vector orthogonal to every `e k` is `0`. -/
def HasCompleteEigenfunctions {d : ℕ} (H : ℓ²(d) →ₗ.[ℂ] ℓ²(d)) (e : (Fin d → ℤ) → ℓ²(d))
    (ev : (Fin d → ℤ) → ℂ) : Prop :=
  (∀ k, e k ≠ 0) ∧
    (∀ k, ∃ hmem : e k ∈ H.domain, H ⟨e k, hmem⟩ = ev k • e k) ∧
    (∀ φ : ℓ²(d), (∀ k, inner ℂ φ (e k) = 0) → φ = 0)

theorem hasCompleteEigenfunctions_def {d : ℕ} (H : ℓ²(d) →ₗ.[ℂ] ℓ²(d))
    (e : (Fin d → ℤ) → ℓ²(d)) (ev : (Fin d → ℤ) → ℂ) :
    HasCompleteEigenfunctions H e ev =
      ((∀ k, e k ≠ 0) ∧
        (∀ k, ∃ hmem : e k ∈ H.domain, H ⟨e k, hmem⟩ = ev k • e k) ∧
        (∀ φ : ℓ²(d), (∀ k, inner ℂ φ (e k) = 0) → φ = 0)) := rfl

@[simp, grind =] theorem hasCompleteEigenfunctions_iff {d : ℕ} (H : ℓ²(d) →ₗ.[ℂ] ℓ²(d))
    (e : (Fin d → ℤ) → ℓ²(d)) (ev : (Fin d → ℤ) → ℂ) :
    HasCompleteEigenfunctions H e ev ↔
      (∀ k, e k ≠ 0) ∧
        (∀ k, ∃ hmem : e k ∈ H.domain, H ⟨e k, hmem⟩ = ev k • e k) ∧
        (∀ φ : ℓ²(d), (∀ k, inner ℂ φ (e k) = 0) → φ = 0) := Iff.rfl

/-- Hilbert-space density equivalence: completeness of `{e k}` is equivalent to density of their
linear span in `ℓ²(ℤ^d)`. -/
theorem hasCompleteEigenfunctions_iff_topologicalClosure_span {d : ℕ} (H : ℓ²(d) →ₗ.[ℂ] ℓ²(d))
    (e : (Fin d → ℤ) → ℓ²(d)) (ev : (Fin d → ℤ) → ℂ) :
    HasCompleteEigenfunctions H e ev ↔
      (∀ k, e k ≠ 0) ∧
        (∀ k, ∃ hmem : e k ∈ H.domain, H ⟨e k, hmem⟩ = ev k • e k) ∧
        (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set K : Submodule ℂ ℓ²(d) := Submodule.span ℂ (Set.range e)
  have horth : ∀ φ : ℓ²(d), φ ∈ Kᗮ ↔ ∀ k, inner ℂ φ (e k) = 0 := fun φ ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h k ↦ inner_eq_zero_symm.mp (h (e k) (Submodule.subset_span ⟨k, rfl⟩)),
      fun h u hu ↦ Submodule.span_induction (p := fun w _ ↦ inner ℂ w φ = 0) ?_ ?_ ?_ ?_ hu⟩
    · rintro _ ⟨k, rfl⟩; exact inner_eq_zero_symm.mpr (h k)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  rw [K.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact ⟨fun h φ hφ ↦ h φ ((horth φ).mp hφ), fun h φ hφ ↦ h φ ((horth φ).mpr hφ)⟩

section Bridge

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Entrywise equivalence of `(T + diag(p' - p)) Q = -[diag(p), Q]` and
`(T Q)_{i, j} + p'_i Q_{i, j} = Q_{i, j} p_j`. -/
theorem intertwine_iff_entrywise {α₀ : ℝ} {T Q : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    {p p' : (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hT : MemSobolev B α₀ T) (hQ : MemSobolev B α₀ Q)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i)) :
    mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q ↔
      ∀ i j : Fin d → ℤ, mulMatrix T Q i j + p' i * Q i j = Q i j * p j := by
  rw [mulMatrix_add_left hα₀ hT hdiff hQ, mulMatrix_diagMatrix_left]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simp only [Pi.add_apply, Pi.neg_apply, commMatrix_diagMatrix_left] at hij
    linear_combination hij
  · intro h
    ext i j
    simp only [Pi.add_apply, Pi.neg_apply, commMatrix_diagMatrix_left]
    linear_combination h i j

/-- Forward domain-aware intertwining on `ℓ²(ℤ^d)`: if `(T + diag(p' - p)) Q = -[diag(p), Q]`
in `ℳ^{α₀}` (`α₀ > d / 2`), then `toL2CLM hα₀ hQ` carries `(lpDiagonalOp p).domain` into
`(perturbedDiagPMap (toL2CLM hα₀ hT) p').domain` and intertwines `lpDiagonalOp p` with
`perturbedDiagPMap (toL2CLM hα₀ hT) p'`. -/
theorem intertwine_perturbedDiagPMap_forward {α₀ : ℝ}
    {T Q : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {p p' : (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T) (hQ : MemSobolev B α₀ Q)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    (x : (MeasureTheory.lpDiagonalOp p).domain) :
    ∃ hmem : toL2CLM hα₀ hQ (x : ℓ²(d)) ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').domain,
      perturbedDiagPMap (toL2CLM hα₀ hT) p' ⟨toL2CLM hα₀ hQ x, hmem⟩ =
        toL2CLM hα₀ hQ (MeasureTheory.lpDiagonalOp p x) := by
  let S := T + diagMatrix fun i ↦ p' i - p i
  have hS : MemSobolev B α₀ S := hT.add hdiff
  have hneg : commMatrix (diagMatrix p) Q = -mulMatrix S Q := by rw [hinter, neg_neg]
  have hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q) :=
    hneg ▸ (memSobolev_mulMatrix hα₀ le_rfl hS hQ).neg
  have hL_eq : toL2CLM hα₀ hDQ = -((toL2CLM hα₀ hS).comp (toL2CLM hα₀ hQ)) := by
    rw [← toL2CLM_mulMatrix hα₀ hS hQ, ← toL2CLM_neg hα₀ (memSobolev_mulMatrix hα₀ le_rfl hS hQ)]
    ext u i; simp only [toL2CLM_apply]
    exact tsum_congr fun j ↦ by rw [congrFun (congrFun hneg i) j]
  have hcoord : ∀ i : Fin d → ℤ,
      p' i * (toL2CLM hα₀ hQ (x : ℓ²(d))) i =
        (toL2CLM hα₀ hQ (MeasureTheory.lpDiagonalOp p x) -
          toL2CLM hα₀ hT (toL2CLM hα₀ hQ (x : ℓ²(d)))) i := by
    intro i
    have hsum1 : Summable fun j : Fin d → ℤ ↦ p i * (Q i j * (x : ℓ²(d)) j) :=
      (summable_entry_mul_lp hα₀ hQ x i).mul_left (p i)
    have hsum2 : Summable fun j : Fin d → ℤ ↦ Q i j * (MeasureTheory.lpDiagonalOp p x) j :=
      summable_entry_mul_lp hα₀ hQ (MeasureTheory.lpDiagonalOp p x) i
    have hcomm_i : p i * (toL2CLM hα₀ hQ (x : ℓ²(d))) i -
        (toL2CLM hα₀ hQ (MeasureTheory.lpDiagonalOp p x)) i =
        (toL2CLM hα₀ hDQ (x : ℓ²(d))) i := by
      rw [toL2CLM_apply, toL2CLM_apply, toL2CLM_apply, ← tsum_mul_left, ← hsum1.tsum_sub hsum2]
      refine tsum_congr fun j ↦ ?_
      rw [MeasureTheory.lpDiagonalOp_apply, commMatrix_diagMatrix_left]; ring
    have hDQ_i : (toL2CLM hα₀ hDQ (x : ℓ²(d))) i =
        -(toL2CLM hα₀ hT (toL2CLM hα₀ hQ (x : ℓ²(d))) i +
          (p' i - p i) * (toL2CLM hα₀ hQ (x : ℓ²(d))) i) := by
      have h1 := congrArg (fun u : ℓ²(d) ↦ u i) (DFunLike.congr_fun hL_eq (x : ℓ²(d)))
      rw [neg_apply, ContinuousLinearMap.comp_apply, toL2CLM_add hα₀ hT hdiff, add_apply,
        lp.coeFn_neg, Pi.neg_apply, lp.coeFn_add, Pi.add_apply,
        toL2CLM_diagMatrix_apply hα₀ hdiff] at h1
      exact h1
    rw [lp.coeFn_sub, Pi.sub_apply]
    linear_combination hcomm_i + hDQ_i
  have hmem : toL2CLM hα₀ hQ (x : ℓ²(d)) ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').domain := by
    rw [perturbedDiagPMap_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
    have heq : (fun i : Fin d → ℤ ↦ p' i * (toL2CLM hα₀ hQ (x : ℓ²(d))) i) =
        ((toL2CLM hα₀ hQ (MeasureTheory.lpDiagonalOp p x) -
          toL2CLM hα₀ hT (toL2CLM hα₀ hQ (x : ℓ²(d))) : ℓ²(d)) : (Fin d → ℤ) → ℂ) := funext hcoord
    rw [heq]; exact lp.memℓp _
  refine ⟨hmem, ?_⟩
  ext i; rw [perturbedDiagPMap_apply_coord, hcoord i, lp.coeFn_sub, Pi.sub_apply]; ring

/-- Polynomial spatial decay of the eigenfunctions `e k = toL2CLM hα₀ hQ (lp.single 2 k 1)` from
high-regularity Sobolev control `‖Q‖_{s_loc} ≤ M`. -/
theorem norm_eigenfunction_apply_le {α₀ s_loc M : ℝ} {Q : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hQ : MemSobolev B α₀ Q) (hQs : MemSobolev B s_loc Q)
    (hQnorm : sobolevNorm B s_loc Q ≤ M) (k i : Fin d → ℤ) :
    ‖toL2CLM hα₀ hQ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ)) i‖ ≤
      M * japaneseBracket (i - k) ^ (-s_loc) := by
  rw [toL2CLM_single_apply]
  exact (norm_entry_le_sobolevNorm hQs i k).trans
    (mul_le_mul_of_nonneg_right hQnorm (Real.rpow_nonneg (japaneseBracket_nonneg _) _))

section UnitaryBridge

variable {α₀ : ℝ} {T U : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {p p' : (Fin d → ℤ) → ℂ}

/-- Exact unitary equivalence `H' = unitaryConj U (lpDiagonalOp p)` on `ℓ²(ℤ^d)` for any real
orthogonal Sobolev intertwiner `U ∈ ℳ^{α₀}` (`α₀ > d / 2`), with no boundedness assumption on
`p` or `p'`. -/
theorem perturbedDiagPMap_eq_unitaryConj (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) U = -commMatrix (diagMatrix p) U) :
    perturbedDiagPMap (toL2CLM hα₀ hT) p' =
      LinearPMap.unitaryConj (toL2UnitaryEquiv hα₀ hU hUr hUtU hUUt)
        (MeasureTheory.lpDiagonalOp p) := by
  let Ueq := toL2UnitaryEquiv hα₀ hU hUr hUtU hUUt
  have hdom_eq : (perturbedDiagPMap (toL2CLM hα₀ hT) p').domain =
      (LinearPMap.unitaryConj Ueq (MeasureTheory.lpDiagonalOp p)).domain := by
    ext y; rw [LinearPMap.mem_unitaryConj_domain_iff]
    constructor
    · intro hy
      have hy_star : y ∈ (MeasureTheory.lpDiagonalOp (star ∘ p')).domain := by
        rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
        rw [perturbedDiagPMap_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at hy
        simpa only [Function.comp_apply, norm_star] using hy
      let w : ℓ²(d) := ContinuousLinearMap.adjoint (toL2CLM hα₀ hT) y +
        MeasureTheory.lpDiagonalOp (star ∘ p') ⟨y, hy_star⟩
      have hformal : ∀ x : (MeasureTheory.lpDiagonalOp p).domain,
          inner ℂ (Ueq.symm w) (x : ℓ²(d)) =
            inner ℂ (Ueq.symm y) (MeasureTheory.lpDiagonalOp p x) := by
        intro x
        obtain ⟨hxmem, hxeq⟩ := intertwine_perturbedDiagPMap_forward hα₀ hT hU hdiff hinter x
        have hdiag_adj : inner ℂ (MeasureTheory.lpDiagonalOp (star ∘ p') ⟨y, hy_star⟩)
            (toL2CLM hα₀ hU x) =
            inner ℂ y (MeasureTheory.lpDiagonalOp p' ⟨toL2CLM hα₀ hU x, hxmem⟩) := by
          have hfa := MeasureTheory.lpDiagonalOp_isFormalAdjoint p'
            ⟨toL2CLM hα₀ hU x, hxmem⟩ ⟨y, hy_star⟩
          simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hfa).symm
        calc
          inner ℂ (Ueq.symm w) (x : ℓ²(d)) = inner ℂ w (Ueq x) := by
            rw [← Ueq.inner_map_map, Ueq.apply_symm_apply]
          _ = inner ℂ (ContinuousLinearMap.adjoint (toL2CLM hα₀ hT) y) (toL2CLM hα₀ hU x) +
                inner ℂ (MeasureTheory.lpDiagonalOp (star ∘ p') ⟨y, hy_star⟩)
                  (toL2CLM hα₀ hU x) := by
            rw [toL2UnitaryEquiv_apply, inner_add_left]
          _ = inner ℂ y (toL2CLM hα₀ hT (toL2CLM hα₀ hU x)) +
                inner ℂ y (MeasureTheory.lpDiagonalOp p' ⟨toL2CLM hα₀ hU x, hxmem⟩) := by
            rw [ContinuousLinearMap.adjoint_inner_left, hdiag_adj]
          _ = inner ℂ y (perturbedDiagPMap (toL2CLM hα₀ hT) p' ⟨toL2CLM hα₀ hU x, hxmem⟩) := by
            rw [← inner_add_right]; rfl
          _ = inner ℂ y (Ueq (MeasureTheory.lpDiagonalOp p x)) := by rw [hxeq]; rfl
          _ = inner ℂ (Ueq.symm y) (MeasureTheory.lpDiagonalOp p x) := by
            have h := Ueq.inner_map_map (Ueq.symm y) (MeasureTheory.lpDiagonalOp p x)
            rwa [Ueq.apply_symm_apply] at h
      have hadj_mem :
          Ueq.symm y ∈ (_root_.LinearPMap.adjoint (MeasureTheory.lpDiagonalOp p)).domain :=
        _root_.LinearPMap.mem_adjoint_domain_of_exists _ ⟨Ueq.symm w, hformal⟩
      rw [MeasureTheory.lpDiagonalOp_adjoint p, MeasureTheory.lpDiagonalOp_domain,
        MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at hadj_mem
      rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
      simpa only [Function.comp_apply, norm_star] using hadj_mem
    · intro hy
      obtain ⟨hmem, _⟩ := intertwine_perturbedDiagPMap_forward hα₀ hT hU hdiff hinter
        ⟨Ueq.symm y, hy⟩
      have hUinv : toL2CLM hα₀ hU (Ueq.symm y) = y := Ueq.apply_symm_apply y
      rwa [hUinv] at hmem
  refine LinearPMap.ext hdom_eq fun y hy₁ hy₂ ↦ ?_
  have hx : Ueq.symm y ∈ (MeasureTheory.lpDiagonalOp p).domain :=
    (LinearPMap.mem_unitaryConj_domain_iff (U := Ueq)).mp hy₂
  obtain ⟨hmem, heq⟩ := intertwine_perturbedDiagPMap_forward hα₀ hT hU hdiff hinter ⟨Ueq.symm y, hx⟩
  have harg : perturbedDiagPMap (toL2CLM hα₀ hT) p' ⟨y, hy₁⟩ =
      perturbedDiagPMap (toL2CLM hα₀ hT) p' ⟨toL2CLM hα₀ hU (Ueq.symm y), hmem⟩ :=
    congrArg (perturbedDiagPMap (toL2CLM hα₀ hT) p') (Subtype.ext (Ueq.apply_symm_apply y).symm)
  rw [harg, heq, LinearPMap.unitaryConj_apply]; rfl

/-- Exact spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` under a real orthogonal Sobolev
intertwiner `U ∈ ℳ^{α₀}`. -/
theorem spectrum_perturbedDiagPMap_of_unitary (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) U = -commMatrix (diagMatrix p) U) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').spectrum = closure (Set.range p) := by
  rw [perturbedDiagPMap_eq_unitaryConj hα₀ hT hU hUr hUtU hUUt hdiff hinter,
    spectrum_unitaryConj, spectrum_lpDiagonalOp]

/-- Exact point spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` under a real orthogonal
Sobolev intertwiner `U ∈ ℳ^{α₀}`. -/
theorem pointSpectrum_perturbedDiagPMap_of_unitary (hα₀ : (d : ℝ) / 2 < α₀)
    (hT : MemSobolev B α₀ T) (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) U = -commMatrix (diagMatrix p) U) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').pointSpectrum = Set.range p := by
  rw [perturbedDiagPMap_eq_unitaryConj hα₀ hT hU hUr hUtU hUUt hdiff hinter,
    pointSpectrum_unitaryConj, pointSpectrum_lpDiagonalOp]

/-- Real slice of the spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` for a real-valued
diagonal spectrum `r : (Fin d → ℤ) → ℝ` under a real orthogonal intertwiner `U`. -/
theorem realSpectrum_perturbedDiagPMap_of_unitary_ofReal {r : (Fin d → ℤ) → ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T) (hU : MemSobolev B α₀ U)
    (hUr : IsRealMatrix U) (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - (r i : ℂ)))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - (r i : ℂ)) U =
      -commMatrix (diagMatrix fun i ↦ (r i : ℂ)) U) :
    {t : ℝ | (t : ℂ) ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').spectrum} =
      closure (Set.range r) := by
  rw [perturbedDiagPMap_eq_unitaryConj hα₀ hT hU hUr hUtU hUUt hdiff hinter]
  simp only [spectrum_unitaryConj]; exact realSpectrum_lpDiagonalOp_ofReal r

/-- Self-adjointness of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` under a real orthogonal
intertwiner `U` with real eigenvalues `p`. -/
theorem isSelfAdjoint_perturbedDiagPMap_of_unitary (hα₀ : (d : ℝ) / 2 < α₀)
    (hT : MemSobolev B α₀ T) (hU : MemSobolev B α₀ U) (hUr : IsRealMatrix U)
    (hUtU : mulMatrix (transposeMatrix U) U = idMatrix d)
    (hUUt : mulMatrix U (transposeMatrix U) = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) U = -commMatrix (diagMatrix p) U)
    (hp : ∀ i, (p i).im = 0) :
    IsSelfAdjoint (perturbedDiagPMap (toL2CLM hα₀ hT) p') := by
  rw [perturbedDiagPMap_eq_unitaryConj hα₀ hT hU hUr hUtU hUUt hdiff hinter]
  exact (MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_iff p _).mpr hp

end UnitaryBridge

section InvertibleBridge

variable {α₀ : ℝ} {T Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {p p' : (Fin d → ℤ) → ℂ}

/-- Complete set of eigenfunctions `e k = toL2CLM hα₀ hQ (lp.single 2 k 1)` with eigenvalues `p k`
for `perturbedDiagPMap (toL2CLM hα₀ hT) p'` from invertible Sobolev diagonalization (valid for
possibly unbounded and non-normal operators). -/
theorem hasCompleteEigenfunctions_perturbedDiagPMap (hα₀ : (d : ℝ) / 2 < α₀)
    (hT : MemSobolev B α₀ T) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q) :
    HasCompleteEigenfunctions (perturbedDiagPMap (toL2CLM hα₀ hT) p')
      (fun k ↦ toL2CLM hα₀ hQ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ))) p := by
  let Qcle := toL2ContinuousLinearEquiv hα₀ hQ hQinv hQinvQ hQQinv
  refine ⟨fun k h0 ↦ ?_, fun k ↦ ?_, fun φ hφ ↦ ?_⟩
  · have h1 := congrArg Qcle.symm h0
    rw [map_zero] at h1
    have h2 : lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ) = 0 :=
      (Qcle.symm_apply_apply (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ))).symm.trans h1
    have hnorm : (1 : ℝ) = 0 := by simpa [lp.norm_single] using congrArg norm h2
    norm_num at hnorm
  · obtain ⟨hmem, heq⟩ := intertwine_perturbedDiagPMap_forward hα₀ hT hQ hdiff hinter
      ⟨lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ),
        MeasureTheory.lpDiagonalOp_single_mem p k 1⟩
    exact ⟨hmem, by rw [heq, MeasureTheory.lpDiagonalOp_single p k 1, map_smul]⟩
  · have hadj0 : ContinuousLinearMap.adjoint (toL2CLM hα₀ hQ) φ = 0 := by
      ext k; have hk := hφ k
      rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right, RCLike.inner_apply,
        one_mul] at hk
      have hconj : ContinuousLinearMap.adjoint (toL2CLM hα₀ hQ) φ k = 0 := by
        simpa only [starRingEnd_apply, star_star, map_zero] using congrArg (starRingEnd ℂ) hk
      rw [hconj]; rfl
    have hadj_comp :
        (ContinuousLinearMap.adjoint (toL2CLM hα₀ hQinv)).comp
          (ContinuousLinearMap.adjoint (toL2CLM hα₀ hQ)) = ContinuousLinearMap.id ℂ ℓ²(d) := by
      rw [← ContinuousLinearMap.adjoint_comp, toL2CLM_comp_eq_id hα₀ hQ hQinv hQQinv,
        ContinuousLinearMap.adjoint_id]
    have hφeq := DFunLike.congr_fun hadj_comp φ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hadj0, map_zero] at hφeq
    exact hφeq.symm

private def conjPMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃L[ℂ] E) (H : E →ₗ.[ℂ] E) : E →ₗ.[ℂ] E where
  domain := H.domain.comap Q.toLinearMap
  toFun :=
    let D := H.domain.comap Q.toLinearMap
    let p : D →ₗ[ℂ] H.domain :=
      (Q.toLinearMap.comp D.subtype).codRestrict H.domain fun x ↦ x.property
    Q.symm.toLinearMap.comp (H.toFun.comp p)

/-- Exact domain equivalence for a general (possibly non-unitary) invertible Sobolev intertwiner
`Q, Qinv ∈ ℳ^{α₀}` whenever `lpDiagonalOp p` and `perturbedDiagPMap (toL2CLM hα₀ hT) p'` share at
least one resolvent point. -/
theorem domain_iff_of_common_resolvent (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    {z : ℂ} (hz₁ : z ∈ (MeasureTheory.lpDiagonalOp p).resolventSet)
    (hz₂ : z ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').resolventSet) :
    ∀ x : ℓ²(d), x ∈ (MeasureTheory.lpDiagonalOp p).domain ↔
      toL2CLM hα₀ hQ x ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').domain := by
  let Qcle := toL2ContinuousLinearEquiv hα₀ hQ hQinv hQinvQ hQQinv
  let H := perturbedDiagPMap (toL2CLM hα₀ hT) p'
  let C := conjPMap Qcle H
  have hle : MeasureTheory.lpDiagonalOp p ≤ C := by
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨hmem, _⟩ := intertwine_perturbedDiagPMap_forward hα₀ hT hQ hdiff hinter ⟨x, hx⟩
      exact hmem
    · obtain ⟨hmem, heq⟩ := intertwine_perturbedDiagPMap_forward hα₀ hT hQ hdiff hinter x
      change MeasureTheory.lpDiagonalOp p x = Qcle.symm (H ⟨Qcle y, y.2⟩)
      have harg : H ⟨Qcle y, y.2⟩ = H ⟨toL2CLM hα₀ hQ x, hmem⟩ :=
        congrArg H (Subtype.ext (by change Qcle y = Qcle x; rw [hxy]))
      rw [harg, heq]; exact (Qcle.symm_apply_apply _).symm
  have hzC : z ∈ C.resolventSet := by
    obtain ⟨R, hR⟩ := LinearPMap.mem_resolventSet_iff.mp hz₂
    have hdomC : ∀ y : ℓ²(d), y ∈ H.domain ↔ Qcle.symm y ∈ C.domain := fun y ↦ by
      change y ∈ H.domain ↔ Qcle (Qcle.symm y) ∈ H.domain; rw [Qcle.apply_symm_apply]
    have hinterC : ∀ y : H.domain, C ⟨Qcle.symm y, (hdomC y).mp y.2⟩ = Qcle.symm (H y) := by
      intro y; change Qcle.symm (H ⟨Qcle (Qcle.symm y), _⟩) = Qcle.symm (H y)
      exact congrArg Qcle.symm (congrArg H (Subtype.ext (Qcle.apply_symm_apply _)))
    exact (isResolventAt_of_sim Qcle.symm hdomC hinterC hR).mem_resolventSet
  have heq : MeasureTheory.lpDiagonalOp p = C :=
    LinearPMap.eq_of_le_of_mem_resolventSet hle hz₁ hzC
  intro x; rw [heq]; rfl

/-- Exact spectrum under a general invertible Sobolev intertwiner `Q, Qinv` sharing a resolvent
point with `lpDiagonalOp p`. -/
theorem spectrum_perturbedDiagPMap_of_common_resolvent (hα₀ : (d : ℝ) / 2 < α₀)
    (hT : MemSobolev B α₀ T) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    {z : ℂ} (hz₁ : z ∈ (MeasureTheory.lpDiagonalOp p).resolventSet)
    (hz₂ : z ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').resolventSet) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').spectrum = closure (Set.range p) := by
  have hdom := domain_iff_of_common_resolvent hα₀ hT hQ hQinv hQinvQ hQQinv hdiff hinter hz₁ hz₂
  rw [spectrum_eq_of_sim (toL2ContinuousLinearEquiv hα₀ hQ hQinv hQinvQ hQQinv) hdom
    (fun x ↦ (intertwine_perturbedDiagPMap_forward hα₀ hT hQ hdiff hinter x).choose_spec),
    spectrum_lpDiagonalOp]

/-- Exact point spectrum under a general invertible Sobolev intertwiner `Q, Qinv` sharing a
resolvent point with `lpDiagonalOp p`. -/
theorem pointSpectrum_perturbedDiagPMap_of_common_resolvent (hα₀ : (d : ℝ) / 2 < α₀)
    (hT : MemSobolev B α₀ T) (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    {z : ℂ} (hz₁ : z ∈ (MeasureTheory.lpDiagonalOp p).resolventSet)
    (hz₂ : z ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').resolventSet) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').pointSpectrum = Set.range p := by
  have hdom := domain_iff_of_common_resolvent hα₀ hT hQ hQinv hQinvQ hQQinv hdiff hinter hz₁ hz₂
  rw [pointSpectrum_eq_of_sim (toL2ContinuousLinearEquiv hα₀ hQ hQinv hQinvQ hQQinv) hdom
    (fun x ↦ (intertwine_perturbedDiagPMap_forward hα₀ hT hQ hdiff hinter x).choose_spec),
    pointSpectrum_lpDiagonalOp]

private lemma exists_common_resolvent_of_real (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i)) (hp : ∀ i, (p i).im = 0) :
    ∃ z : ℂ, z ∈ (MeasureTheory.lpDiagonalOp p).resolventSet ∧
      z ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').resolventSet := by
  let M : ℝ := sobolevNorm B α₀ (diagMatrix fun i ↦ p' i - p i)
  let δ : ℝ := ‖toL2CLM hα₀ hT‖ + 1
  have hM0 : 0 ≤ M := sobolevNorm_nonneg _ _
  have hδ : 0 < δ := by linarith [norm_nonneg (toL2CLM hα₀ hT)]
  let z : ℂ := Complex.I * ((δ + M : ℝ) : ℂ)
  refine ⟨z, MeasureTheory.lpDiagonalOp_mem_resolventSet hp (by simp [z]; linarith),
    mem_resolventSet_perturbedDiagPMap_of_dist hδ (by simp [δ]) fun i ↦ ?_⟩
  have hdiff_i : ‖p' i - p i‖ ≤ M := by
    simpa only [diagMatrix_apply, ↓reduceIte, sub_self, japaneseBracket_zero, Real.one_rpow,
      mul_one] using norm_entry_le_sobolevNorm hdiff i i
  have him_p' : (p' i).im ≤ M := by
    have h1 : (p' i - p i).im = (p' i).im := by simp [hp i]
    exact (le_abs_self _).trans (h1 ▸ (Complex.abs_im_le_norm (p' i - p i)).trans hdiff_i)
  have him_z : δ ≤ (z - p' i).im := by
    simp only [z, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul]
    linarith
  exact him_z.trans ((le_abs_self _).trans (Complex.abs_im_le_norm (z - p' i)))

/-- Exact spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` when `p` is real-valued (possibly
unbounded, and without requiring `Q` to be unitary). -/
theorem spectrum_perturbedDiagPMap_of_real (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    (hp : ∀ i, (p i).im = 0) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').spectrum = closure (Set.range p) := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_common_resolvent_of_real hα₀ hT hdiff hp
  exact spectrum_perturbedDiagPMap_of_common_resolvent hα₀ hT hQ hQinv hQinvQ hQQinv hdiff hinter
    hz₁ hz₂

/-- Exact point spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` when `p` is real-valued
(possibly unbounded, and without requiring `Q` to be unitary). -/
theorem pointSpectrum_perturbedDiagPMap_of_real (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    (hp : ∀ i, (p i).im = 0) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').pointSpectrum = Set.range p := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_common_resolvent_of_real hα₀ hT hdiff hp
  exact pointSpectrum_perturbedDiagPMap_of_common_resolvent hα₀ hT hQ hQinv hQinvQ hQQinv hdiff
    hinter hz₁ hz₂

private lemma exists_common_resolvent_of_bdd (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    {R : ℝ} (hp : ∀ i, ‖p i‖ ≤ R) :
    ∃ z : ℂ, z ∈ (MeasureTheory.lpDiagonalOp p).resolventSet ∧
      z ∈ (perturbedDiagPMap (toL2CLM hα₀ hT) p').resolventSet := by
  let R₀ : ℝ := max R 0
  let M : ℝ := sobolevNorm B α₀ (diagMatrix fun i ↦ p' i - p i)
  let δ : ℝ := ‖toL2CLM hα₀ hT‖ + 1
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hM0 : 0 ≤ M := sobolevNorm_nonneg _ _
  have hδ : 0 < δ := by linarith [norm_nonneg (toL2CLM hα₀ hT)]
  let z : ℂ := ((R₀ + M + δ : ℝ) : ℂ)
  have hz_norm : ‖z‖ = R₀ + M + δ := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R₀ + M + δ)]
  refine ⟨z, ?_, mem_resolventSet_perturbedDiagPMap_of_dist hδ (by simp [δ]) fun i ↦ ?_⟩
  · rw [mem_resolventSet_lpDiagonalOp_iff]
    intro hcl
    obtain ⟨w, ⟨i, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hcl δ hδ
    rw [dist_eq_norm] at hw
    linarith [norm_sub_norm_le z (p i), (hp i).trans (le_max_left R 0)]
  · have hdiff_i : ‖p' i - p i‖ ≤ M := by
      simpa only [diagMatrix_apply, ↓reduceIte, sub_self, japaneseBracket_zero, Real.one_rpow,
        mul_one] using norm_entry_le_sobolevNorm hdiff i i
    have hp'_le : ‖p' i‖ ≤ R₀ + M := by
      rw [show p' i = p i + (p' i - p i) by ring]
      exact (norm_add_le _ _).trans (add_le_add ((hp i).trans (le_max_left R 0)) hdiff_i)
    linarith [norm_sub_norm_le z (p' i)]

/-- Exact spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` when `p` is bounded (covering
non-normal complex potentials such as Sarnak's `exp(2π i (i · ω))`). -/
theorem spectrum_perturbedDiagPMap_of_bdd (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    {R : ℝ} (hp : ∀ i, ‖p i‖ ≤ R) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').spectrum = closure (Set.range p) := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_common_resolvent_of_bdd hα₀ hT hdiff hp
  exact spectrum_perturbedDiagPMap_of_common_resolvent hα₀ hT hQ hQinv hQinvQ hQQinv hdiff hinter
    hz₁ hz₂

/-- Exact point spectrum of `perturbedDiagPMap (toL2CLM hα₀ hT) p'` when `p` is bounded (covering
non-normal complex potentials). -/
theorem pointSpectrum_perturbedDiagPMap_of_bdd (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ T)
    (hQ : MemSobolev B α₀ Q) (hQinv : MemSobolev B α₀ Qinv)
    (hQinvQ : mulMatrix Qinv Q = idMatrix d) (hQQinv : mulMatrix Q Qinv = idMatrix d)
    (hdiff : MemSobolev B α₀ (diagMatrix fun i ↦ p' i - p i))
    (hinter : mulMatrix (T + diagMatrix fun i ↦ p' i - p i) Q = -commMatrix (diagMatrix p) Q)
    {R : ℝ} (hp : ∀ i, ‖p i‖ ≤ R) :
    (perturbedDiagPMap (toL2CLM hα₀ hT) p').pointSpectrum = Set.range p := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_common_resolvent_of_bdd hα₀ hT hdiff hp
  exact pointSpectrum_perturbedDiagPMap_of_common_resolvent hα₀ hT hQ hQinv hQinvQ hQQinv hdiff
    hinter hz₁ hz₂

end InvertibleBridge

end Bridge

end PerturbedDiagOp

/-! ### 4. Polynomial long-range hopping operator `T_φ` -/

section HoppingMatrix

/-- The long-range hopping matrix `(T_φ)_{i, j} = φ (i - j)` induced by a real hopping profile
`φ : (Fin d → ℤ) → ℝ`. -/
def hoppingMatrix {d : ℕ} (φ : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  fun i j ↦ (φ (i - j) : ℂ)

theorem hoppingMatrix_def {d : ℕ} (φ : (Fin d → ℤ) → ℝ) :
    hoppingMatrix φ = fun i j ↦ (φ (i - j) : ℂ) := rfl

@[simp, grind =] theorem hoppingMatrix_apply {d : ℕ} (φ : (Fin d → ℤ) → ℝ) (i j : Fin d → ℤ) :
    hoppingMatrix φ i j = (φ (i - j) : ℂ) := rfl

/-- Real scaling of the hopping profile corresponds to complex scalar multiplication of
`hoppingMatrix`. -/
theorem hoppingMatrix_smul {d : ℕ} (c : ℝ) (φ : (Fin d → ℤ) → ℝ) :
    hoppingMatrix (fun k ↦ c * φ k) = (c : ℂ) • hoppingMatrix φ := by ext i j; simp

/-- Every `k`-th diagonal sequence of `hoppingMatrix φ` is the constant sequence `φ k`. -/
theorem diagSeq_hoppingMatrix {d : ℕ} (φ : (Fin d → ℤ) → ℝ) (k i : Fin d → ℤ) :
    diagSeq (hoppingMatrix φ) k i = (φ k : ℂ) := by simp

/-- Every hopping matrix `hoppingMatrix φ` is real-valued. -/
@[simp] theorem isRealMatrix_hoppingMatrix {d : ℕ} (φ : (Fin d → ℤ) → ℝ) :
    IsRealMatrix (hoppingMatrix φ) := fun _ _ ↦ Complex.ofReal_im _

/-- `hoppingMatrix φ` is symmetric if and only if `φ` is even (`φ (-k) = φ k`). -/
@[simp, grind =] theorem isSymmMatrix_hoppingMatrix_iff {d : ℕ} (φ : (Fin d → ℤ) → ℝ) :
    IsSymmMatrix (hoppingMatrix φ) ↔ ∀ k : Fin d → ℤ, φ (-k) = φ k := by
  rw [isSymmMatrix_def]
  constructor
  · intro h k
    have h0k := congrFun (congrFun h 0) k
    simp only [transposeMatrix_apply, hoppingMatrix_apply, sub_zero, zero_sub] at h0k
    exact (Complex.ofReal_injective h0k).symm
  · intro h; ext i j
    simp only [transposeMatrix_apply, hoppingMatrix_apply]
    rw [← neg_sub i j, h (i - j)]

/-- If `φ 0 = 0`, then `hoppingMatrix φ` has zero main diagonal. -/
theorem mainDiag_hoppingMatrix_of_zero {d : ℕ} {φ : (Fin d → ℤ) → ℝ} (h0 : φ 0 = 0) :
    mainDiag (hoppingMatrix φ) = 0 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [h0]
  · simp [hij]

section HoppingSobolev

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Every hopping matrix `hoppingMatrix φ` belongs to `MemToeplitz B` for any translation-invariant
sequence Banach algebra `B`. -/
@[simp] theorem memToeplitz_hoppingMatrix (φ : (Fin d → ℤ) → ℝ) :
    MemToeplitz B (hoppingMatrix φ) := fun k ↦
  ⟨(φ k : ℂ) • (1 : B), fun i ↦ by
    rw [map_smul, map_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      diagSeq_hoppingMatrix]⟩

/-- The `k`-th diagonal element of `hoppingMatrix φ` in `B` is `(φ k : ℂ) • 1`. -/
@[simp, grind =] theorem diagElem_hoppingMatrix (φ : (Fin d → ℤ) → ℝ) (k : Fin d → ℤ) :
    diagElem B (hoppingMatrix φ) k = (φ k : ℂ) • (1 : B) :=
  diagElem_eq_of_toSeq fun i ↦ by
    rw [map_smul, map_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, diagSeq_hoppingMatrix]

/-- The `B`-norm of the `k`-th diagonal element of `hoppingMatrix φ` equals `|φ k|`. -/
theorem norm_diagElem_hoppingMatrix (φ : (Fin d → ℤ) → ℝ) (k : Fin d → ℤ) :
    ‖diagElem B (hoppingMatrix φ) k‖ = |φ k| := by
  rw [diagElem_hoppingMatrix, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Polynomial decay `|φ k| ≤ ‖k‖ ^ (-s)` for `k ≠ 0` places `hoppingMatrix φ` in `ℳ^{s'}` for
every `0 ≤ s' < s - d / 2`. -/
theorem memSobolev_hoppingMatrix_of_polyDecay {φ : (Fin d → ℤ) → ℝ} {s s' : ℝ}
    (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) (hs' : 0 ≤ s')
    (hlt : s' < s - (d : ℝ) / 2) :
    MemSobolev B s' (hoppingMatrix φ) := by
  refine ⟨hs', memToeplitz_hoppingMatrix φ, ?_⟩
  have hdom : Summable fun k : Fin d → ℤ ↦
      max 1 (|φ 0| ^ 2) * japaneseBracket k ^ (-(2 * (s - s'))) :=
    (summable_japaneseBracket_rpow_neg (by linarith)).mul_left (max 1 (|φ 0| ^ 2))
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
    (fun k ↦ ?_) hdom
  rw [norm_diagElem_hoppingMatrix]
  by_cases hk : k = 0
  · subst hk; simp only [japaneseBracket_zero, Real.one_rpow, mul_one]; exact le_max_right 1 _
  · have hsq : |φ k| ^ 2 ≤ japaneseBracket k ^ (-(2 * s)) := by
      have h1 : |φ k| ^ 2 ≤ (japaneseBracket k ^ (-s)) ^ 2 := by
        rw [japaneseBracket_eq_norm_of_ne_zero hk]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdecay k hk) 2
      rwa [← Real.rpow_natCast (japaneseBracket k ^ (-s)) 2,
        ← Real.rpow_mul (japaneseBracket_nonneg k),
        show -s * (2 : ℕ) = -(2 * s) by push_cast; ring] at h1
    have hmul := mul_le_mul_of_nonneg_right hsq
      (Real.rpow_nonneg (japaneseBracket_nonneg k) (2 * s'))
    rw [← Real.rpow_add (japaneseBracket_pos k),
      show -(2 * s) + 2 * s' = -(2 * (s - s')) by ring] at hmul
    exact hmul.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (|φ 0| ^ 2))
        (Real.rpow_nonneg (japaneseBracket_nonneg k) (-(2 * (s - s')))))

/-- Hilbert-space convolution formula `(T_φ u)_i = ∑' j, φ(i - j) u_j` for `hoppingMatrix φ`. -/
theorem toL2CLM_hoppingMatrix_apply {α₀ : ℝ} {φ : (Fin d → ℤ) → ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hT : MemSobolev B α₀ (hoppingMatrix φ))
    (u : ℓ²(d)) (i : Fin d → ℤ) :
    toL2CLM hα₀ hT u i = ∑' j : Fin d → ℤ, (φ (i - j) : ℂ) * u j := rfl

end HoppingSobolev

end HoppingMatrix

/-! ### 5. `[Nontrivial]` separation witnesses -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `HasCompleteEigenfunctions` on
`ℓ²(Fin 1 → ℤ, ℂ)`: the standard basis diagonalizes `lpDiagonalOp (i ↦ i 0)`, whereas repeating
`δ_0` gives nonzero eigenvectors that fail completeness. -/
theorem exists_hasCompleteEigenfunctions_witnesses_fin1 :
    (∃ (H : ℓ²(1) →ₗ.[ℂ] ℓ²(1)) (e : (Fin 1 → ℤ) → ℓ²(1)) (ev : (Fin 1 → ℤ) → ℂ),
      HasCompleteEigenfunctions H e ev) ∧
    (∃ (H : ℓ²(1) →ₗ.[ℂ] ℓ²(1)) (e : (Fin 1 → ℤ) → ℓ²(1)) (ev : (Fin 1 → ℤ) → ℂ),
      (∀ k, e k ≠ 0) ∧
      (∀ k, ∃ hmem : e k ∈ H.domain, H ⟨e k, hmem⟩ = ev k • e k) ∧
      ¬ HasCompleteEigenfunctions H e ev) := by
  constructor
  · let p : (Fin 1 → ℤ) → ℂ := fun i ↦ (i 0 : ℂ)
    refine ⟨MeasureTheory.lpDiagonalOp p,
      fun k ↦ lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 k (1 : ℂ), p, fun k h0 ↦ ?_,
      fun k ↦ ⟨MeasureTheory.lpDiagonalOp_single_mem p k 1,
        MeasureTheory.lpDiagonalOp_single p k 1⟩, fun φ hφ ↦ ?_⟩
    · have h1 : (1 : ℝ) = 0 := by simpa [lp.norm_single] using congrArg norm h0
      norm_num at h1
    · ext k; have hk := hφ k
      rw [lp.inner_single_right, RCLike.inner_apply, one_mul] at hk
      have hconj : φ k = 0 := by
        simpa only [starRingEnd_apply, star_star, map_zero] using congrArg (starRingEnd ℂ) hk
      rw [hconj]; rfl
  · let δ0 : ℓ²(1) := lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 0 (1 : ℂ)
    let δ1 : ℓ²(1) := lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 (fun _ ↦ 1) (1 : ℂ)
    have hδ0_ne : δ0 ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) = 0 := by simpa [δ0, lp.norm_single] using congrArg norm h0
      norm_num at h1
    have hδ1_ne : δ1 ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) = 0 := by simpa [δ1, lp.norm_single] using congrArg norm h0
      norm_num at h1
    refine ⟨MeasureTheory.lpDiagonalOp (0 : (Fin 1 → ℤ) → ℂ), fun _ ↦ δ0, 0, fun _ ↦ hδ0_ne,
      fun _ ↦ ⟨MeasureTheory.lpDiagonalOp_single_mem 0 0 1,
        MeasureTheory.lpDiagonalOp_single 0 0 1⟩, fun hcomp ↦ hδ1_ne (hcomp.2.2 δ1 fun _ ↦ ?_)⟩
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul]
    have hne : (0 : Fin 1 → ℤ) ≠ fun _ ↦ (1 : ℤ) := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    simp [δ1, lp.single_apply, hne]

/-- Positive and negative `[Nontrivial]` witnesses for `hoppingMatrix` on `Fin 1 → ℤ`: an even
inverse-square profile lies in `ℳ^1` and is real symmetric with zero diagonal, the constant `1`
profile lies in `MemToeplitz` but fails `MemSobolev`, and an asymmetric profile fails
`IsSymmMatrix`. -/
theorem exists_hoppingMatrix_witnesses_fin1 :
    (∃ φ : (Fin 1 → ℤ) → ℝ,
      MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 1 (hoppingMatrix φ) ∧
      IsRealMatrix (hoppingMatrix φ) ∧ IsSymmMatrix (hoppingMatrix φ) ∧
      mainDiag (hoppingMatrix φ) = 0) ∧
    (∃ φ : (Fin 1 → ℤ) → ℝ,
      MemToeplitz ((Fin 1 → ℤ) →ᵇ ℂ) (hoppingMatrix φ) ∧
      ¬ MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 0 (hoppingMatrix φ)) ∧
    (∃ φ : (Fin 1 → ℤ) → ℝ,
      IsRealMatrix (hoppingMatrix φ) ∧ ¬ IsSymmMatrix (hoppingMatrix φ)) := by
  refine ⟨?_, ?_, ?_⟩
  · let φ : (Fin 1 → ℤ) → ℝ := fun k ↦ if k = 0 then 0 else ‖k‖ ^ (-(2 : ℝ))
    have hmem : MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 1 (hoppingMatrix φ) :=
      memSobolev_hoppingMatrix_of_polyDecay (d := 1) (s := 2) (fun k hk ↦ by
        simp only [φ, hk, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _), le_rfl])
        zero_le_one (by norm_num)
    refine ⟨φ, hmem, isRealMatrix_hoppingMatrix φ,
      (isSymmMatrix_hoppingMatrix_iff φ).mpr fun k ↦ ?_,
      mainDiag_hoppingMatrix_of_zero (by simp [φ])⟩
    by_cases hk : k = 0
    · subst hk; simp [φ]
    · simp [φ, hk]
  · refine ⟨fun _ ↦ 1, memToeplitz_hoppingMatrix _, fun hS ↦ ?_⟩
    have hsum := hS.summable
    have h1 : ∀ k : Fin 1 → ℤ,
        ‖diagElem ((Fin 1 → ℤ) →ᵇ ℂ) (hoppingMatrix fun _ ↦ 1) k‖ ^ 2 *
          japaneseBracket k ^ (2 * (0 : ℝ)) = 1 := fun k ↦ by
      rw [norm_diagElem_hoppingMatrix]; norm_num
    simp only [h1] at hsum
    exact absurd (tendsto_nhds_unique hsum.tendsto_cofinite_zero tendsto_const_nhds) zero_ne_one
  · let φ : (Fin 1 → ℤ) → ℝ := fun k ↦ if k 0 = 1 then 1 else 0
    refine ⟨φ, isRealMatrix_hoppingMatrix φ, fun hS ↦ ?_⟩
    have heven := (isSymmMatrix_hoppingMatrix_iff φ).mp hS (fun _ ↦ 1)
    simp [φ] at heven

end Witnesses
end Papers.arxiv_2201_07405
end
