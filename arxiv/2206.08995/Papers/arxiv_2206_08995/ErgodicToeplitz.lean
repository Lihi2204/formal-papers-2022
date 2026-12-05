module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frame, Aaron Towne, "Space-time POD
   and the Hankel matrix", arXiv:2206.08995 (arXiv:2206.08995v1),
   https://arxiv.org/abs/2206.08995. Original paper copyright (c) 2022 Peter Frame, Aaron Towne,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2206_08995.DiscreteSVDAndOptimality

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ergodic Block-Toeplitz Correlation, Convergence Bounds, and Complexity Scaling

Structural symmetry and weighted POD eigendecomposition of the ergodic block-Toeplitz correlation
matrix, finite-sample failure of `Matrix.IsBlockToeplitz` for Hankel correlations, lag-pair
cardinality `m + d - 1 - lag` and stationary constant-trajectory unbiasedness, quantitative
$O((d - 1) / m)$ convergence of Hankel to Toeplitz correlations, spaced-column SVD and
Toeplitz-versus-Hankel complexity scaling ratios, and joint intended-domain non-vacuity, under
standard Lean axioms.

## Source correspondence & errata

Formalizes Sections 6.2, 7, and 8.5 of Peter Frame and Aaron Towne (`arXiv:2206.08995v1`).
In a length-`(m + d - 1)` series there are `m + d - 1 - lag` valid pairs at lag `lag` rather than
`m + d - lag` (`card_valid_lag_pairs_eq`, `toeplitzLagBlock_const`; see
`README.md#formalization-notes`, Item 3).
-/

public section
noncomputable section
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2206_08995

section StructuralProperties
variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The ergodic lag-averaged correlation matrix has block-Toeplitz structure. -/
theorem isBlockToeplitz_ergodicToeplitzCorrelation (q : ℕ → ι → 𝕜) (d m : ℕ) :
    Matrix.IsBlockToeplitz (ergodicToeplitzCorrelation q d m) := by
  rw [ergodicToeplitzCorrelation_def]; exact Matrix.isBlockToeplitz_blockToeplitz _ _

/-- At zero temporal lag, the lag-averaged spatial correlation block is Hermitian. -/
theorem conjTranspose_toeplitzLagBlock_zero (q : ℕ → ι → 𝕜) (d m : ℕ) [NeZero d] :
    (toeplitzLagBlock q d m 0)ᴴ = toeplitzLagBlock q d m 0 := by
  ext x₁ x₂
  simp only [Matrix.conjTranspose_apply, toeplitzLagBlock_apply, Fin.val_zero, Nat.sub_zero,
    Nat.add_zero, star_mul', star_sum, star_inv₀, star_natCast, star_star]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The ergodic block-Toeplitz space-time correlation matrix is Hermitian for all `d` and `m`. -/
theorem isHermitian_ergodicToeplitzCorrelation (q : ℕ → ι → 𝕜) (d m : ℕ) :
    (ergodicToeplitzCorrelation q d m).IsHermitian := by
  ext ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
  let _ : NeZero d := ⟨t₁.pos.ne'⟩
  rw [Matrix.conjTranspose_apply, ergodicToeplitzCorrelation_apply,
    ergodicToeplitzCorrelation_apply]
  rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with hlt | heq | hgt
  · simp [hlt.le, not_le.mpr hlt]
  · have hfin : t₁ = t₂ := Fin.ext heq; subst hfin
    simp only [le_refl, ↓reduceIte, sub_self, star_star]
    simpa [Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun (conjTranspose_toeplitzLagBlock_zero q d m) x₁) x₂).symm
  · simp [hgt.le, not_le.mpr hgt]

/-- At the maximum lag `d - 1` (`0 < d`), `toeplitzLagBlock` coincides with the `(0, d - 1)`
block of `sampleCorrelation (blockHankel q d m)` over the shared `m` lag-`(d - 1)` pairs. -/
theorem toeplitzLagBlock_max_lag_eq_sampleCorrelation_blockHankel (q : ℕ → ι → 𝕜) {d : ℕ}
    (hd : 0 < d) (m : ℕ) (x₁ x₂ : ι) :
    toeplitzLagBlock q d m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ x₁ x₂ =
      sampleCorrelation (blockHankel q d m)
        (⟨0, hd⟩, x₁) (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, x₂) := by
  have hlen : m + d - 1 - (d - 1) = m := by omega
  rw [toeplitzLagBlock_apply, sampleCorrelation_apply]; simp only [blockHankel_apply, zero_add]
  congr 1
  · rw [hlen]
  · refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
    simp [finCongr_apply, add_comm]

private lemma cfc_sqrt_isUnit_det {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α 𝕜} (hW : W.PosDef) : IsUnit (CFC.sqrt W).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  have hWdet : W.det = 0 := by rw [← hsq, Matrix.det_mul, hdet, mul_zero]
  exact hW.det_pos.ne' (by simp [hWdet])

private lemma exists_weighted_eigenbasis_of_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    {C W : Matrix α α 𝕜} (hC : C.IsHermitian) (hW : W.PosDef) :
    (CFC.sqrt W * C * CFC.sqrt W).IsHermitian ∧
      ∃ (Φ : Matrix α α 𝕜) (ev : α → ℝ),
        Φᴴ * W * Φ = 1 ∧ C * W * Φ = Φ * Matrix.diagonal (fun i ↦ (ev i : 𝕜)) := by
  have hS_herm : (CFC.sqrt W)ᴴ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq
  have hA : (CFC.sqrt W * C * CFC.sqrt W).IsHermitian := by
    simpa only [hS_herm] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt W) hC
  let U : Matrix α α 𝕜 := hA.eigenvectorUnitary
  let ev : α → ℝ := hA.eigenvalues
  let Φ : Matrix α α 𝕜 := (CFC.sqrt W)⁻¹ * U
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : CFC.sqrt W * C * CFC.sqrt W = U * Matrix.diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      Matrix.mul_assoc] using hA.spectral_theorem
  have hunit : IsUnit (CFC.sqrt W).det := cfc_sqrt_isUnit_det hW
  have hmul_inv : CFC.sqrt W * (CFC.sqrt W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinv_mul : (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 := Matrix.nonsing_inv_mul _ hunit
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  have hSinv : ((CFC.sqrt W)⁻¹)ᴴ = (CFC.sqrt W)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  refine ⟨hA, Φ, ev, ?_, ?_⟩
  · calc Φᴴ * W * Φ
        = Uᴴ * ((CFC.sqrt W)⁻¹)ᴴ * (CFC.sqrt W * CFC.sqrt W) * ((CFC.sqrt W)⁻¹ * U) := by
          rw [Matrix.conjTranspose_mul, hsq]
      _ = Uᴴ * ((CFC.sqrt W)⁻¹ * CFC.sqrt W) * (CFC.sqrt W * (CFC.sqrt W)⁻¹) * U := by
          rw [hSinv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one, Matrix.mul_one, hU]
  · calc C * W * Φ
        = ((CFC.sqrt W)⁻¹ * CFC.sqrt W) * C * (CFC.sqrt W * CFC.sqrt W) * ((CFC.sqrt W)⁻¹ * U) :=
          by rw [hinv_mul, Matrix.one_mul, hsq]
      _ = (CFC.sqrt W)⁻¹ * (CFC.sqrt W * C * CFC.sqrt W) *
            ((CFC.sqrt W * (CFC.sqrt W)⁻¹) * U) := by simp only [Matrix.mul_assoc]
      _ = Φ * Matrix.diagonal (fun i ↦ (ev i : 𝕜)) := by
          rw [hspec, hmul_inv, Matrix.one_mul]; simp [Φ, Matrix.mul_assoc, hU]

/-- Weighted POD eigendecomposition of `ergodicToeplitzCorrelation q d m` for positive-definite
`W`: the symmetrized matrix is Hermitian and admits a `W`-orthonormal eigenbasis `Φ`. -/
theorem ergodicToeplitz_weighted_eigendecomposition [Fintype ι] [DecidableEq ι]
    (q : ℕ → ι → 𝕜) (d m : ℕ) {W : Matrix (Fin d × ι) (Fin d × ι) 𝕜} (hW : W.PosDef) :
    (CFC.sqrt W * ergodicToeplitzCorrelation q d m * CFC.sqrt W).IsHermitian ∧
      ∃ (Φ : Matrix (Fin d × ι) (Fin d × ι) 𝕜) (ev : Fin d × ι → ℝ),
        Φᴴ * W * Φ = 1 ∧
          ergodicToeplitzCorrelation q d m * W * Φ =
            Φ * Matrix.diagonal (fun i ↦ (ev i : 𝕜)) :=
  exists_weighted_eigenbasis_of_isHermitian (isHermitian_ergodicToeplitzCorrelation q d m) hW

end StructuralProperties

section BoundaryNonToeplitz
/-- Concrete two-component real vector time series `q_t = (t + 1, 2t - 1)` witnessing boundary
effects on Hankel correlations and intended-domain non-vacuity. -/
def witnessSeries (t : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then (t : ℝ) + 1 else 2 * (t : ℝ) - 1

theorem witnessSeries_def (t : ℕ) (i : Fin 2) :
    witnessSeries t i = if i = 0 then (t : ℝ) + 1 else 2 * (t : ℝ) - 1 := by rfl

@[simp]
theorem witnessSeries_apply (t : ℕ) (i : Fin 2) :
    witnessSeries t i = if i = 0 then (t : ℝ) + 1 else 2 * (t : ℝ) - 1 := by rfl

/-- Boundary effect for `d = 2, m = 2`: block `(0, 0)` omits snapshot `2` while block `(1, 1)`
includes snapshot `2`, so `sampleCorrelation (blockHankel witnessSeries 2 2)` fails
`Matrix.IsBlockToeplitz`. -/
theorem not_isBlockToeplitz_sampleCorrelation_blockHankel :
    (∀ x₁ x₂ : Fin 2,
      sampleCorrelation (blockHankel witnessSeries 2 2) (0, x₁) (0, x₂) =
        (2 : ℝ)⁻¹ * (witnessSeries 0 x₁ * witnessSeries 0 x₂ +
          witnessSeries 1 x₁ * witnessSeries 1 x₂)) ∧
    (∀ x₁ x₂ : Fin 2,
      sampleCorrelation (blockHankel witnessSeries 2 2) (1, x₁) (1, x₂) =
        (2 : ℝ)⁻¹ * (witnessSeries 1 x₁ * witnessSeries 1 x₂ +
          witnessSeries 2 x₁ * witnessSeries 2 x₂)) ∧
    ¬ Matrix.IsBlockToeplitz (sampleCorrelation (blockHankel witnessSeries 2 2)) := by
  refine ⟨fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun hBT ↦ ?_⟩
  · simp only [sampleCorrelation_apply, blockHankel_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, zero_add, star_trivial, Nat.cast_ofNat]
  · simp only [sampleCorrelation_apply, blockHankel_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, add_zero, star_trivial, Nat.cast_ofNat]
  · have hdiag := (Matrix.isBlockToeplitz_iff.mp hBT) 0 0 1 1 0 0 (by decide)
    simp [sampleCorrelation_apply, Fin.sum_univ_two] at hdiag; norm_num at hdiag
end BoundaryNonToeplitz

section LagPairCardinalityAndStationaryBias
/-- In a length-`(m + d - 1)` series (`0 < m`), the indices `k` with `k + lag < m + d - 1` have
cardinality `m + d - 1 - lag`, which is strictly distinct from `m + d - lag`. -/
theorem card_valid_lag_pairs_eq {d m : ℕ} (hm : 0 < m) (lag : Fin d) :
    (Finset.univ.filter fun k : Fin (m + d - 1) ↦ k.val + lag.val < m + d - 1).card =
      m + d - 1 - lag.val ∧
    m + d - 1 - lag.val ≠ m + d - lag.val := by
  let emb : Fin (m + d - 1 - lag.val) ↪ Fin (m + d - 1) :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩,
      fun _ _ h ↦ Fin.ext (by simpa using h)⟩
  have hmap : Finset.univ.map emb =
      Finset.univ.filter fun k : Fin (m + d - 1) ↦ k.val + lag.val < m + d - 1 := by
    ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨i, hi_eq⟩ ↦ ?_, fun hk ↦ ⟨⟨k.val, by omega⟩, rfl⟩⟩
    subst hi_eq; have hik : (emb i).val = i.val := rfl; have hi := i.isLt; omega
  refine ⟨?_, by omega⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- On a constant trajectory `fun _ ↦ v` (`0 < m`), `toeplitzLagBlock` recovers the exact outer
product `v x₁ * star (v x₂)`, whereas dividing those `m + d - 1 - lag` terms by `m + d - lag`
yields a strictly biased matrix whenever `v ≠ 0`. -/
theorem toeplitzLagBlock_const {𝕜 ι : Type*} [RCLike 𝕜] {d m : ℕ} (hm : 0 < m)
    (lag : Fin d) (v : ι → 𝕜) :
    toeplitzLagBlock (fun _ ↦ v) d m lag = Matrix.of (fun x₁ x₂ ↦ v x₁ * star (v x₂)) ∧
      (v ≠ 0 →
        (((m + d - lag.val : ℕ) : 𝕜)⁻¹) •
            (∑ _k : Fin (m + d - 1 - lag.val),
              Matrix.of (fun x₁ x₂ ↦ v x₁ * star (v x₂))) ≠
          Matrix.of (fun x₁ x₂ ↦ v x₁ * star (v x₂))) := by
  have hlag : lag.val < d := lag.isLt
  have hne_valid : ((m + d - 1 - lag.val : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne_lit : ((m + d - lag.val : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, fun hv h_eq ↦ ?_⟩
  · ext x₁ x₂; rw [toeplitzLagBlock_apply]
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hne_valid]
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    have hxx : v x * star (v x) ≠ 0 := mul_ne_zero hx (star_ne_zero.mpr hx)
    have hentry := congr_fun (congr_fun h_eq x) x
    simp only [Matrix.smul_apply, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at hentry
    rw [← mul_assoc] at hentry
    have hscalar : ((m + d - lag.val : ℕ) : 𝕜)⁻¹ * ((m + d - 1 - lag.val : ℕ) : 𝕜) = 1 :=
      mul_right_cancel₀ hxx (hentry.trans (one_mul (v x * star (v x))).symm)
    have hcast : ((m + d - 1 - lag.val : ℕ) : 𝕜) = ((m + d - lag.val : ℕ) : 𝕜) := by
      calc ((m + d - 1 - lag.val : ℕ) : 𝕜)
          = ((m + d - lag.val : ℕ) : 𝕜) *
              (((m + d - lag.val : ℕ) : 𝕜)⁻¹ * ((m + d - 1 - lag.val : ℕ) : 𝕜)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne_lit, one_mul]
        _ = ((m + d - lag.val : ℕ) : 𝕜) := by rw [hscalar, mul_one]
    have hnat : m + d - 1 - lag.val = m + d - lag.val := Nat.cast_injective hcast
    omega

end LagPairCardinalityAndStationaryBias

section ConvergenceBounds

/-- For `0 < m` and `lag : Fin d`, the Hankel-to-Toeplitz sample-count ratio lies in
`(m / (m + d), 1]`. -/
theorem sample_count_ratio_bounds {d m : ℕ} (hm : 0 < m) (lag : Fin d) :
    (m : ℝ) / (m + d : ℝ) < (m : ℝ) / ((m + d - 1 - lag.val : ℕ) : ℝ) ∧
      (m : ℝ) / ((m + d - 1 - lag.val : ℕ) : ℝ) ≤ 1 := by
  have hlag : lag.val < d := lag.isLt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hvalid_pos : (0 : ℝ) < ((m + d - 1 - lag.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((m + d - 1 - lag.val : ℕ) : ℝ) < (m : ℝ) + (d : ℝ) := by
    exact_mod_cast (show m + d - 1 - lag.val < m + d by omega)
  have hle : (m : ℝ) ≤ ((m + d - 1 - lag.val : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ m + d - 1 - lag.val by omega)
  exact ⟨div_lt_div_of_pos_left hm_pos hvalid_pos hlt, (div_le_one hvalid_pos).mpr hle⟩

private lemma ergodicToeplitz_apply_of_le {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) {d : ℕ}
    (m : ℕ) {t₁ t₂ : Fin d} (hle : (t₁ : ℕ) ≤ t₂) (x₁ x₂ : ι) :
    ergodicToeplitzCorrelation q d m (t₁, x₁) (t₂, x₂) =
      toeplitzLagBlock q d m ⟨t₂.val - t₁.val, by omega⟩ x₁ x₂ := by
  let _ : NeZero d := ⟨t₁.pos.ne'⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hfin : t₁ = t₂ := Fin.ext heq; subst hfin
    rw [ergodicToeplitzCorrelation_apply]
    simp only [le_refl, ↓reduceIte, sub_self, Nat.sub_self]
    simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (conjTranspose_toeplitzLagBlock_zero q d m) x₁) x₂
  · have hnle : ¬ (t₂ : ℕ) ≤ t₁ := not_le.mpr hlt
    rw [ergodicToeplitzCorrelation_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnle]
    let lag : Fin d := ⟨t₂.val - t₁.val, by omega⟩
    have hadd : lag + t₁ = t₂ := by
      ext; simp only [Fin.add_def, lag]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show t₂ - t₁ = lag by rw [← hadd, add_sub_cancel_right]]

private lemma norm_ergodicToeplitz_sub_hankel_le_of_le {𝕜 ι : Type*} [RCLike 𝕜]
    (q : ℕ → ι → 𝕜) {d m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ k < m + d - 1, ∀ x : ι, ‖q k x‖ ≤ M) {t₁ t₂ : Fin d} (hle : (t₁ : ℕ) ≤ t₂)
    (x₁ x₂ : ι) :
    ‖ergodicToeplitzCorrelation q d m (t₁, x₁) (t₂, x₂) -
        sampleCorrelation (blockHankel q d m) (t₁, x₁) (t₂, x₂)‖ ≤
      2 * M ^ 2 * (((d - 1 : ℕ) : ℝ) / (m : ℝ)) := by
  have hd : 0 < d := t₁.pos
  let lagNat : ℕ := t₂.val - t₁.val
  let L : ℕ := m + d - 1 - lagNat
  let r : ℕ := L - m
  have hL_eq : L = m + r := by omega
  have hr_le : r ≤ d - 1 := by omega
  have hL_pos : 0 < L := by omega
  let a : ℕ → 𝕜 := fun k ↦ q k x₁ * star (q (k + lagNat) x₂)
  have ha_bound : ∀ k ∈ Finset.range L, ‖a k‖ ≤ M ^ 2 := fun k hk ↦ by
    have hk_lt : k < L := Finset.mem_range.mp hk
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (hq k (by omega) x₁) (hq (k + lagNat) (by omega) x₂) (norm_nonneg _) hM
  let S : Finset ℕ := (Finset.range m).map ⟨fun j ↦ t₁.val + j, add_right_injective t₁.val⟩
  have hS_sub : S ⊆ Finset.range L := fun k hk ↦ by
    simp only [S, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hk
    rcases hk with ⟨j, hj_lt, rfl⟩; exact Finset.mem_range.mpr (by omega)
  let R : Finset ℕ := Finset.range L \ S
  have hcard_split : ∑ _k ∈ R, (1 : ℕ) + ∑ _k ∈ S, (1 : ℕ) = ∑ _k ∈ Finset.range L, (1 : ℕ) :=
    Finset.sum_sdiff hS_sub
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range, S,
    Finset.card_map] at hcard_split
  have hR_card : R.card = r := by omega
  have hT_eq : ergodicToeplitzCorrelation q d m (t₁, x₁) (t₂, x₂) =
      (L : 𝕜)⁻¹ * (∑ k ∈ R, a k + ∑ k ∈ S, a k) := by
    rw [ergodicToeplitz_apply_of_le q m hle x₁ x₂, toeplitzLagBlock_apply]
    change (L : 𝕜)⁻¹ * ∑ k : Fin L, a k.val = _
    rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_sdiff hS_sub]
  have hH_eq : sampleCorrelation (blockHankel q d m) (t₁, x₁) (t₂, x₂) =
      (m : 𝕜)⁻¹ * ∑ k ∈ S, a k := by
    rw [sampleCorrelation_apply]; simp only [blockHankel_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ q (t₁.val + j) x₁ * star (q (t₂.val + j) x₂))]
    dsimp only [S]; rw [Finset.sum_map]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, show t₂.val + j = (t₁.val + j) + lagNat by omega]
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hL_ne : (L : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hL_cast : (L : 𝕜) = (m : 𝕜) + (r : 𝕜) := by exact_mod_cast hL_eq
  have halg : (L : 𝕜)⁻¹ * (∑ k ∈ R, a k + ∑ k ∈ S, a k) - (m : 𝕜)⁻¹ * ∑ k ∈ S, a k =
      (L : 𝕜)⁻¹ * ∑ k ∈ R, a k - ((r : 𝕜) / ((L : 𝕜) * (m : 𝕜))) * ∑ k ∈ S, a k := by
    rw [hL_cast]
    field_simp [hm_ne, show (m : 𝕜) + (r : 𝕜) ≠ 0 by rw [← hL_cast]; exact hL_ne]; ring
  have hnorm_R : ‖∑ k ∈ R, a k‖ ≤ (r : ℝ) * M ^ 2 := by
    calc ‖∑ k ∈ R, a k‖ ≤ ∑ k ∈ R, ‖a k‖ := norm_sum_le R a
      _ ≤ ∑ _k ∈ R, M ^ 2 := Finset.sum_le_sum fun k hk ↦ ha_bound k (Finset.sdiff_subset hk)
      _ = (r : ℝ) * M ^ 2 := by simp [Finset.sum_const, hR_card, nsmul_eq_mul]
  have hnorm_S : ‖∑ k ∈ S, a k‖ ≤ (m : ℝ) * M ^ 2 := by
    calc ‖∑ k ∈ S, a k‖ ≤ ∑ k ∈ S, ‖a k‖ := norm_sum_le S a
      _ ≤ ∑ _k ∈ S, M ^ 2 := Finset.sum_le_sum fun k hk ↦ ha_bound k (hS_sub hk)
      _ = (m : ℝ) * M ^ 2 := by simp [S, Finset.sum_const, nsmul_eq_mul]
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hm_le_L : (m : ℝ) ≤ L := by exact_mod_cast (show m ≤ L by omega)
  have hr_le_d : (r : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
  rw [hT_eq, hH_eq, halg]
  calc ‖(L : 𝕜)⁻¹ * ∑ k ∈ R, a k - ((r : 𝕜) / ((L : 𝕜) * (m : 𝕜))) * ∑ k ∈ S, a k‖
      ≤ ‖(L : 𝕜)⁻¹ * ∑ k ∈ R, a k‖ +
          ‖((r : 𝕜) / ((L : 𝕜) * (m : 𝕜))) * ∑ k ∈ S, a k‖ := norm_sub_le _ _
    _ = (L : ℝ)⁻¹ * ‖∑ k ∈ R, a k‖ +
          ((r : ℝ) / ((L : ℝ) * (m : ℝ))) * ‖∑ k ∈ S, a k‖ := by
        simp [norm_mul, norm_div, norm_inv]
    _ ≤ (L : ℝ)⁻¹ * ((r : ℝ) * M ^ 2) +
          ((r : ℝ) / ((L : ℝ) * (m : ℝ))) * ((m : ℝ) * M ^ 2) := by gcongr
    _ = (2 * M ^ 2 * (r : ℝ)) / (L : ℝ) := by field_simp [hm_rpos.ne', hL_rpos.ne']; ring
    _ ≤ (2 * M ^ 2 * (r : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_rpos hm_le_L
    _ = 2 * M ^ 2 * ((r : ℝ) / (m : ℝ)) := by ring
    _ ≤ 2 * M ^ 2 * (((d - 1 : ℕ) : ℝ) / (m : ℝ)) := by gcongr

/-- Quantitative entrywise bound: if every snapshot `q k` (`k < m + d - 1`, `0 < m`) is bounded
entrywise by `M`, `ergodicToeplitzCorrelation q d m` and `sampleCorrelation (blockHankel q d m)`
differ entrywise by at most `2 * M ^ 2 * ((d - 1) / m)`. -/
theorem norm_ergodicToeplitz_sub_sampleCorrelation_blockHankel_le {𝕜 ι : Type*} [RCLike 𝕜]
    (q : ℕ → ι → 𝕜) {d m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ k < m + d - 1, ∀ x : ι, ‖q k x‖ ≤ M) (t₁ t₂ : Fin d) (x₁ x₂ : ι) :
    ‖ergodicToeplitzCorrelation q d m (t₁, x₁) (t₂, x₂) -
        sampleCorrelation (blockHankel q d m) (t₁, x₁) (t₂, x₂)‖ ≤
      2 * M ^ 2 * (((d - 1 : ℕ) : ℝ) / (m : ℝ)) := by
  rcases le_total (t₁ : ℕ) (t₂ : ℕ) with hle | hge
  · exact norm_ergodicToeplitz_sub_hankel_le_of_le q hm hM hq hle x₁ x₂
  · have hT_herm :=
      congr_fun (congr_fun (isHermitian_ergodicToeplitzCorrelation q d m).eq (t₁, x₁)) (t₂, x₂)
    have hH_herm :=
      congr_fun (congr_fun (isHermitian_sampleCorrelation (blockHankel q d m)).eq (t₁, x₁))
        (t₂, x₂)
    simp only [Matrix.conjTranspose_apply] at hT_herm hH_herm
    rw [← hT_herm, ← hH_herm, ← star_sub, norm_star]
    exact norm_ergodicToeplitz_sub_hankel_le_of_le q hm hM hq hge x₂ x₁

/-- For fixed `M` and `d`, the discrepancy bound `2 * M ^ 2 * ((d - 1) / m)` tends to `0`. -/
theorem tendsto_ergodicToeplitz_bound_atTop (M : ℝ) (d : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ 2 * M ^ 2 * (((d - 1 : ℕ) : ℝ) / (m : ℝ)))
      Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ ((d - 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := 2 * M ^ 2)).mul hdiv

/-- For any uniformly bounded trajectory `q`, the entrywise difference between
`ergodicToeplitzCorrelation q d m` and `sampleCorrelation (blockHankel q d m)` tends to `0`. -/
theorem tendsto_ergodicToeplitz_sub_sampleCorrelation_blockHankel {𝕜 ι : Type*} [RCLike 𝕜]
    (q : ℕ → ι → 𝕜) (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ k : ℕ, ∀ x : ι, ‖q k x‖ ≤ M)
    (t₁ t₂ : Fin d) (x₁ x₂ : ι) :
    Filter.Tendsto
      (fun m : ℕ ↦
        ergodicToeplitzCorrelation q d m (t₁, x₁) (t₂, x₂) -
          sampleCorrelation (blockHankel q d m) (t₁, x₁) (t₂, x₂))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_ergodicToeplitz_bound_atTop M d)
  exact Filter.eventually_atTop.mpr ⟨1, fun m hm ↦
    norm_ergodicToeplitz_sub_sampleCorrelation_blockHankel_le q hm hM
      (fun k _ x ↦ hq k x) t₁ t₂ x₁ x₂⟩
end ConvergenceBounds

section ComplexityScaling
/-- Leading-order SVD cost model `rows * cols * min rows cols`. -/
def svdLeadingCost (rows cols : ℝ) : ℝ := rows * cols * min rows cols

theorem svdLeadingCost_def (rows cols : ℝ) :
    svdLeadingCost rows cols = rows * cols * min rows cols := by rfl

/-- Leading-order pass cost `(m + d) * d * N ^ 2` for assembling all `d` Toeplitz lag blocks. -/
def toeplitzAssemblyCost (N d m : ℝ) : ℝ := (m + d) * d * N ^ 2

theorem toeplitzAssemblyCost_def (N d m : ℝ) :
    toeplitzAssemblyCost N d m = (m + d) * d * N ^ 2 := by rfl

/-- Leading-order dense eigendecomposition cost `(N * d) ^ 3` of an `(N * d) × (N * d)` matrix. -/
def toeplitzEigCost (N d : ℝ) : ℝ := (N * d) ^ 3

theorem toeplitzEigCost_def (N d : ℝ) : toeplitzEigCost N d = (N * d) ^ 3 := by rfl

/-- Spaced-column SVD speedup in the tall-matrix regime (`s * m ≤ N * d`, `1 ≤ s`, `0 ≤ m`). -/
theorem svdLeadingCost_spaced_tall (N d m s : ℝ) (hm : 0 ≤ m) (hs : 1 ≤ s)
    (htall : s * m ≤ N * d) :
    svdLeadingCost (N * d) (s * m) = s ^ 2 * svdLeadingCost (N * d) m := by
  have hm_le_Nd : m ≤ N * d := (le_mul_of_one_le_left hm hs).trans htall
  rw [svdLeadingCost_def, svdLeadingCost_def, min_eq_right htall, min_eq_right hm_le_Nd]; ring

/-- Spaced-column SVD speedup in the wide regime (`N * d ≤ m`, `1 ≤ s`, `0 ≤ N`, `0 ≤ d`). -/
theorem svdLeadingCost_spaced_wide (N d m s : ℝ) (hN : 0 ≤ N) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hwide : N * d ≤ m) :
    svdLeadingCost (N * d) (s * m) = s * svdLeadingCost (N * d) m := by
  have hwide_sm : N * d ≤ s * m :=
    hwide.trans (le_mul_of_one_le_left ((mul_nonneg hN hd).trans hwide) hs)
  rw [svdLeadingCost_def, svdLeadingCost_def, min_eq_left hwide_sm, min_eq_left hwide]; ring

/-- Toeplitz-to-Hankel complexity scaling ratios in the wide-Hankel regime (`N * d < m`). -/
theorem toeplitz_vs_hankel_scaling_wide (N d m : ℝ) (hN : 0 < N) (hd : 0 < d) (hm : 0 < m)
    (hwide : N * d < m) :
    svdLeadingCost (N * d) m = N ^ 2 * d ^ 2 * m ∧
      max (m * d * N ^ 2) (toeplitzEigCost N d) / svdLeadingCost (N * d) m =
        max (1 / d) (N * d / m) ∧
      toeplitzAssemblyCost N d m / svdLeadingCost (N * d) m = 1 / d + 1 / m ∧
      (1 < d → max (1 / d) (N * d / m) < 1) := by
  have hsvd : svdLeadingCost (N * d) m = N ^ 2 * d ^ 2 * m := by
    rw [svdLeadingCost_def, min_eq_left hwide.le]; ring
  have hsvd_pos : 0 < N ^ 2 * d ^ 2 * m := by positivity
  refine ⟨hsvd, ?_, ?_, fun hd1 ↦ max_lt ((div_lt_one hd).mpr hd1) ((div_lt_one hm).mpr hwide)⟩
  · have h1 : m * d * N ^ 2 / (N ^ 2 * d ^ 2 * m) = 1 / d := by
      field_simp [hN.ne', hd.ne', hm.ne']
    have h2 : toeplitzEigCost N d / (N ^ 2 * d ^ 2 * m) = N * d / m := by
      rw [toeplitzEigCost_def]; field_simp [hN.ne', hd.ne', hm.ne']
    rw [hsvd, ← h1, ← h2]
    rcases le_total (m * d * N ^ 2) (toeplitzEigCost N d) with hle | hge
    · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hsvd_pos.le)]
    · rw [max_eq_left hge, max_eq_left (div_le_div_of_nonneg_right hge hsvd_pos.le)]
  · rw [hsvd, toeplitzAssemblyCost_def]; field_simp [hN.ne', hd.ne', hm.ne']

/-- Toeplitz-to-Hankel complexity scaling ratios in the tall-Hankel regime (`m < N * d`,
`1 ≤ N`, `1 ≤ d`, `0 < m`). -/
theorem toeplitz_vs_hankel_scaling_tall (N d m : ℝ) (hN : 1 ≤ N) (hd : 1 ≤ d) (hm : 0 < m)
    (htall : m < N * d) :
    svdLeadingCost (N * d) m = N * d * m ^ 2 ∧
      toeplitzEigCost N d / svdLeadingCost (N * d) m = (N * d / m) ^ 2 ∧
      1 < (N * d / m) ^ 2 ∧ toeplitzAssemblyCost N d m < 2 * toeplitzEigCost N d := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hsvd : svdLeadingCost (N * d) m = N * d * m ^ 2 := by
    rw [svdLeadingCost_def, min_eq_right htall.le]; ring
  have hratio_gt : 1 < N * d / m := (one_lt_div hm).mpr htall
  have hd_le_Nd : d ≤ N * d := le_mul_of_one_le_left hd_pos.le hN
  have hmd_lt : m + d < 2 * N * d := by linarith
  refine ⟨hsvd, ?_, by nlinarith, ?_⟩
  · rw [hsvd, toeplitzEigCost_def]; field_simp [hN_pos.ne', hd_pos.ne', hm.ne']
  · rw [toeplitzAssemblyCost_def, toeplitzEigCost_def]
    calc (m + d) * d * N ^ 2 = (m + d) * (d * N ^ 2) := by ring
      _ < (2 * N * d) * (d * N ^ 2) := mul_lt_mul_of_pos_right hmd_lt (by positivity)
      _ = 2 * N ^ 3 * d ^ 2 := by ring
      _ ≤ (2 * N ^ 3 * d ^ 2) * d := le_mul_of_one_le_right (by positivity) hd
      _ = 2 * (N * d) ^ 3 := by ring

end ComplexityScaling

section NonVacuity
/-- Joint intended-domain non-vacuity witness on `witnessSeries` (`N = 2, d = 2, m = 3`) with
non-identity positive-definite spatial weight `Wx = Matrix.diagonal ![2, 5]` and space-time
weight `Wst = 1 ⊗ₖ Wx`: verifies snapshot correlation rank `2`, Hankel non-Toeplitzness,
Toeplitz symmetry, `Wst`-orthonormal POD eigenbases and reconstruction-optimal modes, and the
quantitative `2 * 5 ^ 2 * ((2 - 1) / 3)` entrywise discrepancy bound simultaneously. -/
theorem nonVacuity_ergodicToeplitz_and_weightedPOD :
    let Q_snap : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ witnessSeries j.val i
    let Wx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
    let Wst : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Wx
    Wx ≠ 1 ∧ Wx.PosDef ∧ Wst.PosDef ∧ (sampleCorrelation Q_snap).rank = 2 ∧
      ¬ Matrix.IsBlockToeplitz (sampleCorrelation (blockHankel witnessSeries 2 3)) ∧
      Matrix.IsBlockToeplitz (ergodicToeplitzCorrelation witnessSeries 2 3) ∧
      (ergodicToeplitzCorrelation witnessSeries 2 3).IsHermitian ∧
      (∃ (ψ_opt : Fin 2 → Fin 2 × Fin 2 → ℝ) (ev : Fin 2 → ℝ),
        (∀ i j : Fin 2, weightedInner Wst (ψ_opt j) (ψ_opt i) = if i = j then 1 else 0) ∧
          discretePODEnergySum Wst (blockHankel witnessSeries 2 3) ψ_opt = ∑ i : Fin 2, ev i ∧
          ∀ ψ : Fin 2 → Fin 2 × Fin 2 → ℝ,
            (∀ i j : Fin 2, weightedInner Wst (ψ j) (ψ i) = if i = j then 1 else 0) →
            meanSqReconstructionError Wst (blockHankel witnessSeries 2 3) ψ_opt ≤
              meanSqReconstructionError Wst (blockHankel witnessSeries 2 3) ψ) ∧
      (∃ (Φ_H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (ev_H : Fin 2 × Fin 2 → ℝ),
        Φ_Hᴴ * Wst * Φ_H = 1 ∧ sampleCorrelation (blockHankel witnessSeries 2 3) * Wst * Φ_H =
          Φ_H * Matrix.diagonal ev_H) ∧
      (∃ (Φ_T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (ev_T : Fin 2 × Fin 2 → ℝ),
        Φ_Tᴴ * Wst * Φ_T = 1 ∧ ergodicToeplitzCorrelation witnessSeries 2 3 * Wst * Φ_T =
          Φ_T * Matrix.diagonal ev_T) ∧
      (∀ t₁ t₂ x₁ x₂ : Fin 2,
        ‖ergodicToeplitzCorrelation witnessSeries 2 3 (t₁, x₁) (t₂, x₂) -
            sampleCorrelation (blockHankel witnessSeries 2 3) (t₁, x₁) (t₂, x₂)‖ ≤
          2 * (5 : ℝ) ^ 2 * (((2 - 1 : ℕ) : ℝ) / (3 : ℝ))) := by
  intro Q_snap Wx Wst
  have hWx_ne : Wx ≠ 1 := fun h1 ↦ by have h00 := congr_fun (congr_fun h1 0) 0; simp [Wx] at h00
  have hWx_pos : Wx.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hWst_diag : Wst = Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ (![2, 5] : Fin 2 → ℝ) p.2) := by
    ext ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
    simp only [Wst, Wx, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Prod.mk.injEq]
    by_cases ht : t₁ = t₂ <;> by_cases hx : x₁ = x₂ <;> simp [ht, hx]
  have hWst_pos : Wst.PosDef := hWst_diag ▸
    Matrix.PosDef.diagonal fun p ↦ by rcases p with ⟨_, i⟩; fin_cases i <;> norm_num
  have hrank : (sampleCorrelation Q_snap).rank = 2 := by
    have hdet : (sampleCorrelation Q_snap).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [Q_snap, sampleCorrelation_apply, Fin.sum_univ_three]; norm_num
    simpa using Matrix.rank_of_isUnit (sampleCorrelation Q_snap)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hnot_bt : ¬ Matrix.IsBlockToeplitz (sampleCorrelation (blockHankel witnessSeries 2 3)) :=
    fun hBT ↦ by
      have hdiag := (Matrix.isBlockToeplitz_iff.mp hBT) 0 0 1 1 0 0 (by decide)
      simp [sampleCorrelation_apply, Fin.sum_univ_three] at hdiag; norm_num at hdiag
  obtain ⟨ψ_opt, ev_opt, hψ_orth, _, _, hψ_sum, hψ_min⟩ :=
    meanSqReconstructionError_ge_leading_modes hWst_pos (blockHankel witnessSeries 2 3)
      (by decide : 2 ≤ Fintype.card (Fin 2 × Fin 2))
  obtain ⟨_, Φ_H, ev_H, hΦ_H_orth, hΦ_H_eig⟩ := exists_weighted_eigenbasis_of_isHermitian
    (isHermitian_sampleCorrelation (blockHankel witnessSeries 2 3)) hWst_pos
  obtain ⟨_, Φ_T, ev_T, hΦ_T_orth, hΦ_T_eig⟩ :=
    ergodicToeplitz_weighted_eigendecomposition witnessSeries 2 3 hWst_pos
  have hbound_q : ∀ k < 3 + 2 - 1, ∀ x : Fin 2, ‖witnessSeries k x‖ ≤ 5 := fun k hk x ↦ by
    interval_cases k <;> fin_cases x <;> norm_num [witnessSeries_apply]
  exact ⟨hWx_ne, hWx_pos, hWst_pos, hrank, hnot_bt,
    isBlockToeplitz_ergodicToeplitzCorrelation witnessSeries 2 3,
    isHermitian_ergodicToeplitzCorrelation witnessSeries 2 3,
    ⟨ψ_opt, ev_opt, hψ_orth, hψ_sum, hψ_min⟩,
    ⟨Φ_H, ev_H, hΦ_H_orth, by simpa using hΦ_H_eig⟩,
    ⟨Φ_T, ev_T, hΦ_T_orth, by simpa using hΦ_T_eig⟩,
    fun t₁ t₂ x₁ x₂ ↦ norm_ergodicToeplitz_sub_sampleCorrelation_blockHankel_le witnessSeries
      (by decide) (by norm_num) hbound_q t₁ t₂ x₁ x₂⟩
end NonVacuity
end Papers.arxiv_2206_08995
end
