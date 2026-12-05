module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03103.Duality
public import Papers.arxiv_2201_03103.Preliminary

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Explicit Logarithmic Seminorms of Graph Laplacians

Formalization of `arXiv:2201.03103v3` (`main.tex`, lines
1163–1299) under standard Lean axioms:

* `ergodicityCoeffLp_top_eq_sup_dist_one_col`: columnwise $\ell_1$-distance characterization of
  $\tau_\infty(\mathbf{1}_n, M)$ for arbitrary matrices $M \in \mathbb{R}^{n \times n}$.
* Theorem  (`main.tex:1163–1184`): explicit formulas for
  $\mu_{\dist, 1}(-L)$ (`logSeminorm_dist_one_neg_laplacian`), $\mu_{\dist, 2}(-L)$
  (`logSeminorm_dist_two_neg_laplacian_eq_isLeast`), and $\mu_{\dist, \infty}(-L)$
  (`logSeminorm_dist_top_neg_laplacian`).
* Corollary  (`main.tex:1286–1298`): unconditional $\ell_2$-projection
  formula (`logSeminorm_proj_two_neg_laplacian_eq_isLeast`), explicit $3 \times 3$ counterexamples
  refuting the literal $\mu_{\proj, 1}(-L)$ and $\mu_{\proj, \infty}(-L)$ formulas for unbalanced
  directed graphs (`exists_not_logSeminorm_proj_one_neg_laplacian`,
  `exists_not_logSeminorm_proj_top_neg_laplacian`), and repairs under weight balance
  $A \mathbf{1}_n = A^\top \mathbf{1}_n$ (`logSeminorm_proj_one_neg_laplacian_of_balanced`,
  `logSeminorm_proj_top_neg_laplacian_of_balanced`).
-/

public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace MatrixOrder

namespace Papers.arxiv_2201_03103

/-! ### 1. Columnwise characterization of $\tau_\infty(\mathbf{1}_n, M)$ -/

section ErgodicityTopCol

/-- For `0 < n` and any matrix $M \in \mathbb{R}^{n \times n}$,
$\tau_\infty(\mathbf{1}_n, M) = \max_j \seminorm{M e_j}{\dist, 1}$. -/
theorem ergodicityCoeffLp_top_eq_sup_dist_one_col {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ergodicityCoeffLp ∞ (onesVec n) M =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ distSeminorm 1 (Submodule.span ℝ {onesVec n}) (fun i ↦ M i j)) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  let col : Fin n → Fin n → ℝ := fun j i ↦ M i j
  have hdual : ∀ j : Fin n, distSeminorm 1 K (col j) = dualSeminorm (projSeminorm ∞ K) (col j) :=
    fun j ↦ congrArg (fun s : Seminorm ℝ (Fin n → ℝ) ↦ s (col j))
      (distSeminorm_eq_dualSeminorm_projSeminorm 1 ∞ ENNReal.HolderConjugate.one_top K)
  have hdot_orth : ∀ z : Fin n → ℝ, dotProduct (onesVec n) z = 0 ↔ z ∈ orthComplement K := by
    intro z; rw [mem_orthComplement_iff]
    refine ⟨fun hz w hw ↦ ?_, fun hz ↦ hz (onesVec n) (Submodule.subset_span (Set.mem_singleton _))⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]
  have hproj_norm : ∀ z ∈ orthComplement K, projSeminorm ∞ K z = ‖WithLp.toLp ∞ z‖ := fun z hz ↦ by
    rw [projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hz]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · obtain ⟨y, hyp, hy1, hmax⟩ := exists_isMaxOn_ergodicityCoeffLp ∞ (onesVec n) M
    have hyK : y ∈ orthComplement K := (hdot_orth y).mp hy1
    have hnyK : -y ∈ orthComplement K := (orthComplement K).neg_mem hyK
    have hy_proj : projSeminorm ∞ K y ≤ 1 := by rwa [hproj_norm y hyK]
    have hny_proj : projSeminorm ∞ K (-y) ≤ 1 := by rwa [map_neg_eq_map]
    have hyKO : y ∈ orthComplement (seminormKernel (projSeminorm ∞ K)) := by
      rwa [seminormKernel_projSeminorm]
    have hnyKO : -y ∈ orthComplement (seminormKernel (projSeminorm ∞ K)) := by
      rwa [seminormKernel_projSeminorm]
    rw [hmax, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun j ↦ ?_) (Finset.le_sup'_of_le
      (f := fun j : Fin n ↦ distSeminorm 1 K (col j)) (Finset.mem_univ ⟨0, hn⟩) (apply_nonneg _ _))
    rw [PiLp.toLp_apply, Real.norm_eq_abs]
    have hdot_j : (Mᵀ *ᵥ y) j = dotProduct (col j) y := by
      simp [mulVec, dotProduct, transpose_apply, col]
    have hndot_j : -(Mᵀ *ᵥ y) j = dotProduct (col j) (-y) := by rw [hdot_j, dotProduct_neg]
    have hle_j : |(Mᵀ *ᵥ y) j| ≤ distSeminorm 1 K (col j) := by
      rw [hdual j, abs_le]
      refine ⟨?_, hdot_j ▸ le_dualSeminorm (x := col j) hyKO hy_proj⟩
      have h := le_dualSeminorm (x := col j) hnyKO hny_proj
      rw [← hndot_j] at h; linarith
    exact hle_j.trans
      (Finset.le_sup' (fun j : Fin n ↦ distSeminorm 1 K (col j)) (Finset.mem_univ j))
  · rw [hdual j]
    obtain ⟨y, hyO, hy_proj, hy_max⟩ := exists_isMaxOn_dualSeminorm (projSeminorm ∞ K) (col j)
    rw [seminormKernel_projSeminorm] at hyO
    have hyp : ‖WithLp.toLp ∞ y‖ ≤ 1 := by rwa [← hproj_norm y hyO]
    have hy1 : dotProduct (onesVec n) y = 0 := (hdot_orth y).mpr hyO
    have hdot_eq : dotProduct (col j) y = (Mᵀ *ᵥ y) j := by
      simp [mulVec, dotProduct, transpose_apply, col]
    have hcoord : (Mᵀ *ᵥ y) j ≤ ‖WithLp.toLp ∞ (Mᵀ *ᵥ y)‖ := by
      calc (Mᵀ *ᵥ y) j ≤ |(Mᵀ *ᵥ y) j| := le_abs_self _
        _ = ‖(WithLp.toLp ∞ (Mᵀ *ᵥ y)) j‖ := by rw [PiLp.toLp_apply, Real.norm_eq_abs]
        _ ≤ ‖WithLp.toLp ∞ (Mᵀ *ᵥ y)‖ := PiLp.norm_apply_le _ j
    exact hy_max.trans_le (hdot_eq ▸ hcoord.trans (le_ergodicityCoeffLp ∞ hyp hy1))

end ErgodicityTopCol

/-! ### 2. Helpers for off-diagonal sorting, Laplacians, and small-step limits -/

section Helpers

private def succAboveEquiv {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Fin (n - 1) ≃ {i : Fin n // i ≠ j} where
  toFun k :=
    ⟨⟨if k.1 < j.1 then k.1 else k.1 + 1,
        by have hk := k.isLt; have hj := j.isLt; split_ifs <;> omega⟩,
      Fin.ne_of_val_ne (by dsimp only; split_ifs <;> omega)⟩
  invFun i :=
    ⟨if i.1.1 < j.1 then i.1.1 else i.1.1 - 1,
      by have hi := i.1.isLt; have hij := Fin.val_ne_of_ne i.2; split_ifs <;> omega⟩
  left_inv k := by ext; dsimp only; split_ifs <;> omega
  right_inv i := by
    ext; dsimp only; have hij := Fin.val_ne_of_ne i.2; split_ifs <;> omega

/-- Existence of descending off-diagonal column sortings `Fin (n - 1) ≃ {i : Fin n // i ≠ j}`
whenever `1 ≤ n`. -/
theorem exists_antitone_col_offdiag {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : (j : Fin n) → Fin (n - 1) ≃ {i : Fin n // i ≠ j},
      ∀ j : Fin n, Antitone (fun i : Fin (n - 1) ↦ A (σ j i).1 j) :=
  ⟨fun j ↦ (Tuple.sortDesc (fun k : Fin (n - 1) ↦
      A (succAboveEquiv hn j k).1 j)).trans (succAboveEquiv hn j),
    fun j ↦ Tuple.antitone_sortDesc (fun k : Fin (n - 1) ↦ A (succAboveEquiv hn j k).1 j)⟩

/-- Existence of descending off-diagonal row sortings `Fin (n - 1) ≃ {j : Fin n // j ≠ i}`
whenever `1 ≤ n`. -/
theorem exists_antitone_row_offdiag {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ τ : (i : Fin n) → Fin (n - 1) ≃ {j : Fin n // j ≠ i},
      ∀ i : Fin n, Antitone (fun j : Fin (n - 1) ↦ A i (τ i j).1) :=
  exists_antitone_col_offdiag hn Aᵀ

private def extendColPerm {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (e : Fin (n - 1) ≃ {i : Fin n // i ≠ j}) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 = 0 then j else (e ⟨i.1 - 1, by have := i.isLt; omega⟩).1
  invFun i := if h : i = j then ⟨0, by omega⟩
    else ⟨(e.symm ⟨i, h⟩).1 + 1, by have := (e.symm ⟨i, h⟩).isLt; omega⟩
  left_inv i := by
    dsimp only; by_cases h0 : i.1 = 0
    · simp [h0, Fin.ext_iff]
    · have hi := i.isLt; have hne : (e ⟨i.1 - 1, by omega⟩).1 ≠ j := (e ⟨i.1 - 1, by omega⟩).2
      simp only [h0, ↓reduceDIte, hne]
      exact Fin.ext (by dsimp only; rw [show (e.symm ⟨(e ⟨i.1 - 1, by omega⟩).1, hne⟩).1 =
        i.1 - 1 from by simp]; omega)
  right_inv i := by
    dsimp only; by_cases hij : i = j
    · simp [hij]
    · simp [hij, Nat.add_eq_zero_iff]

private lemma extendColPerm_zero {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (e : Fin (n - 1) ≃ {i : Fin n // i ≠ j}) :
    extendColPerm hn j e ⟨0, by omega⟩ = j := by simp [extendColPerm]

private lemma extendColPerm_succ {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (e : Fin (n - 1) ≃ {i : Fin n // i ≠ j}) (k : Fin (n - 1)) :
    extendColPerm hn j e ⟨k.1 + 1, by omega⟩ = (e k).1 := by simp [extendColPerm]

private lemma span_onesVec_ne_top {n : ℕ} (hn : 2 ≤ n) : Submodule.span ℝ {onesVec n} ≠ ⊤ := by
  intro htop; let e₀ : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := e₀))
  have h0 := congrFun hc ⟨0, by omega⟩; have h1 := congrFun hc ⟨1, by omega⟩
  simp [e₀] at h0 h1; linarith

private lemma adjacencyLaplacian_mulVec_onesVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    adjacencyLaplacian A *ᵥ onesVec n = 0 := by
  ext i; simp [adjacencyLaplacian_def, mulVec, dotProduct, Matrix.diagonal_apply]

private lemma adjacencyLaplacian_kernel_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {w : Fin n → ℝ} (hw : w ∈ Submodule.span ℝ {onesVec n}) :
    adjacencyLaplacian A *ᵥ w ∈ Submodule.span ℝ {onesVec n} := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [mulVec_smul, adjacencyLaplacian_mulVec_onesVec, smul_zero]; exact Submodule.zero_mem _

private lemma stepEuler_laplacian_apply_same {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_diag : ∀ i, A i i = 0) (h : ℝ) (j : Fin n) :
    (1 + h • (-adjacencyLaplacian A)) j j = 1 - h * (A *ᵥ onesVec n) j := by
  simp [adjacencyLaplacian_def, hA_diag j, sub_eq_add_neg]

private lemma stepEuler_laplacian_apply_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (1 + h • (-adjacencyLaplacian A)) i j = h * A i j := by
  simp [adjacencyLaplacian_def, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

private lemma outDegree_add_entry_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) {i r j : Fin n} (hri : r ≠ i) :
    (A *ᵥ onesVec n) i + A r j ≤ 1 + ∑ p : Fin n, ∑ k : Fin n, A p k := by
  have hrow : (A *ᵥ onesVec n) i = ∑ k : Fin n, A i k := by simp [mulVec, dotProduct]
  have hcol : A r j ≤ ∑ p ∈ Finset.univ.erase i, ∑ k : Fin n, A p k :=
    (Finset.single_le_sum (fun k _ ↦ hA_nonneg r k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ hA_nonneg p k)
        (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩))
  have hsplit := (Finset.add_sum_erase Finset.univ (fun p ↦ ∑ k : Fin n, A p k)
    (Finset.mem_univ i)).symm
  linarith

private lemma mul_outDegree_add_entry_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) {i r j : Fin n} (hri : r ≠ i) {h : ℝ} (hh0 : 0 < h)
    (hh_le : h ≤ (1 + ∑ p : Fin n, ∑ k : Fin n, A p k)⁻¹) :
    h * ((A *ᵥ onesVec n) i + A r j) ≤ 1 := by
  let M : ℝ := 1 + ∑ p : Fin n, ∑ k : Fin n, A p k
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ hA_nonneg p k)
  calc h * ((A *ᵥ onesVec n) i + A r j) ≤ h * M :=
        mul_le_mul_of_nonneg_left (outDegree_add_entry_le hA_nonneg hri) hh0.le
    _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_right hh_le hM_pos.le
    _ = 1 := inv_mul_cancel₀ hM_pos.ne'

private lemma stepEuler_laplacian_rowStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_diag : ∀ i, A i i = 0) {h : ℝ} (hh0 : 0 < h)
    (hh_le : h ≤ (1 + ∑ i : Fin n, ∑ j : Fin n, A i j)⁻¹) :
    (1 + h • (-adjacencyLaplacian A)) ∈ Matrix.rowStochastic ℝ (Fin n) := by
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, A i j
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j)
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [stepEuler_laplacian_apply_same A hA_diag]
      have hi_le : (A *ᵥ onesVec n) i ≤ M := by
        have hrow : (A *ᵥ onesVec n) i = ∑ k : Fin n, A i k := by simp [mulVec, dotProduct]
        exact hrow ▸ (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ hA_nonneg r k)
          (Finset.mem_univ i)).trans (by linarith)
      have hmul : h * (A *ᵥ onesVec n) i ≤ 1 :=
        (mul_le_mul_of_nonneg_left hi_le hh0.le).trans
          ((mul_le_mul_of_nonneg_right hh_le hM_pos.le).trans_eq (inv_mul_cancel₀ hM_pos.ne'))
      linarith
    · rw [stepEuler_laplacian_apply_ne A h hij]; exact mul_nonneg hh0.le (hA_nonneg i j)
  · have hrow : ((1 + h • (-adjacencyLaplacian A)) *ᵥ onesVec n) i = 1 := by
      rw [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, adjacencyLaplacian_mulVec_onesVec,
        neg_zero, smul_zero, add_zero, onesVec_apply]
    simpa [mulVec, dotProduct] using hrow

private lemma sup'_neg_eq_neg_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ -f i) = -s.inf' hs f := by
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ neg_le_neg (Finset.inf'_le f hi)) ?_
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  exact hmin ▸ Finset.le_sup' (fun i ↦ -f i) hi₀

private lemma sup'_const_add_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a h : ℝ)
    (hh : 0 < h) (f : ι → ℝ) : s.sup' hs (fun i ↦ a + h * f i) = a + h * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ add_le_add_right
    (mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hh.le) a) ?_
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  exact hmax ▸ Finset.le_sup' (fun i ↦ a + h * f i) hi₀

private lemma dotProduct_mulVec_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : dotProduct u (M *ᵥ v) = dotProduct (Mᵀ *ᵥ u) v := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_sub_smul_self {n : ℕ} (u v : Fin n → ℝ) (h : ℝ) :
    dotProduct (u - h • v) (u - h • v) =
      dotProduct u u - 2 * h * dotProduct u v + h ^ 2 * dotProduct v v := by
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm v u]
  ring

private lemma tendsto_sub_one_div_of_sq_eq {f : ℝ → ℝ} {δ α β : ℝ} (hδ : 0 < δ)
    (hf_nn : ∀ h ∈ Set.Ioo (0 : ℝ) δ, 0 ≤ f h) (hf_tend : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hf_sq : ∀ h ∈ Set.Ioo (0 : ℝ) δ, f h ^ 2 = 1 + 2 * α * h + β * h ^ 2) :
    Tendsto (fun h : ℝ ↦ (f h - 1) / h) (𝓝[>] 0) (𝓝 α) := by
  have hident : (fun h : ℝ ↦ (f h - 1) / h) =ᶠ[𝓝[>] 0]
      fun h : ℝ ↦ (2 * α + β * h) / (f h + 1) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hf_pos : 0 < f h + 1 := by linarith [hf_nn h hh]
    have hdiff : f h ^ 2 - 1 = (2 * α + β * h) * h := by rw [hf_sq h hh]; ring
    field_simp [hh.1.ne', hf_pos.ne']; linarith
  have hlim : Tendsto (fun h : ℝ ↦ (2 * α + β * h) / (f h + 1)) (𝓝[>] 0)
      (𝓝 ((2 * α + β * 0) / (1 + 1))) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt))).div
      (hf_tend.add tendsto_const_nhds) (by norm_num))
  rw [show (2 * α + β * 0) / (1 + 1) = α by ring] at hlim
  exact hlim.congr' hident.symm

end Helpers

/-! ### 3. Explicit distance logarithmic seminorms -/

section DistanceLogSeminorms

/-- Theorem  part 1 (, `main.tex:1175`):
explicit formula for $\mu_{\dist, 1}(-L)$ in terms of sorted off-diagonal entries of the columns
of $A$. -/
theorem logSeminorm_dist_one_neg_laplacian {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_diag : ∀ i, A i i = 0)
    (σ : (j : Fin n) → Fin (n - 1) ≃ {i : Fin n // i ≠ j})
    (hσ : ∀ j : Fin n, Antitone (fun i : Fin (n - 1) ↦ A (σ j i).1 j)) :
    logSeminorm (distSeminorm 1 (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A) =
      -Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ (A *ᵥ onesVec n) j -
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < n / 2 - 1), A (σ j i).1 j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ (n + 1) / 2 - 1 ≤ i.1),
            A (σ j i).1 j) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
  have hker : seminormKernel (distSeminorm 1 K) ≠ ⊤ := by
    rw [seminormKernel_distSeminorm]; exact span_onesVec_ne_top hn
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, A i j
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j)
  let g : Fin n → ℝ := fun j ↦ (A *ᵥ onesVec n) j -
    (∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < n / 2 - 1), A (σ j i).1 j) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ (n + 1) / 2 - 1 ≤ i.1), A (σ j i).1 j
  have hstep : ∀ h ∈ Set.Ioo (0 : ℝ) M⁻¹,
      (inducedSeminorm (distSeminorm 1 K) (1 + h • (-L)) - 1) / h = -Finset.univ.inf' hne g := by
    intro h hh; have hh0 : 0 < h := hh.1; have hh_le : h ≤ M⁻¹ := hh.2.le
    let S := 1 + h • (-L)
    have hSK : ∀ w ∈ K, S *ᵥ w ∈ K := fun w hw ↦ by
      rw [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec]
      exact K.add_mem hw (K.smul_mem h (K.neg_mem (adjacencyLaplacian_kernel_invariant A hw)))
    have hdual : inducedSeminorm (distSeminorm 1 K) S = ergodicityCoeffLp ∞ (onesVec n) S := by
      rw [ergodicityCoeffLp_eq_subspace]
      exact (ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist 1 ∞
        ENNReal.HolderConjugate.one_top hSK).2.symm.trans
        (ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist 1 ∞
          ENNReal.HolderConjugate.one_top hSK).1.symm
    have hcol_sum : ∀ j : Fin n, distSeminorm 1 K (fun i ↦ S i j) = 1 + h * (-g j) := by
      intro j; let τ : Equiv.Perm (Fin n) := extendColPerm hn j (σ j)
      have hτ_anti : Antitone (fun i : Fin n ↦ S (τ i) j) := by
        intro a b hab; have ha_lt := a.isLt; have hb_lt := b.isLt
        by_cases ha0 : a.1 = 0
        · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; dsimp only [τ]; rw [extendColPerm_zero]
          by_cases hb0 : b.1 = 0
          · rw [show b = ⟨0, by omega⟩ from Fin.ext hb0, extendColPerm_zero]
          · let kb : Fin (n - 1) := ⟨b.1 - 1, by omega⟩
            rw [show b = ⟨kb.1 + 1, by omega⟩ from Fin.ext (by simp [kb]; omega),
              extendColPerm_succ]
            have hne_j : (σ j kb).1 ≠ j := (σ j kb).2
            dsimp only [S, L]
            rw [stepEuler_laplacian_apply_same A hA_diag, stepEuler_laplacian_apply_ne A h hne_j]
            linarith [mul_outDegree_add_entry_le_one hA_nonneg hne_j (j := j) hh0 hh_le]
        · have hb0 : b.1 ≠ 0 := by have := Fin.le_def.mp hab; omega
          let ka : Fin (n - 1) := ⟨a.1 - 1, by omega⟩
          let kb : Fin (n - 1) := ⟨b.1 - 1, by omega⟩
          have hkab : ka ≤ kb := Fin.le_def.mpr (by simp [ka, kb]; have := Fin.le_def.mp hab; omega)
          rw [show a = ⟨ka.1 + 1, by omega⟩ from Fin.ext (by simp [ka]; omega),
            show b = ⟨kb.1 + 1, by omega⟩ from Fin.ext (by simp [kb]; omega)]
          dsimp only [τ, S, L]
          rw [extendColPerm_succ, extendColPerm_succ, stepEuler_laplacian_apply_ne A h (σ j ka).2,
            stepEuler_laplacian_apply_ne A h (σ j kb).2]
          exact mul_le_mul_of_nonneg_left (hσ j hkab) hh0.le
      rw [distSeminorm_one_consensus_eq (by omega) (fun i ↦ S i j) hτ_anti]
      let f0 : Fin (n - 1) → Fin n := fun k ↦ ⟨k.1 + 1, by have := k.isLt; omega⟩
      have hf0_inj : Function.Injective f0 := fun k₁ k₂ h12 ↦
        Fin.ext (by have := congrArg Fin.val h12; dsimp only [f0] at this; omega)
      let Aset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2)
      let Bset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.1)
      let Ak : Finset (Fin (n - 1)) := Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < n / 2 - 1)
      let Bk : Finset (Fin (n - 1)) :=
        Finset.univ.filter (fun k : Fin (n - 1) ↦ (n + 1) / 2 - 1 ≤ k.1)
      have hA_eq : Aset = insert ⟨0, by omega⟩ (Ak.image f0) := by
        ext i; have hi_lt := i.isLt
        simp only [Aset, Ak, f0, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image, Fin.ext_iff]
        refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
        · by_cases hi0 : i.1 = 0
          · exact Or.inl hi0
          · exact Or.inr ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
        · rcases hi with hi0 | ⟨k, hk, hki⟩ <;> omega
      have h0_not_mem : (⟨0, by omega⟩ : Fin n) ∉ Ak.image f0 := by simp [f0, Fin.ext_iff]
      have hB_eq : Bset = Bk.image f0 := by
        ext i; have hi_lt := i.isLt
        simp only [Bset, Bk, f0, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Fin.ext_iff]
        exact ⟨fun hi ↦ ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩,
          fun ⟨k, hk, hki⟩ ↦ by omega⟩
      have hsumA : ∑ i ∈ Aset, S (τ i) j =
          (1 - h * (A *ᵥ onesVec n) j) + h * ∑ k ∈ Ak, A (σ j k).1 j := by
        rw [hA_eq, Finset.sum_insert h0_not_mem, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hf0_inj h)]
        dsimp only [τ, S, L]
        rw [extendColPerm_zero, stepEuler_laplacian_apply_same A hA_diag]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f0]; rw [extendColPerm_succ, stepEuler_laplacian_apply_ne A h (σ j k).2]
      have hsumB : ∑ i ∈ Bset, S (τ i) j = h * ∑ k ∈ Bk, A (σ j k).1 j := by
        rw [hB_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hf0_inj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [τ, S, L, f0]; rw [extendColPerm_succ,
          stepEuler_laplacian_apply_ne A h (σ j k).2]
      rw [hsumA, hsumB]; dsimp only [g, Ak, Bk]; ring
    rw [hdual, ergodicityCoeffLp_top_eq_sup_dist_one_col (by omega) S]
    dsimp only [K] at hcol_sum; simp_rw [hcol_sum]
    rw [show Finset.univ.sup' _ (fun j ↦ 1 + h * -g j) =
        Finset.univ.sup' hne (fun j ↦ 1 + h * -g j) from rfl,
      sup'_const_add_mul Finset.univ hne 1 h hh0 (fun j ↦ -g j), sup'_neg_eq_neg_inf']
    field_simp [hh0.ne']; ring
  have hev : (fun h : ℝ ↦ (inducedSeminorm (distSeminorm 1 K) (1 + h • (-L)) - 1) / h) =ᶠ[𝓝[>] 0]
      fun _ ↦ -Finset.univ.inf' hne g :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT (inv_pos.mpr hM_pos)) hstep
  exact tendsto_nhds_unique (tendsto_logSeminorm hker (-L)) (tendsto_const_nhds.congr' hev.symm)

private lemma centeringProj_add_transpose_isHermitian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ) :
    (centeringProj n * L + Lᵀ * centeringProj n + (2 * b) • centeringProj n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_add,
    transpose_add, transpose_mul, transpose_mul, transpose_smul, transpose_transpose,
    centeringProj_def, orthProjVec_transpose, add_comm (Lᵀ * orthProjVec (onesVec n))]

private lemma quad_centeringProj_laplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (u : Fin n → ℝ) :
    dotProduct u ((centeringProj n * adjacencyLaplacian A +
        (adjacencyLaplacian A)ᵀ * centeringProj n + (2 * b) • centeringProj n) *ᵥ u) =
      2 * (dotProduct (centeringProj n *ᵥ u) (adjacencyLaplacian A *ᵥ (centeringProj n *ᵥ u)) +
        b * dotProduct (centeringProj n *ᵥ u) (centeringProj n *ᵥ u)) := by
  let L := adjacencyLaplacian A; let P := centeringProj n; let x := P *ᵥ u
  have hP_symm : Pᵀ = P := by dsimp only [P]; rw [centeringProj_def, orthProjVec_transpose]
  have hPP : P * P = P := by dsimp only [P]; rw [centeringProj_def, orthProjVec_mul_self]
  have hx_diff : u - x ∈ Submodule.span ℝ {onesVec n} := by
    dsimp only [x, P]; rw [← orthProjMatrix_span_onesVec]
    exact sub_orthProjMatrix_mulVec_mem (Submodule.span ℝ {onesVec n}) u
  have hLu_eq : L *ᵥ u = L *ᵥ x := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_diff
    have hu : u = x + c • onesVec n := by rw [hc]; abel
    rw [hu, mulVec_add, mulVec_smul, adjacencyLaplacian_mulVec_onesVec, smul_zero, add_zero]
  have h1 : dotProduct u ((P * L) *ᵥ u) = dotProduct x (L *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_left, hP_symm, hLu_eq]
  have h2 : dotProduct u ((Lᵀ * P) *ᵥ u) = dotProduct x (L *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_left, transpose_transpose, hLu_eq, dotProduct_comm]
  have h3 : dotProduct u (((2 * b) • P) *ᵥ u) = 2 * (b * dotProduct x x) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hux : dotProduct u x = dotProduct x x := by
      calc dotProduct u x = dotProduct u ((P * P) *ᵥ u) := by rw [hPP]
        _ = dotProduct u (P *ᵥ x) := by rw [← mulVec_mulVec]
        _ = dotProduct (Pᵀ *ᵥ u) x := dotProduct_mulVec_left P u x
        _ = dotProduct x x := by rw [hP_symm]
    rw [hux]; ring
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, h1, h2, h3]; ring

private lemma mem_lmi_set_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) :
    -(2 * b) • centeringProj n ≤
        centeringProj n * adjacencyLaplacian A + (adjacencyLaplacian A)ᵀ * centeringProj n ↔
      ∀ x ∈ orthComplement (Submodule.span ℝ {onesVec n}),
        -(b * dotProduct x x) ≤ dotProduct x (adjacencyLaplacian A *ᵥ x) := by
  let L := adjacencyLaplacian A; let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [show centeringProj n * L + Lᵀ * centeringProj n - -(2 * b) • centeringProj n =
    centeringProj n * L + Lᵀ * centeringProj n + (2 * b) • centeringProj n by
      rw [sub_eq_add_neg, neg_smul, neg_neg]]
  refine ⟨fun ⟨_, hquad⟩ x hxO ↦ ?_, fun hx_all ↦ ⟨centeringProj_add_transpose_isHermitian L b, ?_⟩⟩
  · have hxP : centeringProj n *ᵥ x = x := by
      rw [← orthProjMatrix_span_onesVec]; exact orthProjMatrix_mulVec_of_mem_orthComplement hxO
    have h0 := hquad x; rw [star_trivial, quad_centeringProj_laplacian A b x, hxP] at h0; linarith
  · intro u; rw [star_trivial, quad_centeringProj_laplacian A b u]
    have huO : centeringProj n *ᵥ u ∈ orthComplement K := by
      rw [← orthProjMatrix_span_onesVec]; exact orthProjMatrix_mulVec_mem_orthComplement K u
    linarith [hx_all _ huO]

/-- Theorem  part 2 (, `main.tex:1177–1179`):
for `2 ≤ n` and any graph Laplacian $L = \mathrm{diag}(A \mathbf{1}_n) - A$, $\mu_{\dist, 2}(-L)$
is the least $b \in \mathbb{R}$ satisfying $\Pi_n L + L^\top \Pi_n \succeq -2b \Pi_n$. -/
theorem logSeminorm_dist_two_neg_laplacian_eq_isLeast {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast
      {b : ℝ | -(2 * b) • centeringProj n ≤
        centeringProj n * adjacencyLaplacian A + (adjacencyLaplacian A)ᵀ * centeringProj n}
      (logSeminorm (distSeminorm 2 (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A)) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A; let P := centeringProj n
  let s : Seminorm ℝ (Fin n → ℝ) := distSeminorm 2 K; let μ : ℝ := logSeminorm s (-L)
  have hker : seminormKernel s ≠ ⊤ := by
    rw [seminormKernel_distSeminorm]; exact span_onesVec_ne_top hn
  have hs_eq_proj : ∀ y : Fin n → ℝ, s y = projSeminorm 2 K y :=
    fun y ↦ (distSeminorm_two_consensus_eq (by omega) y).1
  have hs_sq : ∀ y : Fin n → ℝ, s y ^ 2 = dotProduct (P *ᵥ y) (P *ᵥ y) := fun y ↦ by
    rw [hs_eq_proj, projSeminorm_apply, orthProjMatrix_span_onesVec, norm_toLp_two_sq]
  have hP_symm : Pᵀ = P := by dsimp only [P]; rw [centeringProj_def, orthProjVec_transpose]
  have hP_proj : ∀ y ∈ orthComplement K, P *ᵥ y = y := fun y hy ↦ by
    dsimp only [P]; rw [← orthProjMatrix_span_onesVec]
    exact orthProjMatrix_mulVec_of_mem_orthComplement hy
  have hP_step : ∀ {y : Fin n → ℝ} (hyP : P *ᵥ y = y) (h : ℝ),
      P *ᵥ ((1 + h • (-L)) *ᵥ y) = y - h • (P *ᵥ (L *ᵥ y)) := fun {y} hyP h ↦ by
    have h1 : (1 + h • (-L)) *ᵥ y = y + -(h • (L *ᵥ y)) := by
      rw [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, smul_neg]
    rw [h1, mulVec_add, mulVec_neg, mulVec_smul, hyP, sub_eq_add_neg]
  have hdot_symm : ∀ {y : Fin n → ℝ} (hyP : P *ᵥ y = y),
      dotProduct y (P *ᵥ (L *ᵥ y)) = dotProduct y (L *ᵥ y) := fun {y} hyP ↦ by
    rw [dotProduct_mulVec_left, hP_symm, hyP]
  have htend_mu := tendsto_logSeminorm hker (-L)
  refine ⟨(mem_lmi_set_iff A μ).mpr fun x hxO ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxP := hP_proj x hxO
      have hsx_pos : 0 < s x := lt_of_le_of_ne (apply_nonneg s x) fun h0 ↦
        hx0 (eq_zero_of_mem_inter_orthComplement (mem_seminormKernel_iff.mpr h0.symm)
          (by rwa [seminormKernel_distSeminorm]))
      let u : Fin n → ℝ := (s x)⁻¹ • x
      have huO : u ∈ orthComplement K := (orthComplement K).smul_mem _ hxO
      have huO' : u ∈ orthComplement (seminormKernel s) := by rwa [seminormKernel_distSeminorm]
      have hsu : s u = 1 := by
        change s ((s x)⁻¹ • x) = 1
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsx_pos),
          inv_mul_cancel₀ hsx_pos.ne']
      have huP := hP_proj u huO
      have hu_dot : dotProduct u u = 1 := by
        have := hs_sq u; rw [hsu, one_pow, huP] at this; exact this.symm
      let c : ℝ := dotProduct u (L *ᵥ u)
      let d : ℝ := dotProduct (P *ᵥ (L *ᵥ u)) (P *ᵥ (L *ᵥ u))
      let a : ℝ → ℝ := fun h ↦ s ((1 + h • (-L)) *ᵥ u)
      have ha_sq : ∀ h ∈ Set.Ioo (0 : ℝ) 1, a h ^ 2 = 1 + 2 * (-c) * h + d * h ^ 2 := fun h _ ↦ by
        dsimp only [a]; rw [hs_sq, hP_step huP h, dotProduct_sub_smul_self, hu_dot, hdot_symm huP]
        dsimp only [c, d]; ring
      have ha_cont : Continuous a := (continuous_seminorm s).comp
        ((continuous_const.add (continuous_id.smul continuous_const)).matrix_mulVec
          continuous_const)
      have ha_tend : Tendsto a (𝓝[>] 0) (𝓝 1) := by
        have ha0 : a 0 = 1 := by simp [a, hsu]
        exact ha0 ▸ ha_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hquot_tend := tendsto_sub_one_div_of_sq_eq zero_lt_one
        (fun h _ ↦ apply_nonneg s _) ha_tend ha_sq
      have hle_ind : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          (a h - 1) / h ≤ (inducedSeminorm s (1 + h • (-L)) - 1) / h := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact div_le_div_of_nonneg_right (sub_le_sub_right (le_inducedSeminorm huO' hsu.le) 1) hh.le
      have hcu : -c ≤ μ := le_of_tendsto_of_tendsto hquot_tend htend_mu hle_ind
      have hmul := mul_le_mul_of_nonneg_right hcu (sq_nonneg (s x))
      have hx_dot : dotProduct x x = s x ^ 2 := by
        have := hs_sq x; rw [hxP] at this; exact this.symm
      have hcx : c * s x ^ 2 = dotProduct x (adjacencyLaplacian A *ᵥ x) := by
        dsimp only [c, u, L]
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        field_simp [hsx_pos.ne']
      rw [neg_mul, hcx, ← hx_dot] at hmul; linarith
  · have hb_all := (mem_lmi_set_iff A b).mp hb
    let C : ℝ := lpMatrixNorm 2 (P * L); let δ : ℝ := (2 * |b| + 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    let q : ℝ → ℝ := fun h ↦ √(1 + 2 * b * h + C ^ 2 * h ^ 2)
    have hpos_rad : ∀ h ∈ Set.Ioo (0 : ℝ) δ, 0 < 1 + 2 * b * h + C ^ 2 * h ^ 2 := fun h hh ↦ by
      have h2 : 2 * |b| + 1 > 0 := by positivity
      have h3 : h * (2 * |b| + 1) < 1 := (lt_div_iff₀ h2).mp (inv_eq_one_div (2 * |b| + 1) ▸ hh.2)
      have h1 : 2 * h * |b| < 1 := by linarith [hh.1]
      have hle : |2 * h * b| = 2 * h * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hh.1]
      have hneg : -(2 * h * |b|) ≤ 2 * h * b := by linarith [neg_abs_le (2 * h * b)]
      linarith [mul_nonneg (sq_nonneg C) (sq_nonneg h)]
    have hle_q : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (inducedSeminorm s (1 + h • (-L)) - 1) / h ≤ (q h - 1) / h := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1) hh.1.le
      obtain ⟨x, hxO', hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s (1 + h • (-L))
      have hxO : x ∈ orthComplement K := by rwa [← seminormKernel_distSeminorm 2 K]
      have hxP := hP_proj x hxO
      have hx_dot_le : dotProduct x x ≤ 1 := by
        have := hs_sq x; rw [hxP] at this; nlinarith [apply_nonneg s x]
      have hPLx : dotProduct (P *ᵥ (L *ᵥ x)) (P *ᵥ (L *ᵥ x)) ≤ C ^ 2 * dotProduct x x := by
        rw [← norm_toLp_two_sq, ← norm_toLp_two_sq x, mulVec_mulVec]
        have h1 := lpMatrixNorm_apply_le 2 (P * L) x
        have h2 : 0 ≤ ‖WithLp.toLp 2 ((P * L) *ᵥ x)‖ := norm_nonneg _
        have h3 : 0 ≤ C * ‖WithLp.toLp 2 x‖ := mul_nonneg (lpMatrixNorm_nonneg _ _) (norm_nonneg _)
        nlinarith
      have hquad_le : s ((1 + h • (-L)) *ᵥ x) ^ 2 ≤ 1 + 2 * b * h + C ^ 2 * h ^ 2 := by
        rw [hs_sq, hP_step hxP h, dotProduct_sub_smul_self, hdot_symm hxP]
        have hb_x : -(b * dotProduct x x) ≤ dotProduct x (L *ᵥ x) := hb_all x hxO
        have hlin : dotProduct x x - 2 * h * dotProduct x (L *ᵥ x) +
              h ^ 2 * dotProduct (P *ᵥ (L *ᵥ x)) (P *ᵥ (L *ᵥ x)) ≤
            (1 + 2 * b * h + C ^ 2 * h ^ 2) * dotProduct x x := by nlinarith [hh.1]
        have hnn : 0 ≤ 1 + 2 * b * h + C ^ 2 * h ^ 2 := (hpos_rad h hh).le
        have hdot_nn : 0 ≤ dotProduct x x := by rw [← norm_toLp_two_sq]; exact sq_nonneg _
        nlinarith
      exact hmax ▸ Real.le_sqrt_of_sq_le hquad_le
    have hq_tend : Tendsto q (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun h : ℝ ↦ 1 + 2 * b * h + C ^ 2 * h ^ 2) := by fun_prop
      have hpoly : Tendsto (fun h : ℝ ↦ 1 + 2 * b * h + C ^ 2 * h ^ 2) (𝓝 0) (𝓝 1) := by
        simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
      simpa using (hpoly.sqrt.mono_left nhdsWithin_le_nhds)
    have hq_quot_tend := tendsto_sub_one_div_of_sq_eq hδ_pos
      (fun h _ ↦ Real.sqrt_nonneg _) hq_tend (fun h hh ↦ Real.sq_sqrt (hpos_rad h hh).le)
    exact le_of_tendsto_of_tendsto htend_mu hq_quot_tend hle_q

/-- Theorem  part 3 (, `main.tex:1181–1182`):
explicit formula for $\mu_{\dist, \infty}(-L)$ on weighted directed graphs without self-loops. -/
theorem logSeminorm_dist_top_neg_laplacian {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_diag : ∀ i, A i i = 0) :
    logSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A) =
      -Finset.univ.inf'
        ⟨⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, ⟨1, hn⟩),
          Fin.ne_of_val_ne Nat.zero_ne_one⟩, Finset.mem_univ _⟩
        (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
          A p.1.1 p.1.2 + A p.1.2 p.1.1 +
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
              min (A p.1.1 k) (A p.1.2 k)) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  let hne_off : (Finset.univ : Finset {p : Fin n × Fin n // p.1 ≠ p.2}).Nonempty :=
    ⟨⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, ⟨1, hn⟩),
      Fin.ne_of_val_ne Nat.zero_ne_one⟩, Finset.mem_univ _⟩
  have : NeZero n := ⟨by omega⟩
  have hker : seminormKernel (distSeminorm ∞ K) ≠ ⊤ := by
    rw [seminormKernel_distSeminorm]; exact span_onesVec_ne_top hn
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, A i j
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j)
  let g : {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ := fun p ↦ A p.1.1 p.1.2 + A p.1.2 p.1.1 +
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2), min (A p.1.1 k) (A p.1.2 k)
  have hstep : ∀ h ∈ Set.Ioo (0 : ℝ) M⁻¹,
      (inducedSeminorm (distSeminorm ∞ K) (1 + h • (-L)) - 1) / h =
        -Finset.univ.inf' hne_off g := by
    intro h hh; have hh0 : 0 < h := hh.1; have hh_le : h ≤ M⁻¹ := hh.2.le
    let S := 1 + h • (-L)
    have hS_stoch : S ∈ Matrix.rowStochastic ℝ (Fin n) :=
      stepEuler_laplacian_rowStochastic A hA_nonneg hA_diag hh0 hh_le
    have hSK : ∀ w ∈ K, S *ᵥ w ∈ K := fun w hw ↦ by
      rw [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec]
      exact K.add_mem hw (K.smul_mem h (K.neg_mem (adjacencyLaplacian_kernel_invariant A hw)))
    have hdual : inducedSeminorm (distSeminorm ∞ K) S = Matrix.dobrushinCoeff S := by
      rw [← (ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist ∞ 1
          ENNReal.HolderConjugate.top_one hSK).2,
        ← (ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist ∞ 1
          ENNReal.HolderConjugate.top_one hSK).1,
        ← ergodicityCoeffLp_eq_subspace, ← stochErgodicityCoeffLp_def,
        (stochErgodicityCoeffLp_one_eq hS_stoch).2]
    have hoff_eq : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        ∑ k : Fin n, min (S p.1.1 k) (S p.1.2 k) = h * g p := by
      rintro ⟨⟨i, j⟩, hij⟩
      have hsplit1 : ∑ k : Fin n, min (S i k) (S j k) =
          min (S i i) (S j i) + ∑ k ∈ Finset.univ.erase i, min (S i k) (S j k) :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ min (S i k) (S j k)) (Finset.mem_univ i)).symm
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hsplit2 : ∑ k ∈ Finset.univ.erase i, min (S i k) (S j k) =
          min (S i j) (S j j) + ∑ k ∈ (Finset.univ.erase i).erase j, min (S i k) (S j k) :=
        (Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ min (S i k) (S j k)) hj_mem).symm
      have hfilt : (Finset.univ.erase i).erase j = Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j) := by
        ext k; simp [Finset.mem_erase, and_comm]
      have hm1 : min (S i i) (S j i) = h * A j i := by
        dsimp only [S, L]
        rw [stepEuler_laplacian_apply_same A hA_diag, stepEuler_laplacian_apply_ne A h hij.symm]
        have hle := mul_outDegree_add_entry_le_one hA_nonneg hij.symm hh0 hh_le (j := i)
        exact min_eq_right (by linarith)
      have hm2 : min (S i j) (S j j) = h * A i j := by
        dsimp only [S, L]
        rw [stepEuler_laplacian_apply_ne A h hij, stepEuler_laplacian_apply_same A hA_diag]
        have hle := mul_outDegree_add_entry_le_one hA_nonneg hij hh0 hh_le (j := j)
        exact min_eq_left (by linarith)
      have hm3 : ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), min (S i k) (S j k) =
          h * ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), min (A i k) (A j k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := (Finset.mem_filter.mp hk).2
        dsimp only [S, L]
        rw [stepEuler_laplacian_apply_ne A h hk'.1.symm,
          stepEuler_laplacian_apply_ne A h hk'.2.symm, mul_min_of_nonneg _ _ hh0.le]
      rw [hsplit1, hsplit2, hfilt, hm1, hm2, hm3]; dsimp only [g]; ring
    have hinf_eq : Finset.univ.inf' Finset.univ_nonempty
          (fun xy : Fin n × Fin n ↦ ∑ k : Fin n, min (S xy.1 k) (S xy.2 k)) =
        h * Finset.univ.inf' hne_off g := by
      have hle1 : ∀ xy : Fin n × Fin n, ∑ k : Fin n, min (S xy.1 k) (S xy.2 k) ≤ 1 := fun xy ↦
        (Finset.sum_le_sum fun k _ ↦ min_le_left _ _).trans_eq
          (Matrix.sum_row_of_mem_rowStochastic hS_stoch xy.1)
      have hinf_off : Finset.univ.inf' Finset.univ_nonempty
            (fun xy : Fin n × Fin n ↦ ∑ k : Fin n, min (S xy.1 k) (S xy.2 k)) =
          Finset.univ.inf' hne_off (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
            ∑ k : Fin n, min (S p.1.1 k) (S p.1.2 k)) := by
        refine le_antisymm (Finset.le_inf' _ _ fun p _ ↦ Finset.inf'_le _ (Finset.mem_univ p.1))
          (Finset.le_inf' _ _ fun xy _ ↦ ?_)
        by_cases hxy : xy.1 = xy.2
        · rw [hxy]; simp_rw [min_self, Matrix.sum_row_of_mem_rowStochastic hS_stoch xy.2]
          obtain ⟨p₀, hp₀⟩ := hne_off; exact (Finset.inf'_le _ hp₀).trans (hle1 p₀.1)
        · exact Finset.inf'_le (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
            ∑ k : Fin n, min (S p.1.1 k) (S p.1.2 k)) (Finset.mem_univ ⟨xy, hxy⟩)
      rw [hinf_off]; simp_rw [hoff_eq]
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf' hne_off g
      refine le_antisymm (hmin ▸ Finset.inf'_le (fun p ↦ h * g p) hp₀)
        (Finset.le_inf' _ _ fun p hp ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le g hp) hh0.le)
    rw [hdual, Matrix.dobrushinCoeff_def, hinf_eq]; field_simp [hh0.ne']; ring
  have hev : (fun h : ℝ ↦ (inducedSeminorm (distSeminorm ∞ K) (1 + h • (-L)) - 1) / h) =ᶠ[𝓝[>] 0]
      fun _ ↦ -Finset.univ.inf' hne_off g :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT (inv_pos.mpr hM_pos)) hstep
  exact tendsto_nhds_unique (tendsto_logSeminorm hker (-L)) (tendsto_const_nhds.congr' hev.symm)

end DistanceLogSeminorms

/-! ### 4. Projection log seminorms, counterexamples, and balanced repairs -/

section ProjectionLogSeminorms

/-- Corollary  part 2 (`main.tex:1293–1295`): unconditionally for `2 ≤ n`
and any $A$, $\mu_{\proj, 2}(-L)$ equals the same LMI minimum as $\mu_{\dist, 2}(-L)$. -/
theorem logSeminorm_proj_two_neg_laplacian_eq_isLeast {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast
      {b : ℝ | -(2 * b) • centeringProj n ≤
        centeringProj n * adjacencyLaplacian A + (adjacencyLaplacian A)ᵀ * centeringProj n}
      (logSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A)) := by
  have heq : projSeminorm 2 (Submodule.span ℝ {onesVec n}) =
      distSeminorm 2 (Submodule.span ℝ {onesVec n}) :=
    Seminorm.ext fun x ↦ (distSeminorm_two_consensus_eq (by omega) x).1.symm
  rw [heq]
  exact logSeminorm_dist_two_neg_laplacian_eq_isLeast hn A

private noncomputable def unbalancedCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 10, 1], ![1, 0, 1], ![1, 1 / 2, 0]]

private lemma unbalancedCounterexample_nonneg :
    ∀ i j : Fin 3, 0 ≤ unbalancedCounterexampleMatrix i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [unbalancedCounterexampleMatrix]

private lemma unbalancedCounterexample_diag :
    ∀ i : Fin 3, unbalancedCounterexampleMatrix i i = 0 := by
  intro i; fin_cases i <;> simp [unbalancedCounterexampleMatrix]

private lemma mem_orthComplement_span_onesVec_three {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 0) :
    x ∈ orthComplement (Submodule.span ℝ {onesVec 3}) := by
  rw [mem_orthComplement_iff]
  rintro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [dotProduct, onesVec_apply, Pi.smul_apply, smul_eq_mul, mul_one, Fin.sum_univ_three]
  calc c * x 0 + c * x 1 + c * x 2 = c * (x 0 + x 1 + x 2) := by ring
    _ = 0 := by rw [hx, mul_zero]

private lemma unbalancedCounterexample_proj_one_ge :
    (2 / 3 : ℝ) ≤
      logSeminorm (projSeminorm 1 (Submodule.span ℝ {onesVec 3}))
        (-adjacencyLaplacian unbalancedCounterexampleMatrix) := by
  let K : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {onesVec 3}
  let L := adjacencyLaplacian unbalancedCounterexampleMatrix
  let s := projSeminorm 1 K
  have hker : seminormKernel s ≠ ⊤ := by
    rw [seminormKernel_projSeminorm]; exact span_onesVec_ne_top (by decide)
  let x : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]
  have hxO : x ∈ orthComplement (seminormKernel s) := by
    rw [seminormKernel_projSeminorm]
    exact mem_orthComplement_span_onesVec_three (by norm_num [x])
  have hxs : s x = 1 := by
    rw [projSeminorm_one_consensus_eq (by decide)]
    have havg : avgVec x = 0 := by rw [avgVec_def, Fin.sum_univ_three]; norm_num [x]
    rw [havg, Fin.sum_univ_three]; norm_num [x]
  have hLx : ∀ i : Fin 3, (L *ᵥ x) i = (![-9 / 2, 3 / 2, -1] : Fin 3 → ℝ) i := fun i ↦ by
    dsimp only [L]; rw [adjacencyLaplacian_def, sub_mulVec]
    fin_cases i <;>
      (simp [mulVec, dotProduct, Fin.sum_univ_three, unbalancedCounterexampleMatrix, x]
       norm_num)
  have hstep : ∀ h ∈ Set.Ioo (0 : ℝ) (3 / 17),
      (2 / 3 : ℝ) ≤ (inducedSeminorm s (1 + h • (-L)) - 1) / h := by
    intro h hh; have hh0 := hh.1; have hh_ub := hh.2
    have hle : s ((1 + h • (-L)) *ᵥ x) ≤ inducedSeminorm s (1 + h • (-L)) :=
      le_inducedSeminorm hxO hxs.le
    have hsc : ∀ i : Fin 3, ((1 + h • (-L)) *ᵥ x) i = x i - h * (L *ᵥ x) i := fun i ↦ by
      simp [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, sub_eq_add_neg]
    have havg : avgVec ((1 + h • (-L)) *ᵥ x) = h * (4 / 3) := by
      rw [avgVec_def, Fin.sum_univ_three, hsc 0, hsc 1, hsc 2, hLx 0, hLx 1, hLx 2]
      norm_num [x]; ring
    have hval : s ((1 + h • (-L)) *ᵥ x) = 1 + (2 / 3 : ℝ) * h := by
      rw [projSeminorm_one_consensus_eq (by decide), Fin.sum_univ_three]
      have hc0 : ((1 + h • (-L)) *ᵥ x) 0 - avgVec ((1 + h • (-L)) *ᵥ x) = (19 / 6 : ℝ) * h := by
        rw [hsc 0, hLx 0, havg]; norm_num [x]; ring
      have hc1 : ((1 + h • (-L)) *ᵥ x) 1 - avgVec ((1 + h • (-L)) *ᵥ x) =
          1 / 2 - (17 / 6 : ℝ) * h := by rw [hsc 1, hLx 1, havg]; norm_num [x]; ring
      have hc2 : ((1 + h • (-L)) *ᵥ x) 2 - avgVec ((1 + h • (-L)) *ᵥ x) =
          -(1 / 2 + (1 / 3 : ℝ) * h) := by rw [hsc 2, hLx 2, havg]; norm_num [x]; ring
      rw [hc0, hc1, hc2, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith),
        abs_neg, abs_of_nonneg (by positivity)]; ring
    rw [hval] at hle; rw [le_div_iff₀ hh0]; linarith
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_logSeminorm hker (-L))
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 17)) hstep)

private lemma unbalancedCounterexample_proj_top_ge :
    (2 / 3 : ℝ) ≤
      logSeminorm (projSeminorm ∞ (Submodule.span ℝ {onesVec 3}))
        (-adjacencyLaplacian unbalancedCounterexampleMatrix) := by
  let K : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {onesVec 3}
  let L := adjacencyLaplacian unbalancedCounterexampleMatrix
  let s := projSeminorm ∞ K
  have hker : seminormKernel s ≠ ⊤ := by
    rw [seminormKernel_projSeminorm]; exact span_onesVec_ne_top (by decide)
  let x : Fin 3 → ℝ := ![0, 1, -1]
  have hxO : x ∈ orthComplement (seminormKernel s) := by
    rw [seminormKernel_projSeminorm]
    exact mem_orthComplement_span_onesVec_three (by norm_num [x])
  have hxs : s x = 1 := by
    rw [projSeminorm_top_consensus_eq]
    have havg : avgVec x = 0 := by rw [avgVec_def]; simp [x, Fin.sum_univ_three]
    rw [havg]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [x])
      (Finset.le_sup'_of_le (f := fun i : Fin 3 ↦ |x i - 0|) (Finset.mem_univ 1) (by simp [x]))
  have hLx : ∀ i : Fin 3, (L *ᵥ x) i = (![-9, 3, -2] : Fin 3 → ℝ) i := fun i ↦ by
    dsimp only [L]; rw [adjacencyLaplacian_def, sub_mulVec]
    fin_cases i <;>
      (simp [mulVec, dotProduct, Fin.sum_univ_three, unbalancedCounterexampleMatrix, x]
       norm_num)
  have hstep : ∀ h : ℝ, 0 < h → (2 / 3 : ℝ) ≤ (inducedSeminorm s (1 + h • (-L)) - 1) / h := by
    intro h hh0
    have hsc : ∀ i : Fin 3, ((1 + h • (-L)) *ᵥ x) i = x i - h * (L *ᵥ x) i := fun i ↦ by
      simp [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, sub_eq_add_neg]
    have havg : avgVec ((1 + h • (-L)) *ᵥ x) = h * (8 / 3) := by
      rw [avgVec_def, Fin.sum_univ_three, hsc 0, hsc 1, hsc 2, hLx 0, hLx 1, hLx 2]
      norm_num [x]; ring
    have hc2 : |((1 + h • (-L)) *ᵥ x) 2 - avgVec ((1 + h • (-L)) *ᵥ x)| =
        1 + (2 / 3 : ℝ) * h := by
      rw [hsc 2, hLx 2, havg]
      have heq : x 2 - h * (![-9, 3, -2] : Fin 3 → ℝ) 2 - h * (8 / 3) =
          -(1 + (2 / 3 : ℝ) * h) := by norm_num [x]; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hle_coord : 1 + (2 / 3 : ℝ) * h ≤ s ((1 + h • (-L)) *ᵥ x) := by
      rw [projSeminorm_top_consensus_eq]
      exact hc2 ▸ Finset.le_sup' (fun i : Fin 3 ↦
        |((1 + h • (-L)) *ᵥ x) i - avgVec ((1 + h • (-L)) *ᵥ x)|) (Finset.mem_univ 2)
    have hle := hle_coord.trans (le_inducedSeminorm hxO hxs.le)
    rw [le_div_iff₀ hh0]; linarith
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_logSeminorm hker (-L))
    (Filter.Eventually.mono self_mem_nhdsWithin hstep)

/-- Explicit $3 \times 3$ counterexample refuting the literal $\mu_{\proj, 1}(-L)$ formula in
Corollary  (`main.tex:1291`) for unbalanced graphs: the literal formula
evaluates to $-5/2 < 0$, whereas $\mu_{\proj, 1}(-L) \ge 2/3 > 0$. -/
theorem exists_not_logSeminorm_proj_one_neg_laplacian :
    ∃ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧
        logSeminorm (projSeminorm 1 (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A) ≠
          -Finset.univ.inf'
            ⟨⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, ⟨1, hn⟩),
              Fin.ne_of_val_ne Nat.zero_ne_one⟩, Finset.mem_univ _⟩
            (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
              A p.1.2 p.1.1 + A p.1.1 p.1.2 +
                ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
                  min (A k p.1.1) (A k p.1.2)) := by
  refine ⟨3, by decide, unbalancedCounterexampleMatrix, unbalancedCounterexample_nonneg,
    unbalancedCounterexample_diag, ?_⟩
  let f : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} → ℝ := fun p ↦
    unbalancedCounterexampleMatrix p.1.2 p.1.1 + unbalancedCounterexampleMatrix p.1.1 p.1.2 +
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
        min (unbalancedCounterexampleMatrix k p.1.1) (unbalancedCounterexampleMatrix k p.1.2)
  let hne : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}).Nonempty :=
    ⟨⟨(0, 1), by decide⟩, Finset.mem_univ _⟩
  have hinf_ge : (5 / 2 : ℝ) ≤ Finset.univ.inf' hne f := by
    refine Finset.le_inf' _ _ fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
    dsimp only [f]; rw [Finset.sum_filter, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hij rfl)
      | (simp [unbalancedCounterexampleMatrix]; norm_num)
  have hge := unbalancedCounterexample_proj_one_ge
  intro heq
  have heq' : logSeminorm (projSeminorm 1 (Submodule.span ℝ {onesVec 3}))
      (-adjacencyLaplacian unbalancedCounterexampleMatrix) = -Finset.univ.inf' hne f := heq
  rw [heq'] at hge; linarith

/-- Explicit $3 \times 3$ counterexample refuting the literal $\mu_{\proj, \infty}(-L)$ formula in
Corollary  (`main.tex:1296`) for unbalanced graphs: the literal formula
evaluates to $\le -2 < 0$ for every descending row sorting, whereas
$\mu_{\proj, \infty}(-L) \ge 2/3 > 0$. -/
theorem exists_not_logSeminorm_proj_top_neg_laplacian :
    ∃ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧
        (∃ τ : (i : Fin n) → Fin (n - 1) ≃ {j : Fin n // j ≠ i},
          ∀ i : Fin n, Antitone (fun j : Fin (n - 1) ↦ A i (τ i j).1)) ∧
        ∀ τ : (i : Fin n) → Fin (n - 1) ≃ {j : Fin n // j ≠ i},
          (∀ i : Fin n, Antitone (fun j : Fin (n - 1) ↦ A i (τ i j).1)) →
            logSeminorm (projSeminorm ∞ (Submodule.span ℝ {onesVec n}))
                (-adjacencyLaplacian A) ≠
              -Finset.univ.inf'
                ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
                (fun i : Fin n ↦
                  (A *ᵥ onesVec n) i -
                    (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < n / 2 - 1),
                      A i (τ i j).1) +
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ (n + 1) / 2 - 1 ≤ j.1),
                      A i (τ i j).1) := by
  refine ⟨3, by decide, unbalancedCounterexampleMatrix, unbalancedCounterexample_nonneg,
    unbalancedCounterexample_diag, exists_antitone_row_offdiag (by decide) _, fun τ _ ↦ ?_⟩
  let g : Fin 3 → ℝ := fun i ↦
    (unbalancedCounterexampleMatrix *ᵥ onesVec 3) i -
      (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 3 / 2 - 1),
        unbalancedCounterexampleMatrix i (τ i j).1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (3 + 1) / 2 - 1 ≤ j.1),
        unbalancedCounterexampleMatrix i (τ i j).1
  let hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have h1_empty : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 3 / 2 - 1) = ∅ := by decide
  have h2_single : Finset.univ.filter (fun j : Fin 2 ↦ (3 + 1) / 2 - 1 ≤ j.1) = {1} := by decide
  have h2_le_g : ∀ i : Fin 3, (2 : ℝ) ≤ g i := fun i ↦ by
    dsimp only [g]; rw [h1_empty, h2_single, Finset.sum_empty, Finset.sum_singleton, sub_zero]
    fin_cases i
    · change (2 : ℝ) ≤ (unbalancedCounterexampleMatrix *ᵥ onesVec 3) 0 +
        unbalancedCounterexampleMatrix 0 (τ 0 1).1
      have hrow : (unbalancedCounterexampleMatrix *ᵥ onesVec 3) 0 = 11 := by
        simp [unbalancedCounterexampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
      linarith [unbalancedCounterexample_nonneg 0 (τ 0 1).1]
    · change (2 : ℝ) ≤ (unbalancedCounterexampleMatrix *ᵥ onesVec 3) 1 +
        unbalancedCounterexampleMatrix 1 (τ 1 1).1
      have hrow : (unbalancedCounterexampleMatrix *ᵥ onesVec 3) 1 = 2 := by
        simp [unbalancedCounterexampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
      linarith [unbalancedCounterexample_nonneg 1 (τ 1 1).1]
    · change (2 : ℝ) ≤ (unbalancedCounterexampleMatrix *ᵥ onesVec 3) 2 +
        unbalancedCounterexampleMatrix 2 (τ 2 1).1
      have hrow : (unbalancedCounterexampleMatrix *ᵥ onesVec 3) 2 = 3 / 2 := by
        simp [unbalancedCounterexampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
      have hne_2 : (τ 2 1).1 ≠ 2 := (τ 2 1).2
      have hval : (τ 2 1).1.1 = 0 ∨ (τ 2 1).1.1 = 1 ∨ (τ 2 1).1.1 = 2 := by
        have := (τ 2 1).1.isLt; omega
      have hge_half : (1 / 2 : ℝ) ≤ unbalancedCounterexampleMatrix 2 (τ 2 1).1 := by
        rcases hval with h0 | h1 | h2
        · have h0' : (τ 2 1).1 = 0 := Fin.ext h0
          rw [h0']; simp [unbalancedCounterexampleMatrix]; norm_num
        · have h1' : (τ 2 1).1 = 1 := Fin.ext h1
          rw [h1']; simp [unbalancedCounterexampleMatrix]
        · exact False.elim (hne_2 (Fin.ext h2))
      linarith
  have h2_le_inf : (2 : ℝ) ≤ Finset.univ.inf' hne g := Finset.le_inf' _ _ fun i _ ↦ h2_le_g i
  have hge := unbalancedCounterexample_proj_top_ge
  intro heq
  have heq' : logSeminorm (projSeminorm ∞ (Submodule.span ℝ {onesVec 3}))
      (-adjacencyLaplacian unbalancedCounterexampleMatrix) = -Finset.univ.inf' hne g := heq
  rw [heq'] at hge; linarith

private lemma adjacencyLaplacian_transpose_of_balanced {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hbal : A *ᵥ onesVec n = Aᵀ *ᵥ onesVec n) :
    (adjacencyLaplacian A)ᵀ = adjacencyLaplacian Aᵀ := by
  rw [adjacencyLaplacian_def, adjacencyLaplacian_def, transpose_sub, diagonal_transpose, hbal]

/-- Repaired Corollary  part 1 (`main.tex:1291`) under weight balance
$A \mathbf{1}_n = A^\top \mathbf{1}_n$. -/
theorem logSeminorm_proj_one_neg_laplacian_of_balanced {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_diag : ∀ i, A i i = 0)
    (hbal : A *ᵥ onesVec n = Aᵀ *ᵥ onesVec n) :
    logSeminorm (projSeminorm 1 (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A) =
      -Finset.univ.inf'
        ⟨⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, ⟨1, hn⟩),
          Fin.ne_of_val_ne Nat.zero_ne_one⟩, Finset.mem_univ _⟩
        (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
          A p.1.2 p.1.1 + A p.1.1 p.1.2 +
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
              min (A k p.1.1) (A k p.1.2)) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hdual : logSeminorm (projSeminorm 1 K) (-adjacencyLaplacian A) =
      logSeminorm (distSeminorm ∞ K) (-(adjacencyLaplacian A)ᵀ) := by
    have h := logSeminorm_dist_eq_proj_transpose ∞ 1 ENNReal.HolderConjugate.top_one K
      (-(adjacencyLaplacian A)ᵀ)
    simpa [transpose_neg, transpose_transpose] using h.symm
  rw [hdual, adjacencyLaplacian_transpose_of_balanced A hbal,
    logSeminorm_dist_top_neg_laplacian hn Aᵀ (fun i j ↦ hA_nonneg j i) hA_diag]
  simp only [transpose_apply]

/-- Repaired Corollary  part 3 (`main.tex:1296`) under weight balance
$A \mathbf{1}_n = A^\top \mathbf{1}_n$. -/
theorem logSeminorm_proj_top_neg_laplacian_of_balanced {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_diag : ∀ i, A i i = 0)
    (hbal : A *ᵥ onesVec n = Aᵀ *ᵥ onesVec n)
    (τ : (i : Fin n) → Fin (n - 1) ≃ {j : Fin n // j ≠ i})
    (hτ : ∀ i : Fin n, Antitone (fun j : Fin (n - 1) ↦ A i (τ i j).1)) :
    logSeminorm (projSeminorm ∞ (Submodule.span ℝ {onesVec n})) (-adjacencyLaplacian A) =
      -Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦
          (A *ᵥ onesVec n) i -
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < n / 2 - 1), A i (τ i j).1) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ (n + 1) / 2 - 1 ≤ j.1),
              A i (τ i j).1) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hdual : logSeminorm (projSeminorm ∞ K) (-adjacencyLaplacian A) =
      logSeminorm (distSeminorm 1 K) (-(adjacencyLaplacian A)ᵀ) := by
    have h := logSeminorm_dist_eq_proj_transpose 1 ∞ ENNReal.HolderConjugate.one_top K
      (-(adjacencyLaplacian A)ᵀ)
    simpa [transpose_neg, transpose_transpose] using h.symm
  rw [hdual, adjacencyLaplacian_transpose_of_balanced A hbal,
    logSeminorm_dist_one_neg_laplacian hn Aᵀ (fun i j ↦ hA_nonneg j i) hA_diag τ hτ]
  simp_rw [transpose_apply, ← hbal]

/-- Joint non-vacuity witness for the weight-balanced directed-graph hypotheses: the directed
$3$-cycle adjacency matrix is nonnegative, loopless, weight-balanced, and non-symmetric. -/
theorem exists_balanced_digraph_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧ A *ᵥ onesVec n = Aᵀ *ᵥ onesVec n ∧ A ≠ Aᵀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  refine ⟨3, by decide, A, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro i; fin_cases i <;> simp [A]
  · ext i; fin_cases i <;>
      (dsimp [Matrix.transpose]; simp [A, mulVec, dotProduct, Fin.sum_univ_three])
  · intro h; have h01 := congrFun (congrFun h 0) 1
    dsimp [Matrix.transpose] at h01; simp [A] at h01

end ProjectionLogSeminorms

end Papers.arxiv_2201_03103
