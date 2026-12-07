module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Jimyeong Kim, "On the
   convergence of decentralized gradient descent with diminishing stepsize, revisited",
   arXiv:2203.09079v2, https://arxiv.org/abs/2203.09079v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2203_09079.Defs

import TauCeti.Analysis.Calculus.Gradient

/-!
# Communication Graph, Doubly Stochastic Mixing Matrix, and Spectral Contraction

This module formalizes the communication graph and doubly stochastic mixing matrix assumptions,
the spectral-norm contraction inequality (`β < 1` and Kronecker-lifted consensus contraction across
all local dimensions `d`), and a non-degenerate 3-agent benchmark witness with non-convex local
costs and a non-symmetric mixing matrix from Woocheol Choi and Jimyeong Kim, *On the convergence
of decentralized gradient descent with diminishing stepsize, revisited* (`arXiv:2203.09079v2`,
Section 2).

## Main declarations

* **Communication graph, mixing matrix, and spectral contraction**:
  - `Papers.arxiv_2203_09079.IsMixingMatrix`,
    `Papers.arxiv_2203_09079.mixingSpectralNorm`,
    `Papers.arxiv_2203_09079.mixingSpectralNorm_nonneg`,
    `Papers.arxiv_2203_09079.mixingSpectralNorm_lt_one`,
    `Papers.arxiv_2203_09079.posSemidef_mixingSpectralNorm_sq_sub`,
    `Papers.arxiv_2203_09079.norm_kronIdMap_sub_avgMatrix_le`,
    `Papers.arxiv_2203_09079.norm_kronIdMap_sub_dgdAvgVec_le`,
    `Papers.arxiv_2203_09079.sum_norm_mixing_sub_dgdAvg_sq_le`,
    `Papers.arxiv_2203_09079.mixingSpectralNorm_lt_one_and_sum_sq_le`.
* **Non-degenerate multi-agent benchmark witness**:
  - `Papers.arxiv_2203_09079.dgdBenchCost`, `Papers.arxiv_2203_09079.dgdBenchLip`,
    `Papers.arxiv_2203_09079.dgdBenchMatrix`,
    `Papers.arxiv_2203_09079.isSmoothCostFamily_dgdBenchCost`,
    `Papers.arxiv_2203_09079.not_convexOn_dgdBenchCost_two`,
    `Papers.arxiv_2203_09079.strongConvexOn_dgdTotalCost_dgdBenchCost`,
    `Papers.arxiv_2203_09079.isMixingMatrix_dgdBenchMatrix`,
    `Papers.arxiv_2203_09079.mixingSpectralNorm_dgdBenchMatrix_lt_one`.

## Source correspondence

* `Unconstrained_DGD_with_general_stepsize.tex` (`arXiv:2203.09079v2`):
  - Section 2:
    - Assumptions 3 (`line 213`) and 4 (`line 217`):
      `SimpleGraph.Connected`, `IsMixingMatrix`.
    - Lemma 2.1 (`line 227`): `mixingSpectralNorm`, `mixingSpectralNorm_lt_one`,
      `sum_norm_mixing_sub_dgdAvg_sq_le`, `norm_kronIdMap_sub_dgdAvgVec_le`,
      `mixingSpectralNorm_lt_one_and_sum_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_09079

open Set
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Communication Graph, Doubly Stochastic Mixing Matrix, and Spectral Contraction -/

section MixingAndSpectralNorm

variable {m d : ℕ}

/-- Standing mixing-matrix assumption on a communication graph `G : SimpleGraph (Fin m)`: `W` is
doubly stochastic, has strictly positive diagonal entries `0 < W i i`, and has off-diagonal support
matching adjacency in `G` (without assuming `W` is symmetric). -/
def IsMixingMatrix (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  W ∈ doublyStochastic ℝ (Fin m) ∧ (∀ i, 0 < W i i) ∧ ∀ i j, i ≠ j → (W i j ≠ 0 ↔ G.Adj i j)

/-- Definitional formula for `IsMixingMatrix`. -/
theorem isMixingMatrix_def (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) :
    IsMixingMatrix G W =
      (W ∈ doublyStochastic ℝ (Fin m) ∧ (∀ i, 0 < W i i) ∧
        ∀ i j, i ≠ j → (W i j ≠ 0 ↔ G.Adj i j)) := by rfl

@[grind =] theorem isMixingMatrix_iff {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} :
    IsMixingMatrix G W ↔
      W ∈ doublyStochastic ℝ (Fin m) ∧ (∀ i, 0 < W i i) ∧
        ∀ i j, i ≠ j → (W i j ≠ 0 ↔ G.Adj i j) := by exact Iff.rfl

namespace IsMixingMatrix

/-- `W` belongs to `doublyStochastic ℝ (Fin m)`. -/
theorem mem_doublyStochastic {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) : W ∈ doublyStochastic ℝ (Fin m) := hW.1

/-- Every diagonal weight `W i i` is strictly positive. -/
theorem diag_pos {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) (i : Fin m) : 0 < W i i := hW.2.1 i

/-- Off-diagonal entry `W i j` (`i ≠ j`) is nonzero if and only if `G.Adj i j`. -/
theorem ne_zero_iff_adj {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) {i j : Fin m} (hij : i ≠ j) : W i j ≠ 0 ↔ G.Adj i j :=
  hW.2.2 i j hij

/-- Every entry `W i j` is nonnegative. -/
theorem nonneg {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) (i j : Fin m) : 0 ≤ W i j := nonneg_of_mem_doublyStochastic hW.1

/-- Every row of `W` sums to `1`. -/
theorem sum_row {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) (i : Fin m) : ∑ j, W i j = 1 :=
  sum_row_of_mem_doublyStochastic hW.1 i

/-- Every column of `W` sums to `1`. -/
theorem sum_col {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) (j : Fin m) : ∑ i, W i j = 1 :=
  sum_col_of_mem_doublyStochastic hW.1 j

/-- Every edge `G.Adj i j` carries strictly positive mixing weight `0 < W i j`. -/
theorem pos_of_adj {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsMixingMatrix G W) {i j : Fin m} (hadj : G.Adj i j) : 0 < W i j :=
  lt_of_le_of_ne (hW.nonneg i j) ((hW.ne_zero_iff_adj hadj.ne).mpr hadj).symm

end IsMixingMatrix

/-- Euclidean operator (spectral) norm `β = ‖W - m⁻¹ • 1 1ᵀ‖` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def mixingSpectralNorm (W : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)))).toContinuousLinearMap‖

/-- Definitional formula for `mixingSpectralNorm`. -/
theorem mixingSpectralNorm_def (W : Matrix (Fin m) (Fin m) ℝ) :
    mixingSpectralNorm W =
      ‖(Matrix.toEuclideanLin
        (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)))).toContinuousLinearMap‖ := by rfl

/-- Nonnegativity of `mixingSpectralNorm`. -/
theorem mixingSpectralNorm_nonneg (W : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ mixingSpectralNorm W :=
  norm_nonneg _

private lemma exists_adj_ne_of_walk {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) {z : V → ℝ} (hne : z u ≠ z w) : ∃ i j : V, G.Adj i j ∧ z i ≠ z j := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons u u' w hadj q ih =>
    by_cases hstep : z u = z u'
    · exact ih (hstep ▸ hne)
    · exact ⟨u, u', hadj, hstep⟩

private lemma sum_doublyStochastic_sub_sq {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m)) (z : Fin m → ℝ) :
    ∑ i, ∑ j, M i j * (z i - z j) ^ 2 =
      2 * (∑ i, z i ^ 2 - ∑ i, ∑ j, M i j * z i * z j) := by
  have hrow : ∑ i, ∑ j, M i j * z i ^ 2 = ∑ i, z i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hM i, one_mul]
  have hcol : ∑ i, ∑ j, M i j * z j ^ 2 = ∑ j, z j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hM j, one_mul]
  have hexp : ∑ i, ∑ j, M i j * (z i - z j) ^ 2 =
      (∑ i, ∑ j, M i j * z i ^ 2) - 2 * (∑ i, ∑ j, M i j * z i * z j) +
        ∑ i, ∑ j, M i j * z j ^ 2 := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hrow, hcol]; ring

private lemma dotProduct_mulVec_self (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ ((Bᵀ * B) *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_toEuclideanLin_sub_lt_of_ne_zero {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hG : G.Connected) (hW : IsMixingMatrix G W)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    ‖(Matrix.toEuclideanLin (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)))) v‖ < ‖v‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr hG.nonempty)
  set J : Matrix (Fin m) (Fin m) ℝ := (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
  set μ : ℝ := (m : ℝ)⁻¹ * ∑ j, v.ofLp j
  set z : Fin m → ℝ := fun i ↦ v.ofLp i - μ
  have hz_sum : ∑ i, z i = 0 := by
    simp [z, μ, Finset.sum_sub_distrib, mul_inv_cancel_left₀ hm_pos.ne']
  have hv_sq : ‖v‖ ^ 2 = (m : ℝ) * μ ^ 2 + ∑ i, z i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hvi : ∀ i, ‖v i‖ ^ 2 = z i ^ 2 + 2 * μ * z i + μ ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      change v.ofLp i ^ 2 = (v.ofLp i - μ) ^ 2 + 2 * μ * (v.ofLp i - μ) + μ ^ 2; ring
    simp only [hvi, Finset.sum_add_distrib, ← Finset.mul_sum, hz_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hWJ_eq : (W - J) *ᵥ v.ofLp = W *ᵥ z := by
    ext i
    calc
      ((W - J) *ᵥ v.ofLp) i = ∑ j, (W i j - (m : ℝ)⁻¹) * v.ofLp j := by
        simp [Matrix.mulVec, dotProduct, J]
      _ = (∑ j, W i j * v.ofLp j) - (∑ j, W i j) * μ := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, μ, hW.sum_row i, one_mul]
      _ = (W *ᵥ z) i := by
        simp [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hTv_sq : ‖(Matrix.toEuclideanLin (W - J)) v‖ ^ 2 = ∑ k, ((W *ᵥ z) k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; change (((W - J) *ᵥ v.ofLp) k) ^ 2 = ((W *ᵥ z) k) ^ 2
    rw [hWJ_eq]
  by_cases hz0 : z = 0
  · have hTv0 : ‖(Matrix.toEuclideanLin (W - J)) v‖ = 0 := by
      refine sq_eq_zero_iff.mp ?_; rw [hTv_sq, hz0, Matrix.mulVec_zero]; simp
    rw [hTv0]; exact norm_pos_iff.mpr hv
  · set M : Matrix (Fin m) (Fin m) ℝ := Wᵀ * W
    have hM : M ∈ doublyStochastic ℝ (Fin m) := Submonoid.mul_mem _
      (transpose_mem_doublyStochastic_iff.mpr hW.mem_doublyStochastic) hW.mem_doublyStochastic
    have hWz_eq : ∑ k, ((W *ᵥ z) k) ^ 2 = ∑ i, ∑ j, M i j * z i * z j := by
      have hdot : (W *ᵥ z) ⬝ᵥ (W *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := dotProduct_mulVec_self W z
      simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, sq, mul_assoc, mul_left_comm]
        using hdot
    obtain ⟨i₁, hi₁⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz0
    obtain ⟨i₂, hi₂⟩ : ∃ j, z i₁ ≠ z j := by
      by_contra! hconst
      have hsum_const : ∑ j : Fin m, z j = (m : ℝ) * z i₁ := by simp [← hconst]
      rw [hz_sum] at hsum_const
      exact hi₁ ((mul_eq_zero.mp hsum_const.symm).resolve_left hm_pos.ne')
    obtain ⟨p⟩ := hG i₁ i₂
    obtain ⟨i₀, j₀, hadj₀, hzij₀⟩ := exists_adj_ne_of_walk p hi₂
    have hM_edge_pos : 0 < M i₀ j₀ := by
      have hterm : 0 < W i₀ i₀ * W i₀ j₀ := mul_pos (hW.diag_pos i₀) (hW.pos_of_adj hadj₀)
      have hle : W i₀ i₀ * W i₀ j₀ ≤ ∑ k, W k i₀ * W k j₀ :=
        Finset.single_le_sum (f := fun k ↦ W k i₀ * W k j₀)
          (fun k _ ↦ mul_nonneg (hW.nonneg k i₀) (hW.nonneg k j₀)) (Finset.mem_univ i₀)
      simpa [M, Matrix.mul_apply] using hterm.trans_le hle
    have hdir_pos : 0 < ∑ i, ∑ j, M i j * (z i - z j) ^ 2 := by
      have hterm : 0 < M i₀ j₀ * (z i₀ - z j₀) ^ 2 :=
        mul_pos hM_edge_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hzij₀))
      have hinner_le : M i₀ j₀ * (z i₀ - z j₀) ^ 2 ≤ ∑ j, M i₀ j * (z i₀ - z j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ M i₀ j * (z i₀ - z j) ^ 2)
          (fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hM) (sq_nonneg _))
          (Finset.mem_univ j₀)
      have houter_le : ∑ j, M i₀ j * (z i₀ - z j) ^ 2 ≤ ∑ i, ∑ j, M i j * (z i - z j) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ ∑ j, M i j * (z i - z j) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (nonneg_of_mem_doublyStochastic hM) (sq_nonneg _))
          (Finset.mem_univ i₀)
      exact hterm.trans_le (hinner_le.trans houter_le)
    rw [sum_doublyStochastic_sub_sq hM z, ← hWz_eq] at hdir_pos
    have hsq_lt : ‖(Matrix.toEuclideanLin (W - J)) v‖ ^ 2 < ‖v‖ ^ 2 := by
      rw [hTv_sq, hv_sq]; nlinarith [sq_nonneg μ]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

/-- **Strict spectral-norm contraction (`β < 1`):** for any connected communication graph `G` and
mixing matrix `W` satisfying `IsMixingMatrix G W`, `mixingSpectralNorm W < 1`. -/
theorem mixingSpectralNorm_lt_one {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.Connected) (hW : IsMixingMatrix G W) : mixingSpectralNorm W < 1 := by
  obtain ⟨i₀⟩ := hG.nonempty
  set J : Matrix (Fin m) (Fin m) ℝ := (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
  set T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin (W - J)).toContinuousLinearMap
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
  obtain ⟨v₀, hv₀S, hv₀_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMaxOn
    hS_ne (continuous_norm.comp T.continuous).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀S
  have hv₀_ne : v₀ ≠ 0 := by intro h0; simp [h0] at hv₀_norm
  have hle : ‖T‖ ≤ ‖T v₀‖ := by
    refine T.opNorm_le_bound (norm_nonneg (T v₀)) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have huS : ‖x‖⁻¹ • x ∈ S := by
        simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
          inv_mul_cancel₀ hxpos.ne']
      have hmax : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T v₀‖ := hv₀_max huS
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)] at hmax
      linarith [(inv_mul_le_iff₀ hxpos).mp hmax]
  have hlt : ‖T v₀‖ < 1 := by
    simpa [T, J, hv₀_norm] using norm_toEuclideanLin_sub_lt_of_ne_zero hG hW hv₀_ne
  exact hle.trans_lt hlt

/-- Positive semidefiniteness of `mixingSpectralNorm W ^ 2 • 1 - (W - J)ᵀ * (W - J)`, enabling
Kronecker-lift operator-norm bounds across arbitrary local dimension `d`. -/
theorem posSemidef_mixingSpectralNorm_sq_sub (W : Matrix (Fin m) (Fin m) ℝ) :
    (mixingSpectralNorm W ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)))ᵀ *
        (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)))).PosSemidef := by
  set A : Matrix (Fin m) (Fin m) ℝ := W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
  set T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hsymm : (‖T‖ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hv_sq : ‖v‖ ^ 2 = x ⬝ᵥ x := by rw [PiLp.norm_sq_eq_of_L2]; simp [v, dotProduct, sq]
  have hTv_sq : ‖T v‖ ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
    have h1 : ‖T v‖ ^ 2 = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]; rfl
    rw [h1, dotProduct_mulVec_self]
  have hbound : ‖T v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2
  rw [hv_sq, hTv_sq] at hbound
  simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg, mixingSpectralNorm_def, A, T] using hbound

/-- Kronecker-lifted spectral bound `‖kronIdMap (W - J) X‖ ≤ mixingSpectralNorm W * ‖X‖` on
`PiLp 2` over `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_kronIdMap_sub_avgMatrix_le (W : Matrix (Fin m) (Fin m) ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.kronIdMap (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))) X‖ ≤
      mixingSpectralNorm W * ‖X‖ :=
  Matrix.norm_kronIdMap_le_of_mul_transpose (mixingSpectralNorm_nonneg W)
    (posSemidef_mixingSpectralNorm_sq_sub W) X

/-- On centered consensus-disagreement states `X - dgdAvgVec X`, applying `kronIdMap W` coincides
with applying `kronIdMap (W - m⁻¹ • 1 1ᵀ)`. -/
theorem kronIdMap_sub_dgdAvgVec_eq (W : Matrix (Fin m) (Fin m) ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    Matrix.kronIdMap W (X - dgdAvgVec X) =
      Matrix.kronIdMap (W - (m : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))) (X - dgdAvgVec X) := by
  rw [Matrix.kronIdMap_sub, LinearMap.sub_apply]
  have hJ : Matrix.kronIdMap ((m : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)))
      (X - dgdAvgVec X) = 0 :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ by
      simp only [Matrix.kronIdMap_apply, PiLp.sub_apply, dgdAvgVec_apply, PiLp.zero_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      rw [← Finset.smul_sum, sum_sub_dgdAvg, smul_zero]
  rw [hJ, sub_zero]

/-- For a doubly stochastic matrix `W`, consensus error commutes with `kronIdMap W`:
`kronIdMap W X - dgdAvgVec (kronIdMap W X) = kronIdMap W (X - dgdAvgVec X)`. -/
theorem kronIdMap_sub_dgdAvgVec_kronIdMap {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin m))
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    Matrix.kronIdMap W X - dgdAvgVec (Matrix.kronIdMap W X) =
      Matrix.kronIdMap W (X - dgdAvgVec X) := by
  have hfix : Matrix.kronIdMap W (dgdAvgVec X) = dgdAvgVec X :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ by
      simp only [Matrix.kronIdMap_apply, dgdAvgVec_apply]
      rw [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]
  rw [map_sub, hfix, dgdAvgVec_def, dgdAvg_kronIdMap_of_mem_doublyStochastic hW, ← dgdAvgVec_def]

/-- Norm contraction `‖kronIdMap W (X - dgdAvgVec X)‖ ≤ mixingSpectralNorm W * ‖X - dgdAvgVec X‖`
on consensus disagreement states in `PiLp 2`. -/
theorem norm_kronIdMap_sub_dgdAvgVec_le (W : Matrix (Fin m) (Fin m) ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.kronIdMap W (X - dgdAvgVec X)‖ ≤ mixingSpectralNorm W * ‖X - dgdAvgVec X‖ := by
  rw [kronIdMap_sub_dgdAvgVec_eq]; exact norm_kronIdMap_sub_avgMatrix_le W (X - dgdAvgVec X)

/-- Agentwise squared-norm mixing inequality
`∑ i, ‖∑ j, W i j • (X j - dgdAvg X)‖ ^ 2 ≤ mixingSpectralNorm W ^ 2 * ∑ i, ‖X i - dgdAvg X‖ ^ 2`.
-/
theorem sum_norm_mixing_sub_dgdAvg_sq_le (W : Matrix (Fin m) (Fin m) ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ∑ i, ‖∑ j, W i j • (X j - dgdAvg X)‖ ^ 2 ≤
      mixingSpectralNorm W ^ 2 * ∑ i, ‖X i - dgdAvg X‖ ^ 2 := by
  have hsq : ‖Matrix.kronIdMap W (X - dgdAvgVec X)‖ ^ 2 ≤
      (mixingSpectralNorm W * ‖X - dgdAvgVec X‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_kronIdMap_sub_dgdAvgVec_le W X) 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simpa only [Matrix.kronIdMap_apply, PiLp.sub_apply, dgdAvgVec_apply] using hsq

/-- **Consensus mixing contraction** for a connected graph `G` and mixing matrix `W`: the spectral
norm `β = mixingSpectralNorm W` satisfies `β < 1` and contracts squared consensus deviations by
`β ^ 2` across all local dimensions `d`. -/
theorem mixingSpectralNorm_lt_one_and_sum_sq_le {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hG : G.Connected) (hW : IsMixingMatrix G W)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    mixingSpectralNorm W < 1 ∧
      ∑ i, ‖∑ j, W i j • (X j - dgdAvg X)‖ ^ 2 ≤
        mixingSpectralNorm W ^ 2 * ∑ i, ‖X i - dgdAvg X‖ ^ 2 :=
  ⟨mixingSpectralNorm_lt_one hG hW, sum_norm_mixing_sub_dgdAvg_sq_le W X⟩

end MixingAndSpectralNorm

/-! ### 2. Non-Degenerate Multi-Agent Benchmark Witness (Non-Convex Local Cost, Asymmetric `W`) -/

section BenchmarkWitness

/-- Concrete 3-agent local cost family on `EuclideanSpace ℝ (Fin 2)`: agents `0` and `1` are
strongly convex quadratics, while agent `2` is strictly concave (`-(3 / 2) * ‖x‖ ^ 2`). -/
noncomputable def dgdBenchCost : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ (4 : ℝ) / 2 * ‖x‖ ^ 2 + 0
  | 1 => fun x ↦ (2 : ℝ) / 2 * ‖x‖ ^ 2 + 0
  | 2 => fun x ↦ (-3 : ℝ) / 2 * ‖x‖ ^ 2 + 0

/-- Definitional characterization of `dgdBenchCost`. -/
theorem dgdBenchCost_def :
    (∀ x, dgdBenchCost 0 x = (4 : ℝ) / 2 * ‖x‖ ^ 2 + 0) ∧
      (∀ x, dgdBenchCost 1 x = (2 : ℝ) / 2 * ‖x‖ ^ 2 + 0) ∧
      ∀ x, dgdBenchCost 2 x = (-3 : ℝ) / 2 * ‖x‖ ^ 2 + 0 := by
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Local smoothness constants `(4, 2, 3)` for `dgdBenchCost`. -/
def dgdBenchLip : Fin 3 → ℝ
  | 0 => 4
  | 1 => 2
  | 2 => 3

/-- Definitional characterization of `dgdBenchLip`. -/
theorem dgdBenchLip_def : dgdBenchLip 0 = 4 ∧ dgdBenchLip 1 = 2 ∧ dgdBenchLip 2 = 3 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete non-symmetric doubly stochastic `3 × 3` circulant mixing matrix on `Fin 3`. -/
noncomputable def dgdBenchMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (1 / 2 : ℝ) else if j = i + 1 then (1 / 3 : ℝ) else (1 / 6 : ℝ)

/-- Definitional formula for `dgdBenchMatrix`. -/
theorem dgdBenchMatrix_def :
    dgdBenchMatrix = Matrix.of fun i j : Fin 3 ↦
      if i = j then (1 / 2 : ℝ) else if j = i + 1 then (1 / 3 : ℝ) else (1 / 6 : ℝ) := by rfl

@[simp, grind =] theorem dgdBenchMatrix_apply (i j : Fin 3) :
    dgdBenchMatrix i j =
      if i = j then (1 / 2 : ℝ) else if j = i + 1 then (1 / 3 : ℝ) else (1 / 6 : ℝ) := by rfl

/-- `dgdBenchCost` satisfies `IsSmoothCostFamily dgdBenchLip dgdBenchCost`. -/
theorem isSmoothCostFamily_dgdBenchCost : IsSmoothCostFamily dgdBenchLip dgdBenchCost := by
  rw [isSmoothCostFamily_iff]; intro i; fin_cases i
  · refine ⟨by norm_num [dgdBenchLip],
      fun z ↦ (TauCeti.hasGradientAt_mul_norm_sq_add 4 0 z).differentiableAt, fun x y ↦ ?_⟩
    change ‖∇ (fun z ↦ (4 : ℝ) / 2 * ‖z‖ ^ 2 + 0) y -
        ∇ (fun z ↦ (4 : ℝ) / 2 * ‖z‖ ^ 2 + 0) x‖ ≤ 4 * ‖y - x‖
    rw [TauCeti.gradient_mul_norm_sq_add 4 0 y, TauCeti.gradient_mul_norm_sq_add 4 0 x,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · refine ⟨by norm_num [dgdBenchLip],
      fun z ↦ (TauCeti.hasGradientAt_mul_norm_sq_add 2 0 z).differentiableAt, fun x y ↦ ?_⟩
    change ‖∇ (fun z ↦ (2 : ℝ) / 2 * ‖z‖ ^ 2 + 0) y -
        ∇ (fun z ↦ (2 : ℝ) / 2 * ‖z‖ ^ 2 + 0) x‖ ≤ 2 * ‖y - x‖
    rw [TauCeti.gradient_mul_norm_sq_add 2 0 y, TauCeti.gradient_mul_norm_sq_add 2 0 x,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · refine ⟨by norm_num [dgdBenchLip],
      fun z ↦ (TauCeti.hasGradientAt_mul_norm_sq_add (-3) 0 z).differentiableAt, fun x y ↦ ?_⟩
    change ‖∇ (fun z ↦ (-3 : ℝ) / 2 * ‖z‖ ^ 2 + 0) y -
        ∇ (fun z ↦ (-3 : ℝ) / 2 * ‖z‖ ^ 2 + 0) x‖ ≤ 3 * ‖y - x‖
    rw [TauCeti.gradient_mul_norm_sq_add (-3) 0 y, TauCeti.gradient_mul_norm_sq_add (-3) 0 x,
      ← smul_sub, norm_smul]; norm_num

/-- Agent `2`'s local cost in `dgdBenchCost` is genuinely non-convex on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem not_convexOn_dgdBenchCost_two : ¬ ConvexOn ℝ Set.univ (dgdBenchCost 2) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmid := hconv.2 (mem_univ e₀) (mem_univ (-e₀)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by module
  rw [hzero] at hmid
  change (-3 : ℝ) / 2 * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 0 ≤
    (1 / 2 : ℝ) * ((-3 : ℝ) / 2 * ‖e₀‖ ^ 2 + 0) +
      (1 / 2 : ℝ) * ((-3 : ℝ) / 2 * ‖-e₀‖ ^ 2 + 0) at hmid
  rw [norm_zero, norm_neg, he₀] at hmid; norm_num at hmid

/-- Despite agent `2` being non-convex, the average total cost `dgdTotalCost dgdBenchCost` equals
`(1 / 2) * ‖x‖ ^ 2` and is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_dgdTotalCost_dgdBenchCost :
    StrongConvexOn Set.univ 1 (dgdTotalCost dgdBenchCost) := by
  have heq : dgdTotalCost dgdBenchCost =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
    ext x; rw [dgdTotalCost_def, Fin.sum_univ_three]
    change (3 : ℝ)⁻¹ * (((4 : ℝ) / 2 * ‖x‖ ^ 2 + 0) + ((2 : ℝ) / 2 * ‖x‖ ^ 2 + 0) +
      ((-3 : ℝ) / 2 * ‖x‖ ^ 2 + 0)) = (1 : ℝ) / 2 * ‖x‖ ^ 2; ring
  rw [heq]; exact TauCeti.strongConvexOn_half_mul_norm_sq 1

/-- `dgdBenchMatrix` is genuinely non-symmetric (`dgdBenchMatrixᵀ ≠ dgdBenchMatrix`) and satisfies
`IsMixingMatrix ⊤ dgdBenchMatrix` on the connected complete graph `⊤ : SimpleGraph (Fin 3)`. -/
theorem isMixingMatrix_dgdBenchMatrix :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      dgdBenchMatrixᵀ ≠ dgdBenchMatrix ∧
      IsMixingMatrix (⊤ : SimpleGraph (Fin 3)) dgdBenchMatrix := by
  refine ⟨SimpleGraph.connected_top, fun hsymm ↦ ?_, ?_⟩
  · have h01 := congrFun (congrFun hsymm 0) 1
    norm_num [Matrix.transpose_apply, dgdBenchMatrix_apply] at h01
  · refine ⟨?_, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> norm_num [dgdBenchMatrix_apply]
      · fin_cases i <;> simp [Fin.sum_univ_three, dgdBenchMatrix_apply] <;> norm_num
      · fin_cases j <;> simp [Fin.sum_univ_three, dgdBenchMatrix_apply] <;> norm_num
    · fin_cases i <;> norm_num [dgdBenchMatrix_apply]
    · fin_cases i <;> fin_cases j <;> simp_all [dgdBenchMatrix_apply]

/-- Strict spectral contraction `mixingSpectralNorm dgdBenchMatrix < 1` on the concrete 3-agent
benchmark mixing matrix. -/
theorem mixingSpectralNorm_dgdBenchMatrix_lt_one :
    mixingSpectralNorm dgdBenchMatrix < 1 :=
  mixingSpectralNorm_lt_one isMixingMatrix_dgdBenchMatrix.1 isMixingMatrix_dgdBenchMatrix.2.2

end BenchmarkWitness

end Papers.arxiv_2203_09079
