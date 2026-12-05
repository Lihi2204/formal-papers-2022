module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.RowSumBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Zhou–Trinajstić and Harary-Index Bounds on the Spectral Radius of $RD_\alpha(G)$

This module establishes the Zhou–Trinajstić quadratic-mean lower bound and root-ratio upper bound
for nonnegative irreducible symmetric matrices (with repaired bipartite biregular equality
characterizations and a real-carrier counterexample to the incomplete row-only bipartite
condition), then specializes them to $RD_\alpha(G) = \alpha RT(G) + (1 - \alpha) RD(G)$ to obtain
quadratic-mean, root-ratio, and Harary-index bounds on $\rho(RD_\alpha(G))$, $\rho(RD(G))$, and
$\rho(RQ(G))$ under standard Lean axioms.

## Main declarations

- **Zhou–Trinajstić matrix bounds and incomplete bipartite counterexample**:
  `IsBipartiteRowRegularBlock`, `IsBipartiteBiregularBlock`, `zhouCounterexampleBlock`,
  `zhouCounterexampleMatrix`, `isBipartiteRowRegularBlock_zhouCounterexampleMatrix_strict_bounds`,
  `sqrt_sum_rowSum_sq_div_card_le_realSpectralRadius`,
  `realSpectralRadius_le_sup_sum_mul_sqrt_rowSum_div`,
  `realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_card_iff`,
  `realSpectralRadius_eq_sup_sum_mul_sqrt_rowSum_div_iff`.
- **Quadratic-mean and root-ratio bounds on $\rho(RD_\alpha(G))$**:
  `Connected.sqrt_sum_reciprocalTransmission_sq_div_card_le`,
  `Connected.genReciprocalDistSpectralRadius_le_sup_add_sum_sqrt_div`,
  `Connected.genReciprocalDistSpectralRadius_eq_sqrt_sum_sq_div_card_iff`,
  `Connected.genReciprocalDistSpectralRadius_eq_sup_add_sum_sqrt_div_iff`,
  `genReciprocalDistSpectralRadius_one_pathGraph_three_sqrt_div_errata`.
- **Harary-index lower bounds and specializations**:
  `Connected.two_mul_hararyIndex_div_card_le_genReciprocalDistSpectralRadius`,
  `Connected.genReciprocalDistSpectralRadius_eq_two_mul_hararyIndex_div_card_iff`,
  `Connected.two_mul_hararyIndex_div_card_le_reciprocalDistSpectralRadius`,
  `Connected.reciprocalDistSpectralRadius_eq_two_mul_hararyIndex_div_card_iff`,
  `Connected.four_mul_hararyIndex_div_card_le_reciprocalSignlessLapSpectralRadius`,
  `Connected.reciprocalSignlessLapSpectralRadius_eq_four_mul_hararyIndex_div_card_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 3
(Lines 552–597): Lemma 3.17 (L552–563), Theorem 3.18 (L565–579), and Corollary 3.19 with its
concluding remark (L583–597).

## Formalization Notes

1. **Lemma 3.17 (L552–563)**: Bipartite equality case omits column-sum regularity of $C$
   (row-sum regularity of $C^{\mathrm{T}}$); counterexample on `Fin 5`
   (`isBipartiteRowRegularBlock_zhouCounterexampleMatrix_strict_bounds`).
2. **Theorem 3.18 (L565–579)**: Upper-bound equality omits $\alpha < 1$; counterexample on $P_3$ at
   $\alpha = 1$ (`genReciprocalDistSpectralRadius_one_pathGraph_three_sqrt_div_errata`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 5. Zhou–Trinajstić Bounds and Incomplete Bipartite Counterexample -/

section ZhouTrinajsticBounds

universe u

/-- Incomplete bipartite block condition from the source text, requiring a partition
`e : A ⊕ B ≃ V` with `M.submatrix e e = fromBlocks 0 C Cᵀ 0` and constant row sums of `C`,
without requiring constant row sums of `Cᵀ`. -/
def IsBipartiteRowRegularBlock {V : Type u} (M : Matrix V V ℝ) : Prop :=
  ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
    (e : A ⊕ B ≃ V) (C : Matrix A B ℝ),
    M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0 ∧
      ∃ r₁ : ℝ, ∀ a : A, ∑ b : B, C a b = r₁

theorem isBipartiteRowRegularBlock_def {V : Type u} (M : Matrix V V ℝ) :
    IsBipartiteRowRegularBlock M =
      ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
        (e : A ⊕ B ≃ V) (C : Matrix A B ℝ),
        M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0 ∧
          ∃ r₁ : ℝ, ∀ a : A, ∑ b : B, C a b = r₁ := by rfl

@[simp, grind =] theorem isBipartiteRowRegularBlock_iff {V : Type u}
    (M : Matrix V V ℝ) :
    IsBipartiteRowRegularBlock M ↔
      ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
        (e : A ⊕ B ≃ V) (C : Matrix A B ℝ),
        M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0 ∧
          ∃ r₁ : ℝ, ∀ a : A, ∑ b : B, C a b = r₁ := by rfl

/-- Repaired bipartite biregular block condition: there exist nonempty finite types `A, B`, an
equivalence `e : A ⊕ B ≃ V`, and `C : Matrix A B ℝ` such that
`M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0`, all row sums of `C` are equal, and all row sums of
`Cᵀ` (column sums of `C`) are equal. -/
def IsBipartiteBiregularBlock {V : Type u} (M : Matrix V V ℝ) : Prop :=
  ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
    (e : A ⊕ B ≃ V) (C : Matrix A B ℝ),
    M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0 ∧
      (∃ r₁ : ℝ, ∀ a : A, ∑ b : B, C a b = r₁) ∧
      (∃ r₂ : ℝ, ∀ b : B, ∑ a : A, Cᵀ b a = r₂)

theorem isBipartiteBiregularBlock_def {V : Type u} (M : Matrix V V ℝ) :
    IsBipartiteBiregularBlock M =
      ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
        (e : A ⊕ B ≃ V) (C : Matrix A B ℝ),
        M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0 ∧
          (∃ r₁ : ℝ, ∀ a : A, ∑ b : B, C a b = r₁) ∧
          (∃ r₂ : ℝ, ∀ b : B, ∑ a : A, Cᵀ b a = r₂) := by rfl

@[simp, grind =] theorem isBipartiteBiregularBlock_iff {V : Type u}
    (M : Matrix V V ℝ) :
    IsBipartiteBiregularBlock M ↔
      ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
        (e : A ⊕ B ≃ V) (C : Matrix A B ℝ),
        M.submatrix e e = Matrix.fromBlocks 0 C Cᵀ 0 ∧
          (∃ r₁ : ℝ, ∀ a : A, ∑ b : B, C a b = r₁) ∧
          (∃ r₂ : ℝ, ∀ b : B, ∑ a : A, Cᵀ b a = r₂) := by rfl

/-- `2 × 3` off-diagonal block with `2` on `(0, 0)` and `(1, 1)` and `1` elsewhere, having constant
row sums `4` and unequal column sums `(3, 3, 2)`. -/
def zhouCounterexampleBlock : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if (i : ℕ) = (j : ℕ) then 2 else 1

theorem zhouCounterexampleBlock_def :
    zhouCounterexampleBlock =
      Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if (i : ℕ) = (j : ℕ) then (2 : ℝ) else 1 := by rfl

@[simp, grind =] theorem zhouCounterexampleBlock_apply (i : Fin 2) (j : Fin 3) :
    zhouCounterexampleBlock i j = if (i : ℕ) = (j : ℕ) then 2 else 1 := by rfl

/-- Symmetric nonnegative irreducible `5 × 5` bipartite block matrix with constant row sums on `C`
yet strict inequalities in both Zhou–Trinajstić bounds. -/
def zhouCounterexampleMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.fromBlocks 0 zhouCounterexampleBlock zhouCounterexampleBlockᵀ 0).submatrix
    (finSumFinEquiv (m := 2) (n := 3)).symm (finSumFinEquiv (m := 2) (n := 3)).symm

theorem zhouCounterexampleMatrix_def :
    zhouCounterexampleMatrix =
      (Matrix.fromBlocks 0 zhouCounterexampleBlock zhouCounterexampleBlockᵀ 0).submatrix
        (finSumFinEquiv (m := 2) (n := 3)).symm (finSumFinEquiv (m := 2) (n := 3)).symm := by rfl

private def zhouEntry : Fin 5 → Fin 5 → ℝ
  | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 2
  | 0, 3 | 0, 4 | 1, 2 | 1, 4 | 2, 1 | 3, 0 | 4, 0 | 4, 1 => 1
  | _, _ => 0

private def zhouRowSum : Fin 5 → ℝ
  | 0 | 1 => 4
  | 2 | 3 => 3
  | 4 => 2

/-- **Source discrepancy counterexample**: `zhouCounterexampleMatrix` is nonnegative, symmetric,
irreducible, and satisfies `IsBipartiteRowRegularBlock`, yet both Zhou–Trinajstić inequalities are
strict (`√(54 / 5) < √11 < 2√3`). -/
theorem isBipartiteRowRegularBlock_zhouCounterexampleMatrix_strict_bounds :
    let M := zhouCounterexampleMatrix
    M.IsSymm ∧ M.IsIrreducible ∧ IsBipartiteRowRegularBlock M ∧
      Real.sqrt ((∑ i : Fin 5, (∑ j : Fin 5, M i j) ^ 2) / (Fintype.card (Fin 5) : ℝ)) <
        M.realSpectralRadius ∧
      M.realSpectralRadius <
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin 5 ↦
          ∑ j : Fin 5, M i j * Real.sqrt ((∑ k : Fin 5, M j k) / ∑ k : Fin 5, M i k) := by
  intro M
  let e : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv
  have hsub : M.submatrix e e =
      Matrix.fromBlocks 0 zhouCounterexampleBlock zhouCounterexampleBlockᵀ 0 := by
    ext x y; simp [M, zhouCounterexampleMatrix_def, e]
  have hC_pos : ∀ (a : Fin 2) (b : Fin 3), 0 < zhouCounterexampleBlock a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp
  have hnn : ∀ i j : Fin 5, 0 ≤ M i j := fun i j ↦ by
    have h := congrFun (congrFun hsub (e.symm i)) (e.symm j)
    simp only [Matrix.submatrix_apply, e.apply_symm_apply] at h; rw [h]
    rcases e.symm i with a | b <;> rcases e.symm j with a' | b' <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply,
        zhouCounterexampleBlock_apply, le_refl]
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hsymm : M.IsSymm := by
    ext i j
    have h1 := congrFun (congrFun hsub (e.symm j)) (e.symm i)
    have h2 := congrFun (congrFun hsub (e.symm i)) (e.symm j)
    simp only [Matrix.submatrix_apply, e.apply_symm_apply] at h1 h2
    rw [Matrix.transpose_apply, h1, h2]
    rcases e.symm i with a | b <;> rcases e.symm j with a' | b' <;> simp
  have hirr : M.IsIrreducible := by
    refine ⟨hnn, fun i j ↦ ?_⟩
    let _ : Quiver (Fin 5) := M.toQuiver
    have hAB : ∀ (a : Fin 2) (b : Fin 3), 0 < M (e (.inl a)) (e (.inr b)) := fun a b ↦ by
      have h := congrFun (congrFun hsub (.inl a)) (.inr b); simpa using h.trans_gt (hC_pos a b)
    have hBA : ∀ (b : Fin 3) (a : Fin 2), 0 < M (e (.inr b)) (e (.inl a)) := fun b a ↦ by
      have h := congrFun (congrFun hsub (.inr b)) (.inl a); simpa using h.trans_gt (hC_pos a b)
    obtain ⟨xi, hxi⟩ : ∃ x, e x = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain ⟨xj, hxj⟩ : ∃ x, e x = j := ⟨e.symm j, e.apply_symm_apply j⟩
    subst hxi hxj
    rcases xi with a | b <;> rcases xj with a' | b'
    · refine ⟨(Quiver.Hom.toPath (PLift.up (hAB a 0))).comp
        (Quiver.Hom.toPath (PLift.up (hBA 0 a'))), ?_⟩
      rw [@Quiver.Path.length_comp (Fin 5) M.toQuiver,
        @Quiver.Path.length_toPath (Fin 5) M.toQuiver,
        @Quiver.Path.length_toPath (Fin 5) M.toQuiver]; omega
    · refine ⟨Quiver.Hom.toPath (PLift.up (hAB a b')), ?_⟩
      rw [@Quiver.Path.length_toPath (Fin 5) M.toQuiver]; exact Nat.one_pos
    · refine ⟨Quiver.Hom.toPath (PLift.up (hBA b a')), ?_⟩
      rw [@Quiver.Path.length_toPath (Fin 5) M.toQuiver]; exact Nat.one_pos
    · refine ⟨(Quiver.Hom.toPath (PLift.up (hBA b 0))).comp
        (Quiver.Hom.toPath (PLift.up (hAB 0 b'))), ?_⟩
      rw [@Quiver.Path.length_comp (Fin 5) M.toQuiver,
        @Quiver.Path.length_toPath (Fin 5) M.toQuiver,
        @Quiver.Path.length_toPath (Fin 5) M.toQuiver]; omega
  have hrow_reg : IsBipartiteRowRegularBlock M := by
    refine ⟨Fin 2, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
      e, zhouCounterexampleBlock, hsub, 4, fun a ↦ ?_⟩
    fin_cases a <;>
      simp only [Fin.sum_univ_three, zhouCounterexampleBlock_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, Nat.reduceEqDiff] <;>
      norm_num
  have he0 : (finSumFinEquiv (m := 2) (n := 3)).symm 0 = .inl 0 := by decide
  have he1 : (finSumFinEquiv (m := 2) (n := 3)).symm 1 = .inl 1 := by decide
  have he2 : (finSumFinEquiv (m := 2) (n := 3)).symm 2 = .inr 0 := by decide
  have he3 : (finSumFinEquiv (m := 2) (n := 3)).symm 3 = .inr 1 := by decide
  have he4 : (finSumFinEquiv (m := 2) (n := 3)).symm 4 = .inr 2 := by decide
  have hM_val : ∀ i j : Fin 5, M i j = zhouEntry i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [M, zhouCounterexampleMatrix_def, he0, he1, he2, he3, he4, zhouEntry]
  have hd : ∀ i : Fin 5, ∑ j : Fin 5, M i j = zhouRowSum i := fun i ↦ by
    simp_rw [hM_val]
    fin_cases i <;> simp only [Fin.sum_univ_five, Fin.isValue, zhouEntry, zhouRowSum] <;> norm_num
  have hrad : M.realSpectralRadius = Real.sqrt 11 := by
    let v : Fin 5 → ℝ
      | 0 | 1 => Real.sqrt 11
      | 2 | 3 => 3
      | 4 => 2
    have hv_pos : ∀ i : Fin 5, 0 < v i := fun i ↦ by
      fin_cases i <;> dsimp only [v] <;> positivity
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hv_pos ?_
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp_rw [hM_val]
    have hsq11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
    fin_cases i <;>
      simp only [Fin.sum_univ_five, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zhouEntry, v] <;>
      linarith
  refine ⟨hsymm, hirr, hrow_reg, ?_, ?_⟩
  · rw [hrad, Fintype.card_fin, Nat.cast_ofNat]
    simp_rw [hd]
    have hsum54 : (∑ i : Fin 5, zhouRowSum i ^ 2) / (5 : ℝ) = 54 / 5 := by
      simp only [Fin.sum_univ_five, zhouRowSum]; norm_num
    rw [hsum54]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hrad]
    have h2 : Real.sqrt 11 <
        ∑ j : Fin 5, M 2 j * Real.sqrt ((∑ k : Fin 5, M j k) / ∑ k : Fin 5, M 2 k) := by
      have hterm : (∑ j : Fin 5, M 2 j *
          Real.sqrt ((∑ k : Fin 5, M j k) / ∑ k : Fin 5, M 2 k)) = 3 * Real.sqrt (4 / 3) := by
        simp_rw [hd, hM_val]
        simp only [Fin.sum_univ_five, zhouEntry, zhouRowSum]; ring
      rw [hterm]
      have h12 : 3 * Real.sqrt (4 / 3) = Real.sqrt 12 := by
        rw [show (12 : ℝ) = 3 ^ 2 * (4 / 3) by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h12]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact h2.trans_le (Finset.le_sup'
      (f := fun i : Fin 5 ↦ ∑ j : Fin 5, M i j *
        Real.sqrt ((∑ k : Fin 5, M j k) / ∑ k : Fin 5, M i k)) (Finset.mem_univ 2))

private lemma rowSum_pos_of_isIrreducible {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) (i : V) : 0 < ∑ j : V, M i j := by
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨r, hr, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hnn : 0 ≤ ∑ j : V, M i j := Finset.sum_nonneg fun j _ ↦ hM.nonneg i j
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hall0 : ∀ j : V, M i j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hM.nonneg i k).mp h0.symm j (Finset.mem_univ j)
  have hrow := congrFun hMv i
  simp only [Matrix.mulVec, dotProduct, hall0, zero_mul, Finset.sum_const_zero, Pi.smul_apply,
    smul_eq_mul] at hrow
  exact (mul_pos hr (hv i)).ne' hrow.symm

private lemma maxEigenvalue_mul_self_eq_sq {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ}
    (hS : M.IsSymm) (hM : M.IsIrreducible) :
    (show (M * M).IsSymm by rw [Matrix.IsSymm, Matrix.transpose_mul, hS.eq]).maxEigenvalue =
      M.realSpectralRadius ^ 2 := by
  let hS2 : (M * M).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hS.eq]
  have hnn2 : ∀ i j : V, 0 ≤ (M * M) i j := fun i j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.nonneg i k) (hM.nonneg k j)
  obtain ⟨r, -, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hr : M.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hM.nonneg hv hMv
  have hM2v : (M * M) *ᵥ v = (r ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, hMv, smul_smul, sq]
  rw [← hS2.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn2, hr]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn2 hv hM2v

private lemma dotProduct_mul_self_ones {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hS : M.IsSymm) :
    Function.const V (1 : ℝ) ⬝ᵥ ((M * M) *ᵥ Function.const V (1 : ℝ)) =
      ∑ i : V, (∑ j : V, M i j) ^ 2 := by
  let ones : V → ℝ := Function.const V 1
  have hMo : M *ᵥ ones = fun i : V ↦ ∑ j : V, M i j := by
    ext i; simp [ones, Matrix.mulVec, dotProduct]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, hMo]
  simp [dotProduct, sq]

/-- Zhou–Trinajstić quadratic-mean lower bound on `M.realSpectralRadius` for a symmetric
irreducible nonnegative matrix `M`. -/
theorem sqrt_sum_rowSum_sq_div_card_le_realSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hS : M.IsSymm) (hM : M.IsIrreducible) :
    Real.sqrt ((∑ i : V, (∑ j : V, M i j) ^ 2) / (Fintype.card V : ℝ)) ≤
      M.realSpectralRadius := by
  let hS2 : (M * M).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hS.eq]
  let ones : V → ℝ := Function.const V 1
  have h11 : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [ones, dotProduct]
  have hray := hS2.dotProduct_mulVec_le_maxEigenvalue_mul ones
  rw [dotProduct_mul_self_ones hS, h11, maxEigenvalue_mul_self_eq_sq hS hM] at hray
  have hdiv : (∑ i : V, (∑ j : V, M i j) ^ 2) / (Fintype.card V : ℝ) ≤
      M.realSpectralRadius ^ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hray
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq M.realSpectralRadius_nonneg)

private lemma isIrreducible_scale_rowSum {V : Type*} {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) {y : V → ℝ} (hy : ∀ i, 0 < y i) :
    (Matrix.of fun i j : V ↦ M i j * (y j / y i)).IsIrreducible := by
  set B : Matrix V V ℝ := Matrix.of fun i j ↦ M i j * (y j / y i)
  refine ⟨fun i j ↦ mul_nonneg (hM.nonneg i j) (div_nonneg (hy j).le (hy i).le), fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hM.connected i j
  have hmap : ∀ {a b : V} (q : @Quiver.Path V M.toQuiver a b),
      ∃ q' : @Quiver.Path V B.toQuiver a b,
        @Quiver.Path.length V B.toQuiver a b q' = @Quiver.Path.length V M.toQuiver a b q := by
    intro a b q; induction q with
    | nil => exact ⟨@Quiver.Path.nil V B.toQuiver a, rfl⟩
    | @cons c d q₀ e ih =>
      obtain ⟨q', hlen⟩ := ih
      have he' : 0 < B c d := mul_pos e.down (div_pos (hy d) (hy c))
      exact ⟨@Quiver.Path.cons V B.toQuiver a c d q' (PLift.up he'),
        by simp [@Quiver.Path.length_cons V B.toQuiver,
          @Quiver.Path.length_cons V M.toQuiver, hlen]⟩
  obtain ⟨q', hlen⟩ := hmap p
  exact ⟨q', hlen ▸ hp⟩

/-- Zhou–Trinajstić root-ratio upper bound on `M.realSpectralRadius` for an irreducible nonnegative
matrix `M`. -/
theorem realSpectralRadius_le_sup_sum_mul_sqrt_rowSum_div {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsIrreducible) :
    M.realSpectralRadius ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        ∑ j : V, M i j * Real.sqrt ((∑ k : V, M j k) / ∑ k : V, M i k) := by
  let y : V → ℝ := fun i ↦ Real.sqrt (∑ k : V, M i k)
  have hy : ∀ i : V, 0 < y i := fun i ↦ Real.sqrt_pos.mpr (rowSum_pos_of_isIrreducible hM i)
  set B : Matrix V V ℝ := Matrix.of fun i j ↦ M i j * (y j / y i)
  have hBirr : B.IsIrreducible := isIrreducible_scale_rowSum hM hy
  obtain ⟨r, -, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hr : M.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hM.nonneg hv hMv
  let w : V → ℝ := fun i ↦ v i / y i
  have hw : ∀ i : V, 0 < w i := fun i ↦ div_pos (hv i) (hy i)
  have hBw : B *ᵥ w = r • w := by
    ext i; have hi := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have hsum : (∑ j : V, B i j * w j) = (∑ j : V, M i j * v j) / y i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hyj : y j ≠ 0 := (hy j).ne'
      simp only [B, Matrix.of_apply, w]; field_simp [hyj]
    rw [hsum, hi, mul_div_assoc]
  have hBrad : B.realSpectralRadius = M.realSpectralRadius := by
    rw [hr]; exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hBirr.nonneg hw hBw
  rw [← hBrad]
  refine (realSpectralRadius_le_sup_rowSum hBirr).trans_eq
    (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [B, Matrix.of_apply, y, Real.sqrt_div (rowSum_pos_of_isIrreducible hM j).le]

private lemma const_or_bipartite_of_min_max_edges {V : Type u} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hS : M.IsSymm) (hM : M.IsIrreducible)
    (hmin_edge : ∀ i j : V,
      (∑ k : V, M i k) = (Finset.univ.inf' Finset.univ_nonempty fun u : V ↦ ∑ k : V, M u k) →
      0 < M i j →
      (∑ k : V, M j k) = Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ ∑ k : V, M u k)
    (hmax_edge : ∀ i j : V,
      (∑ k : V, M i k) = (Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ ∑ k : V, M u k) →
      0 < M i j →
      (∑ k : V, M j k) = Finset.univ.inf' Finset.univ_nonempty fun u : V ↦ ∑ k : V, M u k) :
    (∃ r : ℝ, ∀ i : V, ∑ j : V, M i j = r) ∨ IsBipartiteBiregularBlock M := by
  classical
  set d : V → ℝ := fun i ↦ ∑ k : V, M i k
  set dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  set dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hle : dmin ≤ dmax := (Finset.inf'_le d (Finset.mem_univ imin)).trans
    (Finset.le_sup' d (Finset.mem_univ imin))
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine Or.inl ⟨dmin, fun i ↦ le_antisymm ?_ (Finset.inf'_le d (Finset.mem_univ i))⟩
    exact (Finset.le_sup' d (Finset.mem_univ i)).trans_eq heq.symm
  · right
    have hd_two : ∀ v : V, d v = dmin ∨ d v = dmax := fun v ↦ by
      obtain ⟨p, -⟩ := hM.connected imin v
      have hwalk :
          ∀ {w : V} (_ : @Quiver.Path V M.toQuiver imin w), d w = dmin ∨ d w = dmax := by
        intro w q; induction q with
        | nil => exact Or.inl himin.symm
        | @cons a b _ e ih =>
          rcases ih with ha | ha
          · exact Or.inr (hmin_edge a b ha e.down)
          · exact Or.inl (hmax_edge a b ha e.down)
      exact hwalk p
    let A := {v : V // d v = dmin}
    let B := {v : V // ¬ d v = dmin}
    have hB_eq : ∀ b : B, d b.1 = dmax := fun b ↦ (hd_two b.1).resolve_left b.2
    have hA_ne : Nonempty A := ⟨⟨imin, himin.symm⟩⟩
    have hB_ne : Nonempty B := ⟨⟨imax, by rw [← himax]; exact hlt.ne'⟩⟩
    let e : A ⊕ B ≃ V := Equiv.sumCompl (fun v : V ↦ d v = dmin)
    let C : Matrix A B ℝ := Matrix.of fun a b ↦ M a.1 b.1
    have hAA : ∀ a₁ a₂ : A, M a₁.1 a₂.1 = 0 := fun a₁ a₂ ↦ by
      by_contra hne
      have hpos : 0 < M a₁.1 a₂.1 := lt_of_le_of_ne (hM.nonneg _ _) (Ne.symm hne)
      exact hlt.ne (a₂.2.symm.trans (hmin_edge a₁.1 a₂.1 a₁.2 hpos))
    have hBB : ∀ b₁ b₂ : B, M b₁.1 b₂.1 = 0 := fun b₁ b₂ ↦ by
      by_contra hne
      have hpos : 0 < M b₁.1 b₂.1 := lt_of_le_of_ne (hM.nonneg _ _) (Ne.symm hne)
      exact b₂.2 (hmax_edge b₁.1 b₂.1 (hB_eq b₁) hpos)
    refine ⟨A, B, inferInstance, inferInstance, hA_ne, hB_ne, e, C, ?_, ⟨dmin, fun a ↦ ?_⟩,
      ⟨dmax, fun b ↦ ?_⟩⟩
    · ext x y
      rcases x with a | b <;> rcases y with a' | b'
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        exact hAA a a'
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, C, Matrix.of_apply]; rfl
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, C,
          Matrix.of_apply]
        exact congrFun (congrFun hS a'.1) b.1
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        exact hBB b b'
    · have hsum := Fintype.sum_equiv e (fun x ↦ M a.1 (e x)) (fun v ↦ M a.1 v) fun _ ↦ rfl
      rw [Fintype.sum_sum_type] at hsum
      have h0 : ∑ a' : A, M a.1 (e (.inl a')) = 0 := Finset.sum_eq_zero fun a' _ ↦ hAA a a'
      have hC : ∑ b : B, M a.1 (e (.inr b)) = ∑ b : B, C a b := rfl
      linarith [a.2]
    · have hsum := Fintype.sum_equiv e (fun x ↦ M b.1 (e x)) (fun v ↦ M b.1 v) fun _ ↦ rfl
      rw [Fintype.sum_sum_type] at hsum
      have h0 : ∑ b' : B, M b.1 (e (.inr b')) = 0 := Finset.sum_eq_zero fun b' _ ↦ hBB b b'
      have hCt : ∑ a : A, M b.1 (e (.inl a)) = ∑ a : A, Cᵀ b a :=
        Finset.sum_congr rfl fun a _ ↦ congrFun (congrFun hS a.1) b.1
      linarith [hB_eq b]

private lemma both_zhou_equalities_of_const_or_bipartite {V : Type u} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsIrreducible)
    (h : (∃ r : ℝ, ∀ i : V, ∑ j : V, M i j = r) ∨ IsBipartiteBiregularBlock M) :
    Real.sqrt ((∑ i : V, (∑ j : V, M i j) ^ 2) / (Fintype.card V : ℝ)) = M.realSpectralRadius ∧
      M.realSpectralRadius =
        Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
          ∑ j : V, M i j * Real.sqrt ((∑ k : V, M j k) / ∑ k : V, M i k) := by
  rcases h with ⟨c, hc⟩ | ⟨A, B, _, _, _, _, e, C, hsub, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    have hc_pos : 0 < c := hc i₀ ▸ rowSum_pos_of_isIrreducible hM i₀
    have hrad : M.realSpectralRadius = c := by
      refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (v := Function.const V 1)
        hM.nonneg (fun _ ↦ zero_lt_one) ?_
      ext i; simp [Matrix.mulVec, dotProduct, hc i]
    refine ⟨?_, ?_⟩
    · simp_rw [hc, hrad]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Real.sqrt_sq hc_pos.le]
    · rw [hrad]; symm
      refine (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_).trans
        (Finset.sup'_const Finset.univ_nonempty c)
      simp_rw [hc]; rw [div_self hc_pos.ne', Real.sqrt_one]
      simp [hc i]
  · have hr₂' : ∀ b : B, ∑ a : A, C a b = r₂ := fun b ↦ by
      simpa only [Matrix.transpose_apply] using hr₂ b
    have hdA : ∀ a : A, ∑ v : V, M (e (.inl a)) v = r₁ := fun a ↦ by
      rw [← Fintype.sum_equiv e (fun x ↦ M (e (.inl a)) (e x)) (fun v ↦ M (e (.inl a)) v)
        (fun _ ↦ rfl), Fintype.sum_sum_type]
      have h1 : ∀ a' : A, M (e (.inl a)) (e (.inl a')) = 0 := fun a' ↦ by
        simpa using congrFun (congrFun hsub (.inl a)) (.inl a')
      have h2 : ∀ b : B, M (e (.inl a)) (e (.inr b)) = C a b := fun b ↦ by
        simpa using congrFun (congrFun hsub (.inl a)) (.inr b)
      simp_rw [h1, h2]; simp [hr₁ a]
    have hdB : ∀ b : B, ∑ v : V, M (e (.inr b)) v = r₂ := fun b ↦ by
      rw [← Fintype.sum_equiv e (fun x ↦ M (e (.inr b)) (e x)) (fun v ↦ M (e (.inr b)) v)
        (fun _ ↦ rfl), Fintype.sum_sum_type]
      have h1 : ∀ a : A, M (e (.inr b)) (e (.inl a)) = C a b := fun a ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsub (.inr b)) (.inl a)
      have h2 : ∀ b' : B, M (e (.inr b)) (e (.inr b')) = 0 := fun b' ↦ by
        simpa using congrFun (congrFun hsub (.inr b)) (.inr b')
      simp_rw [h1, h2]; simp [hr₂' b]
    obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
    have hr₁_pos : 0 < r₁ := hdA a₀ ▸ rowSum_pos_of_isIrreducible hM (e (.inl a₀))
    have hr₂_pos : 0 < r₂ := hdB b₀ ▸ rowSum_pos_of_isIrreducible hM (e (.inr b₀))
    let w : V → ℝ := fun v ↦ Real.sqrt (∑ k : V, M v k)
    have hw_pos : ∀ v : V, 0 < w v := fun v ↦
      Real.sqrt_pos.mpr (rowSum_pos_of_isIrreducible hM v)
    have hMw : M *ᵥ w = Real.sqrt (r₁ * r₂) • w := by
      ext v
      rw [Matrix.mulVec, dotProduct,
        ← Fintype.sum_equiv e (fun x ↦ M v (e x) * w (e x)) (fun u ↦ M v u * w u) (fun _ ↦ rfl),
        Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul]
      obtain ⟨x, rfl⟩ := e.surjective v
      rcases x with a | b
      · have h1 : ∀ a' : A, M (e (.inl a)) (e (.inl a')) = 0 := fun a' ↦ by
          simpa using congrFun (congrFun hsub (.inl a)) (.inl a')
        have h2 : ∀ b : B, M (e (.inl a)) (e (.inr b)) = C a b := fun b ↦ by
          simpa using congrFun (congrFun hsub (.inl a)) (.inr b)
        simp_rw [h1, h2, zero_mul, Finset.sum_const_zero, zero_add, w, hdB, ← Finset.sum_mul,
          hr₁ a, hdA a, Real.sqrt_mul hr₁_pos.le]
        exact (calc Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt r₁ =
              Real.sqrt r₁ ^ 2 * Real.sqrt r₂ := by ring
          _ = r₁ * Real.sqrt r₂ := by rw [Real.sq_sqrt hr₁_pos.le]).symm
      · have h1 : ∀ a : A, M (e (.inr b)) (e (.inl a)) = C a b := fun a ↦ by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsub (.inr b)) (.inl a)
        have h2 : ∀ b' : B, M (e (.inr b)) (e (.inr b')) = 0 := fun b' ↦ by
          simpa using congrFun (congrFun hsub (.inr b)) (.inr b')
        simp_rw [h1, h2, zero_mul, Finset.sum_const_zero, add_zero, w, hdA, ← Finset.sum_mul,
          hr₂' b, hdB b, Real.sqrt_mul hr₁_pos.le]
        exact (calc Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt r₂ =
              Real.sqrt r₂ ^ 2 * Real.sqrt r₁ := by ring
          _ = r₂ * Real.sqrt r₁ := by rw [Real.sq_sqrt hr₂_pos.le]).symm
    have hrad : M.realSpectralRadius = Real.sqrt (r₁ * r₂) :=
      Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hM.nonneg hw_pos hMw
    have hAB : (Fintype.card A : ℝ) * r₁ = (Fintype.card B : ℝ) * r₂ := by
      have hs1 : ∑ a : A, ∑ b : B, C a b = (Fintype.card A : ℝ) * r₁ := by simp [hr₁]
      have hs2 : ∑ a : A, ∑ b : B, C a b = (Fintype.card B : ℝ) * r₂ := by
        rw [Finset.sum_comm (f := fun a b ↦ C a b)]; simp [hr₂']
      exact hs1.symm.trans hs2
    refine ⟨?_, ?_⟩
    · have hsum_sq : (∑ v : V, (∑ k : V, M v k) ^ 2) = (Fintype.card V : ℝ) * (r₁ * r₂) := by
        rw [← Fintype.sum_equiv e (fun x ↦ (∑ k : V, M (e x) k) ^ 2)
          (fun v ↦ (∑ k : V, M v k) ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type]
        simp_rw [hdA, hdB]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card V : ℝ) = (Fintype.card A : ℝ) + (Fintype.card B : ℝ) := by
          rw [← Fintype.card_congr e, Fintype.card_sum, Nat.cast_add]
        rw [hcard]; nlinarith [hAB]
      rw [hsum_sq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), hrad]
    · rw [hrad]; symm
      refine (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_).trans
        (Finset.sup'_const Finset.univ_nonempty (Real.sqrt (r₁ * r₂)))
      have hi := congrFun hMw i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      have hwi : w i ≠ 0 := (hw_pos i).ne'
      have hterm : (∑ j : V, M i j * Real.sqrt ((∑ k : V, M j k) / ∑ k : V, M i k)) =
          (∑ j : V, M i j * w j) / w i := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [w, Real.sqrt_div (rowSum_pos_of_isIrreducible hM j).le, mul_div_assoc]
      rw [hterm, hi, mul_div_cancel_right₀ _ hwi]

/-- Repaired lower-bound equality characterization in the Zhou–Trinajstić inequality: equality holds
if and only if all row sums of `M` are equal or `M` is a bipartite biregular block matrix. -/
theorem realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_card_iff {V : Type u} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hS : M.IsSymm) (hM : M.IsIrreducible) :
    M.realSpectralRadius =
        Real.sqrt ((∑ i : V, (∑ j : V, M i j) ^ 2) / (Fintype.card V : ℝ)) ↔
      (∃ r : ℝ, ∀ i : V, ∑ j : V, M i j = r) ∨ IsBipartiteBiregularBlock M := by
  refine ⟨fun heq ↦ ?_, fun h ↦ (both_zhou_equalities_of_const_or_bipartite hM h).1.symm⟩
  let hS2 : (M * M).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hS.eq]
  let ones : V → ℝ := Function.const V 1
  set d : V → ℝ := fun i ↦ ∑ k : V, M i k
  have hd_apply : ∀ i : V, ∑ k : V, M i k = d i := fun _ ↦ rfl
  have hsq : (∑ i : V, d i ^ 2) = M.realSpectralRadius ^ 2 * (Fintype.card V : ℝ) := by
    have h1 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))]
      at h1
    exact (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mp h1.symm
  have hdot : ones ⬝ᵥ ((M * M) *ᵥ ones) = hS2.maxEigenvalue * (ones ⬝ᵥ ones) := by
    have h2 : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [ones, dotProduct]
    rw [dotProduct_mul_self_ones hS, h2, maxEigenvalue_mul_self_eq_sq hS hM]
    exact hsq
  have heig := hS2.mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
  rw [maxEigenvalue_mul_self_eq_sq hS hM] at heig
  have hMd : ∀ i : V, ∑ j : V, M i j * d j = M.realSpectralRadius ^ 2 := fun i ↦ by
    have hi := congrFun heig i
    rw [← Matrix.mulVec_mulVec] at hi
    have hMo : M *ᵥ ones = d := by ext j; simp [ones, d, Matrix.mulVec, dotProduct]
    rw [hMo] at hi; simpa [Matrix.mulVec, dotProduct, ones] using hi
  set dmin := Finset.univ.inf' Finset.univ_nonempty d
  set dmax := Finset.univ.sup' Finset.univ_nonempty d
  obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hdmin_eq : d imin = dmin := himin.symm
  have hdmax_eq : d imax = dmax := himax.symm
  have hle1 : M.realSpectralRadius ^ 2 ≤ dmin * dmax := by
    rw [← hMd imin]
    calc ∑ j : V, M imin j * d j ≤ ∑ j : V, M imin j * dmax :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' d (Finset.mem_univ j)) (hM.nonneg _ _)
      _ = dmin * dmax := by rw [← Finset.sum_mul, hd_apply imin, hdmin_eq]
  have hle2 : dmin * dmax ≤ M.realSpectralRadius ^ 2 := by
    rw [← hMd imax]
    calc dmin * dmax = ∑ j : V, M imax j * dmin := by
          rw [← Finset.sum_mul, hd_apply imax, hdmax_eq, mul_comm]
      _ ≤ ∑ j : V, M imax j * d j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le d (Finset.mem_univ j)) (hM.nonneg _ _)
  have hr2 : M.realSpectralRadius ^ 2 = dmin * dmax := le_antisymm hle1 hle2
  refine const_or_bipartite_of_min_max_edges hS hM (fun i j hi hij ↦ ?_) (fun i j hi hij ↦ ?_)
  · have hsum0 : ∑ k : V, M i k * (dmax - d k) = 0 := by
      have hexp : ∑ k : V, M i k * (dmax - d k) = d i * dmax - ∑ k : V, M i k * d k := by
        rw [← hd_apply i, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, show d i = dmin from hi, hMd i, hr2, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hM.nonneg i k) (sub_nonneg.mpr (Finset.le_sup' d (Finset.mem_univ k)))).mp
      hsum0 j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hij.ne')).symm
  · have hsum0 : ∑ k : V, M i k * (d k - dmin) = 0 := by
      have hexp : ∑ k : V, M i k * (d k - dmin) = (∑ k : V, M i k * d k) - d i * dmin := by
        rw [← hd_apply i, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, show d i = dmax from hi, hMd i, hr2]; ring
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hM.nonneg i k) (sub_nonneg.mpr (Finset.inf'_le d (Finset.mem_univ k)))).mp
      hsum0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hij.ne')

/-- Repaired upper-bound equality characterization in the Zhou–Trinajstić inequality: equality holds
if and only if all row sums of `M` are equal or `M` is a bipartite biregular block matrix. -/
theorem realSpectralRadius_eq_sup_sum_mul_sqrt_rowSum_div_iff {V : Type u} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hS : M.IsSymm) (hM : M.IsIrreducible) :
    M.realSpectralRadius =
        (Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
          ∑ j : V, M i j * Real.sqrt ((∑ k : V, M j k) / ∑ k : V, M i k)) ↔
      (∃ r : ℝ, ∀ i : V, ∑ j : V, M i j = r) ∨ IsBipartiteBiregularBlock M := by
  refine ⟨fun heq ↦ ?_, fun h ↦ (both_zhou_equalities_of_const_or_bipartite hM h).2⟩
  set d : V → ℝ := fun i ↦ ∑ k : V, M i k
  have hd_apply : ∀ i : V, ∑ k : V, M i k = d i := fun _ ↦ rfl
  let y : V → ℝ := fun i ↦ Real.sqrt (d i)
  have hy : ∀ i : V, 0 < y i := fun i ↦ Real.sqrt_pos.mpr (rowSum_pos_of_isIrreducible hM i)
  set B : Matrix V V ℝ := Matrix.of fun i j ↦ M i j * (y j / y i)
  have hBirr : B.IsIrreducible := isIrreducible_scale_rowSum hM hy
  obtain ⟨r, -, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hr : M.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hM.nonneg hv hMv
  let w : V → ℝ := fun i ↦ v i / y i
  have hw : ∀ i : V, 0 < w i := fun i ↦ div_pos (hv i) (hy i)
  have hBw : B *ᵥ w = r • w := by
    ext i; have hi := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have hsum : (∑ j : V, B i j * w j) = (∑ j : V, M i j * v j) / y i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hyj : y j ≠ 0 := (hy j).ne'
      simp only [B, Matrix.of_apply, w]; field_simp [hyj]
    rw [hsum, hi, mul_div_assoc]
  have hBrad : B.realSpectralRadius = M.realSpectralRadius := by
    rw [hr]; exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hBirr.nonneg hw hBw
  have heqB : B.realSpectralRadius =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, B i j := by
    rw [hBrad, heq]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [B, y, d, Real.sqrt_div (rowSum_pos_of_isIrreducible hM j).le]
  have hallB := (realSpectralRadius_eq_sup_rowSum_iff hBirr).mp heqB
  have hMy : ∀ i : V, ∑ j : V, M i j * y j = M.realSpectralRadius * y i := fun i ↦ by
    have hrow : ∑ j : V, B i j = M.realSpectralRadius := by
      rw [← hBrad, heqB]; symm
      exact le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hallB u i).le)
        (Finset.le_sup' (f := fun u : V ↦ ∑ j : V, B u j) (Finset.mem_univ i))
    have hdiv : (∑ j : V, M i j * y j) / y i = ∑ j : V, B i j := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by simp [B, mul_div_assoc]
    exact (div_eq_iff (hy i).ne').mp (hdiv.trans hrow)
  set dmin := Finset.univ.inf' Finset.univ_nonempty d
  set dmax := Finset.univ.sup' Finset.univ_nonempty d
  obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hdmin_eq : d imin = dmin := himin.symm
  have hdmax_eq : d imax = dmax := himax.symm
  have hdmin_nn : 0 ≤ dmin := hdmin_eq ▸ (rowSum_pos_of_isIrreducible hM imin).le
  have hdmax_nn : 0 ≤ dmax := hdmax_eq ▸ (rowSum_pos_of_isIrreducible hM imax).le
  have hy_le : ∀ j : V, Real.sqrt dmin ≤ y j ∧ y j ≤ Real.sqrt dmax := fun j ↦
    ⟨Real.sqrt_le_sqrt (Finset.inf'_le d (Finset.mem_univ j)),
      Real.sqrt_le_sqrt (Finset.le_sup' d (Finset.mem_univ j))⟩
  have hle1 : M.realSpectralRadius * Real.sqrt dmin ≤ dmin * Real.sqrt dmax := by
    have h := hMy imin; simp only [y, hdmin_eq] at h; rw [← h]
    calc ∑ j : V, M imin j * Real.sqrt (d j) ≤ ∑ j : V, M imin j * Real.sqrt dmax :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_le j).2 (hM.nonneg _ _)
      _ = dmin * Real.sqrt dmax := by rw [← Finset.sum_mul, hd_apply imin, hdmin_eq]
  have hle2 : dmax * Real.sqrt dmin ≤ M.realSpectralRadius * Real.sqrt dmax := by
    have h := hMy imax; simp only [y, hdmax_eq] at h; rw [← h]
    calc dmax * Real.sqrt dmin = ∑ j : V, M imax j * Real.sqrt dmin := by
          rw [← Finset.sum_mul, hd_apply imax, hdmax_eq]
      _ ≤ ∑ j : V, M imax j * Real.sqrt (d j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_le j).1 (hM.nonneg _ _)
  have hsq_min : Real.sqrt dmin * Real.sqrt dmax * Real.sqrt dmin = dmin * Real.sqrt dmax := by
    calc Real.sqrt dmin * Real.sqrt dmax * Real.sqrt dmin =
          Real.sqrt dmin ^ 2 * Real.sqrt dmax := by ring
      _ = dmin * Real.sqrt dmax := by rw [Real.sq_sqrt hdmin_nn]
  have hsq_max : Real.sqrt dmin * Real.sqrt dmax * Real.sqrt dmax = dmax * Real.sqrt dmin := by
    calc Real.sqrt dmin * Real.sqrt dmax * Real.sqrt dmax =
          Real.sqrt dmax ^ 2 * Real.sqrt dmin := by ring
      _ = dmax * Real.sqrt dmin := by rw [Real.sq_sqrt hdmax_nn]
  have hr_eq : M.realSpectralRadius = Real.sqrt dmin * Real.sqrt dmax := by
    have hdmin_pos : 0 < Real.sqrt dmin :=
      Real.sqrt_pos.mpr (hdmin_eq ▸ rowSum_pos_of_isIrreducible hM imin)
    have hdmax_pos : 0 < Real.sqrt dmax :=
      Real.sqrt_pos.mpr (hdmax_eq ▸ rowSum_pos_of_isIrreducible hM imax)
    exact le_antisymm
      (le_of_mul_le_mul_right (hle1.trans_eq hsq_min.symm) hdmin_pos)
      (le_of_mul_le_mul_right (hsq_max.trans_le hle2) hdmax_pos)
  refine const_or_bipartite_of_min_max_edges hS hM (fun i j hi hij ↦ ?_) (fun i j hi hij ↦ ?_)
  · have hsum0 : ∑ k : V, M i k * (Real.sqrt dmax - y k) = 0 := by
      have hexp : ∑ k : V, M i k * (Real.sqrt dmax - y k) =
          d i * Real.sqrt dmax - ∑ k : V, M i k * y k := by
        rw [← hd_apply i, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hMy i, show y i = Real.sqrt dmin by simp [y, show d i = dmin from hi],
        show d i = dmin from hi, hr_eq, hsq_min, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hM.nonneg i k) (sub_nonneg.mpr (hy_le k).2)).mp hsum0 j (Finset.mem_univ j)
    have hyj : y j = Real.sqrt dmax :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hij.ne')).symm
    have hsq := congrArg (· ^ 2) hyj
    have hdj_nn : 0 ≤ d j := (rowSum_pos_of_isIrreducible hM j).le
    rw [show y j = Real.sqrt (d j) from rfl, Real.sq_sqrt hdj_nn, Real.sq_sqrt hdmax_nn] at hsq
    exact hsq
  · have hsum0 : ∑ k : V, M i k * (y k - Real.sqrt dmin) = 0 := by
      have hexp : ∑ k : V, M i k * (y k - Real.sqrt dmin) =
          (∑ k : V, M i k * y k) - d i * Real.sqrt dmin := by
        rw [← hd_apply i, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hMy i, show y i = Real.sqrt dmax by simp [y, show d i = dmax from hi],
        show d i = dmax from hi, hr_eq, hsq_max, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hM.nonneg i k) (sub_nonneg.mpr (hy_le k).1)).mp hsum0 j (Finset.mem_univ j)
    have hyj : y j = Real.sqrt dmin :=
      sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hij.ne')
    have hsq := congrArg (· ^ 2) hyj
    have hdj_nn : 0 ≤ d j := (rowSum_pos_of_isIrreducible hM j).le
    rw [show y j = Real.sqrt (d j) from rfl, Real.sq_sqrt hdj_nn, Real.sq_sqrt hdmin_nn] at hsq
    exact hsq

end ZhouTrinajsticBounds

/-! ### 6. Quadratic-Mean and Root-Ratio Bounds on $\rho(RD_\alpha(G))$ and $\alpha = 1$ Erratum -/

section ZhouTrinajsticGraphBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma regular_of_bipartite_genReciprocalDistMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα1 : α < 1)
    (hbip : IsBipartiteBiregularBlock (genReciprocalDistMatrix α G)) :
    IsReciprocalTransmissionRegularGraph G := by
  obtain ⟨A, B, _, _, hAne, hBne, e, C, hsub, -⟩ := hbip
  rcases subsingleton_or_nontrivial A with hAsub | hAnt
  · rcases subsingleton_or_nontrivial B with hBsub | hBnt
    · obtain ⟨a₀⟩ := hAne; obtain ⟨b₀⟩ := hBne
      rw [isReciprocalTransmissionRegularGraph_iff_forall_eq]
      have htwo : ∀ w : V, w = e (.inl a₀) ∨ w = e (.inr b₀) := fun w ↦ by
        obtain ⟨x, rfl⟩ := e.surjective w
        rcases x with a | b
        · exact Or.inl (congrArg (e ∘ Sum.inl) (Subsingleton.elim a a₀))
        · exact Or.inr (congrArg (e ∘ Sum.inr) (Subsingleton.elim b b₀))
      have hne : e (.inl a₀) ≠ e (.inr b₀) := fun h ↦ Sum.inl_ne_inr (e.injective h)
      have hRTr : reciprocalTransmission G (e (.inl a₀)) =
          reciprocalTransmission G (e (.inr b₀)) := by
        have he1 : Finset.univ.erase (e (.inl a₀)) = {e (.inr b₀)} := by
          ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
          exact ⟨fun hw ↦ (htwo w).resolve_left hw, fun hw ↦ hw ▸ hne.symm⟩
        have he2 : Finset.univ.erase (e (.inr b₀)) = {e (.inl a₀)} := by
          ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
          exact ⟨fun hw ↦ (htwo w).resolve_right hw, fun hw ↦ hw ▸ hne⟩
        rw [reciprocalTransmission_eq_sum_erase, reciprocalTransmission_eq_sum_erase,
          he1, he2, Finset.sum_singleton, Finset.sum_singleton, G.dist_comm]
      intro u v
      rcases htwo u with rfl | rfl <;> rcases htwo v with rfl | rfl
      · rfl
      · exact hRTr
      · exact hRTr.symm
      · rfl
    · obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
      have h0 : genReciprocalDistMatrix α G (e (.inr b₁)) (e (.inr b₂)) = 0 := by
        simpa using congrFun (congrFun hsub (.inr b₁)) (.inr b₂)
      have hpos : 0 < genReciprocalDistMatrix α G (e (.inr b₁)) (e (.inr b₂)) := by
        rw [genReciprocalDistMatrix_apply_ne α G (fun h ↦ hb (Sum.inr.inj (e.injective h)))]
        exact mul_pos (sub_pos.mpr hα1) (Connected.reciprocalDistMatrix_pos_of_ne hG
          (fun h ↦ hb (Sum.inr.inj (e.injective h))))
      exact absurd h0 hpos.ne'
  · obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne A
    have h0 : genReciprocalDistMatrix α G (e (.inl a₁)) (e (.inl a₂)) = 0 := by
      simpa using congrFun (congrFun hsub (.inl a₁)) (.inl a₂)
    have hpos : 0 < genReciprocalDistMatrix α G (e (.inl a₁)) (e (.inl a₂)) := by
      rw [genReciprocalDistMatrix_apply_ne α G (fun h ↦ ha (Sum.inl.inj (e.injective h)))]
      exact mul_pos (sub_pos.mpr hα1) (Connected.reciprocalDistMatrix_pos_of_ne hG
        (fun h ↦ ha (Sum.inl.inj (e.injective h))))
    exact absurd h0 hpos.ne'

private lemma zhouUpperTerm_genReciprocalDistMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (α : ℝ) (u : V) :
    (∑ v : V, genReciprocalDistMatrix α G u v *
        Real.sqrt ((∑ k : V, genReciprocalDistMatrix α G v k) /
          ∑ k : V, genReciprocalDistMatrix α G u k)) =
      α * reciprocalTransmission G u +
        (1 - α) * ∑ v ∈ Finset.univ.erase u,
          (1 / (G.dist u v : ℝ)) *
            Real.sqrt (reciprocalTransmission G v / reciprocalTransmission G u) := by
  simp_rw [sum_genReciprocalDistMatrix_row]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), genReciprocalDistMatrix_apply_self,
    div_self (Connected.reciprocalTransmission_pos hG u).ne', Real.sqrt_one, mul_one,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [genReciprocalDistMatrix_apply_ne α G (Finset.mem_erase.mp hv).1.symm,
    reciprocalDistMatrix_apply, one_div]; ring

/-- Quadratic-mean lower bound on `genReciprocalDistSpectralRadius α G` for a connected graph `G`
and `0 ≤ α ≤ 1`. -/
theorem Connected.sqrt_sum_reciprocalTransmission_sq_div_card_le
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.sqrt ((∑ u : V, reciprocalTransmission G u ^ 2) / (Fintype.card V : ℝ)) ≤
      genReciprocalDistSpectralRadius α G := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [genReciprocalDistSpectralRadius_subsingleton]
    have h0 : ∑ u : V, reciprocalTransmission G u ^ 2 = 0 := Finset.sum_eq_zero fun u _ ↦ by
      rw [reciprocalTransmission_eq_zero_of_subsingleton G u, sq, mul_zero]
    rw [h0, zero_div, Real.sqrt_zero]
  · rcases eq_or_lt_of_le hα1 with rfl | hlt
    · rw [genReciprocalDistSpectralRadius_one]
      have hsum : ∑ u : V, reciprocalTransmission G u ^ 2 ≤
          (Fintype.card V : ℝ) * maxReciprocalTransmission G ^ 2 := by
        calc ∑ u : V, reciprocalTransmission G u ^ 2 ≤
              ∑ _ : V, maxReciprocalTransmission G ^ 2 :=
              Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (reciprocalTransmission_nonneg G u)
                (le_maxReciprocalTransmission G u) 2
          _ = (Fintype.card V : ℝ) * maxReciprocalTransmission G ^ 2 := by simp
      have hdiv : (∑ u : V, reciprocalTransmission G u ^ 2) / (Fintype.card V : ℝ) ≤
          maxReciprocalTransmission G ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]; linarith
      obtain ⟨u₀⟩ := hG.nonempty
      exact (Real.sqrt_le_sqrt hdiv).trans_eq
        (Real.sqrt_sq ((reciprocalTransmission_nonneg G u₀).trans
          (le_maxReciprocalTransmission G u₀)))
    · rw [genReciprocalDistSpectralRadius_def]
      have h := sqrt_sum_rowSum_sq_div_card_le_realSpectralRadius
        (isSymm_genReciprocalDistMatrix α G)
        (Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hlt)
      simpa only [sum_genReciprocalDistMatrix_row] using h

/-- Root-ratio upper bound on `genReciprocalDistSpectralRadius α G` for a connected graph `G` and
`0 ≤ α ≤ 1`. -/
theorem Connected.genReciprocalDistSpectralRadius_le_sup_add_sum_sqrt_div [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G ≤
      Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        α * reciprocalTransmission G u +
          (1 - α) * ∑ v ∈ Finset.univ.erase u,
            (1 / (G.dist u v : ℝ)) *
              Real.sqrt (reciprocalTransmission G v / reciprocalTransmission G u) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [genReciprocalDistSpectralRadius_subsingleton]
    have h0 : (Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        α * reciprocalTransmission G u +
          (1 - α) * ∑ v ∈ Finset.univ.erase u,
            (1 / (G.dist u v : ℝ)) *
              Real.sqrt (reciprocalTransmission G v / reciprocalTransmission G u)) = 0 :=
      (Finset.sup'_congr Finset.univ_nonempty rfl (g := fun _ : V ↦ (0 : ℝ)) fun u _ ↦ by
        have herase : Finset.univ.erase u = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
            (Finset.mem_erase.mp hv).1 (Subsingleton.elim v u)
        rw [reciprocalTransmission_eq_zero_of_subsingleton G u, herase]; simp).trans (by simp)
    exact h0.symm.le
  · rcases eq_or_lt_of_le hα1 with rfl | hlt
    · rw [genReciprocalDistSpectralRadius_one, maxReciprocalTransmission_def]
      exact (Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦ by simp).le
    · rw [genReciprocalDistSpectralRadius_def]
      exact (realSpectralRadius_le_sup_sum_mul_sqrt_rowSum_div
        (Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hlt)).trans_eq
        (Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦
          zhouUpperTerm_genReciprocalDistMatrix hG α u)

/-- Lower equality in the quadratic-mean bound holds if and only if `G` is reciprocal transmission
regular (for all `0 ≤ α ≤ 1`). -/
theorem Connected.genReciprocalDistSpectralRadius_eq_sqrt_sum_sq_div_card_iff
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G =
        Real.sqrt ((∑ u : V, reciprocalTransmission G u ^ 2) / (Fintype.card V : ℝ)) ↔
      IsReciprocalTransmissionRegularGraph G := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine iff_of_true ?_ ((isReciprocalTransmissionRegularGraph_iff G).mpr
      ⟨0, fun v ↦ reciprocalTransmission_eq_zero_of_subsingleton G v⟩)
    rw [genReciprocalDistSpectralRadius_subsingleton]
    have h0 : ∑ u : V, reciprocalTransmission G u ^ 2 = 0 := Finset.sum_eq_zero fun u _ ↦ by
      rw [reciprocalTransmission_eq_zero_of_subsingleton G u, sq, mul_zero]
    rw [h0, zero_div, Real.sqrt_zero]
  · rcases eq_or_lt_of_le hα1 with rfl | hlt
    · rw [genReciprocalDistSpectralRadius_one]
      refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
      · have hsq := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _))] at hsq
        have hsum0 : ∑ u : V,
            (maxReciprocalTransmission G ^ 2 - reciprocalTransmission G u ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith [(div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mp hsq.symm]
        rw [isReciprocalTransmissionRegularGraph_iff]
        refine ⟨maxReciprocalTransmission G, fun u ↦ ?_⟩
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sub_nonneg.mpr
          (pow_le_pow_left₀ (reciprocalTransmission_nonneg G w)
            (le_maxReciprocalTransmission G w) 2)).mp hsum0 u (Finset.mem_univ u)
        nlinarith [sub_eq_zero.mp h0, reciprocalTransmission_nonneg G u,
          le_maxReciprocalTransmission G u]
      · obtain ⟨r, hr⟩ := (isReciprocalTransmissionRegularGraph_iff G).mp hreg
        have hmax : maxReciprocalTransmission G = r := by
          rw [← genReciprocalDistSpectralRadius_one]
          exact genReciprocalDistSpectralRadius_eq_of_regular zero_le_one le_rfl hr
        obtain ⟨u₀⟩ := hG.nonempty
        have hr0 : 0 ≤ r := hr u₀ ▸ reciprocalTransmission_nonneg G u₀
        rw [hmax]; simp_rw [hr]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Real.sqrt_sq hr0]
    · rw [genReciprocalDistSpectralRadius_def]
      have hiff := realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_card_iff
        (isSymm_genReciprocalDistMatrix α G)
        (Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hlt)
      simp_rw [sum_genReciprocalDistMatrix_row] at hiff
      rw [hiff, isReciprocalTransmissionRegularGraph_iff]
      exact ⟨fun h ↦ h.elim id (fun hb ↦ (isReciprocalTransmissionRegularGraph_iff G).mp
        (regular_of_bipartite_genReciprocalDistMatrix hG hlt hb)), Or.inl⟩

/-- Repaired upper-bound equality characterization for `0 ≤ α < 1`: upper equality in the
root-ratio bound holds if and only if `G` is reciprocal transmission regular. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_sup_add_sum_sqrt_div_iff [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        (Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
          α * reciprocalTransmission G u +
            (1 - α) * ∑ v ∈ Finset.univ.erase u,
              (1 / (G.dist u v : ℝ)) *
                Real.sqrt (reciprocalTransmission G v / reciprocalTransmission G u)) ↔
      IsReciprocalTransmissionRegularGraph G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine iff_of_true ?_ ((isReciprocalTransmissionRegularGraph_iff G).mpr
      ⟨0, fun v ↦ reciprocalTransmission_eq_zero_of_subsingleton G v⟩)
    rw [genReciprocalDistSpectralRadius_subsingleton]
    exact ((Finset.sup'_congr Finset.univ_nonempty rfl (g := fun _ : V ↦ (0 : ℝ)) fun u _ ↦ by
      have herase : Finset.univ.erase u = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
          (Finset.mem_erase.mp hv).1 (Subsingleton.elim v u)
      rw [reciprocalTransmission_eq_zero_of_subsingleton G u, herase]; simp).trans (by simp)).symm
  · rw [genReciprocalDistSpectralRadius_def,
      Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦
        (zhouUpperTerm_genReciprocalDistMatrix hG α u).symm,
      realSpectralRadius_eq_sup_sum_mul_sqrt_rowSum_div_iff
        (isSymm_genReciprocalDistMatrix α G)
        (Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hα1)]
    simp_rw [sum_genReciprocalDistMatrix_row]
    rw [isReciprocalTransmissionRegularGraph_iff]
    exact ⟨fun h ↦ h.elim id (fun hb ↦ (isReciprocalTransmissionRegularGraph_iff G).mp
      (regular_of_bipartite_genReciprocalDistMatrix hG hα1 hb)), Or.inl⟩

private lemma connected_pathGraph_three_spec : (SimpleGraph.pathGraph 3).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have hadj12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  fin_cases u <;> fin_cases v
  · exact .refl _
  · exact hadj01.reachable
  · exact hadj01.reachable.trans hadj12.reachable
  · exact hadj01.symm.reachable
  · exact .refl _
  · exact hadj12.reachable
  · exact hadj12.symm.reachable.trans hadj01.symm.reachable
  · exact hadj12.symm.reachable
  · exact .refl _

/-- **Source discrepancy counterexample** at `α = 1`: on $P_3$ (`SimpleGraph.pathGraph 3`),
upper-bound
equality holds in the root-ratio bound (`2 = 2`), yet $P_3$ is not reciprocal transmission
regular. -/
theorem genReciprocalDistSpectralRadius_one_pathGraph_three_sqrt_div_errata :
    let G := SimpleGraph.pathGraph 3
    G.Connected ∧ 2 ≤ Fintype.card (Fin 3) ∧
      genReciprocalDistSpectralRadius 1 G =
        (Finset.univ.sup' Finset.univ_nonempty fun u : Fin 3 ↦
          (1 : ℝ) * reciprocalTransmission G u +
            (1 - 1) * ∑ v ∈ Finset.univ.erase u,
              (1 / (G.dist u v : ℝ)) *
                Real.sqrt (reciprocalTransmission G v / reciprocalTransmission G u)) ∧
      ¬ IsReciprocalTransmissionRegularGraph G := by
  intro G
  refine ⟨connected_pathGraph_three_spec, by decide, ?_,
    not_isReciprocalTransmissionRegularGraph_pathGraph_three⟩
  rw [genReciprocalDistSpectralRadius_one, maxReciprocalTransmission_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦ by simp

end ZhouTrinajsticGraphBounds

/-! ### 7. Harary-Index Lower Bounds on $\rho(RD_\alpha(G))$, $\rho(RD(G))$, and $\rho(RQ(G))$ -/

section HararyIndexBounds

private lemma mean_le_rms_reciprocalTransmission {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    2 * hararyIndex G / (Fintype.card V : ℝ) ≤
      Real.sqrt ((∑ u : V, reciprocalTransmission G u ^ 2) / (Fintype.card V : ℝ)) := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ u : V, reciprocalTransmission G u) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, reciprocalTransmission G u ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1 : ℝ))
      (reciprocalTransmission G)
  have hdiv : (2 * hararyIndex G / (Fintype.card V : ℝ)) ^ 2 ≤
      (∑ u : V, reciprocalTransmission G u ^ 2) / (Fintype.card V : ℝ) := by
    rw [two_mul_hararyIndex, div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    nlinarith
  have hnn : 0 ≤ 2 * hararyIndex G / (Fintype.card V : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two (hararyIndex_nonneg G)) hn_pos.le
  exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hdiv)

/-- Harary-index lower bound on `genReciprocalDistSpectralRadius α G` for a connected graph `G`
and `0 ≤ α ≤ 1`. -/
theorem Connected.two_mul_hararyIndex_div_card_le_genReciprocalDistSpectralRadius {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    2 * hararyIndex G / (Fintype.card V : ℝ) ≤ genReciprocalDistSpectralRadius α G := by
  have : Nonempty V := hG.nonempty
  exact (mean_le_rms_reciprocalTransmission G).trans
    (Connected.sqrt_sum_reciprocalTransmission_sq_div_card_le hG hα0 hα1)

/-- Equality in `Connected.two_mul_hararyIndex_div_card_le_genReciprocalDistSpectralRadius` holds
if and only if `G` is reciprocal transmission regular. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_two_mul_hararyIndex_div_card_iff {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G = 2 * hararyIndex G / (Fintype.card V : ℝ) ↔
      IsReciprocalTransmissionRegularGraph G := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · have hrms_eq : genReciprocalDistSpectralRadius α G =
        Real.sqrt ((∑ u : V, reciprocalTransmission G u ^ 2) / (Fintype.card V : ℝ)) :=
      le_antisymm (heq.trans_le (mean_le_rms_reciprocalTransmission G))
        (Connected.sqrt_sum_reciprocalTransmission_sq_div_card_le hG hα0 hα1)
    exact (Connected.genReciprocalDistSpectralRadius_eq_sqrt_sum_sq_div_card_iff
      hG hα0 hα1).mp hrms_eq
  · obtain ⟨r, hr⟩ := (isReciprocalTransmissionRegularGraph_iff G).mp hreg
    rw [genReciprocalDistSpectralRadius_eq_of_regular hα0 hα1 hr, two_mul_hararyIndex]
    simp_rw [hr]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

/-- Specialization at `α = 0`: `2 H(G) / n ≤ ρ(RD(G))` for a connected graph `G`. -/
theorem Connected.two_mul_hararyIndex_div_card_le_reciprocalDistSpectralRadius {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    2 * hararyIndex G / (Fintype.card V : ℝ) ≤ reciprocalDistSpectralRadius G := by
  classical
  simpa only [genReciprocalDistSpectralRadius_zero] using
    Connected.two_mul_hararyIndex_div_card_le_genReciprocalDistSpectralRadius
      hG (α := 0) le_rfl zero_le_one

/-- Equality in `2 H(G) / n ≤ ρ(RD(G))` holds if and only if `G` is reciprocal transmission
regular. -/
theorem Connected.reciprocalDistSpectralRadius_eq_two_mul_hararyIndex_div_card_iff {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    reciprocalDistSpectralRadius G = 2 * hararyIndex G / (Fintype.card V : ℝ) ↔
      IsReciprocalTransmissionRegularGraph G := by
  classical
  simpa only [genReciprocalDistSpectralRadius_zero] using
    Connected.genReciprocalDistSpectralRadius_eq_two_mul_hararyIndex_div_card_iff
      hG (α := 0) le_rfl zero_le_one

/-- Specialization at `α = 1 / 2`: `4 H(G) / n ≤ ρ(RQ(G))` for a connected graph `G`. -/
theorem Connected.four_mul_hararyIndex_div_card_le_reciprocalSignlessLapSpectralRadius {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) :
    4 * hararyIndex G / (Fintype.card V : ℝ) ≤ reciprocalSignlessLapSpectralRadius G := by
  have h := Connected.two_mul_hararyIndex_div_card_le_genReciprocalDistSpectralRadius
    hG (α := 1 / 2) (by norm_num) (by norm_num)
  rw [genReciprocalDistSpectralRadius_half, mul_div_assoc] at h
  rw [mul_div_assoc]; linarith

/-- Equality in `4 H(G) / n ≤ ρ(RQ(G))` holds if and only if `G` is reciprocal transmission
regular. -/
theorem Connected.reciprocalSignlessLapSpectralRadius_eq_four_mul_hararyIndex_div_card_iff
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) :
    reciprocalSignlessLapSpectralRadius G = 4 * hararyIndex G / (Fintype.card V : ℝ) ↔
      IsReciprocalTransmissionRegularGraph G := by
  rw [← Connected.genReciprocalDistSpectralRadius_eq_two_mul_hararyIndex_div_card_iff
    hG (α := 1 / 2) (by norm_num) (by norm_num), genReciprocalDistSpectralRadius_half,
    mul_div_assoc, mul_div_assoc]
  constructor <;> intro h <;> linarith

end HararyIndexBounds

end Papers.arxiv_2204_03787
