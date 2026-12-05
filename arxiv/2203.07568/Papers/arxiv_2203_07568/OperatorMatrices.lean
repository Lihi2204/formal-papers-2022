/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "The
   g-Drazin invertibility in a Banach algebra", arXiv:2203.07568,
   https://arxiv.org/abs/2203.07568. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07568.AdditiveProperties

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Generalized Drazin Invertibility of $2 \times 2$ Block Operator Matrices over Banach Spaces

Formalization of Section 4 (`Theorem 4.1`, `Corollary 4.2`, `Theorem 4.3`, `Corollary 4.4`,
`Theorem 4.5`, and `Corollary 4.6`) of Huanyin Chen and Marjan Sheibani, *"The g-Drazin
invertibility in a Banach algebra"* (`arXiv:2203.07568`).

## Main declarations

* `Papers.arxiv_2203_07568.blockOpMatrix`: canonical $2 \times 2$ block operator matrix
  $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ on $X \times Y$.
* `Papers.arxiv_2203_07568.theorem_4_1`: Theorem 4.1 (g-Drazin invertibility when
  $(BC)^{\pi} A B C A = 0$, $(BC)^{\pi} A B C B = 0$, $D C A = 0$, and $D C B = 0$).
* `Papers.arxiv_2203_07568.corollary_4_2`: Corollary 4.2 (variant with $B D C = 0$ and
  $B D^2 = 0$).
* `Papers.arxiv_2203_07568.theorem_4_3`: Theorem 4.3 (g-Drazin invertibility when
  $(BC)^{\pi} A (BC)^d = 0$, $(BC)^{\pi} B C A = 0$, $(BC)^{\pi} B C B = 0$, $D C A = 0$, and
  $D C B = 0$).
* `Papers.arxiv_2203_07568.corollary_4_4`: Corollary 4.4 (variant with $B D C = 0$ and
  $B D^2 = 0$).
* `Papers.arxiv_2203_07568.theorem_4_5`: Theorem 4.5 (g-Drazin invertibility when
  $(CB)^{\pi} C A B C = 0$, $A (BC)^{\pi} A B C = 0$, $A B D = 0$, and $C B D = 0$).
* `Papers.arxiv_2203_07568.corollary_4_6`: Corollary 4.6 (variant with $B D C = 0$ and
  $B D^2 = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2203_07568

open Filter Topology

section BlockOpMatrixAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Canonical $2 \times 2$ block operator matrix $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$
acting on $X \times Y$. -/
def blockOpMatrix (A : X →L[𝕜] X) (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) (D : Y →L[𝕜] Y) :
    (X × Y) →L[𝕜] (X × Y) :=
  (A.coprod B).prod (C.coprod D)

/-- Definitional characterization of `blockOpMatrix`. -/
theorem blockOpMatrix_def (A : X →L[𝕜] X) (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) (D : Y →L[𝕜] Y) :
    blockOpMatrix A B C D = (A.coprod B).prod (C.coprod D) :=
  rfl

/-- Pointwise evaluation of a $2 \times 2$ block operator matrix on $X \times Y$. -/
@[simp] theorem blockOpMatrix_apply (A : X →L[𝕜] X) (B : Y →L[𝕜] X)
    (C : X →L[𝕜] Y) (D : Y →L[𝕜] Y) (p : X × Y) :
    blockOpMatrix A B C D p = (A p.1 + B p.2, C p.1 + D p.2) := by
  simp [blockOpMatrix, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply]

private theorem blockOpMatrix_ext {A₁ A₂ : X →L[𝕜] X} {B₁ B₂ : Y →L[𝕜] X}
    {C₁ C₂ : X →L[𝕜] Y} {D₁ D₂ : Y →L[𝕜] Y}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    blockOpMatrix A₁ B₁ C₁ D₁ = blockOpMatrix A₂ B₂ C₂ D₂ := by
  rw [hA, hB, hC, hD]

private theorem blockOpMatrix_comp
    (A₁ : X →L[𝕜] X) (B₁ : Y →L[𝕜] X) (C₁ : X →L[𝕜] Y) (D₁ : Y →L[𝕜] Y)
    (A₂ : X →L[𝕜] X) (B₂ : Y →L[𝕜] X) (C₂ : X →L[𝕜] Y) (D₂ : Y →L[𝕜] Y) :
    (blockOpMatrix A₁ B₁ C₁ D₁).comp (blockOpMatrix A₂ B₂ C₂ D₂) =
      blockOpMatrix (A₁ * A₂ + B₁.comp C₂) (A₁.comp B₂ + B₁.comp D₂)
                    (C₁.comp A₂ + D₁.comp C₂) (C₁.comp B₂ + D₁ * D₂) := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp [blockOpMatrix_apply, map_add, add_add_add_comm]
  · simp [blockOpMatrix_apply, map_add, add_add_add_comm]

private theorem blockOpMatrix_mul
    (A₁ : X →L[𝕜] X) (B₁ : Y →L[𝕜] X) (C₁ : X →L[𝕜] Y) (D₁ : Y →L[𝕜] Y)
    (A₂ : X →L[𝕜] X) (B₂ : Y →L[𝕜] X) (C₂ : X →L[𝕜] Y) (D₂ : Y →L[𝕜] Y) :
    blockOpMatrix A₁ B₁ C₁ D₁ * blockOpMatrix A₂ B₂ C₂ D₂ =
      blockOpMatrix (A₁ * A₂ + B₁.comp C₂) (A₁.comp B₂ + B₁.comp D₂)
                    (C₁.comp A₂ + D₁.comp C₂) (C₁.comp B₂ + D₁ * D₂) :=
  blockOpMatrix_comp A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂

private theorem blockOpMatrix_add
    (A₁ : X →L[𝕜] X) (B₁ : Y →L[𝕜] X) (C₁ : X →L[𝕜] Y) (D₁ : Y →L[𝕜] Y)
    (A₂ : X →L[𝕜] X) (B₂ : Y →L[𝕜] X) (C₂ : X →L[𝕜] Y) (D₂ : Y →L[𝕜] Y) :
    blockOpMatrix A₁ B₁ C₁ D₁ + blockOpMatrix A₂ B₂ C₂ D₂ =
      blockOpMatrix (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp [blockOpMatrix_apply, add_add_add_comm]
  · simp [blockOpMatrix_apply, add_add_add_comm]

private theorem blockOpMatrix_sub
    (A₁ : X →L[𝕜] X) (B₁ : Y →L[𝕜] X) (C₁ : X →L[𝕜] Y) (D₁ : Y →L[𝕜] Y)
    (A₂ : X →L[𝕜] X) (B₂ : Y →L[𝕜] X) (C₂ : X →L[𝕜] Y) (D₂ : Y →L[𝕜] Y) :
    blockOpMatrix A₁ B₁ C₁ D₁ - blockOpMatrix A₂ B₂ C₂ D₂ =
      blockOpMatrix (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp [blockOpMatrix_apply, sub_add_sub_comm]
  · simp [blockOpMatrix_apply, sub_add_sub_comm]

private theorem blockOpMatrix_zero :
    (0 : (X × Y) →L[𝕜] (X × Y)) = blockOpMatrix 0 0 0 0 := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> simp [blockOpMatrix_apply]

private theorem blockOpMatrix_one :
    (1 : (X × Y) →L[𝕜] (X × Y)) = blockOpMatrix 1 0 0 1 := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> simp [blockOpMatrix_apply]

private theorem isIdempotentElem_blockOpMatrix_topLeft_one :
    IsIdempotentElem (blockOpMatrix (1 : X →L[𝕜] X) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) 0) := by
  rw [IsIdempotentElem, blockOpMatrix_mul]
  refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
    simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

private theorem one_sub_blockOpMatrix_topLeft_one :
    (1 : (X × Y) →L[𝕜] (X × Y)) -
        blockOpMatrix (1 : X →L[𝕜] X) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) 0 =
      blockOpMatrix 0 0 0 1 := by
  rw [blockOpMatrix_one, blockOpMatrix_sub]
  refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp

end BlockOpMatrixAlgebra

section BlockOpMatrixSpectral

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_blockOpMatrix_topLeft_le (Z : X →L[𝕜] X) :
    ‖blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0‖ ≤ ‖Z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun ⟨x, y⟩ ↦ ?_
  simp only [blockOpMatrix_apply, zero_apply, add_zero, Prod.norm_mk,
    norm_zero, max_eq_left (norm_nonneg _)]
  exact (Z.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (le_max_left ‖x‖ ‖y‖) (norm_nonneg Z))

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_blockOpMatrix_bottomRight_le (W : Y →L[𝕜] Y) :
    ‖blockOpMatrix (0 : X →L[𝕜] X) 0 0 W‖ ≤ ‖W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun ⟨x, y⟩ ↦ ?_
  simp only [blockOpMatrix_apply, zero_apply, zero_add, Prod.norm_mk,
    norm_zero, max_eq_right (norm_nonneg _)]
  exact (W.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left (le_max_right ‖x‖ ‖y‖) (norm_nonneg W))

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma le_norm_blockOpMatrix_bottomRight (W : Y →L[𝕜] Y) :
    ‖W‖ ≤ ‖blockOpMatrix (0 : X →L[𝕜] X) 0 0 W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  have h1 : ‖W y‖ = ‖blockOpMatrix (0 : X →L[𝕜] X) 0 0 W (0, y)‖ := by simp [blockOpMatrix_apply]
  have h2 : ‖((0 : X), y)‖ = ‖y‖ := by simp [Prod.norm_mk]
  rw [h1, ← h2]
  exact (blockOpMatrix (0 : X →L[𝕜] X) 0 0 W).le_opNorm (0, y)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isQuasinilpotent_blockOpMatrix_topLeft {Z : X →L[𝕜] X}
    (hZ : IsQuasinilpotent Z) :
    IsQuasinilpotent (blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0) := by
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0) ^ n = blockOpMatrix (Z ^ n) 0 0 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [pow_succ, ih, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, ← pow_succ]
  refine hZ.of_eventually_norm_pow_le (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hpow n hn, one_mul]
  exact norm_blockOpMatrix_topLeft_le _

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isQuasinilpotent_blockOpMatrix_bottomRight {W : Y →L[𝕜] Y}
    (hW : IsQuasinilpotent W) :
    IsQuasinilpotent (blockOpMatrix (0 : X →L[𝕜] X) 0 0 W) := by
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (blockOpMatrix (0 : X →L[𝕜] X) 0 0 W) ^ n = blockOpMatrix 0 0 0 (W ^ n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [pow_succ, ih, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, ← pow_succ]
  refine hW.of_eventually_norm_pow_le (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hpow n hn, one_mul]
  exact norm_blockOpMatrix_bottomRight_le _

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isQuasinilpotent_blockOpMatrix_lowerZero {Z : X →L[𝕜] X} (R : X →L[𝕜] Y)
    (hZ : IsQuasinilpotent Z) :
    IsQuasinilpotent (blockOpMatrix Z (0 : Y →L[𝕜] X) R 0) := by
  have hsplit : blockOpMatrix Z (0 : Y →L[𝕜] X) R 0 =
      blockOpMatrix 0 0 R 0 + blockOpMatrix Z 0 0 0 := by
    rw [blockOpMatrix_add]; refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hu : IsQuasinilpotent (blockOpMatrix (0 : X →L[𝕜] X) 0 R 0) := by
    refine IsNilpotent.isQuasinilpotent ⟨2, ?_⟩
    rw [sq, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hvu : blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0 * blockOpMatrix 0 0 R 0 = 0 := by
    rw [blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  rw [hsplit]
  exact isQuasinilpotent_add_of_mul_eq_zero hu (isQuasinilpotent_blockOpMatrix_topLeft hZ) hvu

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isQuasinilpotent_blockOpMatrix_upperZero {Z : Y →L[𝕜] Y} (U : Y →L[𝕜] X)
    (hZ : IsQuasinilpotent Z) :
    IsQuasinilpotent (blockOpMatrix (0 : X →L[𝕜] X) U 0 Z) := by
  have hsplit : blockOpMatrix (0 : X →L[𝕜] X) U 0 Z =
      blockOpMatrix 0 U 0 0 + blockOpMatrix 0 0 0 Z := by
    rw [blockOpMatrix_add]; refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hu : IsQuasinilpotent (blockOpMatrix (0 : X →L[𝕜] X) U 0 0) := by
    refine IsNilpotent.isQuasinilpotent ⟨2, ?_⟩
    rw [sq, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hvu : blockOpMatrix (0 : X →L[𝕜] X) 0 0 Z * blockOpMatrix 0 U 0 0 = 0 := by
    rw [blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  rw [hsplit]
  exact isQuasinilpotent_add_of_mul_eq_zero hu (isQuasinilpotent_blockOpMatrix_bottomRight hZ) hvu

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isGDrazinInverseOf_blockOpMatrix_topLeft {Z w : X →L[𝕜] X}
    (hZw : IsGDrazinInverseOf Z w) :
    IsGDrazinInverseOf (blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0) (blockOpMatrix w 0 0 0) := by
  rcases hZw with ⟨hcomm, hwzw, hqn⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, hcomm.eq]
  · rw [blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, hwzw]
  · have hbase : blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0 -
        blockOpMatrix Z 0 0 0 ^ 2 * blockOpMatrix w 0 0 0 =
        blockOpMatrix (Z - Z ^ 2 * w) 0 0 0 := by
      rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_sub]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sq]
    rw [hbase]
    exact isQuasinilpotent_blockOpMatrix_topLeft hqn

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isGDrazinInvertible_blockOpMatrix_topLeft {Z : X →L[𝕜] X}
    (hZ : IsGDrazinInvertible Z) :
    IsGDrazinInvertible (blockOpMatrix Z (0 : Y →L[𝕜] X) 0 0) :=
  ⟨_, isGDrazinInverseOf_blockOpMatrix_topLeft hZ.isGDrazinInverseOf_gDrazinInverse⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isGDrazinInvertible_blockOpMatrix_bottomRight {W : Y →L[𝕜] Y}
    (hW : IsGDrazinInvertible W) :
    IsGDrazinInvertible (blockOpMatrix (0 : X →L[𝕜] X) 0 0 W) := by
  rcases hW with ⟨w, hcomm, hwzw, hqn⟩
  refine ⟨blockOpMatrix 0 0 0 w, ?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, hcomm.eq]
  · rw [blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, hwzw]
  · have hbase : blockOpMatrix (0 : X →L[𝕜] X) 0 0 W -
        blockOpMatrix 0 0 0 W ^ 2 * blockOpMatrix 0 0 0 w =
        blockOpMatrix 0 0 0 (W - W ^ 2 * w) := by
      rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_sub]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sq]
    rw [hbase]
    exact isQuasinilpotent_blockOpMatrix_bottomRight hqn

private lemma isGDrazinInvertible_blockOpMatrix_upperTriangular
    {A : X →L[𝕜] X} (B : Y →L[𝕜] X) {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D) :
    IsGDrazinInvertible (blockOpMatrix A B 0 D) := by
  let p₀ := blockOpMatrix (1 : X →L[𝕜] X) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) 0
  have h1mp₀Mp₀ : (1 - p₀) * blockOpMatrix A B 0 D * p₀ = 0 := by
    rw [one_sub_blockOpMatrix_topLeft_one]
    dsimp [p₀]; rw [blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have h11 : IsGDrazinInvertible (p₀ * blockOpMatrix A B 0 D * p₀) := by
    have heq : p₀ * blockOpMatrix A B 0 D * p₀ = blockOpMatrix A 0 0 0 := by
      dsimp [p₀]; rw [blockOpMatrix_mul, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [heq]; exact isGDrazinInvertible_blockOpMatrix_topLeft hA
  have h22 : IsGDrazinInvertible ((1 - p₀) * blockOpMatrix A B 0 D * (1 - p₀)) := by
    have heq : (1 - p₀) * blockOpMatrix A B 0 D * (1 - p₀) = blockOpMatrix 0 0 0 D := by
      rw [one_sub_blockOpMatrix_topLeft_one, blockOpMatrix_mul, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [heq]; exact isGDrazinInvertible_blockOpMatrix_bottomRight hD
  exact isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero
    isIdempotentElem_blockOpMatrix_topLeft_one h1mp₀Mp₀ h11 h22

private lemma isGDrazinInvertible_blockOpMatrix_lowerTriangular
    {A : X →L[𝕜] X} (C : X →L[𝕜] Y) {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D) :
    IsGDrazinInvertible (blockOpMatrix A 0 C D) := by
  let p₀ := blockOpMatrix (1 : X →L[𝕜] X) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) 0
  have hp₀M1mp₀ : p₀ * blockOpMatrix A 0 C D * (1 - p₀) = 0 := by
    rw [one_sub_blockOpMatrix_topLeft_one]
    dsimp [p₀]; rw [blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have h11 : IsGDrazinInvertible (p₀ * blockOpMatrix A 0 C D * p₀) := by
    have heq : p₀ * blockOpMatrix A 0 C D * p₀ = blockOpMatrix A 0 0 0 := by
      dsimp [p₀]; rw [blockOpMatrix_mul, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [heq]; exact isGDrazinInvertible_blockOpMatrix_topLeft hA
  have h22 : IsGDrazinInvertible ((1 - p₀) * blockOpMatrix A 0 C D * (1 - p₀)) := by
    have heq : (1 - p₀) * blockOpMatrix A 0 C D * (1 - p₀) = blockOpMatrix 0 0 0 D := by
      rw [one_sub_blockOpMatrix_topLeft_one, blockOpMatrix_mul, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
        simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [heq]; exact isGDrazinInvertible_blockOpMatrix_bottomRight hD
  exact isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero
    isIdempotentElem_blockOpMatrix_topLeft_one hp₀M1mp₀ h11 h22

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Explicit g-Drazin inverse for a left-column block operator matrix
$\begin{pmatrix} E & 0 \\ R & 0 \end{pmatrix}$. -/
private lemma isGDrazinInverseOf_blockOpMatrix_leftCol {E : X →L[𝕜] X} (R : X →L[𝕜] Y)
    (hE : IsGDrazinInvertible E) :
    IsGDrazinInverseOf (blockOpMatrix E (0 : Y →L[𝕜] X) R 0)
      (blockOpMatrix (gDrazinInverse E) 0 (R.comp (gDrazinInverse E ^ 2)) 0) := by
  let Ed := gDrazinInverse E
  have hEd := hE.isGDrazinInverseOf_gDrazinInverse
  have hEd2E : Ed ^ 2 * E = Ed := by
    calc Ed ^ 2 * E = Ed * (Ed * E) := by rw [sq, mul_assoc]
      _ = Ed * (E * Ed) := by rw [← hEd.1.eq]
      _ = Ed * E * Ed := by rw [← mul_assoc]
      _ = Ed := hEd.2.1
  have hEEd2 : E * Ed ^ 2 = Ed := by
    calc E * Ed ^ 2 = (E * Ed) * Ed := by rw [sq, mul_assoc]
      _ = (Ed * E) * Ed := by rw [hEd.1.eq]
      _ = Ed := hEd.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp only [ContinuousLinearMap.zero_comp, add_zero]
      exact hEd.1.eq
    · simp
    · simp only [ContinuousLinearMap.zero_comp, add_zero, ContinuousLinearMap.comp_assoc]
      change R.comp Ed = R.comp (Ed ^ 2 * E)
      rw [hEd2E]
    · simp
  · rw [blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero]
      exact hEd.2.1
    · simp
    · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_mul, add_zero,
        ContinuousLinearMap.comp_assoc]
      change R.comp ((Ed ^ 2 * E) * Ed) = R.comp (Ed ^ 2)
      rw [hEd2E, sq]
    · simp
  · have hsub : blockOpMatrix E (0 : Y →L[𝕜] X) R 0 -
        blockOpMatrix E 0 R 0 ^ 2 * blockOpMatrix Ed 0 (R.comp (Ed ^ 2)) 0 =
        blockOpMatrix (E - E ^ 2 * Ed) 0 (R.comp (1 - E * Ed)) 0 := by
      rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_sub]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_
      · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, sq]
      · simp
      · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_mul, add_zero]
        ext x; simp
      · simp
    rw [hsub]
    exact isQuasinilpotent_blockOpMatrix_lowerZero _ hEd.2.2

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Explicit g-Drazin inverse for a right-column block operator matrix
$\begin{pmatrix} 0 & U \\ 0 & F \end{pmatrix}$. -/
private lemma isGDrazinInverseOf_blockOpMatrix_rightCol (U : Y →L[𝕜] X) {F : Y →L[𝕜] Y}
    (hF : IsGDrazinInvertible F) :
    IsGDrazinInverseOf (blockOpMatrix (0 : X →L[𝕜] X) U 0 F)
      (blockOpMatrix 0 (U.comp (gDrazinInverse F ^ 2)) 0 (gDrazinInverse F)) := by
  let Fd := gDrazinInverse F
  have hFd := hF.isGDrazinInverseOf_gDrazinInverse
  have hFd2F : Fd ^ 2 * F = Fd := by
    calc Fd ^ 2 * F = Fd * (Fd * F) := by rw [sq, mul_assoc]
      _ = Fd * (F * Fd) := by rw [← hFd.1.eq]
      _ = Fd * F * Fd := by rw [← mul_assoc]
      _ = Fd := hFd.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp
    · simp only [ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_assoc]
      change U.comp Fd = U.comp (Fd ^ 2 * F)
      rw [hFd2F]
    · simp
    · simp only [ContinuousLinearMap.zero_comp, zero_add]
      exact hFd.1.eq
  · rw [blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp
    · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_mul, zero_add,
        ContinuousLinearMap.comp_assoc]
      change U.comp ((Fd ^ 2 * F) * Fd) = U.comp (Fd ^ 2)
      rw [hFd2F, sq]
    · simp
    · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add]
      exact hFd.2.1
  · have hsub : blockOpMatrix (0 : X →L[𝕜] X) U 0 F -
        blockOpMatrix 0 U 0 F ^ 2 * blockOpMatrix 0 (U.comp (Fd ^ 2)) 0 Fd =
        blockOpMatrix 0 (U.comp (1 - F * Fd)) 0 (F - F ^ 2 * Fd) := by
      rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_sub]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_
      · simp
      · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_mul, zero_add]
        ext y; simp
      · simp
      · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, sq]
    rw [hsub]
    exact isQuasinilpotent_blockOpMatrix_upperZero _ hFd.2.2

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Cline's formula for $C \circ B$ from $B \circ C$ across Banach spaces $X, Y$. -/
private lemma isGDrazinInverseOf_comp_swap {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : IsGDrazinInvertible (B.comp C)) :
    IsGDrazinInverseOf (C.comp B) (C.comp ((gDrazinInverse (B.comp C) ^ 2).comp B)) := by
  let Ed := gDrazinInverse (B.comp C)
  let U := blockOpMatrix (0 : X →L[𝕜] X) B 0 0
  let V := blockOpMatrix (0 : X →L[𝕜] X) 0 C 0
  have hUV_eq : U * V = blockOpMatrix (B.comp C) 0 0 0 := by
    dsimp [U, V]; rw [blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hVU_eq : V * U = blockOpMatrix 0 0 0 (C.comp B) := by
    dsimp [U, V]; rw [blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hUV : IsGDrazinInverseOf (U * V) (blockOpMatrix Ed 0 0 0) := by
    rw [hUV_eq]
    exact isGDrazinInverseOf_blockOpMatrix_topLeft hBC.isGDrazinInverseOf_gDrazinInverse
  have hswap := hUV.mul_swap
  have hinv_eq : V * blockOpMatrix Ed 0 0 0 ^ 2 * U =
      blockOpMatrix 0 0 0 (C.comp ((Ed ^ 2).comp B)) := by
    dsimp [U, V]
    rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · ext y; simp [sq]
  rw [hVU_eq, hinv_eq] at hswap
  let F := C.comp B
  let Y₀ := C.comp ((Ed ^ 2).comp B)
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]
    ext y
    have h := congrArg (fun T : (X × Y) →L[𝕜] (X × Y) ↦ (T ((0 : X), y)).2) hswap.1.eq
    simpa [F, Y₀, blockOpMatrix_apply] using h
  · ext y
    have h := congrArg (fun T : (X × Y) →L[𝕜] (X × Y) ↦ (T ((0 : X), y)).2) hswap.2.1
    simpa [F, Y₀, blockOpMatrix_apply] using h
  · have hsub : blockOpMatrix (0 : X →L[𝕜] X) 0 0 (F - F ^ 2 * Y₀) =
        blockOpMatrix 0 0 0 F - blockOpMatrix 0 0 0 F ^ 2 * blockOpMatrix 0 0 0 Y₀ := by
      rw [sq (blockOpMatrix (0 : X →L[𝕜] X) 0 0 F), blockOpMatrix_mul, blockOpMatrix_mul,
        blockOpMatrix_sub]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_
      · simp
      · simp
      · simp
      · simp [sq]
    have hqnM : IsQuasinilpotent
        (blockOpMatrix (0 : X →L[𝕜] X) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) (F - F ^ 2 * Y₀)) := by
      rw [hsub]; exact hswap.2.2
    have hpow : ∀ n : ℕ, 1 ≤ n →
        blockOpMatrix (0 : X →L[𝕜] X) 0 0 ((F - F ^ 2 * Y₀) ^ n) =
          (blockOpMatrix (0 : X →L[𝕜] X) 0 0 (F - F ^ 2 * Y₀)) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        rw [pow_succ (blockOpMatrix (0 : X →L[𝕜] X) 0 0 (F - F ^ 2 * Y₀)), ← ih,
          blockOpMatrix_mul]
        refine blockOpMatrix_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp [← pow_succ]
    refine hqnM.of_eventually_norm_pow_le (C := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul, ← hpow n hn]
    exact le_norm_blockOpMatrix_bottomRight _

/-- Reduction of $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ to
$\begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ when $B D C = 0$ and $B D^2 = 0$. -/
private lemma isGDrazinInvertible_of_zero_bottomRight
    {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hP : IsGDrazinInvertible (blockOpMatrix A B C (0 : Y →L[𝕜] Y)))
    (hD : IsGDrazinInvertible D)
    (hBDC : B.comp (D.comp C) = 0)
    (hBD2 : B.comp (D ^ 2) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) := by
  let P := blockOpMatrix A B C (0 : Y →L[𝕜] Y)
  let Q := blockOpMatrix (0 : X →L[𝕜] X) 0 0 D
  have hM : blockOpMatrix A B C D = P + Q := by
    dsimp [P, Q]; rw [blockOpMatrix_add]; refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hQ : IsGDrazinInvertible Q := isGDrazinInvertible_blockOpMatrix_bottomRight hD
  have hPQ2 : P * Q ^ 2 = 0 := by
    dsimp [P, Q]
    rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp
    · simp only [ContinuousLinearMap.comp_zero, zero_add, add_zero, ContinuousLinearMap.zero_comp]
      change B.comp (D ^ 2) = 0; rw [hBD2]
    · simp
    · simp
  have hPQP : P * Q * P = 0 := by
    dsimp [P, Q]
    rw [blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.comp_assoc, hBDC]
  rw [hM]
  exact hP.add_of_mul_sq_eq_zero_of_mul_mul_eq_zero hQ hPQ2 hPQP

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Shared spectral identities for the splitting
$\begin{pmatrix} A & B \\ C & D \end{pmatrix} = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix} +
\begin{pmatrix} 0 & 0 \\ C & 0 \end{pmatrix}$ when $B C \in \mathcal{L}(X)^d$ and $D C B = 0$. -/
private lemma pq_upperLeft_spectral_props
    (A : X →L[𝕜] X) (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) (D : Y →L[𝕜] Y)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hDCB : D.comp (C.comp B) = 0) :
    let P := blockOpMatrix A B 0 D
    let Q := blockOpMatrix (0 : X →L[𝕜] X) 0 C 0
    blockOpMatrix A B C D = P + Q ∧
    IsGDrazinInvertible Q ∧
    IsGDrazinInvertible (P * Q) ∧
    P * Q ^ 2 = 0 ∧
    gDrazinInverse (P * Q) =
      blockOpMatrix (gDrazinInverse (B.comp C)) 0
        (D.comp (C.comp (gDrazinInverse (B.comp C) ^ 2))) 0 ∧
    gDrazinSpectralIdempotent (P * Q) =
      blockOpMatrix (gDrazinSpectralIdempotent (B.comp C)) 0 0 1 ∧
    gDrazinSpectralIdempotent (P * Q) * P =
      blockOpMatrix ((gDrazinSpectralIdempotent (B.comp C)).comp A)
        ((gDrazinSpectralIdempotent (B.comp C)).comp B) 0 D := by
  intro P Q
  have hM : blockOpMatrix A B C D = P + Q := by
    dsimp [P, Q]; rw [blockOpMatrix_add]; refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hQ2 : Q ^ 2 = 0 := by
    dsimp [Q]; rw [sq, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hQ : IsGDrazinInvertible Q :=
    ⟨0, (IsNilpotent.isQuasinilpotent ⟨2, hQ2⟩).isGDrazinInverseOf_zero⟩
  have hPQ2 : P * Q ^ 2 = 0 := by rw [hQ2, mul_zero]
  let E := B.comp C
  let Ed := gDrazinInverse E
  let Ep := gDrazinSpectralIdempotent E
  have hEd := hBC.isGDrazinInverseOf_gDrazinInverse
  have hEEd2 : E * Ed ^ 2 = Ed := by
    calc E * Ed ^ 2 = (E * Ed) * Ed := by rw [sq, mul_assoc]
      _ = (Ed * E) * Ed := by rw [hEd.1.eq]
      _ = Ed := hEd.2.1
  have hPQ : P * Q = blockOpMatrix E 0 (D.comp C) 0 := by
    dsimp [P, Q, E]; rw [blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hW : IsGDrazinInverseOf (P * Q) (blockOpMatrix Ed 0 (D.comp (C.comp (Ed ^ 2))) 0) := by
    rw [hPQ]; exact isGDrazinInverseOf_blockOpMatrix_leftCol (D.comp C) hBC
  have hPQ_inv : IsGDrazinInvertible (P * Q) := ⟨_, hW⟩
  have hPQd : gDrazinInverse (P * Q) = blockOpMatrix Ed 0 (D.comp (C.comp (Ed ^ 2))) 0 :=
    hW.eq_gDrazinInverse.symm
  have hDCEd : D.comp (C.comp Ed) = 0 := by
    have heq : D.comp (C.comp Ed) = ((D.comp (C.comp B)).comp C).comp (Ed ^ 2) := by
      have h1' : D.comp (C.comp Ed) = D.comp (C.comp ((B.comp C) * Ed ^ 2)) :=
        congrArg (D.comp ·) (congrArg (C.comp ·) hEEd2.symm)
      rw [h1']; simp only [ContinuousLinearMap.comp_assoc]; rfl
    rw [heq, hDCB, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
  have hPQp : gDrazinSpectralIdempotent (P * Q) = blockOpMatrix Ep 0 0 1 := by
    rw [gDrazinSpectralIdempotent_def, hPQd, hPQ]
    dsimp [Ep]
    rw [blockOpMatrix_one, blockOpMatrix_mul, blockOpMatrix_sub]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · change 1 - (E * Ed + 0) = gDrazinSpectralIdempotent E
      rw [add_zero, gDrazinSpectralIdempotent_def]
    · simp
    · simp [ContinuousLinearMap.comp_assoc, hDCEd]
    · simp
  have hPQpP : gDrazinSpectralIdempotent (P * Q) * P =
      blockOpMatrix (Ep.comp A) (Ep.comp B) 0 D := by
    rw [hPQp]; dsimp [P]; rw [blockOpMatrix_mul]; refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp; rfl
    · simp
    · simp
    · simp
  exact ⟨hM, hQ, hPQ_inv, hPQ2, hPQd, hPQp, hPQpP⟩

end BlockOpMatrixSpectral

section Section4

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- **Theorem 4.1** (Chen--Sheibani, `arXiv:2203.07568`):
Let $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$. If
$(BC)^{\pi} A \in \mathcal{L}(X)^d$, $(BC)^{\pi} A B C A = 0$, $(BC)^{\pi} A B C B = 0$,
$D C A = 0$, and $D C B = 0$, then $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ has
g-Drazin inverse. -/
theorem theorem_4_1 {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hBCPA : IsGDrazinInvertible (gDrazinSpectralIdempotent (B.comp C) * A))
    (h1 : (gDrazinSpectralIdempotent (B.comp C)).comp (A.comp ((B.comp C).comp A)) = 0)
    (h2 : (gDrazinSpectralIdempotent (B.comp C)).comp (A.comp ((B.comp C).comp B)) = 0)
    (h3 : D.comp (C.comp A) = 0)
    (h4 : D.comp (C.comp B) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) := by
  let P := blockOpMatrix A B 0 D
  let Q := blockOpMatrix (0 : X →L[𝕜] X) 0 C 0
  obtain ⟨hM, hQ, hPQ_inv, hPQ2, _, hPQp, hPQpP⟩ := pq_upperLeft_spectral_props A B C D hBC h4
  have hP : IsGDrazinInvertible P := isGDrazinInvertible_blockOpMatrix_upperTriangular B hA hD
  have hPQpP_inv : IsGDrazinInvertible (gDrazinSpectralIdempotent (P * Q) * P) := by
    rw [hPQpP]; exact isGDrazinInvertible_blockOpMatrix_upperTriangular _ hBCPA hD
  have hPQP : (P * Q) * P = blockOpMatrix ((B.comp C).comp A) ((B.comp C).comp B) 0 0 := by
    dsimp [P, Q]; rw [blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp; rfl
    · simp
    · simp [ContinuousLinearMap.comp_assoc, h3]
    · simp [ContinuousLinearMap.comp_assoc, h4]
  have hP2QP : gDrazinSpectralIdempotent (P * Q) * (P ^ 2 * Q * P) = 0 := by
    have hassoc : gDrazinSpectralIdempotent (P * Q) * (P ^ 2 * Q * P) =
        (gDrazinSpectralIdempotent (P * Q) * P) * ((P * Q) * P) := by
      rw [sq]; simp only [mul_assoc]
    rw [hassoc, hPQpP, hPQP, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp only [ContinuousLinearMap.comp_zero, add_zero]
      rw [ContinuousLinearMap.comp_assoc]; exact h1
    · simp only [ContinuousLinearMap.comp_zero, add_zero]
      rw [ContinuousLinearMap.comp_assoc]; exact h2
    · simp
    · simp
  rw [hM]
  exact theorem_3_3 hP hQ hPQ_inv hPQpP_inv hPQ2 hP2QP

/-- **Corollary 4.2** (Chen--Sheibani, `arXiv:2203.07568`):
Let $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$. If
$(BC)^{\pi} A \in \mathcal{L}(X)^d$, $(BC)^{\pi} A B C A = 0$, $(BC)^{\pi} A B C B = 0$,
$B D C = 0$, and $B D^2 = 0$, then $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ has
g-Drazin inverse. -/
theorem corollary_4_2 {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hBCPA : IsGDrazinInvertible (gDrazinSpectralIdempotent (B.comp C) * A))
    (h1 : (gDrazinSpectralIdempotent (B.comp C)).comp (A.comp ((B.comp C).comp A)) = 0)
    (h2 : (gDrazinSpectralIdempotent (B.comp C)).comp (A.comp ((B.comp C).comp B)) = 0)
    (h3 : B.comp (D.comp C) = 0)
    (h4 : B.comp (D ^ 2) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) :=
  isGDrazinInvertible_of_zero_bottomRight
    (theorem_4_1 hA isGDrazinInvertible_zero hBC hBCPA h1 h2 (by simp) (by simp)) hD h3 h4

/-- **Theorem 4.3** (Chen--Sheibani, `arXiv:2203.07568`):
Let $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$. If
$(BC)^{\pi} A \in \mathcal{L}(X)^d$, $(BC)^{\pi} A (BC)^d = 0$, $(BC)^{\pi} B C A = 0$,
$(BC)^{\pi} B C B = 0$, $D C A = 0$, and $D C B = 0$, then
$\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ has g-Drazin inverse. -/
theorem theorem_4_3 {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hBCPA : IsGDrazinInvertible (gDrazinSpectralIdempotent (B.comp C) * A))
    (h1 : gDrazinSpectralIdempotent (B.comp C) * A * gDrazinInverse (B.comp C) = 0)
    (h2 : (gDrazinSpectralIdempotent (B.comp C)).comp ((B.comp C).comp A) = 0)
    (h3 : (gDrazinSpectralIdempotent (B.comp C)).comp ((B.comp C).comp B) = 0)
    (h4 : D.comp (C.comp A) = 0)
    (h5 : D.comp (C.comp B) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) := by
  let P := blockOpMatrix A B 0 D
  let Q := blockOpMatrix (0 : X →L[𝕜] X) 0 C 0
  obtain ⟨hM, hQ, hPQ_inv, hPQ2, hPQd, hPQp, hPQpP⟩ := pq_upperLeft_spectral_props A B C D hBC h5
  have hP : IsGDrazinInvertible P := isGDrazinInvertible_blockOpMatrix_upperTriangular B hA hD
  let E := B.comp C
  let Ed := gDrazinInverse E
  have hEd := hBC.isGDrazinInverseOf_gDrazinInverse
  have hEEd2 : E * Ed ^ 2 = Ed := by
    calc E * Ed ^ 2 = (E * Ed) * Ed := by rw [sq, mul_assoc]
      _ = (Ed * E) * Ed := by rw [hEd.1.eq]
      _ = Ed := hEd.2.1
  have hDCEd2 : D.comp (C.comp (Ed ^ 2)) = 0 := by
    have heq : D.comp (C.comp (Ed ^ 2)) = ((D.comp (C.comp B)).comp C).comp (Ed ^ 3) := by
      have h1' : D.comp (C.comp (Ed ^ 2)) = D.comp (C.comp ((E * Ed ^ 2) * Ed)) := by
        rw [hEEd2, sq]
      rw [h1', pow_succ']; simp only [ContinuousLinearMap.comp_assoc]; rfl
    rw [heq, h5, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
  have hPQpP_inv : IsGDrazinInvertible (gDrazinSpectralIdempotent (P * Q) * P) := by
    rw [hPQpP]; exact isGDrazinInvertible_blockOpMatrix_upperTriangular _ hBCPA hD
  have hPQpPPQd : gDrazinSpectralIdempotent (P * Q) * P * gDrazinInverse (P * Q) = 0 := by
    rw [hPQpP, hPQd, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · rw [hDCEd2]
      simp only [ContinuousLinearMap.comp_zero, add_zero]
      exact h1
    · simp
    · dsimp [Ed, E] at hDCEd2
      simp only [ContinuousLinearMap.zero_comp, add_zero, hDCEd2, ContinuousLinearMap.comp_zero]
    · simp
  have hPQpPQP : gDrazinSpectralIdempotent (P * Q) * (P * Q * P) = 0 := by
    have hPQP : P * Q * P = blockOpMatrix (E.comp A) (E.comp B) 0 0 := by
      dsimp [P, Q, E]; rw [blockOpMatrix_mul, blockOpMatrix_mul]
      refine blockOpMatrix_ext ?_ ?_ ?_ ?_
      · simp; rfl
      · simp
      · simp [ContinuousLinearMap.comp_assoc, h4]
      · simp [ContinuousLinearMap.comp_assoc, h5]
    rw [hPQP, hPQp, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp only [ContinuousLinearMap.comp_zero, add_zero]
      exact h2
    · simp only [ContinuousLinearMap.comp_zero, add_zero]
      exact h3
    · simp
    · simp
  rw [hM]
  exact theorem_3_1 hP hQ hPQ_inv hPQpP_inv hPQ2 hPQpPPQd hPQpPQP

/-- **Corollary 4.4** (Chen--Sheibani, `arXiv:2203.07568`):
Let $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$. If
$(BC)^{\pi} A \in \mathcal{L}(X)^d$, $(BC)^{\pi} A (BC)^d = 0$, $(BC)^{\pi} B C A = 0$,
$(BC)^{\pi} B C B = 0$, $B D C = 0$, and $B D^2 = 0$, then
$\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ has g-Drazin inverse. -/
theorem corollary_4_4 {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hBCPA : IsGDrazinInvertible (gDrazinSpectralIdempotent (B.comp C) * A))
    (h1 : gDrazinSpectralIdempotent (B.comp C) * A * gDrazinInverse (B.comp C) = 0)
    (h2 : (gDrazinSpectralIdempotent (B.comp C)).comp ((B.comp C).comp A) = 0)
    (h3 : (gDrazinSpectralIdempotent (B.comp C)).comp ((B.comp C).comp B) = 0)
    (h4 : B.comp (D.comp C) = 0)
    (h5 : B.comp (D ^ 2) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) :=
  isGDrazinInvertible_of_zero_bottomRight
    (theorem_4_3 hA isGDrazinInvertible_zero hBC hBCPA h1 h2 h3 (by simp) (by simp)) hD h4 h5

/-- **Theorem 4.5** (Chen--Sheibani, `arXiv:2203.07568`):
Let $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$. If
$A - A B (CB)^d C \in \mathcal{L}(X)^d$, $(CB)^{\pi} C A B C = 0$, $A (BC)^{\pi} A B C = 0$,
$A B D = 0$, and $C B D = 0$, then $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ has
g-Drazin inverse. -/
theorem theorem_4_5 {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hAPQ : IsGDrazinInvertible (A - A.comp (B.comp ((gDrazinInverse (C.comp B)).comp C))))
    (h1 : (gDrazinSpectralIdempotent (C.comp B)).comp (C.comp (A.comp (B.comp C))) = 0)
    (h2 : A.comp ((gDrazinSpectralIdempotent (B.comp C)).comp (A.comp (B.comp C))) = 0)
    (h3 : A.comp (B.comp D) = 0)
    (h4 : C.comp (B.comp D) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) := by
  let P := blockOpMatrix A (0 : Y →L[𝕜] X) C 0
  let Q := blockOpMatrix (0 : X →L[𝕜] X) B 0 D
  have hM : blockOpMatrix A B C D = P + Q := by
    dsimp [P, Q]; rw [blockOpMatrix_add]; refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hP : IsGDrazinInvertible P :=
    isGDrazinInvertible_blockOpMatrix_lowerTriangular C hA isGDrazinInvertible_zero
  have hQ : IsGDrazinInvertible Q :=
    isGDrazinInvertible_blockOpMatrix_upperTriangular B isGDrazinInvertible_zero hD
  have hPQ2 : P * Q ^ 2 = 0 := by
    dsimp [P, Q]
    rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;>
      simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, h3, h4]
  let E := B.comp C
  let Ed := gDrazinInverse E
  let Ep := gDrazinSpectralIdempotent E
  let F := C.comp B
  have hswap := isGDrazinInverseOf_comp_swap hBC
  have hCB : IsGDrazinInvertible F := ⟨_, hswap⟩
  let Fd := gDrazinInverse F
  let Fp := gDrazinSpectralIdempotent F
  have hFd_eq : Fd = C.comp ((Ed ^ 2).comp B) := hswap.eq_gDrazinInverse.symm
  have hPQ : P * Q = blockOpMatrix 0 (A.comp B) 0 F := by
    dsimp [P, Q, F]; rw [blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_ <;> simp
  have hW : IsGDrazinInverseOf (P * Q) (blockOpMatrix 0 (A.comp (B.comp (Fd ^ 2))) 0 Fd) := by
    rw [hPQ]; exact isGDrazinInverseOf_blockOpMatrix_rightCol (A.comp B) hCB
  have hPQ_inv : IsGDrazinInvertible (P * Q) := ⟨_, hW⟩
  have hPQd : gDrazinInverse (P * Q) = blockOpMatrix 0 (A.comp (B.comp (Fd ^ 2))) 0 Fd :=
    hW.eq_gDrazinInverse.symm
  have hPQp : gDrazinSpectralIdempotent (P * Q) =
      blockOpMatrix 1 (-(A.comp (B.comp Fd))) 0 Fp := by
    rw [gDrazinSpectralIdempotent_def, hPQd, hPQ]
    dsimp [Fp]
    rw [blockOpMatrix_one, blockOpMatrix_mul, blockOpMatrix_sub]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp
    · simp [ContinuousLinearMap.comp_assoc]
    · simp
    · change 1 - (0 + F * Fd) = gDrazinSpectralIdempotent F
      rw [zero_add, gDrazinSpectralIdempotent_def]
  have hPQpP : gDrazinSpectralIdempotent (P * Q) * P =
      blockOpMatrix (A - A.comp (B.comp (Fd.comp C))) 0 (Fp.comp C) 0 := by
    rw [hPQp]; dsimp [P]
    rw [blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp [ContinuousLinearMap.comp_assoc, sub_eq_add_neg]
    · simp
    · simp
    · simp
  have hPQpP_inv : IsGDrazinInvertible (gDrazinSpectralIdempotent (P * Q) * P) := by
    rw [hPQpP]
    exact isGDrazinInvertible_blockOpMatrix_lowerTriangular _ hAPQ isGDrazinInvertible_zero
  have hP2QP_form : P ^ 2 * Q * P =
      blockOpMatrix (A ^ 2 * E) 0 (C.comp (A.comp E)) 0 := by
    dsimp [P, Q, E]
    rw [sq, blockOpMatrix_mul, blockOpMatrix_mul, blockOpMatrix_mul]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · simp [sq]; rfl
    · simp
    · simp [ContinuousLinearMap.comp_assoc]
    · simp
  have hBFdC : B.comp (Fd.comp C) = E * Ed := by
    rw [hFd_eq]
    have hEd_comm := hBC.isGDrazinInverseOf_gDrazinInverse
    have hcomp : B.comp ((C.comp ((Ed ^ 2).comp B)).comp C) = (E * Ed ^ 2) * E := by
      simp only [← ContinuousLinearMap.comp_assoc]; rfl
    rw [hcomp]
    calc (E * Ed ^ 2) * E = (E * (Ed * Ed)) * E := by rw [sq]
      _ = ((E * Ed) * Ed) * E := by simp only [mul_assoc]
      _ = ((Ed * E) * Ed) * E := by rw [hEd_comm.1.eq]
      _ = (Ed * E * Ed) * E := by simp only [mul_assoc]
      _ = Ed * E := by rw [hEd_comm.2.1]
      _ = E * Ed := hEd_comm.1.eq.symm
  have hP2QP : gDrazinSpectralIdempotent (P * Q) * (P ^ 2 * Q * P) = 0 := by
    rw [hP2QP_form, hPQp, blockOpMatrix_mul, blockOpMatrix_zero]
    refine blockOpMatrix_ext ?_ ?_ ?_ ?_
    · ext x
      have hterm : ((A.comp (B.comp Fd)).comp (C.comp (A.comp E))) x =
          (A.comp ((E * Ed).comp (A.comp E))) x := by
        have h1' : (A.comp (B.comp Fd)).comp (C.comp (A.comp E)) =
            A.comp ((B.comp (Fd.comp C)).comp (A.comp E)) := by
          simp only [ContinuousLinearMap.comp_assoc]
        rw [h1', hBFdC]
      have h2x := congrArg (· x) h2
      simp only [ContinuousLinearMap.comp_apply, zero_apply, add_apply, neg_apply]
        at hterm h2x ⊢
      rw [hterm]
      change A (A (E x)) + -(A ((E * Ed) (A (E x)))) = 0
      have hEpx : Ep (A (E x)) = A (E x) - (E * Ed) (A (E x)) := by
        dsimp [Ep, Ed]
        simp [gDrazinSpectralIdempotent_def]
      calc A (A (E x)) + -(A ((E * Ed) (A (E x))))
          = A (A (E x) - (E * Ed) (A (E x))) := by rw [map_sub, sub_eq_add_neg]
        _ = A (Ep (A (E x))) := by rw [hEpx]
        _ = 0 := h2x
    · simp
    · simp only [ContinuousLinearMap.zero_comp, zero_add]
      simpa [Fp, F, E] using h1
    · simp
  rw [hM]
  exact theorem_3_3 hP hQ hPQ_inv hPQpP_inv hPQ2 hP2QP

/-- **Corollary 4.6** (Chen--Sheibani, `arXiv:2203.07568`):
Let $A \in \mathcal{L}(X)^d$, $D \in \mathcal{L}(Y)^d$, and $BC \in \mathcal{L}(X)^d$. If
$A - A B (CB)^d C \in \mathcal{L}(X)^d$, $(CB)^{\pi} C A B C = 0$, $A (BC)^{\pi} A B C = 0$,
$B D C = 0$, and $B D^2 = 0$, then $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ has
g-Drazin inverse. -/
theorem corollary_4_6 {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : IsGDrazinInvertible A) (hD : IsGDrazinInvertible D)
    (hBC : IsGDrazinInvertible (B.comp C))
    (hAPQ : IsGDrazinInvertible (A - A.comp (B.comp ((gDrazinInverse (C.comp B)).comp C))))
    (h1 : (gDrazinSpectralIdempotent (C.comp B)).comp (C.comp (A.comp (B.comp C))) = 0)
    (h2 : A.comp ((gDrazinSpectralIdempotent (B.comp C)).comp (A.comp (B.comp C))) = 0)
    (h3 : B.comp (D.comp C) = 0)
    (h4 : B.comp (D ^ 2) = 0) :
    IsGDrazinInvertible (blockOpMatrix A B C D) :=
  isGDrazinInvertible_of_zero_bottomRight
    (theorem_4_5 hA isGDrazinInvertible_zero hBC hAPQ h1 h2 (by simp) (by simp)) hD h3 h4

end Section4

end Papers.arxiv_2203_07568
