module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KadisonSingerPartition
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.ENat.Basic

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block Operators and Iterated Kadison–Singer Subsampling (`lemma_subsample`)

Formalization of the finite-dimensional block operator machinery and `lemma_subsample`
from Section 4 of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v2`, `main.tex` L823--1026).

## Main declarations

* `headEmbed`, `headProj`, `tailEmbed`, `tailProj`: orthogonal head (`k < m`) and tail
  (`m ≤ k`) embeddings and projections on $\ell^2(\mathbb{I})$.
* `blockDiagIdOp`, `submatrixLt`, `eq_blockDiagIdOp_of_isSelfAdjoint_of_apply_lt`,
  `lpNatEquivTop`, `lpNatEquivTail`, `blockDiagIdOpNat`, `submatrixLtNat`: block operator
  $\mathrm{diag}(I_m, \Lambda)$, top-left `m × m` submatrix $A_{<m}$, and $\ell^2(\mathbb{N}_0)$
  specializations.
* `lemma_subsample`: iterated Kadison--Singer partition (`main.tex` L998--1010).
-/

@[expose] public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder
  Matrix.Norms.L2Operator NNReal

/-- Indexed complex $\ell^2$ space on `{k : ℕ // (k : ℕ∞) < M}`. -/
noncomputable abbrev LpIdx (M : ℕ∞) := lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2

/-- Tail complex $\ell^2$ space on `{k : ℕ // m ≤ k ∧ (k : ℕ∞) < M}`. -/
noncomputable abbrev LpTail (m : ℕ) (M : ℕ∞) :=
  lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2

/-- Complex $\ell^2(\mathbb{N}_0)$ sequence space. -/
noncomputable abbrev LpNat := lp (fun _ : ℕ ↦ ℂ) 2

/-! ### 1. Head/Tail Splitting, Block Operators, and Top-Left Submatrices -/

section BlockOperators

lemma real_smul_eq_coe_smul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℝ) (T : E →L[ℂ] E) : c • T = (c : ℂ) • T := by
  ext x; exact (Complex.coe_smul c (T x)).symm

lemma real_smul_le_real_smul_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {c : ℝ} (hc : 0 ≤ c) {A B : E →L[ℂ] E} (hAB : A ≤ B) :
    c • A ≤ c • B := by
  rw [real_smul_eq_coe_smul_clm, real_smul_eq_coe_smul_clm]
  exact smul_le_smul_of_nonneg_left hAB (Complex.nonneg_iff.mpr ⟨by simpa using hc, rfl⟩)

lemma toEuclideanCLM_inj {d : Type*} [Fintype d] [DecidableEq d] {A B : Matrix d d ℂ}
    (h : Matrix.toEuclideanCLM (𝕜 := ℂ) A = Matrix.toEuclideanCLM (𝕜 := ℂ) B) : A = B := by
  have := congrArg (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm h
  simpa only [StarAlgEquiv.symm_apply_apply] using this

lemma toEuclideanCLM_vecMulVec {d : Type*} [Fintype d] [DecidableEq d]
    (x y : EuclideanSpace ℂ d) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.vecMulVec x (star y)) =
      InnerProductSpace.rankOne ℂ x y := by
  rw [← InnerProductSpace.symm_toEuclideanLin_rankOne x y]
  exact ContinuousLinearMap.ext fun w ↦
    DFunLike.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) w

lemma toEuclideanCLM_le_iff {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A ≤ Matrix.toEuclideanCLM (𝕜 := ℂ) B ↔ A ≤ B := by
  rw [ContinuousLinearMap.le_def, ← map_sub, ← ContinuousLinearMap.isPositive_toLinearMap_iff]
  exact Matrix.isPositive_toEuclideanLin_iff

lemma sum_comp_clm {ι H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]
    (s : Finset ι) (f : ι → H₂ →L[ℂ] H₃) (g : H₁ →L[ℂ] H₂) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by ext x; simp [sum_apply]

lemma comp_sum_clm {ι H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]
    (f : H₂ →L[ℂ] H₃) (s : Finset ι) (g : ι → H₁ →L[ℂ] H₂) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by ext x; simp [sum_apply]

lemma opNorm_comp_three_le {H₁ H₂ H₃ H₄ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup H₃] [NormedSpace ℂ H₃] [NormedAddCommGroup H₄] [NormedSpace ℂ H₄]
    (A : H₃ →L[ℂ] H₄) (B : H₂ →L[ℂ] H₃) (C : H₁ →L[ℂ] H₂) {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) :
    ‖A.comp (B.comp C)‖ ≤ a * (b * c) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_mul ha ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg B).trans hb)))
      (norm_nonneg _) ((norm_nonneg A).trans ha)

lemma norm_le_of_nonneg_of_le_smul_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C) (hT0 : 0 ≤ T)
    (hTC : T ≤ C • ContinuousLinearMap.id ℂ E) : ‖T‖ ≤ C := by
  have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT0
  have hdiff : (C • ContinuousLinearMap.id ℂ E - T).IsPositive := ContinuousLinearMap.le_def.mp hTC
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hpos.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp [hC]
  · have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hlow : 0 ≤ RCLike.re ⟪T x, x⟫_ℂ := hpos.re_inner_nonneg_left x
    have hup_re := hdiff.re_inner_nonneg_left x
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, map_sub,
      ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, ← Complex.real_smul,
      RCLike.smul_re, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      at hup_re
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_of_nonneg (div_nonneg hlow hx2.le), div_le_iff₀ hx2]
    linarith

private lemma headIdx_inj (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    Function.Injective fun i : Fin m ↦
      (⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ : {k : ℕ // (k : ℕ∞) < M}) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun k : {k : ℕ // (k : ℕ∞) < M} ↦ k.1) h)

private lemma tailIdx_inj (m : ℕ) (M : ℕ∞) :
    Function.Injective fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦
      (⟨k.1, k.2.2⟩ : {k : ℕ // (k : ℕ∞) < M}) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun j : {j : ℕ // (j : ℕ∞) < M} ↦ j.1) h)

private lemma norm_sq_head_eq (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (x : EuclideanSpace ℂ (Fin m)) (y : LpIdx M)
    (hy : ∀ k, y k = if hk : k.1 < m then x ⟨k.1, hk⟩ else 0) : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
  have hy_tsum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy_tsum
  rw [hy_tsum, PiLp.norm_sq_eq_of_L2]
  refine (Function.Injective.hasSum_iff (headIdx_inj m M hmM) fun k hk ↦ ?_).mp ?_ |>.tsum_eq
  · have hnot : ¬k.1 < m := fun h ↦ hk ⟨⟨k.1, h⟩, Subtype.ext rfl⟩
    simp [hy k, hnot]
  · exact (hasSum_fintype (fun i : Fin m ↦ ‖x i‖ ^ 2)).congr_fun fun i ↦ by simp [hy _, i.2]

private lemma norm_sq_tail_eq (m : ℕ) (M : ℕ∞) (z : LpTail m M) (y : LpIdx M)
    (hy : ∀ k, y k = if hk : m ≤ k.1 then z ⟨k.1, hk, k.2⟩ else 0) : ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
  have hy_tsum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
  have hz_sum := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy_tsum hz_sum
  rw [hy_tsum]
  refine (Function.Injective.hasSum_iff (tailIdx_inj m M) fun k hk ↦ ?_).mp ?_ |>.tsum_eq
  · have hnot : ¬m ≤ k.1 := fun h ↦ hk ⟨⟨k.1, h, k.2⟩, Subtype.ext rfl⟩
    simp [hy k, hnot]
  · exact hz_sum.congr_fun fun k ↦ by simp [hy _, k.2.1]

/-- Canonical isometric embedding of `EuclideanSpace ℂ (Fin m)` into the first `m` coordinates
of `lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`. -/
noncomputable def headEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 :=
  let F : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] LpIdx M :=
    { toFun := fun x ↦ ⟨fun k ↦ if hk : k.1 < m then x ⟨k.1, hk⟩ else 0, by
        refine (_root_.memℓp_zero ?_).of_exponent_ge zero_le
        refine (Set.finite_range fun i : Fin m ↦
          (⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ :
            {k : ℕ // (k : ℕ∞) < M})).subset fun k hk ↦ ?_
        rw [Set.mem_ofPred_eq] at hk
        by_cases hkm : k.1 < m
        · exact ⟨⟨k.1, hkm⟩, Subtype.ext rfl⟩
        · exact absurd (dite_eq_right_iff.mpr fun h ↦ absurd h hkm) hk⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ by
        dsimp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ by
        dsimp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp) }
  LinearMap.mkContinuous F 1 fun x ↦ by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (norm_sq_head_eq m M hmM x (F x) fun _ ↦ rfl).le

private lemma headProj_bound (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (y : LpIdx M) :
    ‖(WithLp.toLp 2 (fun i : Fin m ↦ y ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩) :
      EuclideanSpace ℂ (Fin m))‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  let S : Finset {k : ℕ // (k : ℕ∞) < M} :=
    Finset.univ.map ⟨fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩,
      headIdx_inj m M hmM⟩
  have hle := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y S
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, S, Finset.sum_map,
    Function.Embedding.coeFn_mk] using hle

/-- Orthogonal coordinate projection onto the first `m` coordinates of
`lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`. -/
noncomputable def headProj (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  let F : LpIdx M →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun y ↦
        WithLp.toLp 2 (fun i : Fin m ↦ y ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous F 1 fun y ↦ by rw [one_mul]; exact headProj_bound m M hmM y

/-- Canonical isometric embedding of the tail space
`lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2` into
`lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`. -/
noncomputable def tailEmbed (m : ℕ) (M : ℕ∞) :
    lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 :=
  let F : LpTail m M →ₗ[ℂ] LpIdx M :=
    { toFun := fun z ↦ ⟨fun k ↦ if hk : m ≤ k.1 then z ⟨k.1, hk, k.2⟩ else 0, by
        refine memℓp_gen ?_; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hz := (lp.memℓp z).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hz
        refine (Function.Injective.summable_iff (tailIdx_inj m M) fun k hk ↦ ?_).mp ?_
        · have hnot : ¬m ≤ k.1 := fun h ↦ hk ⟨⟨k.1, h, k.2⟩, Subtype.ext rfl⟩; simp [hnot]
        · exact hz.congr fun k ↦ by simp [k.2.1]⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ by
        dsimp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ by
        dsimp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp) }
  LinearMap.mkContinuous F 1 fun z ↦ by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (norm_sq_tail_eq m M z (F z) fun _ ↦ rfl).le

private lemma tailProj_bound (m : ℕ) (M : ℕ∞) (y : LpIdx M) :
    ‖(⟨fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ y ⟨k.1, k.2.2⟩, memℓp_gen (by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy
      exact hy.comp_injective (tailIdx_inj m M))⟩ : LpTail m M)‖ ≤ ‖y‖ := by
  refine lp.norm_le_of_forall_sum_le
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (norm_nonneg y) fun s ↦ ?_
  have hle := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
    (s.map ⟨fun k ↦ ⟨k.1, k.2.2⟩, tailIdx_inj m M⟩)
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using hle

/-- Orthogonal coordinate projection onto the tail coordinates `m ≤ k` of
`lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`. -/
noncomputable def tailProj (m : ℕ) (M : ℕ∞) :
    lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2 :=
  let F : LpIdx M →ₗ[ℂ] LpTail m M :=
    { toFun := fun y ↦ ⟨fun k ↦ y ⟨k.1, k.2.2⟩, memℓp_gen (by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy
        exact hy.comp_injective (tailIdx_inj m M))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous F 1 fun y ↦ by rw [one_mul]; exact tailProj_bound m M y

@[simp]
theorem headEmbed_apply_coe (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (x : EuclideanSpace ℂ (Fin m)) (k : {k : ℕ // (k : ℕ∞) < M}) :
    headEmbed m M hmM x k = if hk : k.1 < m then x ⟨k.1, hk⟩ else 0 := rfl

@[simp]
theorem headProj_apply (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (y : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2) (i : Fin m) :
    headProj m M hmM y i = y ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ := rfl

@[simp]
theorem tailEmbed_apply_coe (m : ℕ) (M : ℕ∞)
    (z : lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2)
    (k : {k : ℕ // (k : ℕ∞) < M}) :
    tailEmbed m M z k = if hk : m ≤ k.1 then z ⟨k.1, hk, k.2⟩ else 0 := rfl

@[simp]
theorem tailProj_apply (m : ℕ) (M : ℕ∞) (y : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2)
    (k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M}) : tailProj m M y k = y ⟨k.1, k.2.2⟩ := rfl

@[simp]
theorem headEmbed_single (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (i : Fin m) (c : ℂ) :
    headEmbed m M hmM (EuclideanSpace.single i c) =
      lp.single 2 ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ c := by
  ext k; simp only [headEmbed_apply_coe, lp.single_apply, Pi.single_apply, EuclideanSpace.single]
  by_cases hk : k.1 < m
  · rw [dite_eq_left hk]
    by_cases hki : (⟨k.1, hk⟩ : Fin m) = i
    · subst hki; simp
    · have hne : k ≠ ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ := fun h ↦
        hki (Fin.ext (congrArg Subtype.val h))
      simp [hki, hne]
  · rw [dite_eq_right hk]
    have hne : k ≠ ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ := fun h ↦
      hk (congrArg Subtype.val h ▸ i.2)
    simp [hne]

@[simp]
theorem headProj_comp_headEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    (headProj m M hmM).comp (headEmbed m M hmM) = ContinuousLinearMap.id ℂ _ := by
  ext x i
  change (if hk : (⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ :
      {k : ℕ // (k : ℕ∞) < M}).1 < m then x ⟨i.1, hk⟩ else 0) = x i
  rw [dite_eq_left i.2]

@[simp]
theorem tailProj_comp_tailEmbed (m : ℕ) (M : ℕ∞) :
    (tailProj m M).comp (tailEmbed m M) = ContinuousLinearMap.id ℂ _ := by
  ext z k; simp [k.2.1]

@[simp]
theorem headProj_comp_tailEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    (headProj m M hmM).comp (tailEmbed m M) = 0 := by ext z i; simp [not_le.mpr i.2]

@[simp]
theorem tailProj_comp_headEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    (tailProj m M).comp (headEmbed m M hmM) = 0 := by ext x k; simp [not_lt.mpr k.2.1]

theorem headEmbed_comp_headProj_add_tailEmbed_comp_tailProj (m : ℕ) (M : ℕ∞)
    (hmM : (m : ℕ∞) ≤ M) :
    (headEmbed m M hmM).comp (headProj m M hmM) + (tailEmbed m M).comp (tailProj m M) =
      ContinuousLinearMap.id ℂ _ := by
  ext y k
  change (if hk : k.1 < m then y ⟨k.1, lt_of_lt_of_le (Nat.cast_lt.mpr hk) hmM⟩ else 0) +
    (if hk : m ≤ k.1 then y ⟨k.1, k.2⟩ else 0) = y k
  by_cases hk : k.1 < m
  · rw [dite_eq_left hk, dite_eq_right (not_le.mpr hk), add_zero]
  · rw [dite_eq_right hk, dite_eq_left (not_lt.mp hk), zero_add]

theorem inner_headEmbed_tailEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (x : EuclideanSpace ℂ (Fin m))
    (z : lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2) :
    ⟪headEmbed m M hmM x, tailEmbed m M z⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have h0 : (fun k : {k : ℕ // (k : ℕ∞) < M} ↦
      ⟪headEmbed m M hmM x k, tailEmbed m M z k⟫_ℂ) = fun _ ↦ 0 := funext fun k ↦ by
    by_cases hk : k.1 < m <;> simp [hk, not_le.mpr, not_lt.mp]
  rw [h0, tsum_zero]

theorem norm_headEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (x : EuclideanSpace ℂ (Fin m)) :
    ‖headEmbed m M hmM x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_sq_head_eq m M hmM x (headEmbed m M hmM x) fun _ ↦ rfl)

theorem norm_tailEmbed (m : ℕ) (M : ℕ∞)
    (z : lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2) :
    ‖tailEmbed m M z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_sq_tail_eq m M z (tailEmbed m M z) fun _ ↦ rfl)

theorem norm_tailProj_le (m : ℕ) (M : ℕ∞) : ‖tailProj m M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]; exact tailProj_bound m M y

theorem norm_sq_eq_headProj_add_tailProj (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (y : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2) :
    ‖y‖ ^ 2 = ‖headProj m M hmM y‖ ^ 2 + ‖tailProj m M y‖ ^ 2 := by
  have hdecomp : headEmbed m M hmM (headProj m M hmM y) + tailEmbed m M (tailProj m M y) = y := by
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (headEmbed_comp_headProj_add_tailEmbed_comp_tailProj m M hmM) y
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (headEmbed m M hmM (headProj m M hmM y)) (tailEmbed m M (tailProj m M y))
    (inner_headEmbed_tailEmbed m M hmM _ _)
  rw [hdecomp] at hpyth; simpa only [sq, norm_headEmbed, norm_tailEmbed] using hpyth

@[simp]
theorem adjoint_headEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    (headEmbed m M hmM).adjoint = headProj m M hmM := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro y x
  rw [lp.inner_eq_tsum, PiLp.inner_apply]
  refine (Function.Injective.hasSum_iff (headIdx_inj m M hmM) fun k hk ↦ ?_).mp ?_
    |>.tsum_eq.symm
  · have hnot : ¬k.1 < m := fun h ↦ hk ⟨⟨k.1, h⟩, Subtype.ext rfl⟩; simp [hnot]
  · exact (hasSum_fintype (fun i : Fin m ↦ ⟪headProj m M hmM y i, x i⟫_ℂ)).congr_fun fun i ↦ by
      simp [i.2]

@[simp]
theorem adjoint_headProj (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    (headProj m M hmM).adjoint = headEmbed m M hmM := by
  rw [← adjoint_headEmbed m M hmM, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem adjoint_tailEmbed (m : ℕ) (M : ℕ∞) :
    (tailEmbed m M).adjoint = tailProj m M := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro y z
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine (Function.Injective.hasSum_iff (tailIdx_inj m M) fun k hk ↦ ?_).mp ?_ |>.tsum_eq.symm
  · have hnot : ¬m ≤ k.1 := fun h ↦ hk ⟨⟨k.1, h, k.2⟩, Subtype.ext rfl⟩; simp [hnot]
  · exact (lp.summable_inner (tailProj m M y) z).hasSum.congr_fun fun j ↦ by simp [j.2.1]

@[simp]
theorem adjoint_tailProj (m : ℕ) (M : ℕ∞) :
    (tailProj m M).adjoint = tailEmbed m M := by
  rw [← adjoint_tailEmbed m M, ContinuousLinearMap.adjoint_adjoint]

/-- Block diagonal operator `[[I_m, 0], [0, Λ]]` on
`lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`. -/
noncomputable def blockDiagIdOp (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2) :
    lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 :=
  (headEmbed m M hmM).comp (headProj m M hmM) +
    (tailEmbed m M).comp (Λ.comp (tailProj m M))

theorem blockDiagIdOp_def (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) :
    blockDiagIdOp m M hmM Λ =
      (headEmbed m M hmM).comp (headProj m M hmM) +
        (tailEmbed m M).comp (Λ.comp (tailProj m M)) := rfl

@[simp]
theorem headProj_comp_blockDiagIdOp (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) :
    (headProj m M hmM).comp (blockDiagIdOp m M hmM Λ) = headProj m M hmM := by
  ext y i; simp [blockDiagIdOp_def, i.2, not_le.mpr i.2]

@[simp]
theorem blockDiagIdOp_comp_headEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) :
    (blockDiagIdOp m M hmM Λ).comp (headEmbed m M hmM) = headEmbed m M hmM := by
  ext x k
  have hz : tailProj m M (headEmbed m M hmM x) = 0 := by ext j; simp [not_lt.mpr j.2.1]
  have hh : headProj m M hmM (headEmbed m M hmM x) = x := by ext i; simp [i.2]
  simp [blockDiagIdOp_def, hz, hh]

@[simp]
theorem tailProj_comp_blockDiagIdOp_comp_tailEmbed (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) :
    (tailProj m M).comp ((blockDiagIdOp m M hmM Λ).comp (tailEmbed m M)) = Λ := by
  ext z k
  have hz : tailProj m M (tailEmbed m M z) = z := by ext j; simp [j.2.1]
  simp [blockDiagIdOp_def, not_lt.mpr k.2.1, k.2.1, hz]

theorem blockDiagIdOp_apply_of_lt (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) (y : LpIdx M)
    {k : {k : ℕ // (k : ℕ∞) < M}} (hk : k.1 < m) :
    blockDiagIdOp m M hmM Λ y k = y k := by simp [blockDiagIdOp_def, hk, not_le.mpr hk]

theorem blockDiagIdOp_apply_of_le (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) (y : LpIdx M)
    {k : {k : ℕ // (k : ℕ∞) < M}} (hk : m ≤ k.1) :
    blockDiagIdOp m M hmM Λ y k = Λ (tailProj m M y) ⟨k.1, hk, k.2⟩ := by
  simp [blockDiagIdOp_def, not_lt.mpr hk, hk]

theorem isSelfAdjoint_blockDiagIdOp (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    {Λ : LpTail m M →L[ℂ] LpTail m M} :
    IsSelfAdjoint (blockDiagIdOp m M hmM Λ) ↔ IsSelfAdjoint Λ := by
  constructor
  · intro h
    have hadj : ((tailProj m M).comp ((blockDiagIdOp m M hmM Λ).comp (tailEmbed m M))).adjoint =
        (tailProj m M).comp ((blockDiagIdOp m M hmM Λ).comp (tailEmbed m M)) := by
      simp only [ContinuousLinearMap.adjoint_comp, adjoint_tailEmbed, adjoint_tailProj,
        h.adjoint_eq, ContinuousLinearMap.comp_assoc]
    rw [tailProj_comp_blockDiagIdOp_comp_tailEmbed] at hadj
    rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  · intro h
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, blockDiagIdOp_def, map_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, adjoint_headProj, adjoint_headEmbed,
      adjoint_tailProj, adjoint_tailEmbed, h.adjoint_eq, ContinuousLinearMap.comp_assoc]

theorem norm_blockDiagIdOp_le (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (Λ : LpTail m M →L[ℂ] LpTail m M) :
    ‖blockDiagIdOp m M hmM Λ‖ ≤ max 1 ‖Λ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun y ↦ ?_
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (headEmbed m M hmM (headProj m M hmM y)) (tailEmbed m M (Λ (tailProj m M y)))
    (inner_headEmbed_tailEmbed m M hmM _ _)
  have heq : blockDiagIdOp m M hmM Λ y =
      headEmbed m M hmM (headProj m M hmM y) + tailEmbed m M (Λ (tailProj m M y)) := rfl
  rw [← heq, norm_headEmbed, norm_tailEmbed] at hpyth
  have h1 : ‖headProj m M hmM y‖ ^ 2 ≤ (max 1 ‖Λ‖) ^ 2 * ‖headProj m M hmM y‖ ^ 2 := by
    have hmax : (1 : ℝ) ≤ (max 1 ‖Λ‖) ^ 2 := one_le_pow₀ (le_max_left _ _)
    nlinarith [sq_nonneg ‖headProj m M hmM y‖]
  have h2 : ‖Λ (tailProj m M y)‖ ^ 2 ≤ (max 1 ‖Λ‖) ^ 2 * ‖tailProj m M y‖ ^ 2 := by
    have hle : ‖Λ (tailProj m M y)‖ ≤ max 1 ‖Λ‖ * ‖tailProj m M y‖ :=
      (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnorm_sq : ‖blockDiagIdOp m M hmM Λ y‖ ^ 2 ≤ (max 1 ‖Λ‖ * ‖y‖) ^ 2 := by
    calc ‖blockDiagIdOp m M hmM Λ y‖ ^ 2
        = ‖headProj m M hmM y‖ ^ 2 + ‖Λ (tailProj m M y)‖ ^ 2 := by simpa [sq] using hpyth
      _ ≤ (max 1 ‖Λ‖) ^ 2 * (‖headProj m M hmM y‖ ^ 2 + ‖tailProj m M y‖ ^ 2) := by linarith
      _ = (max 1 ‖Λ‖ * ‖y‖) ^ 2 := by
          rw [← norm_sq_eq_headProj_add_tailProj m M hmM y, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
    (norm_nonneg _))).mp hnorm_sq

/-- Any self-adjoint bounded operator on `lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`
that fixes all coordinates `< m` is canonically of the form `blockDiagIdOp`. -/
theorem eq_blockDiagIdOp_of_isSelfAdjoint_of_apply_lt {m : ℕ} {M : ℕ∞} (hmM : (m : ℕ∞) ≤ M)
    {E : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2}
    (hEsa : IsSelfAdjoint E)
    (hElt : ∀ u : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2,
      ∀ k : {k : ℕ // (k : ℕ∞) < M}, k.1 < m → E u k = u k) :
    E = blockDiagIdOp m M hmM ((tailProj m M).comp (E.comp (tailEmbed m M))) := by
  have hleft : (headProj m M hmM).comp E = headProj m M hmM := by
    ext u i
    change E u ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ =
      u ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩
    exact hElt u ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ i.2
  have hright : E.comp (headEmbed m M hmM) = headEmbed m M hmM := by
    have hadj := congrArg ContinuousLinearMap.adjoint hleft
    rwa [ContinuousLinearMap.adjoint_comp, hEsa.adjoint_eq, adjoint_headProj] at hadj
  have hdecomp := headEmbed_comp_headProj_add_tailEmbed_comp_tailProj m M hmM
  ext u k
  have hu : headEmbed m M hmM (headProj m M hmM u) + tailEmbed m M (tailProj m M u) = u := by
    simpa [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hdecomp u
  have hEu : E u = E (headEmbed m M hmM (headProj m M hmM u)) +
      E (tailEmbed m M (tailProj m M u)) := by rw [← map_add, hu]
  have hEr : E (headEmbed m M hmM (headProj m M hmM u)) =
      headEmbed m M hmM (headProj m M hmM u) := DFunLike.congr_fun hright (headProj m M hmM u)
  have hEt : E (tailEmbed m M (tailProj m M u)) =
      tailEmbed m M (((tailProj m M).comp (E.comp (tailEmbed m M))) (tailProj m M u)) := by
    have h1 := DFunLike.congr_fun hdecomp (E (tailEmbed m M (tailProj m M u)))
    have hhead : headProj m M hmM (E (tailEmbed m M (tailProj m M u))) = 0 := by
      have hcomp := congrArg (·.comp (tailEmbed m M)) hleft
      rw [ContinuousLinearMap.comp_assoc, headProj_comp_tailEmbed] at hcomp
      exact DFunLike.congr_fun hcomp (tailProj m M u)
    simpa [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hhead] using
      h1.symm
  rw [hEu, hEr, hEt]; rfl

/-- The top-left `m × m` matrix `A_{<m}` of a bounded operator on
`lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2`. -/
noncomputable def submatrixLt (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (A : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2) : Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm
    ((headProj m M hmM).comp (A.comp (headEmbed m M hmM)))

theorem submatrixLt_def (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (A : LpIdx M →L[ℂ] LpIdx M) :
    submatrixLt m M hmM A =
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm
        ((headProj m M hmM).comp (A.comp (headEmbed m M hmM))) := rfl

@[simp]
theorem toEuclideanCLM_submatrixLt (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (A : LpIdx M →L[ℂ] LpIdx M) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (submatrixLt m M hmM A) =
      (headProj m M hmM).comp (A.comp (headEmbed m M hmM)) :=
  StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) _

@[simp]
theorem submatrixLt_apply (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (A : LpIdx M →L[ℂ] LpIdx M) (i j : Fin m) :
    submatrixLt m M hmM A i j =
      A (lp.single 2 ⟨j.1, lt_of_lt_of_le (Nat.cast_lt.mpr j.2) hmM⟩ 1)
        ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ := by
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (submatrixLt m M hmM A) (EuclideanSpace.single j 1) i =
      (submatrixLt m M hmM A) i j := by
    rw [Matrix.toEuclideanCLM_apply_apply]; simp [EuclideanSpace.single, PiLp.single_apply]
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (submatrixLt m M hmM A) (EuclideanSpace.single j 1) i =
      A (lp.single 2 ⟨j.1, lt_of_lt_of_le (Nat.cast_lt.mpr j.2) hmM⟩ 1)
        ⟨i.1, lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hmM⟩ := by
    rw [toEuclideanCLM_submatrixLt, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, headEmbed_single, headProj_apply]
  exact h1.symm.trans h2

@[simp]
theorem submatrixLt_zero (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) : submatrixLt m M hmM 0 = 0 :=
  toEuclideanCLM_inj (by simp [toEuclideanCLM_submatrixLt])

@[simp]
theorem submatrixLt_id (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) :
    submatrixLt m M hmM (ContinuousLinearMap.id ℂ _) = 1 :=
  toEuclideanCLM_inj (by simp [toEuclideanCLM_submatrixLt]; rfl)

@[simp]
theorem submatrixLt_add (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (A B : LpIdx M →L[ℂ] LpIdx M) :
    submatrixLt m M hmM (A + B) = submatrixLt m M hmM A + submatrixLt m M hmM B :=
  toEuclideanCLM_inj (by
    simp [toEuclideanCLM_submatrixLt, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])

@[simp]
theorem submatrixLt_smul (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (c : ℂ)
    (A : LpIdx M →L[ℂ] LpIdx M) : submatrixLt m M hmM (c • A) = c • submatrixLt m M hmM A :=
  toEuclideanCLM_inj (by simp [toEuclideanCLM_submatrixLt, ContinuousLinearMap.smul_comp])

@[simp]
theorem submatrixLt_sum {ι : Type*} (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    (s : Finset ι) (f : ι → LpIdx M →L[ℂ] LpIdx M) :
    submatrixLt m M hmM (∑ i ∈ s, f i) = ∑ i ∈ s, submatrixLt m M hmM (f i) :=
  toEuclideanCLM_inj
    (by simp only [map_sum, toEuclideanCLM_submatrixLt, comp_sum_clm, sum_comp_clm])

@[simp]
theorem submatrixLt_rankOne (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M) (u v : LpIdx M) :
    submatrixLt m M hmM (InnerProductSpace.rankOne ℂ u v) =
      Matrix.vecMulVec (headProj m M hmM u) (star (headProj m M hmM v)) := by
  refine toEuclideanCLM_inj ?_
  simp only [toEuclideanCLM_submatrixLt, toEuclideanCLM_vecMulVec]
  ext x i; simp [InnerProductSpace.rankOne_apply, ← adjoint_headEmbed,
    ContinuousLinearMap.adjoint_inner_left]

theorem submatrixLt_mono (m : ℕ) (M : ℕ∞) (hmM : (m : ℕ∞) ≤ M)
    {A B : LpIdx M →L[ℂ] LpIdx M} (hAB : A ≤ B) :
    submatrixLt m M hmM A ≤ submatrixLt m M hmM B := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_submatrixLt, toEuclideanCLM_submatrixLt,
    ContinuousLinearMap.le_def, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    ← adjoint_headEmbed]
  exact (ContinuousLinearMap.le_def.mp hAB).adjoint_conj (headEmbed m M hmM)

theorem re_inner_sum_rankOne_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (u : ι → E) (x : E) :
    RCLike.re ⟪x, (∑ i ∈ s, InnerProductSpace.rankOne ℂ (u i) (u i)) x⟫_ℂ =
      ∑ i ∈ s, ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
  rw [sum_apply, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm x (u i),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re]

theorem tail_sum_rankOne_le_of_le {ι : Type*} (m : ℕ) (M : ℕ∞)
    (y : ι → LpIdx M) (s : Finset ι) {C : ℝ}
    (hup : (∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
      C • ContinuousLinearMap.id ℂ (LpIdx M)) :
    (tailProj m M).comp ((∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i)).comp
      (tailEmbed m M)) ≤ C • ContinuousLinearMap.id ℂ (LpTail m M) := by
  rw [ContinuousLinearMap.le_def] at hup ⊢
  have hid : (tailProj m M).comp ((C • ContinuousLinearMap.id ℂ _).comp (tailEmbed m M)) =
      C • ContinuousLinearMap.id ℂ _ := by ext z k; simp
  rw [← hid, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, ← adjoint_tailEmbed]
  exact hup.adjoint_conj (tailEmbed m M)

theorem norm_tail_sum_rankOne_le_of_le {ι : Type*} (m : ℕ) (M : ℕ∞)
    (y : ι → LpIdx M) (s : Finset ι) {C : ℝ} (hC : 0 ≤ C)
    (hup : (∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
      C • ContinuousLinearMap.id ℂ (LpIdx M)) :
    ‖(tailProj m M).comp ((∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i)).comp
      (tailEmbed m M))‖ ≤ C := by
  have h0 : 0 ≤ (tailProj m M).comp ((∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i)).comp
      (tailEmbed m M)) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ← adjoint_tailEmbed]
    exact (ContinuousLinearMap.isPositive_sum s fun i _ ↦
      InnerProductSpace.isPositive_rankOne_self (y i)).adjoint_conj (tailEmbed m M)
  exact norm_le_of_nonneg_of_le_smul_id hC h0 (tail_sum_rankOne_le_of_le m M y s hup)

/-- Isometric equivalence between `lp (fun _ : ℕ ↦ ℂ) 2` and
`lp (fun _ : {k : ℕ // (k : ℕ∞) < ⊤} ↦ ℂ) 2`. -/
noncomputable def lpNatEquivTop :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : {k : ℕ // (k : ℕ∞) < ⊤} ↦ ℂ) 2 :=
  let e : {k : ℕ // (k : ℕ∞) < ⊤} ≃ ℕ := Equiv.subtypeUnivEquiv WithTop.coe_lt_top
  let toFn : LpNat → LpIdx ⊤ := fun y ↦ ⟨fun k ↦ y k.1, memℓp_gen (by
    have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy ⊢
    exact hy.comp_injective Subtype.val_injective)⟩
  { toFun := toFn
    invFun := fun y ↦ ⟨fun k ↦ y ⟨k, WithTop.coe_lt_top k⟩, memℓp_gen (by
      have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy ⊢
      exact hy.comp_injective fun _ _ h ↦ congrArg (fun j : {k : ℕ // (k : ℕ∞) < ⊤} ↦ j.1) h)⟩
    left_inv := fun _ ↦ lp.ext rfl, right_inv := fun _ ↦ lp.ext rfl
    map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext rfl
    norm_map' := fun y ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖toFn y‖ ^ 2 = ‖y‖ ^ 2
      have hz := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toFn y)
      have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hz hy
      rw [hz, hy]; exact e.tsum_eq (fun k ↦ ‖y k‖ ^ 2) }

/-- Isometric equivalence between `lp (fun _ : ℕ ↦ ℂ) 2` and
`lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < ⊤} ↦ ℂ) 2` given by shifting indices by `m`. -/
noncomputable def lpNatEquivTail (m : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < ⊤} ↦ ℂ) 2 :=
  let e : ℕ ≃ {k : ℕ // m ≤ k ∧ (k : ℕ∞) < ⊤} :=
    ⟨fun k ↦ ⟨k + m, Nat.le_add_left m k, WithTop.coe_lt_top _⟩,
     fun k ↦ k.1 - m, fun k ↦ Nat.add_sub_cancel k m,
     fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2.1)⟩
  let toFn : LpNat → LpTail m ⊤ := fun y ↦ ⟨fun k ↦ y (k.1 - m), memℓp_gen (by
    have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy ⊢; exact (e.symm.summable_iff).mpr hy)⟩
  { toFun := toFn
    invFun := fun z ↦ ⟨fun k ↦ z (e k), memℓp_gen (by
      have hz := (lp.memℓp z).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hz ⊢; exact (e.summable_iff).mpr hz)⟩
    left_inv := fun y ↦ lp.ext (funext fun k ↦
      congrArg (fun n : ℕ ↦ (y n : ℂ)) (Nat.add_sub_cancel k m))
    right_inv := fun z ↦ lp.ext (funext fun k ↦
      congrArg (fun j : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < ⊤} ↦ (z j : ℂ))
        (Subtype.ext (Nat.sub_add_cancel k.2.1)))
    map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext rfl
    norm_map' := fun y ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖toFn y‖ ^ 2 = ‖y‖ ^ 2
      have hz := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toFn y)
      have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hz hy
      rw [hz, hy]; exact e.symm.tsum_eq (fun k ↦ ‖y k‖ ^ 2) }

@[simp]
theorem lpNatEquivTop_apply (y : LpNat) (k : {k : ℕ // (k : ℕ∞) < ⊤}) :
    lpNatEquivTop y k = y k.1 := rfl

@[simp]
theorem lpNatEquivTop_symm_apply (y : LpIdx ⊤) (k : ℕ) :
    lpNatEquivTop.symm y k = y ⟨k, WithTop.coe_lt_top k⟩ := rfl

@[simp]
theorem lpNatEquivTail_apply (m : ℕ) (y : LpNat) (k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < ⊤}) :
    lpNatEquivTail m y k = y (k.1 - m) := rfl

@[simp]
theorem lpNatEquivTail_symm_apply (m : ℕ) (z : LpTail m ⊤) (k : ℕ) :
    (lpNatEquivTail m).symm z k = z ⟨k + m, Nat.le_add_left m k, WithTop.coe_lt_top _⟩ := rfl

@[simp]
theorem lpNatEquivTop_single (i : ℕ) (c : ℂ) :
    lpNatEquivTop (lp.single 2 i c) = lp.single 2 ⟨i, WithTop.coe_lt_top i⟩ c := by
  ext k; simp only [lpNatEquivTop_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Subtype.ext h1) h2
  · exact absurd (congrArg (fun j : {j : ℕ // (j : ℕ∞) < ⊤} ↦ j.1) h2) h1
  · rfl

/-- Block diagonal operator `[[I_m, 0], [0, Λ]]` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def blockDiagIdOpNat (m : ℕ)
    (Λ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let Λ' := (lpNatEquivTail m).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Λ.comp (lpNatEquivTail m).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((blockDiagIdOp m ⊤ le_top Λ').comp
      lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap)

theorem blockDiagIdOpNat_def (m : ℕ) (Λ : LpNat →L[ℂ] LpNat) :
    blockDiagIdOpNat m Λ =
      lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((blockDiagIdOp m ⊤ le_top
          ((lpNatEquivTail m).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (Λ.comp (lpNatEquivTail m).symm.toContinuousLinearEquiv.toContinuousLinearMap))).comp
          lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap) := rfl

@[simp]
theorem blockDiagIdOpNat_apply_of_lt (m : ℕ) (Λ : LpNat →L[ℂ] LpNat) (y : LpNat)
    {k : ℕ} (hk : k < m) : blockDiagIdOpNat m Λ y k = y k := by
  rw [blockDiagIdOpNat_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change lpNatEquivTop.symm (blockDiagIdOp m ⊤ le_top _ (lpNatEquivTop y)) k = y k
  rw [lpNatEquivTop_symm_apply, blockDiagIdOp_apply_of_lt m ⊤ le_top _ (lpNatEquivTop y) hk,
    lpNatEquivTop_apply]

@[simp]
theorem blockDiagIdOpNat_apply_of_le (m : ℕ) (Λ : LpNat →L[ℂ] LpNat) (y : LpNat)
    {k : ℕ} (hk : m ≤ k) :
    blockDiagIdOpNat m Λ y k =
      Λ ((lpNatEquivTail m).symm (tailProj m ⊤ (lpNatEquivTop y))) (k - m) := by
  rw [blockDiagIdOpNat_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change lpNatEquivTop.symm (blockDiagIdOp m ⊤ le_top _ (lpNatEquivTop y)) k = _
  rw [lpNatEquivTop_symm_apply, blockDiagIdOp_apply_of_le m ⊤ le_top _ (lpNatEquivTop y) hk]
  change lpNatEquivTail m (Λ ((lpNatEquivTail m).symm (tailProj m ⊤ (lpNatEquivTop y)))) _ = _
  rw [lpNatEquivTail_apply]

/-- Top-left `m × m` submatrix `A_{<m}` of a bounded operator on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def submatrixLtNat (m : ℕ)
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Matrix (Fin m) (Fin m) ℂ :=
  submatrixLt m ⊤ le_top
    (lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap))

theorem submatrixLtNat_def (m : ℕ) (A : LpNat →L[ℂ] LpNat) :
    submatrixLtNat m A =
      submatrixLt m ⊤ le_top
        (lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (A.comp lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := rfl

@[simp]
theorem submatrixLtNat_apply (m : ℕ) (A : LpNat →L[ℂ] LpNat) (i j : Fin m) :
    submatrixLtNat m A i j = A (lp.single 2 j.1 1) i.1 := by
  rw [submatrixLtNat_def, submatrixLt_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hsingle : lpNatEquivTop.symm (lp.single 2 ⟨j.1, WithTop.coe_lt_top j.1⟩ (1 : ℂ)) =
      lp.single 2 j.1 (1 : ℂ) := by apply lpNatEquivTop.injective; simp
  change lpNatEquivTop (A (lpNatEquivTop.symm (lp.single 2 ⟨j.1, _⟩ 1))) ⟨i.1, _⟩ = _
  rw [hsingle, lpNatEquivTop_apply]

@[simp]
theorem submatrixLtNat_smul (m : ℕ) (c : ℂ) (A : LpNat →L[ℂ] LpNat) :
    submatrixLtNat m (c • A) = c • submatrixLtNat m A := by ext i j; simp

end BlockOperators

/-! ### 2. Iterated Kadison–Singer Partition (`lemma_subsample`) -/

section IteratedPartition

/-- **Iterated Kadison--Singer subsampling lemma (`main.tex`, ,
L998--1010).** Any finite vector frame $z_0, \dots, z_{q-1} \in \mathbb{C}^d$ with
$\|z_i\|_2^2 \le \delta$ and $\alpha I_d \le \sum_i z_i z_i^* \le \beta I_d$ where
$100 \delta < \alpha$ and $0 < \delta$ admits a partition into cells $J_s$ satisfying
$25 \delta I_d \le \sum_{i \in J_s} z_i z_i^* \le 3600 (\beta / \alpha) \delta I_d$. -/
theorem lemma_subsample {d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype ι] [DecidableEq ι] (z : ι → EuclideanSpace ℂ d) (α β δ : ℝ) (hδ : 0 < δ)
    (hδα : 100 * δ < α)
    (hlow : α • (1 : Matrix d d ℂ) ≤ ∑ i : ι, Matrix.vecMulVec (z i) (star (z i)))
    (hup : ∑ i : ι, Matrix.vecMulVec (z i) (star (z i)) ≤ β • (1 : Matrix d d ℂ))
    (hz : ∀ i : ι, ‖z i‖ ^ 2 ≤ δ) :
    ∃ (t : ℕ) (J : Fin t → Finset ι),
      Pairwise (Function.onFun Disjoint J) ∧
        Finset.univ.biUnion J = Finset.univ ∧
        ∀ s : Fin t,
          (25 * δ) • (1 : Matrix d d ℂ) ≤
              ∑ i ∈ J s, Matrix.vecMulVec (z i) (star (z i)) ∧
            ∑ i ∈ J s, Matrix.vecMulVec (z i) (star (z i)) ≤
              (3600 * (β / α) * δ) • (1 : Matrix d d ℂ) :=
  Matrix.kadisonSinger_iterated_partition z α β δ hδ hδα hlow hup hz

end IteratedPartition

end Papers.arxiv_2204_12621
