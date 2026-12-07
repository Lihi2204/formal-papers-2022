module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v2),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2205_08078.GatedReluDuality

/-!
# Implicit Convexity of Multi-Head Self-Attention

Convex-duality analysis of linear, ReLU, and gated-ReLU Multi-Head Self-Attention (MHSA) networks
for *Unraveling Attention via Convex Duality: Analysis and Interpretations of Vision Transformers*
(`arXiv:2205.08078v2`, §3, Appendices A.2–A.4, Appendix C.2.1).

## Main declarations

- `gramMatrix`, `mhsaQKVWForward`, `mhsaMergedForward`, `mhsaQKVWForward_eq_mhsaMergedForward`,
  `mhsaSqrtScaledLinearPrimalVal_eq`, `mhsaSqrtScaledReluPrimalVal_eq`: QKVW reparameterization and
  `1 / √d` weight-decay scaling bridge.
- `mhsaLinearMap`, `mhsaLinearPrimalObj`, `mhsaLinearConvexObj`, `theo_lin_attention`,
  `mhsaLinear_duality_chain`, `mhsaLinear_svd_recovery`, `mhsaLinear_primal_to_convex_recovery`,
  `mhsaLinear_eq_linearMLP_of_beta_zero_single`: linear MHSA convex equivalence, SVD solution
  bijection, and single-sample `β = 0` equivalence with a linear MLP.
- `mhsaBlockDiagConvexObj`, `cor_lin_attention_convex`, `cor_lin_attention`: block-diagonal
  uncorrelated-feature reduction.
- `mhsaStackedKron`, `mhsaMaskedGramBlock_eq_local_corr`, `theo_relu_attention`,
  `mhsaRelu_duality_chain`, `mhsaRelu_optimal_primal_recovery`, `mhsaRelu_cone_factorization`:
  ReLU MHSA constrained-nuclear equivalence, local correlation identity, and primal recovery.
- `mhsaGated_convex_le_primal`, `mhsaGated_convex_eq_dual`,
  `mhsaGated_primal_eq_convex_of_card_le_one`, `mhsaGated_multiplicity_eq_convex`: Gated-ReLU MHSA.

## Source correspondence

- `eq:mhsa_original`, `eq:mhsa_opt_primal`, `theo:lin_attention` (`eq:mhsa_linear_convex`),
  `cor:lin_attention` (`eq:mhsa_linear_convex_block_diag`), `theo:relu_attention`
  (`eq:mhsa_relu_convex`), eq. (16) (`icml2022.tex:262–339`); Appendices A.2–A.4
  (`icml2022.tex:648–818`); Appendix C.2.1 (`eq:mhsa_gated_relu_convex`, `icml2022.tex:1225–1289`).

## Formalization Notes

Repairs the hyperplane-count bound, the ReLU head-count threshold (`n * s * c ≤ m`), the `β = 0`
linear-MLP comparison (`n = 1`), and Gated-ReLU gate multiplicity (`min(d², d c) ≤ r`); see
`README.md#formalization-notes` (`sum_{j=1}^m` in `eq:mhsa_relu_convex` is also corrected to
`sum_{j=1}^P`, matching Appendix A.4, `icml2022.tex:800`).
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Kronecker Pointwise NNReal ENNReal InnerProductSpace

/-! ### 1. MHSA Forward Models, QKVW Reparameterization, and `1 / √d` Scaling Bridge -/
section ForwardAndScaling
/-- Feature Gram (token-correlation) matrix `Xᵀ * X` of a token-feature matrix `X`. -/
def gramMatrix {s d : Type*} [Fintype s] (X : Matrix s d ℝ) : Matrix d d ℝ := Xᵀ * X
theorem gramMatrix_def {s d : Type*} [Fintype s] (X : Matrix s d ℝ) : gramMatrix X = Xᵀ * X := rfl
@[simp, grind =] theorem gramMatrix_apply {s d : Type*} [Fintype s] (X : Matrix s d ℝ) (k ℓ : d) :
    gramMatrix X k ℓ = ∑ t : s, X t k * X t ℓ := by
  rw [gramMatrix_def, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
section ForwardHeads
variable {s d c : Type*} [Fintype s] [Fintype d]
/-- Multi-head self-attention forward map with `(Q, K, V, W)` weights and `1 / √d` scaling. -/
noncomputable def mhsaQKVWForward {d_k d_v : Type*} [Fintype d_k] [Fintype d_v]
    (σ : Matrix s s ℝ → Matrix s s ℝ) (X : Matrix s d ℝ) {m : ℕ} (Q K : Fin m → Matrix d d_k ℝ)
    (V : Fin m → Matrix d d_v ℝ) (W : Fin m → Matrix d_v c ℝ) : Matrix s c ℝ :=
  ∑ j : Fin m, σ ((Real.sqrt (Fintype.card d))⁻¹ • (X * Q j * (K j)ᵀ * Xᵀ)) * X * V j * W j
theorem mhsaQKVWForward_def {d_k d_v : Type*} [Fintype d_k] [Fintype d_v]
    (σ : Matrix s s ℝ → Matrix s s ℝ) (X : Matrix s d ℝ) {m : ℕ} (Q K : Fin m → Matrix d d_k ℝ)
    (V : Fin m → Matrix d d_v ℝ) (W : Fin m → Matrix d_v c ℝ) : mhsaQKVWForward σ X Q K V W =
      ∑ j : Fin m, σ ((Real.sqrt (Fintype.card d))⁻¹ • (X * Q j * (K j)ᵀ * Xᵀ)) * X * V j * W j :=
  rfl
/-- Multi-head self-attention forward map with merged weights `(W₁, W₂)` and `1 / √d` scaling. -/
noncomputable def mhsaMergedForward (σ : Matrix s s ℝ → Matrix s s ℝ) (X : Matrix s d ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ) : Matrix s c ℝ :=
  ∑ j : Fin m, σ ((Real.sqrt (Fintype.card d))⁻¹ • (X * W₁ j * Xᵀ)) * X * W₂ j
theorem mhsaMergedForward_def (σ : Matrix s s ℝ → Matrix s s ℝ) (X : Matrix s d ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ) : mhsaMergedForward σ X W₁ W₂ =
      ∑ j : Fin m, σ ((Real.sqrt (Fintype.card d))⁻¹ • (X * W₁ j * Xᵀ)) * X * W₂ j := rfl
/-- Merging `W₁ j := Q j * (K j)ᵀ` and `W₂ j := V j * W j` reduces `mhsaQKVWForward` to
`mhsaMergedForward`. -/
theorem mhsaQKVWForward_eq_mhsaMergedForward {d_k d_v : Type*} [Fintype d_k] [Fintype d_v]
    (σ : Matrix s s ℝ → Matrix s s ℝ) (X : Matrix s d ℝ) {m : ℕ} (Q K : Fin m → Matrix d d_k ℝ)
    (V : Fin m → Matrix d d_v ℝ) (W : Fin m → Matrix d_v c ℝ) : mhsaQKVWForward σ X Q K V W =
      mhsaMergedForward σ X (fun j ↦ Q j * (K j)ᵀ) (fun j ↦ V j * W j) := by
  rw [mhsaQKVWForward_def, mhsaMergedForward_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mul_assoc]
/-- Unscaled single-head linear self-attention map `(X * W₁ * Xᵀ) * X * W₂`. -/
def mhsaLinearHead (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) : Matrix s c ℝ :=
  (X * W₁ * Xᵀ) * X * W₂
theorem mhsaLinearHead_def (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) :
    mhsaLinearHead X W₁ W₂ = (X * W₁ * Xᵀ) * X * W₂ := rfl
/-- Unscaled single-head ReLU self-attention map `(X * W₁ * Xᵀ)_+ * X * W₂`. -/
def mhsaReluHead (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) : Matrix s c ℝ :=
  reluMatrix (X * W₁ * Xᵀ) * X * W₂
theorem mhsaReluHead_def (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) :
    mhsaReluHead X W₁ W₂ = reluMatrix (X * W₁ * Xᵀ) * X * W₂ := rfl
end ForwardHeads
private lemma scaledHead_primalVal_eq {ι s d c : Type*} [Fintype ι] [Fintype d] [Fintype c]
    {headScaled headUnscaled : ι → Matrix d d ℝ → Matrix d c ℝ → Matrix s c ℝ} {α : ℝ} (hα : 0 < α)
    (hfwd : ∀ i W₁ W₂, headUnscaled i (Real.sqrt α • W₁) (Real.sqrt α • W₂) = headScaled i W₁ W₂)
    (hbwd : ∀ i W₁ W₂,
      headScaled i ((Real.sqrt α)⁻¹ • W₁) ((Real.sqrt α)⁻¹ • W₂) = headUnscaled i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) :
    linearArchPrimalVal headScaled Y L β m = linearArchPrimalVal headUnscaled Y L (β / α) m := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [linearArchPrimalVal_def, linearArchPrimalVal_def]
  refine le_antisymm (le_iInf fun P ↦ ?_) (le_iInf fun P ↦ ?_)
  · refine iInf_le_of_le (fun j ↦ (Real.sqrt α)⁻¹ • P.1 j, fun j ↦ (Real.sqrt α)⁻¹ • P.2 j)
      (EReal.coe_le_coe_iff.mpr ?_)
    rw [linearArchPrimalObj_def, linearArchPrimalObj_def]
    simp_rw [hbwd, frobNorm_smul, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow,
      Real.sq_sqrt hα.le, ← mul_add, ← Finset.mul_sum]; exact le_of_eq (by ring)
  · refine iInf_le_of_le (fun j ↦ Real.sqrt α • P.1 j, fun j ↦ Real.sqrt α • P.2 j)
      (EReal.coe_le_coe_iff.mpr ?_)
    rw [linearArchPrimalObj_def, linearArchPrimalObj_def]
    simp_rw [hfwd, frobNorm_smul, abs_of_pos hs, mul_pow, Real.sq_sqrt hα.le, ← mul_add,
      ← Finset.mul_sum]; exact le_of_eq (by field_simp [hα.ne'])
section ScalingTheorems
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [Fintype d] [Fintype c]
  (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Rescaling `(W₁, W₂) ↦ (√α • W₁, √α • W₂)` equates `α`-scaled linear MHSA at `β` to unscaled
linear MHSA at `β / α`. -/
theorem mhsaScaledLinearPrimalVal_eq {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) :
    linearArchPrimalVal (fun i W₁ W₂ ↦ (α • (X i * W₁ * (X i)ᵀ)) * X i * W₂) Y L β m =
      linearArchPrimalVal (fun i ↦ mhsaLinearHead (X i)) Y L (β / α) m := by
  have hs_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have h1 : (Real.sqrt α)⁻¹ * (α * (Real.sqrt α)⁻¹) = 1 := by
    field_simp [hs_ne]; exact (Real.sq_sqrt hα.le).symm
  refine scaledHead_primalVal_eq hα (fun i W₁ W₂ ↦ ?_) (fun i W₁ W₂ ↦ ?_) Y L β m <;>
    rw [mhsaLinearHead_def] <;>
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hα.le, h1]
/-- Rescaling `(W₁, W₂) ↦ (√α • W₁, √α • W₂)` equates `α`-scaled ReLU MHSA at `β` to unscaled ReLU
MHSA at `β / α`. -/
theorem mhsaScaledReluPrimalVal_eq {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) :
    linearArchPrimalVal (fun i W₁ W₂ ↦ reluMatrix (α • (X i * W₁ * (X i)ᵀ)) * X i * W₂) Y L β m =
      linearArchPrimalVal (fun i ↦ mhsaReluHead (X i)) Y L (β / α) m := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have h1 : (Real.sqrt α)⁻¹ * (α * (Real.sqrt α)⁻¹) = 1 := by
    field_simp [hs.ne']; exact (Real.sq_sqrt hα.le).symm
  refine scaledHead_primalVal_eq hα (fun i W₁ W₂ ↦ ?_) (fun i W₁ W₂ ↦ ?_) Y L β m
  · rw [mhsaReluHead_def]; simp only [Matrix.mul_smul, Matrix.smul_mul,
      reluMatrix_smul_of_nonneg hs.le, reluMatrix_smul_of_nonneg hα.le, smul_smul,
      Real.mul_self_sqrt hα.le]
  · rw [mhsaReluHead_def]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      reluMatrix_smul_of_nonneg (mul_nonneg hα.le (inv_nonneg.mpr hs.le)), h1, one_smul]
/-- Standard `1 / √d`-scaled linear MHSA primal optimal value equals unscaled linear MHSA at
weight decay `β * √d`. -/
theorem mhsaSqrtScaledLinearPrimalVal_eq [Nonempty d] (β : ℝ) (m : ℕ) :
    linearArchPrimalVal
      (fun i W₁ W₂ ↦ ((Real.sqrt (Fintype.card d))⁻¹ • (X i * W₁ * (X i)ᵀ)) * X i * W₂) Y L β m =
      linearArchPrimalVal (fun i ↦ mhsaLinearHead (X i)) Y L
        (β * Real.sqrt (Fintype.card d)) m := by
  rw [mhsaScaledLinearPrimalVal_eq X Y L
    (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := d))))) β m,
    div_inv_eq_mul]
/-- Standard `1 / √d`-scaled ReLU MHSA primal optimal value equals unscaled ReLU MHSA at weight
decay `β * √d`. -/
theorem mhsaSqrtScaledReluPrimalVal_eq [Nonempty d] (β : ℝ) (m : ℕ) :
    linearArchPrimalVal
      (fun i W₁ W₂ ↦ reluMatrix ((Real.sqrt (Fintype.card d))⁻¹ • (X i * W₁ * (X i)ᵀ)) * X i * W₂)
      Y L β m =
      linearArchPrimalVal (fun i ↦ mhsaReluHead (X i)) Y L (β * Real.sqrt (Fintype.card d)) m := by
  rw [mhsaScaledReluPrimalVal_eq X Y L
    (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := d))))) β m,
    div_inv_eq_mul]
end ScalingTheorems
end ForwardAndScaling

/-! ### 2. Linear Activation MHSA Convex Equivalence, Strong Duality, and SVD Recovery -/
section LinearMHSA
private lemma card_prod_min_le {d c : Type*} [Fintype d] [Fintype c] {m : ℕ}
    (hm : min (Fintype.card d ^ 2) (Fintype.card d * Fintype.card c) ≤ m) :
    min (Fintype.card (d × d)) (Fintype.card (d × c)) ≤ m := by
  simpa [Fintype.card_prod, sq] using hm
section BlocksAndMap
variable {d c : Type*}
/-- Extracted `(k, ℓ)`-block `Z^{(k, ℓ)} ∈ ℝ^{d × c}` of `Z ∈ ℝ^{(d × d) × (d × c)}`. -/
def mhsaBlock (Z : Matrix (d × d) (d × c) ℝ) (k ℓ : d) : Matrix d c ℝ :=
  Matrix.of fun a c₀ ↦ Z (k, a) (ℓ, c₀)
theorem mhsaBlock_def (Z : Matrix (d × d) (d × c) ℝ) (k ℓ : d) :
    mhsaBlock Z k ℓ = Matrix.of fun a c₀ ↦ Z (k, a) (ℓ, c₀) := rfl
@[simp, grind =] theorem mhsaBlock_apply (Z : Matrix (d × d) (d × c) ℝ) (k ℓ a : d) (c₀ : c) :
    mhsaBlock Z k ℓ a c₀ = Z (k, a) (ℓ, c₀) := rfl
@[simp] theorem mhsaBlock_add (Z₁ Z₂ : Matrix (d × d) (d × c) ℝ) (k ℓ : d) :
    mhsaBlock (Z₁ + Z₂) k ℓ = mhsaBlock Z₁ k ℓ + mhsaBlock Z₂ k ℓ := by ext; simp
@[simp] theorem mhsaBlock_smul (r : ℝ) (Z : Matrix (d × d) (d × c) ℝ) (k ℓ : d) :
    mhsaBlock (r • Z) k ℓ = r • mhsaBlock Z k ℓ := by ext; simp
end BlocksAndMap
section LinearPredMap
variable {s d c : Type*} [Fintype s] [Fintype d] (X : Matrix s d ℝ)
/-- Gram-weighted linear prediction operator `Z ↦ ∑ k, ∑ ℓ, G[k, ℓ] • (X * Z^{(k, ℓ)})`. -/
def mhsaLinearMap : Matrix (d × d) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Z := ∑ k : d, ∑ ℓ : d, gramMatrix X k ℓ • (X * mhsaBlock Z k ℓ)
  map_add' _ _ := by simp_rw [mhsaBlock_add, Matrix.mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' r _ := by simp only [RingHom.id_apply]; simp_rw [mhsaBlock_smul, Matrix.mul_smul,
    smul_comm _ r, Finset.smul_sum]
@[simp] theorem mhsaLinearMap_apply (Z : Matrix (d × d) (d × c) ℝ) :
    mhsaLinearMap X Z = ∑ k : d, ∑ ℓ : d, gramMatrix X k ℓ • (X * mhsaBlock Z k ℓ) := rfl
/-- Rank-one identity mapping `vec(W₁) vec(W₂)ᵀ` to `mhsaLinearHead X W₁ W₂`. -/
theorem mhsaLinearMap_vecMulVec (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) :
    mhsaLinearMap X (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm d d) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) = mhsaLinearHead X W₁ W₂ := by
  set Z := Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm d d) W₁)
    (matFlattenEquiv (Equiv.refl (d × c)) W₂)
  have hinner : ∑ k : d, ∑ ℓ : d, gramMatrix X k ℓ • mhsaBlock Z k ℓ = W₁ * gramMatrix X * W₂ := by
    ext a c₀; simp only [Matrix.sum_apply, Matrix.smul_apply, mhsaBlock_apply, Z,
      Matrix.vecMulVec_apply, matFlattenEquiv_apply, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, Equiv.refl_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mhsaLinearMap_apply]; simp_rw [← Matrix.mul_smul, ← Matrix.mul_sum]
  rw [hinner, mhsaLinearHead_def, gramMatrix_def]; simp only [Matrix.mul_assoc]
end LinearPredMap
section LinearPrimalAndFeature
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [Fintype d] [Fintype c]
/-- Non-convex weight-decay primal training objective for `m`-head linear self-attention. -/
noncomputable def mhsaLinearPrimalObj (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : Fin m, mhsaLinearHead (X i) (W₁ j) (W₂ j)) (Y i) +
    (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)
theorem mhsaLinearPrimalObj_def (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ) : mhsaLinearPrimalObj X Y L β W₁ W₂ =
      ∑ i : ι, L (∑ j : Fin m, mhsaLinearHead (X i) (W₁ j) (W₂ j)) (Y i) +
        (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := rfl
end LinearPrimalAndFeature
/-- First-layer feature map `(X * W₁ * Xᵀ) * X` of a linear self-attention head. -/
def mhsaLinearFeature {s d : Type*} [Fintype s] [Fintype d]
    (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) : Matrix s d ℝ := (X * W₁ * Xᵀ) * X
theorem mhsaLinearFeature_def {s d : Type*} [Fintype s] [Fintype d]
    (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) : mhsaLinearFeature X W₁ = (X * W₁ * Xᵀ) * X := rfl
theorem mhsaLinearFeature_isPosHomogeneous1 {s d : Type*} [Fintype s] [Fintype d] :
    IsPosHomogeneous1 (mhsaLinearFeature (s := s) (d := d)) := by
  rw [isPosHomogeneous1_iff]; intro X W₁ α _
  rw [mhsaLinearFeature_def, mhsaLinearFeature_def]; simp only [Matrix.mul_smul, Matrix.smul_mul]
section LinearConvex
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [Fintype d] [DecidableEq d]
  [Fintype c] [DecidableEq c] (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
  (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Equivalent nuclear-norm-regularized convex objective for linear multi-head self-attention. -/
noncomputable def mhsaLinearConvexObj (β : ℝ) (Z : Matrix (d × d) (d × c) ℝ) : ℝ :=
  ∑ i : ι, L (mhsaLinearMap (X i) Z) (Y i) + β * Z.nuclearNorm
theorem mhsaLinearConvexObj_def (β : ℝ) (Z : Matrix (d × d) (d × c) ℝ) :
    mhsaLinearConvexObj X Y L β Z = ∑ i : ι, L (mhsaLinearMap (X i) Z) (Y i) + β * Z.nuclearNorm :=
  rfl
/-- Exact primal-to-convex equivalence for `m`-head linear MHSA when `min(d², d c) ≤ m`, `0 ≤ β`. -/
theorem theo_lin_attention {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card d ^ 2) (Fintype.card d * Fintype.card c) ≤ m) :
    (⨅ P : (Fin m → Matrix d d ℝ) × (Fin m → Matrix d c ℝ),
      (mhsaLinearPrimalObj X Y L β P.1 P.2 : EReal)) =
      ⨅ Z : Matrix (d × d) (d × c) ℝ, (mhsaLinearConvexObj X Y L β Z : EReal) := by
  have heq := linearArchPrimalVal_eq_convexVal (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun i W₁ W₂ ↦ mhsaLinearMap_vecMulVec (X i) W₁ W₂) Y L hβ (card_prod_min_le hm)
  rwa [linearArchPrimalVal_def, linearArchConvexVal_def] at heq
/-- Four-way strong duality chain for linear multi-head self-attention under convex losses. -/
theorem mhsaLinear_duality_chain (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card d ^ 2) (Fintype.card d * Fintype.card c) ≤ m) :
    primalWeightDecayVal mhsaLinearFeature X Y L β m =
        primalRescaledVal mhsaLinearFeature X Y L β m ∧
      primalRescaledVal mhsaLinearFeature X Y L β m =
        linearArchConvexVal (fun i ↦ mhsaLinearMap (X i)) Y L β ∧
      linearArchConvexVal (fun i ↦ mhsaLinearMap (X i)) Y L β =
        fenchelDualVal mhsaLinearFeature X Y L β := by
  refine lem_duality_linear (Equiv.prodComm d d) (Equiv.refl (d × c))
    mhsaLinearFeature_isPosHomogeneous1 X (fun i W₁ W₂ ↦ ?_) Y L hL hβ (card_prod_min_le hm)
  rw [mhsaLinearMap_vecMulVec, mhsaLinearHead_def, mhsaLinearFeature_def]
/-- Compact-SVD primal reconstruction and global-minimizer transfer for linear self-attention. -/
theorem mhsaLinear_svd_recovery (β : ℝ) (Z : Matrix (d × d) (d × c) ℝ) {m : ℕ} (hm : Z.rank ≤ m) :
    ∃ (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ),
      primalToConvexLinear (Equiv.prodComm d d) (Equiv.refl (d × c)) W₁ W₂ = Z ∧
      (∀ i, ∑ j : Fin m, mhsaLinearHead (X i) (W₁ j) (W₂ j) = mhsaLinearMap (X i) Z) ∧
      (1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) = Z.nuclearNorm ∧
      mhsaLinearPrimalObj X Y L β W₁ W₂ = mhsaLinearConvexObj X Y L β Z ∧
      (0 ≤ β → (∀ Z', mhsaLinearConvexObj X Y L β Z ≤ mhsaLinearConvexObj X Y L β Z') →
        ∀ (W₁' : Fin m → Matrix d d ℝ) (W₂' : Fin m → Matrix d c ℝ),
          mhsaLinearPrimalObj X Y L β W₁ W₂ ≤ mhsaLinearPrimalObj X Y L β W₁' W₂') := by
  obtain ⟨W₁, W₂, hptc, hpred, hreg⟩ := exists_primal_of_convexLinear_of_rank_le
    (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun i W₁ W₂ ↦ mhsaLinearMap_vecMulVec (X i) W₁ W₂) Z hm
  have hobj : mhsaLinearPrimalObj X Y L β W₁ W₂ = mhsaLinearConvexObj X Y L β Z := by
    rw [mhsaLinearPrimalObj_def, mhsaLinearConvexObj_def]; simp_rw [hpred]
    rw [show (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) =
      β * ((1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)) by ring, hreg]
  refine ⟨W₁, W₂, hptc, hpred, hreg, hobj, fun hβ hmin W₁' W₂' ↦ ?_⟩
  obtain ⟨hp', hr'⟩ := primalToConvexLinear_spec (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun i A B ↦ mhsaLinearMap_vecMulVec (X i) A B) W₁' W₂'
  rw [hobj]
  refine (hmin (primalToConvexLinear (Equiv.prodComm d d) (Equiv.refl (d × c)) W₁' W₂')).trans ?_
  rw [mhsaLinearConvexObj_def, mhsaLinearPrimalObj_def]; simp_rw [hp']; nlinarith
/-- Reverse primal-to-convex optimal solution mapping via `primalToConvexLinear`. -/
theorem mhsaLinear_primal_to_convex_recovery {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card d ^ 2) (Fintype.card d * Fintype.card c) ≤ m)
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ)
    (hmin : ∀ (W₁' : Fin m → Matrix d d ℝ) (W₂' : Fin m → Matrix d c ℝ),
      mhsaLinearPrimalObj X Y L β W₁ W₂ ≤ mhsaLinearPrimalObj X Y L β W₁' W₂') :
    let Z := primalToConvexLinear (Equiv.prodComm d d) (Equiv.refl (d × c)) W₁ W₂
    mhsaLinearConvexObj X Y L β Z = mhsaLinearPrimalObj X Y L β W₁ W₂ ∧
      ∀ Z' : Matrix (d × d) (d × c) ℝ,
        mhsaLinearConvexObj X Y L β Z ≤ mhsaLinearConvexObj X Y L β Z' := by
  intro Z
  obtain ⟨hp, hr⟩ := primalToConvexLinear_spec (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun i A B ↦ mhsaLinearMap_vecMulVec (X i) A B) W₁ W₂
  have hle : mhsaLinearConvexObj X Y L β Z ≤ mhsaLinearPrimalObj X Y L β W₁ W₂ := by
    dsimp only [Z]; rw [mhsaLinearConvexObj_def, mhsaLinearPrimalObj_def]; simp_rw [hp]; nlinarith
  have hlb (Z' : Matrix (d × d) (d × c) ℝ) :
      mhsaLinearPrimalObj X Y L β W₁ W₂ ≤ mhsaLinearConvexObj X Y L β Z' := by
    obtain ⟨W₁', W₂', _, _, _, hobj', _⟩ :=
      mhsaLinear_svd_recovery X Y L β Z' ((matrix_rank_le_min_card Z').trans (card_prod_min_le hm))
    exact (hmin W₁' W₂').trans_eq hobj'
  exact ⟨le_antisymm hle (hlb Z), fun Z' ↦ hle.trans (hlb Z')⟩
end LinearConvex
end LinearMHSA

/-! ### 3. Unregularized Single-Sample Equivalence with Two-Layer Linear MLP -/
section BetaZeroMLP
/-- On a single sample `(X, Y)` at `β = 0`, convex linear MHSA equals the convex linear MLP. -/
theorem mhsaLinear_eq_linearMLP_of_beta_zero_single {s d c : Type*} [Fintype s] [Fintype d]
    [DecidableEq d] [Fintype c] [DecidableEq c] (X : Matrix s d ℝ) (Y : Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) :
    (⨅ Z : Matrix (d × d) (d × c) ℝ,
      (mhsaLinearConvexObj (fun _ : Unit ↦ X) (fun _ ↦ Y) L 0 Z : EReal)) =
      ⨅ W : Matrix d c ℝ, (linearMLPConvexObj X Y L 0 W : EReal) := by
  refine le_antisymm (le_iInf fun W ↦ ?_) (le_iInf fun Z ↦ ?_)
  · by_cases hX : X = 0
    · refine iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr ?_)
      rw [mhsaLinearConvexObj_def, linearMLPConvexObj_def]; simp [hX]
    · obtain ⟨t₀, k₀, ht₀k₀⟩ : ∃ (t₀ : s) (k₀ : d), X t₀ k₀ ≠ 0 := by
        by_contra! hall; exact hX (Matrix.ext hall)
      have hG_pos : 0 < gramMatrix X k₀ k₀ := by
        rw [gramMatrix_apply]; exact Finset.sum_pos' (fun t _ ↦ mul_self_nonneg (X t k₀))
          ⟨t₀, Finset.mem_univ t₀, mul_self_pos.mpr ht₀k₀⟩
      let Z₀ : Matrix (d × d) (d × c) ℝ := Matrix.of fun ka lc ↦
        if ka.1 = k₀ ∧ lc.1 = k₀ then (gramMatrix X k₀ k₀)⁻¹ * W ka.2 lc.2 else 0
      have hblk (k ℓ : d) : mhsaBlock Z₀ k ℓ =
          if k = k₀ ∧ ℓ = k₀ then (gramMatrix X k₀ k₀)⁻¹ • W else 0 := by
        ext a c₀; simp only [mhsaBlock_apply, Z₀, Matrix.of_apply]; split_ifs <;> simp
      have hmap : mhsaLinearMap X Z₀ = X * W := by
        rw [mhsaLinearMap_apply, Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
        · simp only [hblk, and_self, ↓reduceIte, Matrix.mul_smul, smul_smul,
            mul_inv_cancel₀ hG_pos.ne', one_smul]
        · intro ℓ _ hℓ; simp [hblk, hℓ]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
        · intro k _ hk; exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [hblk, hk]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      refine iInf_le_of_le Z₀ (EReal.coe_le_coe_iff.mpr ?_)
      rw [mhsaLinearConvexObj_def, linearMLPConvexObj_def, Fintype.sum_unique, hmap]; simp
  · let W₀ : Matrix d c ℝ := ∑ k : d, ∑ ℓ : d, gramMatrix X k ℓ • mhsaBlock Z k ℓ
    refine iInf_le_of_le W₀ (EReal.coe_le_coe_iff.mpr ?_)
    rw [linearMLPConvexObj_def, mhsaLinearConvexObj_def, Fintype.sum_unique, mhsaLinearMap_apply]
    have hmul : X * W₀ = ∑ k : d, ∑ ℓ : d, gramMatrix X k ℓ • (X * mhsaBlock Z k ℓ) := by
      dsimp only [W₀]; simp_rw [Matrix.mul_sum, Matrix.mul_smul]
    rw [hmul]; simp
end BetaZeroMLP

/-! ### 4. Uncorrelated Feature Groups and Block-Diagonal Linear MHSA (Corollary 3.2) -/
section BlockDiagonalMHSA
section DiagSubBlocks
variable {B c : Type*} {feat : B → Type*}
/-- Sub-block `Z^{(b, k, ℓ)} ∈ ℝ^{d × c}` of the `b`-th feature-group matrix `Z^{(b)}`. -/
def mhsaDiagSubBlock (Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ)
    (b : B) (k ℓ : feat b) : Matrix (Σ b', feat b') c ℝ :=
  Matrix.of fun a c₀ ↦ Z_blk b (k, a) (ℓ, c₀)
theorem mhsaDiagSubBlock_def (Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ)
    (b : B) (k ℓ : feat b) :
    mhsaDiagSubBlock Z_blk b k ℓ = Matrix.of fun a c₀ ↦ Z_blk b (k, a) (ℓ, c₀) := rfl
@[simp, grind =] theorem mhsaDiagSubBlock_apply
    (Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ)
    (b : B) (k ℓ : feat b) (a : Σ b', feat b') (c₀ : c) :
    mhsaDiagSubBlock Z_blk b k ℓ a c₀ = Z_blk b (k, a) (ℓ, c₀) := rfl
end DiagSubBlocks
private def sigmaProdEquiv {B : Type*} (feat : B → Type*) (γ : Type*) :
    (Σ b : B, feat b × γ) ≃ (Σ b : B, feat b) × γ :=
  ⟨fun x ↦ (⟨x.1, x.2.1⟩, x.2.2), fun y ↦ ⟨y.1.1, (y.1.2, y.2)⟩,
    fun x ↦ by cases x; rfl, fun y ↦ by cases y; rfl⟩
private lemma mhsaLinearMap_eq_sum_diagBlocks_of_uncorr {ι B s c : Type*} {feat : B → Type*}
    [Fintype B] [Fintype s] [∀ b, Fintype (feat b)] {X : ι → Matrix s (Σ b, feat b) ℝ}
    (hUncorr : ∀ (i : ι) (b₁ b₂ : B) (k : feat b₁) (ℓ : feat b₂),
      b₁ ≠ b₂ → gramMatrix (X i) ⟨b₁, k⟩ ⟨b₂, ℓ⟩ = 0)
    (Z : Matrix ((Σ b, feat b) × (Σ b, feat b)) ((Σ b, feat b) × c) ℝ) (i : ι) :
    mhsaLinearMap (X i) Z = ∑ b : B, ∑ k : feat b, ∑ ℓ : feat b,
      gramMatrix (X i) ⟨b, k⟩ ⟨b, ℓ⟩ • (X i * mhsaBlock Z ⟨b, k⟩ ⟨b, ℓ⟩) := by
  classical
  rw [mhsaLinearMap_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single b₁]
  · intro b₂ _ hb₂
    exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [hUncorr i b₁ b₂ k ℓ hb₂.symm, zero_smul]
  · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
section UncorrTheorems
variable {ι B s c : Type*} {feat : B → Type*} [Fintype ι] [Fintype B] [DecidableEq B] [Fintype s]
  [∀ b, Fintype (feat b)] [∀ b, DecidableEq (feat b)] [Fintype c] [DecidableEq c]
  (X : ι → Matrix s (Σ b, feat b) ℝ) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
omit [DecidableEq B] in
/-- Block-diagonal nuclear-norm convex MHSA objective over feature groups `b : B`. -/
noncomputable def mhsaBlockDiagConvexObj (β : ℝ)
    (Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ) : ℝ :=
  ∑ i : ι, L (∑ b : B, ∑ k : feat b, ∑ ℓ : feat b,
      gramMatrix (X i) ⟨b, k⟩ ⟨b, ℓ⟩ • (X i * mhsaDiagSubBlock Z_blk b k ℓ)) (Y i) +
    β * ∑ b : B, (Z_blk b).nuclearNorm
omit [DecidableEq B] in
theorem mhsaBlockDiagConvexObj_def (β : ℝ)
    (Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ) :
    mhsaBlockDiagConvexObj X Y L β Z_blk =
      ∑ i : ι, L (∑ b : B, ∑ k : feat b, ∑ ℓ : feat b,
          gramMatrix (X i) ⟨b, k⟩ ⟨b, ℓ⟩ • (X i * mhsaDiagSubBlock Z_blk b k ℓ)) (Y i) +
        β * ∑ b : B, (Z_blk b).nuclearNorm := rfl
/-- Block-diagonal Gram reduction of the full nuclear-norm convex MHSA program. -/
theorem cor_lin_attention_convex
    (hUncorr : ∀ (i : ι) (b₁ b₂ : B) (k : feat b₁) (ℓ : feat b₂),
      b₁ ≠ b₂ → gramMatrix (X i) ⟨b₁, k⟩ ⟨b₂, ℓ⟩ = 0) {β : ℝ} (hβ : 0 ≤ β) :
    (⨅ Z : Matrix ((Σ b, feat b) × (Σ b, feat b)) ((Σ b, feat b) × c) ℝ,
      (mhsaLinearConvexObj X Y L β Z : EReal)) =
      ⨅ Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ,
        (mhsaBlockDiagConvexObj X Y L β Z_blk : EReal) := by
  let e₁ := sigmaProdEquiv feat (Σ b', feat b'); let e₂ := sigmaProdEquiv feat c
  refine le_antisymm (le_iInf fun Z_blk ↦ ?_) (le_iInf fun Z ↦ ?_)
  · let Z_diag := sigmaBlockDiag Z_blk; let Z := Z_diag.submatrix e₁.symm e₂.symm
    refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
    rw [mhsaLinearConvexObj_def, mhsaBlockDiagConvexObj_def]
    have hnn : Z.nuclearNorm = ∑ b : B, (Z_blk b).nuclearNorm := by
      rw [nuclearNorm_submatrix_equiv e₁.symm e₂.symm Z_diag, sigmaBlockDiag_nuclearNorm]
    have hblk (b : B) (k ℓ : feat b) :
        mhsaBlock Z ⟨b, k⟩ ⟨b, ℓ⟩ = mhsaDiagSubBlock Z_blk b k ℓ := by
      ext a c₀; simp [Z, Z_diag, e₁, e₂, sigmaProdEquiv, sigmaBlockDiag_apply]
    simp_rw [mhsaLinearMap_eq_sum_diagBlocks_of_uncorr hUncorr Z, hblk, hnn]; exact le_rfl
  · let Z' := Z.submatrix e₁ e₂; let Z_blk := fun b ↦ sigmaBlockExtract Z' b
    refine iInf_le_of_le Z_blk (EReal.coe_le_coe_iff.mpr ?_)
    rw [mhsaBlockDiagConvexObj_def, mhsaLinearConvexObj_def]
    have hnn : ∑ b : B, (Z_blk b).nuclearNorm ≤ Z.nuclearNorm :=
      (sum_sigmaBlockExtract_nuclearNorm_le Z').trans_eq (nuclearNorm_submatrix_equiv e₁ e₂ Z)
    have hblk (b : B) (k ℓ : feat b) :
        mhsaDiagSubBlock Z_blk b k ℓ = mhsaBlock Z ⟨b, k⟩ ⟨b, ℓ⟩ := by
      ext a c₀; simp [Z_blk, Z', e₁, e₂, sigmaProdEquiv, sigmaBlockExtract_apply]
    simp_rw [mhsaLinearMap_eq_sum_diagBlocks_of_uncorr hUncorr Z, hblk]; nlinarith
/-- Under uncorrelated feature groups and `min(d², d c) ≤ m`, both the primal and full convex MHSA
optimal values equal the block-diagonal convex program. -/
theorem cor_lin_attention
    (hUncorr : ∀ (i : ι) (b₁ b₂ : B) (k : feat b₁) (ℓ : feat b₂),
      b₁ ≠ b₂ → gramMatrix (X i) ⟨b₁, k⟩ ⟨b₂, ℓ⟩ = 0) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card (Σ b, feat b) ^ 2) (Fintype.card (Σ b, feat b) * Fintype.card c) ≤ m) :
    (⨅ P : (Fin m → Matrix (Σ b, feat b) (Σ b, feat b) ℝ) × (Fin m → Matrix (Σ b, feat b) c ℝ),
      (mhsaLinearPrimalObj X Y L β P.1 P.2 : EReal)) =
      (⨅ Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ,
        (mhsaBlockDiagConvexObj X Y L β Z_blk : EReal)) ∧
    (⨅ Z : Matrix ((Σ b, feat b) × (Σ b, feat b)) ((Σ b, feat b) × c) ℝ,
      (mhsaLinearConvexObj X Y L β Z : EReal)) =
      ⨅ Z_blk : ∀ b : B, Matrix (feat b × (Σ b', feat b')) (feat b × c) ℝ,
        (mhsaBlockDiagConvexObj X Y L β Z_blk : EReal) := by
  have hcvx := cor_lin_attention_convex X Y L hUncorr hβ
  exact ⟨(theo_lin_attention X Y L hβ hm).trans hcvx, hcvx⟩
end UncorrTheorems
end BlockDiagonalMHSA

/-! ### 5. ReLU Activation MHSA Convex Equivalence, Local Correlation, and Recovery -/
section ReluMHSA
/-- Vertically stacked self-Kronecker data matrix `[(X_i ⊗ X_i)]_{i : ι}`. -/
def mhsaStackedKron {ι s d : Type*} (X : ι → Matrix s d ℝ) : Matrix (ι × s × s) (d × d) ℝ :=
  Matrix.of fun idx kd ↦ (X idx.1 ⊗ₖ X idx.1) (idx.2.1, idx.2.2) (kd.1, kd.2)
theorem mhsaStackedKron_def {ι s d : Type*} (X : ι → Matrix s d ℝ) : mhsaStackedKron X =
    Matrix.of fun idx kd ↦ (X idx.1 ⊗ₖ X idx.1) (idx.2.1, idx.2.2) (kd.1, kd.2) := rfl
@[simp, grind =] theorem mhsaStackedKron_apply {ι s d : Type*} (X : ι → Matrix s d ℝ)
    (idx : ι × s × s) (kd : d × d) :
    mhsaStackedKron X idx kd = X idx.1 idx.2.1 kd.1 * X idx.1 idx.2.2 kd.2 := rfl
/-- Kronecker-vectorization identity `(X_i ⊗ X_i) vec(W₁) = vec(X_i W₁ X_iᵀ)`. -/
theorem mhsaStackedKron_mulVec_matFlattenEquiv {ι s d : Type*} [Fintype d]
    (X : ι → Matrix s d ℝ) (W₁ : Matrix d d ℝ) (i : ι) (t r : s) :
    (mhsaStackedKron X *ᵥ matFlattenEquiv (Equiv.prodComm d d) W₁) (i, t, r) =
      (X i * W₁ * (X i)ᵀ) r t := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [mhsaStackedKron_apply, matFlattenEquiv_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
section MaskedGramOps
variable {s d c : Type*} [Fintype s] [DecidableEq s]
/-- Masked token-feature Gram matrix `(X_i ⊗ I_s)ᵀ D_i (X_i ⊗ I_s) ∈ ℝ^{(d × s) × (d × s)}`. -/
def mhsaMaskedGram (X_i : Matrix s d ℝ) (D_i : Matrix (s × s) (s × s) ℝ) :
    Matrix (d × s) (d × s) ℝ := (X_i ⊗ₖ (1 : Matrix s s ℝ))ᵀ * D_i * (X_i ⊗ₖ (1 : Matrix s s ℝ))
theorem mhsaMaskedGram_def (X_i : Matrix s d ℝ) (D_i : Matrix (s × s) (s × s) ℝ) :
    mhsaMaskedGram X_i D_i = (X_i ⊗ₖ (1 : Matrix s s ℝ))ᵀ * D_i * (X_i ⊗ₖ (1 : Matrix s s ℝ)) :=
  rfl
/-- The `(k, ℓ)` token-space block `G_{i, j}^{(k, ℓ)} ∈ ℝ^{s × s}` of `mhsaMaskedGram`. -/
def mhsaMaskedGramBlock (X_i : Matrix s d ℝ) (D_i : Matrix (s × s) (s × s) ℝ) (k ℓ : d) :
    Matrix s s ℝ := Matrix.of fun r₁ r₂ ↦ mhsaMaskedGram X_i D_i (k, r₁) (ℓ, r₂)
theorem mhsaMaskedGramBlock_def (X_i : Matrix s d ℝ) (D_i : Matrix (s × s) (s × s) ℝ) (k ℓ : d) :
    mhsaMaskedGramBlock X_i D_i k ℓ =
      Matrix.of fun r₁ r₂ ↦ mhsaMaskedGram X_i D_i (k, r₁) (ℓ, r₂) := rfl
@[simp, grind =] theorem mhsaMaskedGramBlock_apply (X_i : Matrix s d ℝ)
    (D_i : Matrix (s × s) (s × s) ℝ) (k ℓ : d) (r₁ r₂ : s) :
    mhsaMaskedGramBlock X_i D_i k ℓ r₁ r₂ = mhsaMaskedGram X_i D_i (k, r₁) (ℓ, r₂) := rfl
/-- Local correlation decomposition of `G_{i, j}^{(k, ℓ)}` into weighted `{0, 1}` diagonal masks. -/
theorem mhsaMaskedGramBlock_eq_local_corr (X_i : Matrix s d ℝ) (b_i : s × s → Bool) (k ℓ : d) :
    mhsaMaskedGramBlock X_i (diagMask b_i) k ℓ =
      ∑ t : s, (X_i t k * X_i t ℓ) • diagMask (fun r₁ : s ↦ b_i (t, r₁)) := by
  ext r₁ r₂; rw [mhsaMaskedGramBlock_apply, mhsaMaskedGram_def, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_eq_single r₁]
  · simp only [mul_diagMask_apply, Matrix.transpose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, ↓reduceIte, mul_one, Matrix.smul_apply, diagMask_apply, smul_eq_mul]
    split_ifs <;> ring
  · intro s₀ _ hs₀; simp only [mul_diagMask_apply, Matrix.transpose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, hs₀, ↓reduceIte, mul_zero, ite_self, zero_mul]
  · intro hr₁; exact absurd (Finset.mem_univ r₁) hr₁
end MaskedGramOps
section MaskedHeadsAndMaps
variable {s d c : Type*} [Fintype s] [Fintype d]
/-- Entrywise-masked single-head self-attention map retaining `(X_i W₁ X_iᵀ)[r₁, t]` on
`b_i(t, r₁)`. -/
def mhsaMaskedHead (X_i : Matrix s d ℝ) (b_i : s × s → Bool)
    (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) : Matrix s c ℝ :=
  (Matrix.of fun r₁ t ↦ if b_i (t, r₁) then (X_i * W₁ * X_iᵀ) r₁ t else 0) * X_i * W₂
theorem mhsaMaskedHead_def (X_i : Matrix s d ℝ) (b_i : s × s → Bool)
    (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) : mhsaMaskedHead X_i b_i W₁ W₂ =
      (Matrix.of fun r₁ t ↦ if b_i (t, r₁) then (X_i * W₁ * X_iᵀ) r₁ t else 0) * X_i * W₂ := rfl
variable [DecidableEq s]
/-- Linear prediction map `Z ↦ ∑ k, ∑ ℓ, G_{i, b_i}^{(k, ℓ)} X_i Z^{(k, ℓ)}` for mask `b_i`. -/
def mhsaMaskedMap (X_i : Matrix s d ℝ) (b_i : s × s → Bool) :
    Matrix (d × d) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Z := ∑ k : d, ∑ ℓ : d, mhsaMaskedGramBlock X_i (diagMask b_i) k ℓ * X_i * mhsaBlock Z k ℓ
  map_add' _ _ := by simp_rw [mhsaBlock_add, Matrix.mul_add, Finset.sum_add_distrib]
  map_smul' r _ := by
    simp only [RingHom.id_apply]; simp_rw [mhsaBlock_smul, Matrix.mul_smul, Finset.smul_sum]
@[simp] theorem mhsaMaskedMap_apply (X_i : Matrix s d ℝ) (b_i : s × s → Bool)
    (Z : Matrix (d × d) (d × c) ℝ) : mhsaMaskedMap X_i b_i Z =
      ∑ k : d, ∑ ℓ : d, mhsaMaskedGramBlock X_i (diagMask b_i) k ℓ * X_i * mhsaBlock Z k ℓ := rfl
/-- Rank-one factorization: `mhsaMaskedMap` on `vec(W₁) vec(W₂)ᵀ` equals `mhsaMaskedHead`. -/
theorem mhsaMaskedMap_vecMulVec (X_i : Matrix s d ℝ) (b_i : s × s → Bool)
    (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) :
    mhsaMaskedMap X_i b_i (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm d d) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) = mhsaMaskedHead X_i b_i W₁ W₂ := by
  ext r₁ c₀
  rw [mhsaMaskedMap_apply, mhsaMaskedHead_def, Matrix.mul_assoc, Matrix.sum_apply, Matrix.mul_apply]
  simp_rw [mhsaMaskedGramBlock_eq_local_corr, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  let mval : ℝ := if b_i (t, r₁) then 1 else 0
  have hmask_row (a : d) :
      (diagMask (fun r' : s ↦ b_i (t, r')) * X_i) r₁ a = mval * X_i r₁ a := by
    rw [diagMask_mul_apply]; dsimp only [mval]; split_ifs <;> ring
  have hmask_att : (if b_i (t, r₁) then (X_i * W₁ * X_iᵀ) r₁ t else 0) =
      mval * (X_i * W₁ * X_iᵀ) r₁ t := by dsimp only [mval]; split_ifs <;> ring
  rw [Matrix.of_apply, hmask_att]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hmask_row, mhsaBlock_apply,
    Matrix.vecMulVec_apply, matFlattenEquiv_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, Equiv.refl_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
end MaskedHeadsAndMaps
/-- Cone-linearization identity for ReLU MHSA when `vec(W₁)` satisfies `K_b u ≥ 0`. -/
theorem mhsaReluMap_vecMulVec_of_cone_nonneg {ι s d c : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype s] [DecidableEq s] [Fintype d] (X : ι → Matrix s d ℝ) (b : ι × s × s → Bool)
    (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ)
    (hcone : ∀ idx,
      0 ≤ (constraintMatrix b (mhsaStackedKron X) *ᵥ matFlattenEquiv (Equiv.prodComm d d) W₁) idx)
    (i : ι) :
    ∑ k : d, ∑ ℓ : d, mhsaMaskedGramBlock (X i) (diagMask fun tr ↦ b (i, tr.1, tr.2)) k ℓ * X i *
        mhsaBlock (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm d d) W₁)
          (matFlattenEquiv (Equiv.refl (d × c)) W₂)) k ℓ = mhsaReluHead (X i) W₁ W₂ := by
  rw [← mhsaMaskedMap_apply, mhsaMaskedMap_vecMulVec, mhsaMaskedHead_def, mhsaReluHead_def]
  congr 2; ext r₁ t; have htr := hcone (i, t, r₁)
  rw [constraintMatrix_mulVec_apply, mhsaStackedKron_mulVec_matFlattenEquiv] at htr
  rw [Matrix.of_apply, reluMatrix_apply]; cases hb : b (i, t, r₁) <;> rw [hb] at htr
  · simp only [Bool.false_eq_true, ↓reduceIte] at htr ⊢
    exact (Real.relu_of_nonpos (neg_nonneg.mp htr)).symm
  · simp only [↓reduceIte] at htr ⊢; exact (Real.relu_of_nonneg htr).symm
section ReluPrimalObjSection
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [Fintype d] [Fintype c]
/-- Non-convex weight-decay primal training objective for `m`-head ReLU self-attention. -/
noncomputable def mhsaReluPrimalObj (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : Fin m, mhsaReluHead (X i) (W₁ j) (W₂ j)) (Y i) +
    (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)
theorem mhsaReluPrimalObj_def (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ) : mhsaReluPrimalObj X Y L β W₁ W₂ =
      ∑ i : ι, L (∑ j : Fin m, mhsaReluHead (X i) (W₁ j) (W₂ j)) (Y i) +
        (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := rfl
end ReluPrimalObjSection
/-- Sauer–Shelah rank bound on hyperplane sign patterns generated by `mhsaStackedKron X`. -/
theorem mhsa_hyperplanePatterns_card_le {ι s d : Type*} [Fintype ι] [Fintype s] [Fintype d]
    (X : ι → Matrix s d ℝ) : (hyperplanePatterns (mhsaStackedKron X)).card ≤
      ∑ k ∈ Finset.Iic (mhsaStackedKron X).rank,
        (Fintype.card ι * Fintype.card s ^ 2).choose k := by
  simpa [Fintype.card_prod, sq] using card_hyperplanePatterns_le_sum_choose (mhsaStackedKron X)
/-- First-layer ReLU attention feature map `(X * W₁ * Xᵀ)_+ * X` of a ReLU self-attention head. -/
def mhsaReluFeature {s d : Type*} [Fintype s] [Fintype d]
    (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) : Matrix s d ℝ := reluMatrix (X * W₁ * Xᵀ) * X
theorem mhsaReluFeature_def {s d : Type*} [Fintype s] [Fintype d]
    (X : Matrix s d ℝ) (W₁ : Matrix d d ℝ) : mhsaReluFeature X W₁ = reluMatrix (X * W₁ * Xᵀ) * X :=
  rfl
theorem mhsaReluFeature_isPosHomogeneous1 {s d : Type*} [Fintype s] [Fintype d] :
    IsPosHomogeneous1 (mhsaReluFeature (s := s) (d := d)) := by
  rw [isPosHomogeneous1_iff]; intro X W₁ α hα
  rw [mhsaReluFeature_def, mhsaReluFeature_def, Matrix.mul_smul, Matrix.smul_mul,
    reluMatrix_smul_of_nonneg hα.le, Matrix.smul_mul]
section ReluConvex
variable {ι s d c : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype c] [DecidableEq c]
  (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Constrained-nuclear-norm convex objective for ReLU multi-head self-attention. -/
noncomputable def mhsaReluConvexObj (β : ℝ)
    (Z : hyperplanePatterns (mhsaStackedKron X) → Matrix (d × d) (d × c) ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : hyperplanePatterns (mhsaStackedKron X),
      mhsaMaskedMap (X i) (fun tr ↦ j.1 (i, tr.1, tr.2)) (Z j)) (Y i) +
    β * ∑ j : hyperplanePatterns (mhsaStackedKron X),
      constrainedNuclearNorm (constraintMatrix j.1 (mhsaStackedKron X)) (Z j)
theorem mhsaReluConvexObj_def (β : ℝ)
    (Z : hyperplanePatterns (mhsaStackedKron X) → Matrix (d × d) (d × c) ℝ) :
    mhsaReluConvexObj X Y L β Z =
      ∑ i : ι, L (∑ j : hyperplanePatterns (mhsaStackedKron X),
          mhsaMaskedMap (X i) (fun tr ↦ j.1 (i, tr.1, tr.2)) (Z j)) (Y i) +
        β * ∑ j : hyperplanePatterns (mhsaStackedKron X),
          constrainedNuclearNorm (constraintMatrix j.1 (mhsaStackedKron X)) (Z j) := rfl
/-- Exact primal-to-convex equivalence for ReLU MHSA when `card ι * card s * card c ≤ m` and
`0 ≤ β`. -/
theorem theo_relu_attention {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    (⨅ P : (Fin m → Matrix d d ℝ) × (Fin m → Matrix d c ℝ),
      (mhsaReluPrimalObj X Y L β P.1 P.2 : EReal)) =
      ⨅ Z ∈ reluArchCone (q := d × c) (mhsaStackedKron X),
        (mhsaReluConvexObj X Y L β Z : EReal) := by
  have heq := reluArchPrimalVal_eq_convexVal (Equiv.prodComm d d) (Equiv.refl (d × c))
    (mhsaStackedKron X) (Ψ := fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
    (headMap := fun i ↦ mhsaReluHead (X i)) (mhsaReluMap_vecMulVec_of_cone_nonneg X) Y L hβ hm
  rwa [linearArchPrimalVal_def, reluArchConvexVal_def] at heq
/-- Four-way ReLU self-attention strong duality chain under convex sample losses. -/
theorem mhsaRelu_duality_chain (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    primalWeightDecayVal mhsaReluFeature X Y L β m =
        primalRescaledVal mhsaReluFeature X Y L β m ∧
      primalRescaledVal mhsaReluFeature X Y L β m =
        reluArchConvexVal (fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
          (mhsaStackedKron X) Y L β ∧
      reluArchConvexVal (fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
          (mhsaStackedKron X) Y L β =
        fenchelDualVal mhsaReluFeature X Y L β := by
  refine lem_duality_relu (Equiv.prodComm d d) (Equiv.refl (d × c)) (mhsaStackedKron X)
    mhsaReluFeature_isPosHomogeneous1 X
    (Ψ := fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
    (fun b W₁ W₂ hcone i ↦ ?_) Y L hL hβ hm
  rw [mhsaMaskedMap_apply, mhsaReluMap_vecMulVec_of_cone_nonneg X b W₁ W₂ hcone i,
    mhsaReluHead_def, mhsaReluFeature_def]
/-- Global primal minimizer recovery for ReLU MHSA from any optimal cone-feasible `Z_opt`. -/
theorem mhsaRelu_optimal_primal_recovery {β : ℝ} (hβ : 0 ≤ β)
    {Z_opt : hyperplanePatterns (mhsaStackedKron X) → Matrix (d × d) (d × c) ℝ}
    (hZ_cone : Z_opt ∈ reluArchCone (q := d × c) (mhsaStackedKron X))
    (hZ_min : ∀ Z ∈ reluArchCone (q := d × c) (mhsaStackedKron X),
      mhsaReluConvexObj X Y L β Z_opt ≤ mhsaReluConvexObj X Y L β Z)
    {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    ∃ (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ),
      (∀ i : ι, ∑ k : Fin m, mhsaReluHead (X i) (W₁ k) (W₂ k) =
        ∑ j : hyperplanePatterns (mhsaStackedKron X),
          mhsaMaskedMap (X i) (fun tr ↦ j.1 (i, tr.1, tr.2)) (Z_opt j)) ∧
      mhsaReluPrimalObj X Y L β W₁ W₂ = mhsaReluConvexObj X Y L β Z_opt ∧
      (∀ (W₁' : Fin m → Matrix d d ℝ) (W₂' : Fin m → Matrix d c ℝ),
        mhsaReluPrimalObj X Y L β W₁ W₂ ≤ mhsaReluPrimalObj X Y L β W₁' W₂') :=
  exists_optimal_primal_of_optimal_reluConvex (Equiv.prodComm d d) (Equiv.refl (d × c))
    (mhsaStackedKron X) (Ψ := fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
    (headMap := fun i ↦ mhsaReluHead (X i)) (mhsaReluMap_vecMulVec_of_cone_nonneg X)
    Y L hβ hZ_cone hZ_min hm
/-- Explicit cone-constrained SVD primal head reconstruction for ReLU multi-head self-attention. -/
theorem mhsaRelu_cone_factorization (β : ℝ)
    (Z : hyperplanePatterns (mhsaStackedKron X) → Matrix (d × d) (d × c) ℝ)
    (r : hyperplanePatterns (mhsaStackedKron X) → ℕ)
    (σ : ∀ j, Fin (r j) → ℝ) (u : ∀ j, Fin (r j) → d × d → ℝ) (v : ∀ j, Fin (r j) → d × c → ℝ)
    (hσ : ∀ j x, 0 ≤ σ j x)
    (hKu : ∀ j x idx, 0 ≤ (constraintMatrix j.1 (mhsaStackedKron X) *ᵥ u j x) idx)
    (hu : ∀ j x, ‖WithLp.toLp 2 (u j x)‖ = 1) (hv : ∀ j x, ‖WithLp.toLp 2 (v j x)‖ = 1)
    (hZ_eq : ∀ j, Z j = ∑ x : Fin (r j), σ j x • Matrix.vecMulVec (u j x) (v j x))
    (hnorm_eq : ∀ j, constrainedNuclearNorm (constraintMatrix j.1 (mhsaStackedKron X)) (Z j) =
      ∑ x : Fin (r j), σ j x)
    {m : ℕ} (e : (Σ j : hyperplanePatterns (mhsaStackedKron X), Fin (r j)) ↪ Fin m) :
    ∃ (W₁ : Fin m → Matrix d d ℝ) (W₂ : Fin m → Matrix d c ℝ),
      (∀ j x, W₁ (e ⟨j, x⟩) =
        Real.sqrt (σ j x) • (matFlattenEquiv (Equiv.prodComm d d)).symm (u j x)) ∧
      (∀ j x, W₂ (e ⟨j, x⟩) =
        Real.sqrt (σ j x) • (matFlattenEquiv (Equiv.refl (d × c))).symm (v j x)) ∧
      mhsaReluPrimalObj X Y L β W₁ W₂ = mhsaReluConvexObj X Y L β Z :=
  primal_of_cone_factorization (Equiv.prodComm d d) (Equiv.refl (d × c)) (mhsaStackedKron X)
    (Ψ := fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
    (headMap := fun i ↦ mhsaReluHead (X i)) (mhsaReluMap_vecMulVec_of_cone_nonneg X)
    Y L β Z r σ u v hσ hKu hu hv hZ_eq hnorm_eq e
end ReluConvex
end ReluMHSA

/-! ### 6. Gated-ReLU Multi-Head Self-Attention (Appendix C.2.1) -/
section GatedMHSA
section GatedHeadsAndMaps
variable {ι s d c : Type*} [Fintype s] [Fintype d] (X : ι → Matrix s d ℝ) (gate : d × d → ℝ) (i : ι)
/-- Fixed-gate single-head self-attention map with gate direction `gate : d × d → ℝ`. -/
noncomputable def mhsaGatedHead (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) : Matrix s c ℝ :=
  mhsaMaskedHead (X i) (fun tr ↦ signPatternOf (mhsaStackedKron X) gate (i, tr.1, tr.2)) W₁ W₂
theorem mhsaGatedHead_def (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) : mhsaGatedHead X gate i W₁ W₂ =
    mhsaMaskedHead (X i) (fun tr ↦ signPatternOf (mhsaStackedKron X) gate (i, tr.1, tr.2)) W₁ W₂ :=
  rfl
variable [DecidableEq s]
/-- Fixed-gate convex linear operator induced by gate direction `gate : d × d → ℝ`. -/
noncomputable def mhsaGatedMap : Matrix (d × d) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ :=
  mhsaMaskedMap (X i) (fun tr ↦ signPatternOf (mhsaStackedKron X) gate (i, tr.1, tr.2))
theorem mhsaGatedMap_def : (mhsaGatedMap X gate i : Matrix (d × d) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ) =
    mhsaMaskedMap (X i) (fun tr ↦ signPatternOf (mhsaStackedKron X) gate (i, tr.1, tr.2)) := rfl
@[simp] theorem mhsaGatedMap_apply (Z : Matrix (d × d) (d × c) ℝ) :
    mhsaGatedMap X gate i Z = ∑ k : d, ∑ ℓ : d, mhsaMaskedGramBlock (X i)
      (diagMask fun tr ↦ signPatternOf (mhsaStackedKron X) gate (i, tr.1, tr.2)) k ℓ *
        X i * mhsaBlock Z k ℓ := rfl
/-- Rank-one factorization identity for fixed-gate self-attention heads. -/
theorem mhsaGatedMap_vecMulVec (W₁ : Matrix d d ℝ) (W₂ : Matrix d c ℝ) :
    mhsaGatedMap X gate i (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm d d) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) = mhsaGatedHead X gate i W₁ W₂ :=
  mhsaMaskedMap_vecMulVec (X i) _ W₁ W₂
end GatedHeadsAndMaps
section GatedTheorems
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [DecidableEq s] [Fintype d] [DecidableEq d]
  [Fintype c] [DecidableEq c]
  (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Unconditional nuclear-norm convex lower bound for Gated-ReLU multi-head self-attention. -/
theorem mhsaGated_convex_le_primal {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (gates : Fin m → (d × d) → ℝ) :
    gatedArchConvexVal (fun j i ↦ mhsaGatedMap X (gates j) i) Y L β ≤
      gatedArchPrimalVal (fun j i ↦ mhsaGatedHead X (gates j) i) Y L β :=
  gatedArchConvexVal_le_primalVal (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun j i W₁ W₂ ↦ mhsaGatedMap_vecMulVec X (gates j) i W₁ W₂) Y L hβ
/-- Exact zero-gap Fenchel duality between the Gated-ReLU MHSA nuclear-norm convex program and its
dual under convex sample losses and `0 ≤ β`. -/
theorem mhsaGated_convex_eq_dual (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (gates : Fin m → (d × d) → ℝ) :
    gatedArchConvexVal (fun j i ↦ mhsaGatedMap X (gates j) i) Y L β =
      gatedArchDualVal (fun j i ↦ mhsaGatedMap X (gates j) i) Y L β :=
  gatedArchConvexVal_eq_dualVal (fun j i ↦ mhsaGatedMap X (gates j) i) Y L hL hβ
/-- Unit-multiplicity Gated-ReLU MHSA primal-to-convex strong duality when `min(d², d c) ≤ 1`. -/
theorem mhsaGated_primal_eq_convex_of_card_le_one {β : ℝ} (hβ : 0 ≤ β)
    (hcard : min (Fintype.card d ^ 2) (Fintype.card d * Fintype.card c) ≤ 1)
    {m : ℕ} (gates : Fin m → (d × d) → ℝ) :
    gatedArchPrimalVal (fun j i ↦ mhsaGatedHead X (gates j) i) Y L β =
      gatedArchConvexVal (fun j i ↦ mhsaGatedMap X (gates j) i) Y L β :=
  gatedArchPrimalVal_eq_convexVal_of_card_le_one (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun j i W₁ W₂ ↦ mhsaGatedMap_vecMulVec X (gates j) i W₁ W₂) Y L hβ (card_prod_min_le hcard)
/-- Multiplicity Gated-ReLU MHSA strong duality when each gate has `r ≥ min(d², d c)` heads. -/
theorem mhsaGated_multiplicity_eq_convex {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ}
    (hr : min (Fintype.card d ^ 2) (Fintype.card d * Fintype.card c) ≤ r)
    (gates : Fin m → (d × d) → ℝ) :
    gatedMultiPrimalVal (fun j i ↦ mhsaGatedHead X (gates j) i) Y L β r =
      gatedArchConvexVal (fun j i ↦ mhsaGatedMap X (gates j) i) Y L β :=
  gatedMultiPrimalVal_eq_convexVal (Equiv.prodComm d d) (Equiv.refl (d × c))
    (fun j i W₁ W₂ ↦ mhsaGatedMap_vecMulVec X (gates j) i W₁ W₂) Y L hβ (card_prod_min_le hr)
end GatedTheorems
end GatedMHSA

end Papers.arxiv_2205_08078
