module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v1),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2205_08078.GatedReluDuality
/-!
# MLP-Mixer, PoolFormer, and FNet Convex Duality

Convex-duality programs, column-permutation equivalences, and primal weight-recovery theorems for
attention-free token-mixing architectures in *Unraveling Attention via Convex Duality: Analysis and
Interpretations of Vision Transformers* (`arXiv:2205.08078v1`, §4.1, Appendices A.5–A.6,
Appendices C.2.2 & C.3).

## Main declarations

- `theo_linear_mlpmixer`, `mixerLinear_duality_chain`, `mixerLinear_svd_recovery`,
  `mixerLinearUnpermConvexVal_eq_perm`: linear MLP-Mixer convex equivalence, column-permuted
  program equivalence, and compact-SVD weight recovery.
- `mixerStackedKron`, `mixer_hyperplanePatterns_card_le`, `theo_relu_mlpmixer`,
  `mixerRelu_duality_chain`, `mixerRelu_optimal_primal_recovery`, `mixerRelu_cone_factorization`:
  ReLU MLP-Mixer constrained-nuclear equivalence, column-permuted equivalence, and recovery.
- `mixerGated_convex_le_primal`, `mixerGated_convex_eq_dual`,
  `mixerGated_primal_eq_convex_of_card_le_one`, `mixerGated_multiplicity_eq_convex`: Gated-ReLU
  MLP-Mixer lower bound, dual equivalence, and multiplicity strong duality.
- `theo_permuteformer_linear`, `theo_permuteformer_relu`,
  `permuteformerGated_multiplicity_eq_convex`, `poolFormer_linear_primal_eq_convex`,
  `poolFormer_relu_primal_eq_convex`, `fnet_linear_primal_eq_convex`, `fnet_relu_primal_eq_convex`:
  generic `h(X_i)` token-mixing networks, PoolFormer, and FNet.

## Source correspondence

- `eq:mlp_mixer_primal`, `theo:linear_mlpmixer` (`eq:mlp_mixer_linear_convex`),
  `eq:mlp_mixer_linear_convex_permuted`, `theo:relu_mlpmixer` (`eq:mlp_mixer_relu_convex`),
  `eq:mlp_mixer_relu_convex_permuted` (`icml2022.tex:344–391`); Appendices A.5–A.6
  (`icml2022.tex:820–944`); Appendix C.2.2 (`eq:mlp_mixer_gated_relu_convex`,
  `icml2022.tex:1291–1359`); Appendix C.3 (`sec:extensions`, `eq:permuteformer_linear_convex`,
  `eq:permuteformer_relu_convex`, `eq:permuteformer_gated_relu_convex`, `icml2022.tex:1451–1590`).

## Formalization Notes

Repairs the hyperplane-count bound, the ReLU head-count threshold (`n * s * c ≤ m`), and Gated-ReLU
gate multiplicity (`I_{nd}` in `theo:relu_mlpmixer` is also corrected to `I_{ns d}`); see
`README.md#formalization-notes`.
-/
@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Kronecker Pointwise NNReal ENNReal InnerProductSpace

/-! ### 1. Right-Column Permutation Invariance and Reindexing Helpers -/
/-- Right-column permutation invariance of membership in the constrained nuclear cone. -/
theorem constrainedNuclearCone_submatrix_right {μ p q q' : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype q'] [DecidableEq q'] (K : Matrix μ p ℝ) (Z : Matrix p q ℝ)
    (e₂ : q' ≃ q) : Z.submatrix id e₂ ∈ constrainedNuclearCone K ↔ Z ∈ constrainedNuclearCone K :=
  mem_constrainedNuclearCone_submatrix_right K Z e₂
/-- Right-column permutation invariance of the arrangement-indexed constrained nuclear cone. -/
theorem reluArchCone_submatrix_right {μ p q q' : Type*} [Fintype μ] [DecidableEq μ] [Fintype p]
    [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q'] (A : Matrix μ p ℝ)
    (Z : hyperplanePatterns A → Matrix p q ℝ) (e₂ : q' ≃ q) :
    (fun j ↦ (Z j).submatrix id e₂) ∈ reluArchCone A ↔ Z ∈ reluArchCone A := by
  simp only [mem_reluArchCone_iff, constrainedNuclearCone_submatrix_right]
private lemma submatrix_prodComm_involution {α β γ : Type*} (M : Matrix α (β × γ) ℝ) :
    (M.submatrix id (Equiv.prodComm γ β)).submatrix id (Equiv.prodComm β γ) = M := by
  ext i ⟨b, g⟩; rfl
private lemma nuclearNorm_submatrix_id_right {α β β' : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype β'] [DecidableEq β'] (e : β' ≃ β) (M : Matrix α β ℝ) :
    (M.submatrix id e).nuclearNorm = M.nuclearNorm :=
  nuclearNorm_submatrix_equiv (Equiv.refl α) e M
private lemma min_card_mixer_unperm {s d c : Type*} [Fintype s] [Fintype d] [Fintype c] :
    min (Fintype.card (s × s)) (Fintype.card (c × d)) =
      min (Fintype.card s ^ 2) (Fintype.card d * Fintype.card c) := by
  rw [Fintype.card_prod, Fintype.card_prod, sq, mul_comm (Fintype.card c)]
private lemma vecMulVec_submatrix_prodComm {s d c : Type*} (W₁ : Matrix s s ℝ)
    (W₂ : Matrix d c ℝ) :
    (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.prodComm c d) W₂)).submatrix id (Equiv.prodComm d c) =
      Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
        (matFlattenEquiv (Equiv.refl (d × c)) W₂) := by ext ⟨t, r₀⟩ ⟨k, p⟩; rfl

/-! ### 2. Linear MLP-Mixer (`theo:linear_mlpmixer`, `icml2022.tex:352–366, 820–870`) -/
section Blocks
variable {s d c : Type*}
/-- Subblock `Z_tilde^{(t, k)} ∈ ℝ^{s × c}` of a column-permuted MLP-Mixer matrix. -/
def mixerPermBlock (Zt : Matrix (s × s) (d × c) ℝ) (t : s) (k : d) : Matrix s c ℝ :=
  Matrix.of fun r₀ c₀ ↦ Zt (t, r₀) (k, c₀)
theorem mixerPermBlock_def (Zt : Matrix (s × s) (d × c) ℝ) (t : s) (k : d) :
    mixerPermBlock Zt t k = Matrix.of fun r₀ c₀ ↦ Zt (t, r₀) (k, c₀) := rfl
@[simp, grind =] theorem mixerPermBlock_apply (Zt : Matrix (s × s) (d × c) ℝ) (t : s) (k : d)
    (r₀ : s) (c₀ : c) : mixerPermBlock Zt t k r₀ c₀ = Zt (t, r₀) (k, c₀) := rfl
/-- Output-class slice `Z^{(p)} ∈ ℝ^{s × (s × d)}` of an unpermuted MLP-Mixer matrix `Z`. -/
def mixerUnpermColBlock (Z : Matrix (s × s) (c × d) ℝ) (p : c) : Matrix s (s × d) ℝ :=
  Matrix.of fun r₀ tk ↦ Z (tk.1, r₀) (p, tk.2)
theorem mixerUnpermColBlock_def (Z : Matrix (s × s) (c × d) ℝ) (p : c) :
    mixerUnpermColBlock Z p = Matrix.of fun r₀ tk ↦ Z (tk.1, r₀) (p, tk.2) := rfl
@[simp, grind =] theorem mixerUnpermColBlock_apply (Z : Matrix (s × s) (c × d) ℝ) (p : c) (r₀ : s)
    (tk : s × d) : mixerUnpermColBlock Z p r₀ tk = Z (tk.1, r₀) (p, tk.2) := rfl
end Blocks
section Maps
variable {ι s d c : Type*} [Fintype s] [Fintype d]
section SampleMap
variable (X_i : Matrix s d ℝ)
/-- Column-permuted linear MLP-Mixer prediction map `∑ t, ∑ k, X_i[t, k] • Z_tilde^{(t, k)}`. -/
def mixerLinearPermMap : Matrix (s × s) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Zt := ∑ t : s, ∑ k : d, X_i t k • mixerPermBlock Zt t k
  map_add' A B := by
    ext r₀ c₀; simp [mixerPermBlock_apply, Matrix.sum_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r A := by
    ext r₀ c₀; simp only [mixerPermBlock_apply, Matrix.sum_apply, Matrix.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem mixerLinearPermMap_def (Zt : Matrix (s × s) (d × c) ℝ) :
    mixerLinearPermMap X_i Zt = ∑ t : s, ∑ k : d, X_i t k • mixerPermBlock Zt t k := rfl
@[simp, grind =] theorem mixerLinearPermMap_apply (Zt : Matrix (s × s) (d × c) ℝ) (r₀ : s)
    (p : c) : mixerLinearPermMap X_i Zt r₀ p = ∑ t : s, ∑ k : d, X_i t k * Zt (t, r₀) (k, p) := by
  simp [mixerLinearPermMap_def, Matrix.sum_apply]
/-- Unpermuted linear MLP-Mixer prediction stacking columns `Z^{(p)} vec(X_i)` across `p : c`. -/
def mixerLinearUnpermMap : Matrix (s × s) (c × d) ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Z := Matrix.of fun r₀ p ↦ (mixerUnpermColBlock Z p *ᵥ fun tk : s × d ↦ X_i tk.1 tk.2) r₀
  map_add' A B := by
    ext r₀ p
    simp [mixerUnpermColBlock_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    ext r₀ p; simp only [mixerUnpermColBlock_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
theorem mixerLinearUnpermMap_def (Z : Matrix (s × s) (c × d) ℝ) : mixerLinearUnpermMap X_i Z =
    Matrix.of fun r₀ p ↦ (mixerUnpermColBlock Z p *ᵥ fun tk : s × d ↦ X_i tk.1 tk.2) r₀ := rfl
@[simp, grind =] theorem mixerLinearUnpermMap_apply (Z : Matrix (s × s) (c × d) ℝ) (r₀ : s)
    (p : c) : mixerLinearUnpermMap X_i Z r₀ p = ∑ t : s, ∑ k : d, Z (t, r₀) (p, k) * X_i t k := by
  simp [mixerLinearUnpermMap_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
/-- Exact equality between unpermuted and column-permuted linear MLP-Mixer predictions. -/
theorem mixerLinearUnpermMap_eq_perm (Z : Matrix (s × s) (c × d) ℝ) : mixerLinearUnpermMap X_i Z =
    mixerLinearPermMap X_i (Z.submatrix id (Equiv.prodComm d c)) := by
  ext r₀ p; simp only [mixerLinearUnpermMap_apply, mixerLinearPermMap_apply,
    Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
end SampleMap
private lemma mixerLinearPermMap_vecMulVec (X : ι → Matrix s d ℝ) (i : ι) (W₁ : Matrix s s ℝ)
    (W₂ : Matrix d c ℝ) :
    mixerLinearPermMap (X i) (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) = (W₁ * X i) * W₂ := by
  ext r₀ c₀; simp only [mixerLinearPermMap_apply, Matrix.vecMulVec_apply, matFlattenEquiv_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.refl_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma mixerLinearUnpermMap_vecMulVec (X : ι → Matrix s d ℝ) (i : ι) (W₁ : Matrix s s ℝ)
    (W₂ : Matrix d c ℝ) :
    mixerLinearUnpermMap (X i) (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.prodComm c d) W₂)) = (W₁ * X i) * W₂ := by
  rw [mixerLinearUnpermMap_eq_perm, vecMulVec_submatrix_prodComm, mixerLinearPermMap_vecMulVec]
end Maps
section Programs
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [Fintype d] [Fintype c] [DecidableEq c]
  [DecidableEq d] (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
  (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Optimal-value equivalence between the unpermuted and column-permuted convex linear MLP-Mixer
programs via right column permutation `Equiv.prodComm d c`. -/
theorem mixerLinearUnpermConvexVal_eq_perm (β : ℝ) :
    linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y L β =
      linearArchConvexVal (mixerLinearPermMap ∘ X) Y L β := by
  have hobj (Z : Matrix (s × s) (c × d) ℝ) :
      linearArchConvexObj (mixerLinearUnpermMap ∘ X) Y L β Z =
        linearArchConvexObj (mixerLinearPermMap ∘ X) Y L β
          (Z.submatrix id (Equiv.prodComm d c)) := by
    rw [linearArchConvexObj_def, linearArchConvexObj_def, nuclearNorm_submatrix_id_right]
    simp_rw [Function.comp_apply, mixerLinearUnpermMap_eq_perm]
  rw [linearArchConvexVal_def, linearArchConvexVal_def]; refine le_antisymm
    (le_iInf fun Zt ↦ iInf_le_of_le (Zt.submatrix id (Equiv.prodComm c d))
      (by rw [hobj, submatrix_prodComm_involution]))
    (le_iInf fun Z ↦ iInf_le_of_le _ (by rw [← hobj]))
/-- **Linear MLP-Mixer Primal = Convex Equivalence** when `min(s², d c) ≤ m` and `0 ≤ β`. -/
theorem theo_linear_mlpmixer {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card s ^ 2) (Fintype.card d * Fintype.card c) ≤ m) :
    linearArchPrimalVal (fun i (W₁ : Matrix s s ℝ) (W₂ : Matrix d c ℝ) ↦ (W₁ * X i) * W₂)
          Y L β m = linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y L β ∧
      linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y L β =
        linearArchConvexVal (mixerLinearPermMap ∘ X) Y L β :=
  ⟨linearArchPrimalVal_eq_convexVal (Equiv.prodComm s s) (Equiv.prodComm c d)
      (mixerLinearUnpermMap_vecMulVec X) Y L hβ (min_card_mixer_unperm.trans_le hm),
    mixerLinearUnpermConvexVal_eq_perm X Y L β⟩
/-- **Linear MLP-Mixer 4-Way Fenchel Strong Duality Chain**. -/
theorem mixerLinear_duality_chain (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ}
    (hβ : 0 ≤ β) {m : ℕ} (hm : min (Fintype.card s ^ 2) (Fintype.card d * Fintype.card c) ≤ m) :
    primalWeightDecayVal (fun X_i (W₁ : Matrix s s ℝ) ↦ W₁ * X_i) X Y L β m =
        primalRescaledVal (fun X_i (W₁ : Matrix s s ℝ) ↦ W₁ * X_i) X Y L β m ∧
      primalRescaledVal (fun X_i (W₁ : Matrix s s ℝ) ↦ W₁ * X_i) X Y L β m =
        linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y L β ∧
      linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y L β =
        linearArchConvexVal (mixerLinearPermMap ∘ X) Y L β ∧
      linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y L β =
        fenchelDualVal (fun X_i (W₁ : Matrix s s ℝ) ↦ W₁ * X_i) X Y L β := by
  have hg : IsPosHomogeneous1 (fun (X_i : Matrix s d ℝ) (W₁ : Matrix s s ℝ) ↦ W₁ * X_i) :=
    isPosHomogeneous1_iff.mpr fun _ _ {_} _ ↦ Matrix.smul_mul _ _ _
  obtain ⟨h1, h2, h3⟩ := lem_duality_linear (Equiv.prodComm s s) (Equiv.prodComm c d) hg X
    (mixerLinearUnpermMap_vecMulVec X) Y L hL hβ (min_card_mixer_unperm.trans_le hm)
  exact ⟨h1, h2, mixerLinearUnpermConvexVal_eq_perm X Y L β, h3⟩
/-- **Linear MLP-Mixer SVD Primal Solution Recovery**. -/
theorem mixerLinear_svd_recovery (β : ℝ) (Z : Matrix (s × s) (c × d) ℝ) {m : ℕ}
    (hm : (Z.submatrix id (Equiv.prodComm d c)).rank ≤ m) :
    ∃ (W₁ : Fin m → Matrix s s ℝ) (W₂ : Fin m → Matrix d c ℝ),
      primalToConvexLinear (Equiv.prodComm s s) (Equiv.refl (d × c)) W₁ W₂ =
        Z.submatrix id (Equiv.prodComm d c) ∧
      (∀ i : ι, ∑ j : Fin m, (W₁ j * X i) * W₂ j = mixerLinearUnpermMap (X i) Z) ∧
      (1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) = Z.nuclearNorm ∧
      linearArchPrimalObj (fun i A B ↦ (A * X i) * B) Y L β W₁ W₂ =
        linearArchConvexObj (mixerLinearUnpermMap ∘ X) Y L β Z := by
  obtain ⟨W₁, W₂, hptc, hpred, hreg⟩ := exists_primal_of_convexLinear_of_rank_le
    (Equiv.prodComm s s) (Equiv.refl (d × c)) (mixerLinearPermMap_vecMulVec X)
    (Z.submatrix id (Equiv.prodComm d c)) hm
  have hnn := nuclearNorm_submatrix_id_right (Equiv.prodComm d c) Z
  have hpred' (i : ι) : ∑ j : Fin m, (W₁ j * X i) * W₂ j = mixerLinearUnpermMap (X i) Z := by
    rw [mixerLinearUnpermMap_eq_perm]; exact hpred i
  refine ⟨W₁, W₂, hptc, hpred', hreg.trans hnn, ?_⟩
  rw [linearArchPrimalObj_def, linearArchConvexObj_def]; simp_rw [Function.comp_apply, hpred']
  rw [show (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) =
    β * ((1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)) by ring,
    hreg, hnn]
end Programs

/-! ### 3. ReLU MLP-Mixer (`theo:relu_mlpmixer`, `icml2022.tex:367–390, 872–944`) -/
section Blocks
variable {ι s d c : Type*}
/-- Subblock `Z^{(p, k)} ∈ ℝ^{s × s}` extracted from an unpermuted MLP-Mixer variable `Z`. -/
def mixerUnpermSubBlock (Z : Matrix (s × s) (c × d) ℝ) (p : c) (k : d) : Matrix s s ℝ :=
  Matrix.of fun r₀ t ↦ Z (t, r₀) (p, k)
theorem mixerUnpermSubBlock_def (Z : Matrix (s × s) (c × d) ℝ) (p : c) (k : d) :
    mixerUnpermSubBlock Z p k = Matrix.of fun r₀ t ↦ Z (t, r₀) (p, k) := rfl
@[simp, grind =] theorem mixerUnpermSubBlock_apply (Z : Matrix (s × s) (c × d) ℝ) (p : c) (k : d)
    (r₀ t : s) : mixerUnpermSubBlock Z p k r₀ t = Z (t, r₀) (p, k) := rfl
variable [DecidableEq s] (X : ι → Matrix s d ℝ)
/-- Stacked Kronecker data matrix vertically concatenating `(X i)ᵀ ⊗ₖ I_s` across `i : ι`. -/
def mixerStackedKron : Matrix (ι × d × s) (s × s) ℝ :=
  Matrix.of fun idx tr ↦ ((X idx.1)ᵀ ⊗ₖ (1 : Matrix s s ℝ)) (idx.2.1, idx.2.2) (tr.1, tr.2)
theorem mixerStackedKron_def : mixerStackedKron X = Matrix.of fun idx tr ↦
    ((X idx.1)ᵀ ⊗ₖ (1 : Matrix s s ℝ)) (idx.2.1, idx.2.2) (tr.1, tr.2) := rfl
@[simp, grind =] theorem mixerStackedKron_apply (idx : ι × d × s) (tr : s × s) :
    mixerStackedKron X idx tr =
      ((X idx.1)ᵀ ⊗ₖ (1 : Matrix s s ℝ)) (idx.2.1, idx.2.2) (tr.1, tr.2) := rfl
end Blocks
section Maps
variable {ι s d c : Type*} [Fintype s] [DecidableEq s]
/-- Kronecker vectorization `(mixerStackedKron X *ᵥ vec(W₁)) (i, k, r₀) = (W₁ * X i) r₀ k`. -/
theorem mixerStackedKron_mulVec_matFlattenEquiv (X : ι → Matrix s d ℝ) (W₁ : Matrix s s ℝ)
    (i : ι) (k : d) (r₀ : s) :
    (mixerStackedKron X *ᵥ matFlattenEquiv (Equiv.prodComm s s) W₁) (i, k, r₀) =
      (W₁ * X i) r₀ k := by
  simp only [Matrix.mulVec, dotProduct, mixerStackedKron_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply, matFlattenEquiv_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ (Finset.sum_eq_single r₀
    (fun r' _ hr' ↦ by simp [hr'.symm]) (fun h ↦ absurd (Finset.mem_univ r₀) h)).trans ?_
  simp [mul_comm]
/-- **Sauer–Shelah Hyperplane Arrangement Bound for MLP-Mixer**. -/
theorem mixer_hyperplanePatterns_card_le [Fintype ι] [Fintype d] (X : ι → Matrix s d ℝ) :
    (hyperplanePatterns (mixerStackedKron X)).card ≤ ∑ k ∈ Finset.Iic (mixerStackedKron X).rank,
        (Fintype.card ι * Fintype.card d * Fintype.card s).choose k ∧
      (mixerStackedKron X).rank ≤
        min (Fintype.card ι * Fintype.card d * Fintype.card s) (Fintype.card s ^ 2) := by
  have hrow : Fintype.card (ι × d × s) = Fintype.card ι * Fintype.card d * Fintype.card s := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_assoc]
  have hcol : Fintype.card (s × s) = Fintype.card s ^ 2 := by rw [Fintype.card_prod, sq]
  exact ⟨hrow ▸ card_hyperplanePatterns_le_sum_choose (mixerStackedKron X),
    by simpa only [hrow, hcol] using matrix_rank_le_min_card (mixerStackedKron X)⟩
variable [Fintype d]
section SampleReluMap
variable (X_i : Matrix s d ℝ) (b_i : d × s → Bool)
/-- Column-permuted ReLU MLP-Mixer prediction map. -/
def mixerReluPermMap : Matrix (s × s) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Zt :=
    ∑ t : s, ∑ k : d, X_i t k • (diagMask (fun r₀ : s ↦ b_i (k, r₀)) * mixerPermBlock Zt t k)
  map_add' A B := by
    ext r₀ c₀; simp only [mixerPermBlock_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, diagMask_mul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' r A := by
    ext r₀ c₀; simp only [mixerPermBlock_apply, Matrix.sum_apply, Matrix.smul_apply,
      diagMask_mul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
theorem mixerReluPermMap_def (Zt : Matrix (s × s) (d × c) ℝ) : mixerReluPermMap X_i b_i Zt =
    ∑ t : s, ∑ k : d, X_i t k • (diagMask (fun r₀ ↦ b_i (k, r₀)) * mixerPermBlock Zt t k) := rfl
@[simp, grind =] theorem mixerReluPermMap_apply (Zt : Matrix (s × s) (d × c) ℝ) (r₀ : s)
    (c₀ : c) : mixerReluPermMap X_i b_i Zt r₀ c₀ =
      ∑ t : s, ∑ k : d, X_i t k * (if b_i (k, r₀) then Zt (t, r₀) (k, c₀) else 0) := by
  simp [mixerReluPermMap_def, Matrix.sum_apply, diagMask_mul_apply]
/-- Unpermuted ReLU MLP-Mixer prediction map. -/
def mixerReluUnpermMap : Matrix (s × s) (c × d) ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Z := Matrix.of fun r₀ p ↦ ∑ k : d,
    ((diagMask (fun r' : s ↦ b_i (k, r')) * mixerUnpermSubBlock Z p k) *ᵥ fun t : s ↦ X_i t k) r₀
  map_add' A B := by
    ext r₀ p; simp only [mixerUnpermSubBlock_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.mulVec, dotProduct, diagMask_mul_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' r A := by
    ext r₀ p; simp only [mixerUnpermSubBlock_apply, Matrix.of_apply, Matrix.smul_apply,
      RingHom.id_apply, Matrix.mulVec, dotProduct, diagMask_mul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
theorem mixerReluUnpermMap_def (Z : Matrix (s × s) (c × d) ℝ) : mixerReluUnpermMap X_i b_i Z =
    Matrix.of fun r₀ p ↦ ∑ k : d, ((diagMask (fun r' : s ↦ b_i (k, r')) *
      mixerUnpermSubBlock Z p k) *ᵥ fun t : s ↦ X_i t k) r₀ := rfl
@[simp, grind =] theorem mixerReluUnpermMap_apply (Z : Matrix (s × s) (c × d) ℝ) (r₀ : s)
    (p : c) : mixerReluUnpermMap X_i b_i Z r₀ p =
      ∑ k : d, ∑ t : s, (if b_i (k, r₀) then Z (t, r₀) (p, k) else 0) * X_i t k := by
  simp [mixerReluUnpermMap_def, Matrix.mulVec, dotProduct, diagMask_mul_apply]
/-- Exact equality between unpermuted and column-permuted ReLU MLP-Mixer predictions. -/
theorem mixerReluUnpermMap_eq_perm (Z : Matrix (s × s) (c × d) ℝ) : mixerReluUnpermMap X_i b_i Z =
    mixerReluPermMap X_i b_i (Z.submatrix id (Equiv.prodComm d c)) := by
  ext r₀ p; simp only [mixerReluUnpermMap_apply, mixerReluPermMap_apply, Matrix.submatrix_apply,
    id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma mixerReluPermMap_vecMulVec_mask (W₁ : Matrix s s ℝ) (W₂ : Matrix d c ℝ) :
    mixerReluPermMap X_i b_i (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) =
      (Matrix.of fun r₀ k ↦ if b_i (k, r₀) then (W₁ * X_i) r₀ k else 0) * W₂ := by
  ext r₀ c₀; conv_rhs => rw [Matrix.mul_apply]
  simp only [mixerReluPermMap_apply, Matrix.vecMulVec_apply, matFlattenEquiv_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.refl_apply, Matrix.of_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]; split_ifs
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp
end SampleReluMap
variable (X : ι → Matrix s d ℝ)
/-- Sample-indexed unpermuted ReLU MLP-Mixer operator family `Ψ`. -/
def mixerReluUnpermPsi (i : ι) (b : ι × d × s → Bool) :
    Matrix (s × s) (c × d) ℝ →ₗ[ℝ] Matrix s c ℝ :=
  mixerReluUnpermMap (X i) (fun kr ↦ b (i, kr.1, kr.2))
theorem mixerReluUnpermPsi_def (i : ι) (b : ι × d × s → Bool) :
    mixerReluUnpermPsi (c := c) X i b =
      mixerReluUnpermMap (X i) (fun kr ↦ b (i, kr.1, kr.2)) := rfl
@[simp, grind =] theorem mixerReluUnpermPsi_apply (i : ι) (b : ι × d × s → Bool)
    (Z : Matrix (s × s) (c × d) ℝ) :
    mixerReluUnpermPsi X i b Z = mixerReluUnpermMap (X i) (fun kr ↦ b (i, kr.1, kr.2)) Z := rfl
/-- Sample-indexed column-permuted ReLU MLP-Mixer operator family `Ψ_tilde`. -/
def mixerReluPermPsi (i : ι) (b : ι × d × s → Bool) :
    Matrix (s × s) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ :=
  mixerReluPermMap (X i) (fun kr ↦ b (i, kr.1, kr.2))
theorem mixerReluPermPsi_def (i : ι) (b : ι × d × s → Bool) :
    mixerReluPermPsi (c := c) X i b = mixerReluPermMap (X i) (fun kr ↦ b (i, kr.1, kr.2)) := rfl
@[simp, grind =] theorem mixerReluPermPsi_apply (i : ι) (b : ι × d × s → Bool)
    (Zt : Matrix (s × s) (d × c) ℝ) :
    mixerReluPermPsi X i b Zt = mixerReluPermMap (X i) (fun kr ↦ b (i, kr.1, kr.2)) Zt := rfl
section ConeLemmas
variable [Fintype ι] [DecidableEq ι] [DecidableEq d] (b : ι × d × s → Bool) (W₁ : Matrix s s ℝ)
  (W₂ : Matrix d c ℝ)
private lemma mixerReluPermPsi_vecMulVec_of_cone (hcone : ∀ idx : ι × d × s,
      0 ≤ (constraintMatrix b (mixerStackedKron X) *ᵥ
        matFlattenEquiv (Equiv.prodComm s s) W₁) idx) (i : ι) :
    mixerReluPermPsi X i b (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) = reluMatrix (W₁ * X i) * W₂ := by
  rw [mixerReluPermPsi_apply, mixerReluPermMap_vecMulVec_mask]; congr 1; ext r₀ k
  have hidx := congrFun (relu_mulVec_eq_diagMask_of_cone_nonneg hcone) (i, k, r₀)
  rw [reluVec_apply, diagMask_mulVec_apply, mixerStackedKron_mulVec_matFlattenEquiv] at hidx
  exact hidx.symm
private lemma mixerReluUnpermPsi_vecMulVec_of_cone (hcone : ∀ idx : ι × d × s,
      0 ≤ (constraintMatrix b (mixerStackedKron X) *ᵥ
        matFlattenEquiv (Equiv.prodComm s s) W₁) idx) (i : ι) :
    mixerReluUnpermPsi X i b (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.prodComm c d) W₂)) = reluMatrix (W₁ * X i) * W₂ := by
  rw [mixerReluUnpermPsi_apply, mixerReluUnpermMap_eq_perm, vecMulVec_submatrix_prodComm,
    ← mixerReluPermPsi_apply]; exact mixerReluPermPsi_vecMulVec_of_cone X b W₁ W₂ hcone i
end ConeLemmas
end Maps
section Programs
variable {ι s d c : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s] [Fintype d]
  [DecidableEq d] [Fintype c] [DecidableEq c] (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
  (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Optimal-value equivalence between the unpermuted and column-permuted convex ReLU MLP-Mixer
programs via right column permutation `Equiv.prodComm d c`. -/
theorem mixerReluUnpermConvexVal_eq_perm (β : ℝ) :
    reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β =
      reluArchConvexVal (mixerReluPermPsi X) (mixerStackedKron X) Y L β := by
  have hobj (Z : hyperplanePatterns (mixerStackedKron X) → Matrix (s × s) (c × d) ℝ) :
      reluArchConvexObj (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β Z =
        reluArchConvexObj (mixerReluPermPsi X) (mixerStackedKron X) Y L β
          (fun j ↦ (Z j).submatrix id (Equiv.prodComm d c)) := by
    rw [reluArchConvexObj_def, reluArchConvexObj_def]
    simp_rw [mixerReluUnpermPsi_apply, mixerReluPermPsi_apply, mixerReluUnpermMap_eq_perm,
      constrainedNuclearNorm_submatrix_right]
  rw [reluArchConvexVal_def, reluArchConvexVal_def]
  refine le_antisymm (le_iInf₂ fun Zt hZt ↦ ?_) (le_iInf₂ fun Z hZ ↦ ?_)
  · refine iInf₂_le_of_le _ ((reluArchCone_submatrix_right _ Zt (Equiv.prodComm c d)).mpr hZt) ?_
    rw [hobj]; simp only [submatrix_prodComm_involution, le_rfl]
  · refine iInf₂_le_of_le _ ((reluArchCone_submatrix_right _ Z (Equiv.prodComm d c)).mpr hZ) ?_
    rw [← hobj]
/-- **ReLU MLP-Mixer Primal = Convex Equivalence** when `card ι * card s * card c ≤ m`. -/
theorem theo_relu_mlpmixer {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) : linearArchPrimalVal
      (fun i (W₁ : Matrix s s ℝ) (W₂ : Matrix d c ℝ) ↦ reluMatrix (W₁ * X i) * W₂) Y L β m =
        reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β ∧
      reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β =
        reluArchConvexVal (mixerReluPermPsi X) (mixerStackedKron X) Y L β :=
  ⟨reluArchPrimalVal_eq_convexVal (Equiv.prodComm s s) (Equiv.prodComm c d) (mixerStackedKron X)
      (mixerReluUnpermPsi_vecMulVec_of_cone X) Y L hβ hm,
    mixerReluUnpermConvexVal_eq_perm X Y L β⟩
/-- **ReLU MLP-Mixer 4-Way Fenchel Strong Duality Chain**. -/
theorem mixerRelu_duality_chain (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    primalWeightDecayVal (fun X_i (W₁ : Matrix s s ℝ) ↦ reluMatrix (W₁ * X_i)) X Y L β m =
        primalRescaledVal (fun X_i (W₁ : Matrix s s ℝ) ↦ reluMatrix (W₁ * X_i)) X Y L β m ∧
      primalRescaledVal (fun X_i (W₁ : Matrix s s ℝ) ↦ reluMatrix (W₁ * X_i)) X Y L β m =
        reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β ∧
      reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β =
        reluArchConvexVal (mixerReluPermPsi X) (mixerStackedKron X) Y L β ∧
      reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β =
        fenchelDualVal (fun X_i (W₁ : Matrix s s ℝ) ↦ reluMatrix (W₁ * X_i)) X Y L β := by
  have hg : IsPosHomogeneous1
      (fun (X_i : Matrix s d ℝ) (W₁ : Matrix s s ℝ) ↦ reluMatrix (W₁ * X_i)) :=
    isPosHomogeneous1_iff.mpr fun _ _ {_} hα ↦ by rw [Matrix.smul_mul,
      reluMatrix_smul_of_nonneg hα.le]
  obtain ⟨h1, h2, h3⟩ := lem_duality_relu (Equiv.prodComm s s) (Equiv.prodComm c d)
    (mixerStackedKron X) hg X (mixerReluUnpermPsi_vecMulVec_of_cone X) Y L hL hβ hm
  exact ⟨h1, h2, mixerReluUnpermConvexVal_eq_perm X Y L β, h3⟩
/-- **ReLU MLP-Mixer Global Primal Minimizer Recovery**. -/
theorem mixerRelu_optimal_primal_recovery {β : ℝ} (hβ : 0 ≤ β)
    {Z_opt : hyperplanePatterns (mixerStackedKron X) → Matrix (s × s) (c × d) ℝ}
    (hZ_cone : Z_opt ∈ reluArchCone (q := c × d) (mixerStackedKron X))
    (hZ_min : ∀ Z ∈ reluArchCone (q := c × d) (mixerStackedKron X),
      reluArchConvexObj (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β Z_opt ≤
        reluArchConvexObj (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β Z)
    {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    ∃ (W₁ : Fin m → Matrix s s ℝ) (W₂ : Fin m → Matrix d c ℝ),
      (∀ i : ι, ∑ k : Fin m, reluMatrix (W₁ k * X i) * W₂ k =
        ∑ j : hyperplanePatterns (mixerStackedKron X), mixerReluUnpermPsi X i j.1 (Z_opt j)) ∧
      linearArchPrimalObj (fun i A B ↦ reluMatrix (A * X i) * B) Y L β W₁ W₂ =
        reluArchConvexObj (mixerReluUnpermPsi X) (mixerStackedKron X) Y L β Z_opt ∧
      (∀ (W₁' : Fin m → Matrix s s ℝ) (W₂' : Fin m → Matrix d c ℝ),
        linearArchPrimalObj (fun i A B ↦ reluMatrix (A * X i) * B) Y L β W₁ W₂ ≤
          linearArchPrimalObj (fun i A B ↦ reluMatrix (A * X i) * B) Y L β W₁' W₂') :=
  exists_optimal_primal_of_optimal_reluConvex (Equiv.prodComm s s) (Equiv.prodComm c d)
    (mixerStackedKron X) (mixerReluUnpermPsi_vecMulVec_of_cone X) Y L hβ hZ_cone hZ_min hm
/-- **ReLU MLP-Mixer Cone-Factorization Weight Reconstruction**. -/
theorem mixerRelu_cone_factorization (β : ℝ)
    (Zt : hyperplanePatterns (mixerStackedKron X) → Matrix (s × s) (d × c) ℝ)
    (r : hyperplanePatterns (mixerStackedKron X) → ℕ)
    (σ : ∀ j, Fin (r j) → ℝ) (u : ∀ j, Fin (r j) → s × s → ℝ) (v : ∀ j, Fin (r j) → d × c → ℝ)
    (hσ : ∀ j x, 0 ≤ σ j x)
    (hKu : ∀ j x idx, 0 ≤ (constraintMatrix j.1 (mixerStackedKron X) *ᵥ u j x) idx)
    (hu : ∀ j x, ‖WithLp.toLp 2 (u j x)‖ = 1) (hv : ∀ j x, ‖WithLp.toLp 2 (v j x)‖ = 1)
    (hZ_eq : ∀ j, Zt j = ∑ x : Fin (r j), σ j x • Matrix.vecMulVec (u j x) (v j x))
    (hnorm_eq : ∀ j, constrainedNuclearNorm (constraintMatrix j.1 (mixerStackedKron X))
      (Zt j) = ∑ x : Fin (r j), σ j x)
    {m : ℕ} (e : (Σ j : hyperplanePatterns (mixerStackedKron X), Fin (r j)) ↪ Fin m) :
    ∃ (W₁ : Fin m → Matrix s s ℝ) (W₂ : Fin m → Matrix d c ℝ), (∀ j x, W₁ (e ⟨j, x⟩) =
        Real.sqrt (σ j x) • (matFlattenEquiv (Equiv.prodComm s s)).symm (u j x)) ∧
      (∀ j x, W₂ (e ⟨j, x⟩) =
        Real.sqrt (σ j x) • (matFlattenEquiv (Equiv.refl (d × c))).symm (v j x)) ∧
      linearArchPrimalObj (fun i A B ↦ reluMatrix (A * X i) * B) Y L β W₁ W₂ =
        reluArchConvexObj (mixerReluPermPsi X) (mixerStackedKron X) Y L β Zt :=
  primal_of_cone_factorization (Equiv.prodComm s s) (Equiv.refl (d × c)) (mixerStackedKron X)
    (mixerReluPermPsi_vecMulVec_of_cone X) Y L β Zt r σ u v hσ hKu hu hv hZ_eq hnorm_eq e
end Programs

/-! ### 4. Gated-ReLU MLP-Mixer (Appendix C.2.2, `icml2022.tex:1291–1359`) -/
section Act
variable {ι s d : Type*} [Fintype s] [DecidableEq s] (X : ι → Matrix s d ℝ) (h : s × s → ℝ)
/-- Fixed-gate first-layer activation of a Gated-ReLU MLP-Mixer on sample `i` with gate `h`. -/
noncomputable def mixerGatedAct (i : ι) (A : Matrix s s ℝ) : Matrix s d ℝ := Matrix.of fun r₀ k ↦
  if signPatternOf (mixerStackedKron X) h (i, k, r₀) then (A * X i) r₀ k else 0
theorem mixerGatedAct_def (i : ι) (A : Matrix s s ℝ) :
    mixerGatedAct X h i A = Matrix.of fun r₀ k ↦
      if signPatternOf (mixerStackedKron X) h (i, k, r₀) then (A * X i) r₀ k else 0 := rfl
@[simp, grind =] theorem mixerGatedAct_apply (i : ι) (A : Matrix s s ℝ) (r₀ : s) (k : d) :
    mixerGatedAct X h i A r₀ k =
      if signPatternOf (mixerStackedKron X) h (i, k, r₀) then (A * X i) r₀ k else 0 := rfl
end Act
section Maps
variable {ι J s d c : Type*} [Fintype s] [DecidableEq s] [Fintype d] (X : ι → Matrix s d ℝ)
  (gates : J → s × s → ℝ)
/-- Unpermuted Gated-ReLU MLP-Mixer linear operator family for fixed gates `gates`. -/
noncomputable def mixerGatedUnpermPhi (j : J) (i : ι) :
    Matrix (s × s) (c × d) ℝ →ₗ[ℝ] Matrix s c ℝ :=
  mixerReluUnpermPsi X i (signPatternOf (mixerStackedKron X) (gates j))
theorem mixerGatedUnpermPhi_def (j : J) (i : ι) : mixerGatedUnpermPhi (c := c) X gates j i =
    mixerReluUnpermPsi X i (signPatternOf (mixerStackedKron X) (gates j)) := rfl
@[simp, grind =] theorem mixerGatedUnpermPhi_apply (j : J) (i : ι)
    (Z : Matrix (s × s) (c × d) ℝ) : mixerGatedUnpermPhi X gates j i Z =
      mixerReluUnpermPsi X i (signPatternOf (mixerStackedKron X) (gates j)) Z := rfl
/-- Column-permuted Gated-ReLU MLP-Mixer linear operator family for fixed gates `gates`. -/
noncomputable def mixerGatedPermPhi (j : J) (i : ι) :
    Matrix (s × s) (d × c) ℝ →ₗ[ℝ] Matrix s c ℝ :=
  mixerReluPermPsi X i (signPatternOf (mixerStackedKron X) (gates j))
theorem mixerGatedPermPhi_def (j : J) (i : ι) : mixerGatedPermPhi (c := c) X gates j i =
    mixerReluPermPsi X i (signPatternOf (mixerStackedKron X) (gates j)) := rfl
@[simp, grind =] theorem mixerGatedPermPhi_apply (j : J) (i : ι)
    (Zt : Matrix (s × s) (d × c) ℝ) : mixerGatedPermPhi X gates j i Zt =
      mixerReluPermPsi X i (signPatternOf (mixerStackedKron X) (gates j)) Zt := rfl
private lemma mixerGatedPermPhi_vecMulVec (j : J) (i : ι) (W₁ : Matrix s s ℝ)
    (W₂ : Matrix d c ℝ) :
    mixerGatedPermPhi X gates j i (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) W₁)
      (matFlattenEquiv (Equiv.refl (d × c)) W₂)) = mixerGatedAct X (gates j) i W₁ * W₂ := by
  rw [mixerGatedPermPhi_apply, mixerReluPermPsi_apply, mixerReluPermMap_vecMulVec_mask,
    mixerGatedAct_def]
private lemma mixerGatedUnpermPhi_vecMulVec (j : J) (i : ι) (A : Matrix s s ℝ)
    (B : Matrix d c ℝ) :
    mixerGatedUnpermPhi X gates j i (Matrix.vecMulVec (matFlattenEquiv (Equiv.prodComm s s) A)
      (matFlattenEquiv (Equiv.prodComm c d) B)) = mixerGatedAct X (gates j) i A * B := by
  rw [mixerGatedUnpermPhi_apply, mixerReluUnpermPsi_apply, mixerReluUnpermMap_eq_perm,
    vecMulVec_submatrix_prodComm, ← mixerReluPermPsi_apply, ← mixerGatedPermPhi_apply,
    mixerGatedPermPhi_vecMulVec]
end Maps
section Programs
variable {ι J s d c : Type*} [Fintype ι] [Fintype J] [Fintype s] [DecidableEq s] [Fintype d]
  [DecidableEq d] [Fintype c] [DecidableEq c] (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ)
  (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (gates : J → s × s → ℝ)
/-- Optimal-value equivalence between the unpermuted and column-permuted convex Gated-ReLU
MLP-Mixer programs via right column permutation `Equiv.prodComm d c`. -/
theorem mixerGatedUnpermConvexVal_eq_perm (β : ℝ) :
    gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β =
      gatedArchConvexVal (mixerGatedPermPhi X gates) Y L β := by
  have hobj (Z : J → Matrix (s × s) (c × d) ℝ) :
      gatedArchConvexObj (mixerGatedUnpermPhi X gates) Y L β Z =
        gatedArchConvexObj (mixerGatedPermPhi X gates) Y L β
          fun j ↦ (Z j).submatrix id (Equiv.prodComm d c) := by
    rw [gatedArchConvexObj_def, gatedArchConvexObj_def]
    simp_rw [mixerGatedUnpermPhi_apply, mixerGatedPermPhi_apply, mixerReluUnpermPsi_apply,
      mixerReluPermPsi_apply, mixerReluUnpermMap_eq_perm, nuclearNorm_submatrix_id_right]
  rw [gatedArchConvexVal_def, gatedArchConvexVal_def]; refine le_antisymm
    (le_iInf fun Zt ↦ iInf_le_of_le (fun j ↦ (Zt j).submatrix id (Equiv.prodComm c d)) ?_)
    (le_iInf fun Z ↦ iInf_le_of_le _ (by rw [← hobj]))
  rw [hobj]; simp only [submatrix_prodComm_involution, le_rfl]
/-- **Gated-ReLU MLP-Mixer Unconditional Convex Lower Bound**. -/
theorem mixerGated_convex_le_primal {β : ℝ} (hβ : 0 ≤ β) :
    gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β ≤
        gatedArchPrimalVal (fun j i W₁ W₂ ↦ mixerGatedAct X (gates j) i W₁ * W₂) Y L β ∧
      gatedArchConvexVal (mixerGatedPermPhi X gates) Y L β ≤
        gatedArchPrimalVal (fun j i W₁ W₂ ↦ mixerGatedAct X (gates j) i W₁ * W₂) Y L β :=
  ⟨gatedArchConvexVal_le_primalVal (Equiv.prodComm s s) (Equiv.prodComm c d)
      (mixerGatedUnpermPhi_vecMulVec X gates) Y L hβ,
    gatedArchConvexVal_le_primalVal (Equiv.prodComm s s) (Equiv.refl (d × c))
      (mixerGatedPermPhi_vecMulVec X gates) Y L hβ⟩
/-- **Gated-ReLU MLP-Mixer Convex = Fenchel Dual Equivalence**. -/
theorem mixerGated_convex_eq_dual (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ}
    (hβ : 0 ≤ β) : gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β =
        gatedArchDualVal (mixerGatedUnpermPhi X gates) Y L β ∧
      gatedArchConvexVal (mixerGatedPermPhi X gates) Y L β =
        gatedArchDualVal (mixerGatedPermPhi X gates) Y L β :=
  ⟨gatedArchConvexVal_eq_dualVal _ Y L hL hβ, gatedArchConvexVal_eq_dualVal _ Y L hL hβ⟩
/-- **Gated-ReLU MLP-Mixer Unit-Multiplicity Strong Duality** when `min(s², d c) ≤ 1`. -/
theorem mixerGated_primal_eq_convex_of_card_le_one {β : ℝ} (hβ : 0 ≤ β)
    (hcard : min (Fintype.card s ^ 2) (Fintype.card d * Fintype.card c) ≤ 1) :
    gatedArchPrimalVal (fun j i W₁ W₂ ↦ mixerGatedAct X (gates j) i W₁ * W₂) Y L β =
        gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β ∧
      gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β =
        gatedArchConvexVal (mixerGatedPermPhi X gates) Y L β :=
  ⟨gatedArchPrimalVal_eq_convexVal_of_card_le_one (Equiv.prodComm s s) (Equiv.prodComm c d)
      (mixerGatedUnpermPhi_vecMulVec X gates) Y L hβ (min_card_mixer_unperm.trans_le hcard),
    mixerGatedUnpermConvexVal_eq_perm X Y L gates β⟩
/-- **Gated-ReLU MLP-Mixer Multiplicity Strong Duality** when `min(s², d c) ≤ r`. -/
theorem mixerGated_multiplicity_eq_convex {β : ℝ} (hβ : 0 ≤ β) {r : ℕ}
    (hr : min (Fintype.card s ^ 2) (Fintype.card d * Fintype.card c) ≤ r) :
    gatedMultiPrimalVal (fun j i W₁ W₂ ↦ mixerGatedAct X (gates j) i W₁ * W₂) Y L β r =
        gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β ∧
      gatedArchConvexVal (mixerGatedUnpermPhi X gates) Y L β =
        gatedArchConvexVal (mixerGatedPermPhi X gates) Y L β :=
  ⟨gatedMultiPrimalVal_eq_convexVal (Equiv.prodComm s s) (Equiv.prodComm c d)
      (mixerGatedUnpermPhi_vecMulVec X gates) Y L hβ (min_card_mixer_unperm.trans_le hr),
    mixerGatedUnpermConvexVal_eq_perm X Y L gates β⟩
end Programs

/-! ### 5. PoolFormer, FNet, and Generic Token-Mixing Networks (`icml2022.tex:1451–1590`) -/
private def colUnitEquiv (α : Type*) : α ≃ α × Unit := (Equiv.prodPUnit α).symm
private def rowUnitEquiv (α : Type*) : α ≃ Unit × α := (Equiv.punitProd α).symm
private lemma iInf_vecPair_eq_unitMatPair {J d c : Type*} (F : (J → d → ℝ) → (J → c → ℝ) → ℝ) :
    (⨅ P : (J → d → ℝ) × (J → c → ℝ), (F P.1 P.2 : EReal)) =
      ⨅ P : (J → Matrix d Unit ℝ) × (J → Matrix Unit c ℝ),
        (F (fun j a ↦ P.1 j a ()) (fun j b ↦ P.2 j () b) : EReal) :=
  le_antisymm (le_iInf fun P ↦ iInf_le_of_le (fun j a ↦ P.1 j a (), fun j b ↦ P.2 j () b) le_rfl)
    (le_iInf fun P ↦ iInf_le_of_le (fun j ↦ Matrix.of fun a _ ↦ P.1 j a,
      fun j ↦ Matrix.of fun _ b ↦ P.2 j b) le_rfl)
private lemma sum_unitMatPair_frobNorm_sq {J d c : Type*} [Fintype J] [Fintype d] [Fintype c]
    (W₁ : J → Matrix d Unit ℝ) (W₂ : J → Matrix Unit c ℝ) :
    ∑ j : J, (‖WithLp.toLp 2 (fun a ↦ W₁ j a ())‖ ^ 2 +
      ‖WithLp.toLp 2 (fun b ↦ W₂ j () b)‖ ^ 2) =
      ∑ j : J, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [show (fun a ↦ W₁ j a ()) = matFlattenEquiv (colUnitEquiv d) (W₁ j) from rfl,
      show (fun b ↦ W₂ j () b) = matFlattenEquiv (rowUnitEquiv c) (W₂ j) from rfl,
      norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]
section Data
variable {ι s d : Type*} (h : Matrix s d ℝ → Matrix s d ℝ) (X : ι → Matrix s d ℝ)
/-- Vertically stacked token-feature matrix `Matrix.of fun (i, r₀) a ↦ h (X i) r₀ a`. -/
def permuteformerStackedData : Matrix (ι × s) d ℝ := Matrix.of fun ir a ↦ h (X ir.1) ir.2 a
theorem permuteformerStackedData_def :
    permuteformerStackedData h X = Matrix.of fun ir a ↦ h (X ir.1) ir.2 a := rfl
@[simp, grind =] theorem permuteformerStackedData_apply (ir : ι × s) (a : d) :
    permuteformerStackedData h X ir a = h (X ir.1) ir.2 a := rfl
theorem gatedMask_eq_diagMask_permuteformerStackedData [DecidableEq s] [Fintype d] (u : d → ℝ)
    (i : ι) : gatedMask (h (X i)) u =
      diagMask (fun r₀ : s ↦ signPatternOf (permuteformerStackedData h X) u (i, r₀)) := by
  rw [gatedMask_def]; congr 1
end Data
section LinHelper
variable {s d c : Type*} [Fintype d] (M : Matrix s d ℝ)
private lemma mul_vecMulVec_eq_vecMulVec_mulVec (u : d → ℝ) (v : c → ℝ) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext r₀ c₀; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]
/-- Left matrix-multiplication linear map `Z ↦ M * Z` for token-feature matrix `M`. -/
def permuteformerLin : Matrix d c ℝ →ₗ[ℝ] Matrix s c ℝ where
  toFun Z := M * Z; map_add' := Matrix.mul_add M; map_smul' _ _ := by simp [Matrix.mul_smul]
theorem permuteformerLin_def (Z : Matrix d c ℝ) : permuteformerLin M Z = M * Z := rfl
@[simp, grind =] theorem permuteformerLin_apply (Z : Matrix d c ℝ) (r₀ : s) (c₀ : c) :
    permuteformerLin M Z r₀ c₀ = (M * Z) r₀ c₀ := rfl
end LinHelper
section GenericPrograms
variable {ι s d c : Type*} [Fintype ι] [Fintype d] [Fintype c] (h : Matrix s d ℝ → Matrix s d ℝ)
  (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Primal weight-decay objective of a token-mixing network with activation `σ` and map `h`. -/
noncomputable def permuteformerPrimalObj (σ : (s → ℝ) → (s → ℝ)) (β : ℝ) {m : ℕ}
    (w₁ : Fin m → d → ℝ) (w₂ : Fin m → c → ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : Fin m, Matrix.vecMulVec (σ (h (X i) *ᵥ w₁ j)) (w₂ j)) (Y i) +
    (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2)
theorem permuteformerPrimalObj_def (σ : (s → ℝ) → (s → ℝ)) (β : ℝ) {m : ℕ} (w₁ : Fin m → d → ℝ)
    (w₂ : Fin m → c → ℝ) : permuteformerPrimalObj h X Y L σ β w₁ w₂ =
      ∑ i : ι, L (∑ j : Fin m, Matrix.vecMulVec (σ (h (X i) *ᵥ w₁ j)) (w₂ j)) (Y i) +
        (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) := rfl
private lemma permuteformerPrimal_iInf_eq (σ : (s → ℝ) → (s → ℝ)) (β : ℝ) (m : ℕ) :
    (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj h X Y L σ β P.1 P.2 : EReal)) =
      linearArchPrimalVal (fun i (W₁ : Matrix d Unit ℝ) (W₂ : Matrix Unit c ℝ) ↦
        Matrix.vecMulVec (σ (h (X i) *ᵥ fun a ↦ W₁ a ())) (fun b ↦ W₂ () b)) Y L β m := by
  rw [iInf_vecPair_eq_unitMatPair]; refine iInf_congr fun P ↦ ?_
  rw [permuteformerPrimalObj_def, linearArchPrimalObj_def, sum_unitMatPair_frobNorm_sq]
/-- **Linear Token-Mixing Network Primal = Convex Equivalence**. -/
theorem theo_permuteformer_linear [DecidableEq c] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card d) (Fintype.card c) ≤ m) :
    (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj h X Y L id β P.1 P.2 : EReal)) =
      ⨅ Z : Matrix d c ℝ, ((∑ i : ι, L (h (X i) * Z) (Y i) + β * Z.nuclearNorm : ℝ) : EReal) := by
  have hΦ (i : ι) (W₁ : Matrix d Unit ℝ) (W₂ : Matrix Unit c ℝ) :
      permuteformerLin (h (X i)) (Matrix.vecMulVec (matFlattenEquiv (colUnitEquiv d) W₁)
        (matFlattenEquiv (rowUnitEquiv c) W₂)) =
        Matrix.vecMulVec (h (X i) *ᵥ fun a ↦ W₁ a ()) (fun b ↦ W₂ () b) :=
    mul_vecMulVec_eq_vecMulVec_mulVec (h (X i)) _ _
  exact (permuteformerPrimal_iInf_eq h X Y L id β m).trans
    (linearArchPrimalVal_eq_convexVal (colUnitEquiv d) (rowUnitEquiv c) hΦ Y L hβ hm)
/-- **ReLU Token-Mixing Network Primal = Convex Equivalence**. -/
theorem theo_permuteformer_relu [DecidableEq ι] [Fintype s] [DecidableEq s] [DecidableEq c]
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj h X Y L reluVec β P.1 P.2 : EReal)) =
      reluArchConvexVal
        (fun i b ↦ permuteformerLin (diagMask (fun r₀ : s ↦ b (i, r₀)) * h (X i)))
        (permuteformerStackedData h X) Y L β := by
  refine (permuteformerPrimal_iInf_eq h X Y L reluVec β m).trans
    (reluArchPrimalVal_eq_convexVal (colUnitEquiv d) (rowUnitEquiv c)
      (permuteformerStackedData h X) (fun b W₁ W₂ hcone i ↦ ?_) Y L hβ hm)
  refine (vecMulVec_reluVec_mulVec_eq_of_cone_nonneg _ fun r₀ ↦ ?_).symm
  have hir := hcone (i, r₀); rw [constraintMatrix_mulVec_apply] at hir ⊢
  simpa [Matrix.mulVec, dotProduct] using hir
end GenericPrograms
section GatedPermuteFormer
variable {ι J s d c : Type*} [Fintype s] [DecidableEq s] [Fintype d]
  (h : Matrix s d ℝ → Matrix s d ℝ) (X : ι → Matrix s d ℝ) (gates : J → d → ℝ)
private lemma permuteformerLin_gated_vecMulVec (j : J) (i : ι) (W₁ : Matrix d Unit ℝ)
    (W₂ : Matrix Unit c ℝ) :
    permuteformerLin (gatedMask (h (X i)) (gates j) * h (X i))
        (Matrix.vecMulVec (matFlattenEquiv (colUnitEquiv d) W₁)
          (matFlattenEquiv (rowUnitEquiv c) W₂)) =
      Matrix.vecMulVec (gatedMask (h (X i)) (gates j) *ᵥ (h (X i) *ᵥ fun a ↦ W₁ a ()))
        (fun b ↦ W₂ () b) := by
  rw [permuteformerLin_def, Matrix.mul_assoc, mul_vecMulVec_eq_vecMulVec_mulVec,
    mul_vecMulVec_eq_vecMulVec_mulVec]; rfl
variable [Fintype ι] [Fintype J] [Fintype c] (Y : ι → Matrix s c ℝ)
  (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- Primal weight-decay objective of a unit-multiplicity Gated-ReLU token-mixing network. -/
noncomputable def permuteformerGatedPrimalObj (β : ℝ) (w₁ : J → d → ℝ) (w₂ : J → c → ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : J, Matrix.vecMulVec (gatedMask (h (X i)) (gates j) *ᵥ (h (X i) *ᵥ w₁ j))
      (w₂ j)) (Y i) + (β / 2) * ∑ j : J, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2)
theorem permuteformerGatedPrimalObj_def (β : ℝ) (w₁ : J → d → ℝ) (w₂ : J → c → ℝ) :
    permuteformerGatedPrimalObj h X gates Y L β w₁ w₂ =
      ∑ i : ι, L (∑ j : J, Matrix.vecMulVec (gatedMask (h (X i)) (gates j) *ᵥ (h (X i) *ᵥ w₁ j))
        (w₂ j)) (Y i) +
      (β / 2) * ∑ j : J, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) := rfl
private lemma permuteformerGatedPrimal_iInf_eq (β : ℝ) :
    (⨅ P : (J → d → ℝ) × (J → c → ℝ),
      (permuteformerGatedPrimalObj h X gates Y L β P.1 P.2 : EReal)) =
      gatedArchPrimalVal (fun j i (W₁ : Matrix d Unit ℝ) (W₂ : Matrix Unit c ℝ) ↦
        Matrix.vecMulVec (gatedMask (h (X i)) (gates j) *ᵥ (h (X i) *ᵥ fun a ↦ W₁ a ()))
          (fun b ↦ W₂ () b)) Y L β := by
  rw [iInf_vecPair_eq_unitMatPair]; refine iInf_congr fun P ↦ ?_
  rw [permuteformerGatedPrimalObj_def, gatedArchPrimalObj_def, sum_unitMatPair_frobNorm_sq]
/-- **Gated-ReLU Token-Mixing Network Unconditional Convex Lower Bound**. -/
theorem permuteformerGated_convex_le_primal [DecidableEq c] {β : ℝ} (hβ : 0 ≤ β) :
    gatedArchConvexVal (fun j i ↦ permuteformerLin (gatedMask (h (X i)) (gates j) * h (X i)))
        Y L β ≤ ⨅ P : (J → d → ℝ) × (J → c → ℝ),
          (permuteformerGatedPrimalObj h X gates Y L β P.1 P.2 : EReal) :=
  (permuteformerGatedPrimal_iInf_eq h X gates Y L β).symm ▸ gatedArchConvexVal_le_primalVal
    (colUnitEquiv d) (rowUnitEquiv c) (permuteformerLin_gated_vecMulVec h X gates) Y L hβ
/-- **Gated-ReLU Token-Mixing Network Unit-Multiplicity Strong Duality** when `min(d, c) ≤ 1`. -/
theorem permuteformerGated_primal_eq_convex_of_card_le_one [DecidableEq c] {β : ℝ} (hβ : 0 ≤ β)
    (hcard : min (Fintype.card d) (Fintype.card c) ≤ 1) :
    (⨅ P : (J → d → ℝ) × (J → c → ℝ),
      (permuteformerGatedPrimalObj h X gates Y L β P.1 P.2 : EReal)) =
      gatedArchConvexVal (fun j i ↦ permuteformerLin (gatedMask (h (X i)) (gates j) * h (X i)))
        Y L β :=
  (permuteformerGatedPrimal_iInf_eq h X gates Y L β).trans <|
    gatedArchPrimalVal_eq_convexVal_of_card_le_one (colUnitEquiv d) (rowUnitEquiv c)
      (permuteformerLin_gated_vecMulVec h X gates) Y L hβ hcard
/-- **Gated-ReLU Token-Mixing Network Multiplicity Strong Duality** when `min(d, c) ≤ r`. -/
theorem permuteformerGated_multiplicity_eq_convex [DecidableEq c] {β : ℝ} (hβ : 0 ≤ β) {r : ℕ}
    (hr : min (Fintype.card d) (Fintype.card c) ≤ r) :
    (⨅ P : (J → Fin r → d → ℝ) × (J → Fin r → c → ℝ),
      ((∑ i : ι, L (∑ g : J, ∑ k : Fin r, Matrix.vecMulVec
          (gatedMask (h (X i)) (gates g) *ᵥ (h (X i) *ᵥ P.1 g k)) (P.2 g k)) (Y i) +
        (β / 2) * ∑ g : J, ∑ k : Fin r,
          (‖WithLp.toLp 2 (P.1 g k)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 g k)‖ ^ 2) : ℝ) : EReal)) =
      gatedArchConvexVal (fun j i ↦ permuteformerLin (gatedMask (h (X i)) (gates j) * h (X i)))
        Y L β := by
  rw [← gatedMultiPrimalVal_eq_convexVal (colUnitEquiv d) (rowUnitEquiv c)
    (permuteformerLin_gated_vecMulVec h X gates) Y L hβ hr, gatedMultiPrimalVal_def]
  refine le_antisymm
    (le_iInf fun P ↦ iInf_le_of_le (fun g k a ↦ P.1 g k a (), fun g k b ↦ P.2 g k () b) ?_)
    (le_iInf fun P ↦ iInf_le_of_le (fun g k ↦ Matrix.of fun a _ ↦ P.1 g k a,
      fun g k ↦ Matrix.of fun _ b ↦ P.2 g k b) ?_) <;>
  · rw [EReal.coe_le_coe_iff, gatedMultiPrimalObj_def]
    simp_rw [← sum_unitMatPair_frobNorm_sq]; exact le_rfl
end GatedPermuteFormer
section Transforms
variable {s d : Type*} [Fintype s]
/-- PoolFormer deterministic local pooling transform `P * X_i`. -/
def poolFormerTransform (P : Matrix s s ℝ) (X_i : Matrix s d ℝ) : Matrix s d ℝ := P * X_i
theorem poolFormerTransform_def (P : Matrix s s ℝ) (X_i : Matrix s d ℝ) :
    poolFormerTransform P X_i = P * X_i := rfl
@[simp, grind =] theorem poolFormerTransform_apply (P : Matrix s s ℝ) (X_i : Matrix s d ℝ)
    (r₀ : s) (k : d) : poolFormerTransform P X_i r₀ k = (P * X_i) r₀ k := rfl
variable [Fintype d] (F_s : Matrix s s ℝ) (F_d : Matrix d d ℝ)
/-- FNet deterministic two-dimensional Fourier transform `F_s * X_i * F_dᵀ`. -/
def fnetTransform (X_i : Matrix s d ℝ) : Matrix s d ℝ := F_s * X_i * F_dᵀ
theorem fnetTransform_def (X_i : Matrix s d ℝ) :
    fnetTransform F_s F_d X_i = F_s * X_i * F_dᵀ := rfl
@[simp, grind =] theorem fnetTransform_apply (X_i : Matrix s d ℝ) (r₀ : s) (k : d) :
    fnetTransform F_s F_d X_i r₀ k = (F_s * X_i * F_dᵀ) r₀ k := rfl
end Transforms
section Instantiations
variable {ι s d c : Type*} [Fintype ι] [Fintype s] [Fintype d] [Fintype c] [DecidableEq c]
  (X : ι → Matrix s d ℝ) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
/-- **PoolFormer Linear Primal = Convex Equivalence**. -/
theorem poolFormer_linear_primal_eq_convex (P : Matrix s s ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card d) (Fintype.card c) ≤ m) :
    (⨅ W : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj (poolFormerTransform P) X Y L id β W.1 W.2 : EReal)) =
      ⨅ Z : Matrix d c ℝ, ((∑ i : ι, L (P * X i * Z) (Y i) + β * Z.nuclearNorm : ℝ) : EReal) :=
  theo_permuteformer_linear (poolFormerTransform P) X Y L hβ hm
/-- **PoolFormer ReLU Primal = Convex Equivalence**. -/
theorem poolFormer_relu_primal_eq_convex [DecidableEq ι] [DecidableEq s] (P : Matrix s s ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    (⨅ W : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj (poolFormerTransform P) X Y L reluVec β W.1 W.2 : EReal)) =
      reluArchConvexVal
        (fun i b ↦ permuteformerLin (diagMask (fun r₀ : s ↦ b (i, r₀)) * (P * X i)))
        (permuteformerStackedData (poolFormerTransform P) X) Y L β :=
  theo_permuteformer_relu (poolFormerTransform P) X Y L hβ hm
/-- **FNet Linear Primal = Convex Equivalence**. -/
theorem fnet_linear_primal_eq_convex (F_s : Matrix s s ℝ) (F_d : Matrix d d ℝ) {β : ℝ}
    (hβ : 0 ≤ β) {m : ℕ} (hm : min (Fintype.card d) (Fintype.card c) ≤ m) :
    (⨅ W : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj (fnetTransform F_s F_d) X Y L id β W.1 W.2 : EReal)) =
      ⨅ Z : Matrix d c ℝ,
        ((∑ i : ι, L (F_s * X i * F_dᵀ * Z) (Y i) + β * Z.nuclearNorm : ℝ) : EReal) :=
  theo_permuteformer_linear (fnetTransform F_s F_d) X Y L hβ hm
/-- **FNet ReLU Primal = Convex Equivalence**. -/
theorem fnet_relu_primal_eq_convex [DecidableEq ι] [DecidableEq s] (F_s : Matrix s s ℝ)
    (F_d : Matrix d d ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    (⨅ W : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (permuteformerPrimalObj (fnetTransform F_s F_d) X Y L reluVec β W.1 W.2 : EReal)) =
      reluArchConvexVal
        (fun i b ↦ permuteformerLin (diagMask (fun r₀ : s ↦ b (i, r₀)) * (F_s * X i * F_dᵀ)))
        (permuteformerStackedData (fnetTransform F_s F_d) X) Y L β :=
  theo_permuteformer_relu (fnetTransform F_s F_d) X Y L hβ hm
end Instantiations
end Papers.arxiv_2205_08078
