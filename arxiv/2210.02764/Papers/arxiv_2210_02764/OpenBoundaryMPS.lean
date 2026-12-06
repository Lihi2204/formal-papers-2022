module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02764.MatrixProductState
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix Product State Contraction and Open-Boundary Parameterization

Foundational Matrix Product State (MPS) tensor-network contraction and open-boundary
parameterization constructions for Section 4.1 of Dong, Le, Zhang,
Tao, Wang, Han, and Guo, *Generalization to the Natural Gradient Descent* (`arXiv:2210.02764`):

1. **General MPS Contraction & Transfer Matrices** (Section 4.1, Eq. (17)):
   `mpsContractLeft`, `mpsAmplitude`, bond splitting (`mpsAmplitude_split`,
   `mpsAmplitude_replaceTwoSites_split`), and double-layer transfer-matrix contraction
   (`mpsTransferMatrix`, `mpsLeftEnvTransfer`, `mpsRightEnvTransfer`,
   `stateNormSq_mpsAmplitude`, `unnormReducedDensityMatrix_mpsAmplitude`,
   `reducedDensityMatrix_mpsAmplitude`).
2. **True Open-Boundary MPS Parameterization** (Eq. (19), Fig. 4(a)–(b)):
   `openBoundaryMpsParamDim` (`4 * D + (L - 2) * (2 * D ^ 2)` via `openBoundaryMpsParamDim_eq`),
   `openBoundaryLeftTensor`, `openBoundaryBulkTensor`, `openBoundaryRightTensor`,
   `paramOfOpenBoundaryMps`, `openBoundaryMpsPrefix`, `openBoundaryMpsAmplitude`,
   `openBoundaryMpsStateParam`, smoothness `contDiff_openBoundaryMpsStateParam`, and
   transfer-matrix contraction bridges (`openBoundaryMpsAmplitude_eq_mpsAmplitude`,
   `stateNormSq_openBoundaryMpsAmplitude`, `reducedDensityMatrix_openBoundaryMpsAmplitude`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open scoped ContDiff Matrix


private lemma sum_swap_univ {α β : Type*} [Fintype β] (s : Finset α) (f : α → β → ℝ) :
    (∑ x ∈ s, ∑ y : β, f x y) = ∑ y : β, ∑ x ∈ s, f x y := Finset.sum_comm

private lemma sum_swap_univ_left {α β : Type*} [Fintype α] (t : Finset β) (f : α → β → ℝ) :
    (∑ x : α, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x : α, f x y := Finset.sum_comm

private lemma sum_prod_four_comm {γ : Type*} [Fintype γ] (f : γ → γ → γ → γ → ℝ) :
    (∑ a : γ, ∑ b : γ, ∑ a' : γ, ∑ b' : γ, f a b a' b') =
      ∑ a : γ, ∑ a' : γ, ∑ b : γ, ∑ b' : γ, f a b a' b' :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_factor_four {α β γ : Type*} [Fintype γ] (s : Finset α) (t : Finset β)
    (f : α → γ → γ → ℝ) (g : γ → γ → ℝ) (h : γ → γ → ℝ) (k : β → γ → γ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ a : γ, ∑ a' : γ, ∑ b : γ, ∑ b' : γ,
      f x a a' * g a b * h a' b' * k y b b') =
    ∑ a : γ, ∑ a' : γ, ∑ b : γ, ∑ b' : γ,
      (∑ x ∈ s, f x a a') * g a b * h a' b' * (∑ y ∈ t, k y b b') := by
  symm; simp_rw [Finset.sum_mul, Finset.mul_sum, sum_swap_univ_left (α := γ) s]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [sum_swap_univ_left (α := γ) t]


/-! ### 1. Matrix Product State Parameterization and Diagram Contraction -/

section MatrixProductState

/-- Left-to-right open-boundary MPS contraction $v_L A^{[0]}_{s_0} \cdots A^{[L-1]}_{s_{L-1}}$.
-/
@[nolint defsWithUnderscore]
def mpsContractLeft (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL : Fin D → ℝ) (s : SpinConfig L) : Fin D → ℝ :=
  Fin.foldl L (fun acc k ↦ acc ᵥ* A k (s k)) vL

/-- Definitional unfolding of `mpsContractLeft`. -/
theorem mpsContractLeft_def (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL : Fin D → ℝ) (s : SpinConfig L) :
    mpsContractLeft L D A vL s = Fin.foldl L (fun acc k ↦ acc ᵥ* A k (s k)) vL := by
  rw [mpsContractLeft]

/-- Partial left-to-right MPS contraction over the first `k` sites `0, ..., k - 1`. -/
@[nolint defsWithUnderscore]
def mpsContractPrefix (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL : Fin D → ℝ) (s : SpinConfig L) : ℕ → Fin D → ℝ
  | 0 => vL
  | k + 1 => if hk : k < L then mpsContractPrefix L D A vL s k ᵥ* A ⟨k, hk⟩ (s ⟨k, hk⟩)
      else mpsContractPrefix L D A vL s k

/-- Partial right-to-left MPS contraction over the last `m` sites `L - m, ..., L - 1`. -/
@[nolint defsWithUnderscore]
def mpsRightSuffix (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vR : Fin D → ℝ) (s : SpinConfig L) : ℕ → Fin D → ℝ
  | 0 => vR
  | m + 1 => if hm : m < L then
        A ⟨L - (m + 1), by omega⟩ (s ⟨L - (m + 1), by omega⟩) *ᵥ mpsRightSuffix L D A vR s m
      else vR

private lemma mpsContractPrefix_eq_foldl (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL : Fin D → ℝ) (s : SpinConfig L)
    (k : ℕ) (hk : k ≤ L) :
    mpsContractPrefix L D A vL s k =
      Fin.foldl k (fun acc (j : Fin k) ↦ acc ᵥ* A ⟨j.1, by omega⟩ (s ⟨j.1, by omega⟩)) vL := by
  induction k with
  | zero => simp [mpsContractPrefix]
  | succ k ih =>
      have hk_lt : k < L := by omega
      rw [mpsContractPrefix, dite_eq_left hk_lt, ih (by omega), Fin.foldl_succ_last]; rfl

/-- `mpsContractLeft` coincides with `mpsContractPrefix` evaluated at `L`. -/
theorem mpsContractLeft_eq_mpsContractPrefix (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL : Fin D → ℝ) (s : SpinConfig L) :
    mpsContractLeft L D A vL s = mpsContractPrefix L D A vL s L := by
  rw [mpsContractLeft_def, mpsContractPrefix_eq_foldl L D A vL s L le_rfl]

private lemma mpsContractPrefix_congr (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL : Fin D → ℝ)
    {s₁ s₂ : SpinConfig L} (k : ℕ) (hs : ∀ j : Fin L, j.1 < k → s₁ j = s₂ j) :
    mpsContractPrefix L D A vL s₁ k = mpsContractPrefix L D A vL s₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [mpsContractPrefix]; split_ifs with hk
      · rw [ih fun j hj ↦ hs j (Nat.lt_succ_of_lt hj), hs ⟨k, hk⟩ (Nat.lt_succ_self k)]
      · exact ih fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)

private lemma mpsRightSuffix_congr (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vR : Fin D → ℝ)
    {s₁ s₂ : SpinConfig L} (m : ℕ) (hs : ∀ j : Fin L, L - m ≤ j.1 → s₁ j = s₂ j) :
    mpsRightSuffix L D A vR s₁ m = mpsRightSuffix L D A vR s₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [mpsRightSuffix]; split_ifs with hm
      · rw [ih fun j hj ↦ hs j (by omega),
          hs ⟨L - (m + 1), by omega⟩ (by dsimp only; omega)]
      · rfl

private lemma mpsContractPrefix_dot_mpsRightSuffix (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL vR : Fin D → ℝ) (s : SpinConfig L)
    (k : ℕ) (hk : k ≤ L) :
    mpsContractPrefix L D A vL s L ⬝ᵥ vR =
      mpsContractPrefix L D A vL s k ⬝ᵥ mpsRightSuffix L D A vR s (L - k) := by
  suffices h : ∀ m k : ℕ, k ≤ L → L - k = m →
      mpsContractPrefix L D A vL s L ⬝ᵥ vR =
        mpsContractPrefix L D A vL s k ⬝ᵥ mpsRightSuffix L D A vR s m from h (L - k) k hk rfl
  intro m; induction m with
  | zero => intro k hk hdiff; rw [show k = L by omega]; rfl
  | succ m ih =>
      intro k hk hdiff
      have hk_lt : k < L := by omega
      have hm_lt : m < L := by omega
      have hidx : (⟨L - (m + 1), by omega⟩ : Fin L) = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [ih (k + 1) (by omega) (by omega), mpsContractPrefix, dite_eq_left hk_lt,
        mpsRightSuffix, dite_eq_left hm_lt, hidx, Matrix.dotProduct_mulVec]

/-- Open-boundary Matrix Product State (MPS) amplitude
$W^{\mathrm{MPS}}_s = v_L A^{[0]}_{s_0} \cdots A^{[L-1]}_{s_{L-1}} v_R$. -/
@[nolint defsWithUnderscore]
def mpsAmplitude (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL vR : Fin D → ℝ) (s : SpinConfig L) : ℝ := mpsContractLeft L D A vL s ⬝ᵥ vR

/-- Definitional unfolding of `mpsAmplitude`. -/
theorem mpsAmplitude_def (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL vR : Fin D → ℝ) (s : SpinConfig L) :
    mpsAmplitude L D A vL vR s = mpsContractLeft L D A vL s ⬝ᵥ vR := by rw [mpsAmplitude]

/-- Bond splitting identity for an open-boundary MPS amplitude at adjacent sites `(i, i + 1)`.
-/
theorem mpsAmplitude_split (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL vR : Fin D → ℝ) (s : SpinConfig L) (i : ℕ) (hi : i + 1 < L) :
    mpsAmplitude L D A vL vR s =
      (mpsContractPrefix L D A vL s i ᵥ*
        (A ⟨i, by omega⟩ (s ⟨i, by omega⟩) * A ⟨i + 1, hi⟩ (s ⟨i + 1, hi⟩))) ⬝ᵥ
        mpsRightSuffix L D A vR s (L - (i + 2)) := by
  have hi0 : i < L := by omega
  rw [mpsAmplitude_def, mpsContractLeft_eq_mpsContractPrefix,
    mpsContractPrefix_dot_mpsRightSuffix L D A vL vR s (i + 2) (by omega),
    mpsContractPrefix, dite_eq_left hi, mpsContractPrefix, dite_eq_left hi0, Matrix.vecMul_vecMul]

/-- Two-site replacement splitting identity for an open-boundary MPS amplitude. -/
theorem mpsAmplitude_replaceTwoSites_split (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL vR : Fin D → ℝ)
    (s : SpinConfig L) (i : ℕ) (hi : i + 1 < L) (a b : Fin 2) :
    mpsAmplitude L D A vL vR (replaceTwoSites s i a b) =
      (mpsContractPrefix L D A vL s i ᵥ* (A ⟨i, by omega⟩ a * A ⟨i + 1, hi⟩ b)) ⬝ᵥ
        mpsRightSuffix L D A vR s (L - (i + 2)) := by
  rw [mpsAmplitude_split L D A vL vR (replaceTwoSites s i a b) i hi,
    replaceTwoSites_apply_left s i (by omega) a b, replaceTwoSites_apply_right s i hi a b]
  have hL : mpsContractPrefix L D A vL (replaceTwoSites s i a b) i =
      mpsContractPrefix L D A vL s i := mpsContractPrefix_congr L D A vL i fun j hj ↦
    replaceTwoSites_apply_of_ne s i a b (by omega) (by omega)
  have hR : mpsRightSuffix L D A vR (replaceTwoSites s i a b) (L - (i + 2)) =
      mpsRightSuffix L D A vR s (L - (i + 2)) :=
    mpsRightSuffix_congr L D A vR (L - (i + 2)) fun j hj ↦
      replaceTwoSites_apply_of_ne s i a b (by omega) (by omega)
  rw [hL, hR]

/-- Double-layer MPS transfer matrix $T_k$ at site `k`, indexed by `(Fin D × Fin D)`. -/
@[nolint defsWithUnderscore]
def mpsTransferMatrix {L D : ℕ} (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (k : Fin L) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℝ :=
  Matrix.of fun p q ↦ ∑ σ : Fin 2, A k σ p.1 q.1 * A k σ p.2 q.2

/-- Left environment transfer vector contracting $(v_L \otimes v_L)$ with $T_0, \dots, T_{k-1}$.
-/
@[nolint defsWithUnderscore]
def mpsLeftEnvTransfer (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL : Fin D → ℝ) : ℕ → (Fin D × Fin D → ℝ)
  | 0 => fun p ↦ vL p.1 * vL p.2
  | k + 1 => if hk : k < L then mpsLeftEnvTransfer L D A vL k ᵥ* mpsTransferMatrix A ⟨k, hk⟩
      else mpsLeftEnvTransfer L D A vL k

/-- Right environment transfer vector contracting $T_{L-m}, \dots, T_{L-1}$ with
$(v_R \otimes v_R)$. -/
@[nolint defsWithUnderscore]
def mpsRightEnvTransfer (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vR : Fin D → ℝ) : ℕ → (Fin D × Fin D → ℝ)
  | 0 => fun q ↦ vR q.1 * vR q.2
  | m + 1 => if hm : m < L then
        mpsTransferMatrix A ⟨L - (m + 1), by omega⟩ *ᵥ mpsRightEnvTransfer L D A vR m
      else fun q ↦ vR q.1 * vR q.2

private def zeroTailFinset (L k : ℕ) : Finset (SpinConfig L) :=
  Finset.univ.filter fun s ↦ ∀ j : Fin L, k ≤ j.1 → s j = 0

private def zeroHeadFinset (L k : ℕ) : Finset (SpinConfig L) :=
  Finset.univ.filter fun s ↦ ∀ j : Fin L, j.1 < k → s j = 0

private lemma mul_six_comm (a b c d e f : ℝ) :
    (a * b * c) * (d * e * f) = (a * d) * b * e * (c * f) := by ring

private lemma sum_zeroTailFinset_mpsContractPrefix (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL : Fin D → ℝ)
    (k : ℕ) (hk : k ≤ L) (a a' : Fin D) :
    (∑ s ∈ zeroTailFinset L k,
      mpsContractPrefix L D A vL s k a * mpsContractPrefix L D A vL s k a') =
      mpsLeftEnvTransfer L D A vL k (a, a') := by
  induction k generalizing a a' with
  | zero =>
      have hz : zeroTailFinset L 0 = {(fun _ : Fin L ↦ (0 : Fin 2))} := by
        ext s; simp [zeroTailFinset, funext_iff]
      rw [hz, Finset.sum_singleton]; rfl
  | succ k ih =>
      have hk_lt : k < L := by omega
      have hbij : (∑ s ∈ zeroTailFinset L (k + 1),
          mpsContractPrefix L D A vL s (k + 1) a * mpsContractPrefix L D A vL s (k + 1) a') =
          ∑ p ∈ zeroTailFinset L k ×ˢ (Finset.univ : Finset (Fin 2)),
            mpsContractPrefix L D A vL (Function.update p.1 ⟨k, hk_lt⟩ p.2) (k + 1) a *
              mpsContractPrefix L D A vL (Function.update p.1 ⟨k, hk_lt⟩ p.2) (k + 1) a' := by
        refine Finset.sum_bij (fun s _ ↦ (Function.update s ⟨k, hk_lt⟩ 0, s ⟨k, hk_lt⟩))
          ?_ ?_ ?_ ?_
        · intro s hs
          simp only [zeroTailFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true] at hs ⊢
          intro j hj; by_cases hjk : j = ⟨k, hk_lt⟩
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]
            exact hs j (by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega)
        · intro s₁ _ s₂ _ h_eq; funext j; by_cases hjk : j = ⟨k, hk_lt⟩
          · rw [hjk]; exact congrArg Prod.snd h_eq
          · exact by simpa [Function.update_of_ne hjk] using congrFun (congrArg Prod.fst h_eq) j
        · intro p hp
          simp only [zeroTailFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true] at hp
          refine ⟨Function.update p.1 ⟨k, hk_lt⟩ p.2, ?_, ?_⟩
          · simp only [zeroTailFinset, Finset.mem_filter, Finset.mem_univ, true_and]; intro j hj
            have hjk : j ≠ ⟨k, hk_lt⟩ := fun h ↦ by subst h; dsimp only at hj; omega
            rw [Function.update_of_ne hjk]; exact hp j (by omega)
          · ext1
            · rw [Function.update_idem, Function.update_eq_self_iff]
              exact (hp ⟨k, hk_lt⟩ (le_refl k)).symm
            · simp
        · intro s _; simp
      rw [hbij, Finset.sum_product]
      have hterm : ∀ (s' : SpinConfig L) (σ : Fin 2),
          mpsContractPrefix L D A vL (Function.update s' ⟨k, hk_lt⟩ σ) (k + 1) a *
            mpsContractPrefix L D A vL (Function.update s' ⟨k, hk_lt⟩ σ) (k + 1) a' =
          ∑ b : Fin D, ∑ b' : Fin D,
            (mpsContractPrefix L D A vL s' k b * mpsContractPrefix L D A vL s' k b') *
              (A ⟨k, hk_lt⟩ σ b a * A ⟨k, hk_lt⟩ σ b' a') := fun s' σ ↦ by
        have hpref : mpsContractPrefix L D A vL (Function.update s' ⟨k, hk_lt⟩ σ) k =
            mpsContractPrefix L D A vL s' k := mpsContractPrefix_congr L D A vL k fun j hj ↦
          Function.update_of_ne (fun h ↦ by subst h; dsimp only at hj; omega) _ _
        rw [mpsContractPrefix, dite_eq_left hk_lt, hpref, Function.update_self]
        simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [sum_swap_univ]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]; rw [sum_swap_univ]
      trans (∑ σ : Fin 2, ∑ b : Fin D, ∑ b' : Fin D,
        mpsLeftEnvTransfer L D A vL k (b, b') * (A ⟨k, hk_lt⟩ σ b a * A ⟨k, hk_lt⟩ σ b' a'))
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_mul, ih (by omega)]
      · rw [sum_swap_univ_left]
        trans (∑ b : Fin D, ∑ b' : Fin D, mpsLeftEnvTransfer L D A vL k (b, b') *
            ∑ σ : Fin 2, A ⟨k, hk_lt⟩ σ b a * A ⟨k, hk_lt⟩ σ b' a')
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ_left]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.mul_sum]
        · rw [mpsLeftEnvTransfer, dite_eq_left hk_lt, Matrix.vecMul, dotProduct,
            Fintype.sum_prod_type]; rfl

private lemma sum_zeroHeadFinset_mpsRightSuffix (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vR : Fin D → ℝ)
    (m : ℕ) (hm : m ≤ L) (b b' : Fin D) :
    (∑ s ∈ zeroHeadFinset L (L - m),
      mpsRightSuffix L D A vR s m b * mpsRightSuffix L D A vR s m b') =
      mpsRightEnvTransfer L D A vR m (b, b') := by
  induction m generalizing b b' with
  | zero =>
      have hz : zeroHeadFinset L (L - 0) = {(fun _ : Fin L ↦ (0 : Fin 2))} := by
        ext s; simp [zeroHeadFinset, funext_iff]
      rw [hz, Finset.sum_singleton]; rfl
  | succ m ih =>
      have hm_lt : m < L := by omega
      have hm_sub : L - (m + 1) < L := by omega
      have hbij : (∑ s ∈ zeroHeadFinset L (L - (m + 1)),
          mpsRightSuffix L D A vR s (m + 1) b * mpsRightSuffix L D A vR s (m + 1) b') =
          ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ zeroHeadFinset L (L - m),
            mpsRightSuffix L D A vR (Function.update p.2 ⟨L - (m + 1), hm_sub⟩ p.1) (m + 1) b *
              mpsRightSuffix L D A vR
                (Function.update p.2 ⟨L - (m + 1), hm_sub⟩ p.1) (m + 1) b' := by
        refine Finset.sum_bij
          (fun s _ ↦ (s ⟨L - (m + 1), hm_sub⟩, Function.update s ⟨L - (m + 1), hm_sub⟩ 0))
          ?_ ?_ ?_ ?_
        · intro s hs
          simp only [zeroHeadFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and] at hs ⊢
          intro j hj; by_cases hjk : j = ⟨L - (m + 1), hm_sub⟩
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]
            exact hs j (by have : j.1 ≠ L - (m + 1) := fun h ↦ hjk (Fin.ext h); omega)
        · intro s₁ _ s₂ _ h_eq; funext j; by_cases hjk : j = ⟨L - (m + 1), hm_sub⟩
          · rw [hjk]; exact congrArg Prod.fst h_eq
          · exact by simpa [Function.update_of_ne hjk] using congrFun (congrArg Prod.snd h_eq) j
        · intro p hp
          simp only [zeroHeadFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          refine ⟨Function.update p.2 ⟨L - (m + 1), hm_sub⟩ p.1, ?_, ?_⟩
          · simp only [zeroHeadFinset, Finset.mem_filter, Finset.mem_univ, true_and]; intro j hj
            have hjk : j ≠ ⟨L - (m + 1), hm_sub⟩ := fun h ↦ by subst h; dsimp only at hj; omega
            rw [Function.update_of_ne hjk]; exact hp j (by omega)
          · ext1
            · simp
            · rw [Function.update_idem, Function.update_eq_self_iff]
              exact (hp ⟨L - (m + 1), hm_sub⟩ (by dsimp only; omega)).symm
        · intro s _; simp
      rw [hbij, Finset.sum_product]
      have hterm : ∀ (σ : Fin 2) (s' : SpinConfig L),
          mpsRightSuffix L D A vR (Function.update s' ⟨L - (m + 1), hm_sub⟩ σ) (m + 1) b *
            mpsRightSuffix L D A vR (Function.update s' ⟨L - (m + 1), hm_sub⟩ σ) (m + 1) b' =
          ∑ c : Fin D, ∑ c' : Fin D,
            (A ⟨L - (m + 1), hm_sub⟩ σ b c * A ⟨L - (m + 1), hm_sub⟩ σ b' c') *
              (mpsRightSuffix L D A vR s' m c * mpsRightSuffix L D A vR s' m c') := fun σ s' ↦ by
        have hsuf : mpsRightSuffix L D A vR (Function.update s' ⟨L - (m + 1), hm_sub⟩ σ) m =
            mpsRightSuffix L D A vR s' m := mpsRightSuffix_congr L D A vR m fun j hj ↦
          Function.update_of_ne (fun h ↦ by subst h; dsimp only at hj; omega) _ _
        rw [mpsRightSuffix, dite_eq_left hm_lt, hsuf, Function.update_self]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [sum_swap_univ]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]; rw [sum_swap_univ_left]
      trans (∑ s' ∈ zeroHeadFinset L (L - m), ∑ c : Fin D, ∑ c' : Fin D,
        (∑ σ : Fin 2, A ⟨L - (m + 1), hm_sub⟩ σ b c * A ⟨L - (m + 1), hm_sub⟩ σ b' c') *
          (mpsRightSuffix L D A vR s' m c * mpsRightSuffix L D A vR s' m c'))
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ_left]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ_left]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_mul]
      · rw [sum_swap_univ]
        trans (∑ c : Fin D, ∑ c' : Fin D,
          (∑ σ : Fin 2, A ⟨L - (m + 1), hm_sub⟩ σ b c * A ⟨L - (m + 1), hm_sub⟩ σ b' c') *
            mpsRightEnvTransfer L D A vR m (c, c'))
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.mul_sum, ih (by omega)]
        · rw [mpsRightEnvTransfer, dite_eq_left hm_lt, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type]; rfl

/-- Transfer-matrix contraction formula for `stateNormSq` of an open-boundary MPS amplitude. -/
theorem stateNormSq_mpsAmplitude (L D : ℕ) (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (vL vR : Fin D → ℝ) :
    stateNormSq (mpsAmplitude L D A vL vR) =
      mpsLeftEnvTransfer L D A vL L ⬝ᵥ (fun q ↦ vR q.1 * vR q.2) := by
  have huniv : (Finset.univ : Finset (SpinConfig L)) = zeroTailFinset L L := by
    ext s; simp [zeroTailFinset]
  rw [stateNormSq_def, huniv]
  have hterm : ∀ s : SpinConfig L, (mpsAmplitude L D A vL vR s) ^ 2 =
      ∑ a : Fin D, ∑ a' : Fin D,
        (mpsContractPrefix L D A vL s L a * mpsContractPrefix L D A vL s L a') *
          (vR a * vR a') := fun s ↦ by
    rw [mpsAmplitude_def, mpsContractLeft_eq_mpsContractPrefix, dotProduct, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [sum_swap_univ]
  trans (∑ a : Fin D, ∑ a' : Fin D, mpsLeftEnvTransfer L D A vL L (a, a') * (vR a * vR a'))
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_swap_univ]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_mul, sum_zeroTailFinset_mpsContractPrefix L D A vL L le_rfl]
  · rw [dotProduct, Fintype.sum_prod_type]

/-- Transfer-matrix contraction formula for `unnormReducedDensityMatrix` of an open-boundary MPS
amplitude. -/
theorem unnormReducedDensityMatrix_mpsAmplitude (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL vR : Fin D → ℝ)
    (i : ℕ) (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    unnormReducedDensityMatrix (mpsAmplitude L D A vL vR) i hi p q =
      ∑ a : Fin D, ∑ a' : Fin D, ∑ b : Fin D, ∑ b' : Fin D,
        mpsLeftEnvTransfer L D A vL i (a, a') * (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2) a b *
          (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2) a' b' *
          mpsRightEnvTransfer L D A vR (L - (i + 2)) (b, b') := by
  rw [unnormReducedDensityMatrix_eq_sum_env]
  have hbij : (∑ u ∈ twoSiteEnvFinset L i hi,
      mpsAmplitude L D A vL vR (replaceTwoSites u i p.1 p.2) *
        mpsAmplitude L D A vL vR (replaceTwoSites u i q.1 q.2)) =
      ∑ uv ∈ zeroTailFinset L i ×ˢ zeroHeadFinset L (i + 2),
        (mpsContractPrefix L D A vL uv.1 i ᵥ* (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2)) ⬝ᵥ
          mpsRightSuffix L D A vR uv.2 (L - (i + 2)) *
        ((mpsContractPrefix L D A vL uv.1 i ᵥ* (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2)) ⬝ᵥ
          mpsRightSuffix L D A vR uv.2 (L - (i + 2))) := by
    refine Finset.sum_bij (fun u _ ↦
      (fun j ↦ if j.1 < i then u j else 0, fun j ↦ if i + 2 ≤ j.1 then u j else 0))
      ?_ ?_ ?_ ?_
    · intro u _
      simp only [zeroTailFinset, zeroHeadFinset, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun j hj ↦ ite_eq_right (by omega), fun j hj ↦ ite_eq_right (by omega)⟩
    · intro u₁ hu₁ u₂ hu₂ h_eq
      simp only [mem_twoSiteEnvFinset] at hu₁ hu₂
      funext j; by_cases hj1 : j.1 < i
      · exact (ite_eq_left hj1).symm.trans
          ((congrFun (congrArg Prod.fst h_eq) j).trans (ite_eq_left hj1))
      · by_cases hj2 : j.1 = i
        · have hj : j = ⟨i, by omega⟩ := Fin.ext hj2; rw [hj, hu₁.1, hu₂.1]
        · by_cases hj3 : j.1 = i + 1
          · have hj : j = ⟨i + 1, hi⟩ := Fin.ext hj3; rw [hj, hu₁.2, hu₂.2]
          · have hj4 : i + 2 ≤ j.1 := by omega
            exact (ite_eq_left hj4).symm.trans
              ((congrFun (congrArg Prod.snd h_eq) j).trans (ite_eq_left hj4))
    · intro uv huv
      simp only [zeroTailFinset, zeroHeadFinset, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at huv
      refine ⟨fun j ↦ if j.1 < i then uv.1 j else uv.2 j, ?_, ?_⟩
      · simp only [mem_twoSiteEnvFinset]
        refine ⟨?_, ?_⟩
        · rw [ite_eq_right (Nat.not_lt.mpr (le_refl i))]
          exact huv.2 ⟨i, by omega⟩ (Nat.lt_succ_of_lt (Nat.lt_succ_self i))
        · rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_succ i))]
          exact huv.2 ⟨i + 1, hi⟩ (Nat.lt_succ_self (i + 1))
      · ext1
        · funext j; dsimp only; by_cases hj : j.1 < i
          · rw [ite_eq_left hj, ite_eq_left hj]
          · rw [ite_eq_right hj]; exact (huv.1 j (Nat.not_lt.mp hj)).symm
        · funext j; dsimp only; by_cases hj : i + 2 ≤ j.1
          · have hnot : ¬ j.1 < i := by omega
            rw [ite_eq_left hj, ite_eq_right hnot]
          · rw [ite_eq_right hj]; exact (huv.2 j (Nat.not_le.mp hj)).symm
    · intro u _
      rw [mpsAmplitude_replaceTwoSites_split L D A vL vR u i hi p.1 p.2,
        mpsAmplitude_replaceTwoSites_split L D A vL vR u i hi q.1 q.2]
      have hL : mpsContractPrefix L D A vL u i =
          mpsContractPrefix L D A vL (fun j ↦ if j.1 < i then u j else 0) i :=
        mpsContractPrefix_congr L D A vL i fun j hj ↦ (ite_eq_left hj).symm
      have hR : mpsRightSuffix L D A vR u (L - (i + 2)) =
          mpsRightSuffix L D A vR (fun j ↦ if i + 2 ≤ j.1 then u j else 0) (L - (i + 2)) :=
        mpsRightSuffix_congr L D A vR (L - (i + 2)) fun j hj ↦
          (ite_eq_left (by omega : i + 2 ≤ j.1)).symm
      rw [hL, hR]
  rw [hbij, Finset.sum_product]
  have hfac : ∀ (uL uR : SpinConfig L) (B : Matrix (Fin D) (Fin D) ℝ),
      (mpsContractPrefix L D A vL uL i ᵥ* B) ⬝ᵥ mpsRightSuffix L D A vR uR (L - (i + 2)) =
        ∑ a : Fin D, ∑ b : Fin D, mpsContractPrefix L D A vL uL i a * B a b *
          mpsRightSuffix L D A vR uR (L - (i + 2)) b := fun uL uR B ↦ by
    simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]; rw [sum_swap_univ]
  have hterm : ∀ (uL uR : SpinConfig L),
      (mpsContractPrefix L D A vL uL i ᵥ* (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2)) ⬝ᵥ
          mpsRightSuffix L D A vR uR (L - (i + 2)) *
        ((mpsContractPrefix L D A vL uL i ᵥ* (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2)) ⬝ᵥ
          mpsRightSuffix L D A vR uR (L - (i + 2))) =
      ∑ a : Fin D, ∑ a' : Fin D, ∑ b : Fin D, ∑ b' : Fin D,
        (mpsContractPrefix L D A vL uL i a * mpsContractPrefix L D A vL uL i a') *
          (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2) a b *
          (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2) a' b' *
          (mpsRightSuffix L D A vR uR (L - (i + 2)) b *
            mpsRightSuffix L D A vR uR (L - (i + 2)) b') := fun uL uR ↦ by
    rw [hfac uL uR _, hfac uL uR _]
    conv_lhs =>
      rw [Finset.sum_mul]; arg 2; ext a; rw [Finset.sum_mul]; arg 2; ext b
      rw [Finset.mul_sum]; arg 2; ext a'; rw [Finset.mul_sum]
    conv_lhs => rw [sum_prod_four_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_six_comm _ _ _ _ _ _
  simp_rw [hterm]
  have hL_sum := sum_zeroTailFinset_mpsContractPrefix L D A vL i (by omega)
  have hR_sum := sum_zeroHeadFinset_mpsRightSuffix L D A vR (L - (i + 2)) (by omega)
  rw [show L - (L - (i + 2)) = i + 2 by omega] at hR_sum
  trans (∑ a : Fin D, ∑ a' : Fin D, ∑ b : Fin D, ∑ b' : Fin D,
    (∑ uL ∈ zeroTailFinset L i,
      mpsContractPrefix L D A vL uL i a * mpsContractPrefix L D A vL uL i a') *
      (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2) a b *
      (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2) a' b' *
      (∑ uR ∈ zeroHeadFinset L (i + 2),
        mpsRightSuffix L D A vR uR (L - (i + 2)) b *
          mpsRightSuffix L D A vR uR (L - (i + 2)) b'))
  · exact sum_factor_four (zeroTailFinset L i) (zeroHeadFinset L (i + 2))
      (fun u a a' ↦ mpsContractPrefix L D A vL u i a * mpsContractPrefix L D A vL u i a')
      (fun a b ↦ (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2) a b)
      (fun a' b' ↦ (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2) a' b')
      (fun u b b' ↦ mpsRightSuffix L D A vR u (L - (i + 2)) b *
        mpsRightSuffix L D A vR u (L - (i + 2)) b')
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [hL_sum a a', hR_sum b b']

/-- Diagrammatic transfer-matrix contraction formula for the two-site reduced density matrix
$D_{i, i+1}$ of an open-boundary Matrix Product State. -/
theorem reducedDensityMatrix_mpsAmplitude (L D : ℕ)
    (A : Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (vL vR : Fin D → ℝ)
    (i : ℕ) (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    reducedDensityMatrix (mpsAmplitude L D A vL vR) i hi p q =
      (∑ a : Fin D, ∑ a' : Fin D, ∑ b : Fin D, ∑ b' : Fin D,
        mpsLeftEnvTransfer L D A vL i (a, a') *
          (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2) a b *
          (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2) a' b' *
          mpsRightEnvTransfer L D A vR (L - (i + 2)) (b, b')) /
        (mpsLeftEnvTransfer L D A vL L ⬝ᵥ (fun r ↦ vR r.1 * vR r.2)) := by
  rw [reducedDensityMatrix_apply, ← unnormReducedDensityMatrix_apply,
    unnormReducedDensityMatrix_mpsAmplitude, stateNormSq_mpsAmplitude]

/-! #### Open-Boundary MPS Parameterization (`2 × D` Boundary Tensors + `2 × D × D` Bulk) -/

/-- Exact real parameter dimension `4 * D + (L - 2) * (2 * D^2)` of an open-boundary MPS on
`L ≥ 2` sites with bond dimension `D`, comprising two `2 × D` edge tensors and `(L - 2)` bulk
`2 × D × D` tensors (matching Eq. (310) of `NG.tex`). -/
@[nolint defsWithUnderscore, expose]
def openBoundaryMpsParamDim (L D : ℕ) : ℕ := (2 * D + (L - 2) * 2 * D * D) + 2 * D

/-- Parameter count identity `openBoundaryMpsParamDim L D = 4 * D + (L - 2) * (2 * D ^ 2)`
matching `~ 2 L D^2` in `NG.tex` line 308. -/
theorem openBoundaryMpsParamDim_eq (L D : ℕ) :
    openBoundaryMpsParamDim L D = 4 * D + (L - 2) * (2 * D ^ 2) := by
  simp only [openBoundaryMpsParamDim]; ring

/-- Unpacks the `2 × D` left-boundary tensor $A^{[0]}$ from a flat Euclidean MPS vector. -/
@[nolint defsWithUnderscore]
def openBoundaryLeftTensor (L D : ℕ)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) : Fin 2 → Fin D → ℝ :=
  fun σ b ↦ x (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv (σ, b))))))

/-- Entrywise evaluation of `openBoundaryLeftTensor`. -/
theorem openBoundaryLeftTensor_apply (L D : ℕ)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) (σ : Fin 2) (b : Fin D) :
    openBoundaryLeftTensor L D x σ b =
      x (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv (σ, b)))))) := by
  rw [openBoundaryLeftTensor]

/-- Unpacks the `(L - 2)` bulk `2 × D × D` tensors $A^{[1]}, \dots, A^{[L-2]}$ from a flat
Euclidean MPS vector. -/
@[nolint defsWithUnderscore]
def openBoundaryBulkTensor (L D : ℕ)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) :
    Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ :=
  fun k σ ↦ Matrix.of fun a b ↦ x (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr
    (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (k, σ), a), b))))))

/-- Entrywise evaluation of `openBoundaryBulkTensor`. -/
theorem openBoundaryBulkTensor_apply (L D : ℕ)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)))
    (k : Fin (L - 2)) (σ : Fin 2) (a b : Fin D) :
    openBoundaryBulkTensor L D x k σ a b = x (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr
      (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (k, σ), a), b)))))) := by
  rw [openBoundaryBulkTensor]; rfl

/-- Unpacks the `2 × D` right-boundary tensor $A^{[L-1]}$ from a flat Euclidean MPS vector. -/
@[nolint defsWithUnderscore]
def openBoundaryRightTensor (L D : ℕ)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) : Fin 2 → Fin D → ℝ :=
  fun σ a ↦ x (finSumFinEquiv (Sum.inr (finProdFinEquiv (σ, a))))

/-- Entrywise evaluation of `openBoundaryRightTensor`. -/
theorem openBoundaryRightTensor_apply (L D : ℕ)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) (σ : Fin 2) (a : Fin D) :
    openBoundaryRightTensor L D x σ a =
      x (finSumFinEquiv (Sum.inr (finProdFinEquiv (σ, a)))) := by
  rw [openBoundaryRightTensor]

/-- Packs `2 × D` left/right boundary tensors and `(L - 2)` bulk `2 × D × D` tensors into a flat
Euclidean vector of dimension `openBoundaryMpsParamDim L D`. -/
@[nolint defsWithUnderscore]
def paramOfOpenBoundaryMps (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ) :
    EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) :=
  (EuclideanSpace.equiv (Fin (openBoundaryMpsParamDim L D)) ℝ).symm fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl idxL =>
        match finSumFinEquiv.symm idxL with
        | Sum.inl iL =>
            let p := finProdFinEquiv.symm iL
            AL p.1 p.2
        | Sum.inr iM =>
            let p1 := finProdFinEquiv.symm iM
            let p2 := finProdFinEquiv.symm p1.1
            let p3 := finProdFinEquiv.symm p2.1
            Amid p3.1 p3.2 p2.2 p1.2
    | Sum.inr iR =>
        let p := finProdFinEquiv.symm iR
        AR p.1 p.2

/-- Entrywise evaluation of `paramOfOpenBoundaryMps`. -/
theorem paramOfOpenBoundaryMps_apply (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ)
    (idx : Fin (openBoundaryMpsParamDim L D)) :
    paramOfOpenBoundaryMps L D AL Amid AR idx =
      match finSumFinEquiv.symm idx with
      | Sum.inl idxL =>
          match finSumFinEquiv.symm idxL with
          | Sum.inl iL => AL (finProdFinEquiv.symm iL).1 (finProdFinEquiv.symm iL).2
          | Sum.inr iM =>
              let p1 := finProdFinEquiv.symm iM
              let p2 := finProdFinEquiv.symm p1.1
              let p3 := finProdFinEquiv.symm p2.1
              Amid p3.1 p3.2 p2.2 p1.2
      | Sum.inr iR => AR (finProdFinEquiv.symm iR).1 (finProdFinEquiv.symm iR).2 := by
  rw [paramOfOpenBoundaryMps]; rfl

/-- Round-trip unpacking of `openBoundaryLeftTensor (paramOfOpenBoundaryMps ...)`. -/
@[simp] theorem openBoundaryLeftTensor_paramOfOpenBoundaryMps (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ) :
    openBoundaryLeftTensor L D (paramOfOpenBoundaryMps L D AL Amid AR) = AL := by
  ext σ b
  simp only [openBoundaryLeftTensor, paramOfOpenBoundaryMps, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Equiv.symm_apply_apply]

/-- Round-trip unpacking of `openBoundaryBulkTensor (paramOfOpenBoundaryMps ...)`. -/
@[simp] theorem openBoundaryBulkTensor_paramOfOpenBoundaryMps (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ) :
    openBoundaryBulkTensor L D (paramOfOpenBoundaryMps L D AL Amid AR) = Amid := by
  ext k σ a b
  simp only [openBoundaryBulkTensor, paramOfOpenBoundaryMps, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Matrix.of_apply,
    Equiv.symm_apply_apply]

/-- Round-trip unpacking of `openBoundaryRightTensor (paramOfOpenBoundaryMps ...)`. -/
@[simp] theorem openBoundaryRightTensor_paramOfOpenBoundaryMps (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ) :
    openBoundaryRightTensor L D (paramOfOpenBoundaryMps L D AL Amid AR) = AR := by
  ext σ a
  simp only [openBoundaryRightTensor, paramOfOpenBoundaryMps, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Equiv.symm_apply_apply]

/-- Partial open-boundary MPS contraction over sites `0, ..., k` for `k ≤ L - 2`. -/
@[nolint defsWithUnderscore]
def openBoundaryMpsPrefix (L D : ℕ) (hL : 2 ≤ L) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (s : SpinConfig L) :
    ℕ → Fin D → ℝ
  | 0 => AL (s ⟨0, by omega⟩)
  | k + 1 => if hk : k < L - 2 then
        openBoundaryMpsPrefix L D hL AL Amid s k ᵥ* Amid ⟨k, hk⟩ (s ⟨k + 1, by omega⟩)
      else openBoundaryMpsPrefix L D hL AL Amid s k

/-- Base step `k = 0` for `openBoundaryMpsPrefix`. -/
theorem openBoundaryMpsPrefix_zero (L D : ℕ) (hL : 2 ≤ L) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (s : SpinConfig L) :
    openBoundaryMpsPrefix L D hL AL Amid s 0 = AL (s ⟨0, by omega⟩) := by
  rw [openBoundaryMpsPrefix]

/-- Open-boundary MPS wave-function amplitude
$\sum_{a_1,\dots,a_{L-1}} A^{[0]}_{s_0 a_1} \cdots A^{[L-1]}_{s_{L-1} a_{L-1}}$
for `2 ≤ L` (`NG.tex` Eq. (19)). -/
@[nolint defsWithUnderscore]
def openBoundaryMpsAmplitude (L D : ℕ) (hL : 2 ≤ L) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ)
    (s : SpinConfig L) : ℝ :=
  openBoundaryMpsPrefix L D hL AL Amid s (L - 2) ⬝ᵥ AR (s ⟨L - 1, by omega⟩)

/-- Definitional unfolding of `openBoundaryMpsAmplitude`. -/
theorem openBoundaryMpsAmplitude_def (L D : ℕ) (hL : 2 ≤ L) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ)
    (s : SpinConfig L) :
    openBoundaryMpsAmplitude L D hL AL Amid AR s =
      openBoundaryMpsPrefix L D hL AL Amid s (L - 2) ⬝ᵥ AR (s ⟨L - 1, by omega⟩) := by
  rw [openBoundaryMpsAmplitude]

/-- Parameterized open-boundary MPS state on `EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))`.
-/
@[nolint defsWithUnderscore]
def openBoundaryMpsStateParam (L D : ℕ) (hL : 2 ≤ L)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) : SpinConfig L → ℝ :=
  fun s ↦ openBoundaryMpsAmplitude L D hL (openBoundaryLeftTensor L D x)
    (openBoundaryBulkTensor L D x) (openBoundaryRightTensor L D x) s

/-- Definitional unfolding of `openBoundaryMpsStateParam`. -/
theorem openBoundaryMpsStateParam_def (L D : ℕ) (hL : 2 ≤ L)
    (x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D))) (s : SpinConfig L) :
    openBoundaryMpsStateParam L D hL x s =
      openBoundaryMpsAmplitude L D hL (openBoundaryLeftTensor L D x)
        (openBoundaryBulkTensor L D x) (openBoundaryRightTensor L D x) s := by
  rw [openBoundaryMpsStateParam]

private lemma contDiff_openBoundaryMpsPrefix (L D : ℕ) (hL : 2 ≤ L) (s : SpinConfig L)
    (k : ℕ) (b : Fin D) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) ↦
      openBoundaryMpsPrefix L D hL (openBoundaryLeftTensor L D x)
        (openBoundaryBulkTensor L D x) s k b) := by
  induction k generalizing b with
  | zero =>
      have hproj : (fun x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) ↦
          openBoundaryMpsPrefix L D hL (openBoundaryLeftTensor L D x)
            (openBoundaryBulkTensor L D x) s 0 b) =
          (EuclideanSpace.proj (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl
            (finProdFinEquiv (s ⟨0, by omega⟩, b)))))) :
            EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) →L[ℝ] ℝ) := rfl
      rw [hproj]; exact ContinuousLinearMap.contDiff _
  | succ k ih =>
      by_cases hk : k < L - 2
      · simp_rw [openBoundaryMpsPrefix, dite_eq_left hk]; simp only [Matrix.vecMul, dotProduct]
        refine ContDiff.sum fun a _ ↦ (ih a).mul ?_
        have hproj : (fun x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) ↦
            openBoundaryBulkTensor L D x ⟨k, hk⟩ (s ⟨k + 1, by omega⟩) a b) =
            (EuclideanSpace.proj (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr
              (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv
                (⟨k, hk⟩, s ⟨k + 1, by omega⟩), a), b)))))) :
              EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) →L[ℝ] ℝ) := rfl
        rw [hproj]; exact ContinuousLinearMap.contDiff _
      · simp_rw [openBoundaryMpsPrefix, dite_eq_right hk]; exact ih b

/-- Smoothness (`ContDiff ℝ ∞`) of `openBoundaryMpsStateParam L D hL` for every configuration `s`.
-/
theorem contDiff_openBoundaryMpsStateParam (L D : ℕ) (hL : 2 ≤ L) (s : SpinConfig L) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) ↦
      openBoundaryMpsStateParam L D hL x s) := by
  simp only [openBoundaryMpsStateParam, openBoundaryMpsAmplitude, dotProduct]
  refine ContDiff.sum fun a _ ↦ (contDiff_openBoundaryMpsPrefix L D hL s (L - 2) a).mul ?_
  have hproj : (fun x : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) ↦
      openBoundaryRightTensor L D x (s ⟨L - 1, by omega⟩) a) =
      (EuclideanSpace.proj (finSumFinEquiv (Sum.inr
        (finProdFinEquiv (s ⟨L - 1, by omega⟩, a)))) :
        EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim L D)) →L[ℝ] ℝ) := rfl
  rw [hproj]; exact ContinuousLinearMap.contDiff _

/-- Embedding of `2 × D` edge tensors and `(L - 2)` bulk `2 × D × D` tensors into a uniform
`Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ` tensor family (zero-padded outside row/column `0` at
the boundaries). -/
@[nolint defsWithUnderscore]
def openBoundaryMpsEmbedTensors (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ) :
    Fin L → Fin 2 → Matrix (Fin D) (Fin D) ℝ :=
  fun k σ ↦
    if hk0 : k.1 = 0 then Matrix.of fun a b ↦ if a.1 = 0 then AL σ b else 0
    else if hkL : k.1 + 1 = L then Matrix.of fun a b ↦ if b.1 = 0 then AR σ a else 0
    else Amid ⟨k.1 - 1, by omega⟩ σ

/-- Entrywise evaluation of `openBoundaryMpsEmbedTensors`. -/
theorem openBoundaryMpsEmbedTensors_apply (L D : ℕ) (AL : Fin 2 → Fin D → ℝ)
    (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ) (AR : Fin 2 → Fin D → ℝ)
    (k : Fin L) (σ : Fin 2) :
    openBoundaryMpsEmbedTensors L D AL Amid AR k σ =
      if hk0 : k.1 = 0 then Matrix.of fun a b ↦ if a.1 = 0 then AL σ b else 0
      else if hkL : k.1 + 1 = L then Matrix.of fun a b ↦ if b.1 = 0 then AR σ a else 0
      else Amid ⟨k.1 - 1, by omega⟩ σ := by rw [openBoundaryMpsEmbedTensors]

/-- Standard boundary indicator vector `e₀ = (1, 0, …, 0) : Fin D → ℝ`. -/
@[nolint defsWithUnderscore]
def openBoundaryUnitVec (D : ℕ) : Fin D → ℝ := fun a ↦ if a.1 = 0 then 1 else 0

/-- Entrywise evaluation of `openBoundaryUnitVec`. -/
theorem openBoundaryUnitVec_apply (D : ℕ) (a : Fin D) :
    openBoundaryUnitVec D a = if a.1 = 0 then 1 else 0 := by rw [openBoundaryUnitVec]

private lemma mpsContractPrefix_embed_eq (L D : ℕ) (hL : 2 ≤ L) (hD : 0 < D)
    (AL : Fin 2 → Fin D → ℝ) (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (AR : Fin 2 → Fin D → ℝ) (s : SpinConfig L) (k : ℕ) (hk : k ≤ L - 2) :
    mpsContractPrefix L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
      (openBoundaryUnitVec D) s (k + 1) = openBoundaryMpsPrefix L D hL AL Amid s k := by
  induction k with
  | zero =>
      have h0 : 0 < L := by omega
      ext b
      rw [mpsContractPrefix, dite_eq_left h0, mpsContractPrefix, openBoundaryMpsPrefix]
      simp only [Matrix.vecMul, dotProduct, openBoundaryMpsEmbedTensors, ↓reduceDIte,
        Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨0, hD⟩]
      · simp [openBoundaryUnitVec]
      · intro a _ ha
        have ha0 : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h)
        simp [openBoundaryUnitVec, ha0]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
      have hk_bulk : k < L - 2 := by omega
      have hk_lt : k + 1 < L := by omega
      have hk_neL : ¬ (k + 1 + 1 = L) := by omega
      rw [mpsContractPrefix, dite_eq_left hk_lt, ih (by omega),
        openBoundaryMpsPrefix, dite_eq_left hk_bulk]
      simp [openBoundaryMpsEmbedTensors, hk_neL]

/-- Equivalence between the true `2 × D` edge open-boundary contraction
`openBoundaryMpsAmplitude` and `mpsAmplitude` on `openBoundaryMpsEmbedTensors` with boundary
vectors `openBoundaryUnitVec D` when `0 < D`. -/
theorem openBoundaryMpsAmplitude_eq_mpsAmplitude (L D : ℕ) (hL : 2 ≤ L) (hD : 0 < D)
    (AL : Fin 2 → Fin D → ℝ) (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (AR : Fin 2 → Fin D → ℝ) (s : SpinConfig L) :
    openBoundaryMpsAmplitude L D hL AL Amid AR s =
      mpsAmplitude L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
        (openBoundaryUnitVec D) (openBoundaryUnitVec D) s := by
  have hlast : L - 1 < L := by omega
  have hL_eq : L = (L - 2 + 1) + 1 := by omega
  have hne0 : ¬ (L - 1 = 0) := by omega
  have heqL : L - 1 + 1 = L := by omega
  rw [mpsAmplitude_def, mpsContractLeft_eq_mpsContractPrefix]
  have hstep : mpsContractPrefix L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
      (openBoundaryUnitVec D) s L =
      mpsContractPrefix L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
        (openBoundaryUnitVec D) s ((L - 2 + 1) + 1) :=
    congrArg (mpsContractPrefix L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
      (openBoundaryUnitVec D) s) hL_eq
  rw [hstep, mpsContractPrefix, dite_eq_left (by omega : L - 2 + 1 < L)]
  have hidx : (⟨L - 2 + 1, by omega⟩ : Fin L) = ⟨L - 1, hlast⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx, mpsContractPrefix_embed_eq L D hL hD AL Amid AR s (L - 2) le_rfl]
  simp only [openBoundaryMpsAmplitude, dotProduct, Matrix.vecMul, openBoundaryMpsEmbedTensors,
    hne0, ↓reduceDIte, heqL, Matrix.of_apply]
  trans ∑ a : Fin D, openBoundaryMpsPrefix L D hL AL Amid s (L - 2) a * AR (s ⟨L - 1, hlast⟩) a
  · rfl
  · symm
    rw [Finset.sum_eq_single ⟨0, hD⟩]
    · simp [openBoundaryUnitVec]
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [openBoundaryUnitVec, hb0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Transfer-matrix contraction formula for `stateNormSq` of `openBoundaryMpsAmplitude` when
`0 < D`. -/
theorem stateNormSq_openBoundaryMpsAmplitude (L D : ℕ) (hL : 2 ≤ L) (hD : 0 < D)
    (AL : Fin 2 → Fin D → ℝ) (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (AR : Fin 2 → Fin D → ℝ) :
    stateNormSq (openBoundaryMpsAmplitude L D hL AL Amid AR) =
      mpsLeftEnvTransfer L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
        (openBoundaryUnitVec D) L ⬝ᵥ
        (fun q ↦ openBoundaryUnitVec D q.1 * openBoundaryUnitVec D q.2) := by
  have hfun : openBoundaryMpsAmplitude L D hL AL Amid AR =
      mpsAmplitude L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
        (openBoundaryUnitVec D) (openBoundaryUnitVec D) :=
    funext (openBoundaryMpsAmplitude_eq_mpsAmplitude L D hL hD AL Amid AR)
  rw [hfun, stateNormSq_mpsAmplitude]

/-- Diagrammatic transfer-matrix contraction formula for the two-site reduced density matrix
$D_{i, i+1}$ of `openBoundaryMpsAmplitude` when `0 < D`. -/
theorem reducedDensityMatrix_openBoundaryMpsAmplitude (L D : ℕ) (hL : 2 ≤ L) (hD : 0 < D)
    (AL : Fin 2 → Fin D → ℝ) (Amid : Fin (L - 2) → Fin 2 → Matrix (Fin D) (Fin D) ℝ)
    (AR : Fin 2 → Fin D → ℝ) (i : ℕ) (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    let A := openBoundaryMpsEmbedTensors L D AL Amid AR
    let e0 := openBoundaryUnitVec D
    reducedDensityMatrix (openBoundaryMpsAmplitude L D hL AL Amid AR) i hi p q =
      (∑ a : Fin D, ∑ a' : Fin D, ∑ b : Fin D, ∑ b' : Fin D,
        mpsLeftEnvTransfer L D A e0 i (a, a') *
          (A ⟨i, by omega⟩ p.1 * A ⟨i + 1, hi⟩ p.2) a b *
          (A ⟨i, by omega⟩ q.1 * A ⟨i + 1, hi⟩ q.2) a' b' *
          mpsRightEnvTransfer L D A e0 (L - (i + 2)) (b, b')) /
        (mpsLeftEnvTransfer L D A e0 L ⬝ᵥ (fun r ↦ e0 r.1 * e0 r.2)) := by
  have hfun : openBoundaryMpsAmplitude L D hL AL Amid AR =
      mpsAmplitude L D (openBoundaryMpsEmbedTensors L D AL Amid AR)
        (openBoundaryUnitVec D) (openBoundaryUnitVec D) :=
    funext (openBoundaryMpsAmplitude_eq_mpsAmplitude L D hL hD AL Amid AR)
  rw [hfun, reducedDensityMatrix_mpsAmplitude]

end MatrixProductState

end Papers.arxiv_2210_02764


end

end
