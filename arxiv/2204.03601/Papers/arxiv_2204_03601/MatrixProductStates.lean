module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v3),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2204_03601.BipartiteNegativity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_03601.EntanglementScaling
import Papers.arxiv_2204_03601.PauliAndMajorana
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Product State Canonical Forms and Tripartite Transfer-Matrix Compression

This module formalizes Matrix Product State (MPS) left-, right-, and Schmidt-canonical tensor
forms, chain contraction identities, isometric boundary embeddings, exact tripartite transfer-matrix
compression of reduced density operators and partial transposes, the empty-gap Rényi-1/2
reduction, and a non-degenerate six-qubit MPS compression witness from Appendix A of
Rogerson, Pollmann, and Roy, *Entanglement entropy and negativity in the Ising model with defects*
(`arXiv:2204.03601v3`).

## Main declarations

- **Canonical MPS tensors and isometric chain contractions**:
  `Papers.arxiv_2204_03601.IsLeftCanonical`, `Papers.arxiv_2204_03601.IsRightCanonical`,
  `Papers.arxiv_2204_03601.IsSchmidtCanonical`, `isRightCanonical_of_isSchmidtCanonical`,
  `exists_isSchmidtCanonical_witness`, `Papers.arxiv_2204_03601.mpsChainProd`,
  `isLeftCanonical_mpsChainProd`, `isRightCanonical_mpsChainProd`,
  `Papers.arxiv_2204_03601.mpsLeftIsometry`, `Papers.arxiv_2204_03601.mpsRightIsometry`,
  `conjTranspose_mul_self_mpsLeftIsometry`, and `conjTranspose_mul_self_mpsRightIsometry`.
- **Tripartite MPS compression and witnesses**:
  `Papers.arxiv_2204_03601.mpsKetBipartite`, `Papers.arxiv_2204_03601.segmentTransferMatrix`,
  `Papers.arxiv_2204_03601.compressedReducedDensity`,
  `Papers.arxiv_2204_03601.compressedPartialTranspose`,
  `compressedPartialTranspose_eq_partialTransposeRight`,
  `partialTraceRight_pureBipartiteState_mpsKetBipartite`, `posSemidef_compressedReducedDensity`,
  `isHermitian_compressedReducedDensity`, `vonNeumannEntropy_mps_compression`,
  `negativity_mps_compression`, `logNegativity_mps_compression`, `logNegativity_mps_emptySegment`,
  and `exists_mps_compression_witness`.

## Source correspondence

Corresponds to `Appendix.tex` (`arXiv:2204.03601v3`):
- Appendix A: left-, right-, and Schmidt-canonical MPS tensors, chain contractions, isometric
  embeddings, tripartite transfer-matrix compression of reduced density operators and partial
  transposes, empty-gap reduction, and a six-qubit entangled witness.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2204_03601

/-! ### Part 3a: MPS Canonical Forms & Chain Isometries -/

section MPSCanonicalForm

/-- Left-canonical condition for a site tensor `A : Fin D → Matrix (Fin χL) (Fin χR) ℂ`:
$\sum_s A_s^\dagger A_s = I_{\chi_R}$. -/
def IsLeftCanonical {D χL χR : ℕ} (A : Fin D → Matrix (Fin χL) (Fin χR) ℂ) : Prop :=
  ∑ s : Fin D, (A s)ᴴ * A s = 1
theorem isLeftCanonical_def {D χL χR : ℕ} (A : Fin D → Matrix (Fin χL) (Fin χR) ℂ) :
    IsLeftCanonical A = (∑ s : Fin D, (A s)ᴴ * A s = 1) := by rfl
theorem isLeftCanonical_iff {D χL χR : ℕ} (A : Fin D → Matrix (Fin χL) (Fin χR) ℂ) :
    IsLeftCanonical A ↔ ∑ s : Fin D, (A s)ᴴ * A s = 1 := by exact Iff.rfl

/-- Right-canonical condition for a site tensor `B : Fin D → Matrix (Fin χL) (Fin χR) ℂ`:
$\sum_s B_s B_s^\dagger = I_{\chi_L}$. -/
def IsRightCanonical {D χL χR : ℕ} (B : Fin D → Matrix (Fin χL) (Fin χR) ℂ) : Prop :=
  ∑ s : Fin D, B s * (B s)ᴴ = 1
theorem isRightCanonical_def {D χL χR : ℕ} (B : Fin D → Matrix (Fin χL) (Fin χR) ℂ) :
    IsRightCanonical B = (∑ s : Fin D, B s * (B s)ᴴ = 1) := by rfl
theorem isRightCanonical_iff {D χL χR : ℕ} (B : Fin D → Matrix (Fin χL) (Fin χR) ℂ) :
    IsRightCanonical B ↔ ∑ s : Fin D, B s * (B s)ᴴ = 1 := by exact Iff.rfl

/-- Schmidt-canonical right-contraction condition relating a site tensor `A` to adjacent bond
Schmidt spectra `ΛL` and `ΛR`:
$\sum_s A_s \mathrm{diag}(\Lambda_R^2) A_s^\dagger = \mathrm{diag}(\Lambda_L^2)$. -/
def IsSchmidtCanonical {D χL χR : ℕ} (A : Fin D → Matrix (Fin χL) (Fin χR) ℂ)
    (ΛL : Fin χL → ℝ) (ΛR : Fin χR → ℝ) : Prop :=
  ∑ s : Fin D, A s * Matrix.diagonal (fun β ↦ ((ΛR β ^ 2 : ℝ) : ℂ)) * (A s)ᴴ =
    Matrix.diagonal (fun α ↦ ((ΛL α ^ 2 : ℝ) : ℂ))
theorem isSchmidtCanonical_def {D χL χR : ℕ} (A : Fin D → Matrix (Fin χL) (Fin χR) ℂ)
    (ΛL : Fin χL → ℝ) (ΛR : Fin χR → ℝ) :
    IsSchmidtCanonical A ΛL ΛR =
      (∑ s : Fin D, A s * Matrix.diagonal (fun β ↦ ((ΛR β ^ 2 : ℝ) : ℂ)) * (A s)ᴴ =
        Matrix.diagonal (fun α ↦ ((ΛL α ^ 2 : ℝ) : ℂ))) := by rfl
theorem isSchmidtCanonical_iff {D χL χR : ℕ} (A : Fin D → Matrix (Fin χL) (Fin χR) ℂ)
    (ΛL : Fin χL → ℝ) (ΛR : Fin χR → ℝ) :
    IsSchmidtCanonical A ΛL ΛR ↔
      ∑ s : Fin D, A s * Matrix.diagonal (fun β ↦ ((ΛR β ^ 2 : ℝ) : ℂ)) * (A s)ᴴ =
        Matrix.diagonal (fun α ↦ ((ΛL α ^ 2 : ℝ) : ℂ)) := by exact Iff.rfl

/-- Gauge transformation from Schmidt-canonical tensors to right-canonical tensors: when all left
Schmidt values $\Lambda_L(\alpha)$ are nonzero, setting $B_s = \Lambda_L^{-1} A_s \Lambda_R$
yields a right-canonical tensor family. -/
theorem isRightCanonical_of_isSchmidtCanonical {D χL χR : ℕ}
    {A : Fin D → Matrix (Fin χL) (Fin χR) ℂ} {ΛL : Fin χL → ℝ} {ΛR : Fin χR → ℝ}
    (hS : IsSchmidtCanonical A ΛL ΛR) (hΛ : ∀ α, ΛL α ≠ 0) :
    IsRightCanonical (fun s ↦
      Matrix.diagonal (fun α ↦ ((ΛL α)⁻¹ : ℂ)) * A s *
        Matrix.diagonal (fun β ↦ (ΛR β : ℂ))) := by
  rw [isRightCanonical_iff]
  let DLInv : Matrix (Fin χL) (Fin χL) ℂ := Matrix.diagonal (fun α ↦ ((ΛL α)⁻¹ : ℂ))
  let DR : Matrix (Fin χR) (Fin χR) ℂ := Matrix.diagonal (fun β ↦ (ΛR β : ℂ))
  have hDL_herm : DLInvᴴ = DLInv := by
    ext α₁ α₂; by_cases h : α₁ = α₂ <;> simp [DLInv, h, eq_comm]
  have hDR_herm : DRᴴ = DR := by
    ext β₁ β₂; by_cases h : β₁ = β₂ <;> simp [DR, h, eq_comm]
  have hDR_sq : DR * DR = Matrix.diagonal (fun β ↦ ((ΛR β ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext β; push_cast; ring
  have hterm : ∀ s : Fin D,
      (DLInv * A s * DR) * (DLInv * A s * DR)ᴴ =
        DLInv * (A s * Matrix.diagonal (fun β ↦ ((ΛR β ^ 2 : ℝ) : ℂ)) * (A s)ᴴ) * DLInv := by
    intro s; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDL_herm, hDR_herm]
    calc ((DLInv * A s) * DR) * (DR * ((A s)ᴴ * DLInv))
        = DLInv * (A s * (DR * DR) * (A s)ᴴ) * DLInv := by simp only [Matrix.mul_assoc]
      _ = DLInv * (A s * Matrix.diagonal (fun β ↦ ((ΛR β ^ 2 : ℝ) : ℂ)) * (A s)ᴴ) * DLInv := by
          rw [hDR_sq]
  change ∑ s : Fin D, (DLInv * A s * DR) * (DLInv * A s * DR)ᴴ = 1
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  simp_rw [Matrix.mul_assoc]
  rw [← Finset.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  rw [(isSchmidtCanonical_iff A ΛL ΛR).mp hS]
  have hL : DLInv * Matrix.diagonal (fun α ↦ ((ΛL α ^ 2 : ℝ) : ℂ)) * DLInv =
      Matrix.diagonal (fun α ↦ ((ΛL α)⁻¹ : ℂ) * ((ΛL α ^ 2 : ℝ) : ℂ) * ((ΛL α)⁻¹ : ℂ)) := by
    dsimp [DLInv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  rw [hL]
  ext α₁ α₂
  by_cases h : α₁ = α₂
  · subst h
    have hne : (ΛL α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΛ α₁)
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; push_cast; field_simp [hne]
  · simp [h]

/-- Non-degenerate ($D = 2$, $\chi_L = \chi_R = 2$) witness that `IsSchmidtCanonical` and
$\forall \alpha, \Lambda_L(\alpha) \ne 0$ hold simultaneously with distinct right-bond Schmidt
values, ensuring `isRightCanonical_of_isSchmidtCanonical` is non-vacuous. -/
theorem exists_isSchmidtCanonical_witness :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ΛL ΛR : Fin 2 → ℝ),
      IsSchmidtCanonical A ΛL ΛR ∧ (∀ α, ΛL α ≠ 0) ∧ (∀ β, ΛR β ≠ 0) ∧ ΛR 0 ≠ ΛR 1 := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    if s = 0 then c • (1 : Matrix (Fin 2) (Fin 2) ℂ) else c • pauliX
  let ΛL : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let ΛR : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  refine ⟨A, ΛL, ΛR, ?_, ?_, ?_, by norm_num [ΛR]⟩
  · rw [isSchmidtCanonical_iff, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, c, ΛL, ΛR, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf
  · intro α
    fin_cases α <;> simp [ΛL]
  · intro β
    fin_cases β <;> norm_num [ΛR]

/-- Matrix product contraction along an $m$-site MPS chain with bond dimensions `d : Fin (m + 1)
→ ℕ`, site tensors `A`, and physical configuration `s : Fin m → Fin D`. -/
def mpsChainProd (D : ℕ) : (m : ℕ) → (d : Fin (m + 1) → ℕ) →
    ((k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ) →
    (Fin m → Fin D) → Matrix (Fin (d 0)) (Fin (d ⟨m, Nat.lt_succ_self m⟩)) ℂ
  | 0, d, _, _ =>
    (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (Fin.cast rfl)
  | m + 1, d, A, s =>
    (A 0 (s 0) *
      mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) (fun k ↦ s k.succ)).submatrix
      (Fin.cast (by simp)) (Fin.cast rfl)

@[simp]
theorem mpsChainProd_zero (D : ℕ) (d : Fin 1 → ℕ)
    (A : (k : Fin 0) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ)
    (s : Fin 0 → Fin D) :
    mpsChainProd D 0 d A s =
      (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (Fin.cast rfl) := by rfl

theorem mpsChainProd_succ (D m : ℕ) (d : Fin (m + 2) → ℕ)
    (A : (k : Fin (m + 1)) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ)
    (s : Fin (m + 1) → Fin D) :
    mpsChainProd D (m + 1) d A s =
      (A 0 (s 0) *
        mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) (fun k ↦ s k.succ)).submatrix
        (Fin.cast (by simp)) (Fin.cast rfl) := by rfl

private def piSuccEquiv (D m : ℕ) : Fin D × (Fin m → Fin D) ≃ (Fin (m + 1) → Fin D) where
  toFun p := Fin.cases p.1 p.2
  invFun s := (s 0, fun k ↦ s k.succ)
  left_inv p := by ext <;> simp
  right_inv s := by
    ext i; induction i using Fin.cases with | zero => rfl | succ k => rfl

private lemma conjTranspose_mul_submatrix_eq {a₁ a₂ b₁ b₂ c : ℕ}
    (M : Matrix (Fin a₁) (Fin c) ℂ) (N : Matrix (Fin c) (Fin b₁) ℂ)
    (ha : a₂ = a₁) (hb : b₂ = b₁) :
    ((M * N).submatrix (Fin.cast ha) (Fin.cast hb))ᴴ *
      ((M * N).submatrix (Fin.cast ha) (Fin.cast hb)) =
    (Nᴴ * (Mᴴ * M) * N).submatrix (Fin.cast hb) (Fin.cast hb) := by
  have hsub : ((M * N).submatrix (Fin.cast ha) (Fin.cast hb))ᴴ *
      ((M * N).submatrix (Fin.cast ha) (Fin.cast hb)) =
      ((M * N)ᴴ * (M * N)).submatrix (Fin.cast hb) (Fin.cast hb) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_bij (fun x _ ↦ Fin.cast ha x) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective ha h)
      (fun y _ ↦ ⟨Fin.cast ha.symm y, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  rw [hsub, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma mul_conjTranspose_submatrix_eq {a₁ a₂ b₁ b₂ c : ℕ}
    (M : Matrix (Fin a₁) (Fin c) ℂ) (N : Matrix (Fin c) (Fin b₁) ℂ)
    (ha : a₂ = a₁) (hb : b₂ = b₁) :
    ((M * N).submatrix (Fin.cast ha) (Fin.cast hb)) *
      ((M * N).submatrix (Fin.cast ha) (Fin.cast hb))ᴴ =
    (M * (N * Nᴴ) * Mᴴ).submatrix (Fin.cast ha) (Fin.cast ha) := by
  have hsub : ((M * N).submatrix (Fin.cast ha) (Fin.cast hb)) *
      ((M * N).submatrix (Fin.cast ha) (Fin.cast hb))ᴴ =
      ((M * N) * (M * N)ᴴ).submatrix (Fin.cast ha) (Fin.cast ha) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_bij (fun x _ ↦ Fin.cast hb x) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective hb h)
      (fun y _ ↦ ⟨Fin.cast hb.symm y, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  rw [hsub, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma sum_submatrix_cast {α : Type*} [Fintype α] {a b : ℕ} (h : a = b)
    (f : α → Matrix (Fin b) (Fin b) ℂ) :
    (∑ x : α, (f x).submatrix (Fin.cast h) (Fin.cast h)) =
      (∑ x : α, f x).submatrix (Fin.cast h) (Fin.cast h) := by
  ext i j; simp [Matrix.sum_apply]

private lemma matrix_sum_mul {ι α β γ : Type*} [Fintype β]
    (s : Finset ι) (f : ι → Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (∑ i ∈ s, f i) * B = ∑ i ∈ s, f i * B := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma matrix_mul_sum {ι α β γ : Type*} [Fintype β]
    (s : Finset ι) (A : Matrix α β ℂ) (f : ι → Matrix β γ ℂ) :
    A * (∑ i ∈ s, f i) = ∑ i ∈ s, A * f i := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Left-canonical preservation under chain contraction: if every tensor `A k` along an $m$-site
chain is left-canonical, then summing `(mpsChainProd D m d A s)ᴴ * mpsChainProd D m d A s` over
all physical configurations `s : Fin m → Fin D` yields the right-bond identity matrix. -/
theorem isLeftCanonical_mpsChainProd (D m : ℕ) (d : Fin (m + 1) → ℕ)
    (A : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ)
    (hA : ∀ k, IsLeftCanonical (A k)) :
    ∑ s : Fin m → Fin D, (mpsChainProd D m d A s)ᴴ * mpsChainProd D m d A s = 1 := by
  induction m with
  | zero => rw [Fintype.sum_unique]; ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  | succ m ih =>
    rw [← Fintype.sum_equiv (piSuccEquiv D m) _ _ fun _p ↦ rfl, Fintype.sum_prod_type,
      Finset.sum_comm]
    have hsum : ∀ sRest : Fin m → Fin D,
        (∑ s0 : Fin D,
          (mpsChainProd D (m + 1) d A (piSuccEquiv D m (s0, sRest)))ᴴ *
            mpsChainProd D (m + 1) d A (piSuccEquiv D m (s0, sRest))) =
          (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)ᴴ *
            mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest := by
      intro sRest
      have hterm : ∀ s0 : Fin D,
          (mpsChainProd D (m + 1) d A (piSuccEquiv D m (s0, sRest)))ᴴ *
            mpsChainProd D (m + 1) d A (piSuccEquiv D m (s0, sRest)) =
          (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)ᴴ *
            ((A 0 s0)ᴴ * A 0 s0) *
            mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest := by
        intro s0
        have h0 : piSuccEquiv D m (s0, sRest) 0 = s0 := rfl
        have hsucc : (fun k : Fin m ↦ piSuccEquiv D m (s0, sRest) k.succ) = sRest := rfl
        rw [mpsChainProd_succ, h0, hsucc, conjTranspose_mul_submatrix_eq]
        rfl
      simp_rw [hterm]
      calc (∑ s0 : Fin D,
              (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)ᴴ *
                ((A 0 s0)ᴴ * A 0 s0) *
                mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)
          = (∑ s0 : Fin D,
              (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)ᴴ *
                ((A 0 s0)ᴴ * A 0 s0)) *
              mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest := by
            rw [matrix_sum_mul]
        _ = ((mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)ᴴ *
              ∑ s0 : Fin D, (A 0 s0)ᴴ * A 0 s0) *
              mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest := by
            rw [matrix_mul_sum]
        _ = (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest)ᴴ *
              mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ A k.succ) sRest := by
            rw [(isLeftCanonical_iff (A 0)).mp (hA 0), Matrix.mul_one]
    simp_rw [hsum]
    exact ih (fun i ↦ d i.succ) (fun k ↦ A k.succ) fun k ↦ hA k.succ

/-- Right-canonical preservation under chain contraction: if every tensor `B k` along an $m$-site
chain is right-canonical, then summing `mpsChainProd D m d B s * (mpsChainProd D m d B s)ᴴ` over
all physical configurations `s : Fin m → Fin D` yields the left-bond identity matrix. -/
theorem isRightCanonical_mpsChainProd (D m : ℕ) (d : Fin (m + 1) → ℕ)
    (B : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ)
    (hB : ∀ k, IsRightCanonical (B k)) :
    ∑ s : Fin m → Fin D, mpsChainProd D m d B s * (mpsChainProd D m d B s)ᴴ = 1 := by
  induction m with
  | zero => rw [Fintype.sum_unique]; ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  | succ m ih =>
    rw [← Fintype.sum_equiv (piSuccEquiv D m) _ _ fun _p ↦ rfl, Fintype.sum_prod_type]
    have h0eq : d (0 : Fin (m + 2)) = d (0 : Fin (m + 1)).castSucc := by simp
    have hsum : ∀ s0 : Fin D,
        (∑ sRest : Fin m → Fin D,
          mpsChainProd D (m + 1) d B (piSuccEquiv D m (s0, sRest)) *
            (mpsChainProd D (m + 1) d B (piSuccEquiv D m (s0, sRest)))ᴴ) =
          (B 0 s0 * (B 0 s0)ᴴ).submatrix (Fin.cast h0eq) (Fin.cast h0eq) := by
      intro s0
      have hterm : ∀ sRest : Fin m → Fin D,
          mpsChainProd D (m + 1) d B (piSuccEquiv D m (s0, sRest)) *
            (mpsChainProd D (m + 1) d B (piSuccEquiv D m (s0, sRest)))ᴴ =
          (B 0 s0 * (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest *
            (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest)ᴴ) *
            (B 0 s0)ᴴ).submatrix (Fin.cast h0eq) (Fin.cast h0eq) := by
        intro sRest
        have h0 : piSuccEquiv D m (s0, sRest) 0 = s0 := rfl
        have hsucc : (fun k : Fin m ↦ piSuccEquiv D m (s0, sRest) k.succ) = sRest := rfl
        rw [mpsChainProd_succ, h0, hsucc, mul_conjTranspose_submatrix_eq]
      simp_rw [hterm]
      rw [sum_submatrix_cast h0eq]
      congr 1
      calc (∑ sRest : Fin m → Fin D,
              B 0 s0 * (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest *
                (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest)ᴴ) *
                (B 0 s0)ᴴ)
          = (∑ sRest : Fin m → Fin D,
              B 0 s0 * (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest *
                (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest)ᴴ)) *
              (B 0 s0)ᴴ := by
            rw [matrix_sum_mul]
        _ = (B 0 s0 * ∑ sRest : Fin m → Fin D,
              mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest *
                (mpsChainProd D m (fun i ↦ d i.succ) (fun k ↦ B k.succ) sRest)ᴴ) *
              (B 0 s0)ᴴ := by
            rw [matrix_mul_sum]
        _ = B 0 s0 * (B 0 s0)ᴴ := by
            rw [ih (fun i ↦ d i.succ) (fun k ↦ B k.succ) (fun k ↦ hB k.succ), Matrix.mul_one]
    simp_rw [hsum]
    rw [sum_submatrix_cast h0eq, (isRightCanonical_iff (B 0)).mp (hB 0)]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_cast]

/-- Isometric map from the physical configuration space `Fin m → Fin D` of a left block to its
right virtual bond space `Fin (d ⟨m, Nat.lt_succ_self m⟩)` when the left boundary bond dimension
is `d 0 = 1`. -/
def mpsLeftIsometry (D m : ℕ) (d : Fin (m + 1) → ℕ) (hd0 : d 0 = 1)
    (A : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ) :
    Matrix (Fin m → Fin D) (Fin (d ⟨m, Nat.lt_succ_self m⟩)) ℂ :=
  Matrix.of fun s α ↦ mpsChainProd D m d A s ⟨0, by omega⟩ α
theorem mpsLeftIsometry_def (D m : ℕ) (d : Fin (m + 1) → ℕ) (hd0 : d 0 = 1)
    (A : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ) :
    mpsLeftIsometry D m d hd0 A =
      Matrix.of fun s α ↦ mpsChainProd D m d A s ⟨0, by omega⟩ α := by rfl

/-- When all site tensors in the left block are left-canonical and `d 0 = 1`, `mpsLeftIsometry`
satisfies the exact isometric relation $V_L^\dagger V_L = I$. -/
theorem conjTranspose_mul_self_mpsLeftIsometry (D m : ℕ) (d : Fin (m + 1) → ℕ) (hd0 : d 0 = 1)
    (A : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ)
    (hA : ∀ k, IsLeftCanonical (A k)) :
    (mpsLeftIsometry D m d hd0 A)ᴴ * mpsLeftIsometry D m d hd0 A = 1 := by
  ext α β; rw [Matrix.mul_apply]
  have hterm : ∀ s : Fin m → Fin D,
      (mpsLeftIsometry D m d hd0 A)ᴴ α s * mpsLeftIsometry D m d hd0 A s β =
        ((mpsChainProd D m d A s)ᴴ * mpsChainProd D m d A s) α β := by
    intro s
    rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨0, by omega⟩ : Fin (d 0))]
    · rfl
    · intro r hr; exact False.elim (hr (Fin.ext (by omega)))
  simp_rw [hterm, ← Matrix.sum_apply, isLeftCanonical_mpsChainProd D m d A hA]

/-- Isometric map from the physical configuration space `Fin m → Fin D` of a right block to its
left virtual bond space `Fin (d 0)` when the right boundary bond dimension is `d ⟨m, _⟩ = 1`. -/
def mpsRightIsometry (D m : ℕ) (d : Fin (m + 1) → ℕ)
    (hdm : d ⟨m, Nat.lt_succ_self m⟩ = 1)
    (B : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ) :
    Matrix (Fin m → Fin D) (Fin (d 0)) ℂ :=
  Matrix.of fun s β ↦ mpsChainProd D m d B s β ⟨0, by omega⟩

/-- Definitional expansion of `mpsRightIsometry`. -/
theorem mpsRightIsometry_def (D m : ℕ) (d : Fin (m + 1) → ℕ)
    (hdm : d ⟨m, Nat.lt_succ_self m⟩ = 1)
    (B : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ) :
    mpsRightIsometry D m d hdm B =
      Matrix.of fun s β ↦ mpsChainProd D m d B s β ⟨0, by omega⟩ := by rfl

/-- When all site tensors in the right block are right-canonical and `d ⟨m, _⟩ = 1`,
`mpsRightIsometry` satisfies the exact isometric relation $V_R^\dagger V_R = I$. -/
theorem conjTranspose_mul_self_mpsRightIsometry (D m : ℕ) (d : Fin (m + 1) → ℕ)
    (hdm : d ⟨m, Nat.lt_succ_self m⟩ = 1)
    (B : (k : Fin m) → Fin D → Matrix (Fin (d k.castSucc)) (Fin (d k.succ)) ℂ)
    (hB : ∀ k, IsRightCanonical (B k)) :
    (mpsRightIsometry D m d hdm B)ᴴ * mpsRightIsometry D m d hdm B = 1 := by
  ext β γ; rw [Matrix.mul_apply]
  have hterm : ∀ s : Fin m → Fin D,
      (mpsRightIsometry D m d hdm B)ᴴ β s * mpsRightIsometry D m d hdm B s γ =
        (mpsChainProd D m d B s * (mpsChainProd D m d B s)ᴴ) γ β := by
    intro s
    rw [Matrix.mul_apply,
      Fintype.sum_eq_single (⟨0, by omega⟩ : Fin (d ⟨m, Nat.lt_succ_self m⟩))]
    · simp [mpsRightIsometry_def, mul_comm]
    · intro r hr; exact False.elim (hr (Fin.ext (by omega)))
  simp_rw [hterm, ← Matrix.sum_apply, isRightCanonical_mpsChainProd D m d B hB]
  simp [Matrix.one_apply, eq_comm]

end MPSCanonicalForm

/-! ### Part 3b: Tripartite MPS Compression, Empty-Gap Reduction & Six-Qubit Witness -/

section MPSTripartiteCompression

/-- Tripartite MPS pure-state coefficient matrix
$\Psi_{(s_L, s_R), s_A} = \sum_{\alpha,\beta} (V_L)_{s_L,\alpha} (M_A(s_A))_{\alpha,\beta}
\Lambda_\beta (V_R)_{s_R,\beta}$ grouping outer blocks $B_1 \times B_2$ against segment $A$. -/
def mpsKetBipartite {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*} (VL : Matrix ιL (Fin χ₁) ℂ)
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ)
    (VR : Matrix ιR (Fin χ₂) ℂ) : Matrix (ιL × ιR) ιA ℂ :=
  Matrix.of fun p sA ↦
    ∑ α : Fin χ₁, ∑ β : Fin χ₂, VL p.1 α * MA sA α β * Λ β * VR p.2 β
theorem mpsKetBipartite_def {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*} (VL : Matrix ιL (Fin χ₁) ℂ)
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ)
    (VR : Matrix ιR (Fin χ₂) ℂ) :
    mpsKetBipartite VL MA Λ VR =
      Matrix.of fun p sA ↦
        ∑ α : Fin χ₁, ∑ β : Fin χ₂, VL p.1 α * MA sA α β * Λ β * VR p.2 β := by rfl
@[simp, grind =]
theorem mpsKetBipartite_apply {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*} (VL : Matrix ιL (Fin χ₁) ℂ)
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ)
    (VR : Matrix ιR (Fin χ₂) ℂ) (p : ιL × ιR) (sA : ιA) :
    mpsKetBipartite VL MA Λ VR p sA =
      ∑ α : Fin χ₁, ∑ β : Fin χ₂, VL p.1 α * MA sA α β * Λ β * VR p.2 β := by rfl

/-- Segment transfer matrix $T_A$ obtained by contracting the physical index $s_A$ of the central
segment tensors $M_A(s_A)$ with their conjugates $M_A(s_A)^\ast$. -/
def segmentTransferMatrix {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) :
    Matrix (Fin χ₁ × Fin χ₁) (Fin χ₂ × Fin χ₂) ℂ :=
  Matrix.of fun p q ↦ ∑ sA : ιA, MA sA p.1 q.1 * star (MA sA p.2 q.2)
theorem segmentTransferMatrix_def {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) :
    segmentTransferMatrix MA =
      Matrix.of fun p q ↦ ∑ sA : ιA, MA sA p.1 q.1 * star (MA sA p.2 q.2) := by rfl
@[simp, grind =]
theorem segmentTransferMatrix_apply {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (p : Fin χ₁ × Fin χ₁) (q : Fin χ₂ × Fin χ₂) :
    segmentTransferMatrix MA p q =
      ∑ sA : ιA, MA sA p.1 q.1 * star (MA sA p.2 q.2) := by rfl

/-- Bond-compressed reduced density operator $\tilde{\rho}_{B_1 \cup B_2}$ of dimension
$\chi_1 \chi_2 \times \chi_1 \chi_2$ formed by contracting the segment transfer matrix $T_A$
with the right-cut Schmidt spectrum $\Lambda$. -/
def compressedReducedDensity {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    Matrix (Fin χ₁ × Fin χ₂) (Fin χ₁ × Fin χ₂) ℂ :=
  Matrix.of fun p q ↦
    Λ p.2 * segmentTransferMatrix MA (p.1, q.1) (p.2, q.2) * star (Λ q.2)
theorem compressedReducedDensity_def {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    compressedReducedDensity MA Λ =
      Matrix.of fun p q ↦
        Λ p.2 * segmentTransferMatrix MA (p.1, q.1) (p.2, q.2) * star (Λ q.2) := by rfl
@[simp, grind =]
theorem compressedReducedDensity_apply {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) (p q : Fin χ₁ × Fin χ₂) :
    compressedReducedDensity MA Λ p q =
      Λ p.2 * segmentTransferMatrix MA (p.1, q.1) (p.2, q.2) * star (Λ q.2) := by rfl

/-- Bond-compressed partial transpose $\tilde{\rho}_{B_1 \cup B_2}^{T_{B_2}}$ obtained by twisting
the right virtual bond indices $(p_2 \leftrightarrow q_2)$ on `compressedReducedDensity MA Λ`. -/
def compressedPartialTranspose {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    Matrix (Fin χ₁ × Fin χ₂) (Fin χ₁ × Fin χ₂) ℂ :=
  Matrix.of fun p q ↦
    Λ q.2 * segmentTransferMatrix MA (p.1, q.1) (q.2, p.2) * star (Λ p.2)
theorem compressedPartialTranspose_def {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    compressedPartialTranspose MA Λ =
      Matrix.of fun p q ↦
        Λ q.2 * segmentTransferMatrix MA (p.1, q.1) (q.2, p.2) * star (Λ p.2) := by rfl
@[simp, grind =]
theorem compressedPartialTranspose_apply {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) (p q : Fin χ₁ × Fin χ₂) :
    compressedPartialTranspose MA Λ p q =
      Λ q.2 * segmentTransferMatrix MA (p.1, q.1) (q.2, p.2) * star (Λ p.2) := by rfl

/-- Twisting the right virtual legs in `compressedPartialTranspose` coincides identically with
`partialTransposeRight (compressedReducedDensity MA Λ)`. -/
theorem compressedPartialTranspose_eq_partialTransposeRight {χ₁ χ₂ : ℕ} {ιA : Type*}
    [Fintype ιA] (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    compressedPartialTranspose MA Λ =
      partialTransposeRight (compressedReducedDensity MA Λ) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [partialTransposeRight_eq, PaperLib.Matrix.partialTransposeRight_apply]; rfl

/-- Exact isometric compression of the reduced density operator
$\mathrm{Tr}_A \ket{\Psi}\bra{\Psi} = (V_L \otimes V_R)\,\tilde{\rho}_{B_1 \cup B_2}\,
(V_L \otimes V_R)^\dagger$. -/
theorem partialTraceRight_pureBipartiteState_mpsKetBipartite {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*}
    [Fintype ιA] (VL : Matrix ιL (Fin χ₁) ℂ) (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ)
    (Λ : Fin χ₂ → ℂ) (VR : Matrix ιR (Fin χ₂) ℂ) :
    Matrix.partialTraceRight (pureBipartiteState (mpsKetBipartite VL MA Λ VR)) =
      (VL ⊗ₖ VR) * compressedReducedDensity MA Λ * (VL ⊗ₖ VR)ᴴ := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hL :
      (Matrix.partialTraceRight (pureBipartiteState (mpsKetBipartite VL MA Λ VR)))
        (p₁, p₂) (q₁, q₂) =
      ∑ α₁ : Fin χ₁, ∑ β₁ : Fin χ₂, ∑ α₂ : Fin χ₁, ∑ β₂ : Fin χ₂, ∑ sA : ιA,
        (VL p₁ α₁ * VR p₂ β₁) * (Λ β₁ * (MA sA α₁ β₁ * star (MA sA α₂ β₂)) * star (Λ β₂)) *
          (star (VL q₁ α₂) * star (VR q₂ β₂)) := by
    simp only [Matrix.partialTraceRight_apply, pureBipartiteState_apply,
      mpsKetBipartite_apply, star_sum, star_mul']
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α₁ _hα₁ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β₁ _hβ₁ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α₂ _hα₂ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β₂ _hβ₂ ↦ ?_
    refine Finset.sum_congr rfl fun sA _hsA ↦ ?_; ring
  have hR :
      ((VL ⊗ₖ VR) * compressedReducedDensity MA Λ * (VL ⊗ₖ VR)ᴴ) (p₁, p₂) (q₁, q₂) =
      ∑ α₁ : Fin χ₁, ∑ β₁ : Fin χ₂, ∑ α₂ : Fin χ₁, ∑ β₂ : Fin χ₂, ∑ sA : ιA,
        (VL p₁ α₁ * VR p₂ β₁) * (Λ β₁ * (MA sA α₁ β₁ * star (MA sA α₂ β₂)) * star (Λ β₂)) *
          (star (VL q₁ α₂) * star (VR q₂ β₂)) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.conjTranspose_apply, compressedReducedDensity_apply, segmentTransferMatrix_apply,
      star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₁ _hα₁ ↦ Finset.sum_congr rfl fun β₁ _hβ₁ ↦
      Finset.sum_congr rfl fun α₂ _hα₂ ↦ Finset.sum_congr rfl fun β₂ _hβ₂ ↦
      Finset.sum_congr rfl fun sA _hsA ↦ ?_; ring
  exact hL.trans hR.symm

private lemma compressedReducedDensity_eq_partialTraceRight_one {χ₁ χ₂ : ℕ} {ιA : Type*}
    [Fintype ιA] (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    compressedReducedDensity MA Λ =
      Matrix.partialTraceRight
        (pureBipartiteState
          (mpsKetBipartite (1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) MA Λ
            (1 : Matrix (Fin χ₂) (Fin χ₂) ℂ))) := by
  rw [partialTraceRight_pureBipartiteState_mpsKetBipartite, Matrix.one_kronecker_one,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The bond-compressed reduced operator `compressedReducedDensity MA Λ` is positive
semidefinite. -/
theorem posSemidef_compressedReducedDensity {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    (compressedReducedDensity MA Λ).PosSemidef := by
  rw [compressedReducedDensity_eq_partialTraceRight_one]
  exact (posSemidef_pureBipartiteState _).partialTraceRight

/-- The bond-compressed reduced operator `compressedReducedDensity MA Λ` is Hermitian. -/
theorem isHermitian_compressedReducedDensity {χ₁ χ₂ : ℕ} {ιA : Type*} [Fintype ιA]
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ) :
    (compressedReducedDensity MA Λ).IsHermitian :=
  (posSemidef_compressedReducedDensity MA Λ).isHermitian

/-- Exact lossless MPS compression of both the outer-block reduced entropy and the symmetric
segment entanglement entropy: whenever $V_L^\dagger V_L = I$ and $V_R^\dagger V_R = I$, both
$\mathcal{S}(\mathrm{Tr}_A \rho)$ and $\mathcal{S}(\mathrm{Tr}_{B_1 \cup B_2} \rho)$ equal
$\mathcal{S}(\tilde{\rho}_{B_1 \cup B_2})$. -/
theorem vonNeumannEntropy_mps_compression {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*}
    [Fintype ιL] [Fintype ιA] [Fintype ιR] [DecidableEq ιL] [DecidableEq ιA] [DecidableEq ιR]
    {VL : Matrix ιL (Fin χ₁) ℂ} (hVL : VLᴴ * VL = 1)
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ)
    {VR : Matrix ιR (Fin χ₂) ℂ} (hVR : VRᴴ * VR = 1) :
    (Matrix.partialTraceRight
        (pureBipartiteState (mpsKetBipartite VL MA Λ VR))).vonNeumannEntropy =
      (compressedReducedDensity MA Λ).vonNeumannEntropy ∧
    (Matrix.partialTraceLeft
        (pureBipartiteState (mpsKetBipartite VL MA Λ VR))).vonNeumannEntropy =
      (compressedReducedDensity MA Λ).vonNeumannEntropy := by
  have hW : (VL ⊗ₖ VR)ᴴ * (VL ⊗ₖ VR) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVL, hVR,
      Matrix.one_kronecker_one]
  have hR : (Matrix.partialTraceRight
      (pureBipartiteState (mpsKetBipartite VL MA Λ VR))).vonNeumannEntropy =
      (compressedReducedDensity MA Λ).vonNeumannEntropy := by
    rw [partialTraceRight_pureBipartiteState_mpsKetBipartite]
    exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW
      (compressedReducedDensity MA Λ)
  refine ⟨hR, ?_⟩
  rw [← vonNeumannEntropy_partialTraceRight_pureBipartiteState_eq_partialTraceLeft, hR]

/-- Exact lossless MPS compression of entanglement negativity: whenever $V_L^\dagger V_L = I$ and
$V_R^\dagger V_R = I$, the entanglement negativity of $\mathrm{Tr}_A \rho$ equals that of the
bond-compressed operator `compressedReducedDensity MA Λ`. -/
theorem negativity_mps_compression {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*}
    [Fintype ιL] [Fintype ιA] [Fintype ιR]
    {VL : Matrix ιL (Fin χ₁) ℂ} (hVL : VLᴴ * VL = 1)
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ)
    {VR : Matrix ιR (Fin χ₂) ℂ} (hVR : VRᴴ * VR = 1) :
    negativity
        (Matrix.partialTraceRight (pureBipartiteState (mpsKetBipartite VL MA Λ VR))) =
      negativity (compressedReducedDensity MA Λ) := by
  rw [partialTraceRight_pureBipartiteState_mpsKetBipartite]
  exact negativity_kronecker_isometry hVL hVR (isHermitian_compressedReducedDensity MA Λ)

/-- Exact lossless MPS compression of logarithmic entanglement negativity: whenever
$V_L^\dagger V_L = I$ and $V_R^\dagger V_R = I$, the logarithmic negativity of $\mathrm{Tr}_A \rho$
equals that of `compressedReducedDensity MA Λ` and equals
$\ln \|\tilde{\rho}_{B_1 \cup B_2}^{T_{B_2}}\|_1$. -/
theorem logNegativity_mps_compression {χ₁ χ₂ : ℕ} {ιL ιA ιR : Type*}
    [Fintype ιL] [Fintype ιA] [Fintype ιR]
    {VL : Matrix ιL (Fin χ₁) ℂ} (hVL : VLᴴ * VL = 1)
    (MA : ιA → Matrix (Fin χ₁) (Fin χ₂) ℂ) (Λ : Fin χ₂ → ℂ)
    {VR : Matrix ιR (Fin χ₂) ℂ} (hVR : VRᴴ * VR = 1) :
    logNegativity
        (Matrix.partialTraceRight (pureBipartiteState (mpsKetBipartite VL MA Λ VR))) =
      logNegativity (compressedReducedDensity MA Λ) ∧
    logNegativity (compressedReducedDensity MA Λ) =
      Real.log (compressedPartialTranspose MA Λ).traceNorm := by
  have h1 : logNegativity
      (Matrix.partialTraceRight (pureBipartiteState (mpsKetBipartite VL MA Λ VR))) =
      logNegativity (compressedReducedDensity MA Λ) := by
    rw [partialTraceRight_pureBipartiteState_mpsKetBipartite]
    exact logNegativity_kronecker_isometry hVL hVR (isHermitian_compressedReducedDensity MA Λ)
  have h2 : logNegativity (compressedReducedDensity MA Λ) =
      Real.log (compressedPartialTranspose MA Λ).traceNorm := by
    rw [logNegativity_def, compressedPartialTranspose_eq_partialTransposeRight]
  exact ⟨h1, h2⟩

/-- Empty-gap reduction ($A = \emptyset$): when `ιA = Unit` and `MA () = 1` ($\chi_1 = \chi_2 =
\chi$), `compressedReducedDensity MA Λ` reduces to `pureBipartiteState (Matrix.diagonal Λ)`,
and for nonzero `Λ` its logarithmic negativity equals the Rényi-1/2 entropy of
$\mathrm{diag}(|\Lambda_\alpha|^2)$. -/
theorem logNegativity_mps_emptySegment {χ : ℕ} (MA : Unit → Matrix (Fin χ) (Fin χ) ℂ)
    (hMA : MA () = 1) (Λ : Fin χ → ℂ) :
    compressedReducedDensity MA Λ = pureBipartiteState (Matrix.diagonal Λ) ∧
      (Λ ≠ 0 →
        logNegativity (compressedReducedDensity MA Λ) =
          renyiHalfEntropy (Matrix.diagonal (fun α ↦ Λ α * star (Λ α)))) := by
  have hred : compressedReducedDensity MA Λ = pureBipartiteState (Matrix.diagonal Λ) := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [compressedReducedDensity_apply, segmentTransferMatrix_apply, Fintype.sum_unique,
      hMA, pureBipartiteState_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> simp [hp, hq]
  refine ⟨hred, fun hΛ ↦ ?_⟩
  have hdiag_ne : Matrix.diagonal Λ ≠ 0 := fun h0 ↦ hΛ <| funext fun α ↦ by
    simpa using congr_fun₂ h0 α α
  rw [hred, logNegativity_pureBipartite_eq_renyiHalfEntropy hdiag_ne,
    partialTraceRight_pureBipartiteState, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rfl

private lemma cfc_diagonal_ofReal' {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (RCLike.ofReal ∘ d : m → ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ d : m → ℂ) := by
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun m ℂ).toBasis.ext fun k ↦ ?_)
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ d : m → ℂ)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, eq_comm]
  have heig : Matrix.toEuclideanLin (Matrix.diagonal (RCLike.ofReal ∘ d : m → ℂ))
      (EuclideanSpace.basisFun m ℂ k) = (d k : ℂ) • EuclideanSpace.basisFun m ℂ k := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      Function.comp_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hdiag.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    Function.comp_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma negMulLog_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.negMulLog x := by
  rw [Real.negMulLog_def]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hx0) (Real.log_neg hx0 hx1)

private lemma c_sqrt_pow {r : ℝ} (hr : 0 ≤ r) : ((Real.sqrt r : ℂ) ^ 2) = r := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private lemma pauliX_herm' : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def]

private lemma pauliZ_herm' : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

private lemma pauliX_sq' : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_sq' : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def, Matrix.mul_apply]

private lemma isLeftCanonical_smul_herm (a b : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM_herm : M.IsHermitian) (hM_sq : M * M = 1) (hab : a ^ 2 + b ^ 2 = 1) :
    IsLeftCanonical (fun s : Fin 2 ↦
      if s = 0 then (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else (b : ℂ) • M) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [isLeftCanonical_iff, Fin.sum_univ_two]; simp only [↓reduceIte, h10]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hM_herm.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, hM_sq, smul_smul, ← add_smul]
  have hc : (a : ℂ) * a + (b : ℂ) * b = 1 := by exact_mod_cast (by nlinarith : a * a + b * b = 1)
  rw [hc, one_smul]

private lemma isRightCanonical_smul_herm (a b : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM_herm : M.IsHermitian) (hM_sq : M * M = 1) (hab : a ^ 2 + b ^ 2 = 1) :
    IsRightCanonical (fun s : Fin 2 ↦
      if s = 0 then (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else (b : ℂ) • M) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [isRightCanonical_iff, Fin.sum_univ_two]; simp only [↓reduceIte, h10]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hM_herm.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, hM_sq, smul_smul, ← add_smul]
  have hc : (a : ℂ) * a + (b : ℂ) * b = 1 := by exact_mod_cast (by nlinarith : a * a + b * b = 1)
  rw [hc, one_smul]

private def bellEntry (p q : Fin 2 × Fin 2) : ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  if p = (0, 0) then if q = (0, 0) then c else if q = (1, 1) then c else 0
  else if p = (1, 1) then if q = (0, 0) then c else if q = (1, 1) then -c else 0
  else if p = (0, 1) then if q = (0, 1) then c else if q = (1, 0) then c else 0
  else if q = (0, 1) then c else if q = (1, 0) then -c else 0

private def witnessBellBasisU : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of bellEntry

private lemma sum_prod_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 × Fin 2 → M) :
    (∑ p : Fin 2 × Fin 2, f p) = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two]

private lemma witnessBellBasisU_herm : witnessBellBasisUᴴ = witnessBellBasisU := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [witnessBellBasisU, Matrix.conjTranspose_apply, Matrix.of_apply, bellEntry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

private lemma witnessBellBasisU_conjTranspose_mul : witnessBellBasisUᴴ * witnessBellBasisU = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, sum_prod_fin2]
  simp only [witnessBellBasisU, Matrix.conjTranspose_apply, Matrix.of_apply, bellEntry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp <;> ring_nf <;> simp [c_sqrt_pow]

private lemma witnessBellBasisU_mul_conjTranspose : witnessBellBasisU * witnessBellBasisUᴴ = 1 := by
  calc witnessBellBasisU * witnessBellBasisUᴴ = witnessBellBasisUᴴ * witnessBellBasisU := by
        rw [witnessBellBasisU_herm]
    _ = 1 := witnessBellBasisU_conjTranspose_mul

private lemma witness_conj_diag_apply (d : Fin 2 × Fin 2 → ℝ) (p q : Fin 2 × Fin 2) :
    (witnessBellBasisU * Matrix.diagonal (RCLike.ofReal ∘ d : Fin 2 × Fin 2 → ℂ) *
        witnessBellBasisUᴴ) p q =
      ∑ k : Fin 2 × Fin 2, bellEntry p k * (d k : ℂ) * star (bellEntry q k) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  rw [Matrix.mul_diagonal]; rfl

private lemma sum_fin_two_fun' {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    (∑ s : Fin 2 → Fin 2, f s) = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun s ↦ (s 0, s 1)
      left_inv := fun ⟨_a, _b⟩ ↦ rfl
      right_inv := fun s ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ fun _p ↦ rfl, sum_prod_fin2]; simp [e]

private lemma witness_segmentTransferMatrix_eval
    (AA0 AA1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : AA0 0 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (h01 : AA0 1 = ((1 / 2 : ℝ) : ℂ) • pauliX)
    (h10 : AA1 0 = ((2 / Real.sqrt 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (h11 : AA1 1 = ((1 / Real.sqrt 5 : ℝ) : ℂ) • pauliZ)
    (MA : (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hMA : ∀ sA, MA sA = AA0 (sA 0) * AA1 (sA 1)) :
    segmentTransferMatrix MA =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦
        if p = (0, 0) ∧ q = (0, 0) then (3 / 4 : ℂ)
        else if p = (1, 1) ∧ q = (1, 1) then (3 / 4 : ℂ)
        else if p = (0, 1) ∧ q = (0, 1) then (9 / 20 : ℂ)
        else if p = (1, 0) ∧ q = (1, 0) then (9 / 20 : ℂ)
        else if p = (0, 0) ∧ q = (1, 1) then (1 / 4 : ℂ)
        else if p = (1, 1) ∧ q = (0, 0) then (1 / 4 : ℂ)
        else if p = (0, 1) ∧ q = (1, 0) then (3 / 20 : ℂ)
        else if p = (1, 0) ∧ q = (0, 1) then (3 / 20 : ℂ)
        else 0 := by
  have m00 : MA ![0, 0] = (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((2 / Real.sqrt 5 : ℝ) : ℂ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hMA]; dsimp; rw [h00, h10, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have m01 : MA ![0, 1] = (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ)) •
      pauliZ := by
    rw [hMA]; dsimp; rw [h00, h11, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have m10 : MA ![1, 0] = (((1 / 2 : ℝ) : ℂ) * ((2 / Real.sqrt 5 : ℝ) : ℂ)) •
      pauliX := by
    rw [hMA]; dsimp; rw [h01, h10, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have m11 : MA ![1, 1] = (((1 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ)) •
      (pauliX * pauliZ) := by
    rw [hMA]; dsimp; rw [h01, h11, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [segmentTransferMatrix_apply, sum_fin_two_fun', m00, m01, m10, m11]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliX_def, pauliZ_def, Matrix.mul_apply] <;>
    ring_nf <;> simp [c_sqrt_pow] <;> norm_num

/-- Non-degenerate six-qubit ($L_1 = 2, l = 2, L_2 = 2$), bond-dimension $\chi = 2$ entangled MPS
witness: explicitly constructs left-canonical tensors on $B_1$ and $A$, right-canonical tensors on
$B_2$, and uniform Schmidt values $\Lambda = (1/\sqrt{2}, 1/\sqrt{2})$, verifying isometric
normalization $V_L^\dagger V_L = I$ and $V_R^\dagger V_R = I$, density-matrix normalization,
exact compression of both reduced von Neumann entropies with $S > 0$, exact compression of
negativity ($1/10 > 0$), and exact compression of logarithmic negativity ($\ln(6/5) > 0$). -/
theorem exists_mps_compression_witness :
    ∃ (dL dA dR : Fin 3 → ℕ)
      (hdL0 : dL 0 = 1) (hdL2 : dL ⟨2, Nat.lt_succ_self 2⟩ = 2)
      (hdA0 : dA 0 = 2) (hdA2 : dA ⟨2, Nat.lt_succ_self 2⟩ = 2)
      (hdR0 : dR 0 = 2) (hdR2 : dR ⟨2, Nat.lt_succ_self 2⟩ = 1)
      (AL : (k : Fin 2) → Fin 2 → Matrix (Fin (dL k.castSucc)) (Fin (dL k.succ)) ℂ)
      (AA : (k : Fin 2) → Fin 2 → Matrix (Fin (dA k.castSucc)) (Fin (dA k.succ)) ℂ)
      (BR : (k : Fin 2) → Fin 2 → Matrix (Fin (dR k.castSucc)) (Fin (dR k.succ)) ℂ)
      (Λ : Fin 2 → ℂ),
      (∀ k, IsLeftCanonical (AL k)) ∧
      (∀ k, IsLeftCanonical (AA k)) ∧
      (∀ k, IsRightCanonical (BR k)) ∧
      let VL : Matrix (Fin 2 → Fin 2) (Fin 2) ℂ :=
        (mpsLeftIsometry 2 2 dL hdL0 AL).submatrix id (Fin.cast hdL2.symm)
      let VR : Matrix (Fin 2 → Fin 2) (Fin 2) ℂ :=
        (mpsRightIsometry 2 2 dR hdR2 BR).submatrix id (Fin.cast hdR0.symm)
      let MA : (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun sA ↦
        (mpsChainProd 2 2 dA AA sA).submatrix (Fin.cast hdA0.symm) (Fin.cast hdA2.symm)
      let ρ := pureBipartiteState (mpsKetBipartite VL MA Λ VR)
      VLᴴ * VL = 1 ∧
      VRᴴ * VR = 1 ∧
      ρ.IsDensityMatrix ∧
      (Matrix.partialTraceRight ρ).vonNeumannEntropy =
        (compressedReducedDensity MA Λ).vonNeumannEntropy ∧
      (Matrix.partialTraceLeft ρ).vonNeumannEntropy =
        (compressedReducedDensity MA Λ).vonNeumannEntropy ∧
      0 < (Matrix.partialTraceRight ρ).vonNeumannEntropy ∧
      negativity (Matrix.partialTraceRight ρ) = 1 / 10 ∧
      0 < negativity (Matrix.partialTraceRight ρ) ∧
      logNegativity (Matrix.partialTraceRight ρ) = Real.log (6 / 5) ∧
      0 < logNegativity (Matrix.partialTraceRight ρ) := by
  let dL : Fin 3 → ℕ := ![1, 2, 2]
  let dA : Fin 3 → ℕ := ![2, 2, 2]
  let dR : Fin 3 → ℕ := ![2, 2, 1]
  have hdL0 : dL 0 = 1 := rfl
  have hdL2 : dL ⟨2, Nat.lt_succ_self 2⟩ = 2 := rfl
  have hdA0 : dA 0 = 2 := rfl
  have hdA2 : dA ⟨2, Nat.lt_succ_self 2⟩ = 2 := rfl
  have hdR0 : dR 0 = 2 := rfl
  have hdR2 : dR ⟨2, Nat.lt_succ_self 2⟩ = 1 := rfl
  let AL0 : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ := fun s ↦
    Matrix.of fun _i j ↦ if s = 0 then (if j.1 = 0 then 1 else 0) else (if j.1 = 1 then 1 else 0)
  let AL1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    if s = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliX
  let AL : (k : Fin 2) → Fin 2 → Matrix (Fin (dL k.castSucc)) (Fin (dL k.succ)) ℂ
    | ⟨0, _⟩ => AL0 | ⟨1, _⟩ => AL1
  let AA0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    if s = 0 then ((Real.sqrt 3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((1 / 2 : ℝ) : ℂ) • pauliX
  let AA1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    if s = 0 then ((2 / Real.sqrt 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((1 / Real.sqrt 5 : ℝ) : ℂ) • pauliZ
  let AA : (k : Fin 2) → Fin 2 → Matrix (Fin (dA k.castSucc)) (Fin (dA k.succ)) ℂ
    | ⟨0, _⟩ => AA0 | ⟨1, _⟩ => AA1
  let BR0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    if s = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliZ
  let BR1 : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun s ↦
    Matrix.of fun i _j ↦ if s = 0 then (if i.1 = 0 then 1 else 0) else (if i.1 = 1 then 1 else 0)
  let BR : (k : Fin 2) → Fin 2 → Matrix (Fin (dR k.castSucc)) (Fin (dR k.succ)) ℂ
    | ⟨0, _⟩ => BR0 | ⟨1, _⟩ => BR1
  let Λ : Fin 2 → ℂ := fun _β ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hAL0 : IsLeftCanonical AL0 := by
    rw [isLeftCanonical_iff, Fin.sum_univ_two]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [AL0, h10]
  have hAL : ∀ k, IsLeftCanonical (AL k) := by
    intro k; fin_cases k
    · exact hAL0
    · exact isLeftCanonical_smul_herm (1 / Real.sqrt 2) (1 / Real.sqrt 2)
        pauliX pauliX_herm' pauliX_sq'
        (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hAA : ∀ k, IsLeftCanonical (AA k) := by
    intro k; fin_cases k
    · exact isLeftCanonical_smul_herm (Real.sqrt 3 / 2) (1 / 2)
        pauliX pauliX_herm' pauliX_sq'
        (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    · exact isLeftCanonical_smul_herm (2 / Real.sqrt 5) (1 / Real.sqrt 5)
        pauliZ pauliZ_herm' pauliZ_sq'
        (by rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hBR1 : IsRightCanonical BR1 := by
    rw [isRightCanonical_iff, Fin.sum_univ_two]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [BR1, h10]
  have hBR : ∀ k, IsRightCanonical (BR k) := by
    intro k; fin_cases k
    · exact isRightCanonical_smul_herm (1 / Real.sqrt 2) (1 / Real.sqrt 2)
        pauliZ pauliZ_herm' pauliZ_sq'
        (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    · exact hBR1
  refine ⟨dL, dA, dR, hdL0, hdL2, hdA0, hdA2, hdR0, hdR2, AL, AA, BR, Λ,
    hAL, hAA, hBR, ?_⟩
  dsimp only
  let VL : Matrix (Fin 2 → Fin 2) (Fin 2) ℂ :=
    (mpsLeftIsometry 2 2 dL hdL0 AL).submatrix id (Fin.cast hdL2.symm)
  let VR : Matrix (Fin 2 → Fin 2) (Fin 2) ℂ :=
    (mpsRightIsometry 2 2 dR hdR2 BR).submatrix id (Fin.cast hdR0.symm)
  let MA : (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun sA ↦
    (mpsChainProd 2 2 dA AA sA).submatrix (Fin.cast hdA0.symm) (Fin.cast hdA2.symm)
  let ρ := pureBipartiteState (mpsKetBipartite VL MA Λ VR)
  have hVL : VLᴴ * VL = 1 := by
    change (mpsLeftIsometry 2 2 dL hdL0 AL)ᴴ * mpsLeftIsometry 2 2 dL hdL0 AL = 1
    exact conjTranspose_mul_self_mpsLeftIsometry 2 2 dL hdL0 AL hAL
  have hVR : VRᴴ * VR = 1 := by
    change (mpsRightIsometry 2 2 dR hdR2 BR)ᴴ * mpsRightIsometry 2 2 dR hdR2 BR = 1
    exact conjTranspose_mul_self_mpsRightIsometry 2 2 dR hdR2 BR hBR
  have hMA_eval : ∀ sA : Fin 2 → Fin 2, MA sA = AA0 (sA 0) * AA1 (sA 1) := by
    intro sA
    change ((AA0 (sA 0) * (AA1 (sA 1) * (1 : Matrix (Fin 2) (Fin 2) ℂ))).submatrix
      (Fin.cast rfl) (Fin.cast rfl)).submatrix (Fin.cast hdA0.symm) (Fin.cast hdA2.symm) =
      AA0 (sA 0) * AA1 (sA 1)
    rw [Matrix.mul_one]; rfl
  have hT_eval := witness_segmentTransferMatrix_eval AA0 AA1
    (by simp [AA0]) (by simp [AA0]) (by simp [AA1]) (by simp [AA1]) MA hMA_eval
  let dC : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) then 3 / 5 else if p = (1, 1) then 3 / 20
    else if p = (0, 1) then 1 / 5 else 1 / 20
  let dPT : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) then 9 / 20 else if p = (1, 1) then 3 / 10
    else if p = (0, 1) then 7 / 20 else -1 / 10
  have hC_diag : compressedReducedDensity MA Λ =
      witnessBellBasisU * Matrix.diagonal (RCLike.ofReal ∘ dC : Fin 2 × Fin 2 → ℂ) *
        witnessBellBasisUᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [compressedReducedDensity_apply, hT_eval, witness_conj_diag_apply, sum_prod_fin2]
    simp only [Matrix.of_apply, bellEntry, Λ, dC]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp <;> ring_nf
  have hPT_diag : compressedPartialTranspose MA Λ =
      witnessBellBasisU * Matrix.diagonal (RCLike.ofReal ∘ dPT : Fin 2 × Fin 2 → ℂ) *
        witnessBellBasisUᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [compressedPartialTranspose_apply, hT_eval, witness_conj_diag_apply, sum_prod_fin2]
    simp only [Matrix.of_apply, bellEntry, Λ, dPT]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp <;> ring_nf
  have hC_tr : (compressedReducedDensity MA Λ).trace = 1 := by
    rw [hC_diag, Matrix.trace_conj_of_conjTranspose_mul_self witnessBellBasisU_conjTranspose_mul,
      Matrix.trace_diagonal, sum_prod_fin2]
    simp [dC]; norm_num
  have hW : (VL ⊗ₖ VR)ᴴ * (VL ⊗ₖ VR) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVL, hVR,
      Matrix.one_kronecker_one]
  have hρ_dm : ρ.IsDensityMatrix := by
    refine isDensityMatrix_pureBipartiteState ?_
    rw [← partialTraceRight_pureBipartiteState]
    change (Matrix.partialTraceRight ρ).trace = 1
    rw [partialTraceRight_pureBipartiteState_mpsKetBipartite,
      Matrix.trace_conj_of_conjTranspose_mul_self hW, hC_tr]
  obtain ⟨hS_R, hS_L⟩ := vonNeumannEntropy_mps_compression hVL MA Λ hVR
  have hS_pos : 0 < (compressedReducedDensity MA Λ).vonNeumannEntropy := by
    rw [hC_diag,
      Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self witnessBellBasisU_conjTranspose_mul,
      Matrix.vonNeumannEntropy_def, cfc_diagonal_ofReal', Matrix.trace_diagonal, sum_prod_fin2]
    simp only [Function.comp_apply, RCLike.ofReal_re, dC, map_add]
    refine add_pos (add_pos ?_ ?_) (add_pos ?_ ?_) <;>
      exact negMulLog_pos_of_mem_Ioo (by norm_num) (by norm_num)
  have hPT_tn : (compressedPartialTranspose MA Λ).traceNorm = 6 / 5 := by
    let Uunit : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
      ⟨witnessBellBasisU, Matrix.mem_unitaryGroup_iff.mpr witnessBellBasisU_mul_conjTranspose⟩
    rw [hPT_diag]
    change ((Uunit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ dPT : Fin 2 × Fin 2 → ℂ) *
      ((star Uunit : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).traceNorm = 6 / 5
    rw [Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul, Matrix.traceNorm_diagonal,
      sum_prod_fin2]
    simp [dPT]; norm_num
  have hNeg : negativity (Matrix.partialTraceRight ρ) = 1 / 10 := by
    rw [negativity_mps_compression hVL MA Λ hVR, negativity_def,
      ← compressedPartialTranspose_eq_partialTransposeRight, hPT_tn, hC_tr]
    norm_num
  have hLogNeg : logNegativity (Matrix.partialTraceRight ρ) = Real.log (6 / 5) := by
    obtain ⟨hln1, hln2⟩ := logNegativity_mps_compression hVL MA Λ hVR
    rw [hln1, hln2, hPT_tn]
  refine ⟨hVL, hVR, hρ_dm, hS_R, hS_L, hS_R ▸ hS_pos, hNeg, by linarith, hLogNeg, ?_⟩
  rw [hLogNeg]
  exact Real.log_pos (by norm_num)

end MPSTripartiteCompression

end Papers.arxiv_2204_03601

end

end
