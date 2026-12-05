module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.KalmanCanonicalForm

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Transformed Kalman System Parameters and Back-Action Evasion Equivalences

Formalizes Theorems 6.2 and 6.3 and Remark 6.1 in Subsection 6.1 of Guofeng Zhang and Zhiyuan Dong,
*"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms: the
zero-block characterization of the transformed Hamiltonian matrix $\tilde{\mathbb{H}}$ and coupling
matrix $\tilde{\Lambda}$ in the quantum Kalman canonical form, and the frequency-domain back-action
evasion (BAE) measurement equivalences.

## Main declarations
- `kalmanSysH`, `kalmanCanonicalForm_H_and_quadLambda`, `kalmanLambdaCo_eq_fromBlocks`,
  `kalmanLambdaH_eq_fromRows`.
- `quadQInProj`, `quadPInProj`, `quadQOutProj`, `quadPOutProj`,
  `quadTransferMatrix_eq_co_of_kalmanCanonicalForm`, `isBAEMeasurement_pIn_qOut_iff`,
  `isBAEMeasurement_qIn_pOut_iff`.

## Source correspondence
- Subsection 6.1, Theorem 6.2 and Remark 6.1 (Eqs. `R`–`Gamma_h`, lines 2153–2221):
  `kalmanSysH`, `kalmanCanonicalForm_H_and_quadLambda`, `kalmanLambdaCo_eq_fromBlocks`,
  `kalmanLambdaH_eq_fromRows`.
- Subsection 6.1, Theorem 6.3 (`\label{thm:BAE}`, Eqs. `temp9`, `temp9b`, lines 2227–2274):
  `quadQInProj`, `quadPInProj`, `quadQOutProj`, `quadPOutProj`,
  `quadTransferMatrix_eq_co_of_kalmanCanonicalForm`, `isBAEMeasurement_pIn_qOut_iff`,
  `isBAEMeasurement_qIn_pOut_iff`.

## Formalization notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix Filter Topology
open scoped Matrix

private lemma map_ofReal_inj {m n : Type*} :
    Function.Injective (fun M : Matrix m n ℝ ↦ M.map Complex.ofReal) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)

private lemma map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, map_ofReal_mul, ih, pow_succ]

private lemma realJSymp_apply_val {ι : Type*} [DecidableEq ι] (a b : ι ⊕ ι) :
    realJSymp ι a b = match a, b with
      | .inl i, .inr j => if i = j then (1 : ℝ) else 0
      | .inr i, .inl j => if i = j then (-1 : ℝ) else 0 | _, _ => 0 := by
  rcases a with i | i <;> rcases b with j | j <;> by_cases h : i = j <;> simp [realJSymp_def, h]

private lemma pow_mem_kalmanReachableCoord {κ : Type*} {n₃ n₁ n₂ : ℕ}
    {A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {B : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hF : IsKalmanForm A B C) (k : ℕ) {z : KalmanIdx n₃ n₁ n₂ → ℝ}
    (hz : z ∈ kalmanReachableCoordSubmodule n₃ n₁ n₂) :
    (A ^ k) *ᵥ z ∈ kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
      (fun x ↦ ((A ^ k) *ᵥ z) (.inr (.inl x))) =
        (kalmanBlockAco A ^ k) *ᵥ fun x ↦ z (.inr (.inl x)) := by
  induction k with
  | zero => exact ⟨by simpa using hz, by simp⟩
  | succ m ih =>
    rcases ih with ⟨⟨hm1, hm2⟩, hmco⟩
    rw [pow_succ', ← mulVec_mulVec]; generalize hw : A ^ m *ᵥ z = w at hm1 hm2 hmco ⊢
    refine ⟨⟨fun i ↦ ?_, fun y ↦ ?_⟩, ?_⟩
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.1, hF.2.1, hm1, hm2]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hm1,
        hm2]
    · ext x; rw [pow_succ', ← mulVec_mulVec, ← hmco]
      simp [kalmanBlockAco_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.2.2.2.1, hm1,
        hm2]

private lemma mulVec_C_eq_co {κ : Type*} {n₃ n₁ n₂ : ℕ}
    (C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ) (hCq : ∀ y j, C y (.inl (.inl j)) = 0)
    (hCcb : ∀ y z, C y (.inr (.inr z)) = 0) {w : KalmanIdx n₃ n₁ n₂ → ℝ}
    (hp : ∀ i, w (.inl (.inr i)) = 0) :
    C *ᵥ w = kalmanBlockCco C *ᵥ fun x ↦ w (.inr (.inl x)) := by
  ext y; simp [kalmanBlockCco_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hCq, hCcb, hp]

private lemma conj_pow {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {A' : Matrix β β ℝ} {T : Matrix α β ℝ} {Tinv : Matrix β α ℝ}
    (hR : T * Tinv = 1) (hA : Tinv * A * T = A') (k : ℕ) : A ^ k * T = T * A' ^ k := by
  have hAT : A * T = T * A' := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc, ← pow_succ']

/-! ### Transformed System Parameters $\tilde{\mathbb{H}}$ and $\tilde{\Lambda}$ -/

/-- Canonical symmetric block Hamiltonian matrix $\tilde{\mathbb{H}}$ corresponding to the quantum
Kalman canonical form. -/
def kalmanSysH {n₃ n₁ n₂ : ℕ} (Hh12 Hh22 : Matrix (Fin n₃) (Fin n₃) ℝ)
    (H12 : Matrix (Fin n₃) (Fin n₁ ⊕ Fin n₁) ℝ) (H13 : Matrix (Fin n₃) (Fin n₂ ⊕ Fin n₂) ℝ)
    (Hco : Matrix (Fin n₁ ⊕ Fin n₁) (Fin n₁ ⊕ Fin n₁) ℝ)
    (Hcb : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℝ) :
    Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ :=
  fromBlocks (fromBlocks 0 Hh12 Hh12ᵀ Hh22) (fromBlocks 0 0 H12 H13)
    (fromBlocks 0 H12ᵀ 0 H13ᵀ) (fromBlocks Hco 0 0 Hcb)

/-- Exact zero-block characterization of $\tilde{\mathbb{H}} = \mathbb{T}^\top \mathbb{H}
\mathbb{T}$ and $\tilde{\Lambda} = \Lambda \mathbb{T}$ in any quantum Kalman canonical form
with $S = I_\kappa$. -/
theorem kalmanCanonicalForm_H_and_quadLambda {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (B : BosonicSLH ι κ μ) (hS : B.S = 1)
    {n₃ n₁ n₂ : ℕ} {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Abar : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hF : IsKalmanForm Abar Bbar Cbar)
    (hA : blockSharpAdjoint T * realSysA B.toQuadratureSLH * T = Abar)
    (hB : blockSharpAdjoint T * realSysB B.toQuadratureSLH = Bbar)
    (hC : B.toQuadratureSLH.C * T = Cbar) :
    let P := B.toQuadratureSLH; let Htilde := Tᵀ * P.H * T
    let Ltilde := quadLambda B * T.map Complex.ofReal
    let Ah22 := Matrix.of fun i j ↦ Abar (.inl (.inr i)) (.inl (.inr j))
    let Hco := Matrix.of fun x x' ↦ Htilde (.inr (.inl x)) (.inr (.inl x'))
    let Ch := Matrix.of fun y j ↦ Cbar y (.inl (.inr j))
    let Cco := kalmanBlockCco Cbar
    (∃ (Hh22 : Matrix (Fin n₃) (Fin n₃) ℝ) (H12 : Matrix (Fin n₃) (Fin n₁ ⊕ Fin n₁) ℝ)
        (H13 : Matrix (Fin n₃) (Fin n₂ ⊕ Fin n₂) ℝ)
        (Hcb : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℝ),
      Hh22ᵀ = Hh22 ∧ Hcoᵀ = Hco ∧ Hcbᵀ = Hcb ∧ Htilde = kalmanSysH (-Ah22) Hh22 H12 H13 Hco Hcb ∧
        kalmanBlockAco Abar =
          realJSymp (Fin n₁) * Hco - (1 / 2 : ℝ) • (realSharpAdjoint Cco * Cco) ∧
        kalmanBlockBco Bbar = -realSharpAdjoint Cco) ∧
      fromRows Ltilde (conjMat Ltilde) =
        fromCols (fromCols 0 ((quadratureUnitary κ)ᴴ * Ch.map Complex.ofReal))
          (fromCols ((quadratureUnitary κ)ᴴ * Cco.map Complex.ofReal) 0) := by
  intro P Htilde Ltilde Ah22 Hco Ch Cco
  have hD : P.D = 1 := map_ofReal_inj <| by
    dsimp only; rw [map_ofReal_toQuadratureSLH_D, quadD_eq_fromBlocks, hS]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]
  have hHsymm : Htildeᵀ = Htilde := by simp [Htilde, transpose_mul, P.hH, Matrix.mul_assoc]
  have hCq := hF.2.2.2.2.2.2.2.2.2.1; have hCcb := hF.2.2.2.2.2.2.2.2.2.2
  let CbarSharp := -blockJSymp n₃ n₁ n₂ * Cbarᵀ * realJSymp κ
  have hT_Csharp : blockSharpAdjoint T * realSharpAdjoint P.C = CbarSharp := by
    calc blockSharpAdjoint T * realSharpAdjoint P.C
      _ = blockJSymp n₃ n₁ n₂ * (Tᵀ * (realJSymp ι * realJSymp ι) * P.Cᵀ) * realJSymp κ := by
          simp only [blockSharpAdjoint_def, realSharpAdjoint_def, Matrix.mul_neg, Matrix.neg_mul,
            neg_neg, Matrix.mul_assoc]
      _ = CbarSharp := by
          rw [realJSymp_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
            ← transpose_mul, hC]
          simp only [CbarSharp, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hCsharp_blocks : CbarSharp =
      fromRows (fromRows (-Chᵀ * realJSymp κ) 0) (fromRows (realSharpAdjoint Cco) 0) := by
    ext ((i | i) | (x | y)) u
    · simp only [CbarSharp, blockJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, realJSymp_apply_val (ι := Fin n₃),
        Matrix.zero_apply, transpose_apply, fromRows_apply_inl, zero_mul, Finset.sum_const_zero,
        zero_add, add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        neg_mul, Finset.sum_neg_distrib, Ch]; rfl
    · simp only [CbarSharp, blockJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, realJSymp_apply_val (ι := Fin n₃),
        Matrix.zero_apply, transpose_apply, fromRows_apply_inl, fromRows_apply_inr, hCq, neg_zero,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [CbarSharp, blockJSymp_def, realSharpAdjoint_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, transpose_apply,
        fromRows_apply_inl, fromRows_apply_inr, neg_zero, zero_mul, Finset.sum_const_zero, zero_add,
        add_zero, Cco, kalmanBlockCco_def, Matrix.of_apply]
    · simp only [CbarSharp, blockJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.neg_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        transpose_apply, fromRows_apply_inr, hCcb, neg_zero, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]
  have hA_decomp : Abar = blockJSymp n₃ n₁ n₂ * Htilde - (1 / 2 : ℝ) • (CbarSharp * Cbar) := by
    have hTJ : blockSharpAdjoint T * realJSymp ι = blockJSymp n₃ n₁ n₂ * Tᵀ := by
      simp [blockSharpAdjoint_def, Matrix.mul_assoc]
    calc Abar = blockSharpAdjoint T * (realJSymp ι * P.H - (1 / 2 : ℝ) •
            (realSharpAdjoint P.C * P.C)) * T := by rw [← hA, realSysA_def]
      _ = (blockSharpAdjoint T * realJSymp ι) * P.H * T -
            (1 / 2 : ℝ) • ((blockSharpAdjoint T * realSharpAdjoint P.C) * (P.C * T)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = blockJSymp n₃ n₁ n₂ * Htilde - (1 / 2 : ℝ) • (CbarSharp * Cbar) := by
          rw [hTJ, hT_Csharp, hC]; simp only [Htilde, Matrix.mul_assoc]
  have hJH : blockJSymp n₃ n₁ n₂ * Htilde = Abar + (1 / 2 : ℝ) • (CbarSharp * Cbar) :=
    eq_add_of_sub_eq hA_decomp.symm
  have hH_formula : Htilde = -blockJSymp n₃ n₁ n₂ * (Abar + (1 / 2 : ℝ) • (CbarSharp * Cbar)) := by
    rw [← hJH, ← Matrix.mul_assoc, Matrix.neg_mul, blockJSymp_mul_self, neg_neg, Matrix.one_mul]
  have hBco : kalmanBlockBco Bbar = -realSharpAdjoint Cco := by
    have hB' : Bbar = -CbarSharp := by
      rw [← hB, realSysB_def, hD, Matrix.mul_one, Matrix.mul_neg, hT_Csharp]
    ext x u; simpa [kalmanBlockBco_def, hCsharp_blocks] using
      congr_fun (congr_fun hB' (.inr (.inl x))) u
  constructor
  · have hcol_zero (i : Fin n₃) (col : KalmanIdx n₃ n₁ n₂) :
        Htilde (.inl (.inl i)) col = match col with | .inl (.inr j) => -Ah22 i j | _ => 0 := by
      have hLHS : Htilde (.inl (.inl i)) col =
          -(blockJSymp n₃ n₁ n₂ * Htilde) (.inl (.inr i)) col := by
        simp [blockJSymp_def, realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply]
      rw [hLHS, hJH, Matrix.add_apply, Matrix.smul_apply,
        show (CbarSharp * Cbar) (.inl (.inr i)) col = 0 by simp [hCsharp_blocks, Matrix.mul_apply],
        smul_zero, add_zero]
      rcases col with (j | j) | (x | y) <;> simp [Ah22, hF.1, hF.2.1, hF.2.2.1]
    have hrow_zero (row : KalmanIdx n₃ n₁ n₂) (j : Fin n₃) :
        Htilde row (.inl (.inl j)) = match row with | .inl (.inr i) => -Ah22ᵀ i j | _ => 0 := by
      rw [show Htilde row (.inl (.inl j)) = Htilde (.inl (.inl j)) row by
        simpa [transpose_apply] using congr_fun (congr_fun hHsymm (.inl (.inl j))) row, hcol_zero]
      rcases row with (i | i) | (x | y) <;> simp [transpose_apply]
    have hco_cb (x : Fin n₁ ⊕ Fin n₁) (y : Fin n₂ ⊕ Fin n₂) :
        Htilde (.inr (.inl x)) (.inr (.inr y)) = 0 := by
      have hmul (x' : Fin n₁ ⊕ Fin n₁) :
          (Abar + (1 / 2 : ℝ) • (CbarSharp * Cbar)) (.inr (.inl x')) (.inr (.inr y)) = 0 := by
        rw [Matrix.add_apply, Matrix.smul_apply, hF.2.2.2.2.1 x' y, zero_add]
        simp [Matrix.mul_apply, hCcb]
      rw [hH_formula]
      generalize hM : Abar + (1 / 2 : ℝ) • (CbarSharp * Cbar) = M at hmul ⊢
      rcases x with x | x <;>
        simp [blockJSymp_def, realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, hmul]
    let Hh22 := Matrix.of fun i j ↦ Htilde (.inl (.inr i)) (.inl (.inr j))
    let H12 := Matrix.of fun i x ↦ Htilde (.inl (.inr i)) (.inr (.inl x))
    let H13 := Matrix.of fun i y ↦ Htilde (.inl (.inr i)) (.inr (.inr y))
    let Hcb := Matrix.of fun y y' ↦ Htilde (.inr (.inr y)) (.inr (.inr y'))
    refine ⟨Hh22, H12, H13, Hcb,
      by ext i j; simpa [Hh22, transpose_apply] using
        congr_fun (congr_fun hHsymm (.inl (.inr i))) (.inl (.inr j)),
      by ext x x'; simpa [Hco, transpose_apply] using
        congr_fun (congr_fun hHsymm (.inr (.inl x))) (.inr (.inl x')),
      by ext y y'; simpa [Hcb, transpose_apply] using
        congr_fun (congr_fun hHsymm (.inr (.inr y))) (.inr (.inr y')), ?_, ?_, hBco⟩
    · ext ((i | i) | (x | y)) ((j | j) | (x' | y'))
      · exact hcol_zero i (.inl (.inl j))
      · exact hcol_zero i (.inl (.inr j))
      · exact hcol_zero i (.inr (.inl x'))
      · exact hcol_zero i (.inr (.inr y'))
      · exact hrow_zero (.inl (.inr i)) j
      · rfl
      · rfl
      · rfl
      · exact hrow_zero (.inr (.inl x)) j
      · simpa [kalmanSysH, H12, transpose_apply] using
          congr_fun (congr_fun hHsymm (.inl (.inr j))) (.inr (.inl x))
      · rfl
      · exact hco_cb x y'
      · exact hrow_zero (.inr (.inr y)) j
      · simpa [kalmanSysH, H13, transpose_apply] using
          congr_fun (congr_fun hHsymm (.inl (.inr j))) (.inr (.inr y))
      · have hsym : Htilde (.inr (.inr y)) (.inr (.inl x')) =
            Htilde (.inr (.inl x')) (.inr (.inr y)) := by
          simpa [transpose_apply] using
            congr_fun (congr_fun hHsymm (.inr (.inl x'))) (.inr (.inr y))
        rw [hsym]; exact hco_cb x' y
      · rfl
    · ext x x'
      have h1 : (blockJSymp n₃ n₁ n₂ * Htilde) (.inr (.inl x)) (.inr (.inl x')) =
          (realJSymp (Fin n₁) * Hco) x x' := by
        simp only [blockJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, Hco, Matrix.of_apply]
      have h2 : (CbarSharp * Cbar) (.inr (.inl x)) (.inr (.inl x')) =
          (realSharpAdjoint Cco * Cco) x x' := by
        simp only [hCsharp_blocks, Matrix.mul_apply, fromRows_apply_inr, fromRows_apply_inl,
          Cco, kalmanBlockCco_def, Matrix.of_apply]
      change Abar (.inr (.inl x)) (.inr (.inl x')) = _
      rw [hA_decomp, Matrix.sub_apply, Matrix.smul_apply, h1, h2]; rfl
  · have hLrows : fromRows Ltilde (conjMat Ltilde) =
        (quadratureUnitary κ)ᴴ * (P.C * T).map Complex.ofReal := by
      have h1 : fromRows Ltilde (conjMat Ltilde) =
          fromRows (quadLambda B) (conjMat (quadLambda B)) * T.map Complex.ofReal := by
        have hTconj : conjMat (T.map Complex.ofReal) = T.map Complex.ofReal := by ext; simp
        ext (y | y) idx <;> simp [Ltilde, conjMat_mul, hTconj]
      rw [h1, ← conjTranspose_quadratureUnitary_mul_cancel (fromRows (quadLambda B) (conjMat _)),
        ← quadC_eq_quadratureUnitary_mul_fromRows_quadLambda, ← map_ofReal_toQuadratureSLH_C,
        Matrix.mul_assoc, ← map_ofReal_mul]
    rw [hLrows, hC]
    ext (y | y) ((j | j) | (x | z)) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, hCq, hCcb, Ch, Cco, kalmanBlockCco_def]

/-- Doubled-row conjugate block structure of $\Lambda_{co} = V_\kappa^\dagger C_{co}$. -/
theorem kalmanLambdaCo_eq_fromBlocks {κ : Type*} [Fintype κ] [DecidableEq κ] {n₁ : ℕ}
    (Cco : Matrix (κ ⊕ κ) (Fin n₁ ⊕ Fin n₁) ℝ) :
    let Lco := (quadratureUnitary κ)ᴴ * Cco.map Complex.ofReal
    Lco = fromBlocks Lco.toBlocks₁₁ Lco.toBlocks₁₂
      (conjMat Lco.toBlocks₁₁) (conjMat Lco.toBlocks₁₂) := by
  intro Lco
  have hconj : conjMat Lco = swapDiag κ * Lco := by
    rw [conjMat_mul, show conjMat (Cco.map Complex.ofReal) = Cco.map Complex.ofReal by ext; simp,
      ← swapDiag_mul_conjTranspose_quadratureUnitary, Matrix.mul_assoc]
  ext (i | i) (j | j)
  · rfl
  · rfl
  · simpa [swapDiag_def, Matrix.mul_apply, Matrix.one_apply, Matrix.toBlocks₁₁] using
      (congr_fun (congr_fun hconj (.inl i)) (.inl j)).symm
  · simpa [swapDiag_def, Matrix.mul_apply, Matrix.one_apply, Matrix.toBlocks₁₂] using
      (congr_fun (congr_fun hconj (.inl i)) (.inr j)).symm

/-- Doubled-row conjugate structure of $\Lambda_h = V_\kappa^\dagger C_h$. -/
theorem kalmanLambdaH_eq_fromRows {κ : Type*} [Fintype κ] [DecidableEq κ] {n₃ : ℕ}
    (Ch : Matrix (κ ⊕ κ) (Fin n₃) ℝ) :
    let Lh := (quadratureUnitary κ)ᴴ * Ch.map Complex.ofReal
    Lh = fromRows Lh.toRows₁ (conjMat Lh.toRows₁) := by
  intro Lh
  have hconj : conjMat Lh = swapDiag κ * Lh := by
    rw [conjMat_mul, show conjMat (Ch.map Complex.ofReal) = Ch.map Complex.ofReal by ext; simp,
      ← swapDiag_mul_conjTranspose_quadratureUnitary, Matrix.mul_assoc]
  ext (i | i) j
  · rfl
  · simpa [swapDiag_def, Matrix.mul_apply, Matrix.one_apply, Matrix.toRows₁] using
      (congr_fun (congr_fun hconj (.inl i)) j).symm

/-! ### Back-Action Evasion (BAE) Measurement Equivalences -/
section BAEMeasurements

/-- Input inclusion selecting $\mathbf{q}_{\mathrm{in}} \mapsto [\mathbf{q}_{\mathrm{in}}; 0]$. -/
def quadQInProj (κ : Type*) [DecidableEq κ] : Matrix (κ ⊕ κ) κ ℝ := fromRows 1 0

/-- Input inclusion selecting $\mathbf{p}_{\mathrm{in}} \mapsto [0; \mathbf{p}_{\mathrm{in}}]$. -/
def quadPInProj (κ : Type*) [DecidableEq κ] : Matrix (κ ⊕ κ) κ ℝ := fromRows 0 1

/-- Output projection extracting $\mathbf{q}_{\mathrm{out}}$ from $[\mathbf{q}_{\mathrm{out}};
\mathbf{p}_{\mathrm{out}}]$. -/
def quadQOutProj (κ : Type*) [DecidableEq κ] : Matrix κ (κ ⊕ κ) ℝ := fromCols 1 0

/-- Output projection extracting $\mathbf{p}_{\mathrm{out}}$ from $[\mathbf{q}_{\mathrm{out}};
\mathbf{p}_{\mathrm{out}}]$. -/
def quadPOutProj (κ : Type*) [DecidableEq κ] : Matrix κ (κ ⊕ κ) ℝ := fromCols 0 1

/-- Reduction of the full quadrature transfer matrix to the controllable/observable subsystem
whenever $s I - \mathbb{A}$ is invertible (matching `real_Kalman_ss_2`–`real_Kalman_io_2`). -/
theorem quadTransferMatrix_eq_co_of_kalmanCanonicalForm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : QuadratureSLH ι κ) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Abar : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hF : IsKalmanForm Abar Bbar Cbar) (hA : blockSharpAdjoint T * realSysA P * T = Abar)
    (hB : blockSharpAdjoint T * realSysB P = Bbar) (hC : P.C * T = Cbar) (s : ℂ)
    (hs : IsUnit (s • 1 - (realSysA P).map Complex.ofReal).det) :
    quadTransferMatrix (realSysA P) (realSysB P) P.C P.D s =
      P.D.map Complex.ofReal + (kalmanBlockCco Cbar).map Complex.ofReal *
        (s • 1 - (kalmanBlockAco Abar).map Complex.ofReal)⁻¹ *
          (kalmanBlockBco Bbar).map Complex.ofReal := by
  let Tc := T.map Complex.ofReal; let Tinv := (blockSharpAdjoint T).map Complex.ofReal
  have hL : Tinv * Tc = 1 := by
    rw [← map_ofReal_mul, hT.blockSharpAdjoint_mul_self]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hR : Tc * Tinv = 1 := by
    rw [← map_ofReal_mul, hT.mul_blockSharpAdjoint hcard]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hconj : Tinv * (s • 1 - (realSysA P).map Complex.ofReal) * Tc =
      s • 1 - Abar.map Complex.ofReal := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hL,
      ← map_ofReal_mul, ← map_ofReal_mul, hA]
  have hright_inv : (s • 1 - Abar.map Complex.ofReal) *
      (Tinv * (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ * Tc) = 1 := by
    rw [← hconj]
    calc (Tinv * (s • 1 - (realSysA P).map Complex.ofReal) * Tc) *
          (Tinv * (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ * Tc)
      _ = Tinv * ((s • 1 - (realSysA P).map Complex.ofReal) * (Tc * Tinv) *
            (s • 1 - (realSysA P).map Complex.ofReal)⁻¹) * Tc := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hR, Matrix.mul_one, Matrix.mul_nonsing_inv _ hs, Matrix.mul_one, hL]
  have hs_bar : IsUnit (s • 1 - Abar.map Complex.ofReal).det :=
    Matrix.isUnit_det_of_right_inverse hright_inv
  have hXbar : Cbar.map Complex.ofReal * (s • 1 - Abar.map Complex.ofReal)⁻¹ *
      Bbar.map Complex.ofReal = P.C.map Complex.ofReal *
        (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ * (realSysB P).map Complex.ofReal := by
    rw [inv_eq_right_inv hright_inv, ← hC, ← hB, map_ofReal_mul, map_ofReal_mul]
    calc (P.C.map Complex.ofReal * Tc) *
          (Tinv * (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ * Tc) *
            (Tinv * (realSysB P).map Complex.ofReal)
      _ = P.C.map Complex.ofReal * (Tc * Tinv) * (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ *
            (Tc * Tinv) * (realSysB P).map Complex.ofReal := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.mul_one, Matrix.mul_one]
  rw [quadTransferMatrix_def, ← hXbar]
  let Ah11 : Matrix (Fin n₃) (Fin n₃) ℝ := Matrix.of fun i j ↦ Abar (.inl (.inl i)) (.inl (.inl j))
  let Ah22 : Matrix (Fin n₃) (Fin n₃) ℝ := Matrix.of fun i j ↦ Abar (.inl (.inr i)) (.inl (.inr j))
  let Acb : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℝ :=
    Matrix.of fun y y' ↦ Abar (.inr (.inr y)) (.inr (.inr y'))
  let e := kalmanRearrangeEquiv n₃ n₁ n₂
  let Mr := (s • 1 - Abar.map Complex.ofReal).submatrix (e : _ → _) (e : _ → _)
  have hMr : Mr = fromBlocks (s • 1 - Ah11.map Complex.ofReal)
        (Matrix.of fun i r ↦ (s • 1 - Abar.map Complex.ofReal) (.inl (.inl i)) (e (.inr r))) 0
        (fromBlocks (s • 1 - (kalmanBlockAco Abar).map Complex.ofReal)
          (Matrix.of fun x r ↦
            (s • 1 - Abar.map Complex.ofReal) (.inr (.inl x)) (e (.inr (.inr r))))
          0 (fromBlocks (s • 1 - Acb.map Complex.ofReal)
            (Matrix.of fun y j ↦ (s • 1 - Abar.map Complex.ofReal) (.inr (.inr y)) (.inl (.inr j)))
            0 (s • 1 - Ah22.map Complex.ofReal))) := by
    ext (i | (x | (y | i))) (j | (x' | (y' | j))) <;>
      simp only [Mr, e, kalmanRearrangeEquiv_apply, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.of_apply, Ah11, Ah22, Acb, kalmanBlockAco_def, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, smul_zero, zero_sub, hF.1, hF.2.1, hF.2.2.1,
        hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, Complex.ofReal_zero, neg_zero]
  have hMr_det : IsUnit Mr.det := by
    change IsUnit ((s • 1 - Abar.map Complex.ofReal).reindex e.symm e.symm).det
    rw [Matrix.det_reindex_self]; exact hs_bar
  rw [hMr, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at hMr_det
  rcases hMr_det with ⟨_, hs_co, hs_cb, hs_ph⟩
  let X : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℂ :=
    (s • 1 - Abar.map Complex.ofReal)⁻¹ * Bbar.map Complex.ofReal
  have hMX : (s • 1 - Abar.map Complex.ofReal) * X = Bbar.map Complex.ofReal := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hs_bar, Matrix.one_mul]
  have hph : ∀ i u, X (.inl (.inr i)) u = 0 := by
    have h0 : (s • 1 - Ah22.map Complex.ofReal) *
        Matrix.of (fun i u ↦ X (.inl (.inr i)) u) = 0 := by
      ext i u; have h := congr_fun (congr_fun hMX (.inl (.inr i))) u
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
        smul_zero, zero_sub, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2.2.2.2.1, Complex.ofReal_zero,
        neg_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Ah22, Matrix.of_apply,
        Matrix.zero_apply] at h ⊢
      exact h
    have h1 := congrArg ((s • 1 - Ah22.map Complex.ofReal)⁻¹ * ·) h0
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs_ph, Matrix.one_mul, Matrix.mul_zero] at h1
    exact fun i u ↦ congr_fun (congr_fun h1 i) u
  have hcb : ∀ y u, X (.inr (.inr y)) u = 0 := by
    have h0 : (s • 1 - Acb.map Complex.ofReal) * Matrix.of (fun y u ↦ X (.inr (.inr y)) u) = 0 := by
      ext y u; have h := congr_fun (congr_fun hMX (.inr (.inr y))) u
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
        smul_zero, zero_sub, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1,
        Complex.ofReal_zero, neg_zero, zero_mul, mul_zero, hph, Finset.sum_const_zero, zero_add,
        add_zero, Acb, Matrix.of_apply, Matrix.zero_apply] at h ⊢
      exact h
    have h1 := congrArg ((s • 1 - Acb.map Complex.ofReal)⁻¹ * ·) h0
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs_cb, Matrix.one_mul, Matrix.mul_zero] at h1
    exact fun y u ↦ congr_fun (congr_fun h1 y) u
  have hco_eq : (s • 1 - (kalmanBlockAco Abar).map Complex.ofReal) *
      (Matrix.of fun x u ↦ X (.inr (.inl x)) u) = (kalmanBlockBco Bbar).map Complex.ofReal := by
    ext x u; have h := congr_fun (congr_fun hMX (.inr (.inl x))) u
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
      smul_zero, zero_sub, hF.2.2.2.1, hF.2.2.2.2.1, Complex.ofReal_zero, neg_zero, zero_mul,
      mul_zero, hph, hcb, Finset.sum_const_zero, zero_add, add_zero, kalmanBlockAco_def,
      kalmanBlockBco_def, Matrix.of_apply] at h ⊢
    exact h
  have hXco : (Matrix.of fun x u ↦ X (.inr (.inl x)) u) =
      (s • 1 - (kalmanBlockAco Abar).map Complex.ofReal)⁻¹ *
        (kalmanBlockBco Bbar).map Complex.ofReal := by
    have h0 := congrArg ((s • 1 - (kalmanBlockAco Abar).map Complex.ofReal)⁻¹ * ·) hco_eq
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs_co, Matrix.one_mul] at h0
  have hCX : Cbar.map Complex.ofReal * X =
      (kalmanBlockCco Cbar).map Complex.ofReal * Matrix.of fun x u ↦ X (.inr (.inl x)) u := by
    ext y u; simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
      hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2, Complex.ofReal_zero, zero_mul, mul_zero, hph,
      Finset.sum_const_zero, zero_add, add_zero, kalmanBlockCco_def, Matrix.of_apply]
  rw [Matrix.mul_assoc, show (s • 1 - Abar.map Complex.ofReal)⁻¹ * Bbar.map Complex.ofReal = X
    from rfl, hCX, hXco, Matrix.mul_assoc]

private lemma forall_mul_pow_mul_eq_zero_iff_resolvent {α m n : Type*} [Fintype α] [DecidableEq α]
    (M₁ : Matrix m α ℂ) (A : Matrix α α ℂ) (M₂ : Matrix α n ℂ) :
    (∀ k : ℕ, M₁ * A ^ k * M₂ = 0) ↔ ∀ s : ℂ, M₁ * (s • 1 - A)⁻¹ * M₂ = 0 := by
  constructor
  · intro hk s; let X := s • 1 - A
    by_cases hX : IsUnit X.det
    · have hpol (k : ℕ) : ∀ r : ℕ, M₁ * A ^ r * X ^ k * M₂ = 0 := by
        induction k with
        | zero => intro r; simpa using hk r
        | succ k ih =>
          intro r
          have hmul : A ^ r * X ^ (k + 1) = s • (A ^ r * X ^ k) - A ^ (r + 1) * X ^ k := by
            rw [pow_succ', ← Matrix.mul_assoc (A ^ r), show X = s • 1 - A from rfl, Matrix.mul_sub,
              Matrix.mul_smul, Matrix.mul_one, ← pow_succ]; simp [Matrix.sub_mul]
          rw [Matrix.mul_assoc M₁ (A ^ r), hmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, ← Matrix.mul_assoc M₁ (A ^ r), ih r, smul_zero, zero_sub,
            ← Matrix.mul_assoc M₁ (A ^ (r + 1)), ih (r + 1), neg_zero]
      have hq (q : Polynomial ℂ) : M₁ * Polynomial.aeval X q * M₂ = 0 :=
        q.induction_on (fun a ↦ by
            rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one]
            have h0 := hk 0; simp only [pow_zero, Matrix.mul_one] at h0; rw [h0, smul_zero])
          (fun _ _ h₁ h₂ ↦ by simp only [map_add, Matrix.mul_add, Matrix.add_mul, h₁, h₂, add_zero])
          fun k a _ ↦ by
            rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow,
              Polynomial.aeval_X, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
            have hk1 := hpol (k + 1) 0; simp only [pow_zero, Matrix.mul_one] at hk1
            rw [hk1, smul_zero]
      have hc0 : X.charpoly.coeff 0 ≠ 0 := fun h0 ↦
        hX.ne_zero (by rw [X.det_eq_sign_charpoly_coeff, h0, mul_zero])
      have hdiv : Polynomial.aeval X X.charpoly.divX * X =
          (-X.charpoly.coeff 0) • (1 : Matrix α α ℂ) := by
        have hae := congrArg (Polynomial.aeval X) (Polynomial.divX_mul_X_add X.charpoly)
        rw [map_add, map_mul, Polynomial.aeval_X, Matrix.aeval_self_charpoly, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, add_eq_zero_iff_eq_neg] at hae; simpa [neg_smul] using hae
      have hXinv : X⁻¹ = (-(X.charpoly.coeff 0))⁻¹ • Polynomial.aeval X X.charpoly.divX :=
        inv_eq_left_inv (by rw [Matrix.smul_mul, hdiv, smul_smul,
          inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul])
      rw [show (s • 1 - A)⁻¹ = X⁻¹ from rfl, hXinv, Matrix.mul_smul, Matrix.smul_mul,
        hq X.charpoly.divX, smul_zero]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hX, Matrix.mul_zero, Matrix.zero_mul]
  · intro hs k; ext i j; open scoped Matrix.Norms.Operator in
    have hps := spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ A
    let g : Matrix α α ℂ →L[ℂ] ℂ :=
      ({ toFun := fun Z ↦ (M₁ * Z * M₂) i j
         map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
        Matrix α α ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hgf := (g.comp_hasFPowerSeriesOnBall hps).hasFPowerSeriesAt
    have hball : ∀ᶠ z : ℂ in 𝓝 0, ‖z • A‖ < 1 := by
      have hc : Continuous (fun z : ℂ ↦ ‖z • A‖) := by fun_prop
      exact hc.tendsto' 0 0 (by simp) |>.eventually (gt_mem_nhds zero_lt_one)
    have hnz : ∀ z : ℂ, ‖z • A‖ < 1 → z ≠ 0 → g (Ring.inverse (1 - z • A)) = 0 := fun z hz hz0 ↦ by
      have hu : IsUnit (1 - z • A) := (hasSummableGeomSeries_iff_isUnit.mp inferInstance) hz
      have hfac : 1 - z • A = z • (z⁻¹ • (1 : Matrix α α ℂ) - A) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
      have hzA : IsUnit (z⁻¹ • (1 : Matrix α α ℂ) - A).det := (Matrix.isUnit_iff_isUnit_det _).mp <|
        (isUnit_smul_iff (Units.mk0 z hz0) _).mp (hfac ▸ hu)
      have hinv : (1 - z • A) * (z⁻¹ • (z⁻¹ • 1 - A)⁻¹) = 1 := by
        rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul,
          Matrix.mul_nonsing_inv _ hzA]
      have hri : Ring.inverse (1 - z • A) = z⁻¹ • (z⁻¹ • 1 - A)⁻¹ := by
        rw [← Matrix.nonsing_inv_eq_ringInverse]; exact inv_eq_right_inv hinv
      rw [hri, map_smul]; change z⁻¹ * (M₁ * (z⁻¹ • 1 - A)⁻¹ * M₂) i j = 0
      rw [hs, Matrix.zero_apply, mul_zero]
    have hzero_f : ∀ᶠ z in 𝓝 (0 : ℂ), (g ∘ fun z : ℂ ↦ Ring.inverse (1 - z • A)) z = 0 := by
      filter_upwards [hball] with z hz
      by_cases hz0 : z = 0
      · subst hz0
        have h1 : ∀ᶠ w : ℂ in 𝓝[≠] 0, (g ∘ fun w : ℂ ↦ Ring.inverse (1 - w • A)) w = 0 := by
          filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw hw0
          exact hnz w hw hw0
        exact tendsto_nhds_unique (hgf.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm))
      · exact hnz z hz hz0
    have hcoeff := hgf.eq_formalMultilinearSeries_of_eventually
      (hasFPowerSeriesAt_const (𝕜 := ℂ) (c := (0 : ℂ))) hzero_f
    rw [constFormalMultilinearSeries_zero] at hcoeff
    have hk' := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p k fun _ ↦ 1) hcoeff
    change (M₁ * ((∏ _ : Fin k, (1 : ℂ)) • A ^ k) * M₂) i j = 0 at hk'
    simpa using hk'

private lemma forall_mul_pow_mul_eq_zero_of_add_outer {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (A₀ A₁ : Matrix α α ℝ) (c : ℝ) (B₁ B₂ : Matrix α β ℝ) (C₁ C₂ : Matrix β α ℝ)
    (hA : A₁ = A₀ + c • (B₁ * C₁ + B₂ * C₂)) (h0 : ∀ k : ℕ, C₁ * A₀ ^ k * B₂ = 0) :
    ∀ k : ℕ, C₁ * A₁ ^ k * B₂ = 0 := by
  have hpow (k : ℕ) : ∃ f : Fin k → Matrix β β ℝ,
      A₁ ^ k * B₂ = A₀ ^ k * B₂ + ∑ j : Fin k, A₀ ^ (j : ℕ) * B₂ * f j := by
    induction k with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨f, hf⟩
      have hstep (r : ℕ) : A₁ * (A₀ ^ r * B₂) =
          A₀ ^ (r + 1) * B₂ + A₀ ^ (0 : ℕ) * B₂ * (c • (C₂ * A₀ ^ r * B₂)) := by
        rw [hA, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc B₁,
          ← Matrix.mul_assoc C₁, h0 r, Matrix.mul_zero, zero_add, pow_zero, Matrix.one_mul,
          ← Matrix.mul_assoc A₀, ← pow_succ', Matrix.mul_assoc B₂, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      let f0 : Matrix β β ℝ :=
        c • (C₂ * A₀ ^ k * B₂) + ∑ j : Fin k, c • (C₂ * A₀ ^ (j : ℕ) * B₂) * f j
      refine ⟨Fin.cons f0 f, ?_⟩
      rw [pow_succ', Matrix.mul_assoc, hf, Matrix.mul_add, hstep k, Matrix.mul_sum]
      have hsum : ∑ j : Fin k, A₁ * (A₀ ^ (j : ℕ) * B₂ * f j) =
          ∑ j : Fin k, (A₀ ^ ((j : ℕ) + 1) * B₂ * f j +
            A₀ ^ (0 : ℕ) * B₂ * (c • (C₂ * A₀ ^ (j : ℕ) * B₂) * f j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← Matrix.mul_assoc A₁, hstep j, Matrix.add_mul, Matrix.mul_assoc (A₀ ^ 0 * B₂)]
      rw [hsum, Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, Matrix.one_mul, f0,
        Matrix.mul_add, Matrix.mul_sum, Matrix.mul_assoc]; abel
  intro k; rcases hpow k with ⟨f, hf⟩
  rw [Matrix.mul_assoc C₁, hf, Matrix.mul_add, Matrix.mul_sum, ← Matrix.mul_assoc C₁, h0 k,
    zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ by
    rw [← Matrix.mul_assoc C₁, ← Matrix.mul_assoc C₁, h0 j, Matrix.zero_mul]

private lemma quadLambda_co_decomp {κ : Type*} [Fintype κ] [DecidableEq κ] {n₁ : ℕ}
    (Cco : Matrix (κ ⊕ κ) (Fin n₁ ⊕ Fin n₁) ℝ) :
    let Lco := (quadratureUnitary κ)ᴴ * Cco.map Complex.ofReal
    let Cq := Matrix.of fun i x ↦ Cco (.inl i) x; let Cp := Matrix.of fun i x ↦ Cco (.inr i) x
    let Bco := -realSharpAdjoint Cco
    let Bq := Matrix.of fun x j ↦ Bco x (.inl j); let Bp := Matrix.of fun x j ↦ Bco x (.inr j)
    let ReQ := Lco.toBlocks₁₁.map Complex.re; let ReP := Lco.toBlocks₁₂.map Complex.re
    let ImQ := Lco.toBlocks₁₁.map Complex.im; let ImP := Lco.toBlocks₁₂.map Complex.im
    Cco = fromRows Cq Cp ∧ Bco = fromCols Bq Bp ∧
      Cq = Real.sqrt 2 • fromCols ReQ ReP ∧ Cp = Real.sqrt 2 • fromCols ImQ ImP ∧
      Bp = Real.sqrt 2 • fromRows RePᵀ (-ReQᵀ) ∧ Bq = (-Real.sqrt 2) • fromRows ImPᵀ (-ImQᵀ) := by
  intro Lco Cq Cp Bco Bq Bp ReQ ReP ImQ ImP
  have hC : Cco = fromRows Cq Cp := by ext (i | i) x <;> rfl
  have hB : Bco = fromCols Bq Bp := by ext x (j | j) <;> rfl
  have hmul : Cco.map Complex.ofReal = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      fromBlocks (Lco.toBlocks₁₁ + conjMat Lco.toBlocks₁₁)
        (Lco.toBlocks₁₂ + conjMat Lco.toBlocks₁₂)
        (-Complex.I • (Lco.toBlocks₁₁ - conjMat Lco.toBlocks₁₁))
        (-Complex.I • (Lco.toBlocks₁₂ - conjMat Lco.toBlocks₁₂)) := by
    have hLco : Lco = fromBlocks Lco.toBlocks₁₁ Lco.toBlocks₁₂
        (conjMat Lco.toBlocks₁₁) (conjMat Lco.toBlocks₁₂) := kalmanLambdaCo_eq_fromBlocks Cco
    rw [show Cco.map Complex.ofReal = quadratureUnitary κ * Lco by
      simp [Lco, quadratureUnitary_mul_conjTranspose_cancel]]
    conv_lhs => rw [hLco, quadratureUnitary_def]
    rw [Matrix.smul_mul]; congr 1
    simp [fromBlocks_multiply, Matrix.smul_mul, sub_eq_add_neg]
  have hsqrt : (1 / Real.sqrt 2 : ℝ) * 2 = Real.sqrt 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)),
      Real.mul_self_sqrt (by norm_num)]
  have hCq : Cq = Real.sqrt 2 • fromCols ReQ ReP := by
    ext i (j | j)
    · simpa [Cq, ReQ, ← two_mul, ← mul_assoc, hsqrt] using
        congrArg Complex.re (congr_fun (congr_fun hmul (.inl i)) (.inl j))
    · simpa [Cq, ReP, ← two_mul, ← mul_assoc, hsqrt] using
        congrArg Complex.re (congr_fun (congr_fun hmul (.inl i)) (.inr j))
  have hCp : Cp = Real.sqrt 2 • fromCols ImQ ImP := by
    ext i (j | j)
    · simpa [Cp, ImQ, ← two_mul, ← mul_assoc, hsqrt, Complex.mul_re, sub_neg_eq_add] using
        congrArg Complex.re (congr_fun (congr_fun hmul (.inr i)) (.inl j))
    · simpa [Cp, ImP, ← two_mul, ← mul_assoc, hsqrt, Complex.mul_re, sub_neg_eq_add] using
        congrArg Complex.re (congr_fun (congr_fun hmul (.inr i)) (.inr j))
  have hBco_eq : Bco = fromCols ((-Real.sqrt 2) • fromRows ImPᵀ (-ImQᵀ))
      (Real.sqrt 2 • fromRows RePᵀ (-ReQᵀ)) := by
    change -realSharpAdjoint Cco = _; rw [realSharpAdjoint_def, hC, hCq, hCp]
    ext (i | i) (j | j) <;>
      simp [realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  exact ⟨hC, hB, hCq, hCp, by ext (i | i) j <;> simp [Bp, hBco_eq],
    by ext (i | i) j <;> simp [Bq, hBco_eq]⟩

private lemma bae_equiv_channel {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] (B : BosonicSLH ι κ μ) (hS : B.S = 1) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Abar : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hF : IsKalmanForm Abar Bbar Cbar)
    (hA : blockSharpAdjoint T * realSysA B.toQuadratureSLH * T = Abar)
    (hB : blockSharpAdjoint T * realSysB B.toQuadratureSLH = Bbar)
    (hC : B.toQuadratureSLH.C * T = Cbar)
    (uProj : Matrix (κ ⊕ κ) κ ℝ) (yProj : Matrix κ (κ ⊕ κ) ℝ) (h0 : yProj * uProj = 0)
    (B₁ B₂ : Matrix (Fin n₁ ⊕ Fin n₁) κ ℝ) (C₁ C₂ : Matrix κ (Fin n₁ ⊕ Fin n₁) ℝ)
    (hC1 : yProj * kalmanBlockCco Cbar = C₁)
    (hB2 : (-realSharpAdjoint (kalmanBlockCco Cbar)) * uProj = B₂)
    (hBC : -realSharpAdjoint (kalmanBlockCco Cbar) * kalmanBlockCco Cbar = B₁ * C₁ + B₂ * C₂)
    (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (M₁ : Matrix κ (Fin n₁ ⊕ Fin n₁) ℝ) (M₂ : Matrix (Fin n₁ ⊕ Fin n₁) κ ℝ)
    (hM₁ : C₁ = c₁ • M₁) (hM₂ : B₂ = c₂ • M₂) :
    IsBAEMeasurement B.toQuadratureSLH uProj yProj ↔ ∀ s : ℂ,
      M₁.map Complex.ofReal *
        (s • 1 - (realJSymp (Fin n₁) *
          Matrix.of fun x x' ↦ (Tᵀ * B.toQuadratureSLH.H * T) (.inr (.inl x)) (.inr (.inl x'))).map
            Complex.ofReal)⁻¹ * M₂.map Complex.ofReal = 0 := by
  let P := B.toQuadratureSLH; let Cco := kalmanBlockCco Cbar
  let Hco := Matrix.of fun x x' ↦ (Tᵀ * P.H * T) (.inr (.inl x)) (.inr (.inl x'))
  have hD : P.D = 1 := map_ofReal_inj <| by
    dsimp only; rw [map_ofReal_toQuadratureSLH_D, quadD_eq_fromBlocks, hS]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]
  rcases kalmanCanonicalForm_H_and_quadLambda B hS hF hA hB hC with
    ⟨⟨_, _, _, _, _, _, _, _, hAco, hBco⟩, -⟩
  have hpow_co (k : ℕ) : P.C * realSysA P ^ k * realSysB P =
      Cco * kalmanBlockAco Abar ^ k * (-realSharpAdjoint Cco) := by
    have hR := hT.mul_blockSharpAdjoint hcard
    have hconj : P.C * realSysA P ^ k * realSysB P = Cbar * Abar ^ k * Bbar := by
      dsimp only [P]
      calc B.toQuadratureSLH.C * realSysA B.toQuadratureSLH ^ k * realSysB B.toQuadratureSLH
        _ = B.toQuadratureSLH.C * (realSysA B.toQuadratureSLH ^ k * T) *
              (blockSharpAdjoint T * realSysB B.toQuadratureSLH) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T, hR, Matrix.one_mul]
        _ = Cbar * Abar ^ k * Bbar := by
            rw [conj_pow hR hA k, ← Matrix.mul_assoc B.toQuadratureSLH.C, hC, hB]
    rw [hconj, ← hBco]; ext y u; rw [Matrix.mul_assoc, Matrix.mul_assoc]
    have hB_col : Bbar *ᵥ Pi.single u 1 ∈ kalmanReachableCoordSubmodule n₃ n₁ n₂ :=
      ⟨fun _ ↦ by simp [Matrix.mulVec, dotProduct, hF.2.2.2.2.2.2.2.1],
       fun _ ↦ by simp [Matrix.mulVec, dotProduct, hF.2.2.2.2.2.2.2.2.1]⟩
    rcases pow_mem_kalmanReachableCoord hF k hB_col with ⟨⟨hp, _⟩, hco⟩
    have hL' : (Cbar * (Abar ^ k * Bbar)) y u =
        (Cbar *ᵥ ((Abar ^ k) *ᵥ (Bbar *ᵥ Pi.single u 1))) y := by
      rw [mulVec_mulVec, mulVec_mulVec]; simp [Matrix.mulVec_single, Matrix.mul_assoc]
    have hR' : (Cco * (kalmanBlockAco Abar ^ k * kalmanBlockBco Bbar)) y u =
        (Cco *ᵥ ((kalmanBlockAco Abar ^ k) *ᵥ (kalmanBlockBco Bbar *ᵥ Pi.single u 1))) y := by
      rw [mulVec_mulVec, mulVec_mulVec]; simp [Matrix.mulVec_single, Matrix.mul_assoc]
    rw [hL', hR', mulVec_C_eq_co Cbar hF.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2 hp, hco]
    rfl
  have hAco_expand : kalmanBlockAco Abar =
      realJSymp (Fin n₁) * Hco + (1 / 2 : ℝ) • (B₁ * C₁ + B₂ * C₂) := by
    rw [hAco, sub_eq_add_neg, show -((1 / 2 : ℝ) • (realSharpAdjoint Cco * Cco)) =
      (1 / 2 : ℝ) • (-realSharpAdjoint Cco * Cco) by simp [Matrix.neg_mul], hBC]
  rw [isBAEMeasurement_iff_of_feedthrough_eq_zero P (by rw [hD, Matrix.mul_one, h0])]
  have hre : ∀ s : ℂ, yProj.map Complex.ofReal * P.C.map Complex.ofReal *
        (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ * (realSysB P).map Complex.ofReal *
          uProj.map Complex.ofReal =
      (yProj.map Complex.ofReal * P.C.map Complex.ofReal) *
        (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ *
          ((realSysB P).map Complex.ofReal * uProj.map Complex.ofReal) :=
    fun _ ↦ by simp only [Matrix.mul_assoc]
  simp_rw [hre]
  rw [← forall_mul_pow_mul_eq_zero_iff_resolvent _ ((realSysA P).map Complex.ofReal) _,
    ← forall_mul_pow_mul_eq_zero_iff_resolvent _ ((realJSymp (Fin n₁) * Hco).map Complex.ofReal) _]
  have h1 : (∀ k : ℕ, (yProj.map Complex.ofReal * P.C.map Complex.ofReal) *
        (realSysA P).map Complex.ofReal ^ k *
          ((realSysB P).map Complex.ofReal * uProj.map Complex.ofReal) = 0) ↔
      ∀ k : ℕ, C₁ * kalmanBlockAco Abar ^ k * B₂ = 0 :=
    forall_congr' fun k ↦ by
      have heq : (yProj.map Complex.ofReal * P.C.map Complex.ofReal) *
            (realSysA P).map Complex.ofReal ^ k *
              ((realSysB P).map Complex.ofReal * uProj.map Complex.ofReal) =
          (C₁ * kalmanBlockAco Abar ^ k * B₂).map Complex.ofReal := by
        rw [← map_ofReal_pow, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul,
          ← map_ofReal_mul]; congr 1
        calc (yProj * P.C) * realSysA P ^ k * (realSysB P * uProj)
          _ = yProj * (P.C * realSysA P ^ k * realSysB P) * uProj := by simp [Matrix.mul_assoc]
          _ = (yProj * Cco) * kalmanBlockAco Abar ^ k * ((-realSharpAdjoint Cco) * uProj) := by
              rw [hpow_co k]; simp [Matrix.mul_assoc]
          _ = C₁ * kalmanBlockAco Abar ^ k * B₂ := by rw [hC1, hB2]
      rw [heq]; exact ⟨fun h ↦ map_ofReal_inj (by simpa using h), fun h ↦ by rw [h]; ext; simp⟩
  have hmid : (∀ k : ℕ, C₁ * kalmanBlockAco Abar ^ k * B₂ = 0) ↔
      ∀ k : ℕ, C₁ * (realJSymp (Fin n₁) * Hco) ^ k * B₂ = 0 :=
    ⟨forall_mul_pow_mul_eq_zero_of_add_outer (kalmanBlockAco Abar) (realJSymp (Fin n₁) * Hco)
        (-(1 / 2 : ℝ)) B₁ B₂ C₁ C₂ (by rw [hAco_expand]; ext; simp; ring),
     forall_mul_pow_mul_eq_zero_of_add_outer (realJSymp (Fin n₁) * Hco) (kalmanBlockAco Abar)
        (1 / 2 : ℝ) B₁ B₂ C₁ C₂ hAco_expand⟩
  have h2 : (∀ k : ℕ, C₁ * (realJSymp (Fin n₁) * Hco) ^ k * B₂ = 0) ↔
      ∀ k : ℕ, M₁.map Complex.ofReal * ((realJSymp (Fin n₁) * Hco).map Complex.ofReal) ^ k *
        M₂.map Complex.ofReal = 0 := forall_congr' fun k ↦ by
    rw [← map_ofReal_pow, ← map_ofReal_mul, ← map_ofReal_mul, hM₁, hM₂, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_zero,
      or_iff_right (mul_ne_zero hc₁ hc₂)]
    exact ⟨fun h ↦ by rw [h]; ext; simp, fun h ↦ map_ofReal_inj (by simpa using h)⟩
  exact h1.trans (hmid.trans h2)

/-- Equivalence of BAE measurement $\Xi_{\mathbf{p}_{\mathrm{in}} \to \mathbf{q}_{\mathrm{out}}}(s)
\equiv 0$ with the Hamiltonian transfer condition `temp9` on the controllable/observable block. -/
theorem isBAEMeasurement_pIn_qOut_iff {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] (B : BosonicSLH ι κ μ) (hS : B.S = 1) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Abar : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hF : IsKalmanForm Abar Bbar Cbar)
    (hA : blockSharpAdjoint T * realSysA B.toQuadratureSLH * T = Abar)
    (hB : blockSharpAdjoint T * realSysB B.toQuadratureSLH = Bbar)
    (hC : B.toQuadratureSLH.C * T = Cbar) :
    let P := B.toQuadratureSLH; let Cco := kalmanBlockCco Cbar
    let Lco := (quadratureUnitary κ)ᴴ * Cco.map Complex.ofReal
    let Hco := Matrix.of fun x x' ↦ (Tᵀ * P.H * T) (.inr (.inl x)) (.inr (.inl x'))
    IsBAEMeasurement P (quadPInProj κ) (quadQOutProj κ) ↔ ∀ s : ℂ,
      (fromCols (Lco.toBlocks₁₁.map Complex.re) (Lco.toBlocks₁₂.map Complex.re)).map
          Complex.ofReal *
        (s • 1 - (realJSymp (Fin n₁) * Hco).map Complex.ofReal)⁻¹ *
          (fromRows (Lco.toBlocks₁₂.map Complex.re)ᵀ
            (-(Lco.toBlocks₁₁.map Complex.re)ᵀ)).map Complex.ofReal = 0 := by
  intro P Cco Lco Hco
  rcases quadLambda_co_decomp Cco with ⟨hC_eq, hB_eq, hCq, _, hBp, _⟩
  exact bae_equiv_channel B hS hT hcard hF hA hB hC (quadPInProj κ) (quadQOutProj κ)
    (by ext i j; simp [quadQOutProj, quadPInProj, Matrix.mul_apply])
    (Matrix.of fun x j ↦ (-realSharpAdjoint Cco) x (.inl j))
    (Matrix.of fun x j ↦ (-realSharpAdjoint Cco) x (.inr j))
    (Matrix.of fun i x ↦ Cco (.inl i) x) (Matrix.of fun i x ↦ Cco (.inr i) x)
    (by ext i x; simp [quadQOutProj, Cco, Matrix.mul_apply, Matrix.one_apply])
    (by ext x j; simp [quadPInProj, Cco, Matrix.mul_apply, Matrix.one_apply])
    (by ext x x'; simp [Matrix.mul_apply, Fintype.sum_sum_type, Cco]; abel)
    (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt_ne_zero'.mpr (by norm_num))
    (Real.sqrt_ne_zero'.mpr (by norm_num)) _ _ hCq hBp

/-- Equivalence of BAE measurement $\Xi_{\mathbf{q}_{\mathrm{in}} \to \mathbf{p}_{\mathrm{out}}}(s)
\equiv 0$ with the Hamiltonian transfer condition `temp9b` on the controllable/observable block. -/
theorem isBAEMeasurement_qIn_pOut_iff {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] (B : BosonicSLH ι κ μ) (hS : B.S = 1) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Abar : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hF : IsKalmanForm Abar Bbar Cbar)
    (hA : blockSharpAdjoint T * realSysA B.toQuadratureSLH * T = Abar)
    (hB : blockSharpAdjoint T * realSysB B.toQuadratureSLH = Bbar)
    (hC : B.toQuadratureSLH.C * T = Cbar) :
    let P := B.toQuadratureSLH; let Cco := kalmanBlockCco Cbar
    let Lco := (quadratureUnitary κ)ᴴ * Cco.map Complex.ofReal
    let Hco := Matrix.of fun x x' ↦ (Tᵀ * P.H * T) (.inr (.inl x)) (.inr (.inl x'))
    IsBAEMeasurement P (quadQInProj κ) (quadPOutProj κ) ↔ ∀ s : ℂ,
      (fromCols (Lco.toBlocks₁₁.map Complex.im) (Lco.toBlocks₁₂.map Complex.im)).map
          Complex.ofReal *
        (s • 1 - (realJSymp (Fin n₁) * Hco).map Complex.ofReal)⁻¹ *
          (fromRows (Lco.toBlocks₁₂.map Complex.im)ᵀ
            (-(Lco.toBlocks₁₁.map Complex.im)ᵀ)).map Complex.ofReal = 0 := by
  intro P Cco Lco Hco
  rcases quadLambda_co_decomp Cco with ⟨hC_eq, hB_eq, _, hCp, _, hBq⟩
  exact bae_equiv_channel B hS hT hcard hF hA hB hC (quadQInProj κ) (quadPOutProj κ)
    (by ext i j; simp [quadPOutProj, quadQInProj, Matrix.mul_apply])
    (Matrix.of fun x j ↦ (-realSharpAdjoint Cco) x (.inr j))
    (Matrix.of fun x j ↦ (-realSharpAdjoint Cco) x (.inl j))
    (Matrix.of fun i x ↦ Cco (.inr i) x) (Matrix.of fun i x ↦ Cco (.inl i) x)
    (by ext i x; simp [quadPOutProj, Cco, Matrix.mul_apply, Matrix.one_apply])
    (by ext x j; simp [quadQInProj, Cco, Matrix.mul_apply, Matrix.one_apply])
    (by ext x x'; simp [Matrix.mul_apply, Fintype.sum_sum_type, Cco])
    (Real.sqrt 2) (-Real.sqrt 2) (Real.sqrt_ne_zero'.mpr (by norm_num))
    (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) _ _ hCp hBq

end BAEMeasurements
end Papers.arxiv_2205_04080
