module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10857.MTensorSpectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Section 5 Splittings (Table 1) and Numerical Example Tensors

Formalization of the Gauss–Seidel and SOR tensor splittings in Table 1 and the
strong $\mathcal{M}$-tensor verification for Examples 5.2, 5.3, and
5.4 in Section 5 of *Restarted Nonnegativity Preserving Tensor
Splitting Methods via Relaxed Anderson Acceleration for Solving Multilinear Systems*
(`arXiv:2211.10857`).

## Main declarations

- `strictLowerMajPart`, `strictLowerTensorPart`, `gsMat`, `gsTensorPart`, `sorMat`,
  `sorTensorPart`: matrix and hypermatrix splitting parts from Table 1
  ($\mathcal{D}$, $\mathcal{D} - \mathcal{L}$, and
  $\frac{1}{\omega}(\mathcal{D} - \omega\mathcal{L})$).
- `IsStrongMTensor.isRegularSplitting_sor`, `IsStrongMTensor.isRegularSplitting_gs`: regular
  splitting proofs for SOR ($\omega \in (0, 1]$) and Gauss–Seidel ($\omega = 1$) on every
  strong $\mathcal{M}$-tensor, plus `not_isWeakRegularSplitting_sor_of_one_lt` showing
  sharpness for $\omega > 1$.
- `example1Tensor`, `example1_isStrongMTensor`: Example 5.2 ($\mathcal{A} =
  s\mathcal{I} - \mathcal{B}$ with $s = (1 + \varepsilon)\max_i (\mathcal{B}\mathbf{e}^2)_i$).
- `example4Tensor`, `example4_isStrongMTensor`: Example 5.3 (sparse tridiagonal-like
  order-$3$ $\mathcal{M}$-tensor with diagonal $8$ and off-diagonals $-1/3$).
- `example5Tensor`, `example5_isStrongMTensor`: Example 5.4
  ($\mathcal{A} = n^2\mathcal{I} - \mathcal{B}$ with $b_{ijk} = |\sin(i+j+k)|$).

## Source correspondence

- Section 5 Table 1 (`anderson.tex`, lines 585–607):
  `strictLowerMajPart`, `gsTensorPart`, `sorTensorPart`,
  `IsStrongMTensor.isRegularSplitting_gs`, `IsStrongMTensor.isRegularSplitting_sor`.
- Examples 5.2, 5.3, 5.4
  (`anderson.tex`, lines 620–641):
  `example1Tensor`, `example1_isStrongMTensor`, `example4Tensor`, `example4_isStrongMTensor`,
  `example5Tensor`, `example5_isStrongMTensor`.
-/

public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Hypermatrix

/-! ### 1. Gauss-Seidel and SOR splittings from Table 1 -/

section TableOneSplittings

/-- Negated strictly lower triangular part $L$ of $M(\mathcal{A})$ (so $-L$ is the strictly
lower triangular part of $M(\mathcal{A})$): $L_{ij} = -M(\mathcal{A})_{ij}$ for $j < i$ and
$0$ otherwise. -/
@[nolint defsWithUnderscore]
def strictLowerMajPart {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if j < i then -(majorizationMatrix A i j) else 0

/-- Definitional unfolding of `strictLowerMajPart`. -/
lemma strictLowerMajPart_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    strictLowerMajPart A =
      Matrix.of fun i j : Fin n ↦ if j < i then -(majorizationMatrix A i j) else 0 := by
  rfl

/-- Entrywise evaluation of `strictLowerMajPart`. -/
@[simp, grind =]
lemma strictLowerMajPart_apply {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (i j : Fin n) :
    strictLowerMajPart A i j = if j < i then -(majorizationMatrix A i j) else 0 := by
  rfl

/-- Strictly lower triangular tensor part $\mathcal{L} = L \mathcal{I}_{m+2}$. -/
@[nolint defsWithUnderscore]
def strictLowerTensorPart {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    Hypermatrix (m + 2) (Fin n) ℝ :=
  mode1Mul (strictLowerMajPart A) (unitTensor (m + 2) (Fin n))

/-- Gauss–Seidel splitting matrix $D - L$. -/
@[nolint defsWithUnderscore]
def gsMat {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagPart A - strictLowerMajPart A

/-- Definitional unfolding of `gsMat`. -/
lemma gsMat_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    gsMat A = diagPart A - strictLowerMajPart A := by
  rfl

/-- Gauss–Seidel splitting tensor $\mathcal{E}_{\mathrm{GS}} = (D - L)\mathcal{I}_{m+2}$
from Table 1. -/
@[nolint defsWithUnderscore]
def gsTensorPart {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    Hypermatrix (m + 2) (Fin n) ℝ :=
  mode1Mul (gsMat A) (unitTensor (m + 2) (Fin n))

/-- Definitional unfolding of `gsTensorPart`. -/
lemma gsTensorPart_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    gsTensorPart A = mode1Mul (gsMat A) (unitTensor (m + 2) (Fin n)) := by
  rfl

/-- SOR splitting matrix $\frac{1}{\omega}(D - \omega L)$. -/
@[nolint defsWithUnderscore]
noncomputable def sorMat {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (ω : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ω⁻¹ • (diagPart A - ω • strictLowerMajPart A)

/-- Definitional unfolding of `sorMat`. -/
lemma sorMat_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (ω : ℝ) :
    sorMat A ω = ω⁻¹ • (diagPart A - ω • strictLowerMajPart A) := by
  rfl

/-- SOR splitting tensor $\mathcal{E}_{\mathrm{SOR}}(\omega) =
\frac{1}{\omega}(D - \omega L)\mathcal{I}_{m+2}$ from Table 1. -/
@[nolint defsWithUnderscore]
noncomputable def sorTensorPart {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (ω : ℝ) :
    Hypermatrix (m + 2) (Fin n) ℝ :=
  mode1Mul (sorMat A ω) (unitTensor (m + 2) (Fin n))

/-- Definitional unfolding of `sorTensorPart`. -/
lemma sorTensorPart_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (ω : ℝ) :
    sorTensorPart A ω = mode1Mul (sorMat A ω) (unitTensor (m + 2) (Fin n)) := by
  rfl

/-- At $\omega = 1$, `sorMat A 1 = gsMat A`. -/
@[simp]
lemma sorMat_one {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) : sorMat A 1 = gsMat A := by
  simp [sorMat_def, gsMat_def]

/-- At $\omega = 1$, `sorTensorPart A 1 = gsTensorPart A`. -/
@[simp]
lemma sorTensorPart_one {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    sorTensorPart A 1 = gsTensorPart A := by
  simp [sorTensorPart_def, gsTensorPart_def]

/-- Every diagonal entry $a_{i\cdots i}$ of a strong $\mathcal{M}$-tensor is strictly positive. -/
theorem IsStrongMTensor.diag_pos {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A) (i : Fin n) :
    0 < A (fun _ : Fin (m + 2) ↦ i) := by
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA.exists_contract_posOrthant
  have hAu := hAu_pos i
  rw [contract_apply_succ,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m + 1) ↦ i))] at hAu
  have hconst : (Fin.cons i (fun _ : Fin (m + 1) ↦ i) : Fin (m + 2) → Fin n) =
      fun _ ↦ i := funext fun s ↦ Fin.cases rfl (fun _ ↦ rfl) s
  rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hAu
  have hoff_nonpos : ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i),
      A (Fin.cons i idx) * ∏ s : Fin (m + 1), u (idx s) ≤ 0 := by
    refine Finset.sum_nonpos fun idx hidx ↦ ?_
    have hne_const : ∃ s : Fin (m + 1), idx s ≠ i := by
      by_contra hall
      push Not at hall
      exact (Finset.mem_erase.mp hidx).1 (funext hall)
    obtain ⟨s₀, hs₀⟩ := hne_const
    exact mul_nonpos_of_nonpos_of_nonneg
      (hA.1 (Fin.cons i idx) ⟨0, s₀.succ, by simpa using hs₀.symm⟩)
      (Finset.prod_nonneg fun s _ ↦ (hu_pos (idx s)).le)
  have hmul_pos : 0 < A (fun _ : Fin (m + 2) ↦ i) * u i ^ (m + 1) := by linarith
  exact pos_of_mul_pos_left hmul_pos (pow_nonneg (hu_pos i).le _)

private lemma lowerTri_mulVec_nonneg_of_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hupper : ∀ i j : Fin n, i < j → M i j = 0)
    (hdiag : ∀ i : Fin n, 0 < M i i)
    (hlower : ∀ i j : Fin n, j < i → M i j ≤ 0)
    {x : Fin n → ℝ} (hMx : ∀ i : Fin n, 0 ≤ (M *ᵥ x) i) :
    ∀ i : Fin n, 0 ≤ x i := by
  have hind : ∀ k : ℕ, ∀ i : Fin n, i.1 = k → 0 ≤ x i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have hrow := hMx i
      simp only [Matrix.mulVec, dotProduct] at hrow
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
      have hrest : ∑ j ∈ Finset.univ.erase i, M i j * x j ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases lt_trichotomy j i with hlt | heq | hgt
        · have hxj : 0 ≤ x j := ih j.1 (hi ▸ hlt) j rfl
          exact mul_nonpos_of_nonpos_of_nonneg (hlower i j hlt) hxj
        · exact absurd heq hji
        · rw [hupper i j hgt, zero_mul]
      have hmul : 0 ≤ M i i * x i := by linarith
      exact nonneg_of_mul_nonneg_right hmul (hdiag i)
  exact fun i ↦ hind i.1 i rfl

private lemma lowerTri_isUnit_and_inv_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hupper : ∀ i j : Fin n, i < j → M i j = 0)
    (hdiag : ∀ i : Fin n, 0 < M i i)
    (hlower : ∀ i j : Fin n, j < i → M i j ≤ 0) :
    IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j := by
  have hinj : ∀ v : Fin n → ℝ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hv_nn : ∀ i, 0 ≤ v i :=
      lowerTri_mulVec_nonneg_of_nonneg hupper hdiag hlower fun i ↦ by rw [hv]; rfl
    have hv_np : ∀ i, 0 ≤ (-v) i :=
      lowerTri_mulVec_nonneg_of_nonneg hupper hdiag hlower fun i ↦ by
        rw [Matrix.mulVec_neg, hv, neg_zero]; rfl
    ext i
    change v i = 0
    have h1 : 0 ≤ v i := hv_nn i
    have h2 : 0 ≤ -(v i) := hv_np i
    linarith
  have hdet_ne : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hinj v hv0)
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet_ne)
  refine ⟨hunit, fun i j ↦ ?_⟩
  let e : Fin n → ℝ := Pi.single j 1
  let v : Fin n → ℝ := M⁻¹ *ᵥ e
  have hMv : M *ᵥ v = e := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
      Matrix.one_mulVec]
  have he_nn : ∀ r : Fin n, 0 ≤ (M *ᵥ v) r := fun r ↦ by
    rw [hMv]
    by_cases hr : r = j
    · subst hr; simp [e]
    · simp [e, hr]
  have hv_nn := lowerTri_mulVec_nonneg_of_nonneg hupper hdiag hlower he_nn i
  have hvi : v i = M⁻¹ i j := by
    simp only [v, e, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rwa [← hvi]

/-- **Table 1 (SOR regular splitting)**: For any strong $\mathcal{M}$-tensor
$\mathcal{A}$ (`[NeZero n]`) and relaxation parameter $\omega \in (0, 1]$, the SOR splitting
$\mathcal{A} = \mathcal{E}_{\mathrm{SOR}}(\omega) - (\mathcal{E}_{\mathrm{SOR}}(\omega) -
\mathcal{A})$ with $\mathcal{E}_{\mathrm{SOR}}(\omega) = \frac{1}{\omega}(D - \omega L)
\mathcal{I}_{m+2}$ is a regular splitting of $\mathcal{A}$. -/
theorem IsStrongMTensor.isRegularSplitting_sor {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_le : ω ≤ 1) :
    IsRegularSplitting A (sorTensorPart A ω) (sorTensorPart A ω - A) := by
  have hdiag_pos := hA.diag_pos
  have hMZ := hA.1.isZMatrix_majorizationMatrix
  have hupper : ∀ i j : Fin n, i < j → sorMat A ω i j = 0 := fun i j hij ↦ by
    have hne : i ≠ j := hij.ne
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [sorMat_def, hne, hnot]
  have hdiag : ∀ i : Fin n, 0 < sorMat A ω i i := fun i ↦ by
    simp only [sorMat_def, Matrix.smul_apply, Matrix.sub_apply, diagPart_apply,
      lt_self_iff_false, ↓reduceIte, strictLowerMajPart_apply, smul_eq_mul, mul_zero, sub_zero]
    exact mul_pos (inv_pos.mpr hω_pos) (hdiag_pos i)
  have hlower : ∀ i j : Fin n, j < i → sorMat A ω i j ≤ 0 := fun i j hji ↦ by
    have hij_ne : i ≠ j := hji.ne'
    simp only [sorMat_def, Matrix.smul_apply, Matrix.sub_apply, diagPart_apply,
      hij_ne, ↓reduceIte, strictLowerMajPart_apply, hji, zero_sub, smul_eq_mul]
    have hcalc : ω⁻¹ * -(ω * -(majorizationMatrix A i j)) = majorizationMatrix A i j := by
      field_simp [hω_pos.ne']
    rw [hcalc]
    exact hMZ.offDiag_nonpos hij_ne
  obtain ⟨hunit, hinv_nn⟩ := lowerTri_isUnit_and_inv_nonneg hupper hdiag hlower
  have hME : majorizationMatrix (sorTensorPart A ω) = sorMat A ω :=
    majorizationMatrix_mode1Mul_unitTensor _
  refine ⟨⟨(sub_sub_self _ _).symm, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hME]; rfl
  · rw [hME]; exact hunit
  · rw [hME]; exact hinv_nn
  · intro idx
    rw [Pi.sub_apply, sub_nonneg, ← Fin.cons_self_tail idx, sorTensorPart_def, mode1Mul_apply_cons]
    by_cases hall : ∀ s : Fin (m + 2), idx s = idx 0
    · have hidx_eq : Fin.cons (idx 0) (Fin.tail idx) = fun _ ↦ idx 0 := by
        rw [Fin.cons_self_tail]; exact funext hall
      have hunit1 : (unitTensor (m + 2) (Fin n) (fun _ : Fin (m + 2) ↦ idx 0) : ℝ) = 1 := by
        simp
      rw [Finset.sum_eq_single (idx 0)]
      · rw [hidx_eq, hunit1, mul_one]
        have hdiag_entry : sorMat A ω (idx 0) (idx 0) = ω⁻¹ * A (fun _ ↦ idx 0) := by
          simp [sorMat_def]
        rw [hdiag_entry]
        have h1le : 1 ≤ ω⁻¹ := (one_le_inv₀ hω_pos).mpr hω_le
        exact le_mul_of_one_le_left (hdiag_pos (idx 0)).le h1le
      · intro j _ hji
        have hnot : ¬ ∀ s : Fin (m + 2),
            (Fin.cons j (Fin.tail idx) : Fin (m + 2) → Fin n) s =
              (Fin.cons j (Fin.tail idx) : Fin (m + 2) → Fin n) ⟨0, Nat.succ_pos _⟩ := by
          intro h
          have h1 := h (0 : Fin (m + 1)).succ
          have h0 : Fin.cons j (Fin.tail idx) (0 : Fin (m + 1)).succ =
              idx (0 : Fin (m + 1)).succ := rfl
          have h00 : idx (0 : Fin (m + 1)).succ = idx 0 := hall _
          rw [h0, h00] at h1
          exact hji h1.symm
        rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · push Not at hall
      obtain ⟨s₀, hs₀⟩ := hall
      rw [Fin.cons_self_tail]
      by_cases htail : ∀ s : Fin (m + 1), Fin.tail idx s = Fin.tail idx 0
      · let j₀ : Fin n := Fin.tail idx 0
        have hs₀_pos : s₀ ≠ 0 := by
          intro h0; subst h0; exact hs₀ rfl
        have hs₀_pred : Fin.tail idx (s₀.pred hs₀_pos) = idx s₀ := by
          simp [Fin.tail]
        have hj₀_ne : j₀ ≠ idx 0 := by
          intro heq
          apply hs₀
          dsimp only [j₀] at heq
          rw [← hs₀_pred, htail (s₀.pred hs₀_pos), heq]
        have htail_eq : Fin.tail idx = fun _ : Fin (m + 1) ↦ j₀ := funext htail
        have hsum_j₀ :
            (∑ j : Fin n, sorMat A ω (idx 0) j *
              unitTensor (m + 2) (Fin n) (Fin.cons j (Fin.tail idx))) =
            sorMat A ω (idx 0) j₀ := by
          rw [Finset.sum_eq_single j₀]
          · have hconst : (Fin.cons j₀ (Fin.tail idx) : Fin (m + 2) → Fin n) =
                fun _ ↦ j₀ := funext fun r ↦ Fin.cases rfl (fun r' ↦ htail r') r
            have hunit1 : (unitTensor (m + 2) (Fin n) (fun _ : Fin (m + 2) ↦ j₀) : ℝ) = 1 := by
              simp
            rw [hconst, hunit1, mul_one]
          · intro j _ hjj₀
            have hnot : ¬ ∀ s : Fin (m + 2),
                (Fin.cons j (Fin.tail idx) : Fin (m + 2) → Fin n) s =
                  (Fin.cons j (Fin.tail idx) : Fin (m + 2) → Fin n) ⟨0, Nat.succ_pos _⟩ := by
              intro h
              have h1 := h (0 : Fin (m + 1)).succ
              have htail0 : Fin.cons j (Fin.tail idx) (0 : Fin (m + 1)).succ = j₀ := rfl
              rw [htail0] at h1
              exact hjj₀ h1.symm
            rw [unitTensor_apply_of_pos (Nat.succ_pos _),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hAidx : A idx = majorizationMatrix A (idx 0) j₀ := by
          rw [majorizationMatrix_succ_apply, ← htail_eq, Fin.cons_self_tail]
        rw [hsum_j₀, hAidx]
        rcases lt_trichotomy j₀ (idx 0) with hlt | heq | hgt
        · have hsor_lt : sorMat A ω (idx 0) j₀ = majorizationMatrix A (idx 0) j₀ := by
            simp only [sorMat_def, Matrix.smul_apply, Matrix.sub_apply, diagPart_apply,
              hj₀_ne.symm, ↓reduceIte, strictLowerMajPart_apply, hlt, zero_sub, smul_eq_mul]
            field_simp [hω_pos.ne']
          rw [hsor_lt]
        · exact absurd heq hj₀_ne
        · have hsor_gt : sorMat A ω (idx 0) j₀ = 0 := hupper (idx 0) j₀ hgt
          rw [hsor_gt]
          exact hMZ.offDiag_nonpos hj₀_ne.symm
      · push Not at htail
        obtain ⟨r₀, hr₀⟩ := htail
        have hsum0 : (∑ j : Fin n, sorMat A ω (idx 0) j *
            unitTensor (m + 2) (Fin n) (Fin.cons j (Fin.tail idx))) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : ¬ ∀ s : Fin (m + 2),
              (Fin.cons j (Fin.tail idx) : Fin (m + 2) → Fin n) s =
                (Fin.cons j (Fin.tail idx) : Fin (m + 2) → Fin n) ⟨0, Nat.succ_pos _⟩ := by
            intro h
            have ha := h r₀.succ
            have hb := h (0 : Fin (m + 1)).succ
            simp only [Fin.cons_succ] at ha hb
            exact hr₀ (ha.trans hb.symm)
          rw [unitTensor_apply_of_pos (Nat.succ_pos _),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
        rw [hsum0]
        exact hA.1 idx ⟨s₀, 0, hs₀⟩

/-- **Table 1 (Gauss–Seidel regular splitting)**: For any strong
$\mathcal{M}$-tensor $\mathcal{A}$ (`[NeZero n]`), the Gauss–Seidel splitting
$\mathcal{A} = \mathcal{E}_{\mathrm{GS}} - (\mathcal{E}_{\mathrm{GS}} - \mathcal{A})$
with $\mathcal{E}_{\mathrm{GS}} = (D - L)\mathcal{I}_{m+2}$ is a regular splitting of
$\mathcal{A}$. -/
theorem IsStrongMTensor.isRegularSplitting_gs {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A) :
    IsRegularSplitting A (gsTensorPart A) (gsTensorPart A - A) := by
  simpa using hA.isRegularSplitting_sor zero_lt_one le_rfl

/-- Sharpness of the SOR parameter bound $\omega \le 1$: for $\omega > 1$, the SOR splitting
of the identity hypermatrix $\mathcal{I}_{m+2}$ on $\mathrm{Fin}\,1$ fails to be a weak
regular splitting (and hence fails to be a regular splitting). -/
theorem not_isWeakRegularSplitting_sor_of_one_lt {m : ℕ} {ω : ℝ} (hω : 1 < ω) :
    ¬ IsWeakRegularSplitting (unitTensor (m + 2) (Fin 1))
      (sorTensorPart (unitTensor (m + 2) (Fin 1)) ω)
      (sorTensorPart (unitTensor (m + 2) (Fin 1)) ω - unitTensor (m + 2) (Fin 1)) := by
  intro hsplit
  let A : Hypermatrix (m + 2) (Fin 1) ℝ := unitTensor (m + 2) (Fin 1)
  let E : Hypermatrix (m + 2) (Fin 1) ℝ := sorTensorPart A ω
  have hME : majorizationMatrix E = ω⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [E]
    rw [sorTensorPart_def, majorizationMatrix_mode1Mul_unitTensor]
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [sorMat_def, A]
  have hinv_eq : (majorizationMatrix E)⁻¹ = ω • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hME]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (by linarith), one_smul]
  have hneg : 0 ≤ (mode1Mul (majorizationMatrix E)⁻¹ (E - A)) (fun _ ↦ 0) :=
    hsplit.2.2 (fun _ ↦ 0)
  have hcons0 : (fun _ : Fin (m + 2) ↦ (0 : Fin 1)) =
      Fin.cons (0 : Fin 1) (Fin.tail (fun _ : Fin (m + 2) ↦ (0 : Fin 1))) :=
    (Fin.cons_self_tail _).symm
  rw [hcons0, mode1Mul_apply_cons, hinv_eq] at hneg
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply] at hneg
  have hsor0 : sorMat A ω 0 0 = ω⁻¹ := by
    simp [sorMat_def, A]
  have hE0 : E (Fin.cons 0 (Fin.tail (fun _ : Fin (m + 2) ↦ (0 : Fin 1)))) = ω⁻¹ := by
    dsimp only [E]
    rw [sorTensorPart_def, mode1Mul_apply_cons, Finset.sum_eq_single 0]
    · have hconst : (Fin.cons (0 : Fin 1)
          (Fin.tail (fun _ : Fin (m + 2) ↦ (0 : Fin 1)))) = fun _ ↦ 0 :=
        funext fun s ↦ Subsingleton.elim _ _
      rw [hsor0, hconst]
      simp
    · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hU0 : (unitTensor (m + 2) (Fin 1)
      (Fin.cons 0 (Fin.tail (fun _ : Fin (m + 2) ↦ (0 : Fin 1)))) : ℝ) = 1 := by
    rw [← hcons0]
    simp
  rw [hE0] at hneg
  have hA0 : A (Fin.cons 0 (Fin.tail (fun _ : Fin (m + 2) ↦ (0 : Fin 1)))) = 1 := hU0
  rw [hA0] at hneg
  have hcalc : ω * (ω⁻¹ - 1) = 1 - ω := by
    rw [mul_sub, mul_inv_cancel₀ (by linarith), mul_one]
  linarith [hneg, hcalc]

end TableOneSplittings

/-! ### 2. Numerical Experiment Tensors (Examples 1, 4, and 5) -/

section NumericalExamples

/-- **Example 5.2 (`\cite{wei2}`)**: Given a nonnegative order-$3$ tensor
$\mathcal{B} \in \mathbb{R}^{[3, n]}$ and $\varepsilon > 0$, define
$$s = (1 + \varepsilon)\max_{1 \le i \le n} (\mathcal{B}\mathbf{e}^2)_i, \qquad
\mathcal{A} = s\mathcal{I}_3 - \mathcal{B}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def example1Tensor {n : ℕ} [NeZero n] (B : Hypermatrix 3 (Fin n) ℝ) (ε : ℝ) :
    Hypermatrix 3 (Fin n) ℝ :=
  let e : Fin n → ℝ := fun _ ↦ 1
  let s : ℝ := (1 + ε) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ contract B e i)
  s • unitTensor 3 (Fin n) - B

/-- Definitional unfolding of `example1Tensor`. -/
lemma example1Tensor_def {n : ℕ} [NeZero n] (B : Hypermatrix 3 (Fin n) ℝ) (ε : ℝ) :
    example1Tensor B ε =
      ((1 + ε) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ contract B (fun _ ↦ 1) i)) •
          unitTensor 3 (Fin n) - B := by
  rfl

/-- **Example 5.2 (`\cite{wei2}`)**: Whenever $\mathcal{B} \ge 0$ has at least one
strictly positive entry and $\varepsilon > 0$, `example1Tensor B ε` is a strong
$\mathcal{M}$-tensor. -/
theorem example1_isStrongMTensor {n : ℕ} [NeZero n] {B : Hypermatrix 3 (Fin n) ℝ}
    (hB : B.IsNonneg) (hpos : ∃ idx : Fin 3 → Fin n, 0 < B idx) {ε : ℝ} (hε : 0 < ε) :
    IsStrongMTensor (example1Tensor B ε) := by
  let e : Fin n → ℝ := fun _ ↦ 1
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ contract B e i)
  let s : ℝ := (1 + ε) * M
  obtain ⟨idx₀, hidx₀⟩ := hpos
  have hM_pos : 0 < M := by
    have hi₀ : 0 < contract B e (idx₀ 0) := by
      rw [contract_apply_succ]
      have hterm_pos : 0 < B (Fin.cons (idx₀ 0) (Fin.tail idx₀)) *
          ∏ r : Fin 2, e (Fin.tail idx₀ r) := by
        simpa [e, Fin.cons_self_tail] using hidx₀
      have hnonneg : ∀ t : Fin 2 → Fin n,
          0 ≤ B (Fin.cons (idx₀ 0) t) * ∏ r : Fin 2, e (t r) := fun t ↦
        mul_nonneg (hB _) (Finset.prod_nonneg fun _ _ ↦ zero_le_one)
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun t _ ↦ hnonneg t) (Finset.mem_univ (Fin.tail idx₀)))
    exact lt_of_lt_of_le hi₀ (Finset.le_sup' (f := fun i : Fin n ↦ contract B e i)
      (Finset.mem_univ (idx₀ 0)))
  have hs_pos : 0 < s := mul_pos (by linarith) hM_pos
  have hlt : ∀ i : Fin n, contract B e i < s * e i ^ 2 := fun i ↦ by
    have hle : contract B e i ≤ M :=
      Finset.le_sup' (f := fun j : Fin n ↦ contract B e j) (Finset.mem_univ i)
    have he1 : e i ^ 2 = 1 := by simp [e]
    rw [he1, mul_one]
    nlinarith
  have hρ : B.spectralRadius < s :=
    spectralRadius_lt_of_contract_lt_powVec (m := 1) hB (fun _ ↦ zero_lt_one) hlt
  have hZ : IsZTensor (example1Tensor B ε) := by
    intro idx ⟨j, k, hjk⟩
    change s * unitTensor 3 (Fin n) idx - B idx ≤ 0
    have hunit0 : unitTensor 3 (Fin n) idx = (0 : ℝ) := by
      rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right_iff]
      intro h; exact absurd ((h j).trans (h k).symm) hjk
    rw [hunit0, mul_zero, zero_sub, neg_nonpos]
    exact hB idx
  exact ⟨hZ, B, s, hB, hs_pos, hρ, rfl⟩

/-- **Example 5.3 (`anderson.tex`, line 636)**: Order-$3$ dimension-$n$ tensor with
diagonal $a_{iii} = 8$ and off-diagonal entries $a_{i+1,i,i} = a_{i,i-1,i} = a_{i,i,i+1} = -1/3$
for interior indices $2 \le i \le n - 1$ (in $1$-based indexing, i.e., $1 \le i \le n - 2$
in `Fin n`). -/
@[nolint defsWithUnderscore]
noncomputable def example4Tensor (n : ℕ) : Hypermatrix 3 (Fin n) ℝ :=
  fun idx ↦
    if idx 0 = idx 1 ∧ idx 1 = idx 2 then 8
    else if (1 ≤ (idx 1).1 ∧ (idx 1).1 + 1 < n ∧
          (idx 0).1 = (idx 1).1 + 1 ∧ idx 2 = idx 1) ∨
        (1 ≤ (idx 0).1 ∧ (idx 0).1 + 1 < n ∧
          (idx 1).1 + 1 = (idx 0).1 ∧ idx 2 = idx 0) ∨
        (1 ≤ (idx 0).1 ∧ (idx 0).1 + 1 < n ∧
          idx 1 = idx 0 ∧ (idx 2).1 = (idx 0).1 + 1) then
      -(1 / 3)
    else 0

/-- Definitional unfolding of `example4Tensor`. -/
lemma example4Tensor_def (n : ℕ) :
    example4Tensor n = fun idx ↦
      if idx 0 = idx 1 ∧ idx 1 = idx 2 then 8
      else if (1 ≤ (idx 1).1 ∧ (idx 1).1 + 1 < n ∧
            (idx 0).1 = (idx 1).1 + 1 ∧ idx 2 = idx 1) ∨
          (1 ≤ (idx 0).1 ∧ (idx 0).1 + 1 < n ∧
            (idx 1).1 + 1 = (idx 0).1 ∧ idx 2 = idx 0) ∨
          (1 ≤ (idx 0).1 ∧ (idx 0).1 + 1 < n ∧
            idx 1 = idx 0 ∧ (idx 2).1 = (idx 0).1 + 1) then
        -(1 / 3)
      else 0 := by
  rfl

/-- **Example 5.3**: `example4Tensor n` is a strong $\mathcal{M}$-tensor for every
dimension `n` (`[NeZero n]`). -/
theorem example4_isStrongMTensor (n : ℕ) [NeZero n] :
    IsStrongMTensor (example4Tensor n) := by
  let B : Hypermatrix 3 (Fin n) ℝ := (8 : ℝ) • unitTensor 3 (Fin n) - example4Tensor n
  have hB_nn : B.IsNonneg := by
    intro idx
    dsimp only [B]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases hdiag : idx 0 = idx 1 ∧ idx 1 = idx 2
    · have hall : ∀ s : Fin 3, idx s = idx 0 := fun s ↦ by
        fin_cases s <;> simp [hdiag.1, hdiag.2]
      have hunit1 : unitTensor 3 (Fin n) idx = (1 : ℝ) := by
        rw [unitTensor_apply_of_pos (Nat.succ_pos _)]
        simp [hall]
      have hex4 : example4Tensor n idx = 8 := by simp [example4Tensor, hdiag]
      rw [hunit1, hex4, mul_one]
    · have hnot : ¬ ∀ s : Fin 3, idx s = idx 0 := fun hall ↦
        hdiag ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm⟩
      have hcond : ¬ ∀ j : Fin 3, idx j = idx ⟨0, Nat.succ_pos 2⟩ := fun hall ↦
        hnot (fun s ↦ (hall s).trans (hall 0).symm)
      rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right hcond, mul_zero]
      simp only [example4Tensor, hdiag, ↓reduceIte]
      split_ifs <;> norm_num
  have hZ : IsZTensor (example4Tensor n) := by
    intro idx ⟨j, k, hjk⟩
    have hdiag : ¬ (idx 0 = idx 1 ∧ idx 1 = idx 2) := fun h ↦
      hjk (by fin_cases j <;> fin_cases k <;> simp [h.1, h.2])
    simp only [example4Tensor, hdiag, ↓reduceIte]
    split_ifs <;> norm_num
  have hB_lt : ∀ r : Fin n, contract B (fun _ ↦ 1) r < 8 * (1 : ℝ) ^ 2 := by
    intro r
    rw [contract_apply_succ]
    have hbound : ∀ t : Fin 2 → Fin n,
        B (Fin.cons r t) * ∏ s : Fin 2, (1 : ℝ) ≤
          (if (2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1) then 1 / 3 else 0) +
          (if ((t 0).1 + 1 = r.1 ∧ t 1 = r) then 1 / 3 else 0) +
          (if (t 0 = r ∧ (t 1).1 = r.1 + 1) then 1 / 3 else 0) := by
      intro t
      simp only [Finset.prod_const, one_pow, mul_one]
      let idx : Fin 3 → Fin n := Fin.cons r t
      change B idx ≤ _
      by_cases hdiag : idx 0 = idx 1 ∧ idx 1 = idx 2
      · have hall : ∀ s : Fin 3, idx s = idx 0 := fun s ↦ by
          fin_cases s <;> simp [hdiag.1, hdiag.2]
        have hunit1 : unitTensor 3 (Fin n) idx = (1 : ℝ) := by
          rw [unitTensor_apply_of_pos (Nat.succ_pos _)]
          simp [hall]
        have hex4 : example4Tensor n idx = 8 := by simp [example4Tensor, hdiag]
        have hB0 : B idx = 0 := by
          dsimp only [B]
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hunit1, hex4]
          ring
        rw [hB0]
        positivity
      · have hnot : ¬ ∀ s : Fin 3, idx s = idx 0 := fun hall ↦
          hdiag ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm⟩
        have hcond : ¬ ∀ j : Fin 3, idx j = idx ⟨0, Nat.succ_pos 2⟩ := fun hall ↦
          hnot (fun s ↦ (hall s).trans (hall 0).symm)
        have hB_val : B idx = -(example4Tensor n idx) := by
          dsimp only [B]
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right hcond, mul_zero, zero_sub]
        rw [hB_val, example4Tensor_def]
        dsimp only
        have h0 : idx 0 = r := rfl
        have h1 : idx 1 = t 0 := rfl
        have h2 : idx 2 = t 1 := rfl
        have hdiag' : ¬ (r = t 0 ∧ t 0 = t 1) := by
          simpa only [h0, h1, h2] using hdiag
        rw [h0, h1, h2]
        simp only [hdiag', ↓reduceIte]
        have hc1_nn : 0 ≤
            (if (2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1) then (1 / 3 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hc2_nn : 0 ≤
            (if ((t 0).1 + 1 = r.1 ∧ t 1 = r) then (1 / 3 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hc3_nn : 0 ≤
            (if (t 0 = r ∧ (t 1).1 = r.1 + 1) then (1 / 3 : ℝ) else 0) := by
          split_ifs <;> norm_num
        by_cases hbranch :
            (1 ≤ (t 0).1 ∧ (t 0).1 + 1 < n ∧ r.1 = (t 0).1 + 1 ∧ t 1 = t 0) ∨
            (1 ≤ r.1 ∧ r.1 + 1 < n ∧ (t 0).1 + 1 = r.1 ∧ t 1 = r) ∨
            (1 ≤ r.1 ∧ r.1 + 1 < n ∧ t 0 = r ∧ (t 1).1 = r.1 + 1)
        · simp only [hbranch, ↓reduceIte]
          norm_num
          rcases hbranch with ⟨h1', _, h3', h4'⟩ | ⟨_, _, h3', h4'⟩ | ⟨_, _, h3', h4'⟩
          · have p1 : 2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1 :=
              ⟨by omega, h4'.symm, h3'.symm⟩
            rw [ite_eq_left p1]
            linarith [hc1_nn, hc2_nn, hc3_nn]
          · have p2 : (t 0).1 + 1 = r.1 ∧ t 1 = r := ⟨h3', h4'⟩
            rw [ite_eq_left p2]
            linarith [hc1_nn, hc2_nn, hc3_nn]
          · have p3 : t 0 = r ∧ (t 1).1 = r.1 + 1 := ⟨h3', h4'⟩
            rw [ite_eq_left p3]
            linarith [hc1_nn, hc2_nn, hc3_nn]
        · simp only [hbranch, ↓reduceIte, neg_zero]
          linarith [hc1_nn, hc2_nn, hc3_nn]
    have hsum1 : ∑ t : Fin 2 → Fin n,
        (if (2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1) then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by
      by_cases hr : 2 ≤ r.1
      · let t₁ : Fin 2 → Fin n := fun _ ↦ ⟨r.1 - 1, by omega⟩
        calc ∑ t : Fin 2 → Fin n,
              (if (2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1) then (1 / 3 : ℝ) else 0)
            ≤ ∑ t : Fin 2 → Fin n, (if t = t₁ then (1 / 3 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              split_ifs with h1 h2
              · rfl
              · exfalso
                apply h2
                funext s
                match s with
                | 0 =>
                  have ht0 := h1.2.2
                  exact Fin.ext (by dsimp only [t₁]; omega)
                | 1 =>
                  have ht01 := congrArg Fin.val h1.2.1
                  have ht0 := h1.2.2
                  exact Fin.ext (by dsimp only [t₁]; omega)
              · norm_num
              · rfl
          _ = 1 / 3 := by simp
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro t _
          rw [ite_eq_right_iff]
          intro h
          exact absurd h.1 hr
    have hsum2 : ∑ t : Fin 2 → Fin n,
        (if ((t 0).1 + 1 = r.1 ∧ t 1 = r) then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by
      by_cases hr : 1 ≤ r.1
      · let t₂ : Fin 2 → Fin n := fun s ↦ if s = 0 then ⟨r.1 - 1, by omega⟩ else r
        calc ∑ t : Fin 2 → Fin n,
              (if ((t 0).1 + 1 = r.1 ∧ t 1 = r) then (1 / 3 : ℝ) else 0)
            ≤ ∑ t : Fin 2 → Fin n, (if t = t₂ then (1 / 3 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              split_ifs with h1 h2
              · rfl
              · exfalso
                apply h2
                funext s
                match s with
                | 0 =>
                  change t 0 = if (0 : Fin 2) = 0 then ⟨r.1 - 1, by omega⟩ else r
                  rw [ite_eq_left rfl]
                  have ht0 := h1.1
                  exact Fin.ext (by dsimp only; omega)
                | 1 =>
                  change t 1 = if (1 : Fin 2) = 0 then ⟨r.1 - 1, by omega⟩ else r
                  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
                  exact h1.2
              · norm_num
              · rfl
          _ = 1 / 3 := by simp
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro t _
          rw [ite_eq_right_iff]
          intro h
          exact absurd (by omega : 1 ≤ r.1) hr
    have hsum3 : ∑ t : Fin 2 → Fin n,
        (if (t 0 = r ∧ (t 1).1 = r.1 + 1) then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by
      by_cases hr : r.1 + 1 < n
      · let t₃ : Fin 2 → Fin n := fun s ↦ if s = 0 then r else ⟨r.1 + 1, hr⟩
        calc ∑ t : Fin 2 → Fin n,
              (if (t 0 = r ∧ (t 1).1 = r.1 + 1) then (1 / 3 : ℝ) else 0)
            ≤ ∑ t : Fin 2 → Fin n, (if t = t₃ then (1 / 3 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              split_ifs with h1 h2
              · rfl
              · exfalso
                apply h2
                funext s
                match s with
                | 0 =>
                  change t 0 = if (0 : Fin 2) = 0 then r else ⟨r.1 + 1, hr⟩
                  rw [ite_eq_left rfl]
                  exact h1.1
                | 1 =>
                  change t 1 = if (1 : Fin 2) = 0 then r else ⟨r.1 + 1, hr⟩
                  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
                  have ht1 := h1.2
                  exact Fin.ext (by dsimp only; omega)
              · norm_num
              · rfl
          _ = 1 / 3 := by simp
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro t _
          rw [ite_eq_right_iff]
          intro h
          have ht1 := (t 1).isLt
          exact absurd (by omega : r.1 + 1 < n) hr
    calc ∑ t : Fin 2 → Fin n, B (Fin.cons r t) * ∏ s : Fin 2, (1 : ℝ)
        ≤ ∑ t : Fin 2 → Fin n,
            ((if (2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1) then 1 / 3 else 0) +
             (if ((t 0).1 + 1 = r.1 ∧ t 1 = r) then 1 / 3 else 0) +
             (if (t 0 = r ∧ (t 1).1 = r.1 + 1) then 1 / 3 else 0)) :=
          Finset.sum_le_sum fun t _ ↦ hbound t
      _ = (∑ t : Fin 2 → Fin n,
            if (2 ≤ r.1 ∧ t 0 = t 1 ∧ (t 0).1 + 1 = r.1) then (1 / 3 : ℝ) else 0) +
          (∑ t : Fin 2 → Fin n,
            if ((t 0).1 + 1 = r.1 ∧ t 1 = r) then (1 / 3 : ℝ) else 0) +
          (∑ t : Fin 2 → Fin n,
            if (t 0 = r ∧ (t 1).1 = r.1 + 1) then (1 / 3 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 1 / 3 + 1 / 3 + 1 / 3 := add_le_add (add_le_add hsum1 hsum2) hsum3
      _ < 8 * (1 : ℝ) ^ 2 := by norm_num
  have hρ : B.spectralRadius < 8 :=
    spectralRadius_lt_of_contract_lt_powVec (m := 1) hB_nn (fun _ ↦ zero_lt_one) hB_lt
  have hAeq : example4Tensor n = (8 : ℝ) • unitTensor 3 (Fin n) - B := by
    dsimp only [B]
    exact (sub_sub_cancel ((8 : ℝ) • unitTensor 3 (Fin n)) (example4Tensor n)).symm
  exact ⟨hZ, B, 8, hB_nn, by norm_num, hρ, hAeq⟩

/-- **Example 5.4 (`\cite{xie}`)**: Nonnegative tensor $\mathcal{B} \in
\mathbb{R}^{[3, n]}$ with entries $b_{ijk} = |\sin((i+1) + (j+1) + (k+1))|$ (in $0$-based
`Fin n` indexing) and $\mathcal{A} = n^2 \mathcal{I}_3 - \mathcal{B}$. -/
@[nolint defsWithUnderscore]
noncomputable def example5Tensor (n : ℕ) : Hypermatrix 3 (Fin n) ℝ :=
  (n : ℝ) ^ 2 • unitTensor 3 (Fin n) -
    fun idx ↦ |Real.sin (((idx 0).1 + (idx 1).1 + (idx 2).1 + 3 : ℕ) : ℝ)|

/-- Definitional unfolding of `example5Tensor`. -/
lemma example5Tensor_def (n : ℕ) :
    example5Tensor n =
      (n : ℝ) ^ 2 • unitTensor 3 (Fin n) -
        fun idx ↦ |Real.sin (((idx 0).1 + (idx 1).1 + (idx 2).1 + 3 : ℕ) : ℝ)| := by
  rfl

private lemma abs_sin_add_abs_sin_add_one_lt_two (x : ℝ) :
    |Real.sin x| + |Real.sin (x + 1)| < 2 := by
  have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have h2 : |Real.sin (x + 1)| ≤ 1 := Real.abs_sin_le_one (x + 1)
  by_contra hge
  push Not at hge
  have hx_eq : |Real.sin x| = 1 := by linarith
  have hx1_eq : |Real.sin (x + 1)| = 1 := by linarith
  have hcos_x : Real.cos x = 0 := by
    have hsq : Real.sin x ^ 2 = 1 := by rw [← sq_abs, hx_eq, one_pow]
    have hpy := Real.cos_sq_add_sin_sq x
    nlinarith
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hcos1_lt : |Real.cos 1| < 1 := by
    have hpy := Real.cos_sq_add_sin_sq 1
    have hsq : Real.cos 1 ^ 2 < 1 := by nlinarith
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (Real.cos 1)]
  have heq : |Real.sin (x + 1)| = |Real.cos 1| := by
    rw [Real.sin_add, hcos_x, zero_mul, add_zero, abs_mul, hx_eq, one_mul]
  linarith

/-- **Example 5.4**: `example5Tensor n` is a strong $\mathcal{M}$-tensor for every
dimension `n` (`[NeZero n]`). -/
theorem example5_isStrongMTensor (n : ℕ) [NeZero n] :
    IsStrongMTensor (example5Tensor n) := by
  let B : Hypermatrix 3 (Fin n) ℝ :=
    fun idx ↦ |Real.sin (((idx 0).1 + (idx 1).1 + (idx 2).1 + 3 : ℕ) : ℝ)|
  have hB_nn : B.IsNonneg := fun _ ↦ abs_nonneg _
  have hη_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    positivity
  have hZ : IsZTensor (example5Tensor n) := by
    intro idx ⟨j, k, hjk⟩
    change (n : ℝ) ^ 2 * unitTensor 3 (Fin n) idx - B idx ≤ 0
    have hunit0 : unitTensor 3 (Fin n) idx = (0 : ℝ) := by
      rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right_iff]
      intro h; exact absurd ((h j).trans (h k).symm) hjk
    rw [hunit0, mul_zero, zero_sub, neg_nonpos]
    exact hB_nn idx
  have hB_lt : ∀ i : Fin n, contract B (fun _ ↦ 1) i < (n : ℝ) ^ 2 * (1 : ℝ) ^ 2 := by
    intro i
    rw [contract_apply_succ, one_pow, mul_one]
    simp only [Finset.prod_const, Finset.card_fin, one_pow, mul_one]
    rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn2
    · exact absurd (NeZero.pos n) (by omega)
    · subst hn1
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ (0 : Fin 1))]
      · have hpi1 : 0 < Real.pi - 3 := by linarith [Real.pi_gt_three]
        have hpi2 : Real.pi - 3 < Real.pi := by linarith
        have hsin3_pos : 0 < Real.sin 3 := by
          rw [← Real.sin_pi_sub 3]
          exact Real.sin_pos_of_pos_of_lt_pi hpi1 hpi2
        have hsin3_lt1 : Real.sin 3 < 1 := by
          rw [← Real.sin_pi_sub 3]
          exact (Real.sin_lt hpi1).trans (by linarith [Real.pi_lt_four])
        simpa [B] using abs_lt.mpr ⟨by linarith, hsin3_lt1⟩
      · intro t _ ht
        exact absurd (Subsingleton.elim t _) ht
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · let t₀ : Fin 2 → Fin n := fun _ ↦ ⟨0, by omega⟩
      let t₁ : Fin 2 → Fin n := fun s ↦ if s = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      have ht_ne : t₀ ≠ t₁ := by
        intro h
        have h1 := congrArg Fin.val (congrFun h 1)
        simp [t₀, t₁] at h1
      let s : Finset (Fin 2 → Fin n) := {t₀, t₁}
      have hs_sub : s ⊆ Finset.univ := Finset.subset_univ s
      rw [← Finset.sum_sdiff hs_sub]
      have hs_eq : ∑ t ∈ s, B (Fin.cons i t) = B (Fin.cons i t₀) + B (Fin.cons i t₁) := by
        simp [s, Finset.sum_pair ht_ne]
      have hpair_lt : B (Fin.cons i t₀) + B (Fin.cons i t₁) < 2 := by
        have ha0 : (Fin.cons i t₀ : Fin 3 → Fin n) 0 = i := rfl
        have ha1 : (Fin.cons i t₀ : Fin 3 → Fin n) 1 = t₀ 0 := rfl
        have ha2 : (Fin.cons i t₀ : Fin 3 → Fin n) 2 = t₀ 1 := rfl
        have hb0 : (Fin.cons i t₁ : Fin 3 → Fin n) 0 = i := rfl
        have hb1 : (Fin.cons i t₁ : Fin 3 → Fin n) 1 = t₁ 0 := rfl
        have hb2 : (Fin.cons i t₁ : Fin 3 → Fin n) 2 = t₁ 1 := rfl
        have h0 : B (Fin.cons i t₀) = |Real.sin (((i.1 + 3 : ℕ) : ℝ))| := by
          dsimp only [B]
          rw [ha0, ha1, ha2]
          simp [t₀]
        have h1 : B (Fin.cons i t₁) = |Real.sin (((i.1 + 3 : ℕ) : ℝ) + 1)| := by
          dsimp only [B]
          rw [hb0, hb1, hb2]
          have ht10 : t₁ 0 = ⟨0, by omega⟩ := by simp [t₁]
          have ht11 : t₁ 1 = ⟨1, by omega⟩ := by
            simp only [t₁]
            exact ite_eq_right (by decide : (1 : Fin 2) ≠ 0)
          rw [ht10, ht11]
          congr 2
          push_cast
          ring
        rw [h0, h1]
        exact abs_sin_add_abs_sin_add_one_lt_two _
      have hrest_le :
          ∑ t ∈ Finset.univ \ s, B (Fin.cons i t) ≤ ((n : ℝ) ^ 2 - 2) := by
        calc ∑ t ∈ Finset.univ \ s, B (Fin.cons i t)
            ≤ ∑ _t ∈ Finset.univ \ s, (1 : ℝ) :=
              Finset.sum_le_sum fun t _ ↦ Real.abs_sin_le_one _
          _ = ((Finset.univ \ s).card : ℝ) := by simp
          _ = (n : ℝ) ^ 2 - 2 := by
              have hcard_u : (Finset.univ : Finset (Fin 2 → Fin n)).card = n ^ 2 := by
                simp
              have hcard_s : s.card = 2 := Finset.card_pair ht_ne
              rw [Finset.card_sdiff_of_subset hs_sub, hcard_u, hcard_s,
                Nat.cast_sub (by nlinarith)]
              push_cast
              ring
      rw [hs_eq]
      linarith
  have hρ : B.spectralRadius < (n : ℝ) ^ 2 :=
    spectralRadius_lt_of_contract_lt_powVec (m := 1) hB_nn (fun _ ↦ zero_lt_one) hB_lt
  exact ⟨hZ, B, (n : ℝ) ^ 2, hB_nn, hη_pos, hρ, rfl⟩

end NumericalExamples

end Papers.arxiv_2211_10857
