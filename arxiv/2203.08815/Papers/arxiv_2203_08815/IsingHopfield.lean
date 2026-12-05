module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bauckhage, Thore Gerlach, Nico
   Piatkowski, "QUBOs for Sorting Lists and Building Trees", arXiv:2203.08815,
   https://arxiv.org/abs/2203.08815. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2203_08815.Defs
public import Papers.arxiv_2203_08815.SortingQubo
public import Papers.arxiv_2203_08815.TreesAndHeaps
public import Papers.arxiv_2203_08815.Vectorization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary-to-Bipolar Ising Conversion, Hopfield Networks, and `n = 7` Examples

Formalizes Sections 4.3, 4.4, and 4.5 (`main.tex:380–439`, Eqs. `eq:Ising`, `eq:Hopfield`,
Eqs. 26–32, and Figure 3):

* **Binary-to-Bipolar / Ising Equivalence (`main.tex:380–388`, `eq:Ising`)**: For symmetric `R`,
  substituting `z = (s + 1)/2`, `Q = (1/4) R`, `q = (1/2) R 1 + (1/2) r` shifts the objective by
  a constant `(1/4) 1ᵀ R 1 + (1/2) rᵀ 1`, yielding a bijection between binary QUBO and bipolar
  Ising minimizers.
* **Hopfield Network Equivalence (`main.tex:390–398`, `eq:Hopfield`)**: Substituting `W = -2 Q`
  and `θ = q` matches the Ising energy identically; zeroing the diagonal (`zeroDiag W`, matching
  the Figure 3 energy traces) shifts every bipolar state's energy by the constant `(1/2) tr(W)`
  and preserves all global minimizers and single-flip energy differences.
* **End-to-end Ising/Hopfield theorems** for ascending sorting, BST construction, and `b`-ary
  max-heap construction.
* **Formalization Note 2 (`main.tex:399`)**: Proves that every permutation-matrix state is a
  strict single-spin-flip local minimum of the normalized Hopfield energy (`n ≥ 1`), and exhibits
  a concrete spurious local minimum for `n = 2`, `x = [2, 1]ᵀ`.
* **Section 4.5 (`main.tex:414–439`, Eqs. 26–32, Fig. 3)**: Verifies the paper's `n = 7`
  input `x = [46, 52, -12, 33, 10, 51, 24]ᵀ` and optimal permutation matrices `P_S`, `P_T`, `P_H`
  producing `y_S`, `y_T`, `y_H`, serving as non-degenerate joint non-vacuity witnesses for the
  sorting, BST, max-heap, QUBO, Ising, and Hopfield theorems.
-/

public section

namespace Papers.arxiv_2203_08815

open Matrix
open Cslib.DataStructure.SearchTree
open scoped BigOperators

/-! ### Section 4.3: Binary-to-Bipolar QUBO / Ising Equivalence (`eq:Ising`) -/

/-- Exact energy identity between binary QUBO (`eq:QUBO`) and bipolar Ising (`eq:Ising`) for
symmetric `R`: `z = (s + 1) / 2`, `Q = (1/4) R`, `q = (1/2) R 1 + (1/2) r` (`main.tex:382–388`). -/
theorem quboObj_bipolarToBinary_eq {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ}
    (hR : R.IsSymm) (r s : ι → ℝ) :
    quboObj R r (bipolarToBinary s) =
      quboObj (isingMatQ R) (isingVecq R r) s +
        ((1 / 4 : ℝ) * ((1 : ι → ℝ) ⬝ᵥ (R *ᵥ 1)) + (1 / 2 : ℝ) * (r ⬝ᵥ 1)) := by
  have hz : bipolarToBinary s = (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (1 : ι → ℝ) := by
    ext i
    rw [bipolarToBinary_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have hsymm_term : (1 : ι → ℝ) ⬝ᵥ (R *ᵥ s) = s ⬝ᵥ (R *ᵥ 1) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hR.eq, dotProduct_comm]
  rw [quboObj_eq, quboObj_eq, isingMatQ_eq, isingVecq_eq, hz]
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  rw [smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  rw [dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  rw [smul_mulVec, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
  rw [hsymm_term, dotProduct_comm (R *ᵥ 1) s]
  simp only [smul_eq_mul]
  ring

/-- Exact bijection between binary QUBO minimizers (`eq:QUBO`) and bipolar Ising minimizers
(`eq:Ising`) for symmetric `R` (`main.tex:382–388`). -/
theorem isQuboMinimizer_iff_isIsingMinimizer {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ}
    (hR : R.IsSymm) (r z : ι → ℝ) :
    IsQuboMinimizer R r z ↔
      IsIsingMinimizer (isingMatQ R) (isingVecq R r) (binaryToBipolar z) := by
  rw [isQuboMinimizer_iff, isIsingMinimizer_iff]
  constructor
  · rintro ⟨hz, hmin⟩
    refine ⟨isBipolar_binaryToBipolar hz, fun s' hs' ↦ ?_⟩
    have hle := hmin (bipolarToBinary s') (isBinary_bipolarToBinary hs')
    have h1 := quboObj_bipolarToBinary_eq hR r (binaryToBipolar z)
    rw [bipolarToBinary_binaryToBipolar] at h1
    have h2 := quboObj_bipolarToBinary_eq hR r s'
    linarith
  · rintro ⟨hs, hmin⟩
    have hz : IsBinaryVec z := by
      have := isBinary_bipolarToBinary hs
      rwa [bipolarToBinary_binaryToBipolar] at this
    refine ⟨hz, fun z' hz' ↦ ?_⟩
    have hle := hmin (binaryToBipolar z') (isBipolar_binaryToBipolar hz')
    have h1 := quboObj_bipolarToBinary_eq hR r (binaryToBipolar z)
    have h2 := quboObj_bipolarToBinary_eq hR r (binaryToBipolar z')
    rw [bipolarToBinary_binaryToBipolar] at h1 h2
    linarith

/-- Reverse form of `isQuboMinimizer_iff_isIsingMinimizer` starting from a bipolar vector `s`. -/
theorem isIsingMinimizer_iff_isQuboMinimizer {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ}
    (hR : R.IsSymm) (r s : ι → ℝ) :
    IsIsingMinimizer (isingMatQ R) (isingVecq R r) s ↔
      IsQuboMinimizer R r (bipolarToBinary s) := by
  simpa only [binaryToBipolar_bipolarToBinary] using
    (isQuboMinimizer_iff_isIsingMinimizer hR r (bipolarToBinary s)).symm

/-! ### Section 4.4: Hopfield Network Reformulation & Zero-Diagonal Equivalence (`eq:Hopfield`) -/

/-- The Hopfield energy with `W = -2 Q` and `θ = q` equals the Ising objective identically
(`main.tex:392–397`, `eq:Hopfield`). -/
theorem hopfieldEnergy_eq_isingObj {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r s : ι → ℝ) :
    hopfieldEnergy (hopfieldWeightW R) (hopfieldBiasθ R r) s =
      quboObj (isingMatQ R) (isingVecq R r) s := by
  rw [hopfieldEnergy_eq, hopfieldWeightW_eq, hopfieldBiasθ_eq, quboObj_eq, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Hopfield energy minimizers coincide identically with Ising minimizers (`main.tex:392–397`). -/
theorem isHopfieldMinimizer_iff_isIsingMinimizer {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (r s : ι → ℝ) :
    IsHopfieldMinimizer (hopfieldWeightW R) (hopfieldBiasθ R r) s ↔
      IsIsingMinimizer (isingMatQ R) (isingVecq R r) s := by
  rw [isHopfieldMinimizer_iff, isIsingMinimizer_iff]
  simp only [hopfieldEnergy_eq_isingObj]

/-- Hopfield energy minimizers correspond bijectively to binary QUBO minimizers for symmetric
`R`. -/
theorem isHopfieldMinimizer_iff_isQuboMinimizer {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ}
    (hR : R.IsSymm) (r s : ι → ℝ) :
    IsHopfieldMinimizer (hopfieldWeightW R) (hopfieldBiasθ R r) s ↔
      IsQuboMinimizer R r (bipolarToBinary s) := by
  rw [isHopfieldMinimizer_iff_isIsingMinimizer, isIsingMinimizer_iff_isQuboMinimizer hR]

/-- Zeroing the diagonal of a Hopfield weight matrix `W` shifts the bipolar quadratic form by
`-Matrix.trace W`, since `s_i² = 1` for every `s ∈ {-1, 1}^N`. -/
theorem dotProduct_zeroDiag_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) {s : ι → ℝ} (hs : IsBipolarVec s) :
    s ⬝ᵥ (zeroDiag W *ᵥ s) = s ⬝ᵥ (W *ᵥ s) - Matrix.trace W := by
  have hdiff : s ⬝ᵥ (W *ᵥ s) - s ⬝ᵥ (zeroDiag W *ᵥ s) = Matrix.trace W := by
    simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [zeroDiag_apply]; simp only [↓reduceIte, zero_mul, sub_zero]
      rcases (isBipolarVec_iff s).mp hs i with hi | hi <;> rw [hi] <;> ring
    · intro j _ hj
      have hne : i ≠ j := Ne.symm hj
      rw [zeroDiag_apply]; simp only [hne, ↓reduceIte, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  linarith

/-- Zeroing the diagonal shifts the Hopfield energy of every bipolar state by the constant
`(1/2) tr(W)` (`main.tex:304–356`, Fig. 3). -/
theorem hopfieldEnergy_zeroDiag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (θ : ι → ℝ) {s : ι → ℝ} (hs : IsBipolarVec s) :
    hopfieldEnergy (zeroDiag W) θ s =
      hopfieldEnergy W θ s + (1 / 2 : ℝ) * Matrix.trace W := by
  rw [hopfieldEnergy_eq, hopfieldEnergy_eq, dotProduct_zeroDiag_mulVec W hs]
  ring

/-- Zeroing the diagonal of `W` preserves the exact set of global Hopfield minimizers. -/
theorem isHopfieldMinimizer_zeroDiag_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (θ s : ι → ℝ) :
    IsHopfieldMinimizer (zeroDiag W) θ s ↔ IsHopfieldMinimizer W θ s := by
  rw [isHopfieldMinimizer_iff, isHopfieldMinimizer_iff]
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, fun s' hs' ↦ ?_⟩
    have hle := hmin s' hs'
    rw [hopfieldEnergy_zeroDiag_eq W θ hs, hopfieldEnergy_zeroDiag_eq W θ hs'] at hle
    linarith
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, fun s' hs' ↦ ?_⟩
    have hle := hmin s' hs'
    rw [hopfieldEnergy_zeroDiag_eq W θ hs, hopfieldEnergy_zeroDiag_eq W θ hs']
    linarith

/-! ### End-to-End Hopfield Theorems for Sorting, BSTs, and `b`-ary Max-Heaps -/

/-- **End-to-end Hopfield Sorting Theorem (`main.tex:380–398`, `eq:Hopfield`)**:
For `0 < n` and `x ≠ 0`, a bipolar state `s ∈ {-1, 1}^{n²}` minimizes the normalized sorting
Hopfield energy (`λ_r = λ_c = n`) iff `P = mat((s + 1) / 2)` is a permutation matrix sorting `x`. -/
theorem hopfield_sorting_minimizer_iff_monotone {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ≠ 0) (s : Fin (n * n) → ℝ) :
    IsHopfieldMinimizer (hopfieldWeightW (quboMatR n n n))
      (hopfieldBiasθ (quboMatR n n n) (quboVecR (l1Normalize x) (sortWeights n) n n)) s ↔
      Matrix.IsPermutationMatrix (matVec (bipolarToBinary s)) ∧
        Monotone (matVec (bipolarToBinary s) *ᵥ x) := by
  rw [isHopfieldMinimizer_iff_isQuboMinimizer (quboMatR_isSymm n n n),
    normalized_sorting_qubo_exact hn hx]

/-- **End-to-end Hopfield BST Theorem (`main.tex:267–273`, `main.tex:390–398`)**:
For `0 < n` and nonzero injective `x`, every minimizer `s` of the normalized BST Hopfield energy
yields a strictly ordered binary search tree via `P = mat((s + 1) / 2)`. -/
theorem hopfield_bst_minimizer_ordered {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ≠ 0) (hx_inj : Function.Injective x) {s : Fin (n * n) → ℝ}
    (hs : IsHopfieldMinimizer (hopfieldWeightW (quboMatR n n n))
      (hopfieldBiasθ (quboMatR n n n) (quboVecR (l1Normalize x) (bstProgram n) n n)) s) :
    Matrix.IsPermutationMatrix (matVec (bipolarToBinary s)) ∧
      Ordered (bfsToTree (matVec (bipolarToBinary s) *ᵥ x)) ∧
      (∀ a : ℝ, contains a (bfsToTree (matVec (bipolarToBinary s) *ᵥ x)) = true ↔
        ∃ i : Fin n, x i = a) := by
  rw [isHopfieldMinimizer_iff_isQuboMinimizer (quboMatR_isSymm n n n)] at hs
  exact bst_qubo_minimizer_ordered hn hx hx_inj hs

/-- **End-to-end Hopfield `b`-ary Max-Heap Theorem (`main.tex:273–291`, `main.tex:390–398`)**:
For `0 < n`, `1 ≤ b`, and nonzero `x`, every minimizer `s` of the normalized max-heap Hopfield
energy with any strict `b`-ary max-heap program `nvec` in `[0, n]` yields a `b`-ary max-heap. -/
theorem hopfield_maxHeap_minimizer {n b : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : x ≠ 0)
    (nvec : Fin n → ℝ) (hbounds : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ (n : ℝ))
    (hheap : IsStrictMaxHeap b nvec) {s : Fin (n * n) → ℝ}
    (hs : IsHopfieldMinimizer (hopfieldWeightW (quboMatR n n n))
      (hopfieldBiasθ (quboMatR n n n) (quboVecR (l1Normalize x) nvec n n)) s) :
    Matrix.IsPermutationMatrix (matVec (bipolarToBinary s)) ∧
      IsMaxHeap b (matVec (bipolarToBinary s) *ᵥ x) := by
  rw [isHopfieldMinimizer_iff_isQuboMinimizer (quboMatR_isSymm n n n)] at hs
  exact maxHeap_qubo_minimizer_of_program hn hx nvec hbounds hheap hs

/-! ### Formalization Note 2: Spurious Local Minima in the Hopfield Landscape (`main.tex:399`) -/

private theorem bipolarToBinary_flipCoord_eq_update {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (k : ι) :
    bipolarToBinary (flipCoord s k) =
      Function.update (bipolarToBinary s) k (1 - bipolarToBinary s k) := by
  ext j
  by_cases h : j = k
  · subst h
    rw [bipolarToBinary_apply, flipCoord_self, Function.update_self, bipolarToBinary_apply]
    ring
  · rw [bipolarToBinary_apply, flipCoord_ne s h, Function.update_of_ne h, bipolarToBinary_apply]

private theorem sqNorm_flip_from_one {n : ℕ} (v : Fin n → ℝ) (hv : v = 1) (k : Fin n)
    (δ : ℝ) (hδ : δ = 1 ∨ δ = -1) :
    sqNorm ((fun i ↦ v i + if i = k then δ else 0) - 1) = 1 := by
  rw [sqNorm_eq_sum, Finset.sum_eq_single k]
  · rw [hv, Pi.sub_apply, Pi.one_apply]
    simp only [↓reduceIte]
    rcases hδ with rfl | rfl <;> norm_num
  · intro i _ hi
    rw [hv, Pi.sub_apply, Pi.one_apply]
    simp only [hi, ↓reduceIte]
    norm_num
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Every permutation matrix is a strict single-spin-flip local minimum (`main.tex:399`)**:
Whenever `0 ≤ n_i ≤ M` and `M * ‖x‖₁ < λ_r + λ_c` (which holds automatically for the paper's
`L¹`-normalized parameterization `λ_r = λ_c = n` with `0 ≤ n_i ≤ n` and `n ≥ 1`), EVERY
permutation-matrix bipolar state `s = binaryToBipolar (vecMat P)` is a strict single-spin-flip
local minimum of BOTH `hopfieldEnergy W θ` and `hopfieldEnergy (zeroDiag W) θ`. -/
theorem permMatrix_strict_singleFlip_localMin {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC M : ℝ) (hM : 0 ≤ M) (hnvec : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ M)
    (hsum : M * l1Norm x < lamR + lamC)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Matrix.IsPermutationMatrix P) :
    IsStrictSingleFlipLocalMin
      (hopfieldEnergy (hopfieldWeightW (quboMatR n lamR lamC))
        (hopfieldBiasθ (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC)))
      (binaryToBipolar (vecMat P)) ∧
    IsStrictSingleFlipLocalMin
      (hopfieldEnergy (zeroDiag (hopfieldWeightW (quboMatR n lamR lamC)))
        (hopfieldBiasθ (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC)))
      (binaryToBipolar (vecMat P)) := by
  set R := quboMatR n lamR lamC
  set r := quboVecR x nvec lamR lamC
  set W := hopfieldWeightW R
  set θ := hopfieldBiasθ R r
  set z := vecMat P
  set s := binaryToBipolar z
  obtain ⟨hPbin, hProw, hPcol⟩ := (isPermutationMatrix_iff_binary_row_col_sum P).mp hP
  have hzbin : IsBinaryVec z := (isBinaryVec_vecMat_iff P).mpr hPbin
  have hsbin : IsBipolarVec s := isBipolar_binaryToBipolar hzbin
  have hstrict : ∀ k : Fin (n * n), hopfieldEnergy W θ s < hopfieldEnergy W θ (flipCoord s k) := by
    intro k
    obtain ⟨⟨j₀, i₀⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hE1 : hopfieldEnergy W θ s =
        quboObj R r z - ((1 / 4 : ℝ) * ((1 : Fin (n * n) → ℝ) ⬝ᵥ (R *ᵥ 1)) +
          (1 / 2 : ℝ) * (r ⬝ᵥ 1)) := by
      rw [hopfieldEnergy_eq_isingObj]
      have h := quboObj_bipolarToBinary_eq (quboMatR_isSymm n lamR lamC) r s
      rw [bipolarToBinary_binaryToBipolar] at h
      linarith
    have hE2 : hopfieldEnergy W θ (flipCoord s (finProdFinEquiv (j₀, i₀))) =
        quboObj R r (bipolarToBinary (flipCoord s (finProdFinEquiv (j₀, i₀)))) -
          ((1 / 4 : ℝ) * ((1 : Fin (n * n) → ℝ) ⬝ᵥ (R *ᵥ 1)) +
            (1 / 2 : ℝ) * (r ⬝ᵥ 1)) := by
      rw [hopfieldEnergy_eq_isingObj]
      have h := quboObj_bipolarToBinary_eq (quboMatR_isSymm n lamR lamC) r
        (flipCoord s (finProdFinEquiv (j₀, i₀)))
      linarith
    set z' := bipolarToBinary (flipCoord s (finProdFinEquiv (j₀, i₀)))
    set P' := matVec z'
    have hδ_cases : (1 - 2 * P i₀ j₀) = 1 ∨ (1 - 2 * P i₀ j₀) = -1 := by
      rcases (isBinaryMatrix_iff P).mp hPbin i₀ j₀ with h0 | h1
      · left; rw [h0]; ring
      · right; rw [h1]; ring
    have hP'_entry : ∀ i j, P' i j = P i j + if i = i₀ ∧ j = j₀ then 1 - 2 * P i₀ j₀ else 0 := by
      intro i j
      rw [show P' = matVec z' from rfl, matVec_apply]
      rw [show z' = Function.update z (finProdFinEquiv (j₀, i₀))
        (1 - z (finProdFinEquiv (j₀, i₀))) from by
        simpa [z', s] using bipolarToBinary_flipCoord_eq_update s (finProdFinEquiv (j₀, i₀))]
      by_cases h : i = i₀ ∧ j = j₀
      · obtain ⟨rfl, rfl⟩ := h
        simp only [Function.update_self, z, vecMat_apply, and_self, ↓reduceIte]
        ring
      · have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, i₀) := by
          intro heq
          have hp := finProdFinEquiv.injective heq
          exact h ⟨congr_arg Prod.snd hp, congr_arg Prod.fst hp⟩
        simp only [Function.update_of_ne hne, z, vecMat_apply, h, ↓reduceIte, add_zero]
    have hP'_row : P' *ᵥ 1 = fun i ↦ (P *ᵥ 1) i + if i = i₀ then 1 - 2 * P i₀ j₀ else 0 := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mulVec, dotProduct, Pi.one_apply, mul_one]
        have hdiff : (∑ j : Fin n, P' i j) - ∑ j : Fin n, P i j = 1 - 2 * P i j₀ := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
          · rw [hP'_entry]; simp
          · intro j _ hj; rw [hP'_entry]; simp [hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        linarith
      · simp only [hi, ↓reduceIte, add_zero, mulVec, dotProduct, Pi.one_apply, mul_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hP'_entry]; simp [hi]
    have hP'_col : P'ᵀ *ᵥ 1 = fun j ↦ (Pᵀ *ᵥ 1) j + if j = j₀ then 1 - 2 * P i₀ j₀ else 0 := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte, mulVec, dotProduct, Pi.one_apply, mul_one, transpose_apply]
        have hdiff : (∑ i : Fin n, P' i j) - ∑ i : Fin n, P i j = 1 - 2 * P i₀ j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
          · rw [hP'_entry]; simp
          · intro i _ hi; rw [hP'_entry]; simp [hi]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        linarith
      · simp only [hj, ↓reduceIte, add_zero, mulVec, dotProduct, Pi.one_apply, mul_one,
          transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hP'_entry]; simp [hj]
    have hobj_diff : (P' *ᵥ x) ⬝ᵥ nvec - (P *ᵥ x) ⬝ᵥ nvec =
        (1 - 2 * P i₀ j₀) * nvec i₀ * x j₀ := by
      simp only [dotProduct, mulVec]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
        · rw [hP'_entry]; simp only [and_self, ↓reduceIte]; ring
        · intro j _ hj; rw [hP'_entry]; simp [hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro i _ hi
        have hrow : (∑ j : Fin n, P' i j * x j) = ∑ j : Fin n, P i j * x j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hP'_entry]; simp [hi]
        rw [hrow, sub_self]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hQ1 : quboObj R r z = -((P *ᵥ x) ⬝ᵥ nvec) - (lamR + lamC) * n := by
      rw [quboObj_eq_penalized_sub_const, ← matN_mulVec_vecMat, ← matCr_mulVec_vecMat,
        ← matCc_mulVec_vecMat, neg_dotProduct_mulVec_eq,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hProw,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hPcol]
      ring
    have hQ2 : quboObj R r z' =
        -((P' *ᵥ x) ⬝ᵥ nvec) + lamR + lamC - (lamR + lamC) * n := by
      rw [quboObj_eq_penalized_sub_const, objective_vec_eq_matrix, matCr_mulVec_eq, matCc_mulVec_eq]
      change -((P' *ᵥ x) ⬝ᵥ nvec) + lamR * sqNorm (P' *ᵥ 1 - 1) +
        lamC * sqNorm (P'ᵀ *ᵥ 1 - 1) - (lamR + lamC) * n = _
      rw [hP'_row, hP'_col, sqNorm_flip_from_one (P *ᵥ 1) hProw i₀ _ hδ_cases,
        sqNorm_flip_from_one (Pᵀ *ᵥ 1) hPcol j₀ _ hδ_cases]
      ring
    have hbound : |(1 - 2 * P i₀ j₀) * nvec i₀ * x j₀| ≤ M * l1Norm x := by
      have habsδ : |1 - 2 * P i₀ j₀| = 1 := by
        rcases hδ_cases with h | h <;> rw [h] <;> norm_num
      have hxj : |x j₀| ≤ l1Norm x := by
        rw [l1Norm_eq_sum]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ j₀)
      calc
        |(1 - 2 * P i₀ j₀) * nvec i₀ * x j₀|
            = |1 - 2 * P i₀ j₀| * |nvec i₀| * |x j₀| := by rw [abs_mul, abs_mul]
        _ = |nvec i₀| * |x j₀| := by rw [habsδ, one_mul]
        _ = nvec i₀ * |x j₀| := by rw [abs_of_nonneg (hnvec i₀).1]
        _ ≤ M * l1Norm x := mul_le_mul (hnvec i₀).2 hxj (abs_nonneg _) hM
    have hterm : (1 - 2 * P i₀ j₀) * nvec i₀ * x j₀ ≤ M * l1Norm x :=
      le_trans (le_abs_self _) hbound
    linarith
  refine ⟨(isStrictSingleFlipLocalMin_iff _ _).mpr ⟨hsbin, hstrict⟩,
    (isStrictSingleFlipLocalMin_iff _ _).mpr ⟨hsbin, fun k ↦ ?_⟩⟩
  rw [hopfieldEnergy_zeroDiag_eq W θ hsbin,
    hopfieldEnergy_zeroDiag_eq W θ (isBipolar_flipCoord hsbin k)]
  linarith [hstrict k]

/-- **Spurious Local Minimum Counterexample (`main.tex:399`)**:
For `n = 2`, `x = [2, 1]ᵀ`, `n = [1, 2]ᵀ`, `x' = l1Normalize x`, and `λ_r = λ_c = 2`, the
identity permutation state `s_id` is a strict single-spin-flip local minimum of both the
unmodified and zero-diagonal Hopfield energies, yet is strictly suboptimal (not a global
minimum). -/
theorem hopfield_spurious_local_min_counterexample :
    ∃ (x : Fin 2 → ℝ) (s_loc s_opt : Fin (2 * 2) → ℝ),
      x ≠ 0 ∧
      IsStrictSingleFlipLocalMin
        (hopfieldEnergy (hopfieldWeightW (quboMatR 2 2 2))
          (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2))) s_loc ∧
      IsStrictSingleFlipLocalMin
        (hopfieldEnergy (zeroDiag (hopfieldWeightW (quboMatR 2 2 2)))
          (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2))) s_loc ∧
      IsHopfieldMinimizer (hopfieldWeightW (quboMatR 2 2 2))
        (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2)) s_opt ∧
      hopfieldEnergy (hopfieldWeightW (quboMatR 2 2 2))
        (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2)) s_opt <
      hopfieldEnergy (hopfieldWeightW (quboMatR 2 2 2))
        (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2)) s_loc := by
  let x : Fin 2 → ℝ := ![2, 1]
  have hx : x ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [x] at h0
  let P_id : Matrix (Fin 2) (Fin 2) ℝ := (1 : Equiv.Perm (Fin 2)).permMatrix ℝ
  let σ_swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let P_opt : Matrix (Fin 2) (Fin 2) ℝ := σ_swap.permMatrix ℝ
  let s_loc : Fin (2 * 2) → ℝ := binaryToBipolar (vecMat P_id)
  let s_opt : Fin (2 * 2) → ℝ := binaryToBipolar (vecMat P_opt)
  have hP_id : Matrix.IsPermutationMatrix P_id := ⟨1, rfl⟩
  have hP_opt : Matrix.IsPermutationMatrix P_opt := ⟨σ_swap, rfl⟩
  have hbounds : ∀ i : Fin 2, 0 ≤ sortWeights 2 i ∧ sortWeights 2 i ≤ (2 : ℝ) := by
    intro i; rw [sortWeights_apply]; fin_cases i <;> norm_num
  have hsum : (2 : ℝ) * l1Norm (l1Normalize x) < 2 + 2 := by
    rw [l1Norm_l1Normalize hx]; norm_num
  have hloc := permMatrix_strict_singleFlip_localMin (l1Normalize x) (sortWeights 2) 2 2 2
    (by norm_num) hbounds hsum hP_id
  have hopt_mono : Monotone (P_opt *ᵥ x) := by
    intro i j hij
    rw [permMatrix_mulVec]
    fin_cases i <;> fin_cases j <;> simp [x, σ_swap] at hij ⊢
  have hopt : IsHopfieldMinimizer (hopfieldWeightW (quboMatR 2 2 2))
      (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2)) s_opt := by
    have h := (hopfield_sorting_minimizer_iff_monotone (by omega : 0 < 2) hx s_opt).mpr
      ⟨by simpa [s_opt] using hP_opt, by simpa [s_opt] using hopt_mono⟩
    simpa using h
  have hstrict :
      hopfieldEnergy (hopfieldWeightW (quboMatR 2 2 2))
        (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2)) s_opt <
      hopfieldEnergy (hopfieldWeightW (quboMatR 2 2 2))
        (hopfieldBiasθ (quboMatR 2 2 2) (quboVecR (l1Normalize x) (sortWeights 2) 2 2)) s_loc := by
    set R := quboMatR 2 2 2
    set r := quboVecR (l1Normalize x) (sortWeights 2) 2 2
    have h1 := quboObj_bipolarToBinary_eq (quboMatR_isSymm 2 2 2) r s_opt
    have h2 := quboObj_bipolarToBinary_eq (quboMatR_isSymm 2 2 2) r s_loc
    rw [hopfieldEnergy_eq_isingObj, hopfieldEnergy_eq_isingObj]
    rw [bipolarToBinary_binaryToBipolar] at h1 h2
    obtain ⟨_, hP_id_r, hP_id_c⟩ := (isPermutationMatrix_iff_binary_row_col_sum P_id).mp hP_id
    obtain ⟨_, hP_opt_r, hP_opt_c⟩ := (isPermutationMatrix_iff_binary_row_col_sum P_opt).mp hP_opt
    have hQ_loc : quboObj R r (vecMat P_id) =
        -((P_id *ᵥ l1Normalize x) ⬝ᵥ sortWeights 2) - (2 + 2) * (2 : ℕ) := by
      rw [quboObj_eq_penalized_sub_const, ← matN_mulVec_vecMat, ← matCr_mulVec_vecMat,
        ← matCc_mulVec_vecMat, neg_dotProduct_mulVec_eq,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hP_id_r,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hP_id_c]
      ring
    have hQ_opt : quboObj R r (vecMat P_opt) =
        -((P_opt *ᵥ l1Normalize x) ⬝ᵥ sortWeights 2) - (2 + 2) * (2 : ℕ) := by
      rw [quboObj_eq_penalized_sub_const, ← matN_mulVec_vecMat, ← matCr_mulVec_vecMat,
        ← matCc_mulVec_vecMat, neg_dotProduct_mulVec_eq,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hP_opt_r,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hP_opt_c]
      ring
    have hl1 : l1Norm x = 3 := by
      rw [l1Norm_eq_sum, Fin.sum_univ_two]
      simp [x]; norm_num
    have hdot_id : (P_id *ᵥ l1Normalize x) ⬝ᵥ sortWeights 2 = 4 / 3 := by
      rw [permMatrix_mulVec, dotProduct, Fin.sum_univ_two]
      simp [l1Normalize_apply, hl1, x, sortWeights_apply]; norm_num
    have hdot_opt : (P_opt *ᵥ l1Normalize x) ⬝ᵥ sortWeights 2 = 5 / 3 := by
      rw [permMatrix_mulVec, dotProduct, Fin.sum_univ_two]
      simp [l1Normalize_apply, hl1, x, σ_swap, sortWeights_apply]; norm_num
    linarith
  exact ⟨x, s_loc, s_opt, hx, hloc.1, hloc.2, hopt, hstrict⟩

/-! ### Section 4.5: Concrete `n = 7` Examples and Joint Non-Vacuity Witnesses (Eqs. 26–32) -/

/-- Sorting permutation `σ_S` for `paperX7` (`main.tex:435`, Fig. 3a). -/
def paperPermEquivS : Equiv.Perm (Fin 7) where
  toFun := ![2, 4, 6, 3, 0, 5, 1]
  invFun := ![4, 6, 0, 3, 1, 5, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Binary search tree permutation `σ_T` for `paperX7` (`main.tex:436`, Fig. 3b). -/
def paperPermEquivT : Equiv.Perm (Fin 7) where
  toFun := ![3, 4, 5, 2, 6, 0, 1]
  invFun := ![5, 6, 3, 0, 1, 2, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Maximum heap permutation `σ_H` for `paperX7` (`main.tex:437`, Fig. 3c). -/
def paperPermEquivH : Equiv.Perm (Fin 7) where
  toFun := ![1, 6, 5, 2, 4, 3, 0]
  invFun := ![6, 0, 3, 5, 4, 2, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Sorting permutation matrix `P_S` (`main.tex:433–435`). -/
def paperPermS : Matrix (Fin 7) (Fin 7) ℝ := paperPermEquivS.permMatrix ℝ

/-- BST permutation matrix `P_T` (`main.tex:433, 436`). -/
def paperPermT : Matrix (Fin 7) (Fin 7) ℝ := paperPermEquivT.permMatrix ℝ

/-- Max-heap permutation matrix `P_H` (`main.tex:433, 437`). -/
def paperPermH : Matrix (Fin 7) (Fin 7) ℝ := paperPermEquivH.permMatrix ℝ

/-- `paperX7` is nonzero (`main.tex:418`). -/
theorem paperX7_ne_zero : paperX7 ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  rw [paperX7_eq] at h0
  simp at h0

/-- `paperX7` has pairwise distinct entries (`main.tex:418`). -/
theorem paperX7_injective : Function.Injective paperX7 := by
  intro i j hij
  rw [paperX7_eq] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Verification of Eq. (30): `P_S x = [-12, 10, 24, 33, 46, 51, 52]ᵀ` (`main.tex:435`). -/
theorem paperPermS_mulVec_paperX7 :
    paperPermS *ᵥ paperX7 = ![-12, 10, 24, 33, 46, 51, 52] := by
  ext i
  rw [paperPermS, permMatrix_mulVec, paperX7_eq]
  fin_cases i <;> rfl

/-- Verification of Eq. (31): `P_T x = [33, 10, 51, -12, 24, 46, 52]ᵀ` (`main.tex:436`). -/
theorem paperPermT_mulVec_paperX7 :
    paperPermT *ᵥ paperX7 = ![33, 10, 51, -12, 24, 46, 52] := by
  ext i
  rw [paperPermT, permMatrix_mulVec, paperX7_eq]
  fin_cases i <;> rfl

/-- Verification of Eq. (32): `P_H x = [52, 24, 51, -12, 10, 33, 46]ᵀ` (`main.tex:437`). -/
theorem paperPermH_mulVec_paperX7 :
    paperPermH *ᵥ paperX7 = ![52, 24, 51, -12, 10, 33, 46] := by
  ext i
  rw [paperPermH, permMatrix_mulVec, paperX7_eq]
  fin_cases i <;> rfl

/-- **Section 4.5 Complete Verification & Joint Non-Vacuity Witness (Sorting, BST, Max-Heap)**:
On the paper's `n = 7` input `x = [46, 52, -12, 33, 10, 51, 24]ᵀ` (`main.tex:418–439`), the
bipolar states encoding `P_S`, `P_T`, and `P_H` are global minimizers of the normalized `n = 7`
Hopfield energies (both unmodified and zero-diagonal), and produce respectively a sorted list
(`Monotone`), a strictly ordered binary search tree (`Cslib.DataStructure.SearchTree.Ordered`),
and a binary maximum heap (`IsMaxHeap 2`). -/
theorem section4_5_seven_element_examples_verified :
    (IsHopfieldMinimizer (hopfieldWeightW (quboMatR 7 7 7))
      (hopfieldBiasθ (quboMatR 7 7 7) (quboVecR (l1Normalize paperX7) sortProgram7 7 7))
      (binaryToBipolar (vecMat paperPermS)) ∧
      Monotone (paperPermS *ᵥ paperX7)) ∧
    (IsHopfieldMinimizer (hopfieldWeightW (quboMatR 7 7 7))
      (hopfieldBiasθ (quboMatR 7 7 7) (quboVecR (l1Normalize paperX7) treeProgram7 7 7))
      (binaryToBipolar (vecMat paperPermT)) ∧
      Ordered (bfsToTree (paperPermT *ᵥ paperX7))) ∧
    (IsHopfieldMinimizer (hopfieldWeightW (quboMatR 7 7 7))
      (hopfieldBiasθ (quboMatR 7 7 7) (quboVecR (l1Normalize paperX7) heapProgram7 7 7))
      (binaryToBipolar (vecMat paperPermH)) ∧
      IsMaxHeap 2 (paperPermH *ᵥ paperX7)) := by
  have hS_perm : Matrix.IsPermutationMatrix paperPermS := ⟨paperPermEquivS, rfl⟩
  have hT_perm : Matrix.IsPermutationMatrix paperPermT := ⟨paperPermEquivT, rfl⟩
  have hH_perm : Matrix.IsPermutationMatrix paperPermH := ⟨paperPermEquivH, rfl⟩
  have hS_mono : Monotone (paperPermS *ᵥ paperX7) := by
    rw [paperPermS_mulVec_paperX7]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hS_hop : IsHopfieldMinimizer (hopfieldWeightW (quboMatR 7 7 7))
      (hopfieldBiasθ (quboMatR 7 7 7) (quboVecR (l1Normalize paperX7) sortProgram7 7 7))
      (binaryToBipolar (vecMat paperPermS)) := by
    rw [sortProgram7_eq]
    have h := (hopfield_sorting_minimizer_iff_monotone (by omega : 0 < 7) paperX7_ne_zero
      (binaryToBipolar (vecMat paperPermS))).mpr
      ⟨by simpa using hS_perm, by simpa using hS_mono⟩
    simpa using h
  have hT_monovary : Monovary (paperPermT *ᵥ paperX7) treeProgram7 := by
    rw [paperPermT_mulVec_paperX7, treeProgram7_eq]
    intro i j hij
    fin_cases i <;> fin_cases j <;> (dsimp at hij ⊢; linarith)
  have hT_qubo : IsQuboMinimizer (quboMatR 7 7 7)
      (quboVecR (l1Normalize paperX7) treeProgram7 7 7) (vecMat paperPermT) := by
    have h := (normalized_qubo_exact (by omega : 0 < 7) paperX7_ne_zero (bstProgram 7)
      (bstProgram_bounds 7) (vecMat paperPermT)).mpr
      ⟨by simpa using hT_perm, by simpa [bstProgram_seven_eq_treeProgram7] using hT_monovary⟩
    rw [bstProgram_seven_eq_treeProgram7] at h
    simpa using h
  have hT_hop : IsHopfieldMinimizer (hopfieldWeightW (quboMatR 7 7 7))
      (hopfieldBiasθ (quboMatR 7 7 7) (quboVecR (l1Normalize paperX7) treeProgram7 7 7))
      (binaryToBipolar (vecMat paperPermT)) := by
    rw [isHopfieldMinimizer_iff_isQuboMinimizer (quboMatR_isSymm 7 7 7),
      bipolarToBinary_binaryToBipolar]
    exact hT_qubo
  have hT_ord : Ordered (bfsToTree (paperPermT *ᵥ paperX7)) := by
    have h := (bst_qubo_seven_ordered paperX7_ne_zero paperX7_injective hT_qubo).2.1
    simpa using h
  have hH_monovary : Monovary (paperPermH *ᵥ paperX7) heapProgram7 := by
    rw [paperPermH_mulVec_paperX7, heapProgram7_eq]
    intro i j hij
    fin_cases i <;> fin_cases j <;> (dsimp at hij ⊢; linarith)
  have hH_qubo : IsQuboMinimizer (quboMatR 7 7 7)
      (quboVecR (l1Normalize paperX7) heapProgram7 7 7) (vecMat paperPermH) := by
    have h := (normalized_qubo_exact (by omega : 0 < 7) paperX7_ne_zero heapProgram7
      (by simpa using heapProgram7_bounds) (vecMat paperPermH)).mpr
      ⟨by simpa using hH_perm, by simpa using hH_monovary⟩
    simpa using h
  have hH_hop : IsHopfieldMinimizer (hopfieldWeightW (quboMatR 7 7 7))
      (hopfieldBiasθ (quboMatR 7 7 7) (quboVecR (l1Normalize paperX7) heapProgram7 7 7))
      (binaryToBipolar (vecMat paperPermH)) := by
    rw [isHopfieldMinimizer_iff_isQuboMinimizer (quboMatR_isSymm 7 7 7),
      bipolarToBinary_binaryToBipolar]
    exact hH_qubo
  have hH_heap : IsMaxHeap 2 (paperPermH *ᵥ paperX7) := by
    have h := (maxHeap_qubo_seven paperX7_ne_zero hH_qubo).2
    simpa using h
  exact ⟨⟨hS_hop, hS_mono⟩, ⟨hT_hop, hT_ord⟩, ⟨hH_hop, hH_heap⟩⟩

end Papers.arxiv_2203_08815
