module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Reduced relative quantum
   entropy", arXiv:2209.06118 (v1), https://arxiv.org/abs/2209.06118. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2209_06118.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Block Structure, Positive Homogeneity, and Counterexamples

This module formalizes the block-matrix embedding, positive homogeneity under unit-sum Kraus
weights, and remark counterexamples from Frank Hansen's "Reduced relative quantum entropy"
(`arXiv:2209.06118v1`, `main.tex:176-229`), working strictly under standard Lean axioms:

- **Block-diagonal positivity and logarithm** (`posSemidef_blockDiagonal`, `posDef_blockDiagonal`,
  `cfc_log_blockDiagonal`): positive semidefiniteness, positive definiteness, and `cfc Real.log`
  commute with `Matrix.blockDiagonal`.
- **`k × k` block embedding for Corollary 1** (`main.tex:178-210`): `blockTopLeft`, `blockCol`,
  the contraction bound `l2_opNorm_blockCol_le_one`, the block-reduction identity
  `blockTopLeft_add_blockCol_conj_mul_cfc_log_mul`, and the trace identity
  `re_trace_exp_blockTopLeft_add_blockCol_eq`.
- **Positive homogeneity** (`main.tex:215-218`): `cfc_log_smul_posDef`, `exp_smul_one_add`, and
  `re_trace_exp_add_sum_conj_cfc_log_smul` under `∑ i, (H i)ᴴ * H i = 1`.
- **Remark counterexamples** (`main.tex:225-229`): `not_convexOn_exp_fin_two` (non-operator
  convexity of the matrix exponential) and `not_re_trace_exp_mul_exp_sum_le` (failure of the
  intermediate Golden–Thompson bound `Tr(exp L * exp (∑ Hᵢᴴ Bᵢ Hᵢ)) ≤ Tr(exp L * ∑ Hᵢᴴ exp Bᵢ Hᵢ)`).

## Main declarations

- `Papers.«arxiv-2209.06118».posSemidef_blockDiagonal`
- `Papers.«arxiv-2209.06118».posDef_blockDiagonal`
- `Papers.«arxiv-2209.06118».cfc_log_blockDiagonal`
- `Papers.«arxiv-2209.06118».blockTopLeft`
- `Papers.«arxiv-2209.06118».blockCol`
- `Papers.«arxiv-2209.06118».blockCol_conjTranspose_mul_self`
- `Papers.«arxiv-2209.06118».l2_opNorm_blockCol_le_one`
- `Papers.«arxiv-2209.06118».blockTopLeft_add_blockCol_conj_mul_cfc_log_mul`
- `Papers.«arxiv-2209.06118».re_trace_exp_blockTopLeft_add_blockCol_eq`
- `Papers.«arxiv-2209.06118».cfc_log_smul_posDef`
- `Papers.«arxiv-2209.06118».exp_smul_one_add`
- `Papers.«arxiv-2209.06118».re_trace_exp_add_sum_conj_cfc_log_smul`
- `Papers.«arxiv-2209.06118».not_convexOn_exp_fin_two`
- `Papers.«arxiv-2209.06118».not_re_trace_exp_mul_exp_sum_le`

## Source correspondence

- `main.tex:176-210`: `posSemidef_blockDiagonal`, `posDef_blockDiagonal`, `cfc_log_blockDiagonal`,
  `blockTopLeft`, `blockCol`, `blockCol_conjTranspose_mul_self`, `l2_opNorm_blockCol_le_one`,
  `blockTopLeft_add_blockCol_conj_mul_cfc_log_mul`, `re_trace_exp_blockTopLeft_add_blockCol_eq`.
- `main.tex:215-218`: `cfc_log_smul_posDef`, `exp_smul_one_add`,
  `re_trace_exp_add_sum_conj_cfc_log_smul`.
- `main.tex:225-229`: `not_convexOn_exp_fin_two`, `not_re_trace_exp_mul_exp_sum_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06118

open Matrix NormedSpace
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Block-Diagonal Positivity and Matrix Logarithm -/

section BlockDiagonal

variable {𝕜 m o : Type*}

private lemma isHermitian_blockDiagonal [AddMonoid 𝕜] [StarAddMonoid 𝕜] [DecidableEq o]
    {A : o → Matrix m m 𝕜} (hA : ∀ i, (A i).IsHermitian) :
    (Matrix.blockDiagonal A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext i
  exact (hA i).eq

variable [RCLike 𝕜]

private lemma dotProduct_blockDiagonal_mulVec [Fintype m] [Fintype o] [DecidableEq o]
    (A : o → Matrix m m 𝕜) (x : m × o → 𝕜) :
    star x ⬝ᵥ Matrix.blockDiagonal A *ᵥ x =
      ∑ k : o, star (fun i ↦ x (i, k)) ⬝ᵥ A k *ᵥ (fun i ↦ x (i, k)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.blockDiagonal_apply_eq]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.blockDiagonal_apply_ne _ _ _ hk'.symm, zero_mul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- A homogeneous block-diagonal matrix `Matrix.blockDiagonal A` is positive semidefinite when
each diagonal block `A i` is positive semidefinite. -/
theorem posSemidef_blockDiagonal [Finite m] [Finite o] [DecidableEq o] {A : o → Matrix m m 𝕜}
    (hA : ∀ i, (A i).PosSemidef) : (Matrix.blockDiagonal A).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite o
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal fun i ↦ (hA i).isHermitian) fun x ↦ ?_
  rw [dotProduct_blockDiagonal_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ (hA k).dotProduct_mulVec_nonneg _

/-- A homogeneous block-diagonal matrix `Matrix.blockDiagonal A` is positive definite when each
diagonal block `A i` is positive definite. -/
theorem posDef_blockDiagonal [Finite m] [Finite o] [DecidableEq o] {A : o → Matrix m m 𝕜}
    (hA : ∀ i, (A i).PosDef) : (Matrix.blockDiagonal A).PosDef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite o
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagonal fun i ↦ (hA i).isHermitian) fun x hx ↦ ?_
  rw [dotProduct_blockDiagonal_mulVec]
  have hne : ∃ p : m × o, x p ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨⟨i₀, k₀⟩, hk₀⟩ := hne
  have hslice : (fun i ↦ x (i, k₀)) ≠ 0 := fun h ↦ hk₀ (congr_fun h i₀)
  exact Finset.sum_pos' (fun k _ ↦ (hA k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, (hA k₀).dotProduct_mulVec_pos hslice⟩

/-- Matrix logarithm `cfc Real.log` commutes with `Matrix.blockDiagonal` on positive definite
blocks. -/
theorem cfc_log_blockDiagonal [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    {A : o → Matrix m m 𝕜} (hA : ∀ i, (A i).PosDef) :
    cfc Real.log (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i ↦ cfc Real.log (A i)) := by
  let _ : NormedAlgebra ℝ (Matrix (m × o) (m × o) 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m 𝕜) := TauCeti.normedAlgebraRatOfReal
  set B : Matrix (m × o) (m × o) 𝕜 := Matrix.blockDiagonal (fun i ↦ cfc Real.log (A i))
  have hherm : B.IsHermitian :=
    isHermitian_blockDiagonal fun i ↦ isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hexp : NormedSpace.exp B = Matrix.blockDiagonal A := by
    rw [Matrix.exp_blockDiagonal, Pi.exp_def]
    congr 1
    funext i
    exact (hA i).exp_cfc_log
  rw [← hexp, hherm.cfc_log_exp]

end BlockDiagonal

/-! ### `k × k` Block Embedding -/

section BlockEmbedding

variable {𝕜 m n : Type*}

/-- Block-diagonal embedding placing `L : Matrix n n 𝕜` in the `(0, 0)` block of a `k × k`
block matrix and `0` elsewhere. -/
def blockTopLeft [Zero 𝕜] {k : ℕ} [NeZero k] (L : Matrix n n 𝕜) :
    Matrix (n × Fin k) (n × Fin k) 𝕜 :=
  Matrix.blockDiagonal (fun i : Fin k ↦ if i = 0 then L else 0)

theorem blockTopLeft_def [Zero 𝕜] {k : ℕ} [NeZero k] (L : Matrix n n 𝕜) :
    blockTopLeft (k := k) L = Matrix.blockDiagonal (fun i : Fin k ↦ if i = 0 then L else 0) := by
  rw [blockTopLeft]

@[simp, grind =]
theorem blockTopLeft_apply [Zero 𝕜] {k : ℕ} [NeZero k] (L : Matrix n n 𝕜) (p q : n × Fin k) :
    blockTopLeft L p q = if p.2 = 0 ∧ q.2 = 0 then L p.1 q.1 else 0 := by
  rw [blockTopLeft_def, Matrix.blockDiagonal_apply]
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
  · simp [hp, hq]
  · simp [hp, hq, Ne.symm hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-- If `L` is Hermitian, then `blockTopLeft L` is Hermitian. -/
theorem blockTopLeft_isHermitian [AddMonoid 𝕜] [StarAddMonoid 𝕜] {k : ℕ} [NeZero k]
    {L : Matrix n n 𝕜} (hL : L.IsHermitian) : (blockTopLeft (k := k) L).IsHermitian := by
  rw [blockTopLeft_def]
  refine isHermitian_blockDiagonal fun i ↦ ?_
  split_ifs
  · exact hL
  · exact Matrix.isHermitian_zero

/-- Block column matrix placing `H i : Matrix m n 𝕜` in block row `i` and block column `0`, with
`0` elsewhere. -/
def blockCol [Zero 𝕜] {k : ℕ} [NeZero k] (H : Fin k → Matrix m n 𝕜) :
    Matrix (m × Fin k) (n × Fin k) 𝕜 :=
  Matrix.of (fun (p : m × Fin k) (q : n × Fin k) ↦ if q.2 = 0 then H p.2 p.1 q.1 else 0)

theorem blockCol_def [Zero 𝕜] {k : ℕ} [NeZero k] (H : Fin k → Matrix m n 𝕜) :
    blockCol (k := k) H =
      Matrix.of (fun (p : m × Fin k) (q : n × Fin k) ↦ if q.2 = 0 then H p.2 p.1 q.1 else 0) := by
  rw [blockCol]

@[simp, grind =]
theorem blockCol_apply [Zero 𝕜] {k : ℕ} [NeZero k] (H : Fin k → Matrix m n 𝕜)
    (p : m × Fin k) (q : n × Fin k) :
    blockCol H p q = if q.2 = 0 then H p.2 p.1 q.1 else 0 := by
  rw [blockCol_def, Matrix.of_apply]

private lemma blockCol_conjTranspose_mul_blockDiagonal_mul_blockCol [RCLike 𝕜] [Fintype m]
    {k : ℕ} [NeZero k] (H : Fin k → Matrix m n 𝕜) (B : Fin k → Matrix m m 𝕜) :
    (blockCol H)ᴴ * Matrix.blockDiagonal B * blockCol H =
      blockTopLeft (∑ r : Fin k, (H r)ᴴ * B r * H r) := by
  ext p q
  rw [blockTopLeft_apply, Matrix.mul_assoc, Matrix.mul_apply]
  have hright (s : m × Fin k) :
      (Matrix.blockDiagonal B * blockCol H) s q =
        if q.2 = 0 then (B s.2 * H s.2) s.1 q.1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    split_ifs with hq
    · rw [Finset.sum_eq_single s.2]
      · simp only [Matrix.blockDiagonal_apply, ↓reduceIte, blockCol_apply, hq, Matrix.mul_apply]
      · intro r _ hr
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.blockDiagonal_apply_ne _ _ _ hr.symm, zero_mul]
      · intro hs
        exact (hs (Finset.mem_univ s.2)).elim
    · refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hq]
  simp_rw [hright, Matrix.conjTranspose_apply, blockCol_apply]
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
  · simp only [hp, hq, and_self, ↓reduceIte, Fintype.sum_prod_type_right, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-- Gram block identity `(blockCol H)ᴴ * blockCol H = blockTopLeft (∑ r, (H r)ᴴ * H r)`. -/
theorem blockCol_conjTranspose_mul_self [RCLike 𝕜] [Fintype m] {k : ℕ} [NeZero k]
    (H : Fin k → Matrix m n 𝕜) :
    (blockCol H)ᴴ * blockCol H = blockTopLeft (∑ r : Fin k, (H r)ᴴ * H r) := by
  classical
  have h := blockCol_conjTranspose_mul_blockDiagonal_mul_blockCol H (1 : Fin k → Matrix m m 𝕜)
  simpa only [Matrix.blockDiagonal_one, Matrix.mul_one, Pi.one_apply] using h

/-- If `∑ i : Fin k, (H i)ᴴ * H i ≤ 1`, then `blockCol H` is a contraction (`‖blockCol H‖ ≤ 1`). -/
theorem l2_opNorm_blockCol_le_one [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
    [NeZero k] {H : Fin k → Matrix m n 𝕜} (hH : ∑ i : Fin k, (H i)ᴴ * H i ≤ 1) :
    ‖blockCol H‖ ≤ 1 := by
  classical
  have hdiff : 1 - (blockCol H)ᴴ * blockCol H =
      Matrix.blockDiagonal
        (fun c : Fin k ↦ if c = 0 then 1 - ∑ r : Fin k, (H r)ᴴ * H r else 1) := by
    rw [blockCol_conjTranspose_mul_self, blockTopLeft_def, ← Matrix.blockDiagonal_one,
      ← Matrix.blockDiagonal_sub]
    congr 1
    funext c
    simp only [Pi.sub_apply, Pi.one_apply]
    split_ifs <;> simp
  have hpsd : (1 - (blockCol H)ᴴ * blockCol H).PosSemidef := by
    rw [hdiff]
    refine posSemidef_blockDiagonal fun c ↦ ?_
    split_ifs
    · exact Matrix.le_iff.mp hH
    · exact PosDef.one.posSemidef
  exact (conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one (blockCol H)).mp
    (Matrix.le_iff.mpr hpsd)

private lemma blockTopLeft_add [AddZeroClass 𝕜] {k : ℕ} [NeZero k]
    (L M : Matrix n n 𝕜) :
    blockTopLeft (k := k) L + blockTopLeft (k := k) M = blockTopLeft (k := k) (L + M) := by
  rw [blockTopLeft_def, blockTopLeft_def, blockTopLeft_def, ← Matrix.blockDiagonal_add]
  congr 1
  funext i
  simp only [Pi.add_apply]
  split_ifs <;> simp

/-- Block-matrix algebraic reduction `L̂ + Ĥᴴ (log Â) Ĥ = blockTopLeft (L + ∑ Hᵢᴴ (log Aᵢ) Hᵢ)`. -/
theorem blockTopLeft_add_blockCol_conj_mul_cfc_log_mul [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {k : ℕ} [NeZero k] (L : Matrix n n 𝕜) (H : Fin k → Matrix m n 𝕜) {A : Fin k → Matrix m m 𝕜}
    (hA : ∀ i, (A i).PosDef) :
    blockTopLeft L + (blockCol H)ᴴ * cfc Real.log (Matrix.blockDiagonal A) * blockCol H =
      blockTopLeft (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i) := by
  rw [cfc_log_blockDiagonal hA, blockCol_conjTranspose_mul_blockDiagonal_mul_blockCol,
    blockTopLeft_add]

/-- Trace exponential reduction:
`Re Tr exp(L̂ + Ĥᴴ log(Â) Ĥ) = Re Tr exp(L + ∑ Hᵢᴴ log(Aᵢ) Hᵢ) + (k - 1) n`. -/
theorem re_trace_exp_blockTopLeft_add_blockCol_eq [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k] (L : Matrix n n 𝕜)
    (H : Fin k → Matrix m n 𝕜) {A : Fin k → Matrix m m 𝕜} (hA : ∀ i, (A i).PosDef) :
    RCLike.re (NormedSpace.exp (blockTopLeft L + (blockCol H)ᴴ *
      cfc Real.log (Matrix.blockDiagonal A) * blockCol H)).trace =
      RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i)).trace +
        ((k - 1 : ℕ) : ℝ) * (Fintype.card n : ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  rw [blockTopLeft_add_blockCol_conj_mul_cfc_log_mul L H hA]
  set M : Matrix n n 𝕜 := L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i
  have hexp : NormedSpace.exp (blockTopLeft (k := k) M) =
      Matrix.blockDiagonal (fun i : Fin k ↦ if i = 0 then NormedSpace.exp M else 1) := by
    rw [blockTopLeft_def, Matrix.exp_blockDiagonal, Pi.exp_def]
    congr 1
    funext i
    split_ifs
    · rfl
    · exact NormedSpace.exp_zero
  have htr : (NormedSpace.exp (blockTopLeft (k := k) M)).trace =
      (NormedSpace.exp M).trace + ((k - 1 : ℕ) : 𝕜) * (Fintype.card n : 𝕜) := by
    conv_lhs =>
      rw [hexp]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type_right]
    have hdiag (i : Fin k) :
        (∑ j : n, Matrix.blockDiagonal (fun r : Fin k ↦
          if r = 0 then NormedSpace.exp M else 1) (j, i) (j, i)) =
          if i = 0 then (NormedSpace.exp M).trace else (Fintype.card n : 𝕜) := by
      simp only [Matrix.blockDiagonal_apply_eq]
      split_ifs
      · rfl
      · simpa only [Matrix.trace, Matrix.diag] using
          (Matrix.trace_one : (1 : Matrix n n 𝕜).trace = Fintype.card n)
    simp_rw [hdiag]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
    simp only [↓reduceIte]
    have hrest : (∑ i ∈ Finset.univ.erase (0 : Fin k),
        if i = 0 then (NormedSpace.exp M).trace else (Fintype.card n : 𝕜)) =
        ((k - 1 : ℕ) : 𝕜) * (Fintype.card n : 𝕜) := by
      have hcongr : Finset.sum (Finset.univ.erase (0 : Fin k))
          (fun i ↦ if i = 0 then (NormedSpace.exp M).trace else (Fintype.card n : 𝕜)) =
          ∑ _ ∈ Finset.univ.erase (0 : Fin k), (Fintype.card n : 𝕜) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin k)),
        Finset.card_fin, nsmul_eq_mul]
    rw [hrest]
  rw [htr, map_add]
  have hre : RCLike.re (((k - 1 : ℕ) : 𝕜) * (Fintype.card n : 𝕜)) =
      ((k - 1 : ℕ) : ℝ) * (Fintype.card n : ℝ) := by
    have hcast : ((k - 1 : ℕ) : 𝕜) * (Fintype.card n : 𝕜) =
        (((k - 1 : ℕ) * Fintype.card n : ℝ) : 𝕜) := by
      push_cast
      rfl
    rw [hcast, RCLike.ofReal_re]
  rw [hre]

end BlockEmbedding

/-! ### Positive Homogeneity -/

section Homogeneity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma exp_ofReal_smul_one (r : ℝ) :
    NormedSpace.exp ((r : 𝕜) • (1 : Matrix m m 𝕜)) = Real.exp r • (1 : Matrix m m 𝕜) := by
  have hdiag : (r : 𝕜) • (1 : Matrix m m 𝕜) = Matrix.diagonal (fun _ : m ↦ (r : 𝕜)) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hexp_scalar : NormedSpace.exp (r : 𝕜) = (Real.exp r : 𝕜) := by
    have hmap := NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜) r
    rw [← Real.exp_eq_exp_ℝ] at hmap
    exact hmap.symm
  rw [hdiag, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [hexp_scalar]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]

/-- Scaling a positive definite matrix by `c > 0` shifts `cfc Real.log` by `(Real.log c) • 1`. -/
theorem cfc_log_smul_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • A) = (Real.log c : 𝕜) • (1 : Matrix m m 𝕜) + cfc Real.log A := by
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  set X : Matrix m m 𝕜 := (Real.log c : 𝕜) • (1 : Matrix m m 𝕜) + cfc Real.log A
  have hlogA : (cfc Real.log A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hscalar : ((Real.log c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, RCLike.conj_ofReal]
  have hherm : X.IsHermitian := hscalar.add hlogA
  have hcomm : Commute ((Real.log c : 𝕜) • (1 : Matrix m m 𝕜)) (cfc Real.log A) :=
    (Commute.one_left _).smul_left _
  have hexp : NormedSpace.exp X = c • A := by
    rw [show X = (Real.log c : 𝕜) • (1 : Matrix m m 𝕜) + cfc Real.log A from rfl,
      Matrix.exp_add_of_commute _ _ hcomm, exp_ofReal_smul_one, hA.exp_cfc_log,
      Real.exp_log hc, smul_mul_assoc, Matrix.one_mul]
  rw [← hexp, hherm.cfc_log_exp]

/-- Exponential shift by a real multiple of the identity:
`NormedSpace.exp ((r : 𝕜) • 1 + M) = Real.exp r • NormedSpace.exp M`. -/
theorem exp_smul_one_add (r : ℝ) (M : Matrix n n 𝕜) :
    NormedSpace.exp ((r : 𝕜) • (1 : Matrix n n 𝕜) + M) = Real.exp r • NormedSpace.exp M := by
  have hcomm : Commute ((r : 𝕜) • (1 : Matrix n n 𝕜)) M := (Commute.one_left M).smul_left (r : 𝕜)
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_ofReal_smul_one, smul_mul_assoc, Matrix.one_mul]

/-- Positive homogeneity of `A ↦ Re Tr exp(L + ∑ Hᵢᴴ log(Aᵢ) Hᵢ)` when `∑ Hᵢᴴ Hᵢ = 1`. -/
theorem re_trace_exp_add_sum_conj_cfc_log_smul {k : ℕ} (L : Matrix n n 𝕜)
    (H : Fin k → Matrix m n 𝕜) (hH : ∑ i, (H i)ᴴ * H i = 1) {A : Fin k → Matrix m m 𝕜}
    (hA : ∀ i, (A i).PosDef) {c : ℝ} (hc : 0 < c) :
    RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (c • A i) * H i)).trace =
      c * RCLike.re
        (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i)).trace := by
  have hsum :
      (∑ i : Fin k, (H i)ᴴ * cfc Real.log (c • A i) * H i) =
        (Real.log c : 𝕜) • (1 : Matrix n n 𝕜) +
          ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i := by
    have hterm (i : Fin k) :
        (H i)ᴴ * cfc Real.log (c • A i) * H i =
          (Real.log c : 𝕜) • ((H i)ᴴ * H i) + (H i)ᴴ * cfc Real.log (A i) * H i := by
      rw [cfc_log_smul_posDef (hA i) hc, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hH]
  rw [hsum, add_left_comm, exp_smul_one_add, Real.exp_log hc, trace_smul, RCLike.smul_re]

end Homogeneity

/-! ### Remark Counterexamples -/

section Counterexamples

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma mat2_apply (a b c d : ℝ) (i j : Fin 2) :
    mat2 a b c d i j = if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

private lemma exp_fin_two_involution_diag_helper (P Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (d : Fin 2 → ℝ) :
    NormedSpace.exp (P * Matrix.diagonal d * Q) =
      P * Matrix.diagonal (fun i ↦ Real.exp (d i)) * Q := by
  have hunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  rw [← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [← Real.exp_eq_exp_ℝ]

private lemma real_exp_neg_nat_lt (n : ℕ) (hn : 0 < n) :
    Real.exp (-(n : ℝ)) < (2⁻¹ : ℝ) ^ n := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow : (2 : ℝ) ^ n < Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1 (by positivity) hn.ne'
  rw [Real.exp_neg, inv_pow]
  exact inv_strictAnti₀ (by positivity) hpow

private lemma real_exp_nat_gt (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ n < Real.exp (n : ℝ) := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ hexp1 (by positivity) hn.ne'

private def cexA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, -2]

private def cexB : Matrix (Fin 2) (Fin 2) ℝ := mat2 (-6) 4 4 (-6)

private lemma cexA_isSymm : cexA.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexA]

private lemma cexB_isSymm : cexB.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexB, mat2_apply]

private lemma exp_cexA_eq :
    NormedSpace.exp cexA = Matrix.diagonal ![Real.exp 4, Real.exp (-2)] := by
  rw [cexA, Matrix.exp_diagonal, Pi.exp_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]

private lemma exp_cexB_eq :
    NormedSpace.exp cexB =
      mat2 ((1 / 2 : ℝ) * (Real.exp (-2) + Real.exp (-10)))
        ((1 / 2 : ℝ) * (Real.exp (-2) - Real.exp (-10)))
        ((1 / 2 : ℝ) * (Real.exp (-2) - Real.exp (-10)))
        ((1 / 2 : ℝ) * (Real.exp (-2) + Real.exp (-10))) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 1 1 (-1)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • P
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, mat2_apply, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, mat2_apply, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdiag : cexB = P * Matrix.diagonal ![-2, -10] * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cexB, P, Q, mat2_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two] <;> norm_num
  rw [hdiag, exp_fin_two_involution_diag_helper P Q hPQ hQP]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, mat2_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;> ring

private lemma exp_mid_cexA_cexB_eq :
    NormedSpace.exp ((1 / 2 : ℝ) • cexA + (1 / 2 : ℝ) • cexB) =
      mat2 ((4 / 5 : ℝ) * Real.exp 0 + (1 / 5 : ℝ) * Real.exp (-5))
        ((2 / 5 : ℝ) * Real.exp 0 - (2 / 5 : ℝ) * Real.exp (-5))
        ((2 / 5 : ℝ) * Real.exp 0 - (2 / 5 : ℝ) * Real.exp (-5))
        ((1 / 5 : ℝ) * Real.exp 0 + (4 / 5 : ℝ) * Real.exp (-5)) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 (-1) 1 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • mat2 2 1 (-1) 2
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, mat2_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, mat2_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdiag : (1 / 2 : ℝ) • cexA + (1 / 2 : ℝ) • cexB = P * Matrix.diagonal ![0, -5] * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cexA, cexB, P, Q, mat2_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two] <;> norm_num
  rw [hdiag, exp_fin_two_involution_diag_helper P Q hPQ hQP]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, mat2_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;> ring

/-- The matrix exponential is not operator convex on `2 × 2` real symmetric matrices. -/
theorem not_convexOn_exp_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ B.IsSymm ∧
      ¬ (NormedSpace.exp ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) ≤
        (1 / 2 : ℝ) • NormedSpace.exp A + (1 / 2 : ℝ) • NormedSpace.exp B) := by
  refine ⟨cexA, cexB, cexA_isSymm, cexB_isSymm, ?_⟩
  intro hle
  have hpsd := Matrix.le_iff.mp hle
  have hnonneg := hpsd.re_dotProduct_nonneg ![0, 1]
  have hquad : RCLike.re (star ![0, 1] ⬝ᵥ
      ((1 / 2 : ℝ) • NormedSpace.exp cexA + (1 / 2 : ℝ) • NormedSpace.exp cexB -
        NormedSpace.exp ((1 / 2 : ℝ) • cexA + (1 / 2 : ℝ) • cexB)) *ᵥ ![0, 1]) =
      (3 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10) -
        ((1 / 5 : ℝ) + (4 / 5 : ℝ) * Real.exp (-5)) := by
    rw [exp_cexA_eq, exp_cexB_eq, exp_mid_cexA_cexB_eq]
    simp [mat2_apply, dotProduct, mulVec, Fin.sum_univ_two, Real.exp_zero]
    ring
  rw [hquad] at hnonneg
  have h2 : Real.exp (-2) < (2⁻¹ : ℝ) ^ 2 := by
    simpa using real_exp_neg_nat_lt 2 (by omega)
  have h10 : Real.exp (-10) < (2⁻¹ : ℝ) ^ 10 := by
    simpa using real_exp_neg_nat_lt 10 (by omega)
  norm_num at h2 h10
  have h5 : 0 < Real.exp (-5) := Real.exp_pos _
  linarith

/-- The intermediate bound
`Re Tr(exp L * exp (∑ Hᵢᴴ Bᵢ Hᵢ)) ≤ Re Tr(exp L * ∑ Hᵢᴴ exp(Bᵢ) Hᵢ)` fails in general even for
`2 × 2` real symmetric matrices `L`, `B`, and `H` with `∑ (H i)ᴴ * H i = 1`. -/
theorem not_re_trace_exp_mul_exp_sum_le :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (B H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      L.IsSymm ∧ (∀ i, (B i).IsSymm) ∧ ∑ i, (H i)ᴴ * H i = 1 ∧
      ¬ (RCLike.re (NormedSpace.exp L *
            NormedSpace.exp (∑ i, (H i)ᴴ * B i * H i)).trace ≤
          RCLike.re (NormedSpace.exp L *
            ∑ i, (H i)ᴴ * NormedSpace.exp (B i) * H i).trace) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-10, 10]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![cexA, cexB]
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Real.sqrt (1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hL : L.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  have hB : ∀ i, (B i).IsSymm := by
    intro i
    fin_cases i
    · exact cexA_isSymm
    · exact cexB_isSymm
  have hsqrt : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hH_sq (i : Fin 2) : (H i)ᴴ * H i = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.one_mul, hsqrt]
  have hH : ∑ i, (H i)ᴴ * H i = 1 := by
    simp only [Fin.sum_univ_two, hH_sq, ← add_smul]
    norm_num
  have hconj (X : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
      (H i)ᴴ * X * H i = (1 / 2 : ℝ) • X := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hsqrt]
  have hsumB : ∑ i, (H i)ᴴ * B i * H i = (1 / 2 : ℝ) • cexA + (1 / 2 : ℝ) • cexB := by
    rw [Fin.sum_univ_two, hconj (B 0) 0, hconj (B 1) 1]
    rfl
  have hsumExpB : ∑ i, (H i)ᴴ * NormedSpace.exp (B i) * H i =
      (1 / 2 : ℝ) • NormedSpace.exp cexA + (1 / 2 : ℝ) • NormedSpace.exp cexB := by
    rw [Fin.sum_univ_two, hconj (NormedSpace.exp (B 0)) 0, hconj (NormedSpace.exp (B 1)) 1]
    rfl
  have hexpL : NormedSpace.exp L = Matrix.diagonal ![Real.exp (-10), Real.exp 10] := by
    rw [show L = Matrix.diagonal ![-10, 10] from rfl, Matrix.exp_diagonal, Pi.exp_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  refine ⟨L, B, H, hL, hB, hH, ?_⟩
  rw [hsumB, hsumExpB, hexpL, exp_cexA_eq, exp_cexB_eq, exp_mid_cexA_cexB_eq]
  intro hle
  simp only [RCLike.re_to_real] at hle
  have htr_lhs :
      (Matrix.diagonal ![Real.exp (-10), Real.exp 10] *
        mat2 ((4 / 5 : ℝ) * Real.exp 0 + (1 / 5 : ℝ) * Real.exp (-5))
          ((2 / 5 : ℝ) * Real.exp 0 - (2 / 5 : ℝ) * Real.exp (-5))
          ((2 / 5 : ℝ) * Real.exp 0 - (2 / 5 : ℝ) * Real.exp (-5))
          ((1 / 5 : ℝ) * Real.exp 0 + (4 / 5 : ℝ) * Real.exp (-5))).trace =
        Real.exp (-10) * ((4 / 5 : ℝ) + (1 / 5 : ℝ) * Real.exp (-5)) +
          Real.exp 10 * ((1 / 5 : ℝ) + (4 / 5 : ℝ) * Real.exp (-5)) := by
    simp [mat2_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_zero]
  have htr_rhs :
      (Matrix.diagonal ![Real.exp (-10), Real.exp 10] *
        ((1 / 2 : ℝ) • Matrix.diagonal ![Real.exp 4, Real.exp (-2)] +
          (1 / 2 : ℝ) •
            mat2 ((1 / 2 : ℝ) * (Real.exp (-2) + Real.exp (-10)))
              ((1 / 2 : ℝ) * (Real.exp (-2) - Real.exp (-10)))
              ((1 / 2 : ℝ) * (Real.exp (-2) - Real.exp (-10)))
              ((1 / 2 : ℝ) * (Real.exp (-2) + Real.exp (-10))))).trace =
        Real.exp (-10) * ((1 / 2 : ℝ) * Real.exp 4 +
          (1 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10)) +
          Real.exp 10 * ((3 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10)) := by
    simp [mat2_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [htr_lhs, htr_rhs] at hle
  have hexp_m6 : Real.exp (-10) * Real.exp 4 = Real.exp (-6) := by
    rw [← Real.exp_add]
    norm_num
  have hexp_m12 : Real.exp (-10) * Real.exp (-2) = Real.exp (-12) := by
    rw [← Real.exp_add]
    norm_num
  have hexp_m20 : Real.exp (-10) * Real.exp (-10) = Real.exp (-20) := by
    rw [← Real.exp_add]
    norm_num
  have hlt2 : Real.exp (-2) < (2⁻¹ : ℝ) ^ 2 := by
    simpa using real_exp_neg_nat_lt 2 (by omega)
  have hlt6 : Real.exp (-6) < (2⁻¹ : ℝ) ^ 6 := by
    simpa using real_exp_neg_nat_lt 6 (by omega)
  have hlt10 : Real.exp (-10) < (2⁻¹ : ℝ) ^ 10 := by
    simpa using real_exp_neg_nat_lt 10 (by omega)
  have hlt12 : Real.exp (-12) < (2⁻¹ : ℝ) ^ 12 := by
    simpa using real_exp_neg_nat_lt 12 (by omega)
  have hlt20 : Real.exp (-20) < (2⁻¹ : ℝ) ^ 20 := by
    simpa using real_exp_neg_nat_lt 20 (by omega)
  have hgt10 : (2 : ℝ) ^ 10 < Real.exp 10 := by
    simpa using real_exp_nat_gt 10 (by omega)
  norm_num at hlt2 hlt6 hlt10 hlt12 hlt20 hgt10
  have hpos_m5 : 0 < Real.exp (-5) := Real.exp_pos _
  have hlow0 :
      -(1 / 100 : ℝ) <
        Real.exp (-10) * ((4 / 5 : ℝ) + (1 / 5 : ℝ) * Real.exp (-5)) -
          Real.exp (-10) * ((1 / 2 : ℝ) * Real.exp 4 +
            (1 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10)) := by
    have h0pos : 0 < Real.exp (-10) * ((4 / 5 : ℝ) + (1 / 5 : ℝ) * Real.exp (-5)) := by
      positivity
    have hsub_eq :
        Real.exp (-10) * ((1 / 2 : ℝ) * Real.exp 4 +
          (1 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10)) =
          (1 / 2 : ℝ) * Real.exp (-6) + (1 / 4 : ℝ) * Real.exp (-12) +
            (1 / 4 : ℝ) * Real.exp (-20) := by
      calc
        Real.exp (-10) * ((1 / 2 : ℝ) * Real.exp 4 +
            (1 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10))
          = (1 / 2 : ℝ) * (Real.exp (-10) * Real.exp 4) +
              (1 / 4 : ℝ) * (Real.exp (-10) * Real.exp (-2)) +
              (1 / 4 : ℝ) * (Real.exp (-10) * Real.exp (-10)) := by ring
        _ = (1 / 2 : ℝ) * Real.exp (-6) + (1 / 4 : ℝ) * Real.exp (-12) +
              (1 / 4 : ℝ) * Real.exp (-20) := by rw [hexp_m6, hexp_m12, hexp_m20]
    linarith
  have hmid1 :
      (1 / 100 : ℝ) < ((1 / 5 : ℝ) + (4 / 5 : ℝ) * Real.exp (-5)) -
        ((3 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10)) := by
    linarith
  have hlow1 :
      (1 : ℝ) <
        Real.exp 10 * ((1 / 5 : ℝ) + (4 / 5 : ℝ) * Real.exp (-5)) -
          Real.exp 10 * ((3 / 4 : ℝ) * Real.exp (-2) + (1 / 4 : ℝ) * Real.exp (-10)) := by
    rw [← mul_sub]
    nlinarith
  linarith

end Counterexamples

end Papers.arxiv_2209_06118

end
