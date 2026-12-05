module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00177.PartialTransition

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Similarity Translation of Generalized Eigenspaces and Block-Diagonal Growth

This module formalizes the similarity-translation and iterative Jordan block-extension steps of
Lloyd Nesbitt, *Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical
Form Problem* (`arXiv:2203.00177`, Section 4 Steps B.2–B.4), under standard Lean axioms:

1. **Similarity translation (`pow_sub_algebraMap_mul_eq`, `mem_genEigenspace_iff_mulVec_mem`,
   `finrank_genEigenspace_eq_of_intertwine`)**: intertwining `A * P = P * J` commutes with shifted
   powers `(· - λ I) ^ s` and identifies generalized eigenspaces `genEigenspace` and
   `maxGenEigenspace` along `y ↦ P *ᵥ y` when `IsUnit P`.
2. **Iterative Jordan block-extension (`appendJordanBlockCols`, `blockDiagAppend`,
   `intertwine_append_upperJordanBlock`)**: lifting `d` generalized eigenvector columns `Y` of
   `J_i` (`J_i * Y = Y * upperJordanBlock d lam`) to `H = P_i * Y` extends `B` to `[B | H]` and
   grows `J_{B_i}` to `diag(J_{B_i}, upperJordanBlock d lam)` while preserving linear independence
   of columns, terminating at `r = n` with `Matrix.IsSimilar A JB`
   (`isSimilar_of_intertwine_eq_n`).

## Main declarations

* `pow_sub_algebraMap_mul_eq`, `mem_genEigenspace_iff_mulVec_mem`,
  `mem_maxGenEigenspace_iff_mulVec_mem`, `finrank_genEigenspace_eq_of_intertwine`.
* `appendJordanBlockCols`, `appendJordanBlockCols_def`, `appendJordanBlockCols_apply_lt`,
  `appendJordanBlockCols_apply_ge`.
* `blockDiagAppend`, `blockDiagAppend_def`, `blockDiagAppend_apply_lt_lt`,
  `blockDiagAppend_apply_lt_ge`, `blockDiagAppend_apply_ge_lt`, `blockDiagAppend_apply_ge_ge`.
* `mul_appendJordanBlockCols_eq_iff`, `intertwine_append_upperJordanBlock`,
  `isSimilar_of_intertwine_eq_n`, `isSimilar_of_intertwine_full`.

## Source correspondence

Corresponds to `jordPap.tex`:
* Section 4, Steps B.2–B.4 (lines 122–172): computing generalized eigenvectors `y` in
  `ker(J_i - λ_k I)^s`, translating back via `P_i y`, appending Jordan blocks to `(P_i, J_i)`,
  and recovering `P⁻¹ A P = J` at termination.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_00177

/-- Intertwining `A * P = P * J` commutes with shifted matrix powers `(· - algebraMap R _ lam) ^ s`
over any commutative ring. -/
theorem pow_sub_algebraMap_mul_eq {n : ℕ} {R : Type*} [CommRing R]
    {A P J : Matrix (Fin n) (Fin n) R} (hAP : A * P = P * J) (lam : R) (s : ℕ) :
    (A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ s * P =
      P * (J - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ s := by
  have hstep : (A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) * P =
      P * (J - algebraMap R (Matrix (Fin n) (Fin n) R) lam) := by
    rw [sub_mul, mul_sub, hAP, Algebra.commutes]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

private theorem sub_smul_one_pow_mulVecLin_apply {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (lam : R) (s : ℕ) (v : Fin n → R) :
    (((M.mulVecLin : Module.End R (Fin n → R)) - lam • 1) ^ s) v =
      ((M - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ s) *ᵥ v := by
  have hsub : (M.mulVecLin : Module.End R (Fin n → R)) - lam • 1 =
      (M - algebraMap R (Matrix (Fin n) (Fin n) R) lam).mulVecLin := by
    ext x i; simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub, ← Matrix.toLin'_apply', ← Matrix.toLin'_pow, Matrix.toLin'_apply',
    Matrix.mulVecLin_apply]

/-- When `A * P = P * J` and `IsUnit P`, `y` belongs to the order-`s` generalized `lam`-eigenspace
of `J.mulVecLin` iff `P *ᵥ y` belongs to that of `A.mulVecLin`. -/
theorem mem_genEigenspace_iff_mulVec_mem {n : ℕ} {R : Type*} [CommRing R]
    {A P J : Matrix (Fin n) (Fin n) R} (hAP : A * P = P * J) (hP : IsUnit P)
    (lam : R) (s : ℕ) (y : Fin n → R) :
    y ∈ Module.End.genEigenspace J.mulVecLin lam s ↔
      (P *ᵥ y) ∈ Module.End.genEigenspace A.mulVecLin lam s := by
  rw [Module.End.mem_genEigenspace_nat, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
    LinearMap.mem_ker, sub_smul_one_pow_mulVecLin_apply, sub_smul_one_pow_mulVecLin_apply,
    Matrix.mulVec_mulVec, pow_sub_algebraMap_mul_eq hAP lam s, ← Matrix.mulVec_mulVec]
  refine ⟨fun hy ↦ by rw [hy, Matrix.mulVec_zero], fun hPy ↦ ?_⟩
  have hinv : (hP.unit)⁻¹.val *ᵥ ((hP.unit).val *ᵥ (((J - algebraMap R _ lam) ^ s) *ᵥ y)) =
      (hP.unit)⁻¹.val *ᵥ 0 := congrArg ((hP.unit)⁻¹.val *ᵥ ·) hPy
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv

/-- When `A * P = P * J` and `IsUnit P`, `y` belongs to the maximal generalized `lam`-eigenspace
of `J.mulVecLin` iff `P *ᵥ y` belongs to that of `A.mulVecLin`. -/
theorem mem_maxGenEigenspace_iff_mulVec_mem {n : ℕ} {R : Type*} [CommRing R]
    {A P J : Matrix (Fin n) (Fin n) R} (hAP : A * P = P * J) (hP : IsUnit P)
    (lam : R) (y : Fin n → R) :
    y ∈ Module.End.maxGenEigenspace J.mulVecLin lam ↔
      (P *ᵥ y) ∈ Module.End.maxGenEigenspace A.mulVecLin lam := by
  rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
  refine exists_congr fun s ↦ ?_
  rw [← LinearMap.mem_ker, ← LinearMap.mem_ker,
    ← Module.End.mem_genEigenspace_nat, ← Module.End.mem_genEigenspace_nat]
  exact mem_genEigenspace_iff_mulVec_mem hAP hP lam s y

/-- Over a field `K`, if `A * P = P * J` and `IsUnit P`, then `J.mulVecLin` and `A.mulVecLin`
have equal `finrank` on every generalized eigenspace `genEigenspace _ lam s`. -/
theorem finrank_genEigenspace_eq_of_intertwine {n : ℕ} {K : Type*} [Field K]
    {A P J : Matrix (Fin n) (Fin n) K} (hAP : A * P = P * J) (hP : IsUnit P) (lam : K) (s : ℕ) :
    Module.finrank K (Module.End.genEigenspace J.mulVecLin lam s) =
      Module.finrank K (Module.End.genEigenspace A.mulVecLin lam s) := by
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun v ↦ P *ᵥ v
      invFun := fun v ↦ (hP.unit)⁻¹.val *ᵥ v
      left_inv := fun v ↦ by
        change (hP.unit)⁻¹.val *ᵥ ((hP.unit).val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change (hP.unit).val *ᵥ ((hP.unit)⁻¹.val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add P u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul P c v }
  have hmap : (Module.End.genEigenspace J.mulVecLin lam s).map e.toLinearMap =
      Module.End.genEigenspace A.mulVecLin lam s := by
    ext x; rw [Submodule.mem_map]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (mem_genEigenspace_iff_mulVec_mem hAP hP lam s y).mp hy,
      fun hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩⟩
    rw [mem_genEigenspace_iff_mulVec_mem hAP hP lam s (e.symm x)]
    change e (e.symm x) ∈ Module.End.genEigenspace A.mulVecLin lam s
    rwa [e.apply_symm_apply]
  rw [← hmap]
  exact (e.submoduleMap (Module.End.genEigenspace J.mulVecLin lam s)).finrank_eq

/-- Horizontal concatenation `[B | H]` of `B : Matrix (Fin n) (Fin r) R` and
`H : Matrix (Fin n) (Fin d) R`. -/
def appendJordanBlockCols {n r d : ℕ} {R : Type*}
    (B : Matrix (Fin n) (Fin r) R) (H : Matrix (Fin n) (Fin d) R) :
    Matrix (Fin n) (Fin (r + d)) R :=
  Matrix.of fun (i : Fin n) (j : Fin (r + d)) ↦
    if hj : (j : ℕ) < r then B i ⟨j, hj⟩ else H i ⟨(j : ℕ) - r, by omega⟩

/-- Definitional expansion of `appendJordanBlockCols`. -/
theorem appendJordanBlockCols_def {n r d : ℕ} {R : Type*}
    (B : Matrix (Fin n) (Fin r) R) (H : Matrix (Fin n) (Fin d) R) :
    appendJordanBlockCols B H = Matrix.of fun (i : Fin n) (j : Fin (r + d)) ↦
      if hj : (j : ℕ) < r then B i ⟨j, hj⟩ else H i ⟨(j : ℕ) - r, by omega⟩ := rfl

/-- Evaluating `appendJordanBlockCols B H` in column `j < r` recovers `B i ⟨j, hj⟩`. -/
@[simp, grind =]
theorem appendJordanBlockCols_apply_lt {n r d : ℕ} {R : Type*}
    (B : Matrix (Fin n) (Fin r) R) (H : Matrix (Fin n) (Fin d) R)
    (i : Fin n) (j : Fin (r + d)) (hj : (j : ℕ) < r) :
    appendJordanBlockCols B H i j = B i ⟨j, hj⟩ := by simp [appendJordanBlockCols_def, hj]

/-- Evaluating `appendJordanBlockCols B H` in column `r ≤ j` recovers `H i ⟨j - r, _⟩`. -/
@[simp, grind =]
theorem appendJordanBlockCols_apply_ge {n r d : ℕ} {R : Type*}
    (B : Matrix (Fin n) (Fin r) R) (H : Matrix (Fin n) (Fin d) R)
    (i : Fin n) (j : Fin (r + d)) (hj : r ≤ (j : ℕ)) :
    appendJordanBlockCols B H i j = H i ⟨(j : ℕ) - r, by omega⟩ := by
  have hnot : ¬ ((j : ℕ) < r) := by omega
  simp [appendJordanBlockCols_def, hnot]

/-- Block-diagonal concatenation `diag(JB, JD)` of `JB` (`r × r`) and `JD` (`d × d`). -/
def blockDiagAppend {r d : ℕ} {R : Type*} [Zero R]
    (JB : Matrix (Fin r) (Fin r) R) (JD : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (r + d)) (Fin (r + d)) R :=
  Matrix.of fun (i j : Fin (r + d)) ↦
    if hi : (i : ℕ) < r then if hj : (j : ℕ) < r then JB ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : (j : ℕ) < r then 0 else JD ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩

/-- Definitional expansion of `blockDiagAppend`. -/
theorem blockDiagAppend_def {r d : ℕ} {R : Type*} [Zero R]
    (JB : Matrix (Fin r) (Fin r) R) (JD : Matrix (Fin d) (Fin d) R) :
    blockDiagAppend JB JD = Matrix.of fun (i j : Fin (r + d)) ↦
      if hi : (i : ℕ) < r then if hj : (j : ℕ) < r then JB ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if hj : (j : ℕ) < r then 0
      else JD ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩ := rfl

/-- Upper-left `r × r` block evaluation of `blockDiagAppend JB JD`. -/
@[simp, grind =]
theorem blockDiagAppend_apply_lt_lt {r d : ℕ} {R : Type*} [Zero R]
    (JB : Matrix (Fin r) (Fin r) R) (JD : Matrix (Fin d) (Fin d) R)
    (i j : Fin (r + d)) (hi : (i : ℕ) < r) (hj : (j : ℕ) < r) :
    blockDiagAppend JB JD i j = JB ⟨i, hi⟩ ⟨j, hj⟩ := by simp [blockDiagAppend_def, hi, hj]

/-- Upper-right `r × d` zero-block evaluation of `blockDiagAppend JB JD`. -/
@[simp, grind =]
theorem blockDiagAppend_apply_lt_ge {r d : ℕ} {R : Type*} [Zero R]
    (JB : Matrix (Fin r) (Fin r) R) (JD : Matrix (Fin d) (Fin d) R)
    (i j : Fin (r + d)) (hi : (i : ℕ) < r) (hj : r ≤ (j : ℕ)) :
    blockDiagAppend JB JD i j = 0 := by
  have hnot : ¬ ((j : ℕ) < r) := by omega
  simp [blockDiagAppend_def, hi, hnot]

/-- Lower-left `d × r` zero-block evaluation of `blockDiagAppend JB JD`. -/
@[simp, grind =]
theorem blockDiagAppend_apply_ge_lt {r d : ℕ} {R : Type*} [Zero R]
    (JB : Matrix (Fin r) (Fin r) R) (JD : Matrix (Fin d) (Fin d) R)
    (i j : Fin (r + d)) (hi : r ≤ (i : ℕ)) (hj : (j : ℕ) < r) :
    blockDiagAppend JB JD i j = 0 := by
  have hnot : ¬ ((i : ℕ) < r) := by omega
  simp [blockDiagAppend_def, hnot, hj]

/-- Lower-right `d × d` block evaluation of `blockDiagAppend JB JD`. -/
@[simp, grind =]
theorem blockDiagAppend_apply_ge_ge {r d : ℕ} {R : Type*} [Zero R]
    (JB : Matrix (Fin r) (Fin r) R) (JD : Matrix (Fin d) (Fin d) R)
    (i j : Fin (r + d)) (hi : r ≤ (i : ℕ)) (hj : r ≤ (j : ℕ)) :
    blockDiagAppend JB JD i j = JD ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩ := by
  have hnot_i : ¬ ((i : ℕ) < r) := by omega
  have hnot_j : ¬ ((j : ℕ) < r) := by omega
  simp [blockDiagAppend_def, hnot_i, hnot_j]

/-- Horizontal concatenation `[B | H]` intertwines `A` with `blockDiagAppend JB JD` if and only if
`A * B = B * JB` and `A * H = H * JD`. -/
theorem mul_appendJordanBlockCols_eq_iff {n r d : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin r) R)
    (H : Matrix (Fin n) (Fin d) R) (JB : Matrix (Fin r) (Fin r) R)
    (JD : Matrix (Fin d) (Fin d) R) :
    A * appendJordanBlockCols B H = appendJordanBlockCols B H * blockDiagAppend JB JD ↔
      A * B = B * JB ∧ A * H = H * JD := by
  have hlt (i : Fin n) (j : Fin (r + d)) (hj : (j : ℕ) < r) :
      (A * appendJordanBlockCols B H) i j = (A * B) i ⟨j, hj⟩ ∧
        (appendJordanBlockCols B H * blockDiagAppend JB JD) i j = (B * JB) i ⟨j, hj⟩ := by
    refine ⟨by simp [Matrix.mul_apply, hj], ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hzero : ∑ s : Fin d,
        appendJordanBlockCols B H i (finSumFinEquiv (Sum.inr s)) *
          blockDiagAppend JB JD (finSumFinEquiv (Sum.inr s)) j = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        have hge : r ≤ ((finSumFinEquiv (Sum.inr s) : Fin (r + d)) : ℕ) := by simp
        rw [blockDiagAppend_apply_ge_lt JB JD _ j hge hj, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((finSumFinEquiv (Sum.inl k) : Fin (r + d)) : ℕ) < r := by simp
    have heq : (⟨(finSumFinEquiv (Sum.inl k) : ℕ), hk⟩ : Fin r) = k := Fin.ext (by simp)
    rw [appendJordanBlockCols_apply_lt B H i _ hk,
      blockDiagAppend_apply_lt_lt JB JD _ j hk hj, heq]
  have hge (i : Fin n) (j : Fin (r + d)) (hj : r ≤ (j : ℕ)) :
      (A * appendJordanBlockCols B H) i j = (A * H) i ⟨(j : ℕ) - r, by omega⟩ ∧
        (appendJordanBlockCols B H * blockDiagAppend JB JD) i j =
          (H * JD) i ⟨(j : ℕ) - r, by omega⟩ := by
    refine ⟨by simp [Matrix.mul_apply, hj], ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hzero : ∑ k : Fin r,
        appendJordanBlockCols B H i (finSumFinEquiv (Sum.inl k)) *
          blockDiagAppend JB JD (finSumFinEquiv (Sum.inl k)) j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : ((finSumFinEquiv (Sum.inl k) : Fin (r + d)) : ℕ) < r := by simp
        rw [blockDiagAppend_apply_lt_ge JB JD _ j hk hj, mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : r ≤ ((finSumFinEquiv (Sum.inr s) : Fin (r + d)) : ℕ) := by simp
    have heq : (⟨(finSumFinEquiv (Sum.inr s) : ℕ) - r, by omega⟩ : Fin d) = s := Fin.ext (by simp)
    rw [appendJordanBlockCols_apply_ge B H i _ hs,
      blockDiagAppend_apply_ge_ge JB JD _ j hs hj, heq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i k
      obtain ⟨hl, hr_eq⟩ := hlt i (Fin.castAdd d k) (by simp)
      have heq : (⟨(Fin.castAdd d k : ℕ), by simp⟩ : Fin r) = k := Fin.ext (by simp)
      rw [heq] at hl hr_eq
      exact hl.symm.trans ((congrFun (congrFun h i) (Fin.castAdd d k)).trans hr_eq)
    · ext i s
      obtain ⟨hl, hr_eq⟩ := hge i (Fin.natAdd r s) (by simp)
      have heq : (⟨(Fin.natAdd r s : ℕ) - r, by simp⟩ : Fin d) = s := Fin.ext (by simp)
      rw [heq] at hl hr_eq
      exact hl.symm.trans ((congrFun (congrFun h i) (Fin.natAdd r s)).trans hr_eq)
  · rintro ⟨hAB, hAH⟩
    ext i j
    by_cases hj : (j : ℕ) < r
    · obtain ⟨hl, hr_eq⟩ := hlt i j hj
      rw [hl, hr_eq, hAB]
    · obtain ⟨hl, hr_eq⟩ := hge i j (by omega)
      rw [hl, hr_eq, hAH]

private theorem linearIndependent_append_of_disjoint {n r d : ℕ} {K : Type*} [Field K]
    {u : Fin r → Fin n → K} {v : Fin d → Fin n → K}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (hdisj : Disjoint (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v))) :
    LinearIndependent K (fun j : Fin (r + d) ↦
      if hj : (j : ℕ) < r then u ⟨j, hj⟩ else v ⟨(j : ℕ) - r, by omega⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hc
  have hleft_eq :
      (∑ k : Fin r, c (finSumFinEquiv (Sum.inl k)) •
        (if hj : ((finSumFinEquiv (Sum.inl k) : Fin (r + d)) : ℕ) < r
          then u ⟨finSumFinEquiv (Sum.inl k), hj⟩
          else v ⟨(finSumFinEquiv (Sum.inl k) : ℕ) - r, by omega⟩)) =
        ∑ k : Fin r, c (finSumFinEquiv (Sum.inl k)) • u k :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  have hright_eq :
      (∑ s : Fin d, c (finSumFinEquiv (Sum.inr s)) •
        (if hj : ((finSumFinEquiv (Sum.inr s) : Fin (r + d)) : ℕ) < r
          then u ⟨finSumFinEquiv (Sum.inr s), hj⟩
          else v ⟨(finSumFinEquiv (Sum.inr s) : ℕ) - r, by omega⟩)) =
        ∑ s : Fin d, c (finSumFinEquiv (Sum.inr s)) • v s :=
    Finset.sum_congr rfl fun s _ ↦ by simp
  rw [hleft_eq, hright_eq] at hc
  let x := ∑ k : Fin r, c (finSumFinEquiv (Sum.inl k)) • u k
  let y := ∑ s : Fin d, c (finSumFinEquiv (Sum.inr s)) • v s
  have hxy : x = -y := eq_neg_of_add_eq_zero_left hc
  have hx_mem : x ∈ Submodule.span K (Set.range u) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hy_mem : x ∈ Submodule.span K (Set.range v) := by
    rw [hxy]
    exact Submodule.neg_mem _
      (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
  have hx0 : x = 0 := hdisj.le_bot ⟨hx_mem, hy_mem⟩
  have hy0 : y = 0 := by
    have hsum : x + y = 0 := hc
    rwa [hx0, zero_add] at hsum
  have hcu := Fintype.linearIndependent_iff.mp hu (fun k ↦ c (finSumFinEquiv (Sum.inl k))) hx0
  have hcv := Fintype.linearIndependent_iff.mp hv (fun s ↦ c (finSumFinEquiv (Sum.inr s))) hy0
  intro j
  obtain ⟨k | s, rfl⟩ := finSumFinEquiv.surjective j
  · exact hcu k
  · exact hcv s

private theorem mulVec_sum_smul {n m : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) (c : Fin m → R) (w : Fin m → Fin n → R) :
    P *ᵥ (∑ k : Fin m, c k • w k) = ∑ k : Fin m, c k • (P *ᵥ w k) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

private theorem le_of_linearIndependent_fin {m n : ℕ} {K : Type*} [Field K]
    {v : Fin m → Fin n → K} (hv : LinearIndependent K v) : m ≤ n := by
  have hle := Submodule.finrank_le (Submodule.span K (Set.range v))
  rwa [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fin_fun] at hle

private theorem linearIndependent_appendCols_of_isUnit {n r d : ℕ} {K : Type*} [Field K]
    (hr : r ≤ n) {B : Matrix (Fin n) (Fin r) K} {P : Matrix (Fin n) (Fin n) K}
    {Y : Matrix (Fin n) (Fin d) K} (hP : IsUnit P)
    (hPB : ∀ j : Fin r, P *ᵥ Pi.single (Fin.castLE hr j) 1 = fun i ↦ B i j)
    (hY : LinearIndependent K (fun s : Fin d ↦ fun i ↦ Y i s))
    (hdisj : Disjoint
      (Submodule.span K (Set.range fun j : Fin r ↦ (Pi.single (Fin.castLE hr j) 1 : Fin n → K)))
      (Submodule.span K (Set.range fun s : Fin d ↦ fun i ↦ Y i s))) :
    LinearIndependent K
      (fun k : Fin (r + d) ↦ fun i ↦ appendJordanBlockCols B (P * Y) i k) := by
  have hstd : LinearIndependent K
      (fun j : Fin r ↦ (Pi.single (Fin.castLE hr j) 1 : Fin n → K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    simpa [Finset.sum_apply, Pi.single_apply, Fin.castLE_inj] using congrFun hc (Fin.castLE hr k)
  let w : Fin (r + d) → Fin n → K := fun k ↦
    if hk : (k : ℕ) < r then Pi.single (Fin.castLE hr ⟨k, hk⟩) 1
    else fun i ↦ Y i ⟨(k : ℕ) - r, by omega⟩
  have hw : LinearIndependent K w := linearIndependent_append_of_disjoint hstd hY hdisj
  have hcol (k : Fin (r + d)) :
      (fun i ↦ appendJordanBlockCols B (P * Y) i k) = P *ᵥ w k := by
    ext i
    by_cases hk : (k : ℕ) < r
    · rw [appendJordanBlockCols_apply_lt B (P * Y) i k hk]
      have hwk : w k = Pi.single (Fin.castLE hr ⟨k, hk⟩) 1 := by simp [w, hk]
      rw [hwk, hPB ⟨k, hk⟩]
    · rw [appendJordanBlockCols_apply_ge B (P * Y) i k (by omega)]
      have hwk : w k = fun l ↦ Y l ⟨(k : ℕ) - r, by omega⟩ := by simp [w, hk]
      rw [hwk, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : P *ᵥ (∑ k : Fin (r + d), c k • w k) = P *ᵥ 0 := by
    rw [Matrix.mulVec_zero, mulVec_sum_smul]
    simpa only [← hcol] using hc
  exact Fintype.linearIndependent_iff.mp hw c (Matrix.mulVec_injective_of_isUnit hP hmul)

/-- **Iterative Jordan block-extension theorem.** Suppose `P = partialTransitionMatrixGen hr B σ`
is invertible (`IsUnit P`) over a field `K` and intertwines `A` with
`J = partialJordanMatrix hr JB U` (`A * P = P * J`), and suppose `Y : Matrix (Fin n) (Fin d) K`
satisfies `J * Y = Y * Matrix.upperJordanBlock d lam` with linearly independent columns whose span
is disjoint from the span of the first `r` standard basis vectors `{Pi.single j 1 | j < r}`.
Setting `H := P * Y`, the horizontally concatenated matrix `appendJordanBlockCols B H` has `r + d`
linearly independent columns (hence `r + d ≤ n`) and intertwines `A` with
`blockDiagAppend JB (Matrix.upperJordanBlock d lam)`. -/
theorem intertwine_append_upperJordanBlock {n r d : ℕ} {K : Type*} [Field K]
    (hr : r ≤ n) {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin r) K}
    {σ : Fin (n - r) → Fin n} {JB : Matrix (Fin r) (Fin r) K}
    {U : Matrix (Fin n) (Fin (n - r)) K} {Y : Matrix (Fin n) (Fin d) K} {lam : K}
    (hP : IsUnit (partialTransitionMatrixGen hr B σ))
    (hAP : A * partialTransitionMatrixGen hr B σ =
      partialTransitionMatrixGen hr B σ * partialJordanMatrix hr JB U)
    (hJY : partialJordanMatrix hr JB U * Y = Y * Matrix.upperJordanBlock d lam)
    (hY : LinearIndependent K (fun s : Fin d ↦ fun i ↦ Y i s))
    (hdisj : Disjoint
      (Submodule.span K (Set.range fun j : Fin r ↦ (Pi.single (Fin.castLE hr j) 1 : Fin n → K)))
      (Submodule.span K (Set.range fun s : Fin d ↦ fun i ↦ Y i s))) :
    LinearIndependent K (fun k : Fin (r + d) ↦ fun i ↦
        appendJordanBlockCols B (partialTransitionMatrixGen hr B σ * Y) i k) ∧
      r + d ≤ n ∧
      A * appendJordanBlockCols B (partialTransitionMatrixGen hr B σ * Y) =
        appendJordanBlockCols B (partialTransitionMatrixGen hr B σ * Y) *
          blockDiagAppend JB (Matrix.upperJordanBlock d lam) := by
  have hlin := linearIndependent_appendCols_of_isUnit hr hP
    (fun j ↦ partialTransitionMatrixGen_mulVec_single_lt hr B σ (Fin.castLE hr j) j.isLt) hY hdisj
  have hAB : A * B = B * JB :=
    ((mul_partialTransitionMatrixGen_eq_iff hr A B σ JB U).mp hAP).1
  have hAH : A * (partialTransitionMatrixGen hr B σ * Y) =
      (partialTransitionMatrixGen hr B σ * Y) * Matrix.upperJordanBlock d lam := by
    rw [← Matrix.mul_assoc, hAP, Matrix.mul_assoc, hJY, ← Matrix.mul_assoc]
  exact ⟨hlin, le_of_linearIndependent_fin hlin,
    (mul_appendJordanBlockCols_eq_iff A B (partialTransitionMatrixGen hr B σ * Y) JB
      (Matrix.upperJordanBlock d lam)).mpr ⟨hAB, hAH⟩⟩

private theorem isUnit_square_of_linearIndependent_cols {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K}
    (hM : LinearIndependent K (fun k : Fin n ↦ fun i ↦ M i k)) :
    IsUnit M := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ k : Fin n, v k • (fun i ↦ M i k) = 0 := by
      ext i
      have hvi := congrFun hv i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hvi
      simpa [Finset.sum_apply, mul_comm] using hvi
    ext k
    exact Fintype.linearIndependent_iff.mp hM v hsum k
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Minv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrixAlgEquiv' e.symm.toLinearMap
  have hM_eq : LinearMap.toMatrixAlgEquiv' e.toLinearMap = M := by
    change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' M) = M
    exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' M
  have hmul₁ : e.toLinearMap * e.symm.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ e.apply_symm_apply x
  have hmul₂ : e.symm.toLinearMap * e.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ e.symm_apply_apply x
  have hvi : M * Minv = 1 := by rw [← hM_eq, ← map_mul, hmul₁, map_one]
  have hiv : Minv * M = 1 := by rw [← hM_eq, ← map_mul, hmul₂, map_one]
  exact ⟨⟨M, Minv, hvi, hiv⟩, rfl⟩

/-- **Terminal `r = n` similarity theorem.** When `B : Matrix (Fin n) (Fin r) K` (`r = n`) has
linearly independent columns over a field `K` and intertwines `A` with `JB` (`A * B = B * JB`),
`A` is similar to `JB.reindex (finCongr hrn) (finCongr hrn)`. -/
theorem isSimilar_of_intertwine_eq_n {n r : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin r) K} {JB : Matrix (Fin r) (Fin r) K}
    (hrn : r = n) (hB : LinearIndependent K (fun k : Fin r ↦ fun i ↦ B i k))
    (hAB : A * B = B * JB) : Matrix.IsSimilar A (JB.reindex (finCongr hrn) (finCongr hrn)) := by
  let P : Matrix (Fin n) (Fin n) K := B.submatrix id (finCongr hrn.symm)
  have hP := isUnit_square_of_linearIndependent_cols (hB.comp _ (finCongr hrn.symm).injective)
  have hAP : A * P = P * JB.reindex (finCongr hrn) (finCongr hrn) := by
    ext i j
    have hlhs : (A * P) i j = (A * B) i (finCongr hrn.symm j) := by simp [P, Matrix.mul_apply]
    have hrhs : (P * JB.reindex (finCongr hrn) (finCongr hrn)) i j =
        (B * JB) i (finCongr hrn.symm j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← (finCongr hrn).sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [P]
    rw [hlhs, hrhs, hAB]
  refine ⟨(hP.unit)⁻¹, ?_⟩
  change (hP.unit)⁻¹.val * A * P = JB.reindex (finCongr hrn) (finCongr hrn)
  have hcancel : (hP.unit)⁻¹.val * P = 1 := Units.inv_mul hP.unit
  rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]

/-- Square (`n × n`) specialization: if `P : Matrix (Fin n) (Fin n) K` has linearly independent
columns over a field `K` and `A * P = P * JB`, then `Matrix.IsSimilar A JB`. -/
theorem isSimilar_of_intertwine_full {n : ℕ} {K : Type*} [Field K]
    {A P JB : Matrix (Fin n) (Fin n) K}
    (hP : LinearIndependent K (fun k : Fin n ↦ fun i ↦ P i k)) (hAP : A * P = P * JB) :
    Matrix.IsSimilar A JB := by simpa using isSimilar_of_intertwine_eq_n rfl hP hAP

end Papers.arxiv_2203_00177
