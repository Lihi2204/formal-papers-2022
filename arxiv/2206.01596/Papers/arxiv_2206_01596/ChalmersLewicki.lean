module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Derȩgowska, Matthew Fickus, Simon
   Foucart, Barbara Lewandowska, "On the value of the fifth maximal projection constant",
   arXiv:2206.01596v2, https://arxiv.org/abs/2206.01596v2, DOI:
   https://doi.org/10.1016/j.jfa.2022.109634. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ChalmersLewicki
public import PaperLib.Analysis.BanachLocalTheory.DeregowskaLewandowska

/-!
# Row-Orthonormal Chalmers–Lewicki Variational Interface and Necessary Optimality Conditions

This module formalizes the row-orthonormal ($U U^\top = I_m$) Chalmers–Lewicki variational
characterization of `NormedSpace.maxRelProjConst m n` ($\lambda(m, n)$) from Theorem 1.1
(`\label{lammbda}`) and the first-order spectral optimality conditions (`\eqref{NecCond1}`,
`\eqref{NecCond2}`, Remark 4.1 `\label{RkCombine2NedCond}`) of
`main.tex`, deduced directly from the column-orthonormal Stiefel
characterization in `PaperLib.Analysis.BanachLocalTheory.ChalmersLewicki`.

## Main declarations

- `Papers.«arxiv-2206.01596».chalmersLewickiObjective`: variational objective
  `∑ i, ∑ j, t i * t j * |(Uᵀ * U) i j|` for `t : Fin n → ℝ` and `U : Matrix (Fin m) (Fin n) ℝ`,
  with `chalmersLewickiObjective_def`, `chalmersLewickiObjective_abs`,
  `chalmersLewickiObjective_le_abs`, `chalmersLewickiObjective_eq_dotProduct`,
  `chalmersLewickiObjective_mul_orthogonal_left`, and `chalmersLewickiObjective_eq_gramAbsSum`.
- `Papers.«arxiv-2206.01596».chalmersLewickiSet`: image of the constraint manifold
  `{(t, U) | ∑ i, (t i)^2 = 1 ∧ U * Uᵀ = 1}` under `chalmersLewickiObjective`, with
  `chalmersLewickiSet_def` and `mem_chalmersLewickiSet_iff`.
- `Papers.«arxiv-2206.01596».maxRelProjConst_zero`,
  `Papers.«arxiv-2206.01596».chalmersLewickiObjective_le_maxRelProjConst`,
  `Papers.«arxiv-2206.01596».isGreatest_chalmersLewickiSet`,
  `Papers.«arxiv-2206.01596».maxRelProjConst_eq_sSup_chalmersLewickiSet`,
  `Papers.«arxiv-2206.01596».exists_chalmersLewicki_maximizer`: Theorem 1.1 (`\label{lammbda}`).
- `Papers.«arxiv-2206.01596».chalmersLewicki_maximizer_abs_gram_le`,
  `Papers.«arxiv-2206.01596».chalmersLewicki_maximizer_abs_gram_mulVec`,
  `Papers.«arxiv-2206.01596».chalmersLewicki_maximizer_sign_trace_le`,
  `Papers.«arxiv-2206.01596».chalmersLewicki_maximizer_sign_trace_eq`,
  `Papers.«arxiv-2206.01596».exists_orthogonal_chalmersLewicki_maximizer_eigen`,
  `Papers.«arxiv-2206.01596».chalmersLewicki_maximizer_diag_eq`: first-order spectral optimality
  conditions (`\eqref{NecCond1}`, `\eqref{NecCond2}`, `\label{RkCombine2NedCond}`).

## Source correspondence

From `main.tex`:
- `\label{lammbda}` (Theorem 1.1): `chalmersLewickiObjective`, `chalmersLewickiSet`,
  `chalmersLewickiObjective_le_maxRelProjConst`, `isGreatest_chalmersLewickiSet`,
  `maxRelProjConst_eq_sSup_chalmersLewickiSet`, `exists_chalmersLewicki_maximizer`.
- `\eqref{NecCond1}`, `\eqref{NecCond2}`, `\label{RkCombine2NedCond}`:
  `chalmersLewicki_maximizer_abs_gram_le`, `chalmersLewicki_maximizer_abs_gram_mulVec`,
  `chalmersLewicki_maximizer_sign_trace_le`, `chalmersLewicki_maximizer_sign_trace_eq`,
  `exists_orthogonal_chalmersLewicki_maximizer_eigen`, `chalmersLewicki_maximizer_diag_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_01596

open Matrix Module NormedSpace Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### Row-orthonormal Chalmers–Lewicki objective and feasible value set -/

section ObjectiveAndSet

/-- The **Chalmers–Lewicki variational objective**
`∑ i, ∑ j, t i * t j * |(Uᵀ * U) i j|` for a weight vector `t : Fin n → ℝ` and a matrix
`U : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def chalmersLewickiObjective {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, t i * t j * |(Uᵀ * U) i j|

/-- Defining formula for `chalmersLewickiObjective`. -/
theorem chalmersLewickiObjective_def {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    chalmersLewickiObjective t U =
      ∑ i : Fin n, ∑ j : Fin n, t i * t j * |(Uᵀ * U) i j| :=
  (rfl)

/-- Replacing `t` by its entrywise absolute value turns every summand of
`chalmersLewickiObjective` into its absolute value. -/
theorem chalmersLewickiObjective_abs {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    chalmersLewickiObjective (fun i ↦ |t i|) U =
      ∑ i : Fin n, ∑ j : Fin n, |t i * t j * (Uᵀ * U) i j| := by
  rw [chalmersLewickiObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_mul]

/-- Taking entrywise absolute values of `t` cannot decrease `chalmersLewickiObjective`. -/
theorem chalmersLewickiObjective_le_abs {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    chalmersLewickiObjective t U ≤ chalmersLewickiObjective (fun i ↦ |t i|) U := by
  rw [chalmersLewickiObjective_def, chalmersLewickiObjective_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_mul _ _)) (abs_nonneg _)

/-- `chalmersLewickiObjective` equals the quadratic form of the entrywise absolute Gram matrix
`|(Uᵀ * U) i j|` evaluated at `t`. -/
theorem chalmersLewickiObjective_eq_dotProduct {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    chalmersLewickiObjective t U =
      dotProduct t ((Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ t) := by
  rw [chalmersLewickiObjective_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Left multiplication by an orthogonal matrix `Q` (`Qᵀ * Q = 1`) leaves
`chalmersLewickiObjective` invariant. -/
theorem chalmersLewickiObjective_mul_orthogonal_left {m n : ℕ} (t : Fin n → ℝ)
    {U : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    chalmersLewickiObjective t (Q * U) = chalmersLewickiObjective t U := by
  have hgram : (Q * U)ᵀ * (Q * U) = Uᵀ * U := by
    calc (Q * U)ᵀ * (Q * U) = Uᵀ * (Qᵀ * Q) * U := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hQ, Matrix.mul_one]
  rw [chalmersLewickiObjective_def, chalmersLewickiObjective_def, hgram]

/-- Bridge between the row-orthonormal `chalmersLewickiObjective` and the Stiefel `gramAbsSum`:
`chalmersLewickiObjective t U = Matrix.gramAbsSum Uᵀ t`. -/
theorem chalmersLewickiObjective_eq_gramAbsSum {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    chalmersLewickiObjective t U = Matrix.gramAbsSum Uᵀ t := by
  rw [chalmersLewickiObjective_def, Matrix.gramAbsSum_def]
  rfl

/-- The **Chalmers–Lewicki feasible value set** for dimensions `(m, n)`: the set of all values
`chalmersLewickiObjective t U` as `(t, U)` ranges over unit vectors `∑ i, (t i)^2 = 1` and
row-orthonormal matrices `U * Uᵀ = 1`. -/
def chalmersLewickiSet (m n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (t : Fin n → ℝ) (U : Matrix (Fin m) (Fin n) ℝ),
    (∑ i : Fin n, (t i) ^ 2 = 1) ∧ U * Uᵀ = 1 ∧ r = chalmersLewickiObjective t U }

/-- Defining formula for `chalmersLewickiSet`. -/
theorem chalmersLewickiSet_def (m n : ℕ) :
    chalmersLewickiSet m n =
      { r : ℝ | ∃ (t : Fin n → ℝ) (U : Matrix (Fin m) (Fin n) ℝ),
        (∑ i : Fin n, (t i) ^ 2 = 1) ∧ U * Uᵀ = 1 ∧ r = chalmersLewickiObjective t U } :=
  (rfl)

/-- Membership characterization for `chalmersLewickiSet`. -/
@[simp, grind =]
theorem mem_chalmersLewickiSet_iff {m n : ℕ} {r : ℝ} :
    r ∈ chalmersLewickiSet m n ↔
      ∃ (t : Fin n → ℝ) (U : Matrix (Fin m) (Fin n) ℝ),
        (∑ i : Fin n, (t i) ^ 2 = 1) ∧ U * Uᵀ = 1 ∧ r = chalmersLewickiObjective t U :=
  Iff.rfl

end ObjectiveAndSet

/-! ### Stiefel bridge and Chalmers–Lewicki trace formula -/

section TraceFormula

private lemma transpose_mem_stiefel_iff {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) :
    Uᵀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m) ↔ U * Uᵀ = 1 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]

private lemma le_of_mul_transpose_eq_one {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) : m ≤ n := by
  have hsurj : Function.Surjective U.mulVecLin := fun y ↦ ⟨Uᵀ *ᵥ y, by
    change U *ᵥ (Uᵀ *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]⟩
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hsurj

/-- At dimension `m = 0`, the maximal relative projection constant `maxRelProjConst 0 n` is `0`. -/
@[scoped simp]
theorem maxRelProjConst_zero (n : ℕ) : NormedSpace.maxRelProjConst 0 n = 0 := by
  rw [NormedSpace.maxRelProjConst_def]
  have hset : ((fun Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↦
      Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank ℝ Y = 0}) = {0} := by
    ext c
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, hY : Module.finrank ℝ Y = 0, rfl⟩
      have hbot : Y = ⊥ := Submodule.finrank_eq_zero.mp hY
      simp [hbot]
    · rintro rfl
      exact ⟨⊥, by simp, by simp⟩
  rw [hset, csSup_singleton]

/-- Nonnegativity of `NormedSpace.maxRelProjConst m n` for all `m, n : ℕ`. -/
theorem maxRelProjConst_nonneg (m n : ℕ) : 0 ≤ NormedSpace.maxRelProjConst m n := by
  rw [NormedSpace.maxRelProjConst_def]
  by_cases hne : ((fun Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↦
      Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank ℝ Y = m}).Nonempty
  · rcases hne with ⟨_, Y, hY, rfl⟩
    exact ENNReal.toReal_nonneg.trans
      (le_csSup ⟨√m, by
        rintro _ ⟨Z, (hZ : Module.finrank ℝ Z = m), rfl⟩
        exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg m)
          (by simpa [hZ] using Z.relativeProjectionConstant_le_sqrt_finrank)⟩ ⟨Y, hY, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- **Chalmers–Lewicki lower bound.** Every feasible pair `(t, U)` with `∑ i, (t i) ^ 2 = 1` and
`U * Uᵀ = 1` yields `chalmersLewickiObjective t U ≤ NormedSpace.maxRelProjConst m n`. -/
theorem chalmersLewickiObjective_le_maxRelProjConst {m n : ℕ}
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1) :
    chalmersLewickiObjective t U ≤ NormedSpace.maxRelProjConst m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hgram : Uᵀ * U = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [chalmersLewickiObjective_def, hgram, maxRelProjConst_zero]
    simp
  · have hmn : m ≤ n := le_of_mul_transpose_eq_one hU
    have hw : Matrix.IsFeasibleWeight (fun i ↦ |t i|) :=
      ⟨fun i ↦ abs_nonneg (t i), by simpa only [dotProduct, ← sq, sq_abs] using ht⟩
    calc chalmersLewickiObjective t U
        ≤ chalmersLewickiObjective (fun i ↦ |t i|) U := chalmersLewickiObjective_le_abs t U
      _ = Matrix.gramAbsSum Uᵀ (fun i ↦ |t i|) := chalmersLewickiObjective_eq_gramAbsSum _ U
      _ ≤ NormedSpace.maxRelProjConst m n :=
          Matrix.gramAbsSum_le_maxRelProjConst hm_pos hmn ((transpose_mem_stiefel_iff U).mpr hU) hw

/-- **Existence of a nonnegative Chalmers–Lewicki maximizer.** For all `1 ≤ n` and `m ≤ n`, there
exist `t : Fin n → ℝ` (`∀ i, 0 ≤ t i`, `∑ i, (t i) ^ 2 = 1`) and `U : Matrix (Fin m) (Fin n) ℝ`
(`U * Uᵀ = 1`) achieving `chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n`. -/
theorem exists_chalmersLewicki_maximizer {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    ∃ (t : Fin n → ℝ) (U : Matrix (Fin m) (Fin n) ℝ),
      (∀ i, 0 ≤ t i) ∧ (∑ i : Fin n, (t i) ^ 2 = 1) ∧ U * Uᵀ = 1 ∧
        chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · let t : Fin n → ℝ := Pi.single (⟨0, hn⟩ : Fin n) 1
    let U : Matrix (Fin 0) (Fin n) ℝ := 0
    have hgram : Uᵀ * U = 0 := by ext i j; simp [Matrix.mul_apply]
    refine ⟨t, U, fun i ↦ by by_cases h : i = ⟨0, hn⟩ <;> simp [t, h], ?_, ?_, ?_⟩
    · simp [t, Pi.single_apply]
    · ext i k; exact Fin.elim0 i
    · rw [chalmersLewickiObjective_def, hgram, maxRelProjConst_zero]
      simp
  · obtain ⟨A, hA, t, ht, hmax⟩ :=
      Matrix.exists_stiefel_feasibleWeight_attaining_maxRelProjConst hm_pos hmn
    refine ⟨t, Aᵀ, ht.nonneg, ht.sum_sq, ?_, ?_⟩
    · exact (transpose_mem_stiefel_iff Aᵀ).mp (by simpa using hA)
    · rw [chalmersLewickiObjective_eq_gramAbsSum, Matrix.transpose_transpose]
      exact hmax

/-- **Chalmers–Lewicki Trace Formula.** For all integers `1 ≤ n` and `m ≤ n`,
`NormedSpace.maxRelProjConst m n` is the greatest element of `chalmersLewickiSet m n`. -/
theorem isGreatest_chalmersLewickiSet {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    IsGreatest (chalmersLewickiSet m n) (NormedSpace.maxRelProjConst m n) := by
  obtain ⟨t, U, _, ht, hU, hmax⟩ := exists_chalmersLewicki_maximizer hn hmn
  refine ⟨⟨t, U, ht, hU, hmax.symm⟩, ?_⟩
  rintro r ⟨t', U', ht', hU', rfl⟩
  exact chalmersLewickiObjective_le_maxRelProjConst ht' hU'

/-- **Chalmers–Lewicki supremum identity.** For all `1 ≤ n` and `m ≤ n`,
`NormedSpace.maxRelProjConst m n = sSup (chalmersLewickiSet m n)`. -/
theorem maxRelProjConst_eq_sSup_chalmersLewickiSet {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    NormedSpace.maxRelProjConst m n = sSup (chalmersLewickiSet m n) :=
  (isGreatest_chalmersLewickiSet hn hmn).csSup_eq.symm

end TraceFormula

/-! ### Private spectral and sign-matrix helpers -/

section PrivateHelpers

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

private lemma gram_symm_entry {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    (Uᵀ * U) j i = (Uᵀ * U) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

private lemma exists_two_sided_inv_of_mulVec_injective {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : Function.Injective G.mulVecLin) :
    ∃ Ginv : Matrix (Fin m) (Fin m) ℝ, G * Ginv = 1 ∧ Ginv * G = 1 := by
  let eG := LinearEquiv.ofInjectiveEndo G.mulVecLin hG
  let Ginv : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ eG.symm (Pi.single j 1) i
  have hmulVec : ∀ x : Fin m → ℝ, Ginv *ᵥ x = eG.symm x := fun x ↦ by
    have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext i; simp only [Matrix.mulVec, dotProduct, Ginv, Matrix.of_apply, Finset.sum_apply,
      LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ginv, ?_, ?_⟩
  · ext i j
    have h2 : (G * Ginv) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hmulVec]; exact eG.apply_symm_apply _
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrFun h2 i
  · ext i j
    have h2 : (Ginv * G) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hmulVec]; exact eG.symm_apply_apply _
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrFun h2 i

private lemma symm_mul_transpose_of_transpose_mul_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : Bᵀ * B = 1) : B * Bᵀ = 1 := by
  have hinj : Function.Injective B.mulVecLin := fun x y hxy ↦ by
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] using
      congrArg (fun z ↦ Bᵀ *ᵥ z) hxy
  obtain ⟨Binv, hR, _⟩ := exists_two_sided_inv_of_mulVec_injective hinj
  have hEq : Bᵀ = Binv := by
    calc Bᵀ = Bᵀ * (B * Binv) := by rw [hR, Matrix.mul_one]
      _ = (Bᵀ * B) * Binv := (Matrix.mul_assoc _ _ _).symm
      _ = Binv := by rw [hB, Matrix.one_mul]
  rwa [hEq]

private lemma isHermitian_of_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]

private lemma signMatrix_symm {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.of fun i j : Fin n ↦ Real.sign ((Uᵀ * U) i j))ᵀ =
      Matrix.of fun i j : Fin n ↦ Real.sign ((Uᵀ * U) i j) := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, gram_symm_entry]

private lemma diag_sign_diag_isHermitian {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
      Matrix.diagonal t).IsHermitian :=
  isHermitian_of_transpose_eq <| by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, signMatrix_symm,
      Matrix.mul_assoc]

private lemma trace_mul_sign_matrix_mul_transpose {m n : ℕ} (t : Fin n → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    (U * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
        Matrix.diagonal t) * Uᵀ).trace =
      chalmersLewickiObjective t U := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal t * S * Matrix.diagonal t
  have hA_entry : ∀ i j : Fin n, A i j = t i * Real.sign ((Uᵀ * U) i j) * t j := fun i j ↦ by
    simp [A, S, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (U * A * Uᵀ).trace = chalmersLewickiObjective t U
  rw [Matrix.trace_mul_cycle U A Uᵀ, Matrix.trace, chalmersLewickiObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Uᵀ * U * A) i i = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA_entry j i, gram_symm_entry U i j]
  calc (Uᵀ * U) i j * (t j * Real.sign ((Uᵀ * U) i j) * t i)
      = t i * t j * (Real.sign ((Uᵀ * U) i j) * (Uᵀ * U) i j) := by ring
    _ = t i * t j * |(Uᵀ * U) i j| := by rw [sign_mul_self]

/-- Spectral decomposition of a real symmetric `n × n` matrix into decreasing eigenvalues and an
orthogonal eigenmatrix `B` (`Bᵀ * B = 1`, `B * Bᵀ = 1`, `A * B = B * diag lam`). -/
private lemma exists_orth_spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Bᵀ * B = 1 ∧ B * Bᵀ = 1 ∧ Antitone lam ∧ A * B = B * Matrix.diagonal lam := by
  let hT : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let lam : Fin n → ℝ := hT.eigenvalues hn
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hT.eigenvectorBasis hn
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hBtB : Bᵀ * B = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin n, (b j₁).ofLp i * (b j₂).ofLp i = ⟪b j₂, b j₁⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have hBBt : B * Bᵀ = 1 := symm_mul_transpose_of_transpose_mul_eq_one hBtB
  have hAB : A * B = B * Matrix.diagonal lam := by
    ext i j
    have heig := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i)
      (hT.apply_eigenvectorBasis hn j)
    rw [Matrix.mul_diagonal]
    have hlhs : (A * B) i j = (A.toEuclideanLin (b j)).ofLp i := by
      simp [Matrix.mul_apply, B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    change (A * B) i j = (b j).ofLp i * lam j
    rw [hlhs]
    simpa only [b, lam, RCLike.ofReal_real_eq_id, id_eq, PiLp.smul_apply, smul_eq_mul,
      mul_comm] using heig
  exact ⟨B, lam, hBtB, hBBt, hT.eigenvalues_antitone hn, hAB⟩

end PrivateHelpers

/-! ### First-order necessary spectral optimality conditions for maximizers -/

section OptimalityConditions

/-- **Rayleigh upper bound for the entrywise absolute Gram matrix.** For every row-orthonormal
matrix `U` (`U * Uᵀ = 1`) and every unit vector `s` (`∑ i, (s i) ^ 2 = 1`), the quadratic form
`sᵀ |Uᵀ U| s` is bounded above by `NormedSpace.maxRelProjConst m n`. -/
theorem chalmersLewicki_maximizer_abs_gram_le {m n : ℕ}
    {U : Matrix (Fin m) (Fin n) ℝ} (hU : U * Uᵀ = 1)
    (s : Fin n → ℝ) (hs : ∑ i : Fin n, (s i) ^ 2 = 1) :
    dotProduct s ((Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ s) ≤
      NormedSpace.maxRelProjConst m n := by
  rw [← chalmersLewickiObjective_eq_dotProduct]
  exact chalmersLewickiObjective_le_maxRelProjConst hs hU

/-- **First necessary optimality condition (eigenvector of `|Uᵀ U|`).** At any maximizer `(t, U)`
of `chalmersLewickiObjective` (`∑ i, (t i) ^ 2 = 1`, `U * Uᵀ = 1`,
`chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n`), the vector `t` is an
eigenvector of the entrywise absolute Gram matrix `|Uᵀ U|` with eigenvalue
`NormedSpace.maxRelProjConst m n`. -/
theorem chalmersLewicki_maximizer_abs_gram_mulVec {m n : ℕ}
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1)
    (hmax : chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n) :
    (Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ t =
      NormedSpace.maxRelProjConst m n • t := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ |(Uᵀ * U) i j|
  let lam : ℝ := NormedSpace.maxRelProjConst m n
  let B : Matrix (Fin n) (Fin n) ℝ := lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G
  have hB_symm : Bᵀ = B := by simp [B, show Gᵀ = G by ext i j; simp [G, gram_symm_entry]]
  have hquad_eq : ∀ s : Fin n → ℝ,
      dotProduct s (B *ᵥ s) = lam * (∑ i : Fin n, (s i) ^ 2) - dotProduct s (G *ᵥ s) := fun s ↦ by
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    congr 2; simp [dotProduct, sq]
  have hB_psd : ∀ s : Fin n → ℝ, 0 ≤ dotProduct s (B *ᵥ s) := fun s ↦ by
    rw [hquad_eq s]
    by_cases hs0 : ∑ i : Fin n, (s i) ^ 2 = 0
    · have hs : s = 0 := funext fun i ↦ sq_eq_zero_iff.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (s k))).1 hs0 i (Finset.mem_univ i)
      simp [hs]
    · have hs_pos : 0 < ∑ i : Fin n, (s i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (s i)) (Ne.symm hs0)
      let r : ℝ := Real.sqrt (∑ i : Fin n, (s i) ^ 2)
      let s' : Fin n → ℝ := r⁻¹ • s
      have hs'_unit : ∑ i : Fin n, (s' i) ^ 2 = 1 := by
        simp only [s', Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, r, inv_pow,
          Real.sq_sqrt hs_pos.le]
        exact inv_mul_cancel₀ hs_pos.ne'
      have hle := chalmersLewicki_maximizer_abs_gram_le hU s' hs'_unit
      have hscale : dotProduct s' (G *ᵥ s') = (r ^ 2)⁻¹ * dotProduct s (G *ᵥ s) := by
        simp only [s', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hscale, show r ^ 2 = ∑ i : Fin n, (s i) ^ 2 from Real.sq_sqrt hs_pos.le] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hs_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul; linarith
  have hBt_quad : dotProduct t (B *ᵥ t) = 0 := by
    rw [hquad_eq t, ht, mul_one, ← chalmersLewickiObjective_eq_dotProduct, hmax, sub_self]
  let y : Fin n → ℝ := B *ᵥ t
  have hy_nonneg : 0 ≤ dotProduct y (B *ᵥ y) := hB_psd y
  have hα : ∀ α : ℝ, 0 ≤ 2 * α * dotProduct y y + α ^ 2 * dotProduct y (B *ᵥ y) := fun α ↦ by
    have h := hB_psd (t + α • y)
    have hsym_cross : dotProduct t (B *ᵥ y) = dotProduct y y := by
      calc dotProduct t (B *ᵥ y) = dotProduct (t ᵥ* B) y := Matrix.dotProduct_mulVec t B y
        _ = dotProduct (t ᵥ* Bᵀ) y := by rw [hB_symm]
        _ = dotProduct (B *ᵥ t) y := by rw [Matrix.vecMul_transpose]
        _ = dotProduct y y := rfl
    have hexp : dotProduct (t + α • y) (B *ᵥ (t + α • y)) =
        dotProduct t (B *ᵥ t) + 2 * α * dotProduct y y + α ^ 2 * dotProduct y (B *ᵥ y) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hsym_cross, show dotProduct y (B *ᵥ t) = dotProduct y y from rfl]; ring
    linarith [h, hexp, hBt_quad]
  have hy_zero : dotProduct y y = 0 := by
    set b := dotProduct y y; set a := dotProduct y (B *ᵥ y)
    have ha1 : 0 < a + 1 := by linarith
    have htest := hα (-(b / (a + 1)))
    have hsimp : 2 * (-(b / (a + 1))) * b + (-(b / (a + 1))) ^ 2 * a =
        -(b ^ 2 * (a + 2) / (a + 1) ^ 2) := by field_simp [ha1.ne']; ring
    rw [hsimp] at htest
    have hnum : b ^ 2 * (a + 2) ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right (show b ^ 2 * (a + 2) / (a + 1) ^ 2 ≤ 0 by linarith)
        (sq_nonneg (a + 1))
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ha1.ne'), zero_mul] at hmul
    exact sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg b))
  have hBt : B *ᵥ t = 0 := funext fun i ↦ mul_self_eq_zero.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (y k))).1 hy_zero i
      (Finset.mem_univ i)
  exact (sub_eq_zero.1 <| by
    simpa only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hBt).symm

/-- **Second necessary optimality condition (trace upper bound).** For any unit vector `t`
(`∑ i, (t i) ^ 2 = 1`), any `U : Matrix (Fin m) (Fin n) ℝ`, and any row-orthonormal
`U' : Matrix (Fin m) (Fin n) ℝ` (`U' * U'ᵀ = 1`), the trace of
`U' * (diag t * sign (Uᵀ * U) * diag t) * U'ᵀ` is at most `NormedSpace.maxRelProjConst m n`. -/
theorem chalmersLewicki_maximizer_sign_trace_le {m n : ℕ}
    {t : Fin n → ℝ} {U U' : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU' : U' * U'ᵀ = 1) :
    (U' * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
        Matrix.diagonal t) * U'ᵀ).trace ≤
      NormedSpace.maxRelProjConst m n := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal t * S * Matrix.diagonal t
  have hA_entry : ∀ i j : Fin n, A i j = t i * Real.sign ((Uᵀ * U) i j) * t j := fun i j ↦ by
    simp [A, S, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hle_abs : (U' * A * U'ᵀ).trace ≤ chalmersLewickiObjective (fun i ↦ |t i|) U' := by
    rw [Matrix.trace_mul_cycle U' A U'ᵀ, Matrix.trace, chalmersLewickiObjective_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (U'ᵀ * U' * A) i i ≤ _
    rw [Matrix.mul_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hA_entry j i, gram_symm_entry U i j]
    calc (U'ᵀ * U') i j * (t j * Real.sign ((Uᵀ * U) i j) * t i)
        ≤ |(U'ᵀ * U') i j * (t j * Real.sign ((Uᵀ * U) i j) * t i)| := le_abs_self _
      _ = |t i| * |t j| * |(U'ᵀ * U') i j| * |Real.sign ((Uᵀ * U) i j)| := by
          simp only [abs_mul]; ring
      _ ≤ |t i| * |t j| * |(U'ᵀ * U') i j| * 1 :=
          mul_le_mul_of_nonneg_left (abs_sign_le_one _)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      _ = |t i| * |t j| * |(U'ᵀ * U') i j| := mul_one _
  exact hle_abs.trans (chalmersLewickiObjective_le_maxRelProjConst
    (by simpa only [sq_abs] using ht) hU')

/-- **Second necessary optimality condition (trace equality at a maximizer).** At any maximizer
`(t, U)` with `chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n`, the trace
`(U * (diag t * sign (Uᵀ * U) * diag t) * Uᵀ).trace` equals `NormedSpace.maxRelProjConst m n`. -/
theorem chalmersLewicki_maximizer_sign_trace_eq {m n : ℕ}
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hmax : chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n) :
    (U * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
        Matrix.diagonal t) * Uᵀ).trace =
      NormedSpace.maxRelProjConst m n :=
  (trace_mul_sign_matrix_mul_transpose t U).trans hmax

/-- **Second necessary optimality condition (orthogonal rotation to top-$m$ eigenvectors).** At any
maximizer `(t, U)` (`∑ i, (t i) ^ 2 = 1`, `U * Uᵀ = 1`,
`chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n`), there exist an orthogonal
`m × m` matrix `Q` and decreasing eigenvalues `μ : Fin m → ℝ` such that `Q * U` preserves both
`U * Uᵀ = 1` and `Uᵀ * U`, the rows of `Q * U` are eigenvectors of
`A = diag t * sign (Uᵀ * U) * diag t` with eigenvalues `μ`, `∑ k, μ k = maxRelProjConst m n`, and
`∑ k, μ k` is the global Ky Fan maximum of `(U' * A * U'ᵀ).trace` over row-orthonormal `U'`. -/
theorem exists_orthogonal_chalmersLewicki_maximizer_eigen {m n : ℕ}
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1)
    (hmax : chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Antitone μ ∧
      (Q * U) * (Q * U)ᵀ = 1 ∧ (Q * U)ᵀ * (Q * U) = Uᵀ * U ∧
      (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
          Matrix.diagonal t) * (Q * U)ᵀ = (Q * U)ᵀ * Matrix.diagonal μ ∧
      (∑ k : Fin m, μ k) = NormedSpace.maxRelProjConst m n ∧
      ∀ U' : Matrix (Fin m) (Fin n) ℝ, U' * U'ᵀ = 1 →
        (U' * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
          Matrix.diagonal t) * U'ᵀ).trace ≤ ∑ k : Fin m, μ k := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) * Matrix.diagonal t
  have hA : A.IsHermitian := diag_sign_diag_isHermitian t U
  have hmn : m ≤ n := le_of_mul_transpose_eq_one hU
  have hUt_stiefel : Uᵀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin m) :=
    (transpose_mem_stiefel_iff U).mpr hU
  have htr_U : (U * A * Uᵀ).trace = NormedSpace.maxRelProjConst m n :=
    chalmersLewicki_maximizer_sign_trace_eq hmax
  obtain ⟨W₀, hW₀, htr_W₀⟩ :=
    hA.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀
      (by simpa only [Fintype.card_fin] using hmn)
  have hW₀_row : W₀ᵀ * (W₀ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact (transpose_mem_stiefel_iff W₀ᵀ).mp (by simpa using hW₀)
  have hsum_le : ∑ k : Fin m, hA.eigenvalues₀
      (Fin.castLE (by simpa only [Fintype.card_fin] using hmn) k) ≤
      NormedSpace.maxRelProjConst m n := by
    rw [← htr_W₀]
    simpa only [Matrix.transpose_transpose] using chalmersLewicki_maximizer_sign_trace_le ht hW₀_row
  have hle_sum : NormedSpace.maxRelProjConst m n ≤
      ∑ k : Fin m, hA.eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hmn) k) := by
    rw [← htr_U]
    simpa only [Matrix.transpose_transpose] using
      hA.trace_transpose_mul_le_sum_eigenvalues₀
        (by simpa only [Fintype.card_fin] using hmn) hUt_stiefel
  have hsum_eq : ∑ k : Fin m, hA.eigenvalues₀
      (Fin.castLE (by simpa only [Fintype.card_fin] using hmn) k) =
      NormedSpace.maxRelProjConst m n :=
    le_antisymm hsum_le hle_sum
  have htr_Ut : ((Uᵀ)ᵀ * A * Uᵀ).trace =
      ∑ k : Fin m, hA.eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hmn) k) := by
    rw [Matrix.transpose_transpose, htr_U, hsum_eq]
  have hinv : A * Uᵀ = Uᵀ * (U * A * Uᵀ) := by
    simpa only [Matrix.transpose_transpose] using
      hA.mul_eq_mul_transpose_mul_of_trace_eq
        (by simpa only [Fintype.card_fin] using hmn) hUt_stiefel htr_Ut
  let H : Matrix (Fin m) (Fin m) ℝ := U * A * Uᵀ
  have hH_symm : H.IsHermitian := isHermitian_of_transpose_eq <| by
    have hA_symm : Aᵀ = A := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
    simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, hA_symm, Matrix.mul_assoc]
  obtain ⟨R, μ, hRtR, hRRt, hμ_anti, hHR⟩ := exists_orth_spectral_decomp hH_symm
  let Q : Matrix (Fin m) (Fin m) ℝ := Rᵀ
  have hQQt : Q * Qᵀ = 1 := by simpa only [Q, Matrix.transpose_transpose] using hRtR
  have hQtQ : Qᵀ * Q = 1 := by simpa only [Q, Matrix.transpose_transpose] using hRRt
  have hQU_row : (Q * U) * (Q * U)ᵀ = 1 := by
    calc (Q * U) * (Q * U)ᵀ = Q * (U * Uᵀ) * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hQQt]
  have hQU_gram : (Q * U)ᵀ * (Q * U) = Uᵀ * U := by
    calc (Q * U)ᵀ * (Q * U) = Uᵀ * (Qᵀ * Q) * U := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hQtQ, Matrix.mul_one]
  have hQU_eig : A * (Q * U)ᵀ = (Q * U)ᵀ * Matrix.diagonal μ := by
    calc A * (Q * U)ᵀ = (A * Uᵀ) * R := by
          simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * (H * R) := by rw [hinv, Matrix.mul_assoc]
      _ = (Q * U)ᵀ * Matrix.diagonal μ := by
          rw [hHR]; simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
  have hsum_μ : ∑ k : Fin m, μ k = NormedSpace.maxRelProjConst m n := by
    calc ∑ k : Fin m, μ k = (Rᵀ * (H * R)).trace := by
          rw [hHR, ← Matrix.mul_assoc, hRtR, Matrix.one_mul, Matrix.trace_diagonal]
      _ = (R * Rᵀ * H).trace := by
          rw [Matrix.trace_mul_comm Rᵀ (H * R), Matrix.mul_assoc, Matrix.trace_mul_comm H (R * Rᵀ)]
      _ = NormedSpace.maxRelProjConst m n := by rw [hRRt, Matrix.one_mul]; exact htr_U
  exact ⟨Q, μ, hQQt, hQtQ, hμ_anti, hQU_row, hQU_gram, hQU_eig, hsum_μ,
    fun U' hU' ↦ hsum_μ.symm ▸ chalmersLewicki_maximizer_sign_trace_le ht hU'⟩

/-- **Combined diagonal identity from the two necessary optimality conditions.** For any
`t : Fin n → ℝ`, `U : Matrix (Fin m) (Fin n) ℝ`, `μ : Fin m → ℝ`, and `lam : ℝ` satisfying
`|Uᵀ U| t = lam • t` and `(diag t * sign (Uᵀ U) * diag t) * Uᵀ = Uᵀ * diag μ`, every diagonal
entry satisfies `(Uᵀ * diag μ * U) i i = lam * (t i) ^ 2`. -/
theorem chalmersLewicki_maximizer_diag_eq {m n : ℕ}
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ} {μ : Fin m → ℝ} {lam : ℝ}
    (habs : (Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ t = lam • t)
    (heig : (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
        Matrix.diagonal t) * Uᵀ = Uᵀ * Matrix.diagonal μ)
    (i : Fin n) :
    (Uᵀ * Matrix.diagonal μ * U) i i = lam * (t i) ^ 2 := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal t * S * Matrix.diagonal t
  have hA_symm : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      diag_sign_diag_isHermitian t U
  have hA_entry : ∀ a b : Fin n, A a b = t a * Real.sign ((Uᵀ * U) a b) * t b := fun a b ↦ by
    simp [A, S, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hUA : U * A = Matrix.diagonal μ * U := by
    have ht_eq := congrArg Matrix.transpose (show A * Uᵀ = Uᵀ * Matrix.diagonal μ from heig)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      hA_symm] using ht_eq
  have hmat : Uᵀ * Matrix.diagonal μ * U = (Uᵀ * U) * A := by
    calc Uᵀ * Matrix.diagonal μ * U = Uᵀ * (U * A) := by rw [Matrix.mul_assoc, ← hUA]
      _ = (Uᵀ * U) * A := (Matrix.mul_assoc _ _ _).symm
  rw [hmat, Matrix.mul_apply]
  have hrow : ∑ j : Fin n, (Uᵀ * U) i j * A j i =
      t i * ((Matrix.of fun a b ↦ |(Uᵀ * U) a b|) *ᵥ t) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA_entry j i, gram_symm_entry U i j]
    calc (Uᵀ * U) i j * (t j * Real.sign ((Uᵀ * U) i j) * t i)
        = t i * (Real.sign ((Uᵀ * U) i j) * (Uᵀ * U) i j * t j) := by ring
      _ = t i * (|(Uᵀ * U) i j| * t j) := by rw [sign_mul_self]
  rw [hrow, habs, Pi.smul_apply, smul_eq_mul]; ring

end OptimalityConditions

end Papers.arxiv_2206_01596
