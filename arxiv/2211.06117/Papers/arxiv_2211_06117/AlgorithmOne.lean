module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.SingleConnectedAndUnitary
public import Papers.arxiv_2211_06117.QuadraticForm

/-!
# Algorithm 1: Closed-Form Global Optimal Fully Connected RIS Scattering Matrix

This module formalizes Algorithm 1 and the global optimality theorems for fully connected
BD-RIS in single-user SISO systems, from Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
*"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces"*
(`arXiv:2211.06117v1`), Subsection III-A.

## Main declarations

* `Papers.arxiv_2211_06117.IsZeroSumWeylAntitone`: Spectral Weyl sign and zero-sum invariant
  satisfied by `risEigenvalues hRI hIT` for equal-norm channels.
* `Papers.arxiv_2211_06117.alg1MatrixT2`, `Papers.arxiv_2211_06117.alg1MatrixT3`,
  `Papers.arxiv_2211_06117.alg1MatrixTGe4`, `Papers.arxiv_2211_06117.alg1MatrixT`:
  Closed-form orthogonal rotation matrix `T` for all RIS dimensions.
* `Papers.arxiv_2211_06117.alg1OrthogonalV`: Eigenvector rotation `V = U T` equalizing rotated
  channel magnitudes.
* `Papers.arxiv_2211_06117.alg1ScatteringFin`, `Papers.arxiv_2211_06117.alg1Scattering`:
  Direct-link-free closed-form fully connected optimal scattering matrix `barTheta` on `Fin N` and
  on any `[Fintype n]`.
* `Papers.arxiv_2211_06117.fullyConnectedOptimalScattering`: Phase-aligned fully connected
  optimal scattering matrix `exp (I * arg hRT) • alg1Scattering hRI hIT`.
* `Papers.arxiv_2211_06117.sisoReceivedPower_le_fullyConnectedBound`,
  `Papers.arxiv_2211_06117.sisoReceivedPower_fullyConnectedOptimalScattering`: Global upper
  bound `PT * (‖hRT‖ + ‖hRI‖₂ * ‖hIT‖₂) ^ 2` and exact achievement for any channel realization.

## Source correspondence

* `\label{eq:diag-quad-form2-NI2}`, `\label{eq:diag-quad-form2-NI3}`, `\label{eq:t1-NI3}`,
  `\label{eq:K}`, `\label{eq:diag-quad-form2}`, `\label{eq:t1}`, `\label{eq:t2}`,
  `\label{eq:a1a2}`, `\label{alg:theta-siso}`: `alg1MatrixT2`, `alg1MatrixT3`, `alg1_eqK_solution`,
  `alg1MatrixTGe4`, `alg1_eqA1A2_solution`, `alg1MatrixT`, `alg1OrthogonalV`, `alg1ScatteringFin`,
  `alg1Scattering`, `isFullyConnectedScattering_alg1Scattering`, `dotProduct_alg1Scattering_mulVec`,
  `normalizedReceivedPower_alg1Scattering`.
* `\label{eq:T dir}`, `\label{eq:PR-UB-FC}`: `fullyConnectedOptimalScattering`,
  `isFullyConnectedScattering_fullyConnectedOptimalScattering`,
  `sisoReceivedPower_le_fullyConnectedBound`, `sisoReceivedPower_fullyConnectedOptimalScattering`.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix

section Alg1MatrixT

/-- Structural eigenvalue invariant satisfied by `risEigenvalues hRI hIT` whenever `hRI` and `hIT`
have equal Euclidean norm: the sequence is antitone, sums to zero, is nonpositive at indices
`2 ≤ i`, and is nonnegative at indices `i + 2 < N`. -/
def IsZeroSumWeylAntitone (N : ℕ) (δ : Fin N → ℝ) : Prop :=
  Antitone δ ∧ (∑ i : Fin N, δ i = 0) ∧
    (∀ i : Fin N, 2 ≤ i.val → δ i ≤ 0) ∧
    (∀ i : Fin N, i.val + 2 < N → 0 ≤ δ i)

theorem isZeroSumWeylAntitone_def (N : ℕ) (δ : Fin N → ℝ) :
    IsZeroSumWeylAntitone N δ =
      (Antitone δ ∧ (∑ i : Fin N, δ i = 0) ∧
        (∀ i : Fin N, 2 ≤ i.val → δ i ≤ 0) ∧
        (∀ i : Fin N, i.val + 2 < N → 0 ≤ δ i)) := by
  rfl

theorem isZeroSumWeylAntitone_iff (N : ℕ) (δ : Fin N → ℝ) :
    IsZeroSumWeylAntitone N δ ↔
      Antitone δ ∧ (∑ i : Fin N, δ i = 0) ∧
        (∀ i : Fin N, 2 ≤ i.val → δ i ≤ 0) ∧
        (∀ i : Fin N, i.val + 2 < N → 0 ≤ δ i) := by
  rfl

/-- Whenever `hRI` and `hIT` have equal Euclidean norm, `risEigenvalues hRI hIT` satisfies
`IsZeroSumWeylAntitone N`. -/
theorem isZeroSumWeylAntitone_risEigenvalues {N : ℕ} {hRI hIT : Fin N → ℂ}
    (h : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    IsZeroSumWeylAntitone N (risEigenvalues hRI hIT) :=
  ⟨risEigenvalues_antitone hRI hIT, sum_risEigenvalues_eq_zero h,
    risEigenvalues_nonpos_of_two_le hRI hIT, risEigenvalues_nonneg_of_add_two_lt hRI hIT⟩

private lemma mem_orthogonalGroup_of_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} (h : Tᵀ * T = 1) :
    T ∈ orthogonalGroup n ℝ :=
  ⟨h, mul_eq_one_comm.mp h⟩

/-- Closed-form `2 × 2` orthogonal matrix `T` for two-element fully connected BD-RIS
optimization. -/
noncomputable def alg1MatrixT2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt (1 / 2), Real.sqrt (1 / 2)],
    ![Real.sqrt (1 / 2), -Real.sqrt (1 / 2)]]

theorem alg1MatrixT2_def :
    alg1MatrixT2 =
      Matrix.of ![![Real.sqrt (1 / 2), Real.sqrt (1 / 2)],
        ![Real.sqrt (1 / 2), -Real.sqrt (1 / 2)]] := by
  rfl

/-- The `2 × 2` matrix `alg1MatrixT2` belongs to `orthogonalGroup (Fin 2) ℝ`. -/
theorem alg1MatrixT2_mem_orthogonalGroup :
    alg1MatrixT2 ∈ orthogonalGroup (Fin 2) ℝ := by
  apply mem_orthogonalGroup_of_transpose_mul_self
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [alg1MatrixT2, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, ite_true, ite_false] <;>
    linarith

/-- Every column of `alg1MatrixT2` annihilates the diagonal quadratic form associated with any
`δ : Fin 2 → ℝ` satisfying `IsZeroSumWeylAntitone 2 δ`. -/
theorem alg1MatrixT2_quadForm_eq_zero {δ : Fin 2 → ℝ} (hδ : IsZeroSumWeylAntitone 2 δ) (j : Fin 2) :
    ∑ i : Fin 2, δ i * (alg1MatrixT2 i j) ^ 2 = 0 := by
  rw [isZeroSumWeylAntitone_iff] at hδ
  have hsum : δ 0 + δ 1 = 0 := by simpa [Fin.sum_univ_two] using hδ.2.1
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  fin_cases j <;>
    simp only [alg1MatrixT2, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
    nlinarith

/-- Core `3 × 3` parameterized matrix used in `alg1MatrixT3`. -/
def alg1Core3 (p q s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![p, s * q, -(s * q)], ![0, s, s], ![q, -(s * p), s * p]]

private lemma alg1Core3_mem_orthogonalGroup {p q s : ℝ}
    (hpq : p * p + q * q = 1) (hs_sq : s * s = 1 / 2) :
    alg1Core3 p q s ∈ orthogonalGroup (Fin 3) ℝ := by
  apply mem_orthogonalGroup_of_transpose_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alg1Core3, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination hpq
  · ring
  · ring
  · ring
  · linear_combination (s * s) * hpq + 2 * hs_sq
  · linear_combination -(s * s) * hpq
  · ring
  · linear_combination -(s * s) * hpq
  · linear_combination (s * s) * hpq + 2 * hs_sq

private lemma alg1Core3_quadForm_eq_zero {δ : Fin 3 → ℝ} {p q s : ℝ}
    (hsum : δ 0 + δ 1 + δ 2 = 0)
    (hd02 : δ 0 * p ^ 2 + δ 2 * q ^ 2 = 0)
    (hd_alt : δ 0 * q ^ 2 + δ 2 * p ^ 2 = δ 0 + δ 2)
    (hs_sq : s ^ 2 = 1 / 2) (j : Fin 3) :
    ∑ i : Fin 3, δ i * (alg1Core3 p q s i j) ^ 2 = 0 := by
  fin_cases j <;>
    simp [alg1Core3, Fin.sum_univ_three]
  · linear_combination hd02
  · linear_combination (s ^ 2) * hd_alt + (δ 0 + δ 1 + δ 2) * hs_sq + (1 / 2) * hsum
  · linear_combination (s ^ 2) * hd_alt + (δ 0 + δ 1 + δ 2) * hs_sq + (1 / 2) * hsum

/-- Closed-form `3 × 3` orthogonal matrix `T` for three-element fully connected BD-RIS
optimization. Falls back to the identity matrix in the degenerate case `δ 0 - δ 2 = 0`. -/
noncomputable def alg1MatrixT3 (δ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if δ 0 - δ 2 = 0 then 1
  else
    alg1Core3
      (Real.sqrt (-δ 2 / (δ 0 - δ 2)))
      (Real.sqrt (δ 0 / (δ 0 - δ 2)))
      (Real.sqrt (1 / 2))

theorem alg1MatrixT3_def (δ : Fin 3 → ℝ) :
    alg1MatrixT3 δ =
      if δ 0 - δ 2 = 0 then 1
      else
        let p := Real.sqrt (-δ 2 / (δ 0 - δ 2))
        let q := Real.sqrt (δ 0 / (δ 0 - δ 2))
        let s := Real.sqrt (1 / 2)
        Matrix.of ![![p, s * q, -(s * q)], ![0, s, s], ![q, -(s * p), s * p]] := by
  rfl

/-- For any `δ : Fin 3 → ℝ` satisfying `IsZeroSumWeylAntitone 3 δ`, `alg1MatrixT3 δ` belongs to
`orthogonalGroup (Fin 3) ℝ`. -/
theorem alg1MatrixT3_mem_orthogonalGroup {δ : Fin 3 → ℝ} (hδ : IsZeroSumWeylAntitone 3 δ) :
    alg1MatrixT3 δ ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [isZeroSumWeylAntitone_iff] at hδ
  dsimp only [alg1MatrixT3]
  split_ifs with hdeg
  · exact OneMemClass.one_mem _
  · have h0 : 0 ≤ δ 0 := hδ.2.2.2 0 (by decide)
    have h2 : δ 2 ≤ 0 := hδ.2.2.1 2 (by decide)
    have hd_pos : 0 < δ 0 - δ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hdeg)
    apply alg1Core3_mem_orthogonalGroup
    · rw [Real.mul_self_sqrt (div_nonneg (by linarith) hd_pos.le),
        Real.mul_self_sqrt (div_nonneg h0 hd_pos.le), ← add_div,
        show -δ 2 + δ 0 = δ 0 - δ 2 by ring, div_self hdeg]
    · exact Real.mul_self_sqrt (by norm_num)

/-- Every column of `alg1MatrixT3 δ` annihilates the diagonal quadratic form associated with any
`δ : Fin 3 → ℝ` satisfying `IsZeroSumWeylAntitone 3 δ`. -/
theorem alg1MatrixT3_quadForm_eq_zero {δ : Fin 3 → ℝ} (hδ : IsZeroSumWeylAntitone 3 δ) (j : Fin 3) :
    ∑ i : Fin 3, δ i * (alg1MatrixT3 δ i j) ^ 2 = 0 := by
  rw [isZeroSumWeylAntitone_iff] at hδ
  have hsum : δ 0 + δ 1 + δ 2 = 0 := by simpa [Fin.sum_univ_three] using hδ.2.1
  have h0 : 0 ≤ δ 0 := hδ.2.2.2 0 (by decide)
  have h2 : δ 2 ≤ 0 := hδ.2.2.1 2 (by decide)
  dsimp only [alg1MatrixT3]
  split_ifs with hdeg
  · have h01 : δ 1 ≤ δ 0 := hδ.1 (by decide)
    have h12 : δ 2 ≤ δ 1 := hδ.1 (by decide)
    have hd0 : δ 0 = 0 := by linarith
    have hd1 : δ 1 = 0 := by linarith
    have hd2 : δ 2 = 0 := by linarith
    simp [Fin.sum_univ_three, hd0, hd1, hd2]
  · have hd_pos : 0 < δ 0 - δ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hdeg)
    have hp_sq : Real.sqrt (-δ 2 / (δ 0 - δ 2)) ^ 2 = -δ 2 / (δ 0 - δ 2) :=
      Real.sq_sqrt (div_nonneg (by linarith) hd_pos.le)
    have hq_sq : Real.sqrt (δ 0 / (δ 0 - δ 2)) ^ 2 = δ 0 / (δ 0 - δ 2) :=
      Real.sq_sqrt (div_nonneg h0 hd_pos.le)
    apply alg1Core3_quadForm_eq_zero hsum
    · rw [hp_sq, hq_sq]; ring
    · rw [hp_sq, hq_sq]
      have hfac : δ 0 * (δ 0 / (δ 0 - δ 2)) + δ 2 * (-δ 2 / (δ 0 - δ 2)) =
          (δ 0 + δ 2) * (δ 0 - δ 2) / (δ 0 - δ 2) := by ring
      rw [hfac, mul_div_cancel_right₀ _ hdeg]
    · exact Real.sq_sqrt (by norm_num)

/-- Algebraic verification of `\label{eq:K}` (`main.tex` L467–469) in the `N_I = 3` construction:
when `δ 0 + δ 1 + δ 2 = 0`, `δ 0 - δ 2 ≠ 0`, and `K ≠ 0`, the quadratic form condition
reduces to `(δ 0 + δ 2) * (2 / K ^ 2 - 1) = 0`, and vanishes identically at `K = Real.sqrt 2`. -/
theorem alg1_eqK_solution {δ : Fin 3 → ℝ} (hsum : δ 0 + δ 1 + δ 2 = 0)
    (hdiff : δ 0 - δ 2 ≠ 0) {K : ℝ} (hK : K ≠ 0) :
    (δ 0 ^ 2 / (K ^ 2 * (δ 0 - δ 2)) + δ 1 * (1 - 1 / K ^ 2) -
        δ 2 ^ 2 / (K ^ 2 * (δ 0 - δ 2)) =
      (δ 0 + δ 2) * (2 / K ^ 2 - 1)) ∧
      (K = Real.sqrt 2 →
        δ 0 ^ 2 / (K ^ 2 * (δ 0 - δ 2)) + δ 1 * (1 - 1 / K ^ 2) -
          δ 2 ^ 2 / (K ^ 2 * (δ 0 - δ 2)) = 0) := by
  have hδ1 : δ 1 = -(δ 0 + δ 2) := by linarith
  refine ⟨?_, fun hK_eq ↦ ?_⟩
  · rw [hδ1]
    field_simp [hdiff, hK]
    ring
  · subst hK_eq
    have hK2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hδ1, hK2]
    field_simp [hdiff]
    ring

private lemma sum_fin_eq_add_four {N : ℕ} (hN : 4 ≤ N) (f : Fin N → ℝ)
    (hmid : ∀ i : Fin N, 2 ≤ i.val → i.val + 2 < N → f i = 0) :
    ∑ i : Fin N, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨N - 2, by omega⟩ + f ⟨N - 1, by omega⟩ := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨N - 2, by omega⟩
  let i3 : Fin N := ⟨N - 1, by omega⟩
  let S : Finset (Fin N) := {i0, i1, i2, i3}
  have hsum : ∑ i : Fin N, f i = ∑ i ∈ S, f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, i0, i1, i2, i3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      not_or] at hi
    obtain ⟨h0, h1, h2, h3⟩ := hi
    exact hmid i (by omega) (by omega)
  have h0 : i0 ∉ ({i1, i2, i3} : Finset (Fin N)) := by
    simp only [i0, i1, i2, i3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have h1 : i1 ∉ ({i2, i3} : Finset (Fin N)) := by
    simp only [i1, i2, i3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have h2 : i2 ∉ ({i3} : Finset (Fin N)) := by
    simp only [i2, i3, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsum]
  dsimp only [S]
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

/-- Core `N × N` parameterized matrix used in `alg1MatrixTGe4`. -/
def alg1CoreGe4 {N : ℕ} (p₁ q₁ p₂ q₂ s : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then
      if i.val = 0 then p₁ else if i.val = N - 2 then q₁ else 0
    else if j.val = 1 then
      if i.val = 1 then p₂ else if i.val = N - 1 then q₂ else 0
    else if j.val = 2 then
      if i.val = 0 then s * q₁
      else if i.val = 1 then s * q₂
      else if i.val = N - 2 then -(s * p₁)
      else if i.val = N - 1 then -(s * p₂)
      else 0
    else if j.val = 3 then
      if i.val = 0 then s * q₁
      else if i.val = 1 then -(s * q₂)
      else if i.val = N - 2 then -(s * p₁)
      else if i.val = N - 1 then s * p₂
      else 0
    else
      if i.val + 2 = j.val then 1 else 0

private lemma alg1CoreGe4_mid_row_of_lt_four {N : ℕ} {p₁ q₁ p₂ q₂ s : ℝ}
    {i j : Fin N} (hi_low : 2 ≤ i.val) (hi_high : i.val + 2 < N) (hj : j.val < 4) :
    alg1CoreGe4 p₁ q₁ p₂ q₂ s i j = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  have hi1 : i.val ≠ 1 := by omega
  have hi2 : i.val ≠ N - 2 := by omega
  have hi3 : i.val ≠ N - 1 := by omega
  have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases hj_cases with h | h | h | h <;>
    simp [alg1CoreGe4, h, hi0, hi1, hi2, hi3]

private lemma alg1CoreGe4_of_four_le {N : ℕ} {p₁ q₁ p₂ q₂ s : ℝ}
    {i j : Fin N} (hj : 4 ≤ j.val) :
    alg1CoreGe4 p₁ q₁ p₂ q₂ s i j = if i.val + 2 = j.val then 1 else 0 := by
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  have hj2 : j.val ≠ 2 := by omega
  have hj3 : j.val ≠ 3 := by omega
  simp [alg1CoreGe4, hj0, hj1, hj2, hj3]

private lemma ge_four_index_ne {N : ℕ} (hN : 4 ≤ N) :
    N - 2 ≠ 0 ∧ N - 2 ≠ 1 ∧ N - 1 ≠ 0 ∧ N - 1 ≠ 1 ∧ N - 1 ≠ N - 2 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma alg1CoreGe4_mem_orthogonalGroup {N : ℕ} (hN : 4 ≤ N) {p₁ q₁ p₂ q₂ s : ℝ}
    (hpq₁ : p₁ * p₁ + q₁ * q₁ = 1) (hpq₂ : p₂ * p₂ + q₂ * q₂ = 1)
    (hs_sq : s * s = 1 / 2) :
    alg1CoreGe4 (N := N) p₁ q₁ p₂ q₂ s ∈ orthogonalGroup (Fin N) ℝ := by
  apply mem_orthogonalGroup_of_transpose_mul_self
  ext j₁ j₂
  rw [Matrix.mul_apply]
  by_cases hj₁ : j₁.val < 4
  · rw [sum_fin_eq_add_four hN
      (fun i ↦ (alg1CoreGe4 (N := N) p₁ q₁ p₂ q₂ s)ᵀ j₁ i *
        alg1CoreGe4 (N := N) p₁ q₁ p₂ q₂ s i j₂)
      (fun i hlow hhigh ↦ by
        rw [transpose_apply, alg1CoreGe4_mid_row_of_lt_four hlow hhigh hj₁, zero_mul])]
    by_cases hj₂ : j₂.val < 4
    · have hj₁_cases : j₁.val = 0 ∨ j₁.val = 1 ∨ j₁.val = 2 ∨ j₁.val = 3 := by omega
      have hj₂_cases : j₂.val = 0 ∨ j₂.val = 1 ∨ j₂.val = 2 ∨ j₂.val = 3 := by omega
      obtain ⟨hN2_ne0, hN2_ne1, hN1_ne0, hN1_ne1, hN1_neN2⟩ := ge_four_index_ne hN
      rcases hj₁_cases with h1 | h1 | h1 | h1 <;>
        rcases hj₂_cases with h2 | h2 | h2 | h2 <;>
        simp only [transpose_apply, alg1CoreGe4, of_apply, Matrix.one_apply,
          Fin.ext_iff, h1, h2, hN2_ne0, hN2_ne1, hN1_ne0, hN1_ne1, hN1_neN2, hN1_neN2.symm,
          hN2_ne0.symm, hN2_ne1.symm, hN1_ne0.symm, hN1_ne1.symm, one_ne_zero,
          zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false]
      · linear_combination hpq₁
      · ring
      · ring
      · ring
      · ring
      · linear_combination hpq₂
      · ring
      · ring
      · ring
      · ring
      · linear_combination (s * s) * hpq₁ + (s * s) * hpq₂ + 2 * hs_sq
      · linear_combination (s * s) * hpq₁ - (s * s) * hpq₂
      · ring
      · ring
      · linear_combination (s * s) * hpq₁ - (s * s) * hpq₂
      · linear_combination (s * s) * hpq₁ + (s * s) * hpq₂ + 2 * hs_sq
    · have hj₂_ge : 4 ≤ j₂.val := by omega
      have hne : j₁ ≠ j₂ := by intro h; subst h; omega
      simp only [transpose_apply, Matrix.one_apply, hne, ite_false,
        alg1CoreGe4_of_four_le hj₂_ge]
      have h0 : 0 + 2 ≠ j₂.val := by omega
      have h1 : 1 + 2 ≠ j₂.val := by omega
      have h2 : (N - 2) + 2 ≠ j₂.val := by omega
      have h3 : (N - 1) + 2 ≠ j₂.val := by omega
      simp [h0, h1, h2, h3]
  · have hj₁_ge : 4 ≤ j₁.val := by omega
    let istar : Fin N := ⟨j₁.val - 2, by omega⟩
    rw [Finset.sum_eq_single istar (fun i _ hi ↦ by
      rw [transpose_apply, alg1CoreGe4_of_four_le hj₁_ge]
      have hne : i.val + 2 ≠ j₁.val := by
        intro heq
        apply hi
        ext
        dsimp [istar]
        omega
      simp [hne]) (fun h ↦ (h (Finset.mem_univ istar)).elim)]
    have histar : (alg1CoreGe4 (N := N) p₁ q₁ p₂ q₂ s)ᵀ j₁ istar = 1 := by
      rw [transpose_apply, alg1CoreGe4_of_four_le hj₁_ge]
      have : istar.val + 2 = j₁.val := by dsimp [istar]; omega
      simp [this]
    rw [histar, one_mul]
    by_cases hj₂ : j₂.val < 4
    · have hne : j₁ ≠ j₂ := by intro h; subst h; omega
      rw [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      exact alg1CoreGe4_mid_row_of_lt_four (by dsimp [istar]; omega)
        (by dsimp [istar]; omega) hj₂
    · have hj₂_ge : 4 ≤ j₂.val := by omega
      rw [alg1CoreGe4_of_four_le hj₂_ge, Matrix.one_apply]
      have hiff : istar.val + 2 = j₂.val ↔ j₁ = j₂ := by
        rw [Fin.ext_iff]
        dsimp [istar]
        omega
      by_cases h : j₁ = j₂ <;> simp [hiff, h]

private lemma alg1CoreGe4_quadForm_eq_zero {N : ℕ} (hN : 4 ≤ N) {δ : Fin N → ℝ}
    {p₁ q₁ p₂ q₂ s : ℝ}
    (hmid : ∀ i : Fin N, 2 ≤ i.val → i.val + 2 < N → δ i = 0)
    (hsum4 :
      δ ⟨0, by omega⟩ + δ ⟨1, by omega⟩ + δ ⟨N - 2, by omega⟩ + δ ⟨N - 1, by omega⟩ = 0)
    (hq_col0 : δ ⟨0, by omega⟩ * p₁ ^ 2 + δ ⟨N - 2, by omega⟩ * q₁ ^ 2 = 0)
    (hq_col1 : δ ⟨1, by omega⟩ * p₂ ^ 2 + δ ⟨N - 1, by omega⟩ * q₂ ^ 2 = 0)
    (hq_alt1 :
      δ ⟨0, by omega⟩ * q₁ ^ 2 + δ ⟨N - 2, by omega⟩ * p₁ ^ 2 =
        δ ⟨0, by omega⟩ + δ ⟨N - 2, by omega⟩)
    (hq_alt2 :
      δ ⟨1, by omega⟩ * q₂ ^ 2 + δ ⟨N - 1, by omega⟩ * p₂ ^ 2 =
        δ ⟨1, by omega⟩ + δ ⟨N - 1, by omega⟩)
    (hs_sq : s ^ 2 = 1 / 2) (j : Fin N) :
    ∑ i : Fin N, δ i * (alg1CoreGe4 p₁ q₁ p₂ q₂ s i j) ^ 2 = 0 := by
  rw [sum_fin_eq_add_four hN (fun i ↦ δ i * (alg1CoreGe4 p₁ q₁ p₂ q₂ s i j) ^ 2)
    (fun i hlow hhigh ↦ by rw [hmid i hlow hhigh, zero_mul])]
  by_cases hj : j.val < 4
  · have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    obtain ⟨hN2_ne0, hN2_ne1, hN1_ne0, hN1_ne1, hN1_neN2⟩ := ge_four_index_ne hN
    rcases hj_cases with h | h | h | h <;>
      simp only [alg1CoreGe4, of_apply, h, hN2_ne0, hN2_ne1, hN1_ne0,
        hN1_ne1, hN1_neN2, hN1_neN2.symm, hN2_ne0.symm, hN2_ne1.symm, hN1_ne0.symm,
        hN1_ne1.symm, one_ne_zero, zero_ne_one, Nat.reduceEqDiff, ite_true,
        ite_false]
    · linear_combination hq_col0
    · linear_combination hq_col1
    · linear_combination (s ^ 2) * hq_alt1 + (s ^ 2) * hq_alt2 +
        (δ ⟨0, by omega⟩ + δ ⟨1, by omega⟩ + δ ⟨N - 2, by omega⟩ + δ ⟨N - 1, by omega⟩) * hs_sq +
        (1 / 2) * hsum4
    · linear_combination (s ^ 2) * hq_alt1 + (s ^ 2) * hq_alt2 +
        (δ ⟨0, by omega⟩ + δ ⟨1, by omega⟩ + δ ⟨N - 2, by omega⟩ + δ ⟨N - 1, by omega⟩) * hs_sq +
        (1 / 2) * hsum4
  · have hj_ge : 4 ≤ j.val := by omega
    have h0 : 0 + 2 ≠ j.val := by omega
    have h1 : 1 + 2 ≠ j.val := by omega
    have h2 : (N - 2) + 2 ≠ j.val := by omega
    have h3 : (N - 1) + 2 ≠ j.val := by omega
    simp [alg1CoreGe4_of_four_le hj_ge, h0, h1, h2, h3]

/-- Closed-form `N × N` orthogonal matrix `T` for `N ≥ 4` fully connected BD-RIS optimization.
Falls back to the identity matrix in the degenerate case
`δ 0 - δ (N - 2) = 0 ∨ δ 1 - δ (N - 1) = 0`. -/
noncomputable def alg1MatrixTGe4 {N : ℕ} (hN : 4 ≤ N) (δ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  if δ ⟨0, by omega⟩ - δ ⟨N - 2, by omega⟩ = 0 ∨
      δ ⟨1, by omega⟩ - δ ⟨N - 1, by omega⟩ = 0 then 1
  else
    let d₀ := δ ⟨0, by omega⟩
    let d₁ := δ ⟨1, by omega⟩
    let d₂ := δ ⟨N - 2, by omega⟩
    let d₃ := δ ⟨N - 1, by omega⟩
    alg1CoreGe4
      (Real.sqrt (-d₂ / (d₀ - d₂)))
      (Real.sqrt (d₀ / (d₀ - d₂)))
      (Real.sqrt (-d₃ / (d₁ - d₃)))
      (Real.sqrt (d₁ / (d₁ - d₃)))
      (Real.sqrt (1 / 2))

theorem alg1MatrixTGe4_def {N : ℕ} (hN : 4 ≤ N) (δ : Fin N → ℝ) :
    alg1MatrixTGe4 hN δ =
      if δ ⟨0, by omega⟩ - δ ⟨N - 2, by omega⟩ = 0 ∨
          δ ⟨1, by omega⟩ - δ ⟨N - 1, by omega⟩ = 0 then 1
      else
        let d₀ := δ ⟨0, by omega⟩
        let d₁ := δ ⟨1, by omega⟩
        let d₂ := δ ⟨N - 2, by omega⟩
        let d₃ := δ ⟨N - 1, by omega⟩
        alg1CoreGe4
          (Real.sqrt (-d₂ / (d₀ - d₂)))
          (Real.sqrt (d₀ / (d₀ - d₂)))
          (Real.sqrt (-d₃ / (d₁ - d₃)))
          (Real.sqrt (d₁ / (d₁ - d₃)))
          (Real.sqrt (1 / 2)) := by
  rfl

/-- For any `δ : Fin N → ℝ` (`4 ≤ N`) satisfying `IsZeroSumWeylAntitone N δ`, `alg1MatrixTGe4 hN δ`
belongs to `orthogonalGroup (Fin N) ℝ`. -/
theorem alg1MatrixTGe4_mem_orthogonalGroup {N : ℕ} (hN : 4 ≤ N) {δ : Fin N → ℝ}
    (hδ : IsZeroSumWeylAntitone N δ) :
    alg1MatrixTGe4 hN δ ∈ orthogonalGroup (Fin N) ℝ := by
  rw [isZeroSumWeylAntitone_iff] at hδ
  dsimp only [alg1MatrixTGe4]
  split_ifs with hdeg
  · exact OneMemClass.one_mem _
  · push Not at hdeg
    obtain ⟨hdeg₁, hdeg₂⟩ := hdeg
    have hd₀ : 0 ≤ δ ⟨0, by omega⟩ := hδ.2.2.2 ⟨0, by omega⟩ (by dsimp; omega)
    have hd₁ : 0 ≤ δ ⟨1, by omega⟩ := hδ.2.2.2 ⟨1, by omega⟩ (by dsimp; omega)
    have hd₂ : δ ⟨N - 2, by omega⟩ ≤ 0 := hδ.2.2.1 ⟨N - 2, by omega⟩ (by dsimp; omega)
    have hd₃ : δ ⟨N - 1, by omega⟩ ≤ 0 := hδ.2.2.1 ⟨N - 1, by omega⟩ (by dsimp; omega)
    have hpos₁ : 0 < δ ⟨0, by omega⟩ - δ ⟨N - 2, by omega⟩ :=
      lt_of_le_of_ne (by linarith) (Ne.symm hdeg₁)
    have hpos₂ : 0 < δ ⟨1, by omega⟩ - δ ⟨N - 1, by omega⟩ :=
      lt_of_le_of_ne (by linarith) (Ne.symm hdeg₂)
    apply alg1CoreGe4_mem_orthogonalGroup hN
    · rw [Real.mul_self_sqrt (div_nonneg (by linarith) hpos₁.le),
        Real.mul_self_sqrt (div_nonneg hd₀ hpos₁.le), ← add_div,
        show -δ ⟨N - 2, by omega⟩ + δ ⟨0, by omega⟩ =
          δ ⟨0, by omega⟩ - δ ⟨N - 2, by omega⟩ by ring,
        div_self hdeg₁]
    · rw [Real.mul_self_sqrt (div_nonneg (by linarith) hpos₂.le),
        Real.mul_self_sqrt (div_nonneg hd₁ hpos₂.le), ← add_div,
        show -δ ⟨N - 1, by omega⟩ + δ ⟨1, by omega⟩ =
          δ ⟨1, by omega⟩ - δ ⟨N - 1, by omega⟩ by ring,
        div_self hdeg₂]
    · exact Real.mul_self_sqrt (by norm_num)

/-- Every column of `alg1MatrixTGe4 hN δ` annihilates the diagonal quadratic form associated with
any `δ : Fin N → ℝ` (`4 ≤ N`) satisfying `IsZeroSumWeylAntitone N δ`. -/
theorem alg1MatrixTGe4_quadForm_eq_zero {N : ℕ} (hN : 4 ≤ N) {δ : Fin N → ℝ}
    (hδ : IsZeroSumWeylAntitone N δ) (j : Fin N) :
    ∑ i : Fin N, δ i * (alg1MatrixTGe4 hN δ i j) ^ 2 = 0 := by
  rw [isZeroSumWeylAntitone_iff] at hδ
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨N - 2, by omega⟩
  let i3 : Fin N := ⟨N - 1, by omega⟩
  have hd₀ : 0 ≤ δ i0 := hδ.2.2.2 i0 (by dsimp [i0]; omega)
  have hd₁ : 0 ≤ δ i1 := hδ.2.2.2 i1 (by dsimp [i1]; omega)
  have hd₂ : δ i2 ≤ 0 := hδ.2.2.1 i2 (by dsimp [i2]; omega)
  have hd₃ : δ i3 ≤ 0 := hδ.2.2.1 i3 (by dsimp [i3]; omega)
  have hmid : ∀ i : Fin N, 2 ≤ i.val → i.val + 2 < N → δ i = 0 :=
    fun i hlow hhigh ↦ le_antisymm (hδ.2.2.1 i hlow) (hδ.2.2.2 i hhigh)
  have hsum4 : δ i0 + δ i1 + δ i2 + δ i3 = 0 := by
    rw [← sum_fin_eq_add_four hN δ hmid, hδ.2.1]
  dsimp only [alg1MatrixTGe4]
  split_ifs with hdeg
  · rw [sum_fin_eq_add_four hN (fun i ↦ δ i * ((1 : Matrix (Fin N) (Fin N) ℝ) i j) ^ 2)
      (fun i hlow hhigh ↦ by rw [hmid i hlow hhigh, zero_mul])]
    have h01 : δ i1 ≤ δ i0 := hδ.1 (Fin.le_iff_val_le_val.mpr (by dsimp [i0, i1]; omega))
    have h23 : δ i3 ≤ δ i2 := hδ.1 (Fin.le_iff_val_le_val.mpr (by dsimp [i2, i3]; omega))
    rcases hdeg with hdeg₁ | hdeg₂
    · have h_i0 : δ i0 = 0 := by dsimp [i0, i2] at *; linarith
      have h_i2 : δ i2 = 0 := by dsimp [i0, i2] at *; linarith
      have h_i1 : δ i1 = 0 := by linarith
      have h_i3 : δ i3 = 0 := by linarith
      change δ i0 * ((1 : Matrix (Fin N) (Fin N) ℝ) i0 j) ^ 2 +
        δ i1 * ((1 : Matrix (Fin N) (Fin N) ℝ) i1 j) ^ 2 +
        δ i2 * ((1 : Matrix (Fin N) (Fin N) ℝ) i2 j) ^ 2 +
        δ i3 * ((1 : Matrix (Fin N) (Fin N) ℝ) i3 j) ^ 2 = 0
      simp [h_i0, h_i1, h_i2, h_i3]
    · have h_i1 : δ i1 = 0 := by dsimp [i1, i3] at *; linarith
      have h_i3 : δ i3 = 0 := by dsimp [i1, i3] at *; linarith
      have h_i2 : δ i2 = 0 := by linarith
      have h_i0 : δ i0 = 0 := by linarith
      change δ i0 * ((1 : Matrix (Fin N) (Fin N) ℝ) i0 j) ^ 2 +
        δ i1 * ((1 : Matrix (Fin N) (Fin N) ℝ) i1 j) ^ 2 +
        δ i2 * ((1 : Matrix (Fin N) (Fin N) ℝ) i2 j) ^ 2 +
        δ i3 * ((1 : Matrix (Fin N) (Fin N) ℝ) i3 j) ^ 2 = 0
      simp [h_i0, h_i1, h_i2, h_i3]
  · push Not at hdeg
    obtain ⟨hdeg₁, hdeg₂⟩ := hdeg
    change δ i0 - δ i2 ≠ 0 at hdeg₁
    change δ i1 - δ i3 ≠ 0 at hdeg₂
    have hpos₁ : 0 < δ i0 - δ i2 := lt_of_le_of_ne (by linarith) (Ne.symm hdeg₁)
    have hpos₂ : 0 < δ i1 - δ i3 := lt_of_le_of_ne (by linarith) (Ne.symm hdeg₂)
    have hp₁_sq : Real.sqrt (-δ i2 / (δ i0 - δ i2)) ^ 2 = -δ i2 / (δ i0 - δ i2) :=
      Real.sq_sqrt (div_nonneg (by linarith) hpos₁.le)
    have hq₁_sq : Real.sqrt (δ i0 / (δ i0 - δ i2)) ^ 2 = δ i0 / (δ i0 - δ i2) :=
      Real.sq_sqrt (div_nonneg hd₀ hpos₁.le)
    have hp₂_sq : Real.sqrt (-δ i3 / (δ i1 - δ i3)) ^ 2 = -δ i3 / (δ i1 - δ i3) :=
      Real.sq_sqrt (div_nonneg (by linarith) hpos₂.le)
    have hq₂_sq : Real.sqrt (δ i1 / (δ i1 - δ i3)) ^ 2 = δ i1 / (δ i1 - δ i3) :=
      Real.sq_sqrt (div_nonneg hd₁ hpos₂.le)
    apply alg1CoreGe4_quadForm_eq_zero hN hmid hsum4
    · change δ i0 * _ + δ i2 * _ = 0
      rw [hp₁_sq, hq₁_sq]; ring
    · change δ i1 * _ + δ i3 * _ = 0
      rw [hp₂_sq, hq₂_sq]; ring
    · change δ i0 * _ + δ i2 * _ = δ i0 + δ i2
      rw [hp₁_sq, hq₁_sq]
      have hfac : δ i0 * (δ i0 / (δ i0 - δ i2)) + δ i2 * (-δ i2 / (δ i0 - δ i2)) =
          (δ i0 + δ i2) * (δ i0 - δ i2) / (δ i0 - δ i2) := by ring
      rw [hfac, mul_div_cancel_right₀ _ hdeg₁]
    · change δ i1 * _ + δ i3 * _ = δ i1 + δ i3
      rw [hp₂_sq, hq₂_sq]
      have hfac : δ i1 * (δ i1 / (δ i1 - δ i3)) + δ i3 * (-δ i3 / (δ i1 - δ i3)) =
          (δ i1 + δ i3) * (δ i1 - δ i3) / (δ i1 - δ i3) := by ring
      rw [hfac, mul_div_cancel_right₀ _ hdeg₂]
    · exact Real.sq_sqrt (by norm_num)

/-- Nullspace-basis and `\label{eq:a1a2}` (`main.tex` L541–590) verification for `N_I ≥ 4`:
the vectors `b₁` and `b₂` are orthogonal to columns `0, 1` (`t₁, t₂`) of `alg1CoreGe4` and to each
other; columns `2, 3` (`t₃, t₄`) equal `s • b₁ ± s • b₂`; and any linear combination
`c = a₁ • b₁ + a₂ • b₂` satisfies the reduced `\eqref{eq:a1a2}` equations, vanishing at
`a₁ ^ 2 = a₂ ^ 2 = 1 / 2`. -/
theorem alg1_eqA1A2_solution {N : ℕ} (hN : 4 ≤ N) {δ : Fin N → ℝ}
    (hmid : ∀ i : Fin N, 2 ≤ i.val → i.val + 2 < N → δ i = 0)
    (hsum4 :
      δ ⟨0, by omega⟩ + δ ⟨1, by omega⟩ + δ ⟨N - 2, by omega⟩ + δ ⟨N - 1, by omega⟩ = 0)
    {p₁ q₁ p₂ q₂ s : ℝ} (hpq₁ : p₁ ^ 2 + q₁ ^ 2 = 1) (hpq₂ : p₂ ^ 2 + q₂ ^ 2 = 1)
    (hq_col0 : δ ⟨0, by omega⟩ * p₁ ^ 2 + δ ⟨N - 2, by omega⟩ * q₁ ^ 2 = 0)
    (hq_col1 : δ ⟨1, by omega⟩ * p₂ ^ 2 + δ ⟨N - 1, by omega⟩ * q₂ ^ 2 = 0)
    (a₁ a₂ : ℝ) :
    let T := alg1CoreGe4 (N := N) p₁ q₁ p₂ q₂ s
    let t₁ : Fin N → ℝ := fun i ↦ T i ⟨0, by omega⟩
    let t₂ : Fin N → ℝ := fun i ↦ T i ⟨1, by omega⟩
    let b₁ : Fin N → ℝ := fun i ↦ if i.val = 0 then q₁ else if i.val = N - 2 then -p₁ else 0
    let b₂ : Fin N → ℝ := fun i ↦ if i.val = 1 then q₂ else if i.val = N - 1 then -p₂ else 0
    let c : Fin N → ℝ := a₁ • b₁ + a₂ • b₂
    (b₁ ⬝ᵥ t₁ = 0 ∧ b₁ ⬝ᵥ t₂ = 0 ∧ b₂ ⬝ᵥ t₁ = 0 ∧ b₂ ⬝ᵥ t₂ = 0 ∧ b₁ ⬝ᵥ b₂ = 0) ∧
      ((fun i ↦ T i ⟨2, by omega⟩) = s • b₁ + s • b₂ ∧
        (fun i ↦ T i ⟨3, by omega⟩) = s • b₁ - s • b₂) ∧
      (∑ i : Fin N, δ i * (c i) ^ 2 =
          (δ ⟨0, by omega⟩ + δ ⟨N - 2, by omega⟩) * a₁ ^ 2 +
            (δ ⟨1, by omega⟩ + δ ⟨N - 1, by omega⟩) * a₂ ^ 2 ∧
        ∑ i : Fin N, (c i) ^ 2 = a₁ ^ 2 + a₂ ^ 2) ∧
      (a₁ ^ 2 = 1 / 2 → a₂ ^ 2 = 1 / 2 →
        ∑ i : Fin N, δ i * (c i) ^ 2 = 0 ∧ ∑ i : Fin N, (c i) ^ 2 = 1) := by
  intro T t₁ t₂ b₁ b₂ c
  obtain ⟨hN2_ne0, hN2_ne1, hN1_ne0, hN1_ne1, hN1_neN2⟩ := ge_four_index_ne hN
  have hb₁_0 : b₁ ⟨0, by omega⟩ = q₁ := by simp [b₁]
  have hb₁_1 : b₁ ⟨1, by omega⟩ = 0 := by simp [b₁, hN2_ne1.symm]
  have hb₁_2 : b₁ ⟨N - 2, by omega⟩ = -p₁ := by simp [b₁, hN2_ne0]
  have hb₁_3 : b₁ ⟨N - 1, by omega⟩ = 0 := by simp [b₁, hN1_ne0, hN1_neN2]
  have hb₂_0 : b₂ ⟨0, by omega⟩ = 0 := by simp [b₂, hN1_ne0.symm]
  have hb₂_1 : b₂ ⟨1, by omega⟩ = q₂ := by simp [b₂]
  have hb₂_2 : b₂ ⟨N - 2, by omega⟩ = 0 := by simp [b₂, hN2_ne1, hN1_neN2.symm]
  have hb₂_3 : b₂ ⟨N - 1, by omega⟩ = -p₂ := by simp [b₂, hN1_ne1]
  have ht₁_0 : t₁ ⟨0, by omega⟩ = p₁ := by simp [t₁, T, alg1CoreGe4]
  have ht₁_1 : t₁ ⟨1, by omega⟩ = 0 := by simp [t₁, T, alg1CoreGe4, hN2_ne1.symm]
  have ht₁_2 : t₁ ⟨N - 2, by omega⟩ = q₁ := by simp [t₁, T, alg1CoreGe4, hN2_ne0]
  have ht₁_3 : t₁ ⟨N - 1, by omega⟩ = 0 := by simp [t₁, T, alg1CoreGe4, hN1_ne0, hN1_neN2]
  have ht₂_0 : t₂ ⟨0, by omega⟩ = 0 := by simp [t₂, T, alg1CoreGe4, hN1_ne0.symm]
  have ht₂_1 : t₂ ⟨1, by omega⟩ = p₂ := by simp [t₂, T, alg1CoreGe4]
  have ht₂_2 : t₂ ⟨N - 2, by omega⟩ = 0 := by simp [t₂, T, alg1CoreGe4, hN2_ne1, hN1_neN2.symm]
  have ht₂_3 : t₂ ⟨N - 1, by omega⟩ = q₂ := by simp [t₂, T, alg1CoreGe4, hN1_ne1]
  have hb₁_mid : ∀ i : Fin N, 2 ≤ i.val → i.val + 2 < N → b₁ i = 0 := fun i hl hh ↦ by
    have h0 : i.val ≠ 0 := by omega
    have h2 : i.val ≠ N - 2 := by omega
    simp [b₁, h0, h2]
  have hb₂_mid : ∀ i : Fin N, 2 ≤ i.val → i.val + 2 < N → b₂ i = 0 := fun i hl hh ↦ by
    have h1 : i.val ≠ 1 := by omega
    have h3 : i.val ≠ N - 1 := by omega
    simp [b₂, h1, h3]
  have hcase : ∀ i : Fin N, i.val = 0 ∨ i.val = 1 ∨ i.val = N - 2 ∨ i.val = N - 1 ∨
      (i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ N - 2 ∧ i.val ≠ N - 1) := fun i ↦ by omega
  have hq_alt1 : δ ⟨0, by omega⟩ * q₁ ^ 2 + δ ⟨N - 2, by omega⟩ * p₁ ^ 2 =
      δ ⟨0, by omega⟩ + δ ⟨N - 2, by omega⟩ := by
    linear_combination δ ⟨0, by omega⟩ * hpq₁ + δ ⟨N - 2, by omega⟩ * hpq₁ - hq_col0
  have hq_alt2 : δ ⟨1, by omega⟩ * q₂ ^ 2 + δ ⟨N - 1, by omega⟩ * p₂ ^ 2 =
      δ ⟨1, by omega⟩ + δ ⟨N - 1, by omega⟩ := by
    linear_combination δ ⟨1, by omega⟩ * hpq₂ + δ ⟨N - 1, by omega⟩ * hpq₂ - hq_col1
  have hc0 : c ⟨0, by omega⟩ = a₁ * q₁ := by
    simp [c, hb₁_0, hb₂_0]
  have hc1 : c ⟨1, by omega⟩ = a₂ * q₂ := by
    simp [c, hb₁_1, hb₂_1]
  have hc2 : c ⟨N - 2, by omega⟩ = -(a₁ * p₁) := by
    simp [c, hb₁_2, hb₂_2]
  have hc3 : c ⟨N - 1, by omega⟩ = -(a₂ * p₂) := by
    simp [c, hb₁_3, hb₂_3]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun ha1 ha2 ↦ ⟨?_, ?_⟩⟩
  · rw [dotProduct, sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hb₁_mid i hl hh, zero_mul],
      hb₁_0, hb₁_1, hb₁_2, hb₁_3, ht₁_0, ht₁_1, ht₁_2, ht₁_3]
    ring
  · rw [dotProduct, sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hb₁_mid i hl hh, zero_mul],
      hb₁_0, hb₁_1, hb₁_2, hb₁_3, ht₂_0, ht₂_1, ht₂_2, ht₂_3]
    ring
  · rw [dotProduct, sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hb₂_mid i hl hh, zero_mul],
      hb₂_0, hb₂_1, hb₂_2, hb₂_3, ht₁_0, ht₁_1, ht₁_2, ht₁_3]
    ring
  · rw [dotProduct, sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hb₂_mid i hl hh, zero_mul],
      hb₂_0, hb₂_1, hb₂_2, hb₂_3, ht₂_0, ht₂_1, ht₂_2, ht₂_3]
    ring
  · rw [dotProduct, sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hb₁_mid i hl hh, zero_mul],
      hb₁_0, hb₁_1, hb₁_2, hb₁_3, hb₂_0, hb₂_1, hb₂_2, hb₂_3]
    ring
  · ext i
    rcases hcase i with hi | hi | hi | hi | ⟨h0, h1, h2, h3⟩
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN1_ne0.symm]
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN2_ne1.symm]
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN2_ne0, hN2_ne1, hN1_neN2.symm]
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN1_ne0, hN1_ne1, hN1_neN2]
    · simp [T, alg1CoreGe4, b₁, b₂, h0, h1, h2, h3]
  · ext i
    rcases hcase i with hi | hi | hi | hi | ⟨h0, h1, h2, h3⟩
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN1_ne0.symm]
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN2_ne1.symm]
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN2_ne0, hN2_ne1, hN1_neN2.symm]
    · simp [T, alg1CoreGe4, b₁, b₂, hi, hN1_ne0, hN1_ne1, hN1_neN2]
    · simp [T, alg1CoreGe4, b₁, b₂, h0, h1, h2, h3]
  · rw [sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hmid i hl hh, zero_mul],
      hc0, hc1, hc2, hc3]
    linear_combination a₁ ^ 2 * hq_alt1 + a₂ ^ 2 * hq_alt2
  · rw [sum_fin_eq_add_four hN _ fun i hl hh ↦ by
        simp [c, hb₁_mid i hl hh, hb₂_mid i hl hh],
      hc0, hc1, hc2, hc3]
    linear_combination a₁ ^ 2 * hpq₁ + a₂ ^ 2 * hpq₂
  · rw [sum_fin_eq_add_four hN _ fun i hl hh ↦ by rw [hmid i hl hh, zero_mul],
      hc0, hc1, hc2, hc3]
    linear_combination a₁ ^ 2 * hq_alt1 + a₂ ^ 2 * hq_alt2 + (1 / 2) * hsum4 +
      (δ ⟨0, by omega⟩ + δ ⟨N - 2, by omega⟩) * ha1 +
      (δ ⟨1, by omega⟩ + δ ⟨N - 1, by omega⟩) * ha2
  · rw [sum_fin_eq_add_four hN _ fun i hl hh ↦ by
        simp [c, hb₁_mid i hl hh, hb₂_mid i hl hh],
      hc0, hc1, hc2, hc3]
    linear_combination a₁ ^ 2 * hpq₁ + a₂ ^ 2 * hpq₂ + ha1 + ha2

/-- Closed-form `N × N` orthogonal matrix `T` in Algorithm 1 for any number of RIS elements `N`:
uses `alg1MatrixT2` for `N = 2`, `alg1MatrixT3` for `N = 3`, `alg1MatrixTGe4` for `4 ≤ N`, and the
identity matrix for `N ≤ 1`. -/
noncomputable def alg1MatrixT {N : ℕ} (δ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if h2 : N = 2 then
    alg1MatrixT2.submatrix (Fin.castOrderIso h2).toEquiv (Fin.castOrderIso h2).toEquiv
  else if h3 : N = 3 then
    (alg1MatrixT3 (δ ∘ (Fin.castOrderIso h3.symm).toEquiv)).submatrix
      (Fin.castOrderIso h3).toEquiv (Fin.castOrderIso h3).toEquiv
  else if h4 : 4 ≤ N then
    alg1MatrixTGe4 h4 δ
  else
    1

theorem alg1MatrixT_def {N : ℕ} (δ : Fin N → ℝ) :
    alg1MatrixT δ =
      if h2 : N = 2 then
        alg1MatrixT2.submatrix (Fin.castOrderIso h2).toEquiv (Fin.castOrderIso h2).toEquiv
      else if h3 : N = 3 then
        (alg1MatrixT3 (δ ∘ (Fin.castOrderIso h3.symm).toEquiv)).submatrix
          (Fin.castOrderIso h3).toEquiv (Fin.castOrderIso h3).toEquiv
      else if h4 : 4 ≤ N then
        alg1MatrixTGe4 h4 δ
      else
        1 := by
  rfl

/-- For any `δ : Fin N → ℝ` satisfying `IsZeroSumWeylAntitone N δ`, `alg1MatrixT δ` belongs to
`orthogonalGroup (Fin N) ℝ`. -/
theorem alg1MatrixT_mem_orthogonalGroup {N : ℕ} {δ : Fin N → ℝ} (hδ : IsZeroSumWeylAntitone N δ) :
    alg1MatrixT δ ∈ orthogonalGroup (Fin N) ℝ := by
  by_cases h2 : N = 2
  · subst h2
    simpa [alg1MatrixT] using alg1MatrixT2_mem_orthogonalGroup
  · by_cases h3 : N = 3
    · subst h3
      simpa [alg1MatrixT] using alg1MatrixT3_mem_orthogonalGroup hδ
    · by_cases h4 : 4 ≤ N
      · simp only [alg1MatrixT, h2, h3, h4, dite_false, dite_true]
        exact alg1MatrixTGe4_mem_orthogonalGroup h4 hδ
      · simp only [alg1MatrixT, h2, h3, h4, dite_false]
        exact OneMemClass.one_mem _

/-- Every column of `alg1MatrixT δ` annihilates the diagonal quadratic form associated with any
`δ : Fin N → ℝ` satisfying `IsZeroSumWeylAntitone N δ`. -/
theorem alg1MatrixT_quadForm_eq_zero {N : ℕ} {δ : Fin N → ℝ} (hδ : IsZeroSumWeylAntitone N δ)
    (j : Fin N) :
    ∑ i : Fin N, δ i * (alg1MatrixT δ i j) ^ 2 = 0 := by
  by_cases h2 : N = 2
  · subst h2
    simpa [alg1MatrixT] using alg1MatrixT2_quadForm_eq_zero hδ j
  · by_cases h3 : N = 3
    · subst h3
      simpa [alg1MatrixT] using alg1MatrixT3_quadForm_eq_zero hδ j
    · by_cases h4 : 4 ≤ N
      · simp only [alg1MatrixT, h2, h3, h4, dite_false, dite_true]
        exact alg1MatrixTGe4_quadForm_eq_zero h4 hδ j
      · have hle1 : N = 0 ∨ N = 1 := by omega
        rcases hle1 with rfl | rfl
        · exact Fin.elim0 j
        · rw [isZeroSumWeylAntitone_iff] at hδ
          have hd0 : δ 0 = 0 := by simpa using hδ.2.1
          fin_cases j
          simp [alg1MatrixT, hd0]

/-- Optimal orthogonal eigenvector rotation matrix `V = U T` in Algorithm 1, obtained by
right-multiplying `(isHermitian_risDiffMatrix hRI hIT).eigenvectorUnitary` by `alg1MatrixT`
reindexed on rows via `risEigenvaluesEquiv N`. -/
noncomputable def alg1OrthogonalV {N : ℕ} (hRI hIT : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ((isHermitian_risDiffMatrix hRI hIT).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    (alg1MatrixT (risEigenvalues hRI hIT)).submatrix (risEigenvaluesEquiv N) id

theorem alg1OrthogonalV_def {N : ℕ} (hRI hIT : Fin N → ℂ) :
    alg1OrthogonalV hRI hIT =
      ((isHermitian_risDiffMatrix hRI hIT).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        (alg1MatrixT (risEigenvalues hRI hIT)).submatrix (risEigenvaluesEquiv N) id := by
  rfl

private lemma submatrix_equiv_id_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} (hT : T ∈ orthogonalGroup n ℝ) (e : n ≃ n) :
    T.submatrix e id ∈ orthogonalGroup n ℝ := by
  apply mem_orthogonalGroup_of_transpose_mul_self
  have hTT : Tᵀ * T = 1 := hT.1
  ext j₁ j₂
  calc ((T.submatrix e id)ᵀ * T.submatrix e id) j₁ j₂
      = ∑ i : n, T (e i) j₁ * T (e i) j₂ := by
        simp [Matrix.mul_apply]
    _ = ∑ k : n, T k j₁ * T k j₂ := e.sum_comp (fun k ↦ T k j₁ * T k j₂)
    _ = (Tᵀ * T) j₁ j₂ := by simp [Matrix.mul_apply]
    _ = (1 : Matrix n n ℝ) j₁ j₂ := by rw [hTT]

/-- Whenever `hRI` and `hIT` have equal Euclidean norm, the eigenvector rotation matrix
`alg1OrthogonalV hRI hIT` belongs to `orthogonalGroup (Fin N) ℝ`. -/
theorem alg1OrthogonalV_mem_orthogonalGroup {N : ℕ} (hRI hIT : Fin N → ℂ)
    (h : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    alg1OrthogonalV hRI hIT ∈ orthogonalGroup (Fin N) ℝ := by
  rw [alg1OrthogonalV_def]
  exact Submonoid.mul_mem _
    (isHermitian_risDiffMatrix hRI hIT).eigenvectorUnitary.2
    (submatrix_equiv_id_mem_orthogonalGroup
      (alg1MatrixT_mem_orthogonalGroup (isZeroSumWeylAntitone_risEigenvalues h))
      (risEigenvaluesEquiv N))

/-- Every column of `alg1OrthogonalV hRI hIT` annihilates the quadratic form of
`risDiffMatrix hRI hIT` whenever `hRI` and `hIT` have equal Euclidean norm. -/
theorem alg1OrthogonalV_col_quadForm_eq_zero {N : ℕ} (hRI hIT : Fin N → ℂ)
    (h : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) (j : Fin N) :
    (fun i ↦ alg1OrthogonalV hRI hIT i j) ⬝ᵥ
      (risDiffMatrix hRI hIT *ᵥ fun i ↦ alg1OrthogonalV hRI hIT i j) = 0 := by
  let hA := isHermitian_risDiffMatrix hRI hIT
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary
  let T := alg1MatrixT (risEigenvalues hRI hIT)
  let t : Fin N → ℝ := fun i ↦ T (risEigenvaluesEquiv N i) j
  have hcol : (fun i ↦ alg1OrthogonalV hRI hIT i j) = U *ᵥ t := by
    ext i
    simp [alg1OrthogonalV_def, U, T, t, Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, dotProduct_mulVec_eigenvectorUnitary_mulVec hA t]
  simp only [eigenvalues_risDiffMatrix_eq_risEigenvalues, t]
  rw [(risEigenvaluesEquiv N).sum_comp (fun k ↦ risEigenvalues hRI hIT k * (T k j) ^ 2)]
  exact alg1MatrixT_quadForm_eq_zero (isZeroSumWeylAntitone_risEigenvalues h) j

/-- Rotating `hRI` on the right and `hIT` on the left by `alg1OrthogonalV hRI hIT` equalizes the
complex moduli of all corresponding entries whenever `hRI` and `hIT` have equal Euclidean norm. -/
theorem alg1OrthogonalV_norm_rotated_eq {N : ℕ} (hRI hIT : Fin N → ℂ)
    (h : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) (j : Fin N) :
    ‖rotatedChannelRI hRI (alg1OrthogonalV hRI hIT) j‖ =
      ‖rotatedChannelIT hIT (alg1OrthogonalV hRI hIT) j‖ := by
  rw [rotatedChannelRI_def, rotatedChannelIT_def]
  let v : Fin N → ℝ := fun i ↦ alg1OrthogonalV hRI hIT i j
  have hleft :
      (hRI ᵥ* (alg1OrthogonalV hRI hIT).map Complex.ofReal) j =
        hRI ⬝ᵥ (fun i ↦ (v i : ℂ)) := by
    simp [vecMul, dotProduct, v]
  have hright :
      (((alg1OrthogonalV hRI hIT).map Complex.ofReal)ᵀ *ᵥ hIT) j =
        (fun i ↦ (v i : ℂ)) ⬝ᵥ hIT := by
    simp [mulVec, dotProduct, v]
  rw [hleft, hright, norm_dotProduct_eq_iff_dotProduct_mulVec_risDiffMatrix_eq_zero]
  exact alg1OrthogonalV_col_quadForm_eq_zero hRI hIT h j

end Alg1MatrixT

section Alg1Scattering

private noncomputable def unitNormalizeChannel {n : Type*} [Fintype n] (v : n → ℂ) : n → ℂ :=
  ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹) • v

private lemma norm_toLp_unitNormalizeChannel {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 (unitNormalizeChannel v)‖ = 1 := by
  have hv_norm : ‖WithLp.toLp 2 v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h)
  have hsmul : WithLp.toLp 2 (unitNormalizeChannel v) =
      ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹) • WithLp.toLp 2 v := rfl
  rw [hsmul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv_norm]

/-- Closed-form direct-link-free optimal fully connected scattering matrix `barTheta` on `Fin N`
given by Algorithm 1. Computes `alg1OrthogonalV` on normalized channels `‖hRI‖₂⁻¹ • hRI` and
`‖hIT‖₂⁻¹ • hIT` and applies `orthogonalAlignedScattering` (returning `1` if either channel is
zero). -/
noncomputable def alg1ScatteringFin {N : ℕ} (hRI hIT : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  if hRI = 0 ∨ hIT = 0 then 1
  else
    orthogonalAlignedScattering hRI hIT
      (alg1OrthogonalV (unitNormalizeChannel hRI) (unitNormalizeChannel hIT))

theorem alg1ScatteringFin_def {N : ℕ} (hRI hIT : Fin N → ℂ) :
    alg1ScatteringFin hRI hIT =
      if hRI = 0 ∨ hIT = 0 then 1
      else
        orthogonalAlignedScattering hRI hIT
          (alg1OrthogonalV ((‖WithLp.toLp 2 hRI‖ : ℂ)⁻¹ • hRI)
            ((‖WithLp.toLp 2 hIT‖ : ℂ)⁻¹ • hIT)) := by
  rfl

/-- Closed-form direct-link-free optimal fully connected scattering matrix `barTheta` on an
arbitrary finite index type `n`, obtained by transporting `alg1ScatteringFin` along
`Fintype.equivFin n`. -/
noncomputable def alg1Scattering {n : Type*} [Fintype n] (hRI hIT : n → ℂ) :
    Matrix n n ℂ :=
  let e := Fintype.equivFin n
  (alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm)).submatrix e e

theorem alg1Scattering_def {n : Type*} [Fintype n] (hRI hIT : n → ℂ) :
    alg1Scattering hRI hIT =
      let e := Fintype.equivFin n
      (alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm)).submatrix e e := by
  rfl

/-- Closed-form global optimal fully connected scattering matrix
`Theta* = exp (I * arg hRT) • alg1Scattering hRI hIT` adjusting phase to align coherently with the
direct channel `hRT`. -/
noncomputable def fullyConnectedOptimalScattering {n : Type*} [Fintype n]
    (hRT : ℂ) (hRI hIT : n → ℂ) : Matrix n n ℂ :=
  Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) • alg1Scattering hRI hIT

theorem fullyConnectedOptimalScattering_def {n : Type*} [Fintype n]
    (hRT : ℂ) (hRI hIT : n → ℂ) :
    fullyConnectedOptimalScattering hRT hRI hIT =
      Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) • alg1Scattering hRI hIT := by
  rfl

private lemma isFullyConnectedScattering_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsFullyConnectedScattering (1 : Matrix n n ℂ) := by
  rw [isFullyConnectedScattering_iff]
  exact ⟨isSymm_one, OneMemClass.one_mem _⟩

/-- For arbitrary channels `hRI, hIT : Fin N → ℂ`, `alg1ScatteringFin hRI hIT` satisfies
`IsFullyConnectedScattering`. -/
theorem isFullyConnectedScattering_alg1ScatteringFin {N : ℕ} (hRI hIT : Fin N → ℂ) :
    IsFullyConnectedScattering (alg1ScatteringFin hRI hIT) := by
  rw [alg1ScatteringFin_def]
  split_ifs with h0
  · exact isFullyConnectedScattering_one
  · push Not at h0
    have hnorm :
        ‖WithLp.toLp 2 (unitNormalizeChannel hRI)‖ =
          ‖WithLp.toLp 2 (unitNormalizeChannel hIT)‖ := by
      rw [norm_toLp_unitNormalizeChannel h0.1, norm_toLp_unitNormalizeChannel h0.2]
    exact isFullyConnectedScattering_orthogonalAlignedScattering hRI hIT
      (alg1OrthogonalV_mem_orthogonalGroup _ _ hnorm)

private lemma isFullyConnectedScattering_submatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Θ : Matrix m m ℂ} (hΘ : IsFullyConnectedScattering Θ)
    (e : n ≃ m) : IsFullyConnectedScattering (Θ.submatrix e e) := by
  rw [isFullyConnectedScattering_iff] at hΘ ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    exact hΘ.1.apply (e i) (e j)
  · rw [mem_unitaryGroup_iff']
    change (Θ.submatrix e e)ᴴ * Θ.submatrix e e = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
    have hunit : Θᴴ * Θ = 1 := mem_unitaryGroup_iff'.mp hΘ.2
    rw [hunit]
    ext i j
    simp [Matrix.one_apply]

/-- For arbitrary channels `hRI, hIT : n → ℂ` on any finite index type `n`,
`alg1Scattering hRI hIT` satisfies `IsFullyConnectedScattering`. -/
theorem isFullyConnectedScattering_alg1Scattering {n : Type*} [Fintype n] [DecidableEq n]
    (hRI hIT : n → ℂ) :
    IsFullyConnectedScattering (alg1Scattering hRI hIT) := by
  rw [alg1Scattering_def]
  exact isFullyConnectedScattering_submatrix
    (isFullyConnectedScattering_alg1ScatteringFin _ _) (Fintype.equivFin n)

/-- For arbitrary channels `hRT : ℂ` and `hRI, hIT : n → ℂ`,
`fullyConnectedOptimalScattering hRT hRI hIT` satisfies `IsFullyConnectedScattering`. -/
theorem isFullyConnectedScattering_fullyConnectedOptimalScattering {n : Type*} [Fintype n]
    [DecidableEq n] (hRT : ℂ) (hRI hIT : n → ℂ) :
    IsFullyConnectedScattering (fullyConnectedOptimalScattering hRT hRI hIT) := by
  rw [fullyConnectedOptimalScattering_def]
  exact (isFullyConnectedScattering_alg1Scattering hRI hIT).smul_exp_I (Complex.arg hRT)

private lemma rotatedChannelRI_smul {n : Type*} [Fintype n] (c : ℂ) (hRI : n → ℂ)
    (V : Matrix n n ℝ) :
    rotatedChannelRI (c • hRI) V = c • rotatedChannelRI hRI V := by
  ext j
  simp [rotatedChannelRI_def, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private lemma rotatedChannelIT_smul {n : Type*} [Fintype n] (c : ℂ) (hIT : n → ℂ)
    (V : Matrix n n ℝ) :
    rotatedChannelIT (c • hIT) V = c • rotatedChannelIT hIT V := by
  ext j
  simp [rotatedChannelIT_def, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- For arbitrary channels `hRI, hIT : Fin N → ℂ`, `alg1ScatteringFin hRI hIT` produces a real
nonnegative reflected channel response equal to `‖hRI‖₂ * ‖hIT‖₂`. -/
@[simp, grind =]
theorem dotProduct_alg1ScatteringFin_mulVec {N : ℕ} (hRI hIT : Fin N → ℂ) :
    hRI ⬝ᵥ (alg1ScatteringFin hRI hIT *ᵥ hIT) =
      ((‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ : ℝ) : ℂ) := by
  rw [alg1ScatteringFin_def]
  split_ifs with h0
  · rcases h0 with rfl | rfl
    · simp
    · simp
  · push Not at h0
    set hRIhat : Fin N → ℂ := unitNormalizeChannel hRI
    set hIThat : Fin N → ℂ := unitNormalizeChannel hIT
    set V : Matrix (Fin N) (Fin N) ℝ := alg1OrthogonalV hRIhat hIThat
    have hRI_pos : 0 < ‖WithLp.toLp 2 hRI‖ :=
      norm_pos_iff.mpr fun h ↦ h0.1 (congrArg WithLp.ofLp h)
    have hIT_pos : 0 < ‖WithLp.toLp 2 hIT‖ :=
      norm_pos_iff.mpr fun h ↦ h0.2 (congrArg WithLp.ofLp h)
    have hnorm : ‖WithLp.toLp 2 hRIhat‖ = ‖WithLp.toLp 2 hIThat‖ := by
      rw [norm_toLp_unitNormalizeChannel h0.1, norm_toLp_unitNormalizeChannel h0.2]
    have hV : V ∈ orthogonalGroup (Fin N) ℝ := alg1OrthogonalV_mem_orthogonalGroup _ _ hnorm
    have heq_hat : ∀ j, ‖rotatedChannelRI hRIhat V j‖ = ‖rotatedChannelIT hIThat V j‖ :=
      fun j ↦ alg1OrthogonalV_norm_rotated_eq hRIhat hIThat hnorm j
    change hRI ⬝ᵥ (orthogonalAlignedScattering hRI hIT V *ᵥ hIT) = _
    rw [dotProduct_orthogonalAlignedScattering_mulVec]
    have hterm :
        ∀ j : Fin N,
          ‖rotatedChannelRI hRI V j * rotatedChannelIT hIT V j‖ =
            ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ *
              ‖rotatedChannelRI hRIhat V j‖ ^ 2 := by
      intro j
      have hRI_eq : hRI = (‖WithLp.toLp 2 hRI‖ : ℂ) • hRIhat := by
        ext i; simp [hRIhat, unitNormalizeChannel, hRI_pos.ne']
      have hIT_eq : hIT = (‖WithLp.toLp 2 hIT‖ : ℂ) • hIThat := by
        ext i; simp [hIThat, unitNormalizeChannel, hIT_pos.ne']
      nth_rw 1 [hRI_eq, hIT_eq]
      rw [rotatedChannelRI_smul, rotatedChannelIT_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hRI_pos.le,
        Real.norm_of_nonneg hIT_pos.le, ← heq_hat j, sq]
      ring
    congr 1
    calc
      ∑ j : Fin N, ‖rotatedChannelRI hRI V j * rotatedChannelIT hIT V j‖
        = ∑ j : Fin N, ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ *
            ‖rotatedChannelRI hRIhat V j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ *
            ∑ j : Fin N, ‖rotatedChannelRI hRIhat V j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ *
            ‖WithLp.toLp 2 (rotatedChannelRI hRIhat V)‖ ^ 2 := by
          congr 1
          exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ ℂ)
            (WithLp.toLp 2 (rotatedChannelRI hRIhat V))).symm
      _ = ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ := by
          rw [norm_toLp_rotatedChannelRI hRIhat hV, norm_toLp_unitNormalizeChannel h0.1,
            one_pow, mul_one]

/-- On any finite index type `n`, `alg1Scattering hRI hIT` achieves the real nonnegative
reflected channel response `‖hRI‖₂ * ‖hIT‖₂`. -/
@[simp, grind =]
theorem dotProduct_alg1Scattering_mulVec {n : Type*} [Fintype n]
    (hRI hIT : n → ℂ) :
    hRI ⬝ᵥ (alg1Scattering hRI hIT *ᵥ hIT) =
      ((‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ : ℝ) : ℂ) := by
  let e := Fintype.equivFin n
  have hdot :
      hRI ⬝ᵥ (alg1Scattering hRI hIT *ᵥ hIT) =
        (hRI ∘ e.symm) ⬝ᵥ (alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm) *ᵥ (hIT ∘ e.symm)) := by
    rw [alg1Scattering_def]
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
    calc
      ∑ i : n, hRI i * ∑ j : n, alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm) (e i) (e j) *
            hIT j
        = ∑ i : n, hRI (e.symm (e i)) *
            ∑ j : n, alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm) (e i) (e j) *
              hIT (e.symm (e j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [e.symm_apply_apply]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [e.symm_apply_apply]
      _ = ∑ k : Fin (Fintype.card n), hRI (e.symm k) *
            ∑ l : Fin (Fintype.card n),
              alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm) k l * hIT (e.symm l) := by
          rw [e.sum_comp fun k ↦ hRI (e.symm k) *
            ∑ j : n, alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm) k (e j) *
              hIT (e.symm (e j))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          exact e.sum_comp fun l ↦
            alg1ScatteringFin (hRI ∘ e.symm) (hIT ∘ e.symm) k l * hIT (e.symm l)
  have hnorm_eq : ∀ v : n → ℂ, ‖WithLp.toLp 2 (v ∘ e.symm)‖ = ‖WithLp.toLp 2 v‖ := by
    intro v
    have hsq : ‖WithLp.toLp 2 (v ∘ e.symm)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simpa using e.symm.sum_comp fun k ↦ ‖v k‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hdot, dotProduct_alg1ScatteringFin_mulVec, hnorm_eq hRI, hnorm_eq hIT]

/-- For arbitrary channels `hRI, hIT : n → ℂ`, `alg1Scattering hRI hIT` achieves the unitary
normalized received power upper bound `‖hRI‖₂ ^ 2 * ‖hIT‖₂ ^ 2`. -/
@[simp, grind =]
theorem normalizedReceivedPower_alg1Scattering {n : Type*} [Fintype n]
    (hRI hIT : n → ℂ) :
    normalizedReceivedPower hRI hIT (alg1Scattering hRI hIT) =
      ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2 := by
  rw [normalizedReceivedPower_def, dotProduct_alg1Scattering_mulVec, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow]

/-- For any fully-connected scattering matrix `Θ` and nonnegative transmit power `0 ≤ PT`, the
SISO received signal power is bounded above by `PT * (‖hRT‖ + ‖hRI‖₂ * ‖hIT‖₂) ^ 2`. -/
theorem sisoReceivedPower_le_fullyConnectedBound {n : Type*} [Fintype n] [DecidableEq n]
    {PT : ℝ} (hPT : 0 ≤ PT) (hRT : ℂ) (hRI hIT : n → ℂ) {Θ : Matrix n n ℂ}
    (hΘ : IsFullyConnectedScattering Θ) :
    sisoReceivedPower PT hRT hRI hIT Θ ≤
      PT * (‖hRT‖ + ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖) ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def]
  rw [isFullyConnectedScattering_iff] at hΘ
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hPT
  exact (norm_add_le hRT _).trans
    (add_le_add_right (norm_dotProduct_mulVec_le_of_mem_unitaryGroup hRI hIT hΘ.2) _)

/-- The closed-form scattering matrix `fullyConnectedOptimalScattering hRT hRI hIT` achieves the
global fully-connected SISO received power upper bound
`PT * (‖hRT‖ + ‖hRI‖₂ * ‖hIT‖₂) ^ 2` for arbitrary channel realizations. -/
@[simp, grind =]
theorem sisoReceivedPower_fullyConnectedOptimalScattering {n : Type*} [Fintype n]
    (PT : ℝ) (hRT : ℂ) (hRI hIT : n → ℂ) :
    sisoReceivedPower PT hRT hRI hIT (fullyConnectedOptimalScattering hRT hRI hIT) =
      PT * (‖hRT‖ + ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖) ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def, fullyConnectedOptimalScattering_def, smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_alg1Scattering_mulVec]
  have hRT_polar : hRT = Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) * (‖hRT‖ : ℂ) := by
    calc
      hRT = (‖hRT‖ : ℂ) * Complex.exp ((Complex.arg hRT : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I hRT).symm
      _ = Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) * (‖hRT‖ : ℂ) := by
        rw [mul_comm, mul_comm Complex.I]
  have hchan :
      hRT + Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) *
          ((‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ : ℝ) : ℂ) =
        Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) *
          ((‖hRT‖ + ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ : ℝ) : ℂ) := by
    nth_rw 1 [hRT_polar]; rw [Complex.ofReal_add, mul_add]
  rw [hchan, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Alg1Scattering

end Papers.arxiv_2211_06117
