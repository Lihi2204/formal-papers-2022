module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajendra Bhatia, Rajesh Sharma, "Extensions
   of the Schur majorisation inequalities", arXiv:2204.11299v1, https://arxiv.org/abs/2204.11299.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11299.Defs

/-!
# Extreme Eigenvalue Strengthenings of Schur Inequalities

For finite Hermitian matrices over `[RCLike 𝕜]` (`ℝ` and `ℂ`), this module formalizes the
Bhatia–Sharma strengthenings of extreme eigenvalue bounds (`arXiv:2204.11299v1`), proved under
standard Lean axioms:

- **Functional bounds**: `sq_sub_re_apply_sq_nonneg`, `(2.4)` (`minEigenvalue_le_re_apply_sub_div`,
  `re_apply_add_div_le_maxEigenvalue`), and `(2.6)`
  (`minEigenvalue_le_re_apply_sub_div_sup'_offDiagRowSum`,
  `re_apply_add_div_inf'_offDiagRowSum_le_maxEigenvalue`).
- **Scalar-matrix rigidity & coordinate bounds**: `eq_smul_one_of_maxEigenvalue_eq_diag_zero`,
  `eq_smul_one_of_diag_last_eq_minEigenvalue`, `offDiagRowSum_le_sup'_sub_diag`,
  `offDiagSqSum_eq_zero_of_sup'_sub_diag_eq_zero`, `offDiagRowSum_le_diag_sub_inf'`,
  `offDiagSqSum_eq_zero_of_diag_sub_inf'_eq_zero`, `minEigenvalue_le_diag_sub_offDiagSqSum_div`,
  and `diag_add_offDiagSqSum_div_le_maxEigenvalue`.
- **Theorem 1 & `(2.8)`**: `sup'_diag_add_offDiagRowSum_sub_diag_zero_pos`,
  `diag_last_sub_inf'_diag_sub_offDiagRowSum_pos`, `schur_minEigenvalue_le`,
  `schur_le_maxEigenvalue`, `schur_extreme_eigenvalues`,
  `sum_eigenvaluesInc_init_le_sum_diag_sub_div`, and
  `sum_eigenvaluesInc_init_le_sum_diag_sub_div_of_nondiag`.

## Source correspondence

`main.tex`:  (`(2.4)`),  (`(2.6)`),
line 139 (scalar-matrix rigidity),  / – (Theorem 1,
`(1.7)`–`(1.8)`), and  (`(2.8)`).
-/

public section

namespace Papers.arxiv_2204_11299

open Matrix PositiveLinearMap
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Positive Unital Linear Functional Eigenvalue Bounds -/

section FunctionalEigenvalueBounds

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Variance of any positive unital `ℝ`-linear functional `φ` on a Hermitian matrix `A` is
nonnegative: `(re (φ A)) ^ 2 ≤ re (φ (A ^ 2))`. -/
theorem sq_sub_re_apply_sq_nonneg (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2 := by
  set r : ℝ := RCLike.re (φ A)
  set B : Matrix n n 𝕜 := A - r • (1 : Matrix n n 𝕜)
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, hA.eq, conjTranspose_one]
  have hBsq_nonneg : (0 : Matrix n n 𝕜) ≤ B ^ 2 := by
    rw [pow_two]
    conv_rhs => rw [show B * B = Bᴴ * B by rw [hB.eq]]
    exact (posSemidef_conjTranspose_mul_self B).nonneg
  have hφ_re : 0 ≤ RCLike.re (φ (B ^ 2)) := by
    simpa only [map_zero] using (RCLike.le_iff_re_im.mp (φ.map_nonneg hBsq_nonneg)).1
  have hBsq_eq : B ^ 2 = A ^ 2 - r • A - r • A + (r * r) • (1 : Matrix n n 𝕜) := by
    calc B ^ 2 = (A - r • (1 : Matrix n n 𝕜)) * (A - r • (1 : Matrix n n 𝕜)) := pow_two B
      _ = A * A - r • A - r • A + (r * r) • (1 : Matrix n n 𝕜) := by
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul]
          abel
      _ = A ^ 2 - r • A - r • A + (r * r) • (1 : Matrix n n 𝕜) := by rw [pow_two A]
  have hre_smul : ∀ (c : ℝ) (z : 𝕜), RCLike.re (c • z) = c * RCLike.re z := fun c z ↦ by
    simp [RCLike.real_smul_eq_coe_mul]
  rw [hBsq_eq, map_add, map_sub, map_sub, map_smul, map_smul, h1, map_add, map_sub, map_sub,
    hre_smul, hre_smul, RCLike.one_re] at hφ_re
  dsimp only [r] at hφ_re
  linarith

variable [Nonempty n]

/-- Bhatia–Davis lower bound on `λ_min(A)` for a positive unital `ℝ`-linear functional `φ` with
`λ_max(A) ≠ re (φ A)`. -/
theorem minEigenvalue_le_re_apply_sub_div (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hne : hA.maxEigenvalue ≠ RCLike.re (φ A)) :
    hA.minEigenvalue ≤
      RCLike.re (φ A) -
        (RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2) /
          (hA.maxEigenvalue - RCLike.re (φ A)) := by
  have hmem := re_apply_mem_Icc_state φ h1 hA.minEigenvalue hA.maxEigenvalue
    hA.minEigenvalue_smul_one_le hA.le_maxEigenvalue_smul_one
  have hpos : 0 < hA.maxEigenvalue - RCLike.re (φ A) :=
    lt_of_le_of_ne (sub_nonneg.mpr hmem.2) (sub_ne_zero.mpr hne).symm
  have hdiv : (RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2) /
      (hA.maxEigenvalue - RCLike.re (φ A)) ≤ RCLike.re (φ A) - hA.minEigenvalue :=
    (div_le_iff₀ hpos).mpr (by linarith [bhatiaDavis_scalar_ineq φ h1 hA])
  linarith

/-- Dual Bhatia–Davis upper bound on `λ_max(A)` for a positive unital `ℝ`-linear functional `φ` with
`re (φ A) ≠ λ_min(A)`. -/
theorem re_apply_add_div_le_maxEigenvalue (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hne : RCLike.re (φ A) ≠ hA.minEigenvalue) :
    RCLike.re (φ A) +
        (RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2) /
          (RCLike.re (φ A) - hA.minEigenvalue) ≤
      hA.maxEigenvalue := by
  have hmem := re_apply_mem_Icc_state φ h1 hA.minEigenvalue hA.maxEigenvalue
    hA.minEigenvalue_smul_one_le hA.le_maxEigenvalue_smul_one
  have hpos : 0 < RCLike.re (φ A) - hA.minEigenvalue :=
    lt_of_le_of_ne (sub_nonneg.mpr hmem.1) (sub_ne_zero.mpr hne).symm
  have hdiv : (RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2) /
      (RCLike.re (φ A) - hA.minEigenvalue) ≤ hA.maxEigenvalue - RCLike.re (φ A) :=
    (div_le_iff₀ hpos).mpr (by linarith [bhatiaDavis_scalar_ineq φ h1 hA])
  linarith

/-- Gershgorin-substituted lower-eigenvalue bound via a positive unital `ℝ`-linear functional `φ`
when `λ_max(A) ≠ re (φ A)`. -/
theorem minEigenvalue_le_re_apply_sub_div_sup'_offDiagRowSum
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1) {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hne : hA.maxEigenvalue ≠ RCLike.re (φ A)) :
    hA.minEigenvalue ≤
      RCLike.re (φ A) -
        (RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2) /
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) -
            RCLike.re (φ A)) := by
  have hmem := re_apply_mem_Icc_state φ h1 hA.minEigenvalue hA.maxEigenvalue
    hA.minEigenvalue_smul_one_le hA.le_maxEigenvalue_smul_one
  have hpos : 0 < hA.maxEigenvalue - RCLike.re (φ A) :=
    lt_of_le_of_ne (sub_nonneg.mpr hmem.2) (sub_ne_zero.mpr hne).symm
  have hdiv := div_le_div_of_nonneg_left (sq_sub_re_apply_sq_nonneg φ h1 hA) hpos
    (sub_le_sub_right (gershgorin_maxEigenvalue_le hA) (RCLike.re (φ A)))
  linarith [minEigenvalue_le_re_apply_sub_div φ h1 hA hne]

/-- Gershgorin-substituted upper-eigenvalue bound via a positive unital `ℝ`-linear functional `φ`
when `re (φ A) ≠ λ_min(A)`. -/
theorem re_apply_add_div_inf'_offDiagRowSum_le_maxEigenvalue
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1) {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hne : RCLike.re (φ A) ≠ hA.minEigenvalue) :
    RCLike.re (φ A) +
        (RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2) /
          (RCLike.re (φ A) -
            Finset.univ.inf' Finset.univ_nonempty
              (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)) ≤
      hA.maxEigenvalue := by
  have hmem := re_apply_mem_Icc_state φ h1 hA.minEigenvalue hA.maxEigenvalue
    hA.minEigenvalue_smul_one_le hA.le_maxEigenvalue_smul_one
  have hpos : 0 < RCLike.re (φ A) - hA.minEigenvalue :=
    lt_of_le_of_ne (sub_nonneg.mpr hmem.1) (sub_ne_zero.mpr hne).symm
  have hdiv := div_le_div_of_nonneg_left (sq_sub_re_apply_sq_nonneg φ h1 hA) hpos
    (sub_le_sub_left (gershgorin_le_minEigenvalue hA) (RCLike.re (φ A)))
  linarith [re_apply_add_div_le_maxEigenvalue φ h1 hA hne]

end FunctionalEigenvalueBounds

/-! ### Scalar-Matrix Rigidity and Coordinate Bounds -/

section CoordinateAndRigidity

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma diagFunctional_sq_sub_sq_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (j : m) :
    RCLike.re (((diagFunctional (𝕜 := 𝕜) j).restrictScalarsReal) (A ^ 2)) -
      (RCLike.re (((diagFunctional (𝕜 := 𝕜) j).restrictScalarsReal) A)) ^ 2 =
      A.offDiagSqSum j := by
  simpa only [restrictScalarsReal_apply] using diagFunctional_sq_sub_sq hA j

private lemma offDiagSqSum_eq_zero_of_offDiagRowSum_le_zero {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (j : m) (h0 : A.offDiagRowSum j ≤ 0) : A.offDiagSqSum j = 0 := by
  have hr : A.offDiagRowSum j = 0 :=
    le_antisymm h0 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [offDiagSqSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hle : ‖A j k‖ ≤ A.offDiagRowSum j :=
    Finset.single_le_sum (fun l _ ↦ norm_nonneg (A j l)) hk
  have hnorm : ‖A j k‖ = 0 := le_antisymm (hr ▸ hle) (norm_nonneg _)
  rw [hnorm, zero_pow two_ne_zero]

private lemma eq_smul_one_of_diag_eq_of_bd_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (hdiag : ∀ i : Fin n, RCLike.re (A i i) = c)
    (hzero : (hA.maxEigenvalue - c) * (c - hA.minEigenvalue) = 0) :
    A = c • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  have hoff : ∀ i : Fin n, A.offDiagSqSum i = 0 := fun i ↦ by
    set φ : Matrix (Fin n) (Fin n) 𝕜 →ₚ[ℝ] 𝕜 := (diagFunctional (𝕜 := 𝕜) i).restrictScalarsReal
    have hbd := bhatiaDavis_scalar_ineq φ (diagFunctional_one i) hA
    have happly : RCLike.re (φ A) = c := hdiag i
    rw [diagFunctional_sq_sub_sq_eq hA i, happly, hzero] at hbd
    exact le_antisymm hbd (A.offDiagSqSum_nonneg i)
  ext i j
  by_cases hij : i = j
  · subst hij
    have hre : A i i = (RCLike.re (A i i) : 𝕜) := (RCLike.conj_eq_iff_re.mp (hA.apply i i)).symm
    rw [hre, hdiag i, Matrix.smul_apply, Matrix.one_apply_eq, RCLike.real_smul_eq_coe_mul, mul_one]
  · have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    have hsq_le : ‖A i j‖ ^ 2 ≤ A.offDiagSqSum i :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖A i k‖)) hmem
    have hij0 : A i j = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hoff i ▸ hsq_le) (sq_nonneg _)))
    rw [hij0, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- Scalar-matrix rigidity when diagonal entries are monotone and `λ_max(A) = re (A 0 0)`: `A` is
a real scalar multiple of the identity matrix. -/
theorem eq_smul_one_of_maxEigenvalue_eq_diag_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hmax : hA.maxEigenvalue = RCLike.re (A 0 0)) :
    A = RCLike.re (A 0 0) • (1 : Matrix (Fin n) (Fin n) 𝕜) :=
  eq_smul_one_of_diag_eq_of_bd_zero hA (RCLike.re (A 0 0))
    (fun i ↦ le_antisymm (hmax ▸ hA.re_diag_le_maxEigenvalue i) (hmono (Fin.zero_le i)))
    (by rw [hmax, sub_self, zero_mul])

/-- Dual scalar-matrix rigidity when diagonal entries are monotone and
`re (A (n - 1) (n - 1)) = λ_min(A)`: `A` is a real scalar multiple of the identity matrix. -/
theorem eq_smul_one_of_diag_last_eq_minEigenvalue {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hmin : RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) = hA.minEigenvalue) :
    A = RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  set lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  exact eq_smul_one_of_diag_eq_of_bd_zero hA (RCLike.re (A lastIdx lastIdx))
    (fun i ↦ le_antisymm
      (hmono (Fin.le_def.mpr (by dsimp [lastIdx]; have := i.2; omega)))
      (hmin ▸ hA.minEigenvalue_le_re_diag i))
    (by rw [hmin, sub_self, mul_zero])

section GeneralCoord

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- Each off-diagonal `ℓ¹` row sum is bounded by `max_i (re (A i i) + r_i(A)) - re (A j j)`. -/
theorem offDiagRowSum_le_sup'_sub_diag (A : Matrix m m 𝕜) (j : m) :
    A.offDiagRowSum j ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) -
        RCLike.re (A j j) := by
  linarith [Finset.le_sup' (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) (Finset.mem_univ j)]

/-- If the upper Gershgorin denominator vanishes at `j`, then row `j` has zero off-diagonal `ℓ²`
sum. -/
theorem offDiagSqSum_eq_zero_of_sup'_sub_diag_eq_zero (A : Matrix m m 𝕜) {j : m}
    (h0 : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) -
      RCLike.re (A j j) = 0) : A.offDiagSqSum j = 0 :=
  offDiagSqSum_eq_zero_of_offDiagRowSum_le_zero j (by linarith [offDiagRowSum_le_sup'_sub_diag A j])

/-- Each off-diagonal `ℓ¹` row sum is bounded by `re (A j j) - min_i (re (A i i) - r_i(A))`. -/
theorem offDiagRowSum_le_diag_sub_inf' (A : Matrix m m 𝕜) (j : m) :
    A.offDiagRowSum j ≤
      RCLike.re (A j j) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i) := by
  linarith [Finset.inf'_le (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i) (Finset.mem_univ j)]

/-- If the lower Gershgorin denominator vanishes at `j`, then row `j` has zero off-diagonal `ℓ²`
sum. -/
theorem offDiagSqSum_eq_zero_of_diag_sub_inf'_eq_zero (A : Matrix m m 𝕜) {j : m}
    (h0 : RCLike.re (A j j) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i) = 0) :
    A.offDiagSqSum j = 0 :=
  offDiagSqSum_eq_zero_of_offDiagRowSum_le_zero j (by linarith [offDiagRowSum_le_diag_sub_inf' A j])

/-- Unguarded coordinate lower-eigenvalue bound for an arbitrary index `j`. -/
theorem minEigenvalue_le_diag_sub_offDiagSqSum_div {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (j : m) :
    hA.minEigenvalue ≤
      RCLike.re (A j j) -
        A.offDiagSqSum j /
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) -
            RCLike.re (A j j)) := by
  set φ : Matrix m m 𝕜 →ₚ[ℝ] 𝕜 := (diagFunctional (𝕜 := 𝕜) j).restrictScalarsReal
  have happly : RCLike.re (φ A) = RCLike.re (A j j) := rfl
  by_cases hne : hA.maxEigenvalue = RCLike.re (φ A)
  · have hbd := bhatiaDavis_scalar_ineq φ (diagFunctional_one j) hA
    rw [diagFunctional_sq_sub_sq_eq hA j, hne, sub_self, zero_mul] at hbd
    rw [le_antisymm hbd (A.offDiagSqSum_nonneg j), zero_div, sub_zero]
    exact hA.minEigenvalue_le_re_diag j
  · rw [← diagFunctional_sq_sub_sq_eq hA j, ← happly]
    exact minEigenvalue_le_re_apply_sub_div_sup'_offDiagRowSum φ (diagFunctional_one j) hA hne

/-- Unguarded coordinate upper-eigenvalue bound for an arbitrary index `j`. -/
theorem diag_add_offDiagSqSum_div_le_maxEigenvalue {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (j : m) :
    RCLike.re (A j j) +
        A.offDiagSqSum j /
          (RCLike.re (A j j) -
            Finset.univ.inf' Finset.univ_nonempty
              (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)) ≤
      hA.maxEigenvalue := by
  set φ : Matrix m m 𝕜 →ₚ[ℝ] 𝕜 := (diagFunctional (𝕜 := 𝕜) j).restrictScalarsReal
  have happly : RCLike.re (φ A) = RCLike.re (A j j) := rfl
  by_cases hne : RCLike.re (φ A) = hA.minEigenvalue
  · have hbd := bhatiaDavis_scalar_ineq φ (diagFunctional_one j) hA
    rw [diagFunctional_sq_sub_sq_eq hA j, hne, sub_self, mul_zero] at hbd
    rw [le_antisymm hbd (A.offDiagSqSum_nonneg j), zero_div, add_zero]
    exact hA.re_diag_le_maxEigenvalue j
  · rw [← diagFunctional_sq_sub_sq_eq hA j, ← happly]
    exact re_apply_add_div_inf'_offDiagRowSum_le_maxEigenvalue φ (diagFunctional_one j) hA hne

end GeneralCoord

end CoordinateAndRigidity

/-! ### Theorem 1 and Trace-Gershgorin Reduction (2.8) -/

section TheoremOneAndTraceReduction

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma offDiagRowSum_pos_of_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    {i j : Fin n} (hij : i ≠ j) (hne : A i j ≠ 0) : 0 < A.offDiagRowSum i := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne)
    (Finset.single_le_sum (fun l _ ↦ norm_nonneg (A i l)) hj)

/-- Under monotone diagonal real parts and non-diagonality, the upper Gershgorin denominator at
index `0` is strictly positive. -/
theorem sup'_diag_add_offDiagRowSum_sub_diag_zero_pos {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hmono : Monotone (fun i ↦ RCLike.re (A i i))) (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) - RCLike.re (A 0 0) := by
  obtain ⟨i, j, hij, hne⟩ := hnd
  linarith [offDiagRowSum_pos_of_ne_zero A hij hne, hmono (Fin.zero_le i),
    Finset.le_sup' (fun k ↦ RCLike.re (A k k) + A.offDiagRowSum k) (Finset.mem_univ i)]

/-- Under monotone diagonal real parts and non-diagonality, the lower Gershgorin denominator at
index `n - 1` is strictly positive. -/
theorem diag_last_sub_inf'_diag_sub_offDiagRowSum_pos {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hmono : Monotone (fun i ↦ RCLike.re (A i i))) (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    0 < RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i) := by
  obtain ⟨i, j, hij, hne⟩ := hnd
  have hle_last : i ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
    rw [Fin.le_def]; dsimp; have := i.2; have := NeZero.pos n; omega
  linarith [offDiagRowSum_pos_of_ne_zero A hij hne, hmono hle_last,
    Finset.inf'_le (fun k ↦ RCLike.re (A k k) - A.offDiagRowSum k) (Finset.mem_univ i)]

/-- **Lower extreme eigenvalue strengthening**: for a non-diagonal `n × n` Hermitian matrix with
nondecreasing diagonal real parts,
`λ_min(A) ≤ re (a₀₀) - q₀ / (max_i (re (a_ii) + r_i) - re (a₀₀))`. -/
theorem schur_minEigenvalue_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    hA.minEigenvalue ≤
      RCLike.re (A 0 0) -
        A.offDiagSqSum 0 /
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) -
            RCLike.re (A 0 0)) := by
  set φ : Matrix (Fin n) (Fin n) 𝕜 →ₚ[ℝ] 𝕜 := (diagFunctional (𝕜 := 𝕜) 0).restrictScalarsReal
  have happly : RCLike.re (φ A) = RCLike.re (A 0 0) := rfl
  have hne : hA.maxEigenvalue ≠ RCLike.re (φ A) := by
    intro hmax
    have hscalar := eq_smul_one_of_maxEigenvalue_eq_diag_zero hA hmono (hmax.trans happly)
    obtain ⟨i, j, hij, hij_ne⟩ := hnd
    exact hij_ne (by rw [hscalar, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero])
  rw [← diagFunctional_sq_sub_sq_eq hA 0, ← happly]
  exact minEigenvalue_le_re_apply_sub_div_sup'_offDiagRowSum φ (diagFunctional_one 0) hA hne

/-- **Upper extreme eigenvalue strengthening**: for a non-diagonal `n × n` Hermitian matrix with
nondecreasing diagonal real parts,
`re (a_{n-1,n-1}) + q_{n-1} / (re (a_{n-1,n-1}) - min_i (re (a_ii) - r_i)) ≤ λ_max(A)`. -/
theorem schur_le_maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) +
        A.offDiagSqSum ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ /
          (RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            Finset.univ.inf' Finset.univ_nonempty
              (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)) ≤
      hA.maxEigenvalue := by
  set lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  set φ : Matrix (Fin n) (Fin n) 𝕜 →ₚ[ℝ] 𝕜 :=
    (diagFunctional (𝕜 := 𝕜) lastIdx).restrictScalarsReal
  have happly : RCLike.re (φ A) = RCLike.re (A lastIdx lastIdx) := rfl
  have hne : RCLike.re (φ A) ≠ hA.minEigenvalue := by
    intro hmin
    have hscalar := eq_smul_one_of_diag_last_eq_minEigenvalue hA hmono (happly.symm.trans hmin)
    obtain ⟨i, j, hij, hij_ne⟩ := hnd
    exact hij_ne (by rw [hscalar, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero])
  rw [← diagFunctional_sq_sub_sq_eq hA lastIdx, ← happly]
  exact re_apply_add_div_inf'_offDiagRowSum_le_maxEigenvalue φ (diagFunctional_one lastIdx) hA hne

/-- **Combined extreme eigenvalue strengthenings**: both extremal Schur strengthenings together
for a non-diagonal `n × n` Hermitian matrix with nondecreasing diagonal real parts. -/
theorem schur_extreme_eigenvalues {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    hA.minEigenvalue ≤
        RCLike.re (A 0 0) -
          A.offDiagSqSum 0 /
            (Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) - RCLike.re (A 0 0)) ∧
      RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) +
          A.offDiagSqSum ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ /
            (RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
                ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
              Finset.univ.inf' Finset.univ_nonempty
                (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)) ≤
        hA.maxEigenvalue :=
  ⟨schur_minEigenvalue_le hA hmono hnd, schur_le_maxEigenvalue hA hmono hnd⟩

/-- Unguarded `(n - 1)`-prefix Schur majorization strengthening for arbitrary Hermitian matrices on
`Fin n` with `[NeZero n]`. -/
theorem sum_eigenvaluesInc_init_le_sum_diag_sub_div {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∑ i : Fin (n - 1), hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin (n - 1), RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        A.offDiagSqSum ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ /
          (RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            Finset.univ.inf' Finset.univ_nonempty
              (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)) := by
  linarith [diag_add_offDiagSqSum_div_le_maxEigenvalue hA
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, re_trace_eq_sum_diag_init_add_last A,
    maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init hA]

/-- `(n - 1)`-prefix Schur majorization strengthening for a non-diagonal `n × n` Hermitian matrix
with nondecreasing diagonal real parts, combining `(1.8)` and `(2.7)`. -/
theorem sum_eigenvaluesInc_init_le_sum_diag_sub_div_of_nondiag {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hmono : Monotone (fun i ↦ RCLike.re (A i i))) (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    ∑ i : Fin (n - 1), hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin (n - 1), RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        A.offDiagSqSum ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ /
          (RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            Finset.univ.inf' Finset.univ_nonempty
              (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)) := by
  linarith [schur_le_maxEigenvalue hA hmono hnd, re_trace_eq_sum_diag_init_add_last A,
    maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init hA]

end TheoremOneAndTraceReduction

end Papers.arxiv_2204_11299
