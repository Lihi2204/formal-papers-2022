module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Liqun Qi, Hong Yan, "Minimax
   principle for right eigenvalues of dual quaternion matrices and their generalized inverses"
   (v2 title: "Minimax principle for eigenvalues of dual quaternion Hermitian matrices and
   generalized inverses of dual quaternion matrices"), arXiv:2203.03161 (v2),
   https://arxiv.org/abs/2203.03161. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.DualSVD
public import Papers.arxiv_2203_03161.Nonsingularity

/-!
# Spectral Decomposition, Eigenpair Formulas, and Rayleigh Quotients

Formalization of the spectral decomposition, Rayleigh quotient calculus, eigenpair identities, and
Courant–Fischer subspace-intersection bounds from Section 4 of Chen Ling,
Liqun Qi, and Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian matrices
and generalized inverses of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Rayleigh quotients**: `dualQuatRayleigh`, `quatRayleigh`, `dualQuatRayleigh_le_iff`,
  `le_dualQuatRayleigh_iff`, `dualQuatRayleigh_unitary_mul_mul_conjTranspose`,
  `re_dualQuatInner_diagonal_mulVec`, `dualQuatRayleigh_col_unitary_diagonal`.
- **Spectral theorem & right eigenvalue classification**:
  `exists_unitary_diagonal_of_isHermitian_dualQuat`,
  `IsDualQuatRightEigenpair.eq_inv_norm_sq_mul_inner`,
  `IsDualQuatRightEigenpair.isHermitian_formulas`,
  `isDualQuatRightEigenvalue_iff_mem_range_dualQuatEigenvalues`.
- **Courant–Fischer subspace-intersection witnesses**:
  `exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh`,
  `exists_mem_nullspace_conjTranspose_ge_dualQuatRayleigh`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
,  (`exists_unitary_diagonal_of_isHermitian_dualQuat`),
 (`re_dualQuatInner_diagonal_mulVec`), , ,
 (`IsDualQuatRightEigenpair.eq_inv_norm_sq_mul_inner`,
`IsDualQuatRightEigenpair.isHermitian_formulas`,
`isDualQuatRightEigenvalue_iff_mem_range_dualQuatEigenvalues`), and the Courant–Fischer subspace
witnesses (`exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh`,
`exists_mem_nullspace_conjTranspose_ge_dualQuatRayleigh`).

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Dual quaternion and quaternion Rayleigh quotients -/

/-- Dual-number Rayleigh quotient `‖x‖⁻² (x^* A x).re` of `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` at
`x : Fin m → ℍ[ℝ[ε]]`. -/
noncomputable def dualQuatRayleigh {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (x : Fin m → ℍ[ℝ[ε]]) : ℝ[ε] :=
  Ring.inverse (dualQuatVecNorm x ^ 2) * (dualQuatInner (A *ᵥ x) x).re

/-- Definitional formula for `dualQuatRayleigh`. -/
theorem dualQuatRayleigh_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatRayleigh A x = Ring.inverse (dualQuatVecNorm x ^ 2) * (dualQuatInner (A *ᵥ x) x).re :=
  (rfl)

/-- Real Rayleigh quotient `(x^* M x).re / ‖x‖^2` of `M : Matrix (Fin m) (Fin m) ℍ[ℝ]` at
`x : Fin m → ℍ[ℝ]`. -/
noncomputable def quatRayleigh {m : ℕ} (M : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (x : Fin m → ℍ[ℝ]) : ℝ :=
  (quatVecInner (M *ᵥ x) x).re / quatVecNorm x ^ 2

/-- Definitional formula for `quatRayleigh`. -/
theorem quatRayleigh_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℍ[ℝ]) (x : Fin m → ℍ[ℝ]) :
    quatRayleigh M x = (quatVecInner (M *ᵥ x) x).re / quatVecNorm x ^ 2 := (rfl)

/-- For an appreciable vector `x`, `(dualQuatVecNorm x ^ 2).fst` equals
`quatVecNorm (dualVecSt x) ^ 2` and is strictly positive. -/
theorem fst_sq_dualQuatVecNorm_eq {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    (dualQuatVecNorm x ^ 2).fst = quatVecNorm (dualVecSt x) ^ 2 := by
  rw [sq_dualQuatVecNorm_eq_re_dualQuatInner, fst_re_eq_re_dualSt, dualSt_dualQuatInner,
    re_quatVecInner_self]

/-- For an appreciable vector `x`, `dualQuatVecNorm x ^ 2` has strictly positive standard part, is
positive, and is appreciable in `ℝ[ε]`. -/
theorem sq_dualQuatVecNorm_pos_and_isAppreciable {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]}
    (hx : IsAppreciableVec x) :
    0 < (dualQuatVecNorm x ^ 2).fst ∧ 0 < dualQuatVecNorm x ^ 2 ∧
      DualNumber.IsAppreciable (dualQuatVecNorm x ^ 2) := by
  have hfst : 0 < (dualQuatVecNorm x ^ 2).fst := by
    rw [fst_sq_dualQuatVecNorm_eq]
    exact sq_pos_iff.mpr (mt (quatVecNorm_eq_zero_iff _).mp (isAppreciableVec_iff.mp hx))
  exact ⟨hfst, fst_pos_iff_pos_and_isAppreciable.mp hfst⟩

/-- Clearing the denominator of `dualQuatRayleigh A x` for an appreciable vector `x`. -/
theorem dualQuatVecNorm_sq_mul_dualQuatRayleigh {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    dualQuatVecNorm x ^ 2 * dualQuatRayleigh A x = (dualQuatInner (A *ᵥ x) x).re := by
  have happ := (sq_dualQuatVecNorm_pos_and_isAppreciable hx).2.2
  rw [dualQuatRayleigh_def, ← mul_assoc, DualNumber.mul_ringInverse_of_isAppreciable happ, one_mul]

/-- Right-clearing the denominator of `dualQuatRayleigh A x` for an appreciable vector `x`. -/
theorem dualQuatRayleigh_mul_dualQuatVecNorm_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    dualQuatRayleigh A x * dualQuatVecNorm x ^ 2 = (dualQuatInner (A *ᵥ x) x).re := by
  rw [mul_comm, dualQuatVecNorm_sq_mul_dualQuatRayleigh A hx]

/-- Upper-bound characterization of `dualQuatRayleigh A x ≤ μ` for appreciable `x`. -/
theorem dualQuatRayleigh_le_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) (μ : ℝ[ε]) :
    dualQuatRayleigh A x ≤ μ ↔ (dualQuatInner (A *ᵥ x) x).re ≤ μ * dualQuatVecNorm x ^ 2 := by
  obtain ⟨_, hpos, happ⟩ := sq_dualQuatVecNorm_pos_and_isAppreciable hx
  have hinv_pos : 0 < Ring.inverse (dualQuatVecNorm x ^ 2) :=
    DualNumber.ringInverse_pos_of_pos_of_isAppreciable hpos happ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (dualQuatInner (A *ᵥ x) x).re
        = dualQuatRayleigh A x * dualQuatVecNorm x ^ 2 :=
            (dualQuatRayleigh_mul_dualQuatVecNorm_sq A hx).symm
      _ ≤ μ * dualQuatVecNorm x ^ 2 := DualNumber.mul_le_mul_of_nonneg_right h hpos.le
  · calc dualQuatRayleigh A x
        = Ring.inverse (dualQuatVecNorm x ^ 2) * (dualQuatInner (A *ᵥ x) x).re := rfl
      _ ≤ Ring.inverse (dualQuatVecNorm x ^ 2) * (μ * dualQuatVecNorm x ^ 2) :=
            DualNumber.mul_le_mul_of_nonneg_left h hinv_pos.le
      _ = μ * (Ring.inverse (dualQuatVecNorm x ^ 2) * dualQuatVecNorm x ^ 2) := by ring
      _ = μ := by rw [DualNumber.ringInverse_mul_of_isAppreciable happ, mul_one]

/-- Lower-bound characterization of `μ ≤ dualQuatRayleigh A x` for appreciable `x`. -/
theorem le_dualQuatRayleigh_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) (μ : ℝ[ε]) :
    μ ≤ dualQuatRayleigh A x ↔ μ * dualQuatVecNorm x ^ 2 ≤ (dualQuatInner (A *ᵥ x) x).re := by
  obtain ⟨_, hpos, happ⟩ := sq_dualQuatVecNorm_pos_and_isAppreciable hx
  have hinv_pos : 0 < Ring.inverse (dualQuatVecNorm x ^ 2) :=
    DualNumber.ringInverse_pos_of_pos_of_isAppreciable hpos happ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc μ * dualQuatVecNorm x ^ 2
        ≤ dualQuatRayleigh A x * dualQuatVecNorm x ^ 2 :=
            DualNumber.mul_le_mul_of_nonneg_right h hpos.le
      _ = (dualQuatInner (A *ᵥ x) x).re := dualQuatRayleigh_mul_dualQuatVecNorm_sq A hx
  · calc μ = μ * (Ring.inverse (dualQuatVecNorm x ^ 2) * dualQuatVecNorm x ^ 2) := by
            rw [DualNumber.ringInverse_mul_of_isAppreciable happ, mul_one]
      _ = Ring.inverse (dualQuatVecNorm x ^ 2) * (μ * dualQuatVecNorm x ^ 2) := by ring
      _ ≤ Ring.inverse (dualQuatVecNorm x ^ 2) * (dualQuatInner (A *ᵥ x) x).re :=
            DualNumber.mul_le_mul_of_nonneg_left h hinv_pos.le
      _ = dualQuatRayleigh A x := rfl

/-- On unit dual quaternion vectors (`dualQuatVecNorm x = 1`), `dualQuatRayleigh A x` simplifies to
`(dualQuatInner (A *ᵥ x) x).re`. -/
theorem dualQuatRayleigh_of_norm_eq_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    {x : Fin m → ℍ[ℝ[ε]]} (hx : dualQuatVecNorm x = 1) :
    dualQuatRayleigh A x = (dualQuatInner (A *ᵥ x) x).re := by
  rw [dualQuatRayleigh_def, hx, one_pow, Ring.inverse_one, one_mul]

/-- Unitary conjugation identity for `dualQuatRayleigh`. -/
theorem dualQuatRayleigh_unitary_mul_mul_conjTranspose {m : ℕ}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (D : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatRayleigh (U * D * Uᴴ) x = dualQuatRayleigh D (Uᴴ *ᵥ x) := by
  have hUH : Uᴴ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  rw [dualQuatRayleigh_def, dualQuatRayleigh_def, dualQuatVecNorm_unitary_mulVec hUH]
  congr 2
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dualQuatInner_mulVec]

/-- Diagonal quadratic form expansion `(y^* diag(d) y).re = ∑ i, d i * |y i|^2` and norm sum
identity `∑ i, |y i|^2 = ‖y‖^2`. -/
theorem re_dualQuatInner_diagonal_mulVec {m : ℕ} (d : Fin m → ℝ[ε]) (y : Fin m → ℍ[ℝ[ε]]) :
    (dualQuatInner (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ y) y).re =
      ∑ i : Fin m, d i * dualQuatAbs (y i) ^ 2 ∧
    ∑ i : Fin m, dualQuatAbs (y i) ^ 2 = dualQuatVecNorm y ^ 2 := by
  have hre_sum : ∀ f : Fin m → ℍ[ℝ[ε]], (∑ i : Fin m, f i).re = ∑ i : Fin m, (f i).re := fun f ↦
    map_sum (AddMonoidHom.mk' (QuaternionAlgebra.re : ℍ[ℝ[ε]] → ℝ[ε]) QuaternionAlgebra.re_add)
      f Finset.univ
  refine ⟨?_, ?_⟩
  · rw [dualQuatInner_eq_sum, hre_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, Quaternion.coe_commutes (d i) (y i), ← mul_assoc,
      star_mul_self_eq_coe_sq_dualQuatAbs, ← Quaternion.coe_mul, Quaternion.re_coe, mul_comm]
  · rw [sq_dualQuatVecNorm_eq_re_dualQuatInner, dualQuatInner_eq_sum, hre_sum]
    exact Finset.sum_congr rfl fun i _ ↦ sq_dualQuatAbs (y i)

/-- Every column `u_j` of `U` in a unitary diagonalization `A = U * diag(d) * Uᴴ` is an appreciable
unit vector forming a right eigenpair of `A` with eigenvalue `d j` and Rayleigh quotient `d j`. -/
theorem dualQuatRayleigh_col_unitary_diagonal {m : ℕ}
    {A U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {d : Fin m → ℝ[ε]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hAU : A = U * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * Uᴴ) (j : Fin m) :
    IsAppreciableVec (fun i ↦ U i j) ∧ dualQuatVecNorm (fun i ↦ U i j) = 1 ∧
      IsDualQuatRightEigenpair A (fun i ↦ U i j) (d j : ℍ[ℝ[ε]]) ∧
      dualQuatRayleigh A (fun i ↦ U i j) = d j := by
  have horth := (mem_unitary_quatDual_iff_orthonormal_cols U).mp hU
  have happ : IsAppreciableVec (fun i ↦ U i j) := horth.isAppreciableVec j
  have hinner1 : dualQuatInner (fun i ↦ U i j) (fun i ↦ U i j) = 1 := by
    simpa using (isDualQuatOrthonormalTuple_iff _).mp horth j j
  have hnorm1 : dualQuatVecNorm (fun i ↦ U i j) = 1 := by
    have hsq : dualQuatVecNorm (fun i ↦ U i j) ^ 2 = 1 ^ 2 := by
      rw [sq_dualQuatVecNorm_eq_re_dualQuatInner, hinner1, Quaternion.re_one, one_pow]
    have h1 := DualNumber.dualSqrt_sq_eq_dualAbs ((isAppreciable_dualQuatVecNorm_iff _).mpr happ)
    rw [DualNumber.dualAbs_eq_self.mp (dualQuatVecNorm_nonneg _), hsq, one_pow] at h1
    rw [← h1, DualNumber.dualSqrt_of_fst_pos (by simp)]
    apply TrivSqZeroExt.ext <;> simp
  have hUcol : Uᴴ *ᵥ (fun i ↦ U i j) = Pi.single j 1 := by
    funext k
    have hk := (isDualQuatOrthonormalTuple_iff _).mp horth j k
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, dualQuatInner_eq_sum,
      Pi.single_apply, eq_comm] using hk
  have hDsingle :
      Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ Pi.single j (1 : ℍ[ℝ[ε]]) =
        Pi.single j (d j : ℍ[ℝ[ε]]) := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have hAu : A *ᵥ (fun i ↦ U i j) = fun i ↦ U i j * (d j : ℍ[ℝ[ε]]) := by
    rw [hAU, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUcol, hDsingle]
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hray : dualQuatRayleigh A (fun i ↦ U i j) = d j := by
    rw [dualQuatRayleigh_of_norm_eq_one A hnorm1, hAu, dualQuatInner_smul_left_op, hinner1,
      one_mul, Quaternion.re_coe]
  exact ⟨happ, hnorm1, ⟨happ, hAu⟩, hray⟩

/-! ### 2. Unitary spectral theorem and eigenpair formulas (Theorem 4.1 & Proposition 4.5) -/

/-- **Qi–Luo unitary diagonalization of dual quaternion Hermitian matrices**.
Every Hermitian `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` admits a unitary `U` diagonalizing `A` to
`hA.dualQuatEigenvalues`, which is lexicographically antitone, unique among antitone diagonal
tuples, and has standard parts that are right eigenvalues of `A.quatDualFst`. -/
theorem exists_unitary_diagonal_of_isHermitian_dualQuat {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    Antitone hA.dualQuatEigenvalues ∧
      (∃ U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]),
        A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ) ∧
      (∀ (V : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (d : Fin m → ℝ[ε]),
        V ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) → Antitone d →
          A = V * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * Vᴴ →
            d = hA.dualQuatEigenvalues) ∧
      (∀ i : Fin m,
        IsQuatRightEigenvalue A.quatDualFst ((hA.dualQuatEigenvalues i).fst : ℍ[ℝ])) := by
  refine ⟨hA.dualQuatEigenvalues_antitone, hA.exists_unitary_eq_diagonal_dualQuatEigenvalues,
    fun V d hV hd hAV ↦ (hA.dualQuatEigenvalues_eq_of_unitary_diagonal hV hd hAV).symm, fun i ↦ ?_⟩
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  obtain ⟨happ, _, ⟨_, hAu⟩, _⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU i
  refine ⟨dualVecSt (fun k ↦ U k i), isAppreciableVec_iff.mp happ, ?_⟩
  have hst := congrArg dualVecSt hAu
  rw [dualVecSt_mulVec] at hst
  exact hst.trans (funext fun k ↦ by simp [dualVecSt_apply])

/-- For any right eigenpair `(x, lam)` of `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]`,
`lam = ‖x‖⁻² * (x^* A x)` and `dualSt lam = ‖x_st‖⁻² • (x_st^* A_st x_st)`. -/
theorem IsDualQuatRightEigenpair.eq_inv_norm_sq_mul_inner {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {x : Fin m → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (heig : IsDualQuatRightEigenpair A x lam) :
    lam = ((Ring.inverse (dualQuatVecNorm x ^ 2) : ℝ[ε]) : ℍ[ℝ[ε]]) * dualQuatInner (A *ᵥ x) x ∧
      IsQuatRightEigenpair A.quatDualFst (dualVecSt x) (dualSt lam) ∧
      dualSt lam = (quatVecNorm (dualVecSt x) ^ 2)⁻¹ •
        quatVecInner (A.quatDualFst *ᵥ dualVecSt x) (dualVecSt x) := by
  obtain ⟨hx, hAx⟩ := (isDualQuatRightEigenpair_iff A x lam).mp heig
  obtain ⟨_, _, happ⟩ := sq_dualQuatVecNorm_pos_and_isAppreciable hx
  have hinner : dualQuatInner (A *ᵥ x) x = ((dualQuatVecNorm x ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) * lam := by
    rw [hAx, dualQuatInner_smul_left_op, dualQuatInner_self_eq_coe_sq_dualQuatVecNorm]
  have hlam : lam =
      ((Ring.inverse (dualQuatVecNorm x ^ 2) : ℝ[ε]) : ℍ[ℝ[ε]]) * dualQuatInner (A *ᵥ x) x := by
    rw [hinner, ← mul_assoc, ← Quaternion.coe_mul,
      DualNumber.ringInverse_mul_of_isAppreciable happ, Quaternion.coe_one, one_mul]
  have hst_eig : A.quatDualFst *ᵥ dualVecSt x = fun i ↦ dualVecSt x i * dualSt lam := by
    have hst := congrArg dualVecSt hAx
    rw [dualVecSt_mulVec] at hst
    exact hst.trans (funext fun i ↦ by simp [dualVecSt_apply])
  have hfst_inv : (Ring.inverse (dualQuatVecNorm x ^ 2)).fst =
      (quatVecNorm (dualVecSt x) ^ 2)⁻¹ := by
    rw [DualNumber.ringInverse_of_isAppreciable happ, TrivSqZeroExt.fst_mk,
      fst_sq_dualQuatVecNorm_eq]
  have hst_lam : dualSt lam = (quatVecNorm (dualVecSt x) ^ 2)⁻¹ •
      quatVecInner (A.quatDualFst *ᵥ dualVecSt x) (dualVecSt x) := by
    have h := congrArg dualSt hlam
    rw [dualSt_mul, dualSt_coe_dualNumber, hfst_inv, dualSt_dualQuatInner, dualVecSt_mulVec,
      Quaternion.coe_mul_eq_smul] at h
    exact h
  exact ⟨hlam, ⟨isAppreciableVec_iff.mp hx, hst_eig⟩, hst_lam⟩

/-- For a Hermitian dual quaternion matrix `A` and any right eigenpair `(x, lam)` of `A`, `lam` is
a coerced dual number equal to `dualQuatRayleigh A x`, with standard part
`(x_st^* A_st x_st).re / ‖x_st‖^2` and infinitesimal part `(x_st^* A_I x_st).re / ‖x_st‖^2`. -/
theorem IsDualQuatRightEigenpair.isHermitian_formulas {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {x : Fin m → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} (heig : IsDualQuatRightEigenpair A x lam) :
    lam = ((dualQuatRayleigh A x : ℝ[ε]) : ℍ[ℝ[ε]]) ∧
      lam.re = dualQuatRayleigh A x ∧
      lam.re.fst =
        (quatVecInner (A.quatDualFst *ᵥ dualVecSt x) (dualVecSt x)).re /
          quatVecNorm (dualVecSt x) ^ 2 ∧
      lam.re.snd =
        (quatVecInner (A.quatDualSnd *ᵥ dualVecSt x) (dualVecSt x)).re /
          quatVecNorm (dualVecSt x) ^ 2 := by
  obtain ⟨hlam_eq, ⟨hx_st_ne, hst_eig⟩, hst_lam⟩ := heig.eq_inv_norm_sq_mul_inner
  let μ : ℝ[ε] := dualQuatRayleigh A x
  have hray_coe : lam = (μ : ℍ[ℝ[ε]]) := by
    rw [hlam_eq, dualQuatInner_mulVec_self_eq_coe_re_of_isHermitian hA x, ← Quaternion.coe_mul]
    rfl
  have hre : lam.re = μ := by rw [hray_coe, Quaternion.re_coe]
  have hfst : lam.re.fst =
      (quatVecInner (A.quatDualFst *ᵥ dualVecSt x) (dualVecSt x)).re /
        quatVecNorm (dualVecSt x) ^ 2 := by
    rw [fst_re_eq_re_dualSt, hst_lam, Quaternion.re_smul, smul_eq_mul, inv_mul_eq_div]
  have hA₀_herm : A.quatDualFst.IsHermitian := (Matrix.isHermitian_quatDual_iff.mp hA).1
  have hst_lam_coe : dualSt lam = (μ.fst : ℍ[ℝ]) := by rw [hray_coe, dualSt_coe_dualNumber]
  have hAx := (isDualQuatRightEigenpair_iff A x lam).mp heig |>.2
  have hinf_eq : A.quatDualFst *ᵥ dualVecInf x + A.quatDualSnd *ᵥ dualVecSt x =
      (fun i ↦ dualVecSt x i * (μ.snd : ℍ[ℝ])) +
        (fun i ↦ dualVecInf x i * (μ.fst : ℍ[ℝ])) := by
    have h2 := congrArg dualVecInf hAx
    rw [dualVecInf_mulVec] at h2
    exact h2.trans (funext fun i ↦ by
      rw [dualVecInf_apply, Pi.add_apply, hray_coe, dualInf_mul, dualSt_coe_dualNumber,
        dualInf_coe_dualNumber, dualVecSt_apply, dualVecInf_apply])
  have hcancel : quatVecInner (A.quatDualFst *ᵥ dualVecInf x) (dualVecSt x) =
      quatVecInner (fun i ↦ dualVecInf x i * (μ.fst : ℍ[ℝ])) (dualVecSt x) := by
    rw [quatVecInner_mulVec, hA₀_herm.eq, hst_eig, hst_lam_coe, quatVecInner_smul_right_op,
      quatVecInner_smul_left_op, Quaternion.star_coe, Quaternion.coe_commutes]
  have hinner_inf := congrArg (fun v ↦ (quatVecInner v (dualVecSt x)).re) hinf_eq
  simp_rw [quatVecInner_add_left, hcancel, quatVecInner_smul_left_op,
    quatVecInner_self_eq_coe_sq_quatVecNorm, ← Quaternion.coe_mul, Quaternion.re_add,
    Quaternion.re_coe] at hinner_inf
  have hnorm_ne : quatVecNorm (dualVecSt x) ^ 2 ≠ 0 :=
    sq_pos_iff.mpr (mt (quatVecNorm_eq_zero_iff _).mp hx_st_ne) |>.ne'
  have hsnd : lam.re.snd =
      (quatVecInner (A.quatDualSnd *ᵥ dualVecSt x) (dualVecSt x)).re /
        quatVecNorm (dualVecSt x) ^ 2 := by
    rw [hre]
    exact eq_div_of_mul_eq hnorm_ne (by linarith)
  exact ⟨hray_coe, hre, hfst, hsnd⟩

/-- A dual quaternion Hermitian matrix `A` has right eigenvalues precisely equal to the coerced
entries of `hA.dualQuatEigenvalues` and no other right eigenvalues. -/
theorem isDualQuatRightEigenvalue_iff_mem_range_dualQuatEigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (lam : ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenvalue A lam ↔
      ∃ i : Fin m, lam = (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]]) := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ ⟨_, (dualQuatRayleigh_col_unitary_diagonal hU hAU i).2.2.1⟩⟩
  rintro ⟨x, heig⟩
  obtain ⟨hlam_coe, hre, _, _⟩ := heig.isHermitian_formulas hA
  let μ : ℝ[ε] := lam.re
  have hlam_μ : lam = (μ : ℍ[ℝ[ε]]) := by dsimp [μ]; rwa [hre]
  obtain ⟨hx, hAx⟩ := (isDualQuatRightEigenpair_iff A x lam).mp heig
  have hUUH : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  let y : Fin m → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
  have hy_app : dualVecSt y ≠ 0 := by
    intro hy0
    have hx0 : dualVecSt (U *ᵥ y) = 0 := by rw [dualVecSt_mulVec, hy0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hUUH, Matrix.one_mulVec] at hx0
    exact (isAppreciableVec_iff.mp hx) hx0
  obtain ⟨i₀, hi₀⟩ : ∃ i, dualSt (y i) ≠ 0 := by
    by_contra h; push Not at h; exact hy_app (funext h)
  have hDy : Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) *ᵥ y =
      fun i ↦ y i * (μ : ℍ[ℝ[ε]]) := by
    have h1 := congrArg (Uᴴ *ᵥ ·) hAx
    rw [hAU, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ Uᴴ U, hUHU, Matrix.one_mulVec, hlam_μ] at h1
    exact h1.trans (funext fun i ↦ by
      simp only [y, Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul])
  have hi₀_eq := congrFun hDy i₀
  rw [Matrix.mulVec_diagonal, ← Quaternion.coe_commutes μ (y i₀)] at hi₀_eq
  have hfst_eq : (hA.dualQuatEigenvalues i₀).fst = μ.fst := by
    have hf := congrArg dualSt hi₀_eq
    rw [dualSt_mul, dualSt_mul, dualSt_coe_dualNumber, dualSt_coe_dualNumber,
      Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at hf
    exact sub_eq_zero.mp (hf.resolve_right hi₀)
  have hsnd_eq : (hA.dualQuatEigenvalues i₀).snd = μ.snd := by
    have hs := congrArg dualInf hi₀_eq
    rw [dualInf_mul, dualInf_mul, dualSt_coe_dualNumber, dualSt_coe_dualNumber,
      dualInf_coe_dualNumber, dualInf_coe_dualNumber, hfst_eq, Quaternion.coe_mul_eq_smul,
      Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul, add_right_inj, ← sub_eq_zero,
      ← sub_smul, smul_eq_zero] at hs
    exact sub_eq_zero.mp (hs.resolve_right hi₀)
  exact ⟨i₀, hlam_μ.trans (congrArg _ (TrivSqZeroExt.ext hfst_eq.symm hsnd_eq.symm))⟩

/-! ### 3. Courant–Fischer subspace-intersection witnesses -/

/-- For any Hermitian `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]`, index `k : Fin m`, and matrix
`B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]]`, there exists an appreciable vector
`x ∈ dualQuatNullspace Bᴴ` with `hA.dualQuatEigenvalues k ≤ dualQuatRayleigh A x`. -/
theorem exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (k : Fin m)
    (B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]]) :
    ∃ x ∈ dualQuatNullspace Bᴴ,
      IsAppreciableVec x ∧ hA.dualQuatEigenvalues k ≤ dualQuatRayleigh A x := by
  let d : Fin m → ℝ[ε] := hA.dualQuatEigenvalues
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  let emb : Fin (k.1 + 1) → Fin m := fun j ↦ ⟨j.1, by omega⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  let M : Matrix (Fin k.1) (Fin (k.1 + 1)) ℍ[ℝ[ε]] := ((Uᴴ * B)ᴴ).submatrix id emb
  obtain ⟨y₁, hy₁_app, hMy₁⟩ := exists_isAppreciableVec_mulVec_eq_zero_of_lt M (Nat.lt_succ_self _)
  let y : Fin m → ℍ[ℝ[ε]] := fun i ↦ if hi : i.1 < k.1 + 1 then y₁ ⟨i.1, hi⟩ else 0
  have hy_emb : ∀ j : Fin (k.1 + 1), y (emb j) = y₁ j := fun j ↦ by
    change (if hi : (emb j).1 < k.1 + 1 then y₁ ⟨(emb j).1, hi⟩ else 0) = y₁ j
    rw [dite_eq_left j.2]
  have hy_not_lt : ∀ i : Fin m, ¬ i.1 < k.1 + 1 → y i = 0 := fun i hge ↦ by
    change (if hi : i.1 < k.1 + 1 then y₁ ⟨i.1, hi⟩ else 0) = 0
    exact dite_eq_right hge
  have hy_app : IsAppreciableVec y := by
    rw [isAppreciableVec_iff] at hy₁_app ⊢
    intro hy0; apply hy₁_app; funext j
    have hj := congrFun hy0 (emb j)
    rwa [dualVecSt_apply, hy_emb j] at hj
  have hD_null : (Uᴴ * B)ᴴ *ᵥ y = 0 := by
    funext r
    have hr := congrFun hMy₁ r
    rw [Pi.zero_apply] at hr ⊢
    rw [← hr]; simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    have hsub : ∑ i : Fin m, (Uᴴ * B)ᴴ r i * y i =
        ∑ i ∈ Finset.univ.image emb, (Uᴴ * B)ᴴ r i * y i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hge : ¬ i.1 < k.1 + 1 := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        rw [hy_not_lt i hge, mul_zero]).symm
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_emb j]
  let x : Fin m → ℍ[ℝ[ε]] := U *ᵥ y
  have hx_app : IsAppreciableVec x := by
    rw [isAppreciableVec_iff] at hy_app ⊢
    intro hx0; apply hy_app
    have h1 : dualVecSt (Uᴴ *ᵥ x) = 0 := by rw [dualVecSt_mulVec, hx0, Matrix.mulVec_zero]
    rwa [show Uᴴ *ᵥ x = y by rw [Matrix.mulVec_mulVec, hUHU, Matrix.one_mulVec]] at h1
  have hx_null : x ∈ dualQuatNullspace Bᴴ := by
    rw [mem_dualQuatNullspace_iff]
    have hBH : Bᴴ * U = (Uᴴ * B)ᴴ := by simp [Matrix.conjTranspose_mul]
    calc Bᴴ *ᵥ x = (Bᴴ * U) *ᵥ y := Matrix.mulVec_mulVec y Bᴴ U
      _ = (Uᴴ * B)ᴴ *ᵥ y := by rw [hBH]
      _ = 0 := hD_null
  refine ⟨x, hx_null, hx_app, ?_⟩
  change d k ≤ dualQuatRayleigh A x
  have hUHx : Uᴴ *ᵥ x = y := by rw [Matrix.mulVec_mulVec, hUHU, Matrix.one_mulVec]
  rw [hAU, dualQuatRayleigh_unitary_mul_mul_conjTranspose hU, hUHx,
    le_dualQuatRayleigh_iff _ hy_app]
  obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec hA.dualQuatEigenvalues y
  rw [hquad, ← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i.1 < k.1 + 1
  · have hik : i ≤ k := Nat.le_of_lt_succ hi
    exact DualNumber.mul_le_mul_of_nonneg_right (hA.dualQuatEigenvalues_antitone hik)
      (DualNumber.sq_nonneg _)
  · rw [hy_not_lt i hi, dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Dual Courant–Fischer witness: for any Hermitian `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]`, index
`r : Fin m`, and matrix `C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]]`, there exists an
appreciable vector `x ∈ dualQuatNullspace Cᴴ` with
`dualQuatRayleigh A x ≤ hA.dualQuatEigenvalues r`. -/
theorem exists_mem_nullspace_conjTranspose_ge_dualQuatRayleigh {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (r : Fin m)
    (C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]]) :
    ∃ x ∈ dualQuatNullspace Cᴴ,
      IsAppreciableVec x ∧ dualQuatRayleigh A x ≤ hA.dualQuatEigenvalues r := by
  let d : Fin m → ℝ[ε] := hA.dualQuatEigenvalues
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  let q : ℕ := m - 1 - r.1
  let emb : Fin (q + 1) → Fin m := fun j ↦ ⟨r.1 + j.1, by omega⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin m → ℕ) h))
  let M : Matrix (Fin q) (Fin (q + 1)) ℍ[ℝ[ε]] := ((Uᴴ * C)ᴴ).submatrix id emb
  obtain ⟨y₂, hy₂_app, hMy₂⟩ := exists_isAppreciableVec_mulVec_eq_zero_of_lt M (Nat.lt_succ_self q)
  let y : Fin m → ℍ[ℝ[ε]] := fun i ↦
    if hi : r.1 ≤ i.1 then y₂ ⟨i.1 - r.1, by omega⟩ else 0
  have hy_emb : ∀ j : Fin (q + 1), y (emb j) = y₂ j := fun j ↦ by
    change (if hi : r.1 ≤ (emb j).1 then y₂ ⟨(emb j).1 - r.1, by omega⟩ else 0) = y₂ j
    rw [dite_eq_left (Nat.le_add_right r.1 j.1)]
    exact congrArg y₂ (Fin.ext (Nat.add_sub_cancel_left r.1 j.1))
  have hy_not_ge : ∀ i : Fin m, ¬ r.1 ≤ i.1 → y i = 0 := fun i hlt ↦ by
    change (if hi : r.1 ≤ i.1 then y₂ ⟨i.1 - r.1, by omega⟩ else 0) = 0
    exact dite_eq_right hlt
  have hy_app : IsAppreciableVec y := by
    rw [isAppreciableVec_iff] at hy₂_app ⊢
    intro hy0; apply hy₂_app; funext j
    have hj := congrFun hy0 (emb j)
    rwa [dualVecSt_apply, hy_emb j] at hj
  have hD_null : (Uᴴ * C)ᴴ *ᵥ y = 0 := by
    funext s
    have hs := congrFun hMy₂ s
    rw [Pi.zero_apply] at hs ⊢
    rw [← hs]; simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    have hsub : ∑ i : Fin m, (Uᴴ * C)ᴴ s i * y i =
        ∑ i ∈ Finset.univ.image emb, (Uᴴ * C)ᴴ s i * y i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hlt : ¬ r.1 ≤ i.1 := fun hge ↦
          hi (Finset.mem_image.mpr
            ⟨⟨i.1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)
        rw [hy_not_ge i hlt, mul_zero]).symm
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_emb j]
  let x : Fin m → ℍ[ℝ[ε]] := U *ᵥ y
  have hx_app : IsAppreciableVec x := by
    rw [isAppreciableVec_iff] at hy_app ⊢
    intro hx0; apply hy_app
    have h1 : dualVecSt (Uᴴ *ᵥ x) = 0 := by rw [dualVecSt_mulVec, hx0, Matrix.mulVec_zero]
    rwa [show Uᴴ *ᵥ x = y by rw [Matrix.mulVec_mulVec, hUHU, Matrix.one_mulVec]] at h1
  have hx_null : x ∈ dualQuatNullspace Cᴴ := by
    rw [mem_dualQuatNullspace_iff]
    have hCH : Cᴴ * U = (Uᴴ * C)ᴴ := by simp [Matrix.conjTranspose_mul]
    calc Cᴴ *ᵥ x = (Cᴴ * U) *ᵥ y := Matrix.mulVec_mulVec y Cᴴ U
      _ = (Uᴴ * C)ᴴ *ᵥ y := by rw [hCH]
      _ = 0 := hD_null
  refine ⟨x, hx_null, hx_app, ?_⟩
  change dualQuatRayleigh A x ≤ d r
  have hUHx : Uᴴ *ᵥ x = y := by rw [Matrix.mulVec_mulVec, hUHU, Matrix.one_mulVec]
  rw [hAU, dualQuatRayleigh_unitary_mul_mul_conjTranspose hU, hUHx,
    dualQuatRayleigh_le_iff _ hy_app]
  obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec hA.dualQuatEigenvalues y
  rw [hquad, ← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : r.1 ≤ i.1
  · exact DualNumber.mul_le_mul_of_nonneg_right (hA.dualQuatEigenvalues_antitone hi)
      (DualNumber.sq_nonneg _)
  · rw [hy_not_ge i hi, dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

end Papers.arxiv_2203_03161
