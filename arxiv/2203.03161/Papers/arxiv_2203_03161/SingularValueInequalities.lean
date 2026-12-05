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

public import Papers.arxiv_2203_03161.RayleighQuotient

/-!
# Dual Quaternion Cauchy–Schwarz Inequality, SVD, and Fan–Hoffman Inequality

Formalization of the second half of Section 4 of Chen Ling, Liqun Qi, and
Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian matrices and generalized
inverses of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Cauchy–Schwarz inequality**: `sub_mul_dualQuatInner_nonneg`,
  `sub_sq_dualQuatAbs_dualQuatInner_nonneg`, `sq_dualQuatAbs_dualQuatInner_le`,
  `dualQuatAbs_dualQuatInner_le`, `sub_dualQuatAbs_dualQuatInner_nonneg`.
- **Dual quaternion SVD and rank counts**:
  `card_isAppreciable_dualQuatSingularValue_eq_dualQuatRank`,
  `card_pos_dualQuatSingularValue_eq_dualQuatWeakRank`, `exists_svd_dualQuat_partitioned`.
- **Full column rank and full weak column rank singular value criteria**:
  `dualQuatRank_eq_cols_iff_isAppreciable_dualQuatSingularValue`,
  `isAppreciable_dualQuatSingularValue_of_dualQuatRank_eq_cols`,
  `dualQuatWeakRank_eq_cols_iff_pos_dualQuatSingularValue`,
  `pos_dualQuatSingularValue_of_dualQuatWeakRank_eq_cols`.
- **Hermitian part, polar factorization, and Fan–Hoffman inequality**:
  `hermitianPart`, `isHermitian_hermitianPart`, `exists_unitary_mul_isHermitian_polar_dualQuat`,
  `dualQuatInner_hermitianPart_mulVec_self`, `sq_dualQuatVecNorm_mulVec_of_isHermitian`,
  `dualQuatEigenvalues_hermitianPart_le_dualQuatSingularValue`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
,  (`sub_mul_dualQuatInner_nonneg`,
`sq_dualQuatAbs_dualQuatInner_le`, `dualQuatAbs_dualQuatInner_le`,
`sub_dualQuatAbs_dualQuatInner_nonneg`), ,
(`exists_svd_dualQuat_partitioned`, `card_isAppreciable_dualQuatSingularValue_eq_dualQuatRank`,
`card_pos_dualQuatSingularValue_eq_dualQuatWeakRank`), full rank and full weak rank singular value
remarks (`isAppreciable_dualQuatSingularValue_of_dualQuatRank_eq_cols`,
`pos_dualQuatSingularValue_of_dualQuatWeakRank_eq_cols`), and
(`hermitianPart`, `exists_unitary_mul_isHermitian_polar_dualQuat`,
`dualQuatEigenvalues_hermitianPart_le_dualQuatSingularValue`).

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Cauchy–Schwarz inequality on `Fin m → ℍ[ℝ[ε]]` -/

private theorem dq_star_mul_local (a b : ℍ[ℝ[ε]]) : star (a * b) = star b * star a := by
  ext <;> simp

private theorem fst_snd_of_eq {z : ℝ[ε]} {a b : ℝ} (h : z = ⟨a, b⟩) : z.fst = a ∧ z.snd = b :=
  ⟨by rw [h]; rfl, by rw [h]; rfl⟩

private theorem sq_eq_zero_of_fst_eq_zero {z : ℝ[ε]} (hz : z.fst = 0) : z ^ 2 = 0 := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_pow, hz, zero_pow two_ne_zero, TrivSqZeroExt.fst_zero]
  · rw [pow_two, DualNumber.snd_mul, hz, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero]

private theorem fst_pos_of_nonneg_of_isAppreciable {d : ℝ[ε]} (hd : 0 ≤ d)
    (ha : DualNumber.IsAppreciable d) : 0 < d.fst :=
  lt_of_le_of_ne (by simpa using DualNumber.fst_mono hd) (DualNumber.isAppreciable_iff.mp ha).symm

private theorem fst_dualQuatVecNorm_pos {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    0 < (dualQuatVecNorm x).fst :=
  fst_pos_of_nonneg_of_isAppreciable (dualQuatVecNorm_nonneg x)
    ((isAppreciable_dualQuatVecNorm_iff x).mpr hx)

private theorem dualQuatInner_eq_zero_of_infinitesimal {m : ℕ} {u v : Fin m → ℍ[ℝ[ε]]}
    (hu : IsInfinitesimalVec u) (hv : IsInfinitesimalVec v) : dualQuatInner u v = 0 := by
  rw [isInfinitesimalVec_iff] at hu hv
  refine ext_dual (by rw [dualSt_dualQuatInner, hu, hv, quatVecInner_zero_left, dualSt_zero]) ?_
  rw [dualInf_dualQuatInner, hu, hv, quatVecInner_zero_right, quatVecInner_zero_left, add_zero,
    dualInf_zero]

private theorem dualQuatAbs_dualQuatInner_le_of_appreciable_infinitesimal {m : ℕ}
    {u v : Fin m → ℍ[ℝ[ε]]} (hu : IsAppreciableVec u) (hv : IsInfinitesimalVec v) :
    dualQuatAbs (dualQuatInner u v) ≤ dualQuatVecNorm u * dualQuatVecNorm v := by
  have hv0 : dualVecSt v = 0 := isInfinitesimalVec_iff.mp hv
  have hst : IsInfinitesimal (dualQuatInner u v) := by
    rw [isInfinitesimal_iff, dualSt_dualQuatInner, hv0, quatVecInner_zero_right]
  have hinf : dualInf (dualQuatInner u v) = quatVecInner (dualVecSt u) (dualVecInf v) := by
    rw [dualInf_dualQuatInner, hv0, quatVecInner_zero_right, zero_add]
  obtain ⟨habs_fst, habs_snd⟩ := fst_snd_of_eq (dualQuatAbs_of_isInfinitesimal hst)
  obtain ⟨hu_fst, _⟩ := fst_snd_of_eq (dualQuatVecNorm_of_isAppreciableVec hu)
  obtain ⟨hv_fst, hv_snd⟩ := fst_snd_of_eq (dualQuatVecNorm_of_isInfinitesimalVec hv)
  refine DualNumber.le_def.mpr (Or.inr ⟨by rw [habs_fst, TrivSqZeroExt.fst_mul, hv_fst, mul_zero],
    ?_⟩)
  rw [habs_snd, hinf, DualNumber.snd_mul, hu_fst, hv_fst, hv_snd, mul_zero, add_zero]
  exact norm_quatVecInner_le (dualVecSt u) (dualVecInf v)

/-- Gram-discriminant form of the dual quaternion Cauchy–Schwarz inequality:
`dualQuatInner u v * dualQuatInner v u` equals `((dualQuatAbs (dualQuatInner u v) ^ 2 : ℝ[ε]) :
ℍ[ℝ[ε]])`, and `0 ≤ dualQuatVecNorm u ^ 2 * dualQuatVecNorm v ^ 2 - (dualQuatInner u v *
dualQuatInner v u).re`. -/
theorem sub_mul_dualQuatInner_nonneg {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner u v * dualQuatInner v u =
        ((dualQuatAbs (dualQuatInner u v) ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) ∧
      0 ≤ dualQuatVecNorm u ^ 2 * dualQuatVecNorm v ^ 2 -
        (dualQuatInner u v * dualQuatInner v u).re := by
  have hprod : dualQuatInner u v * dualQuatInner v u =
      ((dualQuatAbs (dualQuatInner u v) ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
    rw [← star_dualQuatInner v u, mul_star_self_eq_coe_sq_dualQuatAbs]
  refine ⟨hprod, ?_⟩
  rw [hprod, Quaternion.re_coe]
  by_cases hv : IsAppreciableVec v
  · obtain ⟨_, hpos, happ⟩ := sq_dualQuatVecNorm_pos_and_isAppreciable hv
    let c : ℝ[ε] := dualQuatVecNorm v ^ 2
    let cinv : ℝ[ε] := Ring.inverse c
    let q : ℍ[ℝ[ε]] := dualQuatInner u v
    let lam : ℍ[ℝ[ε]] := (cinv : ℍ[ℝ[ε]]) * q
    have hstar_lam : star lam = star q * (cinv : ℍ[ℝ[ε]]) := by
      dsimp [lam]; rw [dq_star_mul_local, Quaternion.star_coe]
    have hterm1 : star lam * q = ((cinv * dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
      rw [hstar_lam, ← coe_dualNumber_commutes cinv (star q), mul_assoc,
        star_mul_self_eq_coe_sq_dualQuatAbs, ← Quaternion.coe_mul]
    have hterm2 : dualQuatInner v u * lam = ((cinv * dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
      dsimp [lam]; rw [← star_dualQuatInner v u, ← mul_assoc, ← hstar_lam, hterm1]
    have hterm3 : star lam * (dualQuatInner v v * lam) =
        ((cinv * dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
      have hcv : (c : ℍ[ℝ[ε]]) * lam = q := by
        dsimp [lam]; rw [← mul_assoc, ← Quaternion.coe_mul,
          DualNumber.mul_ringInverse_of_isAppreciable happ, Quaternion.coe_one, one_mul]
      rw [dualQuatInner_self_eq_coe_sq_dualQuatVecNorm v, hcv, hterm1]
    have hexp : (dualQuatInner (u - fun i ↦ v i * lam) (u - fun i ↦ v i * lam)).re =
        dualQuatVecNorm u ^ 2 - cinv * dualQuatAbs q ^ 2 := by
      have h1 : dualQuatInner (u - fun i ↦ v i * lam) (u - fun i ↦ v i * lam) =
          ((dualQuatVecNorm u ^ 2 - cinv * dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
        simp only [dualQuatInner_sub_left, dualQuatInner_sub_right, dualQuatInner_smul_left_op,
          dualQuatInner_smul_right_op, mul_sub]
        change dualQuatInner u u - dualQuatInner v u * lam -
            (star lam * q - star lam * (dualQuatInner v v * lam)) = _
        rw [dualQuatInner_self_eq_coe_sq_dualQuatVecNorm u, hterm1, hterm2, hterm3,
          sub_self, sub_zero, ← Quaternion.coe_sub]
      rw [h1, Quaternion.re_coe]
    have hnn_proj : 0 ≤ dualQuatVecNorm u ^ 2 - cinv * dualQuatAbs q ^ 2 := by
      rw [← hexp, ← sq_dualQuatVecNorm_eq_re_dualQuatInner]; exact DualNumber.sq_nonneg _
    have hmul := DualNumber.mul_nonneg hnn_proj hpos.le
    have hsimp : (dualQuatVecNorm u ^ 2 - cinv * dualQuatAbs q ^ 2) * c =
        dualQuatVecNorm u ^ 2 * c - dualQuatAbs q ^ 2 := by
      calc _ = dualQuatVecNorm u ^ 2 * c - (cinv * c) * dualQuatAbs q ^ 2 := by ring
        _ = _ := by rw [DualNumber.ringInverse_mul_of_isAppreciable happ, one_mul]
    rwa [hsimp] at hmul
  · have hv' : IsInfinitesimalVec v := not_not.mp hv
    have hinner_inf : IsInfinitesimal (dualQuatInner u v) := by
      rw [isInfinitesimal_iff, dualSt_dualQuatInner, isInfinitesimalVec_iff.mp hv',
        quatVecInner_zero_right]
    rw [sq_eq_zero_of_fst_eq_zero (fst_snd_of_eq (dualQuatVecNorm_of_isInfinitesimalVec hv')).1,
      mul_zero, sq_eq_zero_of_fst_eq_zero (fst_snd_of_eq (dualQuatAbs_of_isInfinitesimal
        hinner_inf)).1, sub_zero]

/-- Nonnegativity of `dualQuatVecNorm u ^ 2 * dualQuatVecNorm v ^ 2 -
dualQuatAbs (dualQuatInner u v) ^ 2` in `ℝ[ε]`. -/
theorem sub_sq_dualQuatAbs_dualQuatInner_nonneg {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    0 ≤ dualQuatVecNorm u ^ 2 * dualQuatVecNorm v ^ 2 - dualQuatAbs (dualQuatInner u v) ^ 2 := by
  obtain ⟨hprod, hnn⟩ := sub_mul_dualQuatInner_nonneg u v
  rwa [hprod, Quaternion.re_coe] at hnn

/-- Squared Cauchy–Schwarz inequality `dualQuatAbs (dualQuatInner u v) ^ 2 ≤
dualQuatVecNorm u ^ 2 * dualQuatVecNorm v ^ 2` for all `u, v : Fin m → ℍ[ℝ[ε]]`. -/
theorem sq_dualQuatAbs_dualQuatInner_le {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatAbs (dualQuatInner u v) ^ 2 ≤ dualQuatVecNorm u ^ 2 * dualQuatVecNorm v ^ 2 :=
  sub_nonneg.mp (sub_sq_dualQuatAbs_dualQuatInner_nonneg u v)

/-- **Cauchy–Schwarz inequality on `Fin m → ℍ[ℝ[ε]]`**:
`dualQuatAbs (dualQuatInner u v) ≤ dualQuatVecNorm u * dualQuatVecNorm v` for all dual quaternion
vectors `u, v`. -/
theorem dualQuatAbs_dualQuatInner_le {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatAbs (dualQuatInner u v) ≤ dualQuatVecNorm u * dualQuatVecNorm v := by
  by_cases hu : IsAppreciableVec u
  · by_cases hv : IsAppreciableVec v
    · by_cases hst0 : quatVecInner (dualVecSt u) (dualVecSt v) = 0
      · have hinf : IsInfinitesimal (dualQuatInner u v) := by
          rw [isInfinitesimal_iff, dualSt_dualQuatInner, hst0]
        exact (DualNumber.lt_of_fst_lt (by
          rw [(fst_snd_of_eq (dualQuatAbs_of_isInfinitesimal hinf)).1, TrivSqZeroExt.fst_mul]
          exact mul_pos (fst_dualQuatVecNorm_pos hu) (fst_dualQuatVecNorm_pos hv))).le
      · have habs_app : DualNumber.IsAppreciable (dualQuatAbs (dualQuatInner u v)) :=
          (isAppreciable_dualQuatAbs_iff _).mpr (by rwa [isAppreciable_iff, dualSt_dualQuatInner])
        obtain ⟨hsq_pos, hsq_app⟩ := fst_pos_iff_pos_and_isAppreciable.mp (by
          rw [TrivSqZeroExt.fst_pow]
          exact sq_pos_of_pos (fst_pos_of_nonneg_of_isAppreciable (dualQuatAbs_nonneg _) habs_app) :
          0 < (dualQuatAbs (dualQuatInner u v) ^ 2).fst)
        have hprod_app : DualNumber.IsAppreciable (dualQuatVecNorm u * dualQuatVecNorm v) :=
          DualNumber.isAppreciable_iff.mpr (by
            rw [TrivSqZeroExt.fst_mul]
            exact mul_ne_zero (fst_dualQuatVecNorm_pos hu).ne' (fst_dualQuatVecNorm_pos hv).ne')
        have hsqrt := dualSqrt_sub_nonneg_of_sub_nonneg hsq_pos hsq_app (by
          rw [mul_pow]; exact sub_sq_dualQuatAbs_dualQuatInner_nonneg u v :
          0 ≤ (dualQuatVecNorm u * dualQuatVecNorm v) ^ 2 - dualQuatAbs (dualQuatInner u v) ^ 2)
        rw [DualNumber.dualSqrt_sq_eq_dualAbs hprod_app, DualNumber.dualSqrt_sq_eq_dualAbs habs_app,
          DualNumber.dualAbs_eq_self.mp
            (DualNumber.mul_nonneg (dualQuatVecNorm_nonneg u) (dualQuatVecNorm_nonneg v)),
          DualNumber.dualAbs_eq_self.mp (dualQuatAbs_nonneg _)] at hsqrt
        exact sub_nonneg.mp hsqrt
    · exact dualQuatAbs_dualQuatInner_le_of_appreciable_infinitesimal hu (not_not.mp hv)
  · have hu' : IsInfinitesimalVec u := not_not.mp hu
    by_cases hv : IsAppreciableVec v
    · rw [← star_dualQuatInner u v, dualQuatAbs_star, mul_comm]
      exact dualQuatAbs_dualQuatInner_le_of_appreciable_infinitesimal hv hu'
    · rw [dualQuatInner_eq_zero_of_infinitesimal hu' (not_not.mp hv), dualQuatAbs_zero]
      exact DualNumber.mul_nonneg (dualQuatVecNorm_nonneg u) (dualQuatVecNorm_nonneg v)

/-- Nonnegative-cone formulation of the dual quaternion Cauchy–Schwarz inequality:
`0 ≤ dualQuatVecNorm u * dualQuatVecNorm v - dualQuatAbs (dualQuatInner u v)`. -/
theorem sub_dualQuatAbs_dualQuatInner_nonneg {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    0 ≤ dualQuatVecNorm u * dualQuatVecNorm v - dualQuatAbs (dualQuatInner u v) :=
  sub_nonneg.mpr (dualQuatAbs_dualQuatInner_le u v)

/-! ### 2. Dual quaternion singular value decomposition and rank counts -/

private theorem quatRank_eq_divRingRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    M.quatRank = M.divRingRank := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, V, hUV⟩ := M.exists_eq_mul_fin_divRingRank
    exact Matrix.quatRank_le_of_eq_mul U V hUV
  · obtain ⟨P, Q, hPQ⟩ := M.exists_mul_eq_of_quatRank
    nth_rw 1 [hPQ]
    exact (Matrix.divRingRank_mul_le_left P Q).trans
      ((Matrix.divRingRank_le_card_cols P).trans (by simp))

private theorem lt_card_filter_iff_of_downward {p : ℕ} (P : Fin p → Prop) [DecidablePred P]
    (hdown : ∀ i j : Fin p, i ≤ j → P j → P i) :
    (Finset.univ.filter P).card ≤ p ∧
      ∀ i : Fin p, i.1 < (Finset.univ.filter P).card ↔ P i := by
  refine ⟨(Finset.card_filter_le Finset.univ P).trans (by simp),
    fun i ↦ ⟨fun hlt ↦ by_contra fun hni ↦ ?_, fun hi ↦ ?_⟩⟩
  · have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun j hj ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hij ↦ hni (hdown i j hij (Finset.mem_filter.mp hj).2))
    have hle : (Finset.univ.filter P).card ≤ i.1 := by simpa using Finset.card_le_card hsub
    omega
  · have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdown j i (Finset.mem_Iic.mp hj) hi⟩
    have hle : i.1 + 1 ≤ (Finset.univ.filter P).card := by simpa using Finset.card_le_card hsub
    omega

private theorem isUnit_of_mem_unitary_quatDual {m : ℕ} {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])) : IsUnit U :=
  ⟨⟨U, Uᴴ, by simpa [Matrix.star_eq_conjTranspose] using hU.2,
    by simpa [Matrix.star_eq_conjTranspose] using hU.1⟩, rfl⟩

private theorem isInfinitesimal_of_pos_coe_mul_eq_zero {d : ℝ[ε]} {q : ℍ[ℝ[ε]]}
    (hd : 0 < d) (hmul : (d : ℍ[ℝ[ε]]) * q = 0) : IsInfinitesimal q := by
  rw [isInfinitesimal_iff]
  rcases DualNumber.pos_iff.mp hd with hfst | ⟨hfst0, hsnd⟩
  · have h := congrArg dualSt hmul
    rw [dualSt_mul, dualSt_coe_dualNumber, dualSt_zero, Quaternion.coe_mul_eq_smul,
      smul_eq_zero] at h
    exact h.resolve_left hfst.ne'
  · have h := congrArg dualInf hmul
    rw [dualInf_mul, dualSt_coe_dualNumber, dualInf_coe_dualNumber, hfst0,
      Quaternion.coe_zero, zero_mul, zero_add, dualInf_zero, Quaternion.coe_mul_eq_smul,
      smul_eq_zero] at h
    exact h.resolve_left hsnd.ne'

/-- The number of appreciable singular values of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` equals
`dualQuatRank A`. -/
theorem card_isAppreciable_dualQuatSingularValue_eq_dualQuatRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (Finset.univ.filter fun i : Fin (min m n) ↦
      DualNumber.IsAppreciable (A.dualQuatSingularValue i)).card = dualQuatRank A := by
  classical
  have hiff : ∀ i : Fin (min m n), DualNumber.IsAppreciable (A.dualQuatSingularValue i) ↔
      0 < A.quatDualFst.quatSingularValue i.1 := fun i ↦ by
    rw [← A.fst_dualQuatSingularValue_eq_quatSingularValue i]
    exact ⟨fst_pos_of_nonneg_of_isAppreciable (A.dualQuatSingularValue_nonneg i),
      fun h ↦ DualNumber.isAppreciable_iff.mpr h.ne'⟩
  rw [Finset.filter_congr (fun i _ ↦ hiff i),
    ← Matrix.quatRank_eq_card_pos_quatSingularValue A.quatDualFst,
    quatRank_eq_divRingRank, dualQuatRank_eq_divRingRank_quatDualFst]

/-- The number of strictly positive singular values of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`
equals `dualQuatWeakRank A`. -/
theorem card_pos_dualQuatSingularValue_eq_dualQuatWeakRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (Finset.univ.filter fun i : Fin (min m n) ↦
      0 < A.dualQuatSingularValue i).card = dualQuatWeakRank A := by
  classical
  let σ : Fin (min m n) → ℝ[ε] := A.dualQuatSingularValue
  let t : ℕ := (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < σ i).card
  obtain ⟨ht_min, hlt_t⟩ := lt_card_filter_iff_of_downward (fun i : Fin (min m n) ↦ 0 < σ i)
    (fun i j hij hj ↦ lt_of_lt_of_le hj (A.dualQuatSingularValue_antitone hij))
  have ht_m : t ≤ m := ht_min.trans (min_le_left m n)
  have ht_n : t ≤ n := ht_min.trans (min_le_right m n)
  obtain ⟨U, V, hU, hV, hA⟩ := A.exists_unitary_eq_rectDiagonal_dualQuatSingularValue
  let D : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]]))
  change t = dualQuatWeakRank A
  rw [show A = U * (D * Vᴴ) by rw [hA, Matrix.mul_assoc],
    dualQuatWeakRank_mul_of_isUnit_left (isUnit_of_mem_unitary_quatDual hU)]
  let W : Matrix (Fin t) (Fin n) ℍ[ℝ[ε]] :=
    Matrix.of fun k j ↦ (Vᴴ) ⟨k.1, lt_of_lt_of_le k.2 ht_n⟩ j
  let Qt : Matrix (Fin t) (Fin n) ℍ[ℝ[ε]] :=
    Matrix.of fun k j ↦ (σ ⟨k.1, lt_of_lt_of_le k.2 ht_min⟩ : ℍ[ℝ[ε]]) * W k j
  have hDV_apply : ∀ (i : Fin m) (j : Fin n),
      (D * Vᴴ) i j = if hi : i.1 < t then Qt ⟨i.1, hi⟩ j else 0 := fun i j ↦ by
    rw [Matrix.rectDiagonal_mul_apply]
    by_cases hi : i.1 < t
    · rw [dite_eq_left ⟨lt_of_lt_of_le hi ht_n, lt_of_lt_of_le hi ht_min⟩, dite_eq_left hi]; rfl
    · rw [dite_eq_right hi]
      by_cases hcond : i.1 < n ∧ i.1 < min m n
      · rw [dite_eq_left hcond, le_antisymm (not_lt.mp (mt (hlt_t ⟨i.1, hcond.2⟩).mpr hi))
          (A.dualQuatSingularValue_nonneg _), Quaternion.coe_zero, zero_mul]
      · rw [dite_eq_right hcond]
  have hmulVec_iff : ∀ (s : Finset (Fin n)) (x : Fin s.card → ℍ[ℝ[ε]]),
      (D * Vᴴ).submatrix id (s.orderEmbOfFin rfl) *ᵥ x = 0 ↔
        Qt.submatrix id (s.orderEmbOfFin rfl) *ᵥ x = 0 := fun s x ↦
    ⟨fun h ↦ funext fun k ↦ by
        simpa [Matrix.mulVec, dotProduct, hDV_apply, k.2] using
          congrFun h ⟨k.1, lt_of_lt_of_le k.2 ht_m⟩,
     fun h ↦ funext fun i ↦ by
        by_cases hi : i.1 < t
        · simpa [Matrix.mulVec, dotProduct, hDV_apply, hi] using congrFun h ⟨i.1, hi⟩
        · simp [Matrix.mulVec, dotProduct, hDV_apply, hi]⟩
  apply le_antisymm
  · have hV₀_mul : V.quatDualFstᴴ * V.quatDualFst = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (((Matrix.mem_unitary_quatDual_iff V).mp hV).1).1
    have hW₀_apply : ∀ (k : Fin t) (j : Fin n),
        W.quatDualFst k j = star (V.quatDualFst j ⟨k.1, lt_of_lt_of_le k.2 ht_n⟩) := fun k j ↦ by
      rw [quatDualFst_apply_eq_dualSt, quatDualFst_apply_eq_dualSt]
      exact dualSt_star (V j ⟨k.1, lt_of_lt_of_le k.2 ht_n⟩)
    have hW₀_mul : W.quatDualFst * (W.quatDualFst)ᴴ = 1 := Matrix.ext fun k₁ k₂ ↦ by
      have hk := congr_fun₂ hV₀_mul ⟨k₁.1, lt_of_lt_of_le k₁.2 ht_n⟩
        ⟨k₂.1, lt_of_lt_of_le k₂.2 ht_n⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] at hk
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hW₀_apply, star_star,
        Matrix.one_apply, Fin.ext_iff]
      exact hk
    have hW₀_rk : W.quatDualFst.divRingRank = t := le_antisymm
      (by simpa using Matrix.divRingRank_le_card_rows W.quatDualFst)
      (by have h1 := Matrix.divRingRank_mul_le_left W.quatDualFst W.quatDualFstᴴ
          rwa [hW₀_mul, Matrix.divRingRank_one, Fintype.card_fin] at h1)
    obtain ⟨s, hs_card, hs_li⟩ :=
      Matrix.exists_linearIndependent_cols_card_eq_divRingRank W.quatDualFst
    rw [hW₀_rk] at hs_card
    let e : Fin t ≃ Fin s.card := finCongr hs_card.symm
    let C : Matrix (Fin t) (Fin t) ℍ[ℝ[ε]] := W.submatrix id (s.orderEmbOfFin rfl ∘ e)
    have hC_unit : IsUnit C := by
      rw [isUnit_quatDual_iff_isUnit_quatDualFst, Matrix.isUnit_iff_divRingRank_eq,
        Fintype.card_fin, ← isQuatRightLinIndep_cols_iff_divRingRank_eq,
        isQuatRightLinIndep_iff_linearIndependent]
      let es : Fin t ≃ s := e.trans (s.orderIsoOfFin rfl).toEquiv
      have hcol : (fun j : Fin t ↦ fun k : Fin t ↦ C.quatDualFst k j) =
          (fun j : s ↦ W.quatDualFst.col j) ∘ es := by funext j k; simp [C, es, Matrix.col_apply]
      rw [hcol]; exact hs_li.comp es es.injective
    have hs_weak : IsDualQuatWeaklyRightLinIndep
        (fun k i ↦ (D * Vᴴ) i (s.orderEmbOfFin rfl k)) := by
      change IsDualQuatWeaklyRightLinIndep
        (fun k i ↦ (D * Vᴴ).submatrix id (s.orderEmbOfFin rfl) i k)
      rw [isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec]
      intro x hx; rw [hmulVec_iff] at hx
      let x' : Fin t → ℍ[ℝ[ε]] := x ∘ e
      have hCx' : IsInfinitesimalVec (C *ᵥ x') := isInfinitesimalVec_iff_forall.mpr fun k ↦ by
        have hk0 : (σ ⟨k.1, lt_of_lt_of_le k.2 ht_min⟩ : ℍ[ℝ[ε]]) * (C *ᵥ x') k = 0 := by
          have hk := congrFun hx k; rw [Pi.zero_apply] at hk; rw [← hk]
          simp only [Qt, C, x', Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.mulVec,
            dotProduct, Function.comp_apply, mul_assoc, ← Finset.mul_sum]
          exact congrArg _ (e.sum_comp (fun r ↦ W k (s.orderEmbOfFin rfl r) * x r))
        exact isInfinitesimal_of_pos_coe_mul_eq_zero ((hlt_t _).mp k.2) hk0
      have hx'_inf := (isInfinitesimalVec_mulVec_iff_of_isUnit hC_unit x').mp hCx'
      exact isInfinitesimalVec_iff_forall.mpr fun r ↦ by
        simpa [x'] using isInfinitesimalVec_iff_forall.mp hx'_inf (e.symm r)
    rw [dualQuatWeakRank_def, ← hs_card]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_weak⟩)
  · rw [dualQuatWeakRank_def]; refine Finset.sup_le fun s hs ↦ by_contra fun hgt ↦ ?_
    push Not at hgt
    have hw : IsDualQuatWeaklyRightLinIndep
        (fun k i ↦ (D * Vᴴ).submatrix id (s.orderEmbOfFin rfl) i k) :=
      (Finset.mem_filter.mp hs).2
    rw [isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec] at hw
    obtain ⟨x, hx_app, hQx⟩ :=
      exists_isAppreciableVec_mulVec_eq_zero_of_lt (Qt.submatrix id (s.orderEmbOfFin rfl)) hgt
    exact (isAppreciableVec_iff.mp hx_app)
      (isInfinitesimalVec_iff.mp (hw x ((hmulVec_iff s x).mpr hQx)))

/-- **Singular value decomposition of dual quaternion matrices**: every
`A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` factors as
`A = U * Matrix.rectDiagonal m n (fun i ↦ (A.dualQuatSingularValue i : ℍ[ℝ[ε]])) * Vᴴ`
with `U, V` unitary, `r = dualQuatRank A`, `t = dualQuatWeakRank A`, `r ≤ t ≤ min m n`,
where the first `r` singular values are positive appreciable, the next `t - r` are positive
infinitesimal, the remaining singular values are `0`, and `A.dualQuatSingularValue` is unique. -/
theorem exists_svd_dualQuat_partitioned {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (r t : ℕ),
      U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      r = dualQuatRank A ∧ t = dualQuatWeakRank A ∧ r ≤ t ∧ t ≤ min m n ∧
      A = U * Matrix.rectDiagonal m n (fun i ↦ (A.dualQuatSingularValue i : ℍ[ℝ[ε]])) * Vᴴ ∧
      Antitone A.dualQuatSingularValue ∧ (∀ i, 0 ≤ A.dualQuatSingularValue i) ∧
      (∀ i : Fin (min m n), i.1 < r ↔
        0 < A.dualQuatSingularValue i ∧ DualNumber.IsAppreciable (A.dualQuatSingularValue i)) ∧
      (∀ i : Fin (min m n), r ≤ i.1 ∧ i.1 < t ↔
        0 < A.dualQuatSingularValue i ∧ DualNumber.IsInfinitesimal (A.dualQuatSingularValue i)) ∧
      (∀ i : Fin (min m n), t ≤ i.1 ↔ A.dualQuatSingularValue i = 0) ∧
      (∀ (U' : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (V' : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
          (σ' : Fin (min m n) → ℝ[ε]),
        U' ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) →
        V' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) → Antitone σ' → (∀ i, 0 ≤ σ' i) →
        A = U' * Matrix.rectDiagonal m n (fun i ↦ (σ' i : ℍ[ℝ[ε]])) * V'ᴴ →
        σ' = A.dualQuatSingularValue) := by
  classical
  let σ : Fin (min m n) → ℝ[ε] := A.dualQuatSingularValue
  let r : ℕ := (Finset.univ.filter fun i : Fin (min m n) ↦ DualNumber.IsAppreciable (σ i)).card
  let t : ℕ := (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < σ i).card
  have happ_iff : ∀ i : Fin (min m n),
      DualNumber.IsAppreciable (σ i) ↔ 0 < σ i ∧ DualNumber.IsAppreciable (σ i) := fun i ↦
    ⟨fun ha ↦ fst_pos_iff_pos_and_isAppreciable.mp
        (fst_pos_of_nonneg_of_isAppreciable (A.dualQuatSingularValue_nonneg i) ha), And.right⟩
  obtain ⟨_, hlt_r⟩ := lt_card_filter_iff_of_downward
    (fun i : Fin (min m n) ↦ DualNumber.IsAppreciable (σ i))
    (fun i j hij hj ↦ (fst_pos_iff_pos_and_isAppreciable.mp
      (lt_of_lt_of_le (fst_pos_iff_pos_and_isAppreciable.mpr ((happ_iff j).mp hj))
        (DualNumber.fst_mono (A.dualQuatSingularValue_antitone hij)))).2)
  obtain ⟨ht_min, hlt_t⟩ := lt_card_filter_iff_of_downward (fun i : Fin (min m n) ↦ 0 < σ i)
    (fun i j hij hj ↦ lt_of_lt_of_le hj (A.dualQuatSingularValue_antitone hij))
  have hrt : r ≤ t := Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((happ_iff i).mp (Finset.mem_filter.mp hi).2).1⟩
  obtain ⟨U, V, hU, hV, hA⟩ := A.exists_unitary_eq_rectDiagonal_dualQuatSingularValue
  refine ⟨U, V, r, t, hU, hV, card_isAppreciable_dualQuatSingularValue_eq_dualQuatRank A,
    card_pos_dualQuatSingularValue_eq_dualQuatWeakRank A, hrt, ht_min, hA,
    A.dualQuatSingularValue_antitone, A.dualQuatSingularValue_nonneg,
    fun i ↦ (hlt_r i).trans (happ_iff i), fun i ↦ ?_, fun i ↦ ?_,
    fun U' V' σ' hU' hV' hanti' hnn' hA' ↦
      (A.dualQuatSingularValue_eq_of_ordered_svd hU' hV' hanti' hnn' hA').symm⟩
  · rw [← not_lt, hlt_r i, hlt_t i, DualNumber.not_isInfinitesimal_iff_isAppreciable.symm,
      not_not, and_comm]
  · rw [← not_lt, hlt_t i]
    exact ⟨fun hnlt ↦ le_antisymm (not_lt.mp hnlt) (A.dualQuatSingularValue_nonneg i),
      fun h0 ↦ by dsimp [σ]; rw [h0]; exact lt_irrefl 0⟩

/-! ### 3. Full column rank and full weak column rank singular value criteria -/

private theorem exists_isUnit_mul_eq_rectDiagonal_dualQuatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]),
      IsUnit B ∧ IsUnit C ∧
      B * A * C = Matrix.rectDiagonal m n (fun i ↦ (A.dualQuatSingularValue i : ℍ[ℝ[ε]])) := by
  obtain ⟨U, V, hU, hV, hA⟩ := A.exists_unitary_eq_rectDiagonal_dualQuatSingularValue
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hVHV : Vᴴ * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV.1
  have hUH_mem : Uᴴ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  refine ⟨Uᴴ, V, isUnit_of_mem_unitary_quatDual hUH_mem, isUnit_of_mem_unitary_quatDual hV, ?_⟩
  nth_rw 1 [hA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul, hVHV, Matrix.mul_one]

/-- A rectangular dual quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` has full column
rank `dualQuatRank A = n` if and only if `n ≤ m` and every singular value of `A` is appreciable,
established via nonsingular equivalence of homogeneous linear systems. -/
theorem dualQuatRank_eq_cols_iff_isAppreciable_dualQuatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank A = n ↔
      n ≤ m ∧ ∀ i : Fin (min m n), DualNumber.IsAppreciable (A.dualQuatSingularValue i) := by
  obtain ⟨B, C, hB, hC, hBAC⟩ := exists_isUnit_mul_eq_rectDiagonal_dualQuatSingularValue A
  let σ : Fin (min m n) → ℝ[ε] := A.dualQuatSingularValue
  let D : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]]))
  have hhom_iff : (∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0) ↔
      (∀ y : Fin n → ℍ[ℝ[ε]], D *ᵥ y = 0 → y = 0) := by
    rw [show D = B * A * C from hBAC.symm, mulVec_eq_zero_iff_eq_zero_iff_of_isUnit A hB hC]
  refine ⟨fun hrank ↦ ⟨(hrank ▸ dualQuatRank_le_min A).trans (min_le_left m n), fun i ↦ ?_⟩,
    fun ⟨hnm, happ⟩ ↦ ?_⟩
  · have hinj := hhom_iff.mp (dualQuatRank_eq_cols_iff.mp hrank)
    rw [DualNumber.isAppreciable_iff]; intro hfst0
    let j₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩
    let y : Fin n → ℍ[ℝ[ε]] := Pi.single j₀ ((ε : ℝ[ε]) : ℍ[ℝ[ε]])
    have hDy : D *ᵥ y = 0 := funext fun r ↦ by
      rw [Pi.zero_apply]; dsimp [D, y]; rw [Matrix.rectDiagonal_mulVec_apply]
      split_ifs with hr
      · by_cases hrj : (⟨r.1, hr.2⟩ : Fin n) = j₀
        · have hri : (⟨r.1, hr.1⟩ : Fin (min m n)) = i :=
            Fin.ext (congrArg (Fin.val : Fin n → ℕ) hrj)
          have hmul0 : σ i * (ε : ℝ[ε]) = 0 := by
            apply TrivSqZeroExt.ext <;> [simp; (rw [DualNumber.snd_mul, hfst0]; simp)]
          rw [hrj, Pi.single_eq_same, ← Quaternion.coe_mul, hri, hmul0, Quaternion.coe_zero]
        · rw [Pi.single_eq_of_ne hrj, mul_zero]
      · rfl
    have hy0 := congrArg dualInf (congrFun (hinj y hDy) j₀)
    simp [y, dualInf_coe_dualNumber] at hy0
  · rw [dualQuatRank_eq_cols_iff, hhom_iff]; intro y hDy; funext j
    let i₀ : Fin (min m n) := ⟨j.1, lt_min (lt_of_lt_of_le j.2 hnm) j.2⟩
    have hr := congrFun hDy ⟨j.1, lt_of_lt_of_le j.2 hnm⟩
    rw [Pi.zero_apply, Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨i₀.2, j.2⟩] at hr
    have hcoe_app : IsAppreciable (σ i₀ : ℍ[ℝ[ε]]) := by
      rw [isAppreciable_iff, dualSt_coe_dualNumber]
      exact mt Quaternion.coe_inj.mp (DualNumber.isAppreciable_iff.mp (happ i₀))
    have hcancel := congrArg (Ring.inverse (σ i₀ : ℍ[ℝ[ε]]) * ·) hr
    rwa [← mul_assoc, ringInverse_mul_dualQuat_of_isAppreciable hcoe_app, one_mul, mul_zero]
      at hcancel

/-- If `dualQuatRank A = n` for `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, then `n ≤ m` and every
singular value `A.dualQuatSingularValue i` is positive and appreciable. -/
theorem isAppreciable_dualQuatSingularValue_of_dualQuatRank_eq_cols {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (hA : dualQuatRank A = n) :
    n ≤ m ∧ ∀ i : Fin (min m n),
      0 < A.dualQuatSingularValue i ∧ DualNumber.IsAppreciable (A.dualQuatSingularValue i) := by
  obtain ⟨hnm, happ⟩ := (dualQuatRank_eq_cols_iff_isAppreciable_dualQuatSingularValue A).mp hA
  exact ⟨hnm, fun i ↦ fst_pos_iff_pos_and_isAppreciable.mp
    (fst_pos_of_nonneg_of_isAppreciable (A.dualQuatSingularValue_nonneg i) (happ i))⟩

/-- A rectangular dual quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` has full weak column
rank `dualQuatWeakRank A = n` if and only if `n ≤ m` and every singular value of `A` is strictly
positive, established via nonsingular equivalence of infinitesimal solution sets. -/
theorem dualQuatWeakRank_eq_cols_iff_pos_dualQuatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatWeakRank A = n ↔
      n ≤ m ∧ ∀ i : Fin (min m n), 0 < A.dualQuatSingularValue i := by
  obtain ⟨B, C, hB, hC, hBAC⟩ := exists_isUnit_mul_eq_rectDiagonal_dualQuatSingularValue A
  let σ : Fin (min m n) → ℝ[ε] := A.dualQuatSingularValue
  let D : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]]))
  have hweak_iff : (∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → IsInfinitesimalVec x) ↔
      (∀ y : Fin n → ℍ[ℝ[ε]], D *ᵥ y = 0 → IsInfinitesimalVec y) := by
    rw [show D = B * A * C from hBAC.symm, mulVec_isInfinitesimalVec_iff_of_isUnit A hB hC]
  refine ⟨fun hwrank ↦ ⟨(hwrank ▸ dualQuatWeakRank_le_min A).trans (min_le_left m n),
      fun i ↦ lt_of_le_of_ne (A.dualQuatSingularValue_nonneg i) fun h0 ↦ ?_⟩,
    fun ⟨hnm, hpos⟩ ↦ ?_⟩
  · have hinf_sol := hweak_iff.mp (dualQuatWeakRank_eq_cols_iff.mp hwrank)
    let j₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩
    let y : Fin n → ℍ[ℝ[ε]] := Pi.single j₀ 1
    have hDy : D *ᵥ y = 0 := funext fun r ↦ by
      rw [Pi.zero_apply]; dsimp [D, y, σ]; rw [Matrix.rectDiagonal_mulVec_apply]
      split_ifs with hr
      · by_cases hrj : (⟨r.1, hr.2⟩ : Fin n) = j₀
        · have hri : (⟨r.1, hr.1⟩ : Fin (min m n)) = i :=
            Fin.ext (congrArg (Fin.val : Fin n → ℕ) hrj)
          rw [hrj, hri, ← h0, Quaternion.coe_zero, zero_mul]
        · rw [Pi.single_eq_of_ne hrj, mul_zero]
      · rfl
    have hy_st := congrFun (isInfinitesimalVec_iff.mp (hinf_sol y hDy)) j₀
    simp [y] at hy_st
  · rw [dualQuatWeakRank_eq_cols_iff, hweak_iff]
    intro y hDy; rw [isInfinitesimalVec_iff_forall]; intro j
    let i₀ : Fin (min m n) := ⟨j.1, lt_min (lt_of_lt_of_le j.2 hnm) j.2⟩
    have hr := congrFun hDy ⟨j.1, lt_of_lt_of_le j.2 hnm⟩
    rw [Pi.zero_apply, Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨i₀.2, j.2⟩] at hr
    exact isInfinitesimal_of_pos_coe_mul_eq_zero (hpos i₀) hr

/-- If `dualQuatWeakRank A = n` for `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, then `n ≤ m` and every
singular value `A.dualQuatSingularValue i` is nonzero and strictly positive. -/
theorem pos_dualQuatSingularValue_of_dualQuatWeakRank_eq_cols {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (hA : dualQuatWeakRank A = n) :
    n ≤ m ∧ ∀ i : Fin (min m n),
      A.dualQuatSingularValue i ≠ 0 ∧ 0 < A.dualQuatSingularValue i := by
  obtain ⟨hnm, hpos⟩ := (dualQuatWeakRank_eq_cols_iff_pos_dualQuatSingularValue A).mp hA
  exact ⟨hnm, fun i ↦ ⟨(hpos i).ne', hpos i⟩⟩

/-! ### 4. Hermitian part, polar factorization, and dual quaternion Fan–Hoffman inequality -/

/-- Hermitian part `(2⁻¹ : ℝ) • (Aᴴ + A)` of a square dual quaternion matrix `A`. -/
noncomputable def hermitianPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := (2⁻¹ : ℝ) • (Aᴴ + A)

/-- Definitional formula for `hermitianPart`. -/
theorem hermitianPart_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    hermitianPart A = (2⁻¹ : ℝ) • (Aᴴ + A) := (rfl)

/-- Entrywise formula for `hermitianPart`. -/
@[simp, grind =] theorem hermitianPart_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (i j : Fin m) :
    hermitianPart A i j = (2⁻¹ : ℝ) • (star (A j i) + A i j) := by rw [hermitianPart_def]; rfl

private theorem dq_star_smul_real (r : ℝ) (q : ℍ[ℝ[ε]]) : star (r • q) = r • star q := by
  ext <;> simp
private theorem dq_star_add_local (a b : ℍ[ℝ[ε]]) : star (a + b) = star a + star b := by
  ext <;> simp
private theorem dq_smul_real_mul (r : ℝ) (a b : ℍ[ℝ[ε]]) : (r • a) * b = r • (a * b) := by
  ext <;> simp
private theorem dq_mul_smul_real (r : ℝ) (a b : ℍ[ℝ[ε]]) : a * (r • b) = r • (a * b) := by
  ext <;> simp

/-- For every square dual quaternion matrix `A`, `hermitianPart A` is Hermitian. -/
theorem isHermitian_hermitianPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    (hermitianPart A).IsHermitian := Matrix.ext fun i j ↦ by
  rw [Matrix.conjTranspose_apply, hermitianPart_apply, hermitianPart_apply, dq_star_smul_real,
    dq_star_add_local, star_star, add_comm]

/-- Left unitary polar factorization of a square dual quaternion matrix `A`: there exist a unitary
matrix `P` and a Hermitian matrix `Q = V * diag(σ) * Vᴴ` (with `V` unitary and `σ_j =
A.dualQuatSingularValue j`) such that `A = P * Q`. -/
theorem exists_unitary_mul_isHermitian_polar_dualQuat {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    ∃ (P Q V : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]),
      P ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      V ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧ Q.IsHermitian ∧
      Q = V * Matrix.diagonal (fun j : Fin m ↦
        (A.dualQuatSingularValue (Fin.cast (Nat.min_self m).symm j) : ℍ[ℝ[ε]])) * Vᴴ ∧
      A = P * Q := by
  obtain ⟨U, V, hU, hV, hA⟩ := A.exists_unitary_eq_rectDiagonal_dualQuatSingularValue
  let σ : Fin m → ℝ[ε] := fun j ↦ A.dualQuatSingularValue (Fin.cast (Nat.min_self m).symm j)
  let D : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := Matrix.diagonal (fun j ↦ (σ j : ℍ[ℝ[ε]]))
  have hrect_eq : Matrix.rectDiagonal m m (fun i ↦ (A.dualQuatSingularValue i : ℍ[ℝ[ε]])) = D :=
    Matrix.ext fun i j ↦ by
      dsimp [D]; by_cases hij : i = j
      · subst hij; rw [Matrix.rectDiagonal_apply_same m m _ i i rfl (lt_min i.2 i.2),
          Matrix.diagonal_apply_eq]; rfl
      · rw [Matrix.rectDiagonal_apply_ne m m _ (Fin.val_ne_of_ne hij),
          Matrix.diagonal_apply_ne _ hij]
  have hVH_mem : Vᴴ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hV
  have hVHV : Vᴴ * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV.1
  have hQ_herm : (V * D * Vᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (Matrix.isHermitian_diagonal_quatDual σ).eq,
      Matrix.mul_assoc]
  have hPQ : A = (U * Vᴴ) * (V * D * Vᴴ) := by
    calc A = U * D * Vᴴ := by rwa [hrect_eq] at hA
      _ = U * (Vᴴ * V) * D * Vᴴ := by rw [hVHV, Matrix.mul_one]
      _ = (U * Vᴴ) * (V * D * Vᴴ) := by simp only [Matrix.mul_assoc]
  exact ⟨U * Vᴴ, V * D * Vᴴ, V, Submonoid.mul_mem _ hU hVH_mem, hV, hQ_herm, rfl, hPQ⟩

/-- For any square dual quaternion matrix `A` and vector `x : Fin m → ℍ[ℝ[ε]]`, the quadratic form
`x^* (hermitianPart A) x` is a coerced dual number equal to `(dualQuatInner (A *ᵥ x) x).re`. -/
theorem dualQuatInner_hermitianPart_mulVec_self {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (hermitianPart A *ᵥ x) x =
        (((dualQuatInner (A *ᵥ x) x).re : ℝ[ε]) : ℍ[ℝ[ε]]) ∧
      (dualQuatInner (hermitianPart A *ᵥ x) x).re = (dualQuatInner (A *ᵥ x) x).re := by
  have hAH : dualQuatInner (Aᴴ *ᵥ x) x = star (dualQuatInner (A *ᵥ x) x) :=
    (star_dualQuatInner (Aᴴ *ᵥ x) x).symm.trans (congrArg star (dualQuatInner_mulVec A x x).symm)
  have hmulVec : hermitianPart A *ᵥ x = (2⁻¹ : ℝ) • (Aᴴ *ᵥ x + A *ᵥ x) := funext fun i ↦ by
    rw [hermitianPart_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Pi.smul_apply,
      Pi.add_apply, dq_smul_real_mul, add_mul, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hsmul_inner : ∀ (r : ℝ) (u : Fin m → ℍ[ℝ[ε]]),
      (dualQuatInner (r • u) x).re = r • (dualQuatInner u x).re := fun r u ↦ by
    have hre_sum : ∀ f : Fin m → ℍ[ℝ[ε]], (∑ i : Fin m, f i).re = ∑ i : Fin m, (f i).re :=
      fun f ↦ map_sum
        (AddMonoidHom.mk' (QuaternionAlgebra.re : ℍ[ℝ[ε]] → ℝ[ε]) QuaternionAlgebra.re_add)
        f Finset.univ
    rw [dualQuatInner_eq_sum, dualQuatInner_eq_sum, hre_sum, hre_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, dq_mul_smul_real, Quaternion.re_smul]
  have hre : (dualQuatInner (hermitianPart A *ᵥ x) x).re = (dualQuatInner (A *ᵥ x) x).re := by
    rw [hmulVec, hsmul_inner, dualQuatInner_add_left, hAH, Quaternion.re_add, Quaternion.re_star]
    apply TrivSqZeroExt.ext <;> simp <;> ring
  exact ⟨by rw [dualQuatInner_mulVec_self_eq_coe_re_of_isHermitian (isHermitian_hermitianPart A) x,
    hre], hre⟩

/-- For a Hermitian dual quaternion matrix `Q`, `dualQuatVecNorm (Q *ᵥ x) ^ 2 =
(dualQuatInner ((Q ^ 2) *ᵥ x) x).re`. -/
theorem sq_dualQuatVecNorm_mulVec_of_isHermitian {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hQ : Q.IsHermitian) (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatVecNorm (Q *ᵥ x) ^ 2 = (dualQuatInner ((Q ^ 2) *ᵥ x) x).re := by
  symm; rw [pow_two, ← Matrix.mulVec_mulVec, dualQuatInner_mulVec, hQ.eq,
    ← sq_dualQuatVecNorm_eq_re_dualQuatInner]

private theorem dualQuatVecNorm_diagonal_mulVec_le_of_prefix_zero {m : ℕ}
    {σ : Fin m → ℝ[ε]} (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i) (k : Fin m)
    {y : Fin m → ℍ[ℝ[ε]]} (hy_app : IsAppreciableVec y)
    (hy_zero : ∀ i : Fin m, i.1 < k.1 → y i = 0) :
    dualQuatVecNorm (Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ[ε]])) *ᵥ y) ≤
      σ k * dualQuatVecNorm y := by
  let D : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ[ε]]))
  by_cases hσk : DualNumber.IsAppreciable (σ k)
  · have hrhs_fst : 0 < (σ k * dualQuatVecNorm y).fst := by
      rw [TrivSqZeroExt.fst_mul]
      exact mul_pos (fst_pos_of_nonneg_of_isAppreciable (hnn k) hσk)
        (fst_dualQuatVecNorm_pos hy_app)
    by_cases hDy : IsAppreciableVec (D *ᵥ y)
    · have hlhs_app : DualNumber.IsAppreciable (dualQuatVecNorm (D *ᵥ y)) :=
        (isAppreciable_dualQuatVecNorm_iff _).mpr hDy
      have hlhs_sq_fst : 0 < (dualQuatVecNorm (D *ᵥ y) ^ 2).fst := by
        rw [TrivSqZeroExt.fst_pow]; exact sq_pos_of_pos (fst_dualQuatVecNorm_pos hDy)
      have hrhs_app : DualNumber.IsAppreciable (σ k * dualQuatVecNorm y) :=
        (fst_pos_iff_pos_and_isAppreciable.mp hrhs_fst).2
      have hsq_le : dualQuatVecNorm (D *ᵥ y) ^ 2 ≤ (σ k * dualQuatVecNorm y) ^ 2 := by
        rw [← (re_dualQuatInner_diagonal_mulVec σ (D *ᵥ y)).2, mul_pow,
          ← (re_dualQuatInner_diagonal_mulVec σ y).2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hDi : dualQuatAbs ((D *ᵥ y) i) ^ 2 = σ i ^ 2 * dualQuatAbs (y i) ^ 2 := by
          dsimp [D]; rw [Matrix.mulVec_diagonal, dualQuatAbs_mul, dualQuatAbs_coe_dualNumber,
            DualNumber.dualAbs_eq_self.mp (hnn i), mul_pow]
        rw [hDi]
        by_cases hik : i.1 < k.1
        · rw [hy_zero i hik, dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        · exact DualNumber.mul_le_mul_of_nonneg_right
            (DualNumber.sq_le_sq_of_nonneg (hnn i) (hanti (Nat.le_of_not_lt hik)))
            (DualNumber.sq_nonneg _)
      have hmono := DualNumber.dualSqrt_mono hlhs_sq_fst hsq_le
      rwa [DualNumber.dualSqrt_sq_eq_dualAbs hlhs_app, DualNumber.dualSqrt_sq_eq_dualAbs hrhs_app,
        DualNumber.dualAbs_eq_self.mp (dualQuatVecNorm_nonneg _),
        DualNumber.dualAbs_eq_self.mp
          (DualNumber.mul_nonneg (hnn k) (dualQuatVecNorm_nonneg y))] at hmono
    · have hlhs_fst0 :=
        (fst_snd_of_eq (dualQuatVecNorm_of_isInfinitesimalVec (not_not.mp hDy))).1
      exact (DualNumber.lt_of_fst_lt (by rwa [hlhs_fst0])).le
  · have hσk_fst0 : (σ k).fst = 0 := not_not.mp (mt DualNumber.isAppreciable_iff.mpr hσk)
    have hσk_snd_nn : 0 ≤ (σ k).snd :=
      (DualNumber.nonneg_iff.mp (hnn k)).elim (fun h ↦ False.elim (h.ne' hσk_fst0)) And.right
    have hσi_inf : ∀ i : Fin m, k ≤ i →
        (σ i).fst = 0 ∧ 0 ≤ (σ i).snd ∧ (σ i).snd ≤ (σ k).snd := fun i hki ↦ by
      have hi_fst_nn : 0 ≤ (σ i).fst := by simpa using DualNumber.fst_mono (hnn i)
      have hi_fst_le : (σ i).fst ≤ (σ k).fst := DualNumber.fst_mono (hanti hki)
      have hi_fst0 : (σ i).fst = 0 := le_antisymm (by linarith) hi_fst_nn
      exact ⟨hi_fst0,
        (DualNumber.nonneg_iff.mp (hnn i)).elim (fun h ↦ False.elim (h.ne' hi_fst0)) And.right,
        (DualNumber.le_def.mp (hanti hki)).elim (fun h ↦ by linarith) And.right⟩
    have hDy_inf : IsInfinitesimalVec (D *ᵥ y) := isInfinitesimalVec_iff_forall.mpr fun i ↦ by
      rw [isInfinitesimal_iff]; dsimp [D]; rw [Matrix.mulVec_diagonal, dualSt_mul,
        dualSt_coe_dualNumber]
      by_cases hik : i.1 < k.1
      · rw [hy_zero i hik, dualSt_zero, mul_zero]
      · rw [(hσi_inf i (Nat.le_of_not_lt hik)).1, Quaternion.coe_zero, zero_mul]
    obtain ⟨hlhs_fst, hlhs_snd⟩ := fst_snd_of_eq (dualQuatVecNorm_of_isInfinitesimalVec hDy_inf)
    obtain ⟨hy_fst_eq, _⟩ := fst_snd_of_eq (dualQuatVecNorm_of_isAppreciableVec hy_app)
    refine DualNumber.le_def.mpr (Or.inr ⟨by rw [hlhs_fst, TrivSqZeroExt.fst_mul, hσk_fst0,
      zero_mul], ?_⟩)
    rw [hlhs_snd, DualNumber.snd_mul, hσk_fst0, zero_mul, zero_add, hy_fst_eq]
    have hsq_real : quatVecNorm (dualVecInf (D *ᵥ y)) ^ 2 ≤
        ((σ k).snd * quatVecNorm (dualVecSt y)) ^ 2 := by
      rw [sq_quatVecNorm, mul_pow, sq_quatVecNorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hinf_i : dualVecInf (D *ᵥ y) i =
          ((σ i).fst : ℍ[ℝ]) * dualInf (y i) + ((σ i).snd : ℍ[ℝ]) * dualSt (y i) := by
        rw [dualVecInf_apply]; dsimp [D]
        rw [Matrix.mulVec_diagonal, dualInf_mul, dualSt_coe_dualNumber, dualInf_coe_dualNumber]
      rw [hinf_i]
      by_cases hik : i.1 < k.1
      · rw [hy_zero i hik, dualVecSt_apply, hy_zero i hik, dualInf_zero, dualSt_zero,
          mul_zero, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      · obtain ⟨hf0, hs_nn, hs_le⟩ := hσi_inf i (Nat.le_of_not_lt hik)
        rw [hf0, Quaternion.coe_zero, zero_mul, zero_add, norm_mul, Quaternion.norm_coe,
          Real.norm_eq_abs, abs_of_nonneg hs_nn, mul_pow, dualVecSt_apply]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs_nn hs_le 2) (sq_nonneg _)
    nlinarith [quatVecNorm_nonneg (dualVecInf (D *ᵥ y)),
      mul_nonneg hσk_snd_nn (quatVecNorm_nonneg (dualVecSt y))]

/-- **Dual quaternion Fan–Hoffman inequality**: for every square dual quaternion matrix
`A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` and every index `k : Fin m`, the `k`-th eigenvalue of the
Hermitian part `H = (Aᴴ + A) / 2` is bounded above by the `k`-th singular value of `A`:
`(isHermitian_hermitianPart A).dualQuatEigenvalues k ≤ A.dualQuatSingularValue k`. -/
theorem dualQuatEigenvalues_hermitianPart_le_dualQuatSingularValue {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (k : Fin m) :
    (isHermitian_hermitianPart A).dualQuatEigenvalues k ≤
      A.dualQuatSingularValue (Fin.cast (Nat.min_self m).symm k) := by
  obtain ⟨P, Q, V, hP, hV, _, hQ_eq, hPQ⟩ := exists_unitary_mul_isHermitian_polar_dualQuat A
  let σ : Fin m → ℝ[ε] := fun j ↦ A.dualQuatSingularValue (Fin.cast (Nat.min_self m).symm j)
  let D : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := Matrix.diagonal (fun j ↦ (σ j : ℍ[ℝ[ε]]))
  have hσ_anti : Antitone σ := fun a b hab ↦ A.dualQuatSingularValue_antitone hab
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j ↦ A.dualQuatSingularValue_nonneg _
  have hPH : Pᴴ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hP
  have hVH : Vᴴ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hV
  have hVVH : V * Vᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV.2
  let B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]] := Matrix.of fun i j ↦ V i ⟨j.1, lt_trans j.2 k.2⟩
  obtain ⟨x, hx_null, hx_app, hCF⟩ :=
    exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh (isHermitian_hermitianPart A) k B
  refine hCF.trans ((dualQuatRayleigh_le_iff (hermitianPart A) hx_app (σ k)).mpr ?_)
  have hquad_le : (dualQuatInner (hermitianPart A *ᵥ x) x).re ≤
      dualQuatVecNorm (Q *ᵥ x) * dualQuatVecNorm x := by
    calc (dualQuatInner (hermitianPart A *ᵥ x) x).re
        = (dualQuatInner (A *ᵥ x) x).re := (dualQuatInner_hermitianPart_mulVec_self A x).2
      _ ≤ DualNumber.dualAbs (dualQuatInner (A *ᵥ x) x).re := DualNumber.le_dualAbs _
      _ ≤ dualQuatAbs (dualQuatInner (A *ᵥ x) x) := dualAbs_re_le_dualQuatAbs _
      _ = dualQuatAbs (dualQuatInner (Q *ᵥ x) (Pᴴ *ᵥ x)) := by
            rw [hPQ, ← Matrix.mulVec_mulVec, dualQuatInner_mulVec]
      _ ≤ dualQuatVecNorm (Q *ᵥ x) * dualQuatVecNorm (Pᴴ *ᵥ x) :=
            dualQuatAbs_dualQuatInner_le _ _
      _ = dualQuatVecNorm (Q *ᵥ x) * dualQuatVecNorm x := by
            rw [dualQuatVecNorm_unitary_mulVec hPH]
  let y : Fin m → ℍ[ℝ[ε]] := Vᴴ *ᵥ x
  have hy_app : IsAppreciableVec y := fun hy0 ↦ hx_app (by
    have hVy : V *ᵥ y = x := by rw [Matrix.mulVec_mulVec, hVVH, Matrix.one_mulVec]
    rw [← hVy, dualVecSt_mulVec, isInfinitesimalVec_iff.mp hy0, Matrix.mulVec_zero])
  have hy_zero : ∀ i : Fin m, i.1 < k.1 → y i = 0 := fun i hik ↦ by
    simpa [B, y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using
      congrFun ((mem_dualQuatNullspace_iff Bᴴ x).mp hx_null) ⟨i.1, hik⟩
  have hQ_bound : dualQuatVecNorm (Q *ᵥ x) ≤ σ k * dualQuatVecNorm x := by
    have hQx_eq : Q *ᵥ x = V *ᵥ (D *ᵥ y) := by
      rw [hQ_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hQx_eq, dualQuatVecNorm_unitary_mulVec hV, ← dualQuatVecNorm_unitary_mulVec hVH x]
    exact dualQuatVecNorm_diagonal_mulVec_le_of_prefix_zero hσ_anti hσ_nn k hy_app hy_zero
  calc (dualQuatInner (hermitianPart A *ᵥ x) x).re
      ≤ dualQuatVecNorm (Q *ᵥ x) * dualQuatVecNorm x := hquad_le
    _ ≤ (σ k * dualQuatVecNorm x) * dualQuatVecNorm x :=
          DualNumber.mul_le_mul_of_nonneg_right hQ_bound (dualQuatVecNorm_nonneg x)
    _ = σ k * dualQuatVecNorm x ^ 2 := by ring

end Papers.arxiv_2203_03161
