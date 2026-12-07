module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Two-Projector Norm Bound

This module formalizes Lemma 3 (`EVGS.tex:724-730`) and its proof in
Appendix A (`EVGS.tex:1883-1975`) of Zhu, Li, and Chen (`arXiv:2206.15292v3`): for any two
orthogonal projectors `P` and `Q` on a finite-dimensional complex Hilbert space `H` and any vector
`ψ : H`,
`‖P ((1 - Q) ψ)‖ ≤ ‖P ψ‖ + s * ‖Q ψ‖`,
where `s = nonUnitSingularBound P Q` is the largest singular value of `P * Q` strictly less than `1`
(and `0` when all singular values of `P * Q` equal `1`).

## Main declarations

- `nonUnitSingularBound`, `nonUnitSingularBound_def`: the largest non-unit singular value `s` of
  `P * Q`, defined as `‖P * Q - R‖` where `R` is the orthogonal projection onto
  `ran P ⊓ ran Q`.
- `nonUnitSingularBound_nonneg`, `nonUnitSingularBound_symm`, `nonUnitSingularBound_le_norm_mul`,
  `nonUnitSingularBound_lt_one`, `nonUnitSingularBound_eq_zero_of_commute`,
  `nonUnitSingularBound_eq_sSup_singularValues`: nonnegativity, symmetry, norm upper bound, strict
  contraction `< 1`, vanishing for commuting projectors, and equivalence with the supremum of
  singular values of `P * Q` not equal to `1`.
- `norm_proj_mul_one_sub_le`: the two-projector norm inequality
  `‖P ((1 - Q) ψ)‖ ≤ ‖P ψ‖ + nonUnitSingularBound P Q * ‖Q ψ‖`.

## Source correspondence

- Lemma 3 (`EVGS.tex:724-730`) and Appendix A (`EVGS.tex:1927`): `nonUnitSingularBound`,
  `nonUnitSingularBound_nonneg`, `nonUnitSingularBound_symm`, `nonUnitSingularBound_le_norm_mul`,
  `nonUnitSingularBound_lt_one`, `nonUnitSingularBound_eq_sSup_singularValues`,
  `norm_proj_mul_one_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_15292

section BasicDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For bounded linear operators `P Q : H →L[ℂ] H` on a finite-dimensional complex Hilbert space,
the operator norm `‖P * Q - R‖`, where `R` is the orthogonal projection onto the intersection
`ran P ⊓ ran Q` of their ranges. When `P` and `Q` are orthogonal projectors, this equals the
largest singular value of `P * Q` not equal to `1` (or `0` when all singular values of `P * Q`
equal `1`). -/
noncomputable def nonUnitSingularBound [FiniteDimensional ℂ H] (P Q : H →L[ℂ] H) : ℝ :=
  ‖P * Q - (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection‖

lemma nonUnitSingularBound_def [FiniteDimensional ℂ H] (P Q : H →L[ℂ] H) :
    nonUnitSingularBound P Q =
      ‖P * Q - (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection‖ := by
  rfl

/-- `nonUnitSingularBound P Q` is nonnegative for any operators `P` and `Q`. -/
@[simp]
theorem nonUnitSingularBound_nonneg [FiniteDimensional ℂ H] (P Q : H →L[ℂ] H) :
    0 ≤ nonUnitSingularBound P Q := by
  rw [nonUnitSingularBound_def]
  exact norm_nonneg _

end BasicDef

section FiniteOnly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma starProjection_congr {U₁ U₂ : Submodule ℂ H} (h : U₁ = U₂) :
    U₁.starProjection = U₂.starProjection := by
  subst h
  rfl

private lemma starProjection_eq_self_of_mem {U : Submodule ℂ H} {v : H} (hv : v ∈ U) :
    U.starProjection v = v :=
  U.eq_starProjection_of_mem_of_inner_eq_zero hv fun w _ ↦ by simp

private lemma starProjection_eq_zero_of_mem_orthogonal {U : Submodule ℂ H} {v : H}
    (hv : v ∈ Uᗮ) : U.starProjection v = 0 :=
  U.eq_starProjection_of_mem_of_inner_eq_zero U.zero_mem fun w hw ↦ by
    rw [sub_zero, inner_eq_zero_symm]
    exact hv w hw

end FiniteOnly

section CompleteOnly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mem_range_iff_apply_eq {P : H →L[ℂ] H} (hP : IsOrthProj P) (v : H) :
    v ∈ LinearMap.range P.toLinearMap ↔ P v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    exact DFunLike.congr_fun hP.2 w
  · intro hv
    exact ⟨v, hv⟩

private lemma apply_eq_of_norm_apply_eq {P : H →L[ℂ] H} (hP : IsOrthProj P) {v : H}
    (hv : ‖P v‖ = ‖v‖) : P v = v := by
  have hpyth := hP.norm_sq_add_norm_sq_one_sub v
  rw [hv] at hpyth
  have hsq : ‖(1 - P) v‖ ^ 2 = 0 := by linarith
  have hzero : (1 - P) v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
  exact hzero.symm

private lemma re_inner_pqp_eq_norm_sq {P Q : H →L[ℂ] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (x : H) : Complex.re (inner ℂ x ((P * Q * P) x)) = ‖Q (P x)‖ ^ 2 := by
  have h1 : inner ℂ x ((P * Q * P) x) = inner ℂ (P x) (Q (P x)) := by
    calc
      inner ℂ x ((P * Q * P) x) = inner ℂ x (P (Q (P x))) := rfl
      _ = inner ℂ x (P.adjoint (Q (P x))) := by rw [hP.1.adjoint_eq]
      _ = inner ℂ (P x) (Q (P x)) := ContinuousLinearMap.adjoint_inner_right P x (Q (P x))
  rw [h1, ← hQ.norm_sq_eq_re_inner (P x)]

private lemma isSelfAdjoint_pqp {P Q : H →L[ℂ] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    IsSelfAdjoint (P * Q * P) := by
  change star (P * Q * P) = P * Q * P
  rw [star_mul, star_mul, hP.1.star_eq, hQ.1.star_eq, mul_assoc]

private lemma norm_sq_proj_eq_sum_filter {n : ℕ} {P : H →L[ℂ] H} (hP : IsOrthProj P)
    (b : OrthonormalBasis (Fin n) ℂ H) {lam : Fin n → ℝ}
    (hPb_zero : ∀ i : Fin n, lam i = 0 → P (b i) = 0)
    (hPb_self : ∀ i : Fin n, lam i ≠ 0 → P (b i) = b i) (v : H) :
    ‖P v‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i ≠ 0), ‖inner ℂ (b i) v‖ ^ 2 := by
  classical
  have h1 : ‖b.repr (P v)‖ ^ 2 = ‖P v‖ ^ 2 := by rw [b.repr.norm_map (P v)]
  rw [PiLp.norm_sq_eq_of_L2] at h1
  rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ lam i ≠ 0)]
  have hzero_part :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬lam i ≠ 0), ‖b.repr (P v) i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hi
    have hinner : b.repr (P v) i = 0 := by
      rw [OrthonormalBasis.repr_apply_apply, ← hP.1.adjoint_eq,
        ContinuousLinearMap.adjoint_inner_right, hPb_zero i hi, inner_zero_left]
    rw [hinner, norm_zero, zero_pow two_ne_zero]
  rw [hzero_part, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [OrthonormalBasis.repr_apply_apply, ← hP.1.adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, hPb_self i hi]

end CompleteOnly

section BasisBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_op_le_of_eigenvectorBasis {n : ℕ} (T : H →L[ℂ] H)
    (b : OrthonormalBasis (Fin n) ℂ H) {d : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hTb : ∀ i : Fin n, T (b i) = (d i : ℂ) • b i)
    (hd : ∀ i : Fin n, |d i| ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun x ↦ ?_
  have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
  have hTx : T x = ∑ i : Fin n, (b.repr x i * (d i : ℂ)) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hTb i, smul_smul]
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
    have h1 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map x]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hnorm_Tx : ‖T x‖ ^ 2 = ∑ i : Fin n, |d i| ^ 2 * ‖b.repr x i‖ ^ 2 := by
    have hrepr : ∀ i : Fin n, b.repr (T x) i = b.repr x i * (d i : ℂ) := fun i ↦ by
      rw [OrthonormalBasis.repr_apply_apply, hTx, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, b.inner_eq_one, mul_one]
      · intro j _ hji
        rw [inner_smul_right, b.inner_eq_zero hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have h1 : ‖b.repr (T x)‖ ^ 2 = ‖T x‖ ^ 2 := by rw [b.repr.norm_map (T x)]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrepr i, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hsq : ‖T x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hnorm_Tx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hC).mpr (hd i)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

end BasisBound

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

private lemma proj_mul_commonRangeProj_left {P Q : H →L[ℂ] H} (hP : IsOrthProj P) :
    P * (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection =
      (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  ext x
  exact (mem_range_iff_apply_eq hP (U.starProjection x)).mp (U.starProjection_apply_mem x).1

private lemma proj_mul_commonRangeProj_right {P Q : H →L[ℂ] H} (hQ : IsOrthProj Q) :
    Q * (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection =
      (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  ext x
  exact (mem_range_iff_apply_eq hQ (U.starProjection x)).mp (U.starProjection_apply_mem x).2

private lemma commonRangeProj_mul_proj_left {P Q : H →L[ℂ] H} (hP : IsOrthProj P) :
    (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection * P =
      (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  calc
    U.starProjection * P = star U.starProjection * star P := by
      rw [(isSelfAdjoint_starProjection U).star_eq, hP.1.star_eq]
    _ = star (P * U.starProjection) := (star_mul P U.starProjection).symm
    _ = star U.starProjection := by rw [proj_mul_commonRangeProj_left hP]
    _ = U.starProjection := (isSelfAdjoint_starProjection U).star_eq

private lemma commonRangeProj_mul_proj_right {P Q : H →L[ℂ] H} (hQ : IsOrthProj Q) :
    (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection * Q =
      (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  calc
    U.starProjection * Q = star U.starProjection * star Q := by
      rw [(isSelfAdjoint_starProjection U).star_eq, hQ.1.star_eq]
    _ = star (Q * U.starProjection) := (star_mul Q U.starProjection).symm
    _ = star U.starProjection := by rw [proj_mul_commonRangeProj_right hQ]
    _ = U.starProjection := (isSelfAdjoint_starProjection U).star_eq

private lemma norm_sq_pqp_sub_commonRangeProj {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    ‖P * Q * P -
        (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection‖ =
      nonUnitSingularBound P Q ^ 2 := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  let R := U.starProjection
  let T := P * Q - R
  have hR : IsOrthProj R := isOrthProj_starProjection U
  have hPQR : P * Q * R = R := by
    rw [mul_assoc, proj_mul_commonRangeProj_right hQ, proj_mul_commonRangeProj_left hP]
  have hRQP : R * (Q * P) = R := by
    rw [← mul_assoc, commonRangeProj_mul_proj_right hQ, commonRangeProj_mul_proj_left hP]
  have hstarT : star T = Q * P - R := by
    change star (P * Q - R) = Q * P - R
    rw [star_sub, star_mul, hP.1.star_eq, hQ.1.star_eq, hR.1.star_eq]
  have hprod : T * star T = P * Q * P - R := by
    rw [hstarT]
    calc
      (P * Q - R) * (Q * P - R) =
          P * (Q * Q) * P - P * Q * R - R * (Q * P) + R * R := by noncomm_ring
      _ = P * Q * P - R - R + R := by rw [hQ.2, hPQR, hRQP, hR.2]
      _ = P * Q * P - R := by abel
  have hcstar : ‖T * star T‖ = ‖T‖ ^ 2 := by
    have h1 := CStarRing.norm_star_mul_self (x := star T)
    rw [star_star, norm_star, ← sq] at h1
    exact h1
  change ‖P * Q * P - R‖ = _
  rw [← hprod, hcstar, nonUnitSingularBound_def]

/-- For orthogonal projectors `P` and `Q`, `nonUnitSingularBound P Q` is symmetric in `P` and
`Q`. -/
theorem nonUnitSingularBound_symm {P Q : H →L[ℂ] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    nonUnitSingularBound P Q = nonUnitSingularBound Q P := by
  let U₁ := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  let U₂ := LinearMap.range Q.toLinearMap ⊓ LinearMap.range P.toLinearMap
  have hR : U₁.starProjection = U₂.starProjection := starProjection_congr (inf_comm _ _)
  have hstar : star (P * Q - U₁.starProjection) = Q * P - U₂.starProjection := by
    rw [star_sub, star_mul, hP.1.star_eq, hQ.1.star_eq,
      (isSelfAdjoint_starProjection U₁).star_eq, hR]
  rw [nonUnitSingularBound_def, nonUnitSingularBound_def,
    ← norm_star (P * Q - U₁.starProjection), hstar]

/-- For orthogonal projectors `P` and `Q`, `nonUnitSingularBound P Q` is at most `‖P * Q‖`. -/
theorem nonUnitSingularBound_le_norm_mul {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    nonUnitSingularBound P Q ≤ ‖P * Q‖ := by
  let R := (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection
  have hR : IsOrthProj R := isOrthProj_starProjection _
  have hPQR : P * Q * R = R := by
    rw [mul_assoc, proj_mul_commonRangeProj_right hQ, proj_mul_commonRangeProj_left hP]
  have hcomp : P * Q - R = (P * Q) * (1 - R) := by
    rw [mul_sub, mul_one, hPQR]
  rw [nonUnitSingularBound_def]
  change ‖P * Q - R‖ ≤ ‖P * Q‖
  rw [hcomp]
  exact (norm_mul_le (P * Q) (1 - R)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hR.one_sub.norm_le_one)

/-- When two orthogonal projectors `P` and `Q` commute, `nonUnitSingularBound P Q = 0`. -/
theorem nonUnitSingularBound_eq_zero_of_commute {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) (hcomm : Commute P Q) :
    nonUnitSingularBound P Q = 0 := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  have hPQ : IsOrthProj (P * Q) := hP.mul_of_commute hQ hcomm
  have hR : U.starProjection = P * Q := by
    ext x
    apply U.eq_starProjection_of_mem_of_inner_eq_zero
    · refine ⟨⟨Q x, rfl⟩, ⟨P x, ?_⟩⟩
      exact DFunLike.congr_fun hcomm.symm.eq x
    · intro w hw
      have hwP : P w = w := (mem_range_iff_apply_eq hP w).mp hw.1
      have hwQ : Q w = w := (mem_range_iff_apply_eq hQ w).mp hw.2
      have hwPQ : (P * Q) w = w := by change P (Q w) = w; rw [hwQ, hwP]
      rw [inner_sub_left, sub_eq_zero]
      symm
      calc
        inner ℂ ((P * Q) x) w = inner ℂ x ((P * Q).adjoint w) :=
          (ContinuousLinearMap.adjoint_inner_right (P * Q) x w).symm
        _ = inner ℂ x ((P * Q) w) := by rw [hPQ.1.adjoint_eq]
        _ = inner ℂ x w := by rw [hwPQ]
  rw [nonUnitSingularBound_def]
  change ‖P * Q - U.starProjection‖ = 0
  rw [hR, sub_self, norm_zero]

private lemma pqp_sub_commonRangeProj_apply_eigenvector {n : ℕ} {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (b : OrthonormalBasis (Fin n) ℂ H) {μ : Fin n → ℝ}
    (hAb : ∀ i : Fin n, (P * Q * P) (b i) = (μ i : ℂ) • b i)
    (hμ_eq : ∀ i : Fin n, μ i = ‖Q (P (b i))‖ ^ 2) (i : Fin n) :
    (P * Q * P -
        (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap).starProjection) (b i) =
      Complex.ofReal (if μ i = 1 then 0 else μ i) • b i := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  let R := U.starProjection
  let A := P * Q * P
  change (A - R) (b i) = _
  rw [sub_apply, hAb i]
  split_ifs with h1
  · have hnorm1 : ‖Q (P (b i))‖ = 1 := by
      have hsq : ‖Q (P (b i))‖ ^ 2 = 1 := by rw [← hμ_eq i, h1]
      nlinarith [norm_nonneg (Q (P (b i)))]
    have hPb_le : ‖P (b i)‖ ≤ 1 := (hP.norm_apply_le _).trans (by rw [b.norm_eq_one])
    have hQPb_le : ‖Q (P (b i))‖ ≤ ‖P (b i)‖ := hQ.norm_apply_le _
    have hPb : P (b i) = b i := apply_eq_of_norm_apply_eq hP (by rw [b.norm_eq_one]; linarith)
    have hQb : Q (b i) = b i :=
      apply_eq_of_norm_apply_eq hQ (by rw [b.norm_eq_one, ← hPb]; exact hnorm1)
    have hRb : R (b i) = b i := starProjection_eq_self_of_mem ⟨⟨b i, hPb⟩, ⟨b i, hQb⟩⟩
    rw [h1, hRb]
    simp
  · have horth : b i ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have huP : P u = u := (mem_range_iff_apply_eq hP u).mp hu.1
      have huQ : Q u = u := (mem_range_iff_apply_eq hQ u).mp hu.2
      have hAu : A u = u := by change P (Q (P u)) = u; rw [huP, huQ, huP]
      have hsym_in : inner ℂ u (A (b i)) = inner ℂ (A u) (b i) := by
        calc
          inner ℂ u (A (b i)) = inner ℂ (A.adjoint u) (b i) :=
            (ContinuousLinearMap.adjoint_inner_left A (b i) u).symm
          _ = inner ℂ (A u) (b i) := by rw [(isSelfAdjoint_pqp hP hQ).adjoint_eq]
      rw [hAb i, hAu, inner_smul_right] at hsym_in
      by_contra hne
      apply h1
      have hmul : ((μ i : ℂ) - 1) * inner ℂ u (b i) = 0 := by linear_combination hsym_in
      rcases mul_eq_zero.mp hmul with hμ1 | hin0
      · exact Complex.ofReal_injective (sub_eq_zero.mp hμ1)
      · exact absurd hin0 hne
    have hRb : R (b i) = 0 := starProjection_eq_zero_of_mem_orthogonal horth
    rw [hRb, sub_zero]

/-- On a finite-dimensional complex Hilbert space, `nonUnitSingularBound P Q` is strictly less
than `1` for any two orthogonal projectors `P` and `Q`. -/
theorem nonUnitSingularBound_lt_one {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    nonUnitSingularBound P Q < 1 := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  let R := U.starProjection
  let A := P * Q * P
  set n := Module.finrank ℂ H
  have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := (isSelfAdjoint_pqp hP hQ).isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let μ := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hAb : ∀ i : Fin n, A (b i) = (μ i : ℂ) • b i := fun i ↦
    hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  have hμ_eq : ∀ i : Fin n, μ i = ‖Q (P (b i))‖ ^ 2 := fun i ↦ by
    have h1 := re_inner_pqp_eq_norm_sq hP hQ (b i)
    rw [hAb i, inner_smul_right, b.inner_eq_one, mul_one, Complex.ofReal_re] at h1
    exact h1
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i ↦ by rw [hμ_eq i]; exact sq_nonneg _
  have hμ_le : ∀ i : Fin n, μ i ≤ 1 := fun i ↦ by
    rw [hμ_eq i]
    have hle : ‖Q (P (b i))‖ ≤ 1 :=
      (hQ.norm_apply_le _).trans ((hP.norm_apply_le _).trans (by rw [b.norm_eq_one]))
    nlinarith [norm_nonneg (Q (P (b i)))]
  let d : Fin n → ℝ := fun i ↦ if μ i = 1 then 0 else μ i
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by
    dsimp [d]; split_ifs with h
    · exact le_rfl
    · exact hμ_nn i
  have hd_lt : ∀ i : Fin n, d i < 1 := fun i ↦ by
    dsimp [d]; split_ifs with h
    · exact zero_lt_one
    · exact lt_of_le_of_ne (hμ_le i) h
  have hAR_b : ∀ i : Fin n, (A - R) (b i) = (d i : ℂ) • b i := fun i ↦
    pqp_sub_commonRangeProj_apply_eigenvector hP hQ b hAb hμ_eq i
  by_cases hn0 : n = 0
  · have hzero : P * Q - R = 0 := by
      ext x
      have hx0 : x = 0 := by
        rw [← b.sum_repr x]
        exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hn0 ▸ i)
      rw [hx0, map_zero, map_zero]
    rw [nonUnitSingularBound_def]
    change ‖P * Q - R‖ < 1
    rw [hzero, norm_zero]
    exact zero_lt_one
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : NeZero n := ⟨hn0⟩
      exact Finset.univ_nonempty
    let M := Finset.univ.sup' hne d
    have hM_nn : 0 ≤ M := (hd_nn ⟨0, Nat.pos_of_ne_zero hn0⟩).trans
      (Finset.le_sup' d (Finset.mem_univ _))
    have hM_lt : M < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hd_lt i
    have hnorm_AR : ‖A - R‖ ≤ M :=
      norm_op_le_of_eigenvectorBasis (A - R) b hM_nn hAR_b fun i ↦ by
        rw [abs_of_nonneg (hd_nn i)]
        exact Finset.le_sup' d (Finset.mem_univ i)
    have hsq : nonUnitSingularBound P Q ^ 2 < 1 := by
      rw [← norm_sq_pqp_sub_commonRangeProj hP hQ]
      exact hnorm_AR.trans_lt hM_lt
    nlinarith [nonUnitSingularBound_nonneg P Q]

private lemma nonUnitSingularBound_eq_sSup_pqp {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    nonUnitSingularBound P Q =
      sSup {σ : ℝ | 0 ≤ σ ∧ σ ≠ 1 ∧
        Module.End.HasEigenvalue (P * Q * P).toLinearMap ((σ ^ 2 : ℝ) : ℂ)} := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  let R := U.starProjection
  set A := P * Q * P
  set S := {σ : ℝ | 0 ≤ σ ∧ σ ≠ 1 ∧ Module.End.HasEigenvalue A.toLinearMap ((σ ^ 2 : ℝ) : ℂ)}
  set n := Module.finrank ℂ H
  have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := (isSelfAdjoint_pqp hP hQ).isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let μ := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hAb : ∀ i : Fin n, A (b i) = (μ i : ℂ) • b i := fun i ↦
    hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  have hμ_eq : ∀ i : Fin n, μ i = ‖Q (P (b i))‖ ^ 2 := fun i ↦ by
    have h1 := re_inner_pqp_eq_norm_sq hP hQ (b i)
    rw [hAb i, inner_smul_right, b.inner_eq_one, mul_one, Complex.ofReal_re] at h1
    exact h1
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i ↦ by rw [hμ_eq i]; exact sq_nonneg _
  let d : Fin n → ℝ := fun i ↦ if μ i = 1 then 0 else μ i
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by
    dsimp [d]; split_ifs with h
    · exact le_rfl
    · exact hμ_nn i
  have hAR_b : ∀ i : Fin n, (A - R) (b i) = (d i : ℂ) • b i := fun i ↦
    pqp_sub_commonRangeProj_apply_eigenvector hP hQ b hAb hμ_eq i
  have hd_le_sq : ∀ i : Fin n, d i ≤ nonUnitSingularBound P Q ^ 2 := fun i ↦ by
    have h1 := (A - R).le_opNorm (b i)
    rw [hAR_b i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hd_nn i), b.norm_eq_one,
      norm_sq_pqp_sub_commonRangeProj hP hQ] at h1
    simpa using h1
  have hS_le : ∀ σ ∈ S, σ ≤ nonUnitSingularBound P Q := by
    rintro σ ⟨hσ0, hσ1, heig⟩
    obtain ⟨i, hi⟩ := hsym.exists_eigenvalues_eq (rfl : Module.finrank ℂ H = n) heig
    have hiR : μ i = σ ^ 2 := Complex.ofReal_injective hi
    have hμi_ne1 : μ i ≠ 1 := by
      rw [hiR]
      intro hsq1
      exact hσ1 (by nlinarith)
    have hdi : d i = σ ^ 2 := by
      dsimp [d]
      split_ifs with h
      · exact absurd h hμi_ne1
      · exact hiR
    have hsq : σ ^ 2 ≤ nonUnitSingularBound P Q ^ 2 := hdi ▸ hd_le_sq i
    exact (sq_le_sq₀ hσ0 (nonUnitSingularBound_nonneg P Q)).mp hsq
  have hbdd : BddAbove S := ⟨nonUnitSingularBound P Q, hS_le⟩
  apply le_antisymm
  · by_cases hs0 : nonUnitSingularBound P Q = 0
    · rw [hs0]
      by_cases hS : S.Nonempty
      · obtain ⟨σ, hσ⟩ := hS
        exact hσ.1.trans (le_csSup hbdd hσ)
      · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    · have hs_pos : 0 < nonUnitSingularBound P Q :=
        lt_of_le_of_ne (nonUnitSingularBound_nonneg P Q) (Ne.symm hs0)
      have hn0 : n ≠ 0 := by
        intro hn0
        have hzero : P * Q - R = 0 := by
          ext x
          have hx0 : x = 0 := by
            rw [← b.sum_repr x]
            exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hn0 ▸ i)
          rw [hx0, map_zero, map_zero]
        apply hs0
        rw [nonUnitSingularBound_def]
        change ‖P * Q - R‖ = 0
        rw [hzero, norm_zero]
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        have : NeZero n := ⟨hn0⟩
        exact Finset.univ_nonempty
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne d
      have hd0_nn : 0 ≤ d i₀ := hd_nn i₀
      have hnorm_AR : ‖A - R‖ ≤ d i₀ := by
        rw [← hi₀]
        exact norm_op_le_of_eigenvectorBasis (A - R) b (hi₀ ▸ hd0_nn) hAR_b fun i ↦ by
          rw [abs_of_nonneg (hd_nn i)]
          exact Finset.le_sup' d (Finset.mem_univ i)
      rw [norm_sq_pqp_sub_commonRangeProj hP hQ] at hnorm_AR
      have hd0_pos : 0 < d i₀ := (sq_pos_of_pos hs_pos).trans_le hnorm_AR
      have hμ0_ne1 : μ i₀ ≠ 1 := by
        intro h1
        simp [d, h1] at hd0_pos
      have hd0_eq : d i₀ = μ i₀ := by
        dsimp [d]
        split_ifs with h
        · exact absurd h hμ0_ne1
        · rfl
      let σ₀ := Real.sqrt (μ i₀)
      have hσ₀_sq : σ₀ ^ 2 = μ i₀ := Real.sq_sqrt (hμ_nn i₀)
      have hσ₀_mem : σ₀ ∈ S := by
        refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
        · intro h1
          apply hμ0_ne1
          rw [← hσ₀_sq, h1, one_pow]
        · rw [hσ₀_sq]
          exact hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i₀
      have hs_le_σ₀ : nonUnitSingularBound P Q ≤ σ₀ := by
        refine (sq_le_sq₀ (nonUnitSingularBound_nonneg P Q) (Real.sqrt_nonneg _)).mp ?_
        rwa [hσ₀_sq, ← hd0_eq]
      exact hs_le_σ₀.trans (le_csSup hbdd hσ₀_mem)
  · by_cases hS : S.Nonempty
    · exact csSup_le hS hS_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
      exact nonUnitSingularBound_nonneg P Q

/-- For orthogonal projectors `P` and `Q` on a finite-dimensional complex Hilbert space,
`nonUnitSingularBound P Q` equals the supremum of all singular values `σ ≠ 1` of `P * Q` (that is,
nonnegative reals `σ ≠ 1` such that `σ ^ 2` is an eigenvalue of `(P * Q).adjoint * (P * Q)`),
defaulting to `0` when all singular values of `P * Q` equal `1`. -/
theorem nonUnitSingularBound_eq_sSup_singularValues {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    nonUnitSingularBound P Q =
      sSup {σ : ℝ | 0 ≤ σ ∧ σ ≠ 1 ∧
        Module.End.HasEigenvalue ((P * Q).adjoint * (P * Q)).toLinearMap ((σ ^ 2 : ℝ) : ℂ)} := by
  have hadj : (P * Q).adjoint * (P * Q) = Q * P * Q := by
    change star (P * Q) * (P * Q) = Q * P * Q
    rw [star_mul, hP.1.star_eq, hQ.1.star_eq]
    calc
      (Q * P) * (P * Q) = Q * (P * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hP.2]
  rw [nonUnitSingularBound_symm hP hQ, nonUnitSingularBound_eq_sSup_pqp hQ hP, hadj]

private lemma exists_simultaneous_eigenbasis_proj {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (lam : Fin (Module.finrank ℂ H) → ℝ),
      (∀ i, lam i = 0 → P (b i) = 0) ∧
      (∀ i, lam i ≠ 0 → P (b i) = b i) ∧
      (∀ i, lam i ≠ 0 → (P * Q * P) (b i) = ((lam i - 1 : ℝ) : ℂ) • b i) ∧
      (∀ i, lam i ≠ 0 → lam i - 1 = ‖Q (b i)‖ ^ 2) ∧
      (∀ i, lam i ≠ 0 → lam i - 1 ≠ 0 → lam i ≠ 2 →
        Real.sqrt (lam i - 1) ≤ nonUnitSingularBound P Q) := by
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  let R := U.starProjection
  let A := P * Q * P
  let B := P + A
  set n := Module.finrank ℂ H
  have hB_sa : IsSelfAdjoint B := hP.1.add (isSelfAdjoint_pqp hP hQ)
  have hPB : P * B = B := by
    change P * (P + P * Q * P) = P + P * Q * P
    rw [mul_add, ← mul_assoc, ← mul_assoc, hP.2]
  have hsym : (B : H →ₗ[ℂ] H).IsSymmetric := hB_sa.isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hBb : ∀ i : Fin n, B (b i) = (lam i : ℂ) • b i := fun i ↦
    hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  have hlam_eq : ∀ i : Fin n, lam i = ‖P (b i)‖ ^ 2 + ‖Q (P (b i))‖ ^ 2 := fun i ↦ by
    have hre : Complex.re (inner ℂ (b i) (B (b i))) = lam i := by
      rw [hBb i, inner_smul_right, b.inner_eq_one, mul_one, Complex.ofReal_re]
    rw [← hre]
    change Complex.re (inner ℂ (b i) (P (b i) + A (b i))) = _
    rw [inner_add_right, Complex.add_re, ← hP.norm_sq_eq_re_inner (b i),
      re_inner_pqp_eq_norm_sq hP hQ (b i)]
  have hPb_zero : ∀ i : Fin n, lam i = 0 → P (b i) = 0 := fun i hli ↦ by
    have hsum := hlam_eq i
    rw [hli] at hsum
    have hsq : ‖P (b i)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖P (b i)‖, sq_nonneg ‖Q (P (b i))‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hPb_self : ∀ i : Fin n, lam i ≠ 0 → P (b i) = b i := fun i hli ↦ by
    have h1 : P (B (b i)) = B (b i) := DFunLike.congr_fun hPB (b i)
    rw [hBb i, map_smul] at h1
    have hliC : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hli
    exact (smul_right_inj hliC).mp h1
  have hAb_pos : ∀ i : Fin n, lam i ≠ 0 → A (b i) = ((lam i - 1 : ℝ) : ℂ) • b i := fun i hli ↦ by
    have h1 : A (b i) = B (b i) - P (b i) := by
      change A (b i) = (P + A) (b i) - P (b i)
      simp
    rw [h1, hBb i, hPb_self i hli]
    push_cast
    rw [sub_smul, one_smul]
  have hμ_eq_pos : ∀ i : Fin n, lam i ≠ 0 → lam i - 1 = ‖Q (b i)‖ ^ 2 := fun i hli ↦ by
    have hsum := hlam_eq i
    rw [hPb_self i hli, b.norm_eq_one, one_pow] at hsum
    linarith
  refine ⟨b, lam, hPb_zero, hPb_self, hAb_pos, hμ_eq_pos, fun i h0 _ h2 ↦ ?_⟩
  have horth : b i ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hwP : P w = w := (mem_range_iff_apply_eq hP w).mp hw.1
    have hwQ : Q w = w := (mem_range_iff_apply_eq hQ w).mp hw.2
    have hBw : B w = ((2 : ℝ) : ℂ) • w := by
      change P w + P (Q (P w)) = ((2 : ℝ) : ℂ) • w
      rw [hwP, hwQ, hwP]
      norm_num [two_smul]
    have hsym_in : inner ℂ w (B (b i)) = inner ℂ (B w) (b i) := by
      calc
        inner ℂ w (B (b i)) = inner ℂ (B.adjoint w) (b i) :=
          (ContinuousLinearMap.adjoint_inner_left B (b i) w).symm
        _ = inner ℂ (B w) (b i) := by rw [hB_sa.adjoint_eq]
    rw [hBb i, hBw, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at hsym_in
    by_contra hne
    apply h2
    have hmul : ((lam i : ℂ) - ((2 : ℝ) : ℂ)) * inner ℂ w (b i) = 0 := by
      linear_combination hsym_in
    rcases mul_eq_zero.mp hmul with hlam2 | hin0
    · exact Complex.ofReal_injective (sub_eq_zero.mp hlam2)
    · exact absurd hin0 hne
  have hRb : R (b i) = 0 := starProjection_eq_zero_of_mem_orthogonal horth
  have hAR_bi : (A - R) (b i) = ((lam i - 1 : ℝ) : ℂ) • b i := by
    rw [sub_apply, hAb_pos i h0, hRb, sub_zero]
  have hnn : 0 ≤ lam i - 1 := by rw [hμ_eq_pos i h0]; exact sq_nonneg _
  have hop := (A - R).le_opNorm (b i)
  rw [hAR_bi, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn, b.norm_eq_one,
    norm_sq_pqp_sub_commonRangeProj hP hQ] at hop
  have hop' : lam i - 1 ≤ nonUnitSingularBound P Q ^ 2 := by simpa using hop
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (nonUnitSingularBound_nonneg P Q)).mp
    (by rwa [Real.sq_sqrt hnn])

/-- For any two orthogonal projectors `P` and `Q` on a finite-dimensional complex Hilbert space `H`
and any vector `ψ : H`, `‖P ((1 - Q) ψ)‖ ≤ ‖P ψ‖ + nonUnitSingularBound P Q * ‖Q ψ‖`, where
`nonUnitSingularBound P Q` is the largest singular value of `P * Q` not equal to `1` (`0` if all
singular values equal `1`). -/
theorem norm_proj_mul_one_sub_le {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) (ψ : H) :
    ‖P ((1 - Q) ψ)‖ ≤ ‖P ψ‖ + nonUnitSingularBound P Q * ‖Q ψ‖ := by
  classical
  obtain ⟨b, lam, hPb_zero, hPb_self, hAb_pos, hμ_eq_pos, hsi_le'⟩ :=
    exists_simultaneous_eigenbasis_proj hP hQ
  let n := Module.finrank ℂ H
  let S_pos : Finset (Fin n) := Finset.univ.filter fun i ↦ lam i ≠ 0
  let S_mid : Finset (Fin n) := Finset.univ.filter fun i ↦ lam i ≠ 0 ∧ lam i - 1 ≠ 0 ∧ lam i ≠ 2
  have hP_norm_sq : ∀ v : H, ‖P v‖ ^ 2 = ∑ i ∈ S_pos, ‖inner ℂ (b i) v‖ ^ 2 :=
    norm_sq_proj_eq_sum_filter hP b hPb_zero hPb_self
  let u : S_mid → H := fun i ↦ (((Real.sqrt (lam i.1 - 1))⁻¹ : ℝ) : ℂ) • Q (b i.1)
  have hu_ortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : lam i.1 ≠ 0 ∧ lam i.1 - 1 ≠ 0 ∧ lam i.1 ≠ 2 := (Finset.mem_filter.mp i.2).2
    have hj : lam j.1 ≠ 0 ∧ lam j.1 - 1 ≠ 0 ∧ lam j.1 ≠ 2 := (Finset.mem_filter.mp j.2).2
    have hQij : inner ℂ (Q (b i.1)) (Q (b j.1)) =
        ((lam j.1 - 1 : ℝ) : ℂ) * inner ℂ (b i.1) (b j.1) := by
      calc
        inner ℂ (Q (b i.1)) (Q (b j.1)) = inner ℂ (b i.1) (Q.adjoint (Q (b j.1))) :=
          (ContinuousLinearMap.adjoint_inner_right Q (b i.1) (Q (b j.1))).symm
        _ = inner ℂ (b i.1) ((Q * Q) (b j.1)) := by rw [hQ.1.adjoint_eq]; rfl
        _ = inner ℂ (b i.1) (Q (b j.1)) := by rw [hQ.2]
        _ = inner ℂ (P (b i.1)) (Q (P (b j.1))) := by rw [hPb_self i.1 hi.1, hPb_self j.1 hj.1]
        _ = inner ℂ (b i.1) (P.adjoint (Q (P (b j.1)))) :=
          (ContinuousLinearMap.adjoint_inner_right P (b i.1) (Q (P (b j.1)))).symm
        _ = inner ℂ (b i.1) ((P * Q * P) (b j.1)) := by rw [hP.1.adjoint_eq]; rfl
        _ = ((lam j.1 - 1 : ℝ) : ℂ) * inner ℂ (b i.1) (b j.1) := by
          rw [hAb_pos j.1 hj.1, inner_smul_right]
    have hui : u i = (((Real.sqrt (lam i.1 - 1))⁻¹ : ℝ) : ℂ) • Q (b i.1) := rfl
    have huj : u j = (((Real.sqrt (lam j.1 - 1))⁻¹ : ℝ) : ℂ) • Q (b j.1) := rfl
    rw [hui, huj, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hQij]
    split_ifs with hij
    · subst hij
      rw [b.inner_eq_one, mul_one]
      have hpos : 0 < lam i.1 - 1 := by
        have hnn : 0 ≤ lam i.1 - 1 := by rw [hμ_eq_pos i.1 hi.1]; exact sq_nonneg _
        exact lt_of_le_of_ne hnn (Ne.symm hi.2.1)
      have hreal : (Real.sqrt (lam i.1 - 1))⁻¹ *
          ((Real.sqrt (lam i.1 - 1))⁻¹ * (lam i.1 - 1)) = 1 := by
        calc
          (Real.sqrt (lam i.1 - 1))⁻¹ * ((Real.sqrt (lam i.1 - 1))⁻¹ * (lam i.1 - 1)) =
              ((Real.sqrt (lam i.1 - 1)) ^ 2)⁻¹ * (lam i.1 - 1) := by ring
          _ = (lam i.1 - 1)⁻¹ * (lam i.1 - 1) := by rw [Real.sq_sqrt hpos.le]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      exact_mod_cast hreal
    · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      rw [b.inner_eq_zero hij_val, mul_zero, mul_zero, mul_zero]
  let q : Fin n → ℝ := fun i ↦ if h : i ∈ S_mid then ‖inner ℂ (u ⟨i, h⟩) (Q ψ)‖ else 0
  have hq_nn : ∀ i : Fin n, 0 ≤ q i := fun i ↦ by
    dsimp [q]; split_ifs with h
    · exact norm_nonneg _
    · exact le_rfl
  have hq_sum_le : ∑ i ∈ S_pos, q i ^ 2 ≤ ‖Q ψ‖ ^ 2 := by
    have hsub : S_mid ⊆ S_pos := fun i hi ↦ by
      simp only [S_mid, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    have hsum_eq : ∑ i ∈ S_pos, q i ^ 2 = ∑ i ∈ S_mid, q i ^ 2 := by
      symm
      refine Finset.sum_subset hsub fun i _ hi_not ↦ ?_
      simp [q, hi_not]
    have hattach : ∑ i ∈ S_mid, q i ^ 2 = ∑ i : S_mid, ‖inner ℂ (u i) (Q ψ)‖ ^ 2 := by
      rw [← Finset.sum_coe_sort S_mid]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [q, i.2]
    rw [hsum_eq, hattach]
    exact hu_ortho.sum_inner_products_le (Q ψ)
  set s := nonUnitSingularBound P Q
  have hs_nn : 0 ≤ s := nonUnitSingularBound_nonneg P Q
  have hsi_le : ∀ i ∈ S_mid, Real.sqrt (lam i - 1) ≤ s := fun i hi ↦ by
    rcases (Finset.mem_filter.mp hi).2 with ⟨h0, h1, h2⟩
    exact hsi_le' i h0 h1 h2
  have hmode : ∀ i ∈ S_pos, ‖inner ℂ (b i) ((1 - Q) ψ)‖ ≤ ‖inner ℂ (b i) ψ‖ + s * q i := by
    intro i hi
    have hli : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h1Q_in : inner ℂ (b i) ((1 - Q) ψ) = inner ℂ (b i) ψ - inner ℂ (Q (b i)) (Q ψ) := by
      have hQQ : inner ℂ (b i) (Q ψ) = inner ℂ (Q (b i)) (Q ψ) := by
        calc
          inner ℂ (b i) (Q ψ) = inner ℂ (b i) ((Q * Q) ψ) := by rw [hQ.2]
          _ = inner ℂ (b i) (Q.adjoint (Q ψ)) := by rw [hQ.1.adjoint_eq]; rfl
          _ = inner ℂ (Q (b i)) (Q ψ) := ContinuousLinearMap.adjoint_inner_right Q (b i) (Q ψ)
      rw [sub_apply, one_apply_eq_self, inner_sub_right, hQQ]
    rw [h1Q_in]
    by_cases h2 : lam i = 2
    · have hQb_norm : ‖Q (b i)‖ = ‖b i‖ := by
        have hsq : ‖Q (b i)‖ ^ 2 = 1 := by linarith [hμ_eq_pos i hli]
        rw [b.norm_eq_one]
        nlinarith [norm_nonneg (Q (b i))]
      have hQb : Q (b i) = b i := apply_eq_of_norm_apply_eq hQ hQb_norm
      have heq : inner ℂ (Q (b i)) (Q ψ) = inner ℂ (b i) ψ := by
        calc
          inner ℂ (Q (b i)) (Q ψ) = inner ℂ (b i) (Q ψ) := by rw [hQb]
          _ = inner ℂ (b i) (Q.adjoint ψ) := by rw [hQ.1.adjoint_eq]
          _ = inner ℂ (Q (b i)) ψ := ContinuousLinearMap.adjoint_inner_right Q (b i) ψ
          _ = inner ℂ (b i) ψ := by rw [hQb]
      rw [heq, sub_self, norm_zero]
      exact add_nonneg (norm_nonneg _) (mul_nonneg hs_nn (hq_nn i))
    · by_cases h1 : lam i - 1 = 0
      · have hQb0 : Q (b i) = 0 := by
          have hsq : ‖Q (b i)‖ ^ 2 = 0 := by rw [← hμ_eq_pos i hli, h1]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [hQb0, inner_zero_left, sub_zero]
        exact le_add_of_nonneg_right (mul_nonneg hs_nn (hq_nn i))
      · have hmid : i ∈ S_mid := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hli, h1, h2⟩
        have hpos : 0 < lam i - 1 :=
          lt_of_le_of_ne (by rw [hμ_eq_pos i hli]; exact sq_nonneg _) (Ne.symm h1)
        have hQb_u : Q (b i) = (Real.sqrt (lam i - 1) : ℂ) • u ⟨i, hmid⟩ := by
          have hu_def : u ⟨i, hmid⟩ = (((Real.sqrt (lam i - 1))⁻¹ : ℝ) : ℂ) • Q (b i) := rfl
          rw [hu_def, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), Complex.ofReal_one, one_smul]
        have hqi : q i = ‖inner ℂ (u ⟨i, hmid⟩) (Q ψ)‖ := by simp [q, hmid]
        rw [hQb_u, inner_smul_left, Complex.conj_ofReal]
        calc
          ‖inner ℂ (b i) ψ - (Real.sqrt (lam i - 1) : ℂ) * inner ℂ (u ⟨i, hmid⟩) (Q ψ)‖ ≤
              ‖inner ℂ (b i) ψ‖ +
                ‖(Real.sqrt (lam i - 1) : ℂ) * inner ℂ (u ⟨i, hmid⟩) (Q ψ)‖ := norm_sub_le _ _
          _ = ‖inner ℂ (b i) ψ‖ + Real.sqrt (lam i - 1) * q i := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hqi]
          _ ≤ ‖inner ℂ (b i) ψ‖ + s * q i := by
            linarith [mul_le_mul_of_nonneg_right (hsi_le i hmid) (hq_nn i)]
  let a : Fin n → ℝ := fun i ↦ ‖inner ℂ (b i) ψ‖
  have hsum_sq : ‖P ((1 - Q) ψ)‖ ^ 2 ≤ ∑ i ∈ S_pos, (a i + s * q i) ^ 2 := by
    rw [hP_norm_sq ((1 - Q) ψ)]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (mul_nonneg hs_nn (hq_nn i))) |>.mpr (hmode i hi)
  have hexp : ∑ i ∈ S_pos, (a i + s * q i) ^ 2 =
      (∑ i ∈ S_pos, a i ^ 2) + s ^ 2 * (∑ i ∈ S_pos, q i ^ 2) +
        2 * s * (∑ i ∈ S_pos, a i * q i) := by
    have hcongr : ∀ i ∈ S_pos,
        (a i + s * q i) ^ 2 = a i ^ 2 + s ^ 2 * q i ^ 2 + 2 * s * (a i * q i) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hcs_sq : (∑ i ∈ S_pos, a i * q i) ^ 2 ≤ (‖P ψ‖ * ‖Q ψ‖) ^ 2 := by
    calc
      (∑ i ∈ S_pos, a i * q i) ^ 2 ≤
          (∑ i ∈ S_pos, a i ^ 2) * (∑ i ∈ S_pos, q i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S_pos a q
      _ = ‖P ψ‖ ^ 2 * (∑ i ∈ S_pos, q i ^ 2) := by rw [← hP_norm_sq ψ]
      _ ≤ ‖P ψ‖ ^ 2 * ‖Q ψ‖ ^ 2 := mul_le_mul_of_nonneg_left hq_sum_le (sq_nonneg _)
      _ = (‖P ψ‖ * ‖Q ψ‖) ^ 2 := (mul_pow _ _ 2).symm
  have hcs : ∑ i ∈ S_pos, a i * q i ≤ ‖P ψ‖ * ‖Q ψ‖ :=
    (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hq_nn i))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs_sq
  have hfinal_sq : ‖P ((1 - Q) ψ)‖ ^ 2 ≤ (‖P ψ‖ + s * ‖Q ψ‖) ^ 2 := by
    calc
      ‖P ((1 - Q) ψ)‖ ^ 2 ≤ ∑ i ∈ S_pos, (a i + s * q i) ^ 2 := hsum_sq
      _ = ‖P ψ‖ ^ 2 + s ^ 2 * (∑ i ∈ S_pos, q i ^ 2) +
          2 * s * (∑ i ∈ S_pos, a i * q i) := by rw [hexp, ← hP_norm_sq ψ]
      _ ≤ ‖P ψ‖ ^ 2 + s ^ 2 * ‖Q ψ‖ ^ 2 + 2 * s * (‖P ψ‖ * ‖Q ψ‖) := by
        gcongr
      _ = (‖P ψ‖ + s * ‖Q ψ‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (mul_nonneg hs_nn (norm_nonneg _)))).mp hfinal_sq

end Complete

end Papers.arxiv_2206_15292
