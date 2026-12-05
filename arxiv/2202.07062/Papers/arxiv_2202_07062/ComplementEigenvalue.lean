module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.LinePacking

/-!
# Complement Eigenvalue Theorem for Grassmannian Frames

Formalization of the Complement Eigenvalue Theorem from Section 4 of Casazza, Campbell, and
Tran, *The core of a Grassmannian frame* (`main.tex`,
`arXiv:2202.07062v1`, lines 379–409): positivity of `λ₁ - 1` whenever `finrank ℝ E < m`,
construction of the complementary unit-norm frame in `EuclideanSpace ℝ (Fin (m - k))` via
eigenbasis spectral completion and Naimark projection, coherence rescaling `α / (λ₁ - 1)`, and
the Welch-type lower bound on `coherence ℝ Φ`.

## Main declarations

* Trace identity and `1 < λ₁` bound (`Papers.arxiv_2202_07062`):
  `one_lt_max_eigenvalue_of_finrank_lt_card`.
* Complementary frame construction and Welch-type eigenvalue bound (`Papers.arxiv_2202_07062`):
  `exists_complement_unitNormFrame_of_one_lt_eigenvalue`,
  `coherence_and_angle_bound_of_isGrassmannian_eigenvalue`,
  `angle_bound_of_isGrassmannian_eigenvalue`,
  `exists_complement_unitNormFrame_and_angle_bound_of_isGrassmannian`,
  `exists_complement_unitNormFrame_and_angle_bound_of_finrank_lt_card`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 4,
lines 379–409):
* Complement eigenvalue theorem (lines 379–409): `one_lt_max_eigenvalue_of_finrank_lt_card`,
  `exists_complement_unitNormFrame_of_one_lt_eigenvalue`,
  `coherence_and_angle_bound_of_isGrassmannian_eigenvalue`,
  `angle_bound_of_isGrassmannian_eigenvalue`,
  `exists_complement_unitNormFrame_and_angle_bound_of_isGrassmannian`,
  `exists_complement_unitNormFrame_and_angle_bound_of_finrank_lt_card`.

## Formalization Notes

* In `main.tex` (`arXiv:2202.07062v1`), the complement eigenvalue
  theorem (lines 379–383) omits the non-orthonormal assumption `1 < λ₁` (equivalently
  `finrank ℝ E < Fintype.card ι`; when `m = n`, `λ₁ = 1` and `m - k = 0`, making `1 / (1 - λ₁)`
  and `ℝ^{m - k}` degenerate, witnessed in `ErrataWitnesses.lean`). We assume `1 < λ₁` explicitly
  and prove it holds whenever `finrank ℝ E < Fintype.card ι`
  (`one_lt_max_eigenvalue_of_finrank_lt_card`).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Complement Eigenvalue Theorem -/

section ComplementEigenvalue

private lemma sum_eigenvalues_frameOp_eq_card {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {Φ : ι → E}
    (hu : IsUnitNorm Φ) :
    ∑ j : Fin (finrank ℝ E), (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl j =
      (Fintype.card ι : ℝ) := by
  have htr1 := ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues
    (isSelfAdjoint_frameOp (𝕜 := ℝ) Φ) rfl
  let b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have htr2 := ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis
    (frameOp ℝ Φ) b
  have htr3 := sum_re_inner_basis_frameOp_basis b Φ
  simp only [RCLike.re_to_real] at htr3
  have hnorm_sum : ∑ i : ι, ‖Φ i‖ ^ 2 = (Fintype.card ι : ℝ) := by
    simp_rw [hu.norm_sq_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  calc ∑ j : Fin (finrank ℝ E), (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl j
      = LinearMap.trace ℝ E (frameOp ℝ Φ).toLinearMap := htr1.symm
    _ = ∑ k, ⟪b k, frameOp ℝ Φ (b k)⟫_ℝ := htr2
    _ = ∑ i : ι, ‖Φ i‖ ^ 2 := htr3
    _ = (Fintype.card ι : ℝ) := hnorm_sum

/-- For any unit-norm frame `Φ : ι → E` with `0 < finrank ℝ E < Fintype.card ι`, the largest
eigenvalue of `frameOp ℝ Φ` is strictly greater than `1`. -/
theorem one_lt_max_eigenvalue_of_finrank_lt_card {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hd : 0 < finrank ℝ E) {Φ : ι → E} (hΦ : IsUnitNormFrame ℝ Φ)
    (hcard : finrank ℝ E < Fintype.card ι) :
    1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩ := by
  let hsym := isSymmetric_frameOp (𝕜 := ℝ) Φ
  have hsum : ∑ j : Fin (finrank ℝ E), hsym.eigenvalues rfl j = (Fintype.card ι : ℝ) :=
    sum_eigenvalues_frameOp_eq_card hΦ.isUnitNorm
  have hant : Antitone (hsym.eigenvalues rfl) := hsym.eigenvalues_antitone rfl
  have hle : (Fintype.card ι : ℝ) ≤ (finrank ℝ E : ℝ) * hsym.eigenvalues rfl ⟨0, hd⟩ := by
    calc (Fintype.card ι : ℝ)
        = ∑ j : Fin (finrank ℝ E), hsym.eigenvalues rfl j := hsum.symm
      _ ≤ ∑ _ : Fin (finrank ℝ E), hsym.eigenvalues rfl ⟨0, hd⟩ :=
          Finset.sum_le_sum fun j _ ↦ hant (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
      _ = (finrank ℝ E : ℝ) * hsym.eigenvalues rfl ⟨0, hd⟩ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr hd
  have hlt_r : (finrank ℝ E : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_lt.mpr hcard
  nlinarith

private lemma starProjection_range_analysisIsometry_local {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    {Φ : ι → E} (hΦ : IsParseval ℝ Φ) (i : ι) :
    (LinearMap.range hΦ.analysisIsometry.toLinearMap).starProjection
        (EuclideanSpace.single i (1 : ℝ)) =
      hΦ.analysisIsometry (Φ i) := by
  let V := hΦ.analysisIsometry
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range V.toLinearMap
  have hmem : V (Φ i) ∈ W := ⟨Φ i, rfl⟩
  have horth : EuclideanSpace.single i (1 : ℝ) - V (Φ i) ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w ⟨x, rfl⟩
    have hv : ⟪V x, V (Φ i)⟫_ℝ = ⟪x, Φ i⟫_ℝ := V.inner_map_map x (Φ i)
    rw [inner_sub_right, EuclideanSpace.inner_single_right, one_mul,
      show (V.toLinearMap x) i = V x i from rfl, analysisIsometry_apply, starRingEnd_apply,
      star_trivial]
    change ⟪Φ i, x⟫_ℝ - ⟪V x, V (Φ i)⟫_ℝ = 0
    rw [hv, real_inner_comm, sub_self]
  have hsplit : EuclideanSpace.single i (1 : ℝ) =
      V (Φ i) + (EuclideanSpace.single i (1 : ℝ) - V (Φ i)) := by abel
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
    ← W.coe_orthogonalProjectionOnto_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth, Submodule.coe_zero, add_zero]

private lemma inner_projFrame_orthogonal_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) {i j : ι} (hij : i ≠ j) :
    ⟪(projFrame W i : EuclideanSpace ℝ ι), (projFrame W j : EuclideanSpace ℝ ι)⟫_ℝ +
      ⟪(projFrame Wᗮ i : EuclideanSpace ℝ ι), (projFrame Wᗮ j : EuclideanSpace ℝ ι)⟫_ℝ = 0 := by
  have horth2 : ⟪(projFrame Wᗮ i : EuclideanSpace ℝ ι),
      (projFrame W j : EuclideanSpace ℝ ι)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (W.mem_orthogonal _).mp (projFrame Wᗮ i).2 _ (projFrame W j).2
  have horth3 : ⟪(projFrame W i : EuclideanSpace ℝ ι),
      (projFrame Wᗮ j : EuclideanSpace ℝ ι)⟫_ℝ = 0 :=
    (W.mem_orthogonal _).mp (projFrame Wᗮ j).2 _ (projFrame W i).2
  have hsum : ∀ k : ι,
      (projFrame W k : EuclideanSpace ℝ ι) + (projFrame Wᗮ k : EuclideanSpace ℝ ι) =
        EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    simp only [coe_projFrame]; exact W.starProjection_add_starProjection_orthogonal _
  calc ⟪(projFrame W i : EuclideanSpace ℝ ι), (projFrame W j : EuclideanSpace ℝ ι)⟫_ℝ +
        ⟪(projFrame Wᗮ i : EuclideanSpace ℝ ι), (projFrame Wᗮ j : EuclideanSpace ℝ ι)⟫_ℝ
      = ⟪(projFrame W i : EuclideanSpace ℝ ι) + (projFrame Wᗮ i : EuclideanSpace ℝ ι),
          (projFrame W j : EuclideanSpace ℝ ι) + (projFrame Wᗮ j : EuclideanSpace ℝ ι)⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right, horth2, horth3, add_zero, zero_add]
    _ = ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
        rw [hsum i, hsum j]
    _ = 0 := EuclideanSpace.orthonormal_single.2 hij

private def complementExt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hd : 0 < finrank ℝ E) (Φ : Fin m → E) :
    Fin m ⊕ {j : Fin (finrank ℝ E) //
        (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl j <
          (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩} → E :=
  let hsym := isSymmetric_frameOp (𝕜 := ℝ) Φ
  let lam := hsym.eigenvalues rfl
  let lam1 := lam ⟨0, hd⟩
  Sum.elim (fun i : Fin m ↦ (1 / Real.sqrt lam1) • Φ i)
    (fun j ↦ Real.sqrt (1 - lam j.1 / lam1) • hsym.eigenvectorBasis rfl j.1)

private lemma isParseval_complementExt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hd : 0 < finrank ℝ E)
    (Φ : Fin m → E) (hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩) :
    IsParseval ℝ (complementExt hd Φ) := by
  let hsym := isSymmetric_frameOp (𝕜 := ℝ) Φ
  let lam := hsym.eigenvalues rfl
  let lam1 := lam ⟨0, hd⟩
  let b := hsym.eigenvectorBasis rfl
  have hlam1_pos : 0 < lam1 := zero_lt_one.trans hlam
  have hant : Antitone lam := hsym.eigenvalues_antitone rfl
  intro x
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i : Fin m, ‖⟪complementExt hd Φ (Sum.inl i), x⟫_ℝ‖ ^ 2 =
      ∑ j : Fin (finrank ℝ E), (lam j / lam1) * (b.repr x j) ^ 2 := by
    have hterm : ∀ i : Fin m, ‖⟪complementExt hd Φ (Sum.inl i), x⟫_ℝ‖ ^ 2 =
        (1 / lam1) * ‖⟪Φ i, x⟫_ℝ‖ ^ 2 := fun i ↦ by
      simp only [complementExt, Sum.elim_inl, inner_smul_left, RCLike.conj_to_real, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
        one_div_pow]
      change 1 / Real.sqrt lam1 ^ 2 * |⟪Φ i, x⟫_ℝ| ^ 2 = 1 / lam1 * |⟪Φ i, x⟫_ℝ| ^ 2
      rw [Real.sq_sqrt hlam1_pos.le]
    simp_rw [hterm, ← Finset.mul_sum, ← re_inner_frameOp_self]
    change 1 / lam1 * RCLike.re ⟪(frameOp ℝ Φ : E →ₗ[ℝ] E) x, x⟫_ℝ = _
    rw [hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; ring
  have h2 : ∑ j : {j : Fin (finrank ℝ E) // lam j < lam1},
      ‖⟪complementExt hd Φ (Sum.inr j), x⟫_ℝ‖ ^ 2 =
      ∑ j : Fin (finrank ℝ E), (1 - lam j / lam1) * (b.repr x j) ^ 2 := by
    have hterm : ∀ j : Fin (finrank ℝ E),
        ‖Real.sqrt (1 - lam j / lam1) * ⟪b j, x⟫_ℝ‖ ^ 2 =
          (1 - lam j / lam1) * (b.repr x j) ^ 2 := fun j ↦ by
      have hnn : 0 ≤ 1 - lam j / lam1 := by
        have hle : lam j ≤ lam1 := hant (Fin.mk_le_mk.mpr (Nat.zero_le j.val) :
          (⟨0, hd⟩ : Fin (finrank ℝ E)) ≤ j)
        linarith [(div_le_one hlam1_pos).mpr hle]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hnn, b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun j : Fin (finrank ℝ E) ↦ lam j < lam1) fun j ↦ (1 - lam j / lam1) * (b.repr x j) ^ 2
    have hcompl0 : ∑ j : {j : Fin (finrank ℝ E) // ¬ lam j < lam1},
        (1 - lam j.1 / lam1) * (b.repr x j.1) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have heq : lam j.1 = lam1 :=
          le_antisymm (hant (Fin.mk_le_mk.mpr (Nat.zero_le j.1.val))) (not_lt.mp j.2)
        rw [heq, div_self hlam1_pos.ne', sub_self, zero_mul]
    rw [hcompl0, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [complementExt, Sum.elim_inr, inner_smul_left, RCLike.conj_to_real]
    exact hterm j.1
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hsum_repr : ∑ j : Fin (finrank ℝ E),
      ((lam j / lam1) * (b.repr x j) ^ 2 + (1 - lam j / lam1) * (b.repr x j) ^ 2) =
      ∑ j : Fin (finrank ℝ E), ‖⟪b j, x⟫_ℝ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [hsum_repr, b.sum_sq_norm_inner_right x]

private lemma isFrame_projFrame_complementExt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m d : ℕ} (hd : 0 < finrank ℝ E)
    {Φ : Fin m → E} (hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩)
    (hΦ_ext : IsParseval ℝ (complementExt hd Φ))
    (U : ↥(LinearMap.range hΦ_ext.analysisIsometry.toLinearMap)ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs_pos : 0 < s) :
    IsFrame ℝ (fun i : Fin m ↦
      s • U (projFrame (LinearMap.range hΦ_ext.analysisIsometry.toLinearMap)ᗮ (Sum.inl i))) := by
  classical
  let hsym := isSymmetric_frameOp (𝕜 := ℝ) Φ
  let lam := hsym.eigenvalues rfl
  let lam1 := lam ⟨0, hd⟩
  let b := hsym.eigenvectorBasis rfl
  let B := {j : Fin (finrank ℝ E) // lam j < lam1}
  let V := hΦ_ext.analysisIsometry
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m ⊕ B)) := LinearMap.range V.toLinearMap
  have hlam1_pos : 0 < lam1 := zero_lt_one.trans hlam
  rw [isFrame_iff_span_range_eq_top]
  set S := Submodule.span ℝ (Set.range fun i : Fin m ↦ s • U (projFrame Wᗮ (Sum.inl i)))
  by_contra hne
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.mp hne)
  let y : ↥Wᗮ := U.symm w
  have hy_inl : ∀ i : Fin m, (y : EuclideanSpace ℝ (Fin m ⊕ B)) (Sum.inl i) = 0 := fun i ↦ by
    have hw_orth : ⟪s • U (projFrame Wᗮ (Sum.inl i)), w⟫_ℝ = 0 :=
      (S.mem_orthogonal w).mp hw_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 : ⟪U (projFrame Wᗮ (Sum.inl i)), w⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real] at hw_orth
      exact (mul_eq_zero.mp hw_orth).resolve_left hs_pos.ne'
    have hy_orth : ⟪projFrame Wᗮ (Sum.inl i), y⟫_ℝ = 0 := by
      rw [← U.inner_map_map, U.apply_symm_apply]; exact h1
    rw [projFrame_apply, real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y,
      EuclideanSpace.inner_single_right, one_mul] at hy_orth
    exact hy_orth
  have hy_inr : ∀ j : B, (y : EuclideanSpace ℝ (Fin m ⊕ B)) (Sum.inr j) = 0 := fun j ↦ by
    have hyV : ⟪(y : EuclideanSpace ℝ (Fin m ⊕ B)), V (b j.1)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (W.mem_orthogonal (y : EuclideanSpace ℝ (Fin m ⊕ B))).mp y.2 (V (b j.1)) ⟨b j.1, rfl⟩
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at hyV
    have hinl : ∑ i : Fin m, inner ℝ ((y : EuclideanSpace ℝ (Fin m ⊕ B)) (Sum.inl i))
        (V (b j.1) (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hy_inl i]
    rw [hinl, zero_add] at hyV
    have hterm : ∀ r : B,
        inner ℝ ((y : EuclideanSpace ℝ (Fin m ⊕ B)) (Sum.inr r)) (V (b j.1) (Sum.inr r)) =
          if r = j then
            Real.sqrt (1 - lam j.1 / lam1) * (y : EuclideanSpace ℝ (Fin m ⊕ B)) (Sum.inr j)
          else 0 := fun r ↦ by
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, analysisIsometry_apply]
      simp only [complementExt, Sum.elim_inr, inner_smul_left, RCLike.conj_to_real]
      by_cases hrj : r = j
      · subst hrj
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one r.1,
          one_pow, mul_one, mul_comm]
      · rw [ite_eq_right (fun h ↦ hrj h), b.orthonormal.2 (fun h ↦ hrj (Subtype.ext h)),
          mul_zero, zero_mul]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hyV
    have hpos_j : 0 < Real.sqrt (1 - lam j.1 / lam1) :=
      Real.sqrt_pos.mpr (by linarith [(div_lt_one hlam1_pos).mpr j.2])
    exact (mul_eq_zero.mp hyV).resolve_left hpos_j.ne'
  have hy0 : (y : EuclideanSpace ℝ (Fin m ⊕ B)) = 0 := by
    ext p; rcases p with i | j <;> [exact hy_inl i; exact hy_inr j]
  have hy0' : y = 0 := Subtype.ext hy0
  exact hw_ne (by simpa [y] using congrArg U hy0')

/-- Given a unit-norm frame `Φ : Fin m → E` whose largest frame-operator eigenvalue `λ₁` has
multiplicity `k` and satisfies `1 < λ₁`, we have `k < m` and there exists a complementary
unit-norm frame `Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k))` satisfying
`⟪Ψ i, Ψ j⟫_ℝ = 1 / (1 - λ₁) * ⟪Φ i, Φ j⟫_ℝ` for all `i ≠ j`. -/
theorem exists_complement_unitNormFrame_of_one_lt_eigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hd : 0 < finrank ℝ E) {Φ : Fin m → E} (hΦ : IsUnitNormFrame ℝ Φ)
    (hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩) :
    let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
    let lam1 := lam ⟨0, hd⟩
    let k := (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦ lam j = lam1).card
    k < m ∧ ∃ Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k)),
      IsUnitNormFrame ℝ Ψ ∧
        ∀ i j : Fin m, i ≠ j → ⟪Ψ i, Ψ j⟫_ℝ = 1 / (1 - lam1) * ⟪Φ i, Φ j⟫_ℝ := by
  classical
  let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
  let lam1 := lam ⟨0, hd⟩
  let A : Finset (Fin (finrank ℝ E)) := Finset.univ.filter fun j ↦ lam j = lam1
  let k := A.card
  have hlam1_pos : 0 < lam1 := zero_lt_one.trans hlam
  have hdm : finrank ℝ E ≤ m := by simpa using IsFrame.finrank_le_card hΦ.isFrame
  have hk_le_dim : k ≤ finrank ℝ E := by simpa [k] using Finset.card_le_univ A
  have hk_lt_m : k < m := by
    by_contra hge
    have hkm : k = m := le_antisymm (hk_le_dim.trans hdm) (by omega)
    have hdim_m : finrank ℝ E = m := by omega
    have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; omega)
    have hsum : ∑ j : Fin (finrank ℝ E), lam j = (m : ℝ) := by
      dsimp only [lam]
      simpa only [Fintype.card_fin] using sum_eigenvalues_frameOp_eq_card hΦ.isUnitNorm
    have hconst : ∑ j : Fin (finrank ℝ E), lam j = (m : ℝ) * lam1 := by
      have hlam_eq : ∀ j : Fin (finrank ℝ E), lam j = lam1 := fun j ↦ by
        have hjA : j ∈ A := by rw [hA_univ]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hjA).2
      simp_rw [hlam_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim_m, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  let B := {j : Fin (finrank ℝ E) // lam j < lam1}
  have hant : Antitone lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues_antitone rfl
  have hB_card : Fintype.card B = finrank ℝ E - k := by
    rw [Fintype.card_subtype]
    have hcomp : (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦ lam j < lam1) =
        Finset.univ \ A := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, A]
      exact ⟨fun hlt ↦ hlt.ne, fun hne ↦
        lt_of_le_of_ne (hant (Fin.mk_le_mk.mpr (Nat.zero_le j.val))) hne⟩
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin]
  have hΦ_ext_pars : IsParseval ℝ (complementExt hd Φ) := isParseval_complementExt hd Φ hlam
  let V := hΦ_ext_pars.analysisIsometry
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m ⊕ B)) := LinearMap.range V.toLinearMap
  have hW_dim : finrank ℝ ↥W = finrank ℝ E := by
    simpa [W] using LinearMap.finrank_range_of_inj V.injective
  have hdim : finrank ℝ ↥Wᗮ = m - k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, hB_card, hW_dim] at hadd
    omega
  let U : ↥Wᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m - k)) :=
    (stdOrthonormalBasis ℝ ↥Wᗮ).equiv (EuclideanSpace.basisFun (Fin (m - k)) ℝ) (finCongr hdim)
  let s : ℝ := 1 / Real.sqrt (1 - 1 / lam1)
  have h1lam_pos : 0 < 1 - 1 / lam1 := by linarith [div_lt_one hlam1_pos |>.mpr hlam]
  have hs_pos : 0 < s := one_div_pos.mpr (Real.sqrt_pos.mpr h1lam_pos)
  have hs_sq : s ^ 2 = 1 / (1 - 1 / lam1) := by
    rw [one_div_pow, Real.sq_sqrt h1lam_pos.le, one_div]
  let Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k)) := fun i ↦ s • U (projFrame Wᗮ (Sum.inl i))
  have hW_inner : ∀ i j : Fin m,
      ⟪(projFrame W (Sum.inl i) : EuclideanSpace ℝ (Fin m ⊕ B)),
        (projFrame W (Sum.inl j) : EuclideanSpace ℝ (Fin m ⊕ B))⟫_ℝ =
        (1 / lam1) * ⟪Φ i, Φ j⟫_ℝ := fun i j ↦ by
    rw [coe_projFrame, coe_projFrame, starProjection_range_analysisIsometry_local hΦ_ext_pars,
      starProjection_range_analysisIsometry_local hΦ_ext_pars, V.inner_map_map]
    simp only [complementExt, Sum.elim_inl, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [← mul_assoc, one_div_mul_one_div, ← sq, Real.sq_sqrt hlam1_pos.le]
  have hproj_norm : ∀ i : Fin m, ‖projFrame Wᗮ (Sum.inl i)‖ ^ 2 = 1 - 1 / lam1 := fun i ↦ by
    rw [norm_projFrame_sq, norm_starProjection_orthogonal_single_sq W (Sum.inl i),
      ← norm_projFrame_sq W (Sum.inl i)]
    have hsq : ‖(projFrame W (Sum.inl i) : EuclideanSpace ℝ (Fin m ⊕ B))‖ ^ 2 = 1 / lam1 := by
      rw [← real_inner_self_eq_norm_sq, hW_inner i i, real_inner_self_eq_norm_sq,
        hΦ.isUnitNorm.norm_eq i, one_pow, mul_one]
    change 1 - ‖(projFrame W (Sum.inl i) : EuclideanSpace ℝ (Fin m ⊕ B))‖ ^ 2 = 1 - 1 / lam1
    rw [hsq]
  have hΨ_unit : IsUnitNorm Ψ := isUnitNorm_iff.mpr fun i ↦ by
    have hsq : ‖Ψ i‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, U.norm_map, mul_pow, hs_sq, hproj_norm i]
      field_simp [h1lam_pos.ne']
      exact div_self (sub_ne_zero.mpr hlam.ne')
    nlinarith [norm_nonneg (Ψ i)]
  have hΨ_frame : IsFrame ℝ Ψ := isFrame_projFrame_complementExt hd hlam hΦ_ext_pars U hs_pos
  have hinner : ∀ i j : Fin m, i ≠ j → ⟪Ψ i, Ψ j⟫_ℝ = 1 / (1 - lam1) * ⟪Φ i, Φ j⟫_ℝ := by
    intro i j hij
    have hinj : (Sum.inl i : Fin m ⊕ B) ≠ Sum.inl j := fun h ↦ hij (Sum.inl.inj h)
    have horth := eq_neg_of_add_eq_zero_right (inner_projFrame_orthogonal_local W hinj)
    change ⟪(projFrame Wᗮ (Sum.inl i) : EuclideanSpace ℝ (Fin m ⊕ B)),
        (projFrame Wᗮ (Sum.inl j) : EuclideanSpace ℝ (Fin m ⊕ B))⟫_ℝ =
      -⟪(projFrame W (Sum.inl i) : EuclideanSpace ℝ (Fin m ⊕ B)),
        (projFrame W (Sum.inl j) : EuclideanSpace ℝ (Fin m ⊕ B))⟫_ℝ at horth
    rw [hW_inner i j] at horth
    dsimp [Ψ]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, U.inner_map_map]
    change s * (s * ⟪(projFrame Wᗮ (Sum.inl i) : EuclideanSpace ℝ (Fin m ⊕ B)),
        (projFrame Wᗮ (Sum.inl j) : EuclideanSpace ℝ (Fin m ⊕ B))⟫_ℝ) = _
    rw [horth, ← mul_assoc, ← sq, hs_sq]
    have hlam_ne : 1 - lam1 ≠ 0 := by linarith
    field_simp [hlam1_pos.ne', h1lam_pos.ne', hlam_ne]
    have hdiv : -(1 - lam1) / (lam1 - 1) = 1 := by rw [neg_sub, div_self (by linarith)]
    calc -(⟪Φ i, Φ j⟫_ℝ * (1 - lam1) / (lam1 - 1))
        = ⟪Φ i, Φ j⟫_ℝ * (-(1 - lam1) / (lam1 - 1)) := by ring
      _ = ⟪Φ i, Φ j⟫_ℝ := by rw [hdiv, mul_one]
  exact ⟨hk_lt_m, Ψ, isUnitNormFrame_iff.mpr ⟨hΨ_frame, hΨ_unit⟩, hinner⟩

/-- Coherence transfer and Welch-type eigenvalue bound for a complementary unit-norm frame of a
Grassmannian frame `Φ` whose largest eigenvalue `λ₁` exceeds `1`. -/
theorem coherence_and_angle_bound_of_isGrassmannian_eigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hd : 0 < finrank ℝ E) {Φ : Fin m → E} (hΦg : IsGrassmannian ℝ Φ)
    (hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩)
    (Ψ : Fin m → EuclideanSpace ℝ
      (Fin (m - (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦
        (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl j =
          (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩).card)))
    (hΨ : IsUnitNormFrame ℝ Ψ)
    (hinner : ∀ i j : Fin m, i ≠ j →
      ⟪Ψ i, Ψ j⟫_ℝ =
        1 / (1 - (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩) * ⟪Φ i, Φ j⟫_ℝ) :
    let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
    let lam1 := lam ⟨0, hd⟩
    let k := (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦ lam j = lam1).card
    2 ≤ m ∧ coherence ℝ Ψ = coherence ℝ Φ / (lam1 - 1) ∧
      (lam1 - 1) * Real.sqrt ((k : ℝ) / (((m - k : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ))) ≤
        coherence ℝ Φ := by
  let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
  let lam1 := lam ⟨0, hd⟩
  let A : Finset (Fin (finrank ℝ E)) := Finset.univ.filter fun j ↦ lam j = lam1
  let k := A.card
  have hΦ := hΦg.isUnitNormFrame
  have hdm : finrank ℝ E ≤ m := by simpa using IsFrame.finrank_le_card hΦ.isFrame
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hd1 : finrank ℝ E = 1 := by omega
    have hsum : ∑ j : Fin (finrank ℝ E), lam j = (m : ℝ) := by
      dsimp only [lam]
      simpa only [Fintype.card_fin] using sum_eigenvalues_frameOp_eq_card hΦ.isUnitNorm
    have hsum1 : ∑ j : Fin (finrank ℝ E), lam j = lam1 := by
      rw [← (finCongr hd1).symm.sum_comp lam, Fin.sum_univ_one]; rfl
    rw [hm1, Nat.cast_one] at hsum
    linarith
  have hlamsub_pos : 0 < lam1 - 1 := by linarith
  have habs_inv : |1 / (1 - lam1)| = 1 / (lam1 - 1) := by
    rw [abs_of_neg (one_div_neg.mpr (by linarith)), one_div, one_div, ← inv_neg, neg_sub]
  have hcoh_Ψ : coherence ℝ Ψ = coherence ℝ Φ / (lam1 - 1) := by
    refine le_antisymm ?_ ?_
    · refine (coherence_le_iff (div_nonneg (coherence_nonneg Φ) hlamsub_pos.le)).mpr fun i j hij ↦
        ?_
      rw [hinner i j hij, norm_mul, Real.norm_eq_abs, habs_inv, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_inner_le_coherence Φ hij) hlamsub_pos.le
    · rw [div_le_iff₀ hlamsub_pos]
      refine (coherence_le_iff (mul_nonneg (coherence_nonneg Ψ) hlamsub_pos.le)).mpr fun i j hij ↦
        ?_
      have hi := norm_inner_le_coherence (𝕜 := ℝ) Ψ hij
      rwa [hinner i j hij, norm_mul, Real.norm_eq_abs, habs_inv, one_div_mul_eq_div,
        div_le_iff₀ hlamsub_pos] at hi
  have hk_lt_m : k < m := by
    have hm_pos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin (m - k))) := by
      by_contra h0
      have hsub : Subsingleton (EuclideanSpace ℝ (Fin (m - k))) :=
        (Module.finrank_zero_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin (m - k)))).mp (by omega)
      have hnorm : ‖Ψ ⟨0, by omega⟩‖ = 1 := hΨ.isUnitNorm.norm_eq ⟨0, by omega⟩
      rw [Subsingleton.elim (Ψ ⟨0, by omega⟩) 0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    rw [finrank_euclideanSpace_fin] at hm_pos
    have hk1 : 1 ≤ k :=
      Finset.card_pos.mpr ⟨⟨0, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  have hwb := welchBound_le_coherence hΨ
  rw [Fintype.card_fin, finrank_euclideanSpace_fin,
    welchBound_eq_sqrt (by omega : 0 < m - k) hm2, hcoh_Ψ] at hwb
  have hsub_cast : (m : ℝ) - ((m - k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub hk_lt_m.le]; ring
  have hm1_cast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hsub_cast, hm1_cast] at hwb
  have hbound : (lam1 - 1) * Real.sqrt ((k : ℝ) / (((m - k : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ))) ≤
      coherence ℝ Φ := by
    rw [le_div_iff₀ hlamsub_pos] at hwb
    linarith
  exact ⟨hm2, hcoh_Ψ, hbound⟩

/-- Welch-type coherence lower bound directly on `Φ` in terms of its largest eigenvalue `λ₁` and
multiplicity `k`. -/
theorem angle_bound_of_isGrassmannian_eigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hd : 0 < finrank ℝ E) {Φ : Fin m → E} (hΦg : IsGrassmannian ℝ Φ)
    (hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩) :
    let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
    let lam1 := lam ⟨0, hd⟩
    let k := (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦ lam j = lam1).card
    2 ≤ m ∧
      (lam1 - 1) * Real.sqrt ((k : ℝ) / (((m - k : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ))) ≤
        coherence ℝ Φ := by
  obtain ⟨_, Ψ, hΨ, hinner⟩ :=
    exists_complement_unitNormFrame_of_one_lt_eigenvalue hd hΦg.isUnitNormFrame hlam
  have hres := coherence_and_angle_bound_of_isGrassmannian_eigenvalue hd hΦg hlam Ψ hΨ hinner
  exact ⟨hres.1, hres.2.2⟩

/-- Combined Complement Eigenvalue Theorem under `1 < λ₁`: for a Grassmannian frame `Φ : Fin m → E`
whose largest frame-operator eigenvalue `λ₁` has multiplicity `k` and satisfies `1 < λ₁`, we have
`k < m`, `2 ≤ m`, and there exists a unit-norm frame `Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k))`
satisfying `⟪Ψ i, Ψ j⟫_ℝ = 1 / (1 - λ₁) * ⟪Φ i, Φ j⟫_ℝ` for `i ≠ j`,
`coherence ℝ Ψ = coherence ℝ Φ / (λ₁ - 1)`, and
`(λ₁ - 1) * √(k / ((m - k)(m - 1))) ≤ coherence ℝ Φ`. -/
theorem exists_complement_unitNormFrame_and_angle_bound_of_isGrassmannian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hd : 0 < finrank ℝ E) {Φ : Fin m → E} (hΦg : IsGrassmannian ℝ Φ)
    (hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩) :
    let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
    let lam1 := lam ⟨0, hd⟩
    let k := (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦ lam j = lam1).card
    k < m ∧ 2 ≤ m ∧ ∃ Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k)),
      IsUnitNormFrame ℝ Ψ ∧
        (∀ i j : Fin m, i ≠ j → ⟪Ψ i, Ψ j⟫_ℝ = 1 / (1 - lam1) * ⟪Φ i, Φ j⟫_ℝ) ∧
        coherence ℝ Ψ = coherence ℝ Φ / (lam1 - 1) ∧
        (lam1 - 1) * Real.sqrt ((k : ℝ) / (((m - k : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ))) ≤
          coherence ℝ Φ := by
  obtain ⟨hk_lt_m, Ψ, hΨ, hinner⟩ :=
    exists_complement_unitNormFrame_of_one_lt_eigenvalue hd hΦg.isUnitNormFrame hlam
  obtain ⟨hm2, hcoh_Ψ, hbound⟩ :=
    coherence_and_angle_bound_of_isGrassmannian_eigenvalue hd hΦg hlam Ψ hΨ hinner
  exact ⟨hk_lt_m, hm2, Ψ, hΨ, hinner, hcoh_Ψ, hbound⟩

/-- Combined Complement Eigenvalue Theorem assuming `0 < finrank ℝ E < m`: every redundant
Grassmannian frame `Φ : Fin m → E` satisfies `1 < λ₁` and admits a complementary unit-norm frame
`Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k))` with scaled coherence and Welch bound. -/
theorem exists_complement_unitNormFrame_and_angle_bound_of_finrank_lt_card {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hd : 0 < finrank ℝ E) (hcard : finrank ℝ E < m) {Φ : Fin m → E}
    (hΦg : IsGrassmannian ℝ Φ) :
    let lam := (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl
    let lam1 := lam ⟨0, hd⟩
    let k := (Finset.univ.filter fun j : Fin (finrank ℝ E) ↦ lam j = lam1).card
    1 < lam1 ∧ k < m ∧ 2 ≤ m ∧ ∃ Ψ : Fin m → EuclideanSpace ℝ (Fin (m - k)),
      IsUnitNormFrame ℝ Ψ ∧
        (∀ i j : Fin m, i ≠ j → ⟪Ψ i, Ψ j⟫_ℝ = 1 / (1 - lam1) * ⟪Φ i, Φ j⟫_ℝ) ∧
        coherence ℝ Ψ = coherence ℝ Φ / (lam1 - 1) ∧
        (lam1 - 1) * Real.sqrt ((k : ℝ) / (((m - k : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ))) ≤
          coherence ℝ Φ := by
  have hlam : 1 < (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩ :=
    one_lt_max_eigenvalue_of_finrank_lt_card hd hΦg.isUnitNormFrame (by simpa using hcard)
  obtain ⟨hk_lt_m, hm2, Ψ, hΨ, hinner, hcoh_Ψ, hbound⟩ :=
    exists_complement_unitNormFrame_and_angle_bound_of_isGrassmannian hd hΦg hlam
  exact ⟨hlam, hk_lt_m, hm2, Ψ, hΨ, hinner, hcoh_Ψ, hbound⟩

end ComplementEigenvalue

end Papers.arxiv_2202_07062
