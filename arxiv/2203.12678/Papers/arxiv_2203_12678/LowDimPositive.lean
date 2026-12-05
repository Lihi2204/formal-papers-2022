module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Laura De Carli, Tin T.
   Tran, "Piecewise scalable frames", arXiv:2203.12678, https://arxiv.org/abs/2203.12678, DOI:
   https://doi.org/10.1016/j.laa.2024.04.008. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12678.Characterizations

/-!
# Piecewise Scalability of Frames in Three- and Four-Dimensional Real Hilbert Spaces

Positive piecewise scalability theorems in low-dimensional real Hilbert spaces under standard Lean
axioms: extension of piecewise Parseval scalings from embedded subfamilies to ambient frames,
universal rank-one piecewise scalability of every finite frame in a three-dimensional real Hilbert
space (and `EuclideanSpace ℝ (Fin 3)`), rank-two piecewise scalability of finite frames in a
four-dimensional real Hilbert space admitting four linearly independent frame vectors with two
orthogonality relations and one non-orthogonality relation, and explicit unit-norm non-scalable
frame witnesses in `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- **Subfamily extension**:
  `IsPiecewiseScalableWith.of_comp_embedding`, `IsPiecewiseScalable.of_comp_embedding`.
- **Three-dimensional real Hilbert spaces**:
  `exists_rank_one_isPiecewiseScalableWith_of_finrank_three`,
  `isPiecewiseScalable_of_finrank_three`, `isPiecewiseScalable_euclideanSpace_finThree`,
  `nonScalableUnitFrameFinThree`, `norm_nonScalableUnitFrameFinThree`,
  `isFrame_nonScalableUnitFrameFinThree`, `not_isScalable_nonScalableUnitFrameFinThree`,
  `isPiecewiseScalable_nonScalableUnitFrameFinThree`.
- **Four-dimensional real Hilbert spaces**:
  `exists_rank_two_isPiecewiseScalableWith_of_finrank_four_ortho`,
  `isPiecewiseScalable_of_finrank_four_ortho_triple`,
  `isPiecewiseScalable_euclideanSpace_finFour_of_ortho_triple`,
  `orthoTripleUnitFrameFinFour`, `norm_orthoTripleUnitFrameFinFour`,
  `linearIndependent_orthoTripleUnitFrameFinFour`, `isFrame_orthoTripleUnitFrameFinFour`,
  `not_isScalable_orthoTripleUnitFrameFinFour`,
  `exists_rank_two_isPiecewiseScalableWith_orthoTripleUnitFrameFinFour`,
  `isPiecewiseScalable_orthoTripleUnitFrameFinFour`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`), Section 4:
- Theorem  (`lines 554–584`),
- Rank-2 sufficient condition in `ℝ^4` (`lines 715–751`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Subfamily Extension of Piecewise Scalability -/

section SubfamilyExtension

variable {𝕜 E ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι] [Fintype ι']

/-- If `Φ : ι → E` is a finite frame and an embedded subfamily `Φ ∘ idx` (`idx : ι' ↪ ι`) is
piecewise scalable with respect to `P`, then extending the scaling constants by `0` outside
`Set.range idx` shows that `Φ` is piecewise scalable with respect to `P`. -/
theorem IsPiecewiseScalableWith.of_comp_embedding {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (idx : ι' ↪ ι) {P : E →L[𝕜] E} (hsub : IsPiecewiseScalableWith 𝕜 P (Φ ∘ idx)) :
    IsPiecewiseScalableWith 𝕜 P Φ := by
  classical
  rw [isPiecewiseScalableWith_iff] at hsub ⊢
  obtain ⟨_, hP, a₀, b₀, hp₀⟩ := hsub
  let ext0 : (ι' → ℝ) → ι → ℝ := fun f i ↦ if h : ∃ k : ι', idx k = i then f h.choose else 0
  have hext_idx : ∀ (f : ι' → ℝ) (k : ι'), ext0 f (idx k) = f k := fun f k ↦ by
    dsimp only [ext0]
    split_ifs with hex
    · exact congrArg f (idx.injective hex.choose_spec)
    · exact absurd ⟨k, rfl⟩ hex
  refine ⟨hΦ, hP, ext0 a₀, ext0 b₀, isParseval_iff.mpr fun x ↦ ?_⟩
  let g : ι → ℝ :=
    fun i ↦ ‖⟪(ext0 a₀ i : 𝕜) • P (Φ i) + (ext0 b₀ i : 𝕜) • (1 - P) (Φ i), x⟫_𝕜‖ ^ 2
  have hmap : ∑ i : ι, g i = ∑ i ∈ Finset.univ.map idx, g i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnex : ¬ ∃ k : ι', idx k = i := by
      simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hi
    simp [g, ext0, hnex]
  change ∑ i : ι, g i = ‖x‖ ^ 2
  rw [hmap, Finset.sum_map]
  have hcongr : ∑ k : ι', g (idx k) =
      ∑ k : ι', ‖⟪(a₀ k : 𝕜) • P (Φ (idx k)) + (b₀ k : 𝕜) • (1 - P) (Φ (idx k)), x⟫_𝕜‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [g, hext_idx a₀ k, hext_idx b₀ k]
  rw [hcongr]
  exact isParseval_iff.mp hp₀ x

/-- If `Φ : ι → E` is a finite frame and an embedded subfamily `Φ ∘ idx` is piecewise scalable,
then `Φ` is piecewise scalable. -/
theorem IsPiecewiseScalable.of_comp_embedding {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) (idx : ι' ↪ ι)
    (hsub : IsPiecewiseScalable 𝕜 (Φ ∘ idx)) : IsPiecewiseScalable 𝕜 Φ := by
  rw [isPiecewiseScalable_iff] at hsub ⊢
  obtain ⟨P, hPW⟩ := hsub
  exact ⟨P, hPW.of_comp_embedding hΦ idx⟩

end SubfamilyExtension

/-! ### Universal Piecewise Scalability in Three-Dimensional Real Hilbert Spaces -/

section ThreeDimensional

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

private lemma inner_one_sub_proj_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (x y : E) : ⟪(1 - P) x, (1 - P) y⟫_ℝ = ⟪x, y⟫_ℝ - ⟪P x, P y⟫_ℝ := by
  have hx : P x + (1 - P) x = x := by simp
  have hy : P y + (1 - P) y = y := by simp
  have h1 : ⟪P x, (1 - P) y⟫_ℝ = 0 := inner_proj_one_sub_eq_zero (𝕜 := ℝ) hP x y
  have h2 : ⟪(1 - P) x, P y⟫_ℝ = 0 := inner_one_sub_proj_eq_zero (𝕜 := ℝ) hP x y
  calc ⟪(1 - P) x, (1 - P) y⟫_ℝ
      = ⟪P x + (1 - P) x, P y + (1 - P) y⟫_ℝ - ⟪P x, P y⟫_ℝ -
          ⟪P x, (1 - P) y⟫_ℝ - ⟪(1 - P) x, P y⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right]; ring
    _ = ⟪x, y⟫_ℝ - ⟪P x, P y⟫_ℝ := by rw [hx, hy, h1, h2]; ring

private lemma inner_self_starProjection_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsStarProjection T)
    (x : E) : ⟪x, T x⟫_ℝ = ‖T x‖ ^ 2 := by
  have hsym : ⟪T x, T x⟫_ℝ = ⟪x, T (T x)⟫_ℝ := hT.isSelfAdjoint.isSymmetric x (T x)
  have hidem : T (T x) = T x := DFunLike.congr_fun hT.isIdempotentElem.eq x
  rw [← real_inner_self_eq_norm_sq, hsym, hidem]

private lemma one_sub_starProjection_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x : E} :
    (1 - K.starProjection) x = 0 ↔ x ∈ K := by
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

private lemma one_sub_starProjection_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) (x : E) :
    (1 - K.starProjection) x ∈ Kᗮ := by
  rw [← Submodule.starProjection_orthogonal']
  exact Submodule.starProjection_apply_mem Kᗮ x

private lemma exists_unit_mem_orthogonal_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3) (x₀ x₁ : E) :
    ∃ z : E, ‖z‖ = 1 ∧ z ∈ (Submodule.span ℝ ({x₀, x₁} : Set E))ᗮ ∧
      z ∉ Submodule.span ℝ ({x₀, x₁} : Set E) := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ ({x₀, x₁} : Set E)
  have hfinS : finrank ℝ S ≤ 2 := (finrank_span_le_card (R := ℝ) ({x₀, x₁} : Set E)).trans
    (by simpa using Finset.card_insert_le x₀ {x₁})
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  have hpos : 0 < finrank ℝ Sᗮ := by omega
  have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Sᗮ)
  let z : E := ‖(z₀ : E)‖⁻¹ • (z₀ : E)
  have hz_norm : ‖z‖ = 1 := norm_inv_norm_smul (Subtype.coe_ne_coe.mpr hz₀)
  have hz_orth : z ∈ Sᗮ := Sᗮ.smul_mem ‖(z₀ : E)‖⁻¹ z₀.2
  refine ⟨z, hz_norm, hz_orth, fun hzS ↦ ?_⟩
  have hz0 : z = 0 :=
    (Submodule.mem_bot ℝ).mp (Submodule.inf_orthogonal_eq_bot S ▸ ⟨hzS, hz_orth⟩)
  simp [hz0] at hz_norm

private lemma exists_rank_one_proj_of_unit_nonneg_finThree {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hdim : finrank ℝ E = 3) {v : Fin 3 → E}
    (hli : LinearIndependent ℝ v) (hnorm : ∀ k, ‖v k‖ = 1) (ha_nonneg : 0 ≤ ⟪v 0, v 1⟫_ℝ) :
    ∃ P : E →L[ℝ] E, finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 1 ∧
      IsPiecewiseScalableWith ℝ P v := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let a : ℝ := ⟪v 0, v 1⟫_ℝ
  have ha_le : a ≤ 1 := by simpa [a, hnorm 0, hnorm 1] using real_inner_le_norm (v 0) (v 1)
  have ha_ne : a ≠ 1 := fun ha1 ↦ by
    have hsq : ‖v 0 - v 1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm 0, hnorm 1]; change 1 ^ 2 - 2 * a + 1 ^ 2 = 0; rw [ha1]; ring
    exact absurd (hli.injective (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))))
      (by decide)
  have ha_lt : a < 1 := lt_of_le_of_ne ha_le ha_ne
  have h1a_pos : 0 < 1 - a := by linarith
  have h1pa_pos : 0 < 1 + a := by linarith
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  obtain ⟨z, hz_norm, hz_orth, hz_not_mem⟩ := exists_unit_mem_orthogonal_pair hdim (v 0) (v 1)
  let S : Submodule ℝ E := Submodule.span ℝ ({v 0, v 1} : Set E)
  have hv0S : v 0 ∈ S := Submodule.subset_span (by simp)
  have hv1S : v 1 ∈ S := Submodule.subset_span (by simp)
  have hz_v0 : ⟪v 0, z⟫_ℝ = 0 := hz_orth (v 0) hv0S
  have hz_v1 : ⟪v 1, z⟫_ℝ = 0 := hz_orth (v 1) hv1S
  let lam : ℝ := Real.sqrt (a / (1 - a ^ 2))
  have hlam_sq : lam ^ 2 = a / (1 - a ^ 2) := Real.sq_sqrt (div_nonneg ha_nonneg h1a2_pos.le)
  let u : ℝ → E := fun μ ↦ μ • (v 0 + v 1) + z
  have hv2_not_both_orth : ⟪v 2, u lam⟫_ℝ ≠ 0 ∨ ⟪v 2, u (-lam)⟫_ℝ ≠ 0 := by
    by_contra! hboth
    have hsum_u : u lam + u (-lam) = (2 : ℝ) • z := by dsimp only [u]; rw [neg_smul]; module
    have hv2z : ⟪v 2, z⟫_ℝ = 0 := by
      have h2z : ⟪v 2, u lam + u (-lam)⟫_ℝ = 0 := by
        rw [inner_add_right, hboth.1, hboth.2, add_zero]
      rw [hsum_u, real_inner_smul_right] at h2z; linarith
    let B : Module.Basis (Fin 3) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
      simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank] using B.span_eq
    have hz_mem : z ∈ Submodule.span ℝ (Set.range v) := by rw [hspan_v]; trivial
    have hzz : ⟪z, z⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪y, z⟫_ℝ = 0) ?_ (inner_zero_left z)
        (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
        (fun c _ _ h1 ↦ by rw [real_inner_smul_left, h1, mul_zero]) hz_mem
      rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption
    exact zero_ne_one ((norm_eq_zero.mpr (inner_self_eq_zero.mp hzz)).symm.trans hz_norm)
  have hmain : ∀ μ : ℝ, μ ^ 2 = a / (1 - a ^ 2) → ⟪v 2, u μ⟫_ℝ ≠ 0 →
      ∃ P : E →L[ℝ] E, finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 1 ∧
        IsPiecewiseScalableWith ℝ P v := by
    intro μ hμ_sq hv2u
    let U : Submodule ℝ E := ℝ ∙ u μ
    let P : E →L[ℝ] E := U.starProjection
    have hP : IsStarProjection P := isStarProjection_starProjection
    have hsum_norm_sq : ‖v 0 + v 1‖ ^ 2 = 2 * (1 + a) := by
      rw [norm_add_sq_real, hnorm 0, hnorm 1]; change 1 ^ 2 + 2 * a + 1 ^ 2 = 2 * (1 + a); ring
    have hu_norm_sq : ‖u μ‖ ^ 2 = 2 * μ ^ 2 * (1 + a) + 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsum_norm_sq,
        real_inner_smul_left, inner_add_left, hz_v0, hz_v1, hz_norm]; ring
    have h1ma : 1 - a ≠ 0 := h1a_pos.ne'
    have h1pa : 1 + a ≠ 0 := h1pa_pos.ne'
    have h1a2 : 1 - a ^ 2 = (1 - a) * (1 + a) := by ring
    have hu_norm_sq_val : ‖u μ‖ ^ 2 = (1 + a) / (1 - a) := by
      rw [hu_norm_sq, hμ_sq, h1a2]; field_simp [h1ma, h1pa]; ring
    have hu_pos : 0 < ‖u μ‖ ^ 2 := hu_norm_sq_val ▸ div_pos h1pa_pos h1a_pos
    have hu_ne : u μ ≠ 0 := fun hu0 ↦ by simp [hu0] at hu_pos
    have hrankP : finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 1 := by
      change finrank ℝ U.starProjection.range = 1
      rw [Submodule.range_starProjection, finrank_span_singleton hu_ne]
    have hv0_u : ⟪u μ, v 0⟫_ℝ = μ * (1 + a) := by
      rw [real_inner_comm]; dsimp only [u]
      rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
        hnorm 0, hz_v0]; change μ * (1 ^ 2 + a) + 0 = μ * (1 + a); ring
    have hv1_u : ⟪u μ, v 1⟫_ℝ = μ * (1 + a) := by
      rw [real_inner_comm]; dsimp only [u]
      rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_comm (v 0) (v 1),
        real_inner_self_eq_norm_sq, hnorm 1, hz_v1]
      change μ * (a + 1 ^ 2) + 0 = μ * (1 + a); ring
    have horth01 : ⟪(1 - P) (v 0), (1 - P) (v 1)⟫_ℝ = 0 := by
      rw [inner_one_sub_proj_eq_sub hP, Submodule.starProjection_singleton ℝ (v 0),
        Submodule.starProjection_singleton ℝ (v 1), real_inner_smul_left (x := u μ),
        real_inner_smul_right (y := u μ), real_inner_self_eq_norm_sq, hv0_u, hv1_u,
        hu_norm_sq_val]
      change a - _ = 0
      have hμ_val : μ ^ 2 = a / ((1 - a) * (1 + a)) := by rw [← h1a2, hμ_sq]
      calc a - μ * (1 + a) / ((1 + a) / (1 - a)) * (μ * (1 + a) / ((1 + a) / (1 - a)) *
            ((1 + a) / (1 - a)))
          = a - μ ^ 2 * (1 + a) ^ 2 / ((1 + a) / (1 - a)) := by field_simp [h1ma, h1pa]
        _ = 0 := by rw [hμ_val]; field_simp [h1ma, h1pa]; ring
    have hnot_mem_U : ∀ x ∈ S, x ≠ 0 → (1 - P) x ≠ 0 := fun x hxS hx0 hPx ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        ((one_sub_starProjection_eq_zero_iff U).mp hPx)
      have hc0 : c ≠ 0 := fun h0 ↦ hx0 (by rw [← hc, h0, zero_smul])
      have hcz : c • z = x - (c * μ) • (v 0 + v 1) := by dsimp only [u] at hc; rw [← hc]; module
      have hczS : c • z ∈ S := hcz.symm ▸ S.sub_mem hxS (S.smul_mem (c * μ) (S.add_mem hv0S hv1S))
      exact hz_not_mem (by simpa [inv_smul_smul₀ hc0] using S.smul_mem c⁻¹ hczS)
    have hQv0 : (1 - P) (v 0) ≠ 0 :=
      hnot_mem_U (v 0) hv0S (fun h0 ↦ by have h := hnorm 0; simp [h0] at h)
    have hQv1 : (1 - P) (v 1) ≠ 0 :=
      hnot_mem_U (v 1) hv1S (fun h1 ↦ by have h := hnorm 1; simp [h1] at h)
    have hPv2 : P (v 2) ≠ 0 := fun h0 ↦ by
      have hu_v2 := ((Submodule.starProjection_apply_eq_zero_iff U).mp h0) (u μ)
        (Submodule.mem_span_singleton_self (u μ))
      rw [real_inner_comm] at hu_v2; exact hv2u hu_v2
    let B : Module.Basis (Fin 3) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    have hv_frame : IsFrame ℝ v := isFrame_iff_span_range_eq_top.mpr
      (by simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank] using B.span_eq)
    have hPW_one_sub : IsPiecewiseScalableWith ℝ (1 - P) v := by
      refine isPiecewiseScalableWith_of_orthogonal_card_pred hv_frame hP.one_sub {0, 1}
        (by rw [hdim]; decide) ?_ ?_ ⟨2, by decide, by simpa only [sub_sub_cancel] using hPv2⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · exact hQv0
        · rw [Finset.mem_singleton.mp hi1]; exact hQv1
      · intro i hi k hk hik
        rcases Finset.mem_insert.mp hi with rfl | hi1 <;>
          rcases Finset.mem_insert.mp hk with rfl | hk1
        · exact absurd rfl hik
        · rw [Finset.mem_singleton.mp hk1]; exact horth01
        · rw [Finset.mem_singleton.mp hi1, real_inner_comm]; exact horth01
        · exact absurd ((Finset.mem_singleton.mp hi1).trans
            (Finset.mem_singleton.mp hk1).symm) hik
    exact ⟨P, hrankP, (isPiecewiseScalableWith_one_sub_iff P v).mp hPW_one_sub⟩
  rcases hv2_not_both_orth with hpos | hneg
  · exact hmain lam hlam_sq hpos
  · exact hmain (-lam) (by rw [neg_sq, hlam_sq]) hneg

private lemma exists_rank_one_proj_of_linearIndependent_finThree {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (hdim : finrank ℝ E = 3)
    {Ψ : Fin 3 → E} (hli : LinearIndependent ℝ Ψ) :
    ∃ P : E →L[ℝ] E, finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 1 ∧
      IsPiecewiseScalableWith ℝ P Ψ := by
  have hΨ_ne : ∀ k, Ψ k ≠ 0 := hli.ne_zero
  let ε : Fin 3 → ℝ := fun k ↦
    if k = 0 ∧ ⟪‖Ψ 0‖⁻¹ • Ψ 0, ‖Ψ 1‖⁻¹ • Ψ 1⟫_ℝ < 0 then -1 else 1
  have hε : ∀ k, ε k = 1 ∨ ε k = -1 := fun k ↦ by dsimp only [ε]; split_ifs <;> simp
  let c : Fin 3 → ℝ := fun k ↦ ε k * ‖Ψ k‖⁻¹
  have hc_ne : ∀ k, c k ≠ 0 := fun k ↦ mul_ne_zero
    (by rcases hε k with hk | hk <;> rw [hk] <;> norm_num)
    (inv_ne_zero (norm_ne_zero_iff.mpr (hΨ_ne k)))
  let v : Fin 3 → E := fun k ↦ c k • Ψ k
  have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    have hε_abs : |ε k| = 1 := by rcases hε k with hk | hk <;> rw [hk] <;> norm_num
    rw [show v k = ε k • (‖Ψ k‖⁻¹ • Ψ k) by simp [v, c, mul_smul], norm_smul, Real.norm_eq_abs,
      hε_abs, one_mul, norm_inv_norm_smul (hΨ_ne k)]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg k
    have hg' : ∑ i : Fin 3, (g i * c i) • Ψ i = 0 := by simpa only [v, mul_smul] using hg
    exact (mul_eq_zero.mp (hli (fun i ↦ g i * c i) hg' k)).resolve_right (hc_ne k)
  have ha_nonneg : 0 ≤ ⟪v 0, v 1⟫_ℝ := by
    have hv1 : v 1 = ‖Ψ 1‖⁻¹ • Ψ 1 := by simp [v, c, ε]
    have hv0 : v 0 = ε 0 • (‖Ψ 0‖⁻¹ • Ψ 0) := by simp [v, c, mul_smul]
    rw [hv0, hv1, real_inner_smul_left]
    by_cases hlt : ⟪‖Ψ 0‖⁻¹ • Ψ 0, ‖Ψ 1‖⁻¹ • Ψ 1⟫_ℝ < 0
    · have hε0 : ε 0 = -1 := by simp [ε, hlt]
      rw [hε0]; linarith
    · have hε0 : ε 0 = 1 := by simp [ε, hlt]
      rw [hε0]; linarith
  obtain ⟨P, hrankP, hPW_v⟩ :=
    exists_rank_one_proj_of_unit_nonneg_finThree hdim hv_li hv_norm ha_nonneg
  exact ⟨P, hrankP, (isPiecewiseScalableWith_smul_real_iff (𝕜 := ℝ) hc_ne P Ψ).mp hPW_v⟩

/-- Every finite frame `Φ : ι → E` in a three-dimensional real Hilbert space `E` is piecewise
scalable with respect to a rank-one orthogonal projection `P : E →L[ℝ] E`. -/
theorem exists_rank_one_isPiecewiseScalableWith_of_finrank_three {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (hdim : finrank ℝ E = 3) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) :
    ∃ P : E →L[ℝ] E, finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 1 ∧
      IsPiecewiseScalableWith ℝ P Φ := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span ℝ (Set.range Φ) = ⊤ := isFrame_iff_span_range_eq_top.mp hΦ
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (Set.range Φ)
  let B : Module.Basis s ℝ E := Module.Basis.mk hli_s (by rw [Subtype.range_coe, hspan_s, hspan])
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex B
  have hcard_s : Fintype.card s = 3 := by rw [← hdim, Module.finrank_eq_card_basis B]
  let e : Fin 3 ≃ s := (Fintype.equivOfCardEq hcard_s).symm
  let f : Fin 3 → ι := fun k ↦ (hs_sub (e k).2).choose
  have hf_eq : ∀ k : Fin 3, Φ (f k) = (e k : E) := fun k ↦ (hs_sub (e k).2).choose_spec
  let idx : Fin 3 ↪ ι := ⟨f, fun k₁ k₂ hk ↦
    e.injective (Subtype.ext (by rw [← hf_eq k₁, ← hf_eq k₂, hk]))⟩
  have hli_Ψ : LinearIndependent ℝ (Φ ∘ idx) := by
    have hcomp : Φ ∘ idx = (fun x : s ↦ (x : E)) ∘ e := by ext k; exact hf_eq k
    rw [hcomp]; exact hli_s.comp e e.injective
  obtain ⟨P, hrankP, hPW_sub⟩ := exists_rank_one_proj_of_linearIndependent_finThree hdim hli_Ψ
  exact ⟨P, hrankP, hPW_sub.of_comp_embedding hΦ idx⟩

/-- **Universal piecewise scalability in three-dimensional real Hilbert spaces.** Every finite
frame `Φ : ι → E` on a real Hilbert space `E` of dimension `3` is piecewise scalable. -/
theorem isPiecewiseScalable_of_finrank_three {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] (hdim : finrank ℝ E = 3)
    {Φ : ι → E} (hΦ : IsFrame ℝ Φ) : IsPiecewiseScalable ℝ Φ := by
  obtain ⟨P, _, hPW⟩ := exists_rank_one_isPiecewiseScalableWith_of_finrank_three hdim hΦ
  exact hPW.isPiecewiseScalable

/-- Every finite frame on `EuclideanSpace ℝ (Fin 3)` is piecewise scalable. -/
theorem isPiecewiseScalable_euclideanSpace_finThree {ι : Type*} [Fintype ι]
    {Φ : ι → EuclideanSpace ℝ (Fin 3)} (hΦ : IsFrame ℝ Φ) : IsPiecewiseScalable ℝ Φ :=
  isPiecewiseScalable_of_finrank_three (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hΦ

/-- Explicit unit-norm 3-vector frame `((3/5, 4/5, 0), (0, 3/5, 4/5), (4/5, 0, 3/5))` on
`EuclideanSpace ℝ (Fin 3)` that is not scalable yet is piecewise scalable. -/
def nonScalableUnitFrameFinThree : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ WithLp.toLp 2
    (![![(3 : ℝ) / 5, 4 / 5, 0], ![0, (3 : ℝ) / 5, 4 / 5], ![(4 : ℝ) / 5, 0, 3 / 5]] i)

/-- Definitional vector formula for `nonScalableUnitFrameFinThree`. -/
theorem nonScalableUnitFrameFinThree_def (i : Fin 3) :
    nonScalableUnitFrameFinThree i = WithLp.toLp 2
      (![![(3 : ℝ) / 5, 4 / 5, 0], ![0, (3 : ℝ) / 5, 4 / 5], ![(4 : ℝ) / 5, 0, 3 / 5]] i) := by
  rfl

@[simp, grind =]
theorem nonScalableUnitFrameFinThree_apply (i j : Fin 3) :
    nonScalableUnitFrameFinThree i j =
      (![![(3 : ℝ) / 5, 4 / 5, 0], ![0, (3 : ℝ) / 5, 4 / 5], ![(4 : ℝ) / 5, 0, 3 / 5]] i) j := by
  rfl

/-- Every vector of `nonScalableUnitFrameFinThree` has unit norm. -/
theorem norm_nonScalableUnitFrameFinThree (i : Fin 3) :
    ‖nonScalableUnitFrameFinThree i‖ = 1 := by
  have hsq : ‖nonScalableUnitFrameFinThree i‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; fin_cases i <;> simp <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `nonScalableUnitFrameFinThree` is a finite frame on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_nonScalableUnitFrameFinThree : IsFrame ℝ nonScalableUnitFrameFinThree := by
  have hli : LinearIndependent ℝ nonScalableUnitFrameFinThree := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, nonScalableUnitFrameFinThree_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  exact isFrame_iff_span_range_eq_top.mpr
    (by simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank] using B.span_eq)

/-- `nonScalableUnitFrameFinThree` is not scalable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isScalable_nonScalableUnitFrameFinThree :
    ¬ IsScalable ℝ nonScalableUnitFrameFinThree := by
  rw [isScalable_iff_orthogonal_basis (by simp)]
  rintro ⟨_, horth⟩
  have h01 := horth (by decide : (0 : Fin 3) ≠ 1)
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h01

/-- `nonScalableUnitFrameFinThree` is piecewise scalable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPiecewiseScalable_nonScalableUnitFrameFinThree :
    IsPiecewiseScalable ℝ nonScalableUnitFrameFinThree :=
  isPiecewiseScalable_euclideanSpace_finThree isFrame_nonScalableUnitFrameFinThree

end ThreeDimensional

/-! ### Rank-Two Piecewise Scalability in Four-Dimensional Real Hilbert Spaces -/

section FourDimensional

private lemma mem_span_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v₁ v₂ v₃ x : E) :
    x ∈ Submodule.span ℝ ({v₁, v₂, v₃} : Set E) ↔
      ∃ a b c : ℝ, a • v₁ + b • v₂ + c • v₃ = x := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, y, hy, rfl⟩
    obtain ⟨b, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨a, b, c, by abel⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨a, b • v₂ + c • v₃,
      Submodule.mem_span_insert.mpr ⟨b, c • v₃, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩,
      by abel⟩

private lemma starProjection_span_orthonormal_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (x : E) :
    (Submodule.span ℝ ({u, v} : Set E)).starProjection x =
      ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v := by
  let W : Submodule ℝ E := Submodule.span ℝ ({u, v} : Set E)
  have hmem : ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v ∈ W :=
    W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun y hy ↦ ?_
  refine Submodule.span_induction (p := fun y _ ↦ ⟪x - (⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v), y⟫_ℝ = 0)
    ?_ (inner_zero_right _)
    (fun q₁ q₂ _ _ hq₁ hq₂ ↦ by rw [inner_add_right, hq₁, hq₂, add_zero])
    (fun c q _ hq ↦ by rw [real_inner_smul_right, hq, mul_zero]) hy
  intro q hq
  rcases Set.mem_insert_iff.mp hq with hqu | hqv
  · rw [hqu, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm u v, huv]; ring
  · rw [Set.mem_singleton_iff.mp hqv, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv, huv]; ring

private lemma finrank_span_orthonormal_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    finrank ℝ (Submodule.span ℝ ({u, v} : Set E)) = 2 := by
  let f : Fin 2 → E := ![u, v]
  have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [f, hu, hv, huv, real_inner_comm]
  have hrange : Set.range f = ({u, v} : Set E) := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin]

private lemma isScalable_projToRange_pair {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    (T : E →L[ℝ] E) (Φ : ι → E) {i₀ i₁ : ι} (hne_idx : i₀ ≠ i₁)
    (hrank : finrank ℝ (LinearMap.range (T : E →ₗ[ℝ] E)) = 2)
    (h0 : T (Φ i₀) ≠ 0) (h1 : T (Φ i₁) ≠ 0) (horth : ⟪T (Φ i₀), T (Φ i₁)⟫_ℝ = 0) :
    IsScalable ℝ (fun i : ({i₀, i₁} : Finset ι) ↦ projToRange T (Φ i)) := by
  have hcard : Fintype.card ({i₀, i₁} : Finset ι) =
      finrank ℝ (LinearMap.range (T : E →ₗ[ℝ] E)) := by
    rw [Fintype.card_coe, Finset.card_pair hne_idx, hrank]
  rw [isScalable_iff_orthogonal_basis hcard]
  refine ⟨fun i hi0 ↦ ?_, fun i k hik ↦ ?_⟩
  · have hTi : T (Φ i) = 0 := by simpa using congrArg Subtype.val hi0
    rcases Finset.mem_insert.mp i.2 with hi_eq | hi_eq
    · rw [hi_eq] at hTi; exact h0 hTi
    · rw [Finset.mem_singleton.mp hi_eq] at hTi; exact h1 hTi
  · dsimp only; rw [inner_projToRange]
    rcases Finset.mem_insert.mp i.2 with hi_eq | hi_eq <;>
      rcases Finset.mem_insert.mp k.2 with hk_eq | hk_eq
    · exact absurd (Subtype.ext (hi_eq.trans hk_eq.symm)) hik
    · rw [hi_eq, Finset.mem_singleton.mp hk_eq]; exact horth
    · rw [Finset.mem_singleton.mp hi_eq, hk_eq, real_inner_comm]; exact horth
    · exact absurd (Subtype.ext ((Finset.mem_singleton.mp hi_eq).trans
        (Finset.mem_singleton.mp hk_eq).symm)) hik

/-- **Rank-two piecewise scalability in four-dimensional real Hilbert spaces under an orthogonal
triple condition.** Let `Φ : ι → E` be a finite frame on a four-dimensional real Hilbert space
`E`, and suppose `idx : Fin 4 → ι` selects four linearly independent vectors `x_k = Φ (idx k)`
with `⟪x_1, x_3⟫_ℝ = 0`, `⟪x_2, x_3⟫_ℝ = 0`, and `⟪x_0, x_3⟫_ℝ ≠ 0`. Then there exists a rank-two
orthogonal projection `P : E →L[ℝ] E` such that `Φ` is `P`-piecewise scalable. -/
theorem exists_rank_two_isPiecewiseScalableWith_of_finrank_four_ortho {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (hdim : finrank ℝ E = 4) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) {idx : Fin 4 → ι}
    (hli : LinearIndependent ℝ (fun k ↦ Φ (idx k)))
    (h13 : ⟪Φ (idx 1), Φ (idx 3)⟫_ℝ = 0) (h23 : ⟪Φ (idx 2), Φ (idx 3)⟫_ℝ = 0)
    (h03 : ⟪Φ (idx 0), Φ (idx 3)⟫_ℝ ≠ 0) :
    ∃ P : E →L[ℝ] E, finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 2 ∧
      IsPiecewiseScalableWith ℝ P Φ := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let x : Fin 4 → E := fun k ↦ Φ (idx k)
  let B : Module.Basis (Fin 4) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hB_apply : ∀ k : Fin 4, B k = x k := fun k ↦ by
    simp [B, x, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hrepr_x : ∀ j k : Fin 4, B.repr (x j) k = if j = k then 1 else 0 := fun j k ↦ by
    rw [← hB_apply j, Module.Basis.repr_self, Finsupp.single_apply]
  have hidx_inj : Function.Injective idx := fun k₁ k₂ hk ↦ hli.injective (congrArg Φ hk)
  let W₁ : Submodule ℝ E := Submodule.span ℝ ({x 1, x 3} : Set E)
  let w : E := (1 - W₁.starProjection) (x 0)
  have hw_orth : w ∈ W₁ᗮ := one_sub_starProjection_mem_orthogonal W₁ (x 0)
  have hx1_w : ⟪x 1, w⟫_ℝ = 0 := hw_orth (x 1) (Submodule.subset_span (by simp))
  have hx3_w : ⟪x 3, w⟫_ℝ = 0 := hw_orth (x 3) (Submodule.subset_span (by simp))
  let S₀₁₃ : Submodule ℝ E := Submodule.span ℝ ({x 0, x 1, x 3} : Set E)
  have hrepr2_S₀₁₃ : ∀ y ∈ S₀₁₃, B.repr y 2 = 0 := fun y hy ↦ by
    obtain ⟨α, β, γ, rfl⟩ := (mem_span_triple_iff (x 0) (x 1) (x 3) y).mp hy; simp [hrepr_x]
  have hW₁_le : W₁ ≤ S₀₁₃ := Submodule.span_mono fun y hy ↦ by
    rcases Set.mem_insert_iff.mp hy with rfl | hy3 <;> simp_all
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    obtain ⟨a, y, hy, ha_eq⟩ :=
      Submodule.mem_span_insert.mp ((one_sub_starProjection_eq_zero_iff W₁).mp hw0)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h0 := congrArg (fun v ↦ B.repr v 0) ha_eq; simp [hrepr_x] at h0
  have hx0_w : ⟪x 0, w⟫_ℝ = ‖w‖ ^ 2 :=
    inner_self_starProjection_eq_norm_sq isStarProjection_starProjection.one_sub (x 0)
  let u : E := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := norm_inv_norm_smul hw_ne
  have hx1_u : ⟪x 1, u⟫_ℝ = 0 := by rw [real_inner_smul_right, hx1_w, mul_zero]
  have hx3_u : ⟪x 3, u⟫_ℝ = 0 := by rw [real_inner_smul_right, hx3_w, mul_zero]
  have hx0_u : ⟪x 0, u⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right, hx0_w]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
  have hu_mem : u ∈ S₀₁₃ := S₀₁₃.smul_mem ‖w‖⁻¹
    (S₀₁₃.sub_mem (Submodule.subset_span (by simp))
      (hW₁_le (Submodule.starProjection_apply_mem W₁ (x 0))))
  let W₂ : Submodule ℝ E := Submodule.span ℝ ({x 0, x 2, u} : Set E)
  let z : E := (1 - W₂.starProjection) (x 1)
  have hz_orth : z ∈ W₂ᗮ := one_sub_starProjection_mem_orthogonal W₂ (x 1)
  have hx0_z : ⟪x 0, z⟫_ℝ = 0 := hz_orth (x 0) (Submodule.subset_span (by simp))
  have hx2_z : ⟪x 2, z⟫_ℝ = 0 := hz_orth (x 2) (Submodule.subset_span (by simp))
  have hu_z : ⟪u, z⟫_ℝ = 0 := hz_orth u (Submodule.subset_span (by simp))
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    obtain ⟨a, b, c, habc⟩ := (mem_span_triple_iff (x 0) (x 2) u (x 1)).mp
      ((one_sub_starProjection_eq_zero_iff W₂).mp hz0)
    obtain ⟨α, β, γ, hαβγ⟩ := (mem_span_triple_iff (x 0) (x 1) (x 3) u).mp hu_mem
    have hcomb : a • x 0 + b • x 2 + c • (α • x 0 + β • x 1 + γ • x 3) = x 1 := by
      rw [hαβγ, habc]
    have hcoord1 := congrArg (fun y ↦ B.repr y 1) hcomb
    have hcoord3 := congrArg (fun y ↦ B.repr y 3) hcomb
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hrepr_x] at hcoord1 hcoord3
    have hcβ : c * β = 1 := by norm_num [Fin.ext_iff] at hcoord1; linarith
    norm_num [Fin.ext_iff] at hcoord3
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul] at hcβ; exact zero_ne_one hcβ
    have hγ0 : γ = 0 := hcoord3.resolve_left hc_ne
    have hu_pair : u = α • x 0 + β • x 1 := by rw [← hαβγ, hγ0, zero_smul, add_zero]
    have hα_ne : α ≠ 0 := fun hα0 ↦ by
      have hu_x1 : u = β • x 1 := by rw [hu_pair, hα0, zero_smul, zero_add]
      have hu1 : ⟪u, u⟫_ℝ = 0 := by
        nth_rw 1 [hu_x1]; rw [real_inner_smul_left, hx1_u, mul_zero]
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow] at hu1; exact one_ne_zero hu1
    have hu_x3 : ⟪u, x 3⟫_ℝ = α * ⟪x 0, x 3⟫_ℝ := by
      rw [hu_pair, inner_add_left, real_inner_smul_left, real_inner_smul_left, h13,
        mul_zero, add_zero]
    rw [real_inner_comm, hx3_u] at hu_x3
    exact h03 ((mul_eq_zero.mp hu_x3.symm).resolve_left hα_ne)
  have hx1_z : ⟪x 1, z⟫_ℝ = ‖z‖ ^ 2 :=
    inner_self_starProjection_eq_norm_sq isStarProjection_starProjection.one_sub (x 1)
  let v : E := ‖z‖⁻¹ • z
  have hv_norm : ‖v‖ = 1 := norm_inv_norm_smul hz_ne
  have hx0_v : ⟪x 0, v⟫_ℝ = 0 := by rw [real_inner_smul_right, hx0_z, mul_zero]
  have hx2_v : ⟪x 2, v⟫_ℝ = 0 := by rw [real_inner_smul_right, hx2_z, mul_zero]
  have huv : ⟪u, v⟫_ℝ = 0 := by rw [real_inner_smul_right, hu_z, mul_zero]
  have hx1_v : ⟪x 1, v⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right, hx1_z]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz_ne))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne))
  let W : Submodule ℝ E := Submodule.span ℝ ({u, v} : Set E)
  let P : E →L[ℝ] E := W.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hrankP : finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 2 := by
    change finrank ℝ W.starProjection.range = 2
    rw [Submodule.range_starProjection, finrank_span_orthonormal_pair hu_norm hv_norm huv]
  have hP_apply : ∀ y : E, P y = ⟪y, u⟫_ℝ • u + ⟪y, v⟫_ℝ • v :=
    starProjection_span_orthonormal_pair hu_norm hv_norm huv
  have hPx0 : P (x 0) = ⟪x 0, u⟫_ℝ • u := by rw [hP_apply, hx0_v, zero_smul, add_zero]
  have hPx1 : P (x 1) = ⟪x 1, v⟫_ℝ • v := by rw [hP_apply, hx1_u, zero_smul, zero_add]
  have hPx2 : P (x 2) = ⟪x 2, u⟫_ℝ • u := by rw [hP_apply, hx2_v, zero_smul, add_zero]
  have hPx3 : P (x 3) = ⟪x 3, v⟫_ℝ • v := by rw [hP_apply, hx3_u, zero_smul, zero_add]
  have horth_P01 : ⟪P (x 0), P (x 1)⟫_ℝ = 0 := by
    rw [hPx0, hPx1, real_inner_smul_left (x := u), real_inner_smul_right (y := v), huv,
      mul_zero, mul_zero]
  have horth_Q23 : ⟪(1 - P) (x 2), (1 - P) (x 3)⟫_ℝ = 0 := by
    rw [inner_one_sub_proj_eq_sub hP, hPx2, hPx3, real_inner_smul_left (x := u),
      real_inner_smul_right (y := v), huv, mul_zero, mul_zero, sub_zero]
    exact h23
  have hPx0_ne : P (x 0) ≠ 0 := by
    rw [hPx0]; exact smul_ne_zero hx0_u (fun hu0 ↦ by simp [hu0] at hu_norm)
  have hPx1_ne : P (x 1) ≠ 0 := by
    rw [hPx1]; exact smul_ne_zero hx1_v (fun hv0 ↦ by simp [hv0] at hv_norm)
  have hQx2_ne : (1 - P) (x 2) ≠ 0 := fun h0 ↦ by
    have hx2_eq : x 2 = ⟪x 2, u⟫_ℝ • u :=
      (sub_eq_zero.mp (by simpa [sub_apply] using h0)).trans hPx2
    have h2 := congrArg (fun y ↦ B.repr y 2) hx2_eq
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hrepr2_S₀₁₃ u hu_mem, mul_zero, hrepr_x, ite_true] at h2
    exact one_ne_zero h2
  have hQx3_ne : (1 - P) (x 3) ≠ 0 := fun h0 ↦ by
    have hx3_eq : x 3 = ⟪x 3, v⟫_ℝ • v :=
      (sub_eq_zero.mp (by simpa [sub_apply] using h0)).trans hPx3
    apply h03; change ⟪x 0, x 3⟫_ℝ = 0
    rw [hx3_eq, real_inner_smul_right (y := v), hx0_v, mul_zero]
  have h01_ne : idx 0 ≠ idx 1 := fun h ↦ absurd (hidx_inj h) (by decide)
  have h23_ne : idx 2 ≠ idx 3 := fun h ↦ absurd (hidx_inj h) (by decide)
  have hIJ : Disjoint ({idx 0, idx 1} : Finset ι) {idx 2, idx 3} := by
    rw [Finset.disjoint_left]; intro i hi hj
    rcases Finset.mem_insert.mp hi with rfl | hi1 <;>
      rcases Finset.mem_insert.mp hj with h_eq | hj3
    · exact absurd (hidx_inj h_eq.symm) (by decide)
    · exact absurd (hidx_inj (Finset.mem_singleton.mp hj3)) (by decide)
    · exact absurd (hidx_inj ((Finset.mem_singleton.mp hi1).symm.trans h_eq)) (by decide)
    · exact absurd (hidx_inj ((Finset.mem_singleton.mp hi1).symm.trans
        (Finset.mem_singleton.mp hj3))) (by decide)
  have hrankQ : finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) = 2 := by
    have hsum := finrank_range_add_finrank_range_one_sub hP; omega
  exact ⟨P, hrankP, isPiecewiseScalableWith_of_disjoint_scalable hΦ hP _ _ hIJ
    (isScalable_projToRange_pair P Φ h01_ne hrankP hPx0_ne hPx1_ne horth_P01)
    (isScalable_projToRange_pair (1 - P) Φ h23_ne hrankQ hQx2_ne hQx3_ne horth_Q23)⟩

/-- **Piecewise scalability in four-dimensional real Hilbert spaces under an orthogonal triple
condition.** If a finite frame `Φ : ι → E` on a four-dimensional real Hilbert space `E` contains
four linearly independent vectors `x_k = Φ (idx k)` satisfying `⟪x_1, x_3⟫_ℝ = 0`,
`⟪x_2, x_3⟫_ℝ = 0`, and `⟪x_0, x_3⟫_ℝ ≠ 0`, then `Φ` is piecewise scalable. -/
theorem isPiecewiseScalable_of_finrank_four_ortho_triple {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (hdim : finrank ℝ E = 4) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) {idx : Fin 4 → ι}
    (hli : LinearIndependent ℝ (fun k ↦ Φ (idx k)))
    (h13 : ⟪Φ (idx 1), Φ (idx 3)⟫_ℝ = 0) (h23 : ⟪Φ (idx 2), Φ (idx 3)⟫_ℝ = 0)
    (h03 : ⟪Φ (idx 0), Φ (idx 3)⟫_ℝ ≠ 0) :
    IsPiecewiseScalable ℝ Φ := by
  obtain ⟨P, _, hPW⟩ :=
    exists_rank_two_isPiecewiseScalableWith_of_finrank_four_ortho hdim hΦ hli h13 h23 h03
  exact hPW.isPiecewiseScalable

/-- Specialization of `isPiecewiseScalable_of_finrank_four_ortho_triple` to
`EuclideanSpace ℝ (Fin 4)`. -/
theorem isPiecewiseScalable_euclideanSpace_finFour_of_ortho_triple {ι : Type*} [Fintype ι]
    {Φ : ι → EuclideanSpace ℝ (Fin 4)} (hΦ : IsFrame ℝ Φ) {idx : Fin 4 → ι}
    (hli : LinearIndependent ℝ (fun k ↦ Φ (idx k)))
    (h13 : ⟪Φ (idx 1), Φ (idx 3)⟫_ℝ = 0) (h23 : ⟪Φ (idx 2), Φ (idx 3)⟫_ℝ = 0)
    (h03 : ⟪Φ (idx 0), Φ (idx 3)⟫_ℝ ≠ 0) : IsPiecewiseScalable ℝ Φ :=
  isPiecewiseScalable_of_finrank_four_ortho_triple
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) hΦ hli h13 h23 h03

/-- Explicit unit-norm 4-vector frame
`((3/5, 0, 0, 4/5), (3/5, 4/5, 0, 0), (0, 3/5, 4/5, 0), (0, 0, 0, 1))` on
`EuclideanSpace ℝ (Fin 4)` that is not scalable yet satisfies all hypotheses of
`exists_rank_two_isPiecewiseScalableWith_of_finrank_four_ortho`. -/
def orthoTripleUnitFrameFinFour : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  fun i ↦ WithLp.toLp 2
    (![![(3 : ℝ) / 5, 0, 0, 4 / 5], ![(3 : ℝ) / 5, 4 / 5, 0, 0],
       ![0, (3 : ℝ) / 5, 4 / 5, 0], ![0, 0, 0, 1]] i)

/-- Definitional vector formula for `orthoTripleUnitFrameFinFour`. -/
theorem orthoTripleUnitFrameFinFour_def (i : Fin 4) :
    orthoTripleUnitFrameFinFour i = WithLp.toLp 2
      (![![(3 : ℝ) / 5, 0, 0, 4 / 5], ![(3 : ℝ) / 5, 4 / 5, 0, 0],
         ![0, (3 : ℝ) / 5, 4 / 5, 0], ![0, 0, 0, 1]] i) := by rfl

@[simp, grind =]
theorem orthoTripleUnitFrameFinFour_apply (i j : Fin 4) :
    orthoTripleUnitFrameFinFour i j =
      (![![(3 : ℝ) / 5, 0, 0, 4 / 5], ![(3 : ℝ) / 5, 4 / 5, 0, 0],
         ![0, (3 : ℝ) / 5, 4 / 5, 0], ![0, 0, 0, 1]] i) j := by rfl

/-- Every vector of `orthoTripleUnitFrameFinFour` has unit norm. -/
theorem norm_orthoTripleUnitFrameFinFour (i : Fin 4) :
    ‖orthoTripleUnitFrameFinFour i‖ = 1 := by
  have hsq : ‖orthoTripleUnitFrameFinFour i‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; fin_cases i <;> simp <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `orthoTripleUnitFrameFinFour` is linearly independent over `ℝ`. -/
theorem linearIndependent_orthoTripleUnitFrameFinFour :
    LinearIndependent ℝ orthoTripleUnitFrameFinFour := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hc
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hc
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hc
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, orthoTripleUnitFrameFinFour_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- `orthoTripleUnitFrameFinFour` is a finite frame on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFrame_orthoTripleUnitFrameFinFour : IsFrame ℝ orthoTripleUnitFrameFinFour := by
  let B := basisOfLinearIndependentOfCardEqFinrank
    linearIndependent_orthoTripleUnitFrameFinFour (by simp)
  exact isFrame_iff_span_range_eq_top.mpr
    (by simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank] using B.span_eq)

/-- `orthoTripleUnitFrameFinFour` is not scalable on `EuclideanSpace ℝ (Fin 4)`. -/
theorem not_isScalable_orthoTripleUnitFrameFinFour :
    ¬ IsScalable ℝ orthoTripleUnitFrameFinFour := by
  rw [isScalable_iff_orthogonal_basis (by simp)]
  rintro ⟨_, horth⟩
  have h03 := horth (by decide : (0 : Fin 4) ≠ 3)
  simp [PiLp.inner_apply, Fin.sum_univ_four] at h03

/-- `orthoTripleUnitFrameFinFour` is piecewise scalable with respect to a rank-two orthogonal
projection on `EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_rank_two_isPiecewiseScalableWith_orthoTripleUnitFrameFinFour :
    ∃ P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      finrank ℝ (LinearMap.range
        (P : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) = 2 ∧
      IsPiecewiseScalableWith ℝ P orthoTripleUnitFrameFinFour := by
  refine exists_rank_two_isPiecewiseScalableWith_of_finrank_four_ortho
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    isFrame_orthoTripleUnitFrameFinFour (idx := id)
    linearIndependent_orthoTripleUnitFrameFinFour ?_ ?_ ?_
  · simp [PiLp.inner_apply, Fin.sum_univ_four]
  · simp [PiLp.inner_apply, Fin.sum_univ_four]
  · simp [PiLp.inner_apply, Fin.sum_univ_four]

/-- `orthoTripleUnitFrameFinFour` is piecewise scalable on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isPiecewiseScalable_orthoTripleUnitFrameFinFour :
    IsPiecewiseScalable ℝ orthoTripleUnitFrameFinFour := by
  obtain ⟨P, _, hPW⟩ := exists_rank_two_isPiecewiseScalableWith_orthoTripleUnitFrameFinFour
  exact hPW.isPiecewiseScalable

end FourDimensional

end Papers.arxiv_2203_12678
