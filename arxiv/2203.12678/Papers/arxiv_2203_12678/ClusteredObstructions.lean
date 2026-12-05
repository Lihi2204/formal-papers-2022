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

public import Papers.arxiv_2203_12678.Defs

/-!
# Clustered Unit-Norm Frame Obstructions to Piecewise Scalability

Quantitative inner-product and rank obstructions showing that tightly clustered unit-norm finite
frames in real Hilbert spaces of dimension at least `4` fail to be piecewise scalable with respect
to orthogonal projections of intermediate rank (`2 ≤ k ≤ n - 2`), together with explicit concrete
unit-norm frame witnesses on `EuclideanSpace ℝ (Fin n)`, formalized under standard Lean axioms.

## Main declarations

- **Orthogonal-projection inner-product dichotomy**:
  `le_max_inner_proj_one_sub`, `inner_proj_ge_or_inner_one_sub_ge`.
- **Four-dimensional rank-`2` obstruction**:
  `not_isPiecewiseScalableWith_of_finrank_four_rank_two`,
  `not_isPiecewiseScalableWith_euclidean_finFour`.
- **Radial normalization stability & higher-dimensional obstruction**:
  `norm_normalize_sub_lt`, `norm_normalize_sub_le`,
  `not_isPiecewiseScalableWith_of_rank_between`,
  `not_isPiecewiseScalableWith_euclidean_of_rank_between`.
- **Intended-domain joint non-vacuity witnesses**:
  `clusteredUnitFrame`, `clusteredUnitFrame_def`, `clusteredUnitFrame_apply`,
  `norm_clusteredUnitFrame`, `isFrame_clusteredUnitFrame`,
  `norm_clusteredUnitFrame_sub_le`, `norm_clusteredUnitFrame_fiveHundredth_sub_lt`,
  `not_isPiecewiseScalableWith_clusteredUnitFrame_finFour`,
  `not_isPiecewiseScalableWith_clusteredUnitFrame`,
  `exists_clustered_unit_frame_obstruction`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`), Section 4 (`lines 612–710`):
- Lemma 4.2,  (`lines 612–626`): `le_max_inner_proj_one_sub`.
- Theorem 4.3,  (`lines 628–651`): `inner_proj_ge_or_inner_one_sub_ge`.
- Corollary 4.4,  (`lines 653–665`):
  `not_isPiecewiseScalableWith_of_finrank_four_rank_two`,
  `not_isPiecewiseScalableWith_euclidean_finFour`.
- Lemma 4.5,  (`lines 670–684`):
  `norm_normalize_sub_lt`, `norm_normalize_sub_le`.
- Theorem 4.6 (`lines 686–709`):
  `not_isPiecewiseScalableWith_of_rank_between`,
  `not_isPiecewiseScalableWith_euclidean_of_rank_between`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Projection Inner-Product Dichotomy for Clustered Unit Families -/

section ProjectionDichotomy

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma norm_proj_le {P : E →L[ℝ] E} (hP : IsStarProjection P) (z : E) :
    ‖P z‖ ≤ ‖z‖ := by
  have hpyth := norm_proj_sq_add_norm_one_sub_sq hP z
  have hsq : ‖P z‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖(1 - P) z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma abs_inner_proj_le {P : E →L[ℝ] E} (hP : IsStarProjection P) (x y : E) :
    |⟪P x, P y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm (P x) (P y)).trans
    (mul_le_mul (norm_proj_le hP x) (norm_proj_le hP y) (norm_nonneg _) (norm_nonneg _))

private lemma norm_proj_sq_sub_le_inner {P : E →L[ℝ] E} (hP : IsStarProjection P) {x y : E}
    (hx : ‖x‖ = 1) {ε : ℝ} (hxy : ‖x - y‖ < ε) :
    ‖P x‖ ^ 2 - ε ≤ ⟪P x, P y⟫_ℝ := by
  have hy_eq : P y = P x + P (y - x) := by rw [← map_add, add_sub_cancel]
  have habs : |⟪P x, P (y - x)⟫_ℝ| ≤ ε := by
    have hle := abs_inner_proj_le hP x (y - x)
    rw [hx, one_mul, norm_sub_rev] at hle
    exact hle.trans hxy.le
  rw [hy_eq, inner_add_right, real_inner_self_eq_norm_sq]
  linarith [neg_abs_le ⟪P x, P (y - x)⟫_ℝ]

/-- For any orthogonal projection `P` on a real Hilbert space, a unit vector `x`, and any vector
`y` within distance `ε` of `x`, at least one of `⟪P x, P y⟫_ℝ` and `⟪(1 - P) x, (1 - P) y⟫_ℝ` is
at least `1 / 2 - ε`. -/
theorem le_max_inner_proj_one_sub {P : E →L[ℝ] E} (hP : IsStarProjection P) {x y : E}
    (hx : ‖x‖ = 1) {ε : ℝ} (hxy : ‖x - y‖ < ε) :
    1 / 2 - ε ≤ max ⟪P x, P y⟫_ℝ ⟪(1 - P) x, (1 - P) y⟫_ℝ := by
  have h1 : ‖P x‖ ^ 2 - ε ≤ ⟪P x, P y⟫_ℝ := norm_proj_sq_sub_le_inner hP hx hxy
  have h2 : ‖(1 - P) x‖ ^ 2 - ε ≤ ⟪(1 - P) x, (1 - P) y⟫_ℝ :=
    norm_proj_sq_sub_le_inner hP.one_sub hx hxy
  have hsum : ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = 1 := by
    simpa [hx] using norm_proj_sq_add_norm_one_sub_sq hP x
  by_cases hp : 1 / 2 ≤ ‖P x‖ ^ 2
  · exact (by linarith : 1 / 2 - ε ≤ ⟪P x, P y⟫_ℝ).trans (le_max_left _ _)
  · exact (by linarith : 1 / 2 - ε ≤ ⟪(1 - P) x, (1 - P) y⟫_ℝ).trans (le_max_right _ _)

/-- **Projection inner-product dichotomy for clustered unit vectors.** Given `0 < ε < 1`, a
unit-norm family `Φ : ι → E` with `‖Φ i - Φ j‖ < ε` for all `i ≠ j`, and an orthogonal projection
`P`, either `⟪P (Φ i), P (Φ j)⟫_ℝ ≥ 1 / 2 - 4 * ε` for all `i ≠ j` or
`⟪(1 - P) (Φ i), (1 - P) (Φ j)⟫_ℝ ≥ 1 / 2 - ε` for all `i ≠ j`. -/
theorem inner_proj_ge_or_inner_one_sub_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Φ : ι → E}
    (hunit : ∀ i, ‖Φ i‖ = 1) (hclose : ∀ i j, i ≠ j → ‖Φ i - Φ j‖ < ε) {P : E →L[ℝ] E}
    (hP : IsStarProjection P) :
    (∀ i j, i ≠ j → 1 / 2 - 4 * ε ≤ ⟪P (Φ i), P (Φ j)⟫_ℝ) ∨
      (∀ i j, i ≠ j → 1 / 2 - ε ≤ ⟪(1 - P) (Φ i), (1 - P) (Φ j)⟫_ℝ) := by
  refine or_iff_not_imp_right.mpr fun hnot i j _ ↦ ?_
  push Not at hnot
  obtain ⟨i₁, i₂, hi₁₂, hlt⟩ := hnot
  have hmax := le_max_inner_proj_one_sub hP (hunit i₁) (hclose i₁ i₂ hi₁₂)
  have hP₁₂ : 1 / 2 - ε ≤ ⟪P (Φ i₁), P (Φ i₂)⟫_ℝ :=
    (le_max_iff.mp hmax).elim id fun h ↦ by linarith
  have hdist : ∀ a b : ι, ‖Φ a - Φ b‖ < ε := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simpa using hε0
    · exact hclose a b hab
  let u : E := Φ i - Φ i₁
  let v : E := Φ j - Φ i₂
  have hb₁ : |⟪P (Φ i₁), P v⟫_ℝ| ≤ ε := by
    simpa only [hunit i₁, one_mul] using
      (abs_inner_proj_le hP (Φ i₁) v).trans
        (mul_le_mul_of_nonneg_left (hdist j i₂).le (norm_nonneg _))
  have hb₂ : |⟪P u, P (Φ i₂)⟫_ℝ| ≤ ε := by
    simpa only [hunit i₂, mul_one] using
      (abs_inner_proj_le hP u (Φ i₂)).trans
        (mul_le_mul_of_nonneg_right (hdist i i₁).le (norm_nonneg _))
  have hb₃ : |⟪P u, P v⟫_ℝ| ≤ ε ^ 2 := by
    simpa only [sq] using
      (abs_inner_proj_le hP u v).trans
        (mul_le_mul (hdist i i₁).le (hdist j i₂).le (norm_nonneg _) hε0.le)
  have hε_sq : ε ^ 2 < ε := by nlinarith
  have hi_eq : P (Φ i) = P (Φ i₁) + P u := by simp [u, map_sub]
  have hj_eq : P (Φ j) = P (Φ i₂) + P v := by simp [v, map_sub]
  rw [hi_eq, hj_eq, inner_add_left, inner_add_right, inner_add_right]
  linarith [neg_abs_le ⟪P (Φ i₁), P v⟫_ℝ, neg_abs_le ⟪P u, P (Φ i₂)⟫_ℝ,
    neg_abs_le ⟪P u, P v⟫_ℝ]

end ProjectionDichotomy

/-! ### Four-Dimensional Rank-`2` Obstruction via the Open-Quadrant Criterion -/

section FourDimensionalObstruction

private lemma finrank_le_card_of_isFrame {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {Φ : ι → E}
    (hΦ : IsFrame ℝ Φ) : finrank ℝ E ≤ Fintype.card ι :=
  hΦ.isParseval_canonicalParseval.isScalable.finrank_le_card

private lemma finrank_range_add_finrank_range_one_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) +
      finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) = finrank ℝ E := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (P : E →ₗ[ℝ] E)
  have hker : LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (P : E →ₗ[ℝ] E) := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hy ↦ ⟨y, by change (1 - P) y = y; simp [sub_apply, show P y = 0 from hy]⟩⟩
    rintro ⟨x, rfl⟩
    have hPP : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    simp [map_sub, hPP]
  rwa [hker]

private lemma orthonormalBasis_finTwo_of_unit_orth {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hdim : finrank ℝ W = 2) {u v : W}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ W, b 0 = u ∧ b 1 = v := by
  let f : Fin 2 → W := ![u, v]
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [f, hu]
    · simp [f, huv]
    · simp [f, hvu]
    · simp [f, hv]
  have hcard : Fintype.card (Fin 2) = finrank ℝ W := by simp [hdim]
  let bas : Module.Basis (Fin 2) ℝ W :=
    basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent hcard
  let b : OrthonormalBasis (Fin 2) ℝ W := bas.toOrthonormalBasis (by
    convert hf using 1
    ext i; simp [bas, coe_basisOfLinearIndependentOfCardEqFinrank])
  exact ⟨b, by simp [b, bas, coe_basisOfLinearIndependentOfCardEqFinrank, f],
    by simp [b, bas, coe_basisOfLinearIndependentOfCardEqFinrank, f]⟩

private lemma not_isScalable_of_pairwise_inner_pos_finTwo {W ι : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Fintype ι] (hdim : finrank ℝ W = 2)
    (hcard : 2 ≤ Fintype.card ι) {y : ι → W} (hpos : ∀ i j, i ≠ j → 0 < ⟪y i, y j⟫_ℝ) :
    ¬ IsScalable ℝ y := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hy_ne : ∀ i, y i ≠ 0 := fun i hy0 ↦ by
    obtain ⟨j, hj⟩ := exists_ne i
    have hp := hpos i j hj.symm
    rw [hy0, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  rw [isScalable_iff_not_exists_orthonormalBasis_openQuadrant hdim hy_ne, not_not]
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hnorm_pos : 0 < ‖y i₀‖ := norm_pos_iff.mpr (hy_ne i₀)
  let e₀ : W := ‖y i₀‖⁻¹ • y i₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  let b₀ : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  have hnorm_b₀ (a b : ℝ) : ‖a • b₀ 0 + b • b₀ 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      b₀.orthonormal.inner_eq_zero (by decide), norm_smul, norm_smul,
      b₀.orthonormal.norm_eq_one 0, b₀.orthonormal.norm_eq_one 1, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  let c₀ : ℝ := ⟪b₀ 0, e₀⟫_ℝ
  let c₁ : ℝ := ⟪b₀ 1, e₀⟫_ℝ
  have he₀_decomp : e₀ = c₀ • b₀ 0 + c₁ • b₀ 1 := by
    simpa only [Fin.sum_univ_two, c₀, c₁] using (b₀.sum_repr' e₀).symm
  have hc_sq : c₀ ^ 2 + c₁ ^ 2 = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [he₀, one_pow]
    rw [he₀_decomp, hnorm_b₀] at hsq
    exact hsq
  let e₁ : W := (-c₁) • b₀ 0 + c₀ • b₀ 1
  have he₁ : ‖e₁‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg e₁) two_ne_zero).mp
    (by rw [hnorm_b₀]; linarith)
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [he₀_decomp]
    simp only [e₁, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      b₀.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
      b₀.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0),
      real_inner_self_eq_norm_sq, b₀.orthonormal.norm_eq_one]
    ring
  obtain ⟨e, he_0, he_1⟩ := orthonormalBasis_finTwo_of_unit_orth hdim he₀ he₁ he₀₁
  let α : ι → ℝ := fun i ↦ ⟪y i, e₀⟫_ℝ
  let β : ι → ℝ := fun i ↦ ⟪y i, e₁⟫_ℝ
  have hy_decomp : ∀ i, y i = α i • e₀ + β i • e₁ := fun i ↦ by
    have hrepr := (e.sum_repr' (y i)).symm
    rwa [Fin.sum_univ_two, he_0, he_1, real_inner_comm (y i) e₀,
      real_inner_comm (y i) e₁] at hrepr
  have hinner_ab : ∀ i j, ⟪y i, y j⟫_ℝ = α i * α j + β i * β j := fun i j ↦ by
    rw [hy_decomp i, hy_decomp j]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he₀₁,
      real_inner_comm e₀ e₁, real_inner_self_eq_norm_sq, he₀, he₁]
    ring
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by
    dsimp only [α, e₀]
    rw [real_inner_smul_right]
    by_cases hi : i = i₀
    · subst hi
      rw [real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      exact hnorm_pos
    · exact mul_pos (inv_pos.mpr hnorm_pos) (hpos i i₀ hi)
  let Jneg : Finset ι := Finset.univ.filter fun k ↦ β k < 0
  let Jpos : Finset ι := Finset.univ.filter fun j ↦ 0 < β j
  have hex_t : ∃ t : ℝ, 0 < t ∧ (∀ k ∈ Jneg, -β k / α k < t) ∧ (∀ j ∈ Jpos, t < α j / β j) := by
    rcases Jneg.eq_empty_or_nonempty with hneg_emp | hneg
    · rcases Jpos.eq_empty_or_nonempty with hpos_emp | hpos'
      · exact ⟨1, zero_lt_one, by simp [hneg_emp], by simp [hpos_emp]⟩
      · let U : ℝ := Jpos.inf' hpos' fun j ↦ α j / β j
        have hU_pos : 0 < U := (Finset.lt_inf'_iff hpos').mpr fun j hj ↦
          div_pos (hα_pos j) (Finset.mem_filter.mp hj).2
        exact ⟨U / 2, half_pos hU_pos, by simp [hneg_emp],
          fun j hj ↦ (half_lt_self hU_pos).trans_le (Finset.inf'_le _ hj)⟩
    · have hL_pos : 0 < Jneg.sup' hneg fun k ↦ -β k / α k :=
        (div_pos (neg_pos.mpr (Finset.mem_filter.mp hneg.choose_spec).2) (hα_pos _)).trans_le
          (Finset.le_sup' (fun k ↦ -β k / α k) hneg.choose_spec)
      rcases Jpos.eq_empty_or_nonempty with hpos_emp | hpos'
      · exact ⟨(Jneg.sup' hneg fun k ↦ -β k / α k) + 1, by linarith,
          fun k hk ↦ (Finset.le_sup' (fun i ↦ -β i / α i) hk).trans_lt (lt_add_one _),
          by simp [hpos_emp]⟩
      · let L : ℝ := Jneg.sup' hneg fun k ↦ -β k / α k
        let U : ℝ := Jpos.inf' hpos' fun j ↦ α j / β j
        have hLU : L < U :=
          (Finset.sup'_lt_iff hneg).mpr fun k hk ↦ (Finset.lt_inf'_iff hpos').mpr fun j hj ↦ by
            have hβk : β k < 0 := (Finset.mem_filter.mp hk).2
            have hβj : 0 < β j := (Finset.mem_filter.mp hj).2
            have hjk : j ≠ k := fun h ↦ by subst h; linarith
            have hjk_pos : 0 < α j * α k + β j * β k := by
              rw [← hinner_ab j k]; exact hpos j k hjk
            exact (div_lt_div_iff₀ (hα_pos k) hβj).mpr (by linarith)
        exact ⟨(L + U) / 2, by linarith,
          fun k hk ↦ (Finset.le_sup' (fun i ↦ -β i / α i) hk).trans_lt (by linarith),
          fun j hj ↦ (by linarith : (L + U) / 2 < U).trans_le (Finset.inf'_le _ hj)⟩
  obtain ⟨t, ht_pos, ht_lo, ht_hi⟩ := hex_t
  have ht2_pos : 0 < t ^ 2 + 1 := by positivity
  let r : ℝ := (Real.sqrt (t ^ 2 + 1))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr ht2_pos)
  have hr_sq : r ^ 2 * (t ^ 2 + 1) = 1 := by
    rw [inv_pow, Real.sq_sqrt ht2_pos.le, inv_mul_cancel₀ ht2_pos.ne']
  let u : W := r • (t • e₀ + e₁)
  let v : W := r • (e₀ - t • e₁)
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_smul r, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, norm_add_sq_real,
        real_inner_smul_left, he₀₁, norm_smul t e₀, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow, he₀, he₁]
      nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hsq
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [norm_smul r, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, norm_sub_sq_real,
        real_inner_smul_right, he₀₁, norm_smul t e₁, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow, he₀, he₁]
      nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp hsq
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      he₀₁, real_inner_comm e₀ e₁, real_inner_self_eq_norm_sq, he₀, he₁]
    ring
  obtain ⟨b, hb0, hb1⟩ := orthonormalBasis_finTwo_of_unit_orth hdim hu hv huv
  refine ⟨b, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i ↦ ?_⟩
  rw [one_smul, hb0, hb1, hy_decomp i]
  have hiu : ⟪α i • e₀ + β i • e₁, u⟫_ℝ = r * (t * α i + β i) := by
    simp only [u, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₁, real_inner_comm e₀ e₁, real_inner_self_eq_norm_sq, he₀, he₁]
    ring
  have hiv : ⟪α i • e₀ + β i • e₁, v⟫_ℝ = r * (α i - t * β i) := by
    simp only [v, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      he₀₁, real_inner_comm e₀ e₁, real_inner_self_eq_norm_sq, he₀, he₁]
    ring
  rw [hiu, hiv]
  rcases lt_trichotomy (β i) 0 with hβ_neg | hβ_zero | hβ_pos
  · have hlt := (div_lt_iff₀ (hα_pos i)).mp (ht_lo i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      hβ_neg⟩))
    exact ⟨mul_pos hr_pos (by linarith), mul_pos hr_pos (by nlinarith [hα_pos i])⟩
  · rw [hβ_zero]
    exact ⟨mul_pos hr_pos (by nlinarith [hα_pos i]), mul_pos hr_pos (by linarith [hα_pos i])⟩
  · have hlt := (lt_div_iff₀ hβ_pos).mp (ht_hi i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      hβ_pos⟩))
    exact ⟨mul_pos hr_pos (by nlinarith [hα_pos i]), mul_pos hr_pos (by linarith)⟩

/-- **Four-dimensional rank-`2` obstruction.** In a `4`-dimensional real Hilbert space `E`, if a
unit-norm frame `Φ : ι → E` satisfies `‖Φ i - Φ j‖ < ε < 1 / 8` for all `i ≠ j`, then `Φ` is not
piecewise scalable with respect to any orthogonal projection `P` of rank `2`. -/
theorem not_isPiecewiseScalableWith_of_finrank_four_rank_two {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hdim : finrank ℝ E = 4) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1)
    {ε : ℝ} (hε : ε < 1 / 8) (hclose : ∀ i j, i ≠ j → ‖Φ i - Φ j‖ < ε)
    {P : E →L[ℝ] E} (hrank : finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = 2) :
    ¬ IsPiecewiseScalableWith ℝ P Φ := by
  have hcard4 : 4 ≤ Fintype.card ι := by simpa [hdim] using finrank_le_card_of_isFrame hΦ
  have hcard2 : 2 ≤ Fintype.card ι := by omega
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  have hε0 : 0 < ε := (norm_nonneg _).trans_lt (hclose i₀ j₀ hj₀.symm)
  have hε1 : ε < 1 := by linarith
  intro hPW
  have hP : IsStarProjection P := hPW.isStarProjection
  rcases inner_proj_ge_or_inner_one_sub_ge hε0 hε1 hunit hclose hP with hcaseP | hcaseQ
  · have hposP : ∀ i j, i ≠ j → 0 < ⟪projToRange P (Φ i), projToRange P (Φ j)⟫_ℝ :=
      fun i j hij ↦ by
        rw [inner_projToRange]
        linarith [hcaseP i j hij]
    exact not_isScalable_of_pairwise_inner_pos_finTwo hrank hcard2 hposP
      hPW.isScalable_projToRange
  · have hrankQ : finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) = 2 := by
      have hsum := finrank_range_add_finrank_range_one_sub hP
      omega
    have hposQ : ∀ i j, i ≠ j → 0 < ⟪projToRange (1 - P) (Φ i), projToRange (1 - P) (Φ j)⟫_ℝ :=
      fun i j hij ↦ by
        rw [inner_projToRange]
        linarith [hcaseQ i j hij]
    exact not_isScalable_of_pairwise_inner_pos_finTwo hrankQ hcard2 hposQ
      hPW.one_sub.isScalable_projToRange

/-- Specialization of `not_isPiecewiseScalableWith_of_finrank_four_rank_two` to
`EuclideanSpace ℝ (Fin 4)`. -/
theorem not_isPiecewiseScalableWith_euclidean_finFour {ι : Type*} [Fintype ι]
    {Φ : ι → EuclideanSpace ℝ (Fin 4)} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1)
    {ε : ℝ} (hε : ε < 1 / 8) (hclose : ∀ i j, i ≠ j → ‖Φ i - Φ j‖ < ε)
    {P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hrank : finrank ℝ (LinearMap.range
      (P : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) = 2) :
    ¬ IsPiecewiseScalableWith ℝ P Φ :=
  not_isPiecewiseScalableWith_of_finrank_four_rank_two (finrank_euclideanSpace_fin (𝕜 := ℝ)
    (n := 4)) hΦ hunit hε hclose hrank

end FourDimensionalObstruction

/-! ### Radial Normalization Stability and Higher-Dimensional Intermediate-Rank Obstruction -/

section HigherDimensionalObstruction

/-- **Strict radial-normalization Lipschitz bound.** If `1 / 4 ≤ ‖x‖`, `1 / 4 ≤ ‖y‖ ≤ 1`, and
`‖x - y‖ < ε`, then `‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ < 32 * ε`. -/
theorem norm_normalize_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx_lo : 1 / 4 ≤ ‖x‖) (hy_lo : 1 / 4 ≤ ‖y‖) (hy_hi : ‖y‖ ≤ 1)
    {ε : ℝ} (hxy : ‖x - y‖ < ε) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ < 32 * ε := by
  have hx_pos : 0 < ‖x‖ := by linarith
  have hy_pos : 0 < ‖y‖ := by linarith
  have hxy_prod : 1 / 16 ≤ ‖x‖ * ‖y‖ := by nlinarith
  have hinv_le : (‖x‖ * ‖y‖)⁻¹ ≤ 16 := by
    have hpos16 : (0 : ℝ) < 1 / 16 := by norm_num
    simpa using inv_anti₀ hpos16 hxy_prod
  have hvec : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = (‖x‖ * ‖y‖)⁻¹ • (‖y‖ • x - ‖x‖ • y) := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv]
    have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
    have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp
  have hsplit : ‖y‖ • x - ‖x‖ • y = ‖y‖ • (x - y) + (‖y‖ - ‖x‖) • y := by
    rw [smul_sub, sub_smul]
    abel
  have hnorm_num : ‖‖y‖ • x - ‖x‖ • y‖ ≤ 2 * ‖y‖ * ‖x - y‖ := by
    rw [hsplit]
    calc ‖‖y‖ • (x - y) + (‖y‖ - ‖x‖) • y‖
        ≤ ‖‖y‖ • (x - y)‖ + ‖(‖y‖ - ‖x‖) • y‖ := norm_add_le _ _
      _ = ‖y‖ * ‖x - y‖ + |‖x‖ - ‖y‖| * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hy_pos, abs_sub_comm]
      _ ≤ ‖y‖ * ‖x - y‖ + ‖x - y‖ * ‖y‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) hy_pos.le)
      _ = 2 * ‖y‖ * ‖x - y‖ := by ring
  calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
      = (‖x‖ * ‖y‖)⁻¹ * ‖‖y‖ • x - ‖x‖ • y‖ := by
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hx_pos hy_pos))]
    _ ≤ 16 * (2 * ‖y‖ * ‖x - y‖) := mul_le_mul hinv_le hnorm_num (norm_nonneg _) (by norm_num)
    _ = 32 * (‖y‖ * ‖x - y‖) := by ring
    _ ≤ 32 * (1 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy_hi (norm_nonneg _)) (by norm_num)
    _ < 32 * ε := by linarith

/-- **Radial-normalization Lipschitz bound.** If `1 / 4 ≤ ‖x‖`, `1 / 4 ≤ ‖y‖ ≤ 1`, and
`‖x - y‖ < ε`, then `‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 32 * ε`. -/
theorem norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx_lo : 1 / 4 ≤ ‖x‖) (hy_lo : 1 / 4 ≤ ‖y‖) (hy_hi : ‖y‖ ≤ 1)
    {ε : ℝ} (hxy : ‖x - y‖ < ε) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 32 * ε :=
  (norm_normalize_sub_lt hx_lo hy_lo hy_hi hxy).le

private lemma not_isScalable_projToRange_of_inner_ge {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {Φ : ι → E} (hunit : ∀ i, ‖Φ i‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 64)
    (hclose : ∀ i j, i ≠ j → ‖Φ i - Φ j‖ < ε) {Q : E →L[ℝ] E} (hQ : IsStarProjection Q)
    (hk : 2 ≤ finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E))) (hcard : 2 ≤ Fintype.card ι)
    (hinner : ∀ i j, i ≠ j → 1 / 2 - 4 * ε ≤ ⟪Q (Φ i), Q (Φ j)⟫_ℝ) :
    ¬ IsScalable ℝ (fun i ↦ projToRange Q (Φ i)) := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hQ_hi : ∀ i, ‖Q (Φ i)‖ ≤ 1 := fun i ↦ (norm_proj_le hQ (Φ i)).trans_eq (hunit i)
  have hQ_lo : ∀ i, 1 / 4 ≤ ‖Q (Φ i)‖ := fun i ↦ by
    obtain ⟨j, hj⟩ := exists_ne i
    have hin := hinner j i hj
    have hcs : ⟪Q (Φ j), Q (Φ i)⟫_ℝ ≤ ‖Q (Φ i)‖ := by
      calc ⟪Q (Φ j), Q (Φ i)⟫_ℝ
          ≤ ‖Q (Φ j)‖ * ‖Q (Φ i)‖ := real_inner_le_norm _ _
        _ ≤ 1 * ‖Q (Φ i)‖ := mul_le_mul_of_nonneg_right (hQ_hi j) (norm_nonneg _)
        _ = ‖Q (Φ i)‖ := one_mul _
    linarith
  let c : ℝ := 1 - (32 * ε) ^ 2 / 2
  have hc_gt : 7 / 8 < c := by dsimp only [c]; nlinarith
  have hc_pos : 0 < c := by linarith
  have hc_le_one : c ≤ 1 := by dsimp only [c]; nlinarith [sq_nonneg (32 * ε)]
  have hcos : ∀ i j, c * (‖Q (Φ i)‖ * ‖Q (Φ j)‖) ≤ ⟪Q (Φ i), Q (Φ j)⟫_ℝ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, sq]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc_le_one
    · have hQi_pos : 0 < ‖Q (Φ i)‖ := by linarith [hQ_lo i]
      have hQj_pos : 0 < ‖Q (Φ j)‖ := by linarith [hQ_lo j]
      have hQij : ‖Q (Φ i) - Q (Φ j)‖ < ε := by
        rw [← map_sub]
        exact (norm_proj_le hQ (Φ i - Φ j)).trans_lt (hclose i j hij)
      have hnorm_lt := norm_normalize_sub_lt (hQ_lo i) (hQ_lo j) (hQ_hi j) hQij
      let ui : E := ‖Q (Φ i)‖⁻¹ • Q (Φ i)
      let uj : E := ‖Q (Φ j)‖⁻¹ • Q (Φ j)
      have hui : ‖ui‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hQi_pos.ne']
      have huj : ‖uj‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hQj_pos.ne']
      have hsq_lt : ‖ui - uj‖ ^ 2 < (32 * ε) ^ 2 :=
        pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero
      rw [norm_sub_sq_real, hui, huj] at hsq_lt
      have hui_uj : c ≤ ⟪ui, uj⟫_ℝ := by dsimp only [c]; linarith
      have hexpand : ⟪ui, uj⟫_ℝ * (‖Q (Φ i)‖ * ‖Q (Φ j)‖) = ⟪Q (Φ i), Q (Φ j)⟫_ℝ := by
        dsimp only [ui, uj]
        rw [real_inner_smul_left, real_inner_smul_right]
        have hi_ne : ‖Q (Φ i)‖ ≠ 0 := hQi_pos.ne'
        have hj_ne : ‖Q (Φ j)‖ ≠ 0 := hQj_pos.ne'
        field_simp
      calc c * (‖Q (Φ i)‖ * ‖Q (Φ j)‖)
          ≤ ⟪ui, uj⟫_ℝ * (‖Q (Φ i)‖ * ‖Q (Φ j)‖) :=
            mul_le_mul_of_nonneg_right hui_uj (mul_nonneg hQi_pos.le hQj_pos.le)
        _ = ⟪Q (Φ i), Q (Φ j)⟫_ℝ := hexpand
  rintro ⟨a, _, hp⟩
  have htr : ∑ i : ι, a i ^ 2 * ‖Q (Φ i)‖ ^ 2 =
      (finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E)) : ℝ) := by
    simpa only [norm_projToRange] using hp.sum_scaling_sq_mul_norm_sq_eq_finrank
  have hrow : ∑ i : ι, a i ^ 2 * ‖⟪Q (Φ i), Q (Φ i₁)⟫_ℝ‖ ^ 2 = ‖Q (Φ i₁)‖ ^ 2 := by
    simpa only [inner_projToRange, norm_projToRange] using
      sum_mul_norm_inner_sq_eq_norm_sq_of_isParseval_smul hp i₁
  have hterm : ∀ i : ι,
      c ^ 2 * ‖Q (Φ i₁)‖ ^ 2 * (a i ^ 2 * ‖Q (Φ i)‖ ^ 2) ≤
        a i ^ 2 * ‖⟪Q (Φ i), Q (Φ i₁)⟫_ℝ‖ ^ 2 := fun i ↦ by
    have hlow : 0 ≤ c * (‖Q (Φ i)‖ * ‖Q (Φ i₁)‖) :=
      mul_nonneg hc_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq : (c * (‖Q (Φ i)‖ * ‖Q (Φ i₁)‖)) ^ 2 ≤ ‖⟪Q (Φ i), Q (Φ i₁)⟫_ℝ‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ hlow (hcos i i₁) 2
    calc c ^ 2 * ‖Q (Φ i₁)‖ ^ 2 * (a i ^ 2 * ‖Q (Φ i)‖ ^ 2)
        = a i ^ 2 * (c * (‖Q (Φ i)‖ * ‖Q (Φ i₁)‖)) ^ 2 := by ring
      _ ≤ a i ^ 2 * ‖⟪Q (Φ i), Q (Φ i₁)⟫_ℝ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hsum_le : c ^ 2 * ‖Q (Φ i₁)‖ ^ 2 * (finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E)) : ℝ) ≤
      ‖Q (Φ i₁)‖ ^ 2 := by
    calc c ^ 2 * ‖Q (Φ i₁)‖ ^ 2 * (finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E)) : ℝ)
        = ∑ i : ι, c ^ 2 * ‖Q (Φ i₁)‖ ^ 2 * (a i ^ 2 * ‖Q (Φ i)‖ ^ 2) := by
            rw [← htr, Finset.mul_sum]
      _ ≤ ∑ i : ι, a i ^ 2 * ‖⟪Q (Φ i), Q (Φ i₁)⟫_ℝ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ‖Q (Φ i₁)‖ ^ 2 := hrow
  have hQi₁_sq_pos : 0 < ‖Q (Φ i₁)‖ ^ 2 := sq_pos_of_pos (by linarith [hQ_lo i₁])
  have hck : c ^ 2 * (finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E)) : ℝ) ≤ 1 :=
    le_of_mul_le_mul_right (by linarith :
      c ^ 2 * (finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E)) : ℝ) * ‖Q (Φ i₁)‖ ^ 2 ≤
        1 * ‖Q (Φ i₁)‖ ^ 2) hQi₁_sq_pos
  have hk_real : (2 : ℝ) ≤ (finrank ℝ (LinearMap.range (Q : E →ₗ[ℝ] E)) : ℝ) := by
    exact_mod_cast hk
  have hc2 : (49 : ℝ) / 64 < c ^ 2 := by nlinarith
  nlinarith

/-- **Intermediate-rank obstruction for clustered unit-norm frames.** In a finite-dimensional real
Hilbert space `E`, if a unit-norm frame `Φ : ι → E` satisfies `‖Φ i - Φ j‖ < ε < 1 / 64` for all
`i ≠ j`, then `Φ` is not piecewise scalable with respect to any orthogonal projection `P` whose
rank `k` satisfies `2 ≤ k ≤ finrank ℝ E - 2`. -/
theorem not_isPiecewiseScalableWith_of_rank_between {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1) {ε : ℝ}
    (hε : ε < 1 / 64) (hclose : ∀ i j, i ≠ j → ‖Φ i - Φ j‖ < ε) {P : E →L[ℝ] E}
    (hk_lo : 2 ≤ finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)))
    (hk_hi : finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) ≤ finrank ℝ E - 2) :
    ¬ IsPiecewiseScalableWith ℝ P Φ := by
  have hdim4 : 4 ≤ finrank ℝ E := by omega
  have hcard4 : 4 ≤ Fintype.card ι := hdim4.trans (finrank_le_card_of_isFrame hΦ)
  have hcard2 : 2 ≤ Fintype.card ι := by omega
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  have hε0 : 0 < ε := (norm_nonneg _).trans_lt (hclose i₀ j₀ hj₀.symm)
  have hε1 : ε < 1 := by linarith
  intro hPW
  have hP : IsStarProjection P := hPW.isStarProjection
  rcases inner_proj_ge_or_inner_one_sub_ge hε0 hε1 hunit hclose hP with hcaseP | hcaseQ
  · exact not_isScalable_projToRange_of_inner_ge hunit hε0 hε hclose hP hk_lo hcard2 hcaseP
      hPW.isScalable_projToRange
  · have hkQ : 2 ≤ finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
      have hsum := finrank_range_add_finrank_range_one_sub hP
      omega
    have hcaseQ' : ∀ i j, i ≠ j → 1 / 2 - 4 * ε ≤ ⟪(1 - P) (Φ i), (1 - P) (Φ j)⟫_ℝ :=
      fun i j hij ↦ by linarith [hcaseQ i j hij]
    exact not_isScalable_projToRange_of_inner_ge hunit hε0 hε hclose hP.one_sub hkQ hcard2
      hcaseQ' hPW.one_sub.isScalable_projToRange

/-- Specialization of `not_isPiecewiseScalableWith_of_rank_between` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem not_isPiecewiseScalableWith_euclidean_of_rank_between {n : ℕ} {ι : Type*} [Fintype ι]
    {Φ : ι → EuclideanSpace ℝ (Fin n)} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1)
    {ε : ℝ} (hε : ε < 1 / 64) (hclose : ∀ i j, i ≠ j → ‖Φ i - Φ j‖ < ε)
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hk_lo : 2 ≤ finrank ℝ (LinearMap.range
      (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))))
    (hk_hi : finrank ℝ (LinearMap.range
      (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ≤ n - 2) :
    ¬ IsPiecewiseScalableWith ℝ P Φ := by
  refine not_isPiecewiseScalableWith_of_rank_between hΦ hunit hε hclose hk_lo ?_
  simpa [finrank_euclideanSpace_fin] using hk_hi

end HigherDimensionalObstruction

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitness

/-- Concrete unit-norm family in `EuclideanSpace ℝ (Fin n)` obtained by normalizing
`e₀ + δ • eᵢ` for each `i : Fin n`, clustering around the first standard basis vector `e₀` as
`δ → 0⁺` while remaining a spanning basis of `EuclideanSpace ℝ (Fin n)` for every `δ > 0`. -/
def clusteredUnitFrame (n : ℕ) (δ : ℝ) : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i ↦
    let v : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single ⟨0, i.pos⟩ 1 + δ • EuclideanSpace.single i 1
    ‖v‖⁻¹ • v

/-- Definitional equation for `clusteredUnitFrame`. -/
theorem clusteredUnitFrame_def (n : ℕ) (δ : ℝ) :
    clusteredUnitFrame n δ = fun i ↦
      let v : EuclideanSpace ℝ (Fin n) :=
        EuclideanSpace.single ⟨0, i.pos⟩ 1 + δ • EuclideanSpace.single i 1
      ‖v‖⁻¹ • v := by rfl

@[simp, grind =]
theorem clusteredUnitFrame_apply (n : ℕ) (δ : ℝ) (i : Fin n) :
    clusteredUnitFrame n δ i =
      let v : EuclideanSpace ℝ (Fin n) :=
        EuclideanSpace.single ⟨0, i.pos⟩ 1 + δ • EuclideanSpace.single i 1
      ‖v‖⁻¹ • v := by rfl

private lemma one_le_norm_clusteredRaw {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin n) :
    1 ≤ ‖(EuclideanSpace.single ⟨0, i.pos⟩ (1 : ℝ) + δ • EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ := by
  let i₀ : Fin n := ⟨0, i.pos⟩
  let v : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i₀ 1 + δ • EuclideanSpace.single i 1
  have hv0 : 1 ≤ v i₀ := by
    change 1 ≤ (EuclideanSpace.single i₀ (1 : ℝ) : PiLp 2 fun _ : Fin n ↦ ℝ) i₀ +
      δ * (EuclideanSpace.single i (1 : ℝ) : PiLp 2 fun _ : Fin n ↦ ℝ) i₀
    simp only [PiLp.single_apply, ↓reduceIte]
    split_ifs <;> linarith
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (by rw [Real.norm_eq_abs, sq_abs]; nlinarith : (1 : ℝ) ^ 2 ≤ ‖v i₀‖ ^ 2).trans
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i₀))
  exact (sq_le_sq₀ zero_le_one (norm_nonneg v)).mp hsq

/-- For `0 ≤ δ`, every vector of `clusteredUnitFrame n δ` has unit norm. -/
theorem norm_clusteredUnitFrame {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin n) :
    ‖clusteredUnitFrame n δ i‖ = 1 := by
  have h1 := one_le_norm_clusteredRaw hδ i
  have hne : ‖(EuclideanSpace.single ⟨0, i.pos⟩ (1 : ℝ) + δ • EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ ≠ 0 := by linarith
  rw [clusteredUnitFrame_apply]
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]

/-- For every `δ > 0`, `clusteredUnitFrame n δ` is a finite frame for
`EuclideanSpace ℝ (Fin n)`. -/
theorem isFrame_clusteredUnitFrame {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsFrame ℝ (clusteredUnitFrame n δ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isFrame_iff_span_range_eq_top]
    exact Subsingleton.elim _ _
  · let i₀ : Fin n := ⟨0, hn⟩
    let v : Fin n → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ EuclideanSpace.single i₀ 1 + δ • EuclideanSpace.single i 1
    have hidx : ∀ i : Fin n, (⟨0, i.pos⟩ : Fin n) = i₀ := fun _ ↦ rfl
    have hfun : clusteredUnitFrame n δ = fun i ↦ ‖v i‖⁻¹ • v i := by
      ext i k; simp [clusteredUnitFrame_apply, v, hidx i]
    have hinv_ne : ∀ i : Fin n, ‖v i‖⁻¹ ≠ 0 := fun i ↦ by
      have h1 := one_le_norm_clusteredRaw hδ.le i
      rw [hidx i] at h1
      exact inv_ne_zero (by linarith)
    rw [hfun]
    refine (isFrame_smul_real_iff (𝕜 := ℝ) hinv_ne v).mpr ?_
    rw [isFrame_iff_span_range_eq_top, eq_top_iff]
    intro x _
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
    have hv_mem : ∀ i : Fin n, v i ∈ S := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
    have he₀_mem : EuclideanSpace.single i₀ (1 : ℝ) ∈ S := by
      have hv₀ : v i₀ = (1 + δ) • EuclideanSpace.single i₀ (1 : ℝ) := by
        ext k; simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hmem := S.smul_mem (1 + δ)⁻¹ (hv_mem i₀)
      rwa [hv₀, smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at hmem
    have he_mem : ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) ∈ S := fun i ↦ by
      have hsub : v i - EuclideanSpace.single i₀ (1 : ℝ) =
          δ • EuclideanSpace.single i (1 : ℝ) := add_sub_cancel_left _ _
      have hmem := S.smul_mem δ⁻¹ (S.sub_mem (hv_mem i) he₀_mem)
      rwa [hsub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at hmem
    have hx_sum : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm
    rw [hx_sum]
    exact S.sum_mem fun i _ ↦ S.smul_mem (x i) (he_mem i)

/-- For `0 ≤ δ`, every pair of vectors in `clusteredUnitFrame n δ` is within norm distance
`4 * δ`. -/
theorem norm_clusteredUnitFrame_sub_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (i j : Fin n) :
    ‖clusteredUnitFrame n δ i - clusteredUnitFrame n δ j‖ ≤ 4 * δ := by
  let i₀ : Fin n := ⟨0, i.pos⟩
  let u₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hu₀ : ‖u₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one i₀
  have hdist_u₀ : ∀ k : Fin n, ‖clusteredUnitFrame n δ k - u₀‖ ≤ 2 * δ := fun k ↦ by
    have hk₀ : (⟨0, k.pos⟩ : Fin n) = i₀ := rfl
    let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
    have hek : ‖ek‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one k
    let vk : EuclideanSpace ℝ (Fin n) := u₀ + δ • ek
    have hvk_lo : 1 ≤ ‖vk‖ := by simpa [vk, u₀, ek, hk₀] using one_le_norm_clusteredRaw hδ k
    have hvk_hi : ‖vk‖ ≤ 1 + δ := (norm_add_le u₀ (δ • ek)).trans_eq
      (by rw [hu₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, hek, mul_one])
    have hvk_pos : 0 < ‖vk‖ := by linarith
    have hinv_le : ‖vk‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvk_lo
    have hcf : clusteredUnitFrame n δ k = ‖vk‖⁻¹ • vk := by
      simp [clusteredUnitFrame_apply, vk, u₀, ek, hk₀]
    have hdiff : ‖vk‖⁻¹ • vk - u₀ = ‖vk‖⁻¹ • ((1 - ‖vk‖) • u₀ + δ • ek) := by
      rw [show ‖vk‖⁻¹ • vk = ‖vk‖⁻¹ • (u₀ + δ • ek) from rfl]
      ext m
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : ‖vk‖ ≠ 0 := hvk_pos.ne'
      field_simp
      ring
    rw [hcf, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvk_pos)]
    calc ‖vk‖⁻¹ * ‖(1 - ‖vk‖) • u₀ + δ • ek‖
        ≤ 1 * ‖(1 - ‖vk‖) • u₀ + δ • ek‖ :=
          mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      _ ≤ ‖(1 - ‖vk‖) • u₀‖ + ‖δ • ek‖ := by rw [one_mul]; exact norm_add_le _ _
      _ = |1 - ‖vk‖| + δ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ,
            hu₀, hek, mul_one, mul_one]
      _ ≤ 2 * δ := by
          have habs : |1 - ‖vk‖| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
  calc ‖clusteredUnitFrame n δ i - clusteredUnitFrame n δ j‖
      = ‖(clusteredUnitFrame n δ i - u₀) + (u₀ - clusteredUnitFrame n δ j)‖ := by abel_nf
    _ ≤ ‖clusteredUnitFrame n δ i - u₀‖ + ‖clusteredUnitFrame n δ j - u₀‖ := by
        simpa only [norm_sub_rev u₀] using
          norm_add_le (clusteredUnitFrame n δ i - u₀) (u₀ - clusteredUnitFrame n δ j)
    _ ≤ 2 * δ + 2 * δ := add_le_add (hdist_u₀ i) (hdist_u₀ j)
    _ = 4 * δ := by ring

/-- With `δ = 1 / 500`, every pair of vectors in `clusteredUnitFrame n (1 / 500)` has norm
distance strictly less than `1 / 100` (and hence `< 1 / 64 < 1 / 8`). -/
theorem norm_clusteredUnitFrame_fiveHundredth_sub_lt (n : ℕ) (i j : Fin n) :
    ‖clusteredUnitFrame n (1 / 500) i - clusteredUnitFrame n (1 / 500) j‖ < 1 / 100 := by
  have hle := norm_clusteredUnitFrame_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 500) i j
  linarith

/-- Concrete `4`-dimensional witness: `clusteredUnitFrame 4 (1 / 500)` is a genuine unit-norm
frame on `EuclideanSpace ℝ (Fin 4)` that is not piecewise scalable with respect to the rank-`2`
canonical coordinate projection `canonicalProjPrefix ℝ 2`. -/
theorem not_isPiecewiseScalableWith_clusteredUnitFrame_finFour :
    ¬ IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ 2) (clusteredUnitFrame 4 (1 / 500)) := by
  refine not_isPiecewiseScalableWith_euclidean_finFour
    (isFrame_clusteredUnitFrame (by norm_num))
    (norm_clusteredUnitFrame (by norm_num))
    (by norm_num : (1 : ℝ) / 100 < 1 / 8)
    (fun i j _ ↦ norm_clusteredUnitFrame_fiveHundredth_sub_lt 4 i j) ?_
  rw [finrank_range_canonicalProjPrefix]
  decide

/-- Concrete `n`-dimensional witness: for every `n` and `k` with `2 ≤ k ≤ n - 2`,
`clusteredUnitFrame n (1 / 500)` is a unit-norm frame on `EuclideanSpace ℝ (Fin n)` that is not
piecewise scalable with respect to the rank-`k` canonical prefix projection
`canonicalProjPrefix ℝ k`. -/
theorem not_isPiecewiseScalableWith_clusteredUnitFrame {n k : ℕ} (hk_lo : 2 ≤ k)
    (hk_hi : k ≤ n - 2) :
    ¬ IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ k) (clusteredUnitFrame n (1 / 500)) := by
  have hrank : finrank ℝ (LinearMap.range
      (canonicalProjPrefix ℝ (n := n) k :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) = k := by
    rw [finrank_range_canonicalProjPrefix]
    omega
  refine not_isPiecewiseScalableWith_euclidean_of_rank_between
    (isFrame_clusteredUnitFrame (by norm_num))
    (norm_clusteredUnitFrame (by norm_num))
    (by norm_num : (1 : ℝ) / 100 < 1 / 64)
    (fun i j _ ↦ norm_clusteredUnitFrame_fiveHundredth_sub_lt n i j)
    (by omega)
    (by omega)

/-- **Joint satisfiability of the clustered-frame obstruction hypotheses.** For every ambient
dimension `n` and rank `k` satisfying `2 ≤ k ≤ n - 2`, there exist a unit-norm frame
`Φ : Fin n → EuclideanSpace ℝ (Fin n)` with pairwise distances `< 1 / 100 < 1 / 64` and a rank-`k`
orthogonal projection `P` on `EuclideanSpace ℝ (Fin n)` with `¬ IsPiecewiseScalableWith ℝ P Φ`. -/
theorem exists_clustered_unit_frame_obstruction {n k : ℕ} (hk_lo : 2 ≤ k) (hk_hi : k ≤ n - 2) :
    ∃ (Φ : Fin n → EuclideanSpace ℝ (Fin n))
      (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      IsFrame ℝ Φ ∧ (∀ i, ‖Φ i‖ = 1) ∧ (∀ i j, i ≠ j → ‖Φ i - Φ j‖ < 1 / 100) ∧
        IsStarProjection P ∧
        finrank ℝ (LinearMap.range
          (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) = k ∧
        ¬ IsPiecewiseScalableWith ℝ P Φ := by
  refine ⟨clusteredUnitFrame n (1 / 500), canonicalProjPrefix ℝ k,
    isFrame_clusteredUnitFrame (by norm_num),
    norm_clusteredUnitFrame (by norm_num),
    fun i j _ ↦ norm_clusteredUnitFrame_fiveHundredth_sub_lt n i j,
    isStarProjection_canonicalProjPrefix ℝ k,
    by rw [finrank_range_canonicalProjPrefix]; omega,
    not_isPiecewiseScalableWith_clusteredUnitFrame hk_lo hk_hi⟩

end NonVacuityWitness

end Papers.arxiv_2203_12678
