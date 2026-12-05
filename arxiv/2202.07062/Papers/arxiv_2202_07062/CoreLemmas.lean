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

public import Papers.arxiv_2202_07062.CoreDefs

/-!
# Deficient Vectors, Core Reduction Lemmas, and Non-Deficient Isolable Witness

Formalization of Lemma `lem0`, the Remark/Example separating isolability from deficiency, and
the core reduction lemmas `lemcore1` and `lemcore2` from Section 3 of Casazza, Campbell, and Tran,
*The core of a Grassmannian frame* (`main.tex`,
`arXiv:2202.07062v1`, lines 186–248).

## Main declarations

* Deficiency implies isolability and core reduction lemmas (`Papers.arxiv_2202_07062`):
  `isIsolable_of_isDeficient`, `setCoherence_sdiff_eq_of_subset_isolatedVectors`,
  `isolableVectors_sdiff_eq_of_subset_isolatedVectors`,
  `isolableVectors_sdiff_union_eq_of_subset_isolatedVectors`, `disjoint_isolableVectors_sdiff`,
  `sdiff_isolableVectors_sdiff_eq_of_subset_isolatedVectors`,
  `isolableVectors_sdiff_union_isolatedVectors`, `exists_isolated_replacement_of_isolableVectors`.
* Repaired non-deficient isolable witness (`Papers.arxiv_2202_07062`):
  `isolableNonDeficientExample`, `isolableNonDeficientExample_def`,
  `baseVec_mem_isolableNonDeficientExample`, `norm_eq_one_of_mem_isolableNonDeficientExample`,
  `card_isolableNonDeficientExample`, `setCoherence_isolableNonDeficientExample`,
  `not_isDeficient_isolableNonDeficientExample`, `isIsolable_isolableNonDeficientExample`,
  `exists_isIsolable_not_isDeficient_finThree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 3,
lines 186–248):
*  (lines 187–196): `isIsolable_of_isDeficient`.
* Section 3 Remark and Example (lines 207–220): `isolableNonDeficientExample`,
  `card_isolableNonDeficientExample`, `setCoherence_isolableNonDeficientExample`,
  `not_isDeficient_isolableNonDeficientExample`, `isIsolable_isolableNonDeficientExample`,
  `exists_isIsolable_not_isDeficient_finThree`.
*  (lines 222–229): `isolableVectors_sdiff_union_isolatedVectors`,
  `isolableVectors_sdiff_union_eq_of_subset_isolatedVectors`,
  `isolableVectors_sdiff_eq_of_subset_isolatedVectors`, `disjoint_isolableVectors_sdiff`,
  `sdiff_isolableVectors_sdiff_eq_of_subset_isolatedVectors`.
*  (lines 233–247): `exists_isolated_replacement_of_isolableVectors`.

## Formalization Notes

* Section 3 Example (lines 214–220) states $\alpha \in (0, 1)$, but
  $|\langle y_2, y_3 \rangle| = |2\alpha^2 - 1| \le \alpha$ holds iff $1/2 \le \alpha \le 1$; for
  $0 < \alpha < 1/2$, $\mathrm{coh}(X) = 1 - 2\alpha^2 > \alpha$. We restrict to
  $1/2 \le \alpha < 1$ (and instantiate the Remark witness at $\alpha = 1/2$).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Deficiency Implies Isolability and Core Reduction Lemmas -/

section CoreLemmas

private lemma norm_inner_lt_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a a' z : E} {δ α : ℝ}
    (hz : ‖z‖ = 1) (hsub : ‖a - a'‖ < δ) (hadd : δ + ‖⟪a, z⟫_ℝ‖ ≤ α) :
    ‖⟪a', z⟫_ℝ‖ < α := by
  have hdiff : ⟪a', z⟫_ℝ = ⟪a' - a, z⟫_ℝ + ⟪a, z⟫_ℝ := by
    rw [← inner_add_left, sub_add_cancel]
  have htri : ‖⟪a', z⟫_ℝ‖ ≤ ‖a - a'‖ + ‖⟪a, z⟫_ℝ‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have hcs : ‖⟪a' - a, z⟫_ℝ‖ ≤ ‖a - a'‖ := by
      simpa [norm_sub_rev, hz, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (a' - a) z
    linarith
  linarith

private lemma exists_unit_orthogonal_and_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Submodule ℝ E} (hS : S ≠ ⊤)
    (x : E) :
    ∃ z : E, ‖z‖ = 1 ∧ 0 ≤ ⟪x, z⟫_ℝ ∧ ∀ y ∈ S, ⟪z, y⟫_ℝ = 0 := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have horth : Sᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hS
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  let z₁ : E := ‖z₀‖⁻¹ • z₀
  have hz₁_norm : ‖z₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₀_pos),
      inv_mul_cancel₀ hz₀_pos.ne']
  have hz₁_orth : ∀ y ∈ S, ⟪z₁, y⟫_ℝ = 0 := fun y hy ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      (S.mem_orthogonal z₀).mp hz₀_mem y hy, mul_zero]
  by_cases hxz : 0 ≤ ⟪x, z₁⟫_ℝ
  · exact ⟨z₁, hz₁_norm, hxz, hz₁_orth⟩
  · refine ⟨-z₁, by simpa using hz₁_norm, ?_, fun y hy ↦ ?_⟩
    · rw [inner_neg_right]
      linarith
    · rw [inner_neg_left, hz₁_orth y hy, neg_zero]

/-- In a finite-dimensional real inner product space, every deficient vector of a unit-norm set
with positive coherence is isolable. -/
theorem isIsolable_of_isDeficient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Finset E} (hX : ∀ y ∈ X, ‖y‖ = 1)
    (hcoh : 0 < setCoherence X) {x : E} (hx : x ∈ X) (hdef : IsDeficient X x) :
    IsIsolable X x := by
  classical
  set α : ℝ := setCoherence X
  set S : Submodule ℝ E := Submodule.span ℝ (alphaNeighbors X α x : Set E)
  obtain ⟨z, hz_norm, hxz, hz_orth⟩ :=
    exists_unit_orthogonal_and_inner_nonneg (isDeficient_iff.mp hdef) x
  let Y : Finset E := X.filter fun y ↦ y ≠ x ∧ ‖⟪x, y⟫_ℝ‖ < α
  have hδ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < α ∧ ∀ y ∈ Y, ‖⟪x, y⟫_ℝ‖ ≤ δ := by
    by_cases hY : Y.Nonempty
    · refine ⟨Y.sup' hY fun y ↦ ‖⟪x, y⟫_ℝ‖, ?_, ?_, fun y hy ↦ ?_⟩
      · obtain ⟨y₀, hy₀⟩ := hY
        exact (norm_nonneg _).trans (Finset.le_sup' (fun y ↦ ‖⟪x, y⟫_ℝ‖) hy₀)
      · exact (Finset.sup'_lt_iff hY).mpr fun y hy ↦ (Finset.mem_filter.mp hy).2.2
      · exact Finset.le_sup' (fun y ↦ ‖⟪x, y⟫_ℝ‖) hy
    · refine ⟨0, le_rfl, hcoh, fun y hy ↦ False.elim (hY ⟨y, hy⟩)⟩
  obtain ⟨δ, _, hδα, hY_le⟩ := hδ
  intro ε hε
  let t : ℝ := min (ε / 4) ((α - δ) / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_eps : 2 * t < ε := by
    have : t ≤ ε / 4 := min_le_left _ _
    linarith
  have ht_gap : t ≤ α - δ := (min_le_right _ _).trans (by linarith)
  let r : ℝ := ‖x + t • z‖
  have hx_norm : ‖x‖ = 1 := hX x hx
  have hr_sq : r ^ 2 = 1 + 2 * t * ⟪x, z⟫_ℝ + t ^ 2 := by
    dsimp [r]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hx_norm, hz_norm]
    ring
  have hr_gt_one : 1 < r := by
    have hxz_nn : 0 ≤ 2 * t * ⟪x, z⟫_ℝ := mul_nonneg (by positivity) hxz
    have hr_sq_gt : 1 < r ^ 2 := by nlinarith [sq_pos_of_pos ht_pos]
    nlinarith [norm_nonneg (x + t • z)]
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hr_le : r ≤ 1 + t := by
    calc r = ‖x + t • z‖ := rfl
      _ ≤ ‖x‖ + ‖t • z‖ := norm_add_le _ _
      _ = 1 + t := by
          rw [hx_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hz_norm, mul_one]
  let x' : E := r⁻¹ • (x + t • z)
  have hx'_norm : ‖x'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hx'_dist : ‖x - x'‖ < ε := by
    have hsub : x - x' = (1 - r⁻¹) • x - (r⁻¹ * t) • z := by
      dsimp [x']
      rw [smul_add, smul_smul, sub_smul, one_smul]
      abel
    have h1r_nn : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr_gt_one.le)
    have hrt_nn : 0 ≤ r⁻¹ * t := mul_nonneg (inv_nonneg.mpr hr_pos.le) ht_pos.le
    have htri : ‖x - x'‖ ≤ (1 - r⁻¹) + r⁻¹ * t := by
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1r_nn,
        abs_of_nonneg hrt_nn, hx_norm, hz_norm, mul_one, mul_one]
    have h1r_lt : 1 - r⁻¹ < t := by
      have hr1 : 1 - r⁻¹ = (r - 1) / r := by field_simp [hr_pos.ne']
      rw [hr1, div_lt_iff₀ hr_pos]
      nlinarith
    have hrt_lt : r⁻¹ * t < t := by
      rw [inv_mul_lt_iff₀ hr_pos]
      nlinarith
    linarith
  refine ⟨x', hx'_norm, hx'_dist, fun y hy hyx ↦ ?_⟩
  have hy_norm : ‖y‖ = 1 := hX y hy
  have hxy_le : ‖⟪x, y⟫_ℝ‖ ≤ α := norm_inner_le_setCoherence hx hy hyx.symm
  have hx'_inner : ⟪x', y⟫_ℝ = r⁻¹ * (⟪x, y⟫_ℝ + t * ⟪z, y⟫_ℝ) := by
    dsimp [x']
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
  have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt_one
  rcases eq_or_lt_of_le hxy_le with hxy_eq | hxy_lt
  · have hy_mem : y ∈ alphaNeighbors X α x := mem_alphaNeighbors_iff.mpr ⟨hy, hxy_eq⟩
    have hzy : ⟪z, y⟫_ℝ = 0 := hz_orth y (Submodule.subset_span hy_mem)
    rw [hx'_inner, hzy, mul_zero, add_zero, norm_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), hxy_eq]
    exact mul_lt_of_lt_one_left hcoh hr_inv_lt
  · have hyY : y ∈ Y := Finset.mem_filter.mpr ⟨hy, hyx, hxy_lt⟩
    have hy_le_δ : ‖⟪x, y⟫_ℝ‖ ≤ δ := hY_le y hyY
    have hzy_le : ‖⟪z, y⟫_ℝ‖ ≤ 1 := by
      simpa [hz_norm, hy_norm, mul_one] using norm_inner_le_norm (𝕜 := ℝ) z y
    have hnum_le : ‖⟪x, y⟫_ℝ + t * ⟪z, y⟫_ℝ‖ ≤ α := by
      calc ‖⟪x, y⟫_ℝ + t * ⟪z, y⟫_ℝ‖
          ≤ ‖⟪x, y⟫_ℝ‖ + ‖t * ⟪z, y⟫_ℝ‖ := norm_add_le _ _
        _ = ‖⟪x, y⟫_ℝ‖ + t * ‖⟪z, y⟫_ℝ‖ := by
            rw [norm_mul, Real.norm_eq_abs t, abs_of_pos ht_pos]
        _ ≤ δ + t * 1 := by linarith [mul_le_mul_of_nonneg_left hzy_le ht_pos.le]
        _ ≤ α := by linarith
    rw [hx'_inner, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hr_pos.le)).trans_lt
      (mul_lt_of_lt_one_left hcoh hr_inv_lt)

section ReductionLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

/-- Removing any subset `S ⊆ isolatedVectors X` preserves `setCoherence`. -/
theorem setCoherence_sdiff_eq_of_subset_isolatedVectors {X S : Finset E}
    (hSX : S ⊆ isolatedVectors X) :
    setCoherence (X \ S) = setCoherence X := by
  refine setCoherence_sdiff_eq_of_subset_isolated fun z hz y hy ↦ ?_
  have hz_iso := (mem_isolatedVectors_iff.mp (hSX hz)).2
  exact (isIsolated_iff_forall_mem_erase.mp hz_iso) y hy

/-- For any `S ⊆ isolatedVectors X` in a unit-norm set `X`, the isolable vectors of `X \ S`
coincide with `isolableVectors X \ S`. -/
theorem isolableVectors_sdiff_eq_of_subset_isolatedVectors {X S : Finset E}
    (hX : ∀ y ∈ X, ‖y‖ = 1) (hSX : S ⊆ isolatedVectors X) :
    isolableVectors (X \ S) = isolableVectors X \ S := by
  have hcoh : setCoherence (X \ S) = setCoherence X :=
    setCoherence_sdiff_eq_of_subset_isolatedVectors hSX
  ext y
  simp only [mem_isolableVectors_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hyX, hyS⟩, hy_iso⟩
    refine ⟨⟨hyX, fun ε hε ↦ ?_⟩, hyS⟩
    have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ z ∈ S, δ + ‖⟪y, z⟫_ℝ‖ ≤ setCoherence X := by
      by_cases hS : S.Nonempty
      · let M : ℝ := S.sup' hS fun z ↦ ‖⟪y, z⟫_ℝ‖
        have hM_lt : M < setCoherence X := (Finset.sup'_lt_iff hS).mpr fun z hzS ↦ by
          have hz_iso := (mem_isolatedVectors_iff.mp (hSX hzS)).2
          have hyz : y ≠ z := fun h ↦ hyS (h ▸ hzS)
          rw [real_inner_comm]
          exact isIsolated_iff.mp hz_iso y hyX hyz
        refine ⟨min ε (setCoherence X - M), lt_min hε (sub_pos.mpr hM_lt), min_le_left _ _,
          fun z hzS ↦ ?_⟩
        have hle_M : ‖⟪y, z⟫_ℝ‖ ≤ M := Finset.le_sup' (fun w ↦ ‖⟪y, w⟫_ℝ‖) hzS
        have hle_diff : min ε (setCoherence X - M) ≤ setCoherence X - M := min_le_right _ _
        linarith
      · exact ⟨ε, hε, le_rfl, fun z hzS ↦ False.elim (hS ⟨z, hzS⟩)⟩
    obtain ⟨δ, hδ_pos, hδ_eps, hδ_bound⟩ := hδ
    obtain ⟨y', hy'_norm, hy'_dist, hy'_lt⟩ := isIsolable_iff.mp hy_iso δ hδ_pos
    refine ⟨y', hy'_norm, hy'_dist.trans_le hδ_eps, fun z hzX hzy ↦ ?_⟩
    by_cases hzS : z ∈ S
    · have hz_norm : ‖z‖ = 1 := hX z (isolatedVectors_subset (hSX hzS))
      exact norm_inner_lt_of_norm_sub_lt hz_norm hy'_dist (hδ_bound z hzS)
    · rw [← hcoh]
      exact hy'_lt z (Finset.mem_sdiff.mpr ⟨hzX, hzS⟩) hzy
  · rintro ⟨⟨hyX, hy_iso⟩, hyS⟩
    refine ⟨⟨hyX, hyS⟩, fun ε hε ↦ ?_⟩
    obtain ⟨y', hy'_norm, hy'_dist, hy'_lt⟩ := isIsolable_iff.mp hy_iso ε hε
    refine ⟨y', hy'_norm, hy'_dist, fun z hz hzy ↦ ?_⟩
    rw [hcoh]
    exact hy'_lt z (Finset.sdiff_subset hz) hzy

/-- Generalized isolation-peeling lemma: for any `S ⊆ isolatedVectors X` in a unit-norm set `X`,
`isolableVectors (X \ S) ∪ S = isolableVectors X`. -/
theorem isolableVectors_sdiff_union_eq_of_subset_isolatedVectors {X S : Finset E}
    (hX : ∀ y ∈ X, ‖y‖ = 1) (hSX : S ⊆ isolatedVectors X) :
    isolableVectors (X \ S) ∪ S = isolableVectors X := by
  rw [isolableVectors_sdiff_eq_of_subset_isolatedVectors hX hSX]
  exact Finset.sdiff_union_of_subset (hSX.trans (isolatedVectors_subset_isolableVectors hX))

/-- `isolableVectors (X \ S)` is disjoint from `S`. -/
theorem disjoint_isolableVectors_sdiff (X S : Finset E) :
    Disjoint (isolableVectors (X \ S)) S :=
  Finset.disjoint_of_subset_left isolableVectors_subset Finset.sdiff_disjoint

/-- Removing the isolable vectors of `X \ S` from `X \ S` yields `X \ isolableVectors X` whenever
`S ⊆ isolatedVectors X` in a unit-norm set `X`. -/
theorem sdiff_isolableVectors_sdiff_eq_of_subset_isolatedVectors {X S : Finset E}
    (hX : ∀ y ∈ X, ‖y‖ = 1) (hSX : S ⊆ isolatedVectors X) :
    (X \ S) \ isolableVectors (X \ S) = X \ isolableVectors X := by
  rw [isolableVectors_sdiff_eq_of_subset_isolatedVectors hX hSX]
  have hsub : S ⊆ isolableVectors X := hSX.trans (isolatedVectors_subset_isolableVectors hX)
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hxX, hxS⟩, hnot⟩
    exact ⟨hxX, fun hxI ↦ hnot ⟨hxI, hxS⟩⟩
  · rintro ⟨hxX, hxI⟩
    exact ⟨⟨hxX, fun hxS ↦ hxI (hsub hxS)⟩, fun ⟨h, _⟩ ↦ hxI h⟩

/-- Isolation-peeling lemma: for any finite unit-norm set `X`,
`isolableVectors (X \ isolatedVectors X) ∪ isolatedVectors X = isolableVectors X`. -/
theorem isolableVectors_sdiff_union_isolatedVectors {X : Finset E} (hX : ∀ y ∈ X, ‖y‖ = 1) :
    isolableVectors (X \ isolatedVectors X) ∪ isolatedVectors X = isolableVectors X :=
  isolableVectors_sdiff_union_eq_of_subset_isolatedVectors hX Finset.Subset.rfl

private theorem exists_isolated_replacement_of_subset_isolable {X s : Finset E}
    (hX : ∀ y ∈ X, ‖y‖ = 1) (hs : s ⊆ isolableVectors X) :
    ∃ Z : Finset E, (∀ z ∈ Z, ‖z‖ = 1) ∧ Z.card = s.card ∧ Disjoint (X \ s) Z ∧
      ∀ z ∈ Z, ∀ x ∈ ((X \ s) ∪ Z).erase z, ‖⟪z, x⟫_ℝ‖ < setCoherence X := by
  have hcoh_le : setCoherence X ≤ 1 := setCoherence_le_one hX
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨∅, by simp, rfl, Finset.disjoint_empty_right _, by simp⟩
  | @insert a s' ha ih =>
      have hs' : s' ⊆ isolableVectors X := (Finset.subset_insert a s').trans hs
      have haI : a ∈ isolableVectors X := hs (Finset.mem_insert_self a s')
      obtain ⟨haX, ha_iso⟩ := mem_isolableVectors_iff.mp haI
      obtain ⟨Z', hZ'_unit, hZ'_card, hZ'_disj, hZ'_lt⟩ := ih hs'
      have ha_sdiff : a ∈ X \ s' := Finset.mem_sdiff.mpr ⟨haX, ha⟩
      have ha_notZ' : a ∉ Z' := Finset.disjoint_left.mp hZ'_disj ha_sdiff
      have ha_lt_Z' : ∀ z ∈ Z', ‖⟪a, z⟫_ℝ‖ < setCoherence X := fun z hz ↦ by
        have haz : a ≠ z := fun h ↦ ha_notZ' (h ▸ hz)
        have ha_mem : a ∈ ((X \ s') ∪ Z').erase z :=
          Finset.mem_erase.mpr ⟨haz, Finset.mem_union_left Z' ha_sdiff⟩
        rw [real_inner_comm]
        exact hZ'_lt z hz a ha_mem
      have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Z', ε + ‖⟪a, z⟫_ℝ‖ ≤ setCoherence X := by
        by_cases hZ' : Z'.Nonempty
        · let M : ℝ := Z'.sup' hZ' fun z ↦ ‖⟪a, z⟫_ℝ‖
          have hM_lt : M < setCoherence X := (Finset.sup'_lt_iff hZ').mpr ha_lt_Z'
          refine ⟨setCoherence X - M, sub_pos.mpr hM_lt, fun z hz ↦ ?_⟩
          have hle : ‖⟪a, z⟫_ℝ‖ ≤ M := Finset.le_sup' (fun w ↦ ‖⟪a, w⟫_ℝ‖) hz
          linarith
        · exact ⟨1, zero_lt_one, fun z hz ↦ False.elim (hZ' ⟨z, hz⟩)⟩
      obtain ⟨ε, hε_pos, hε_bound⟩ := hε
      obtain ⟨a', ha'_norm, ha'_dist, ha'_lt_X⟩ := isIsolable_iff.mp ha_iso ε hε_pos
      have ha'_lt_Z' : ∀ z ∈ Z', ‖⟪a', z⟫_ℝ‖ < setCoherence X := fun z hz ↦
        norm_inner_lt_of_norm_sub_lt (hZ'_unit z hz) ha'_dist (hε_bound z hz)
      have ha'_notZ' : a' ∉ Z' := fun hmem ↦ by
        have h1 := ha'_lt_Z' a' hmem
        rw [real_inner_self_eq_norm_sq, ha'_norm, one_pow, norm_one] at h1
        linarith
      have ha'_not_sdiff : a' ∉ X \ insert a s' := fun hmem ↦ by
        obtain ⟨ha'X, ha'_not_ins⟩ := Finset.mem_sdiff.mp hmem
        have ha'_ne_a : a' ≠ a := fun h ↦ ha'_not_ins (h ▸ Finset.mem_insert_self a s')
        have h1 := ha'_lt_X a' ha'X ha'_ne_a
        rw [real_inner_self_eq_norm_sq, ha'_norm, one_pow, norm_one] at h1
        linarith
      refine ⟨insert a' Z', ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ha'_norm
        · exact hZ'_unit z hz'
      · rw [Finset.card_insert_of_notMem ha'_notZ', Finset.card_insert_of_notMem ha, hZ'_card]
      · exact Finset.disjoint_insert_right.mpr
          ⟨ha'_not_sdiff, Finset.disjoint_of_subset_left
            (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert a s')) hZ'_disj⟩
      · intro z hz x hx
        obtain ⟨hxz, hx_un⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · rcases Finset.mem_union.mp hx_un with hx_sd | hx_Z
          · obtain ⟨hxX, hx_ins⟩ := Finset.mem_sdiff.mp hx_sd
            have hxa : x ≠ a := fun h ↦ hx_ins (h ▸ Finset.mem_insert_self a s')
            exact ha'_lt_X x hxX hxa
          · rcases Finset.mem_insert.mp hx_Z with rfl | hx_Z'
            · exact False.elim (hxz rfl)
            · exact ha'_lt_Z' x hx_Z'
        · rcases Finset.mem_union.mp hx_un with hx_sd | hx_Z
          · have hx_sd' : x ∈ X \ s' :=
              Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert a s') hx_sd
            exact hZ'_lt z hz' x (Finset.mem_erase.mpr ⟨hxz, Finset.mem_union_left Z' hx_sd'⟩)
          · rcases Finset.mem_insert.mp hx_Z with rfl | hx_Z'
            · rw [norm_inner_symm]
              exact ha'_lt_Z' z hz'
            · exact hZ'_lt z hz' x (Finset.mem_erase.mpr ⟨hxz, Finset.mem_union_right _ hx_Z'⟩)

/-- Simultaneous replacement of all isolable vectors: for any finite unit-norm set `X`, there
exists a unit-norm set `Z` of size `(isolableVectors X).card`, disjoint from
`X \ isolableVectors X`, such that every `z ∈ Z` has inner-product magnitude strictly less than
`setCoherence X` with every other vector in `(X \ isolableVectors X) ∪ Z`. -/
theorem exists_isolated_replacement_of_isolableVectors {X : Finset E} (hX : ∀ y ∈ X, ‖y‖ = 1) :
    ∃ Z : Finset E, (∀ z ∈ Z, ‖z‖ = 1) ∧ Z.card = (isolableVectors X).card ∧
      Disjoint (X \ isolableVectors X) Z ∧
      ∀ z ∈ Z, ∀ x ∈ ((X \ isolableVectors X) ∪ Z).erase z, ‖⟪z, x⟫_ℝ‖ < setCoherence X :=
  exists_isolated_replacement_of_subset_isolable hX Finset.Subset.rfl

end ReductionLemmas

end CoreLemmas

/-! ### Repaired Non-Deficient Isolable Example in `EuclideanSpace ℝ (Fin 3)` -/

section RepairedExample

private lemma norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma card_four_of_pairwise_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private lemma norm_toLp_finThree_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_finThree]
    exact h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma inner_toLp_finThree (a b c d e f : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)),
      (WithLp.toLp 2 ![d, e, f] : EuclideanSpace ℝ (Fin 3))⟫_ℝ = a * d + b * e + c * f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change d * a + e * b + f * c = a * d + b * e + c * f
  ring

private lemma finThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma ne_of_finThree_coord {u v : EuclideanSpace ℝ (Fin 3)} (i : Fin 3) (h : u i ≠ v i) :
    u ≠ v := fun heq ↦ h (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) heq)

/-- Four-vector unit-norm family in `EuclideanSpace ℝ (Fin 3)` parameterized by `α`:
`x₀ = (0, 0, 1)`, `y₁ = (√(1 - α²), 0, α)`, `y₂ = (0, √(1 - α²), α)`, and
`y₃ = (0, -√(1 - α²), α)`. For `1 / 2 ≤ α < 1`, `x₀` is isolable yet not deficient. -/
def isolableNonDeficientExample (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  {WithLp.toLp 2 ![0, 0, 1],
   WithLp.toLp 2 ![Real.sqrt (1 - α ^ 2), 0, α],
   WithLp.toLp 2 ![0, Real.sqrt (1 - α ^ 2), α],
   WithLp.toLp 2 ![0, -Real.sqrt (1 - α ^ 2), α]}

/-- Definitional equation for `isolableNonDeficientExample`. -/
theorem isolableNonDeficientExample_def (α : ℝ) :
    isolableNonDeficientExample α =
      {WithLp.toLp 2 ![0, 0, 1],
       WithLp.toLp 2 ![Real.sqrt (1 - α ^ 2), 0, α],
       WithLp.toLp 2 ![0, Real.sqrt (1 - α ^ 2), α],
       WithLp.toLp 2 ![0, -Real.sqrt (1 - α ^ 2), α]} := rfl

/-- The base vector `(0, 0, 1)` belongs to `isolableNonDeficientExample α`. -/
theorem baseVec_mem_isolableNonDeficientExample (α : ℝ) :
    (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ isolableNonDeficientExample α :=
  Finset.mem_insert_self _ _

/-- For `1 / 2 ≤ α < 1`, every vector in `isolableNonDeficientExample α` has norm `1`. -/
theorem norm_eq_one_of_mem_isolableNonDeficientExample {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    ∀ y ∈ isolableNonDeficientExample α, ‖y‖ = 1 := by
  have hrad_nn : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hrad_nn
  intro y hy
  rw [isolableNonDeficientExample_def] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact norm_toLp_finThree_eq_one (by norm_num)
  · exact norm_toLp_finThree_eq_one (by linarith)
  · exact norm_toLp_finThree_eq_one (by linarith)
  · exact norm_toLp_finThree_eq_one (by nlinarith)

/-- For `1 / 2 ≤ α < 1`, the four vectors of `isolableNonDeficientExample α` are distinct, so the
set has cardinality `4`. -/
theorem card_isolableNonDeficientExample {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    (isolableNonDeficientExample α).card = 4 := by
  have hr_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [isolableNonDeficientExample_def]
  exact card_four_of_pairwise_ne
    (ne_of_finThree_coord 2 (by simp; linarith))
    (ne_of_finThree_coord 2 (by simp; linarith))
    (ne_of_finThree_coord 2 (by simp; linarith))
    (ne_of_finThree_coord 0 (by simp; linarith))
    (ne_of_finThree_coord 0 (by simp; linarith))
    (ne_of_finThree_coord 1 (by simp; linarith))

/-- For `1 / 2 ≤ α < 1`, the set coherence of `isolableNonDeficientExample α` equals `α`. -/
theorem setCoherence_isolableNonDeficientExample {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    setCoherence (isolableNonDeficientExample α) = α := by
  have hα_pos : 0 < α := by linarith
  have hrad_pos : 0 < 1 - α ^ 2 := by nlinarith
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.sqrt (1 - α ^ 2), 0, α]
  let y₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, Real.sqrt (1 - α ^ 2), α]
  let y₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -Real.sqrt (1 - α ^ 2), α]
  have hle_pair : ∀ u ∈ ({x₀, y₁, y₂, y₃} : Finset _), ∀ v ∈ ({x₀, y₁, y₂, y₃} : Finset _),
      u ≠ v → ‖⟪u, v⟫_ℝ‖ ≤ α := by
    have h2a2 : |2 * α ^ 2 - 1| ≤ α := by rw [abs_le]; constructor <;> nlinarith
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (huv rfl)
      | (rw [inner_toLp_finThree]; simp [abs_of_pos hα_pos]; done)
      | (rw [inner_toLp_finThree]; simp only [zero_mul, mul_zero, add_zero, zero_add, mul_neg,
          neg_mul, neg_zero, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg α)]; nlinarith)
      | (rw [inner_toLp_finThree]; simp only [mul_zero, zero_add, mul_neg,
          neg_mul, Real.mul_self_sqrt hrad_pos.le];
          rw [show -(1 - α ^ 2) + α * α = 2 * α ^ 2 - 1 by ring, Real.norm_eq_abs]; exact h2a2)
  refine le_antisymm ?_ ?_
  · rw [isolableNonDeficientExample_def]
    exact (setCoherence_le_iff hα_pos.le).mpr hle_pair
  · have hx₀1 : x₀ ≠ y₁ := ne_of_finThree_coord 2 (by simp [x₀, y₁]; linarith)
    have hinner : ‖⟪x₀, y₁⟫_ℝ‖ = α := by rw [inner_toLp_finThree]; simp [abs_of_pos hα_pos]
    exact hinner.symm.trans_le (norm_inner_le_setCoherence
      (by rw [isolableNonDeficientExample_def]; simp [x₀])
      (by rw [isolableNonDeficientExample_def]; simp [y₁]) hx₀1)

/-- For `1 / 2 ≤ α < 1`, the base vector `(0, 0, 1)` is not deficient in
`isolableNonDeficientExample α`: its `α`-neighbors `{y₁, y₂, y₃}` span `EuclideanSpace ℝ (Fin 3)`.
-/
theorem not_isDeficient_isolableNonDeficientExample {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    ¬ IsDeficient (isolableNonDeficientExample α) (WithLp.toLp 2 ![0, 0, 1]) := by
  have hα_pos : 0 < α := by linarith
  let r : ℝ := Real.sqrt (1 - α ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r, 0, α]
  let y₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, r, α]
  let y₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -r, α]
  have hcoh : setCoherence (isolableNonDeficientExample α) = α :=
    setCoherence_isolableNonDeficientExample hα₁ hα₂
  have hy1_mem : y₁ ∈ alphaNeighbors (isolableNonDeficientExample α) α x₀ :=
    mem_alphaNeighbors_iff.mpr
      ⟨by rw [isolableNonDeficientExample_def]; simp [y₁, r],
       by rw [inner_toLp_finThree]; simp [abs_of_pos hα_pos]⟩
  have hy2_mem : y₂ ∈ alphaNeighbors (isolableNonDeficientExample α) α x₀ :=
    mem_alphaNeighbors_iff.mpr
      ⟨by rw [isolableNonDeficientExample_def]; simp [y₂, r],
       by rw [inner_toLp_finThree]; simp [abs_of_pos hα_pos]⟩
  have hy3_mem : y₃ ∈ alphaNeighbors (isolableNonDeficientExample α) α x₀ :=
    mem_alphaNeighbors_iff.mpr
      ⟨by rw [isolableNonDeficientExample_def]; simp [y₃, r],
       by rw [inner_toLp_finThree]; simp [abs_of_pos hα_pos]⟩
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ (alphaNeighbors (isolableNonDeficientExample α) α x₀ : Set _)
  have hy1S : y₁ ∈ S := Submodule.subset_span hy1_mem
  have hy2S : y₂ ∈ S := Submodule.subset_span hy2_mem
  have hy3S : y₃ ∈ S := Submodule.subset_span hy3_mem
  have he1 : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    have heq : (1 / (2 * r)) • (y₂ - y₃) = WithLp.toLp 2 ![0, 1, 0] :=
      finThree_ext (by simp [y₂, y₃])
        (by simp [y₂, y₃]; field_simp [hr_pos.ne']; ring) (by simp [y₂, y₃])
    exact heq ▸ S.smul_mem _ (S.sub_mem hy2S hy3S)
  have he2 : (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    have heq : (1 / (2 * α)) • (y₂ + y₃) = WithLp.toLp 2 ![0, 0, 1] :=
      finThree_ext (by simp [y₂, y₃]) (by simp [y₂, y₃])
        (by simp [y₂, y₃]; field_simp [hα_pos.ne']; ring)
    exact heq ▸ S.smul_mem _ (S.add_mem hy2S hy3S)
  have he0 : (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    have heq : (1 / r) • (y₁ - α • WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![1, 0, 0] :=
      finThree_ext (by simp [y₁]; field_simp [hr_pos.ne'])
        (by simp [y₁]) (by simp [y₁])
    exact heq ▸ S.smul_mem _ (S.sub_mem hy1S (S.smul_mem α he2))
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • WithLp.toLp 2 ![1, 0, 0] + v 1 • WithLp.toLp 2 ![0, 1, 0] +
        v 2 • WithLp.toLp 2 ![0, 0, 1] :=
      finThree_ext (by simp) (by simp) (by simp)
    rw [hv]
    exact S.add_mem (S.add_mem (S.smul_mem _ he0) (S.smul_mem _ he1)) (S.smul_mem _ he2)
  rw [isDeficient_iff, hcoh]
  exact not_not.mpr htop

/-- For `1 / 2 ≤ α < 1`, the base vector `(0, 0, 1)` is isolable in
`isolableNonDeficientExample α`, witnessed by `x' = (-δ, 0, √(1 - δ²))` for small `δ > 0`. -/
theorem isIsolable_isolableNonDeficientExample {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    IsIsolable (isolableNonDeficientExample α) (WithLp.toLp 2 ![0, 0, 1]) := by
  have hα_pos : 0 < α := by linarith
  have hrad_pos : 0 < 1 - α ^ 2 := by nlinarith
  set r : ℝ := Real.sqrt (1 - α ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_lt_one : r < 1 := by
    rw [show r = Real.sqrt (1 - α ^ 2) from rfl, Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_pos_of_pos hα_pos]
  have hcoh : setCoherence (isolableNonDeficientExample α) = α :=
    setCoherence_isolableNonDeficientExample hα₁ hα₂
  intro ε hε
  let δ : ℝ := min (α / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_α : δ < α := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  have hδ_lt_one : δ < 1 := hδ_α.trans hα₂
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
  let s : ℝ := Real.sqrt (1 - δ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1δ_pos
  have hs_sq : s ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1δ_pos.le
  have hs_lt_one : s < 1 := by
    rw [show s = Real.sqrt (1 - δ ^ 2) from rfl, Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_pos_of_pos hδ_pos]
  have hs_gt : 1 - δ ^ 2 < s := by
    have h1δ_lt : 1 - δ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hδ_pos]
    have hsq_lt : (1 - δ ^ 2) ^ 2 < 1 - δ ^ 2 := by nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq h1δ_pos.le] at this
  let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-δ, 0, s]
  refine ⟨x', ?_, ?_, ?_⟩
  · exact norm_toLp_finThree_eq_one (by linarith)
  · have hsub_sq : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - x'‖ ^ 2 < ε ^ 2 := by
      have hcoord : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - x'‖ ^ 2 =
          δ ^ 2 + (1 - s) ^ 2 := by
        rw [norm_sq_finThree]
        change (0 - -δ) ^ 2 + (0 - 0) ^ 2 + (1 - s) ^ 2 = δ ^ 2 + (1 - s) ^ 2
        ring
      have hcalc : δ ^ 2 + (1 - s) ^ 2 = 2 - 2 * s := by nlinarith [hs_sq]
      rw [hcoord, hcalc]
      nlinarith [sq_pos_of_pos hε]
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - x')]
  · intro y hy hyx
    rw [hcoh]
    rw [isolableNonDeficientExample_def] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact False.elim (hyx rfl)
    · rw [inner_toLp_finThree]
      have hval : (-δ) * r + 0 * 0 + s * α = -δ * r + α * s := by ring
      rw [hval, Real.norm_eq_abs, abs_lt]
      have hδr_lt : δ * r < α := by nlinarith
      have hαs_pos : 0 < α * s := mul_pos hα_pos hs_pos
      have hαs_lt : α * s < α := by nlinarith
      have hδr_pos : 0 < δ * r := mul_pos hδ_pos hr_pos
      exact ⟨by linarith, by linarith⟩
    · rw [inner_toLp_finThree]
      have hval : (-δ) * 0 + 0 * r + s * α = α * s := by ring
      rw [hval, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos hs_pos)]
      nlinarith
    · rw [inner_toLp_finThree]
      have hval : (-δ) * 0 + 0 * (-r) + s * α = α * s := by ring
      rw [hval, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos hs_pos)]
      nlinarith

/-- Non-converse witness: there exists a finite unit-norm set in `EuclideanSpace ℝ (Fin 3)` with
positive coherence containing an isolable vector that is not deficient. -/
theorem exists_isIsolable_not_isDeficient_finThree :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 3)),
      (∀ y ∈ X, ‖y‖ = 1) ∧ 0 < setCoherence X ∧
        ∃ x ∈ X, IsIsolable X x ∧ ¬ IsDeficient X x := by
  refine ⟨isolableNonDeficientExample (1 / 2),
    norm_eq_one_of_mem_isolableNonDeficientExample le_rfl (by norm_num),
    ?_,
    WithLp.toLp 2 ![0, 0, 1],
    baseVec_mem_isolableNonDeficientExample (1 / 2),
    isIsolable_isolableNonDeficientExample le_rfl (by norm_num),
    not_isDeficient_isolableNonDeficientExample le_rfl (by norm_num)⟩
  rw [setCoherence_isolableNonDeficientExample le_rfl (by norm_num)]
  norm_num

end RepairedExample

end Papers.arxiv_2202_07062
