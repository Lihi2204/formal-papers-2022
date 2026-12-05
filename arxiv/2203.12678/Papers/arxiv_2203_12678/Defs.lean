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

public import PaperLib.Analysis.InnerProductSpace.ScalableFrame.Canonical

/-!
# Piecewise Scalable Frames: Definitions, Invariance, 2D Pairs, and Canonical Projections

Foundational definitions and structural properties for piecewise scalable finite frames over `𝕜`
(`[RCLike 𝕜]`) and `ℝ` under standard Lean axioms: `P`-piecewise scalable, piecewise scalable, and
standard piecewise scalable frame predicates, orthogonal-projection range restriction
(`projToRange`), complementary-projection and index-permutation symmetry, nonzero real rescaling
and sign-flip invariance, matrix-column reformulation on `EuclideanSpace ℝ (Fin n)`, universal
piecewise scalability of `2`-vector frames in `2`-dimensional real Hilbert spaces under
non-trivial orthogonal projections, and coordinate canonical projections `canonicalProj` and
prefix projections `canonicalProjPrefix`.

## Main declarations

- **Piecewise scalable predicates & projection-range bridge**:
  `IsPiecewiseScalableWith`, `IsPiecewiseScalable`, `projToRange`, `inner_proj_one_sub_eq_zero`,
  `inner_one_sub_proj_eq_zero`, `norm_proj_sq_add_norm_one_sub_sq`,
  `isParseval_smul_projToRange_iff`, `IsPiecewiseScalableWith.isScalable_projToRange`,
  `isPiecewiseScalableWith_one_sub_iff`, `isPiecewiseScalableWith_comp_equiv_iff`,
  `isPiecewiseScalableWith_of_isScalable`, `isPiecewiseScalableWith_smul_real_iff`,
  `isPiecewiseScalableWith_sign_smul_iff`, `isPiecewiseScalableWith_update_neg_iff`.
- **Matrix columns, 2D 2-frames & canonical projections**:
  `colMatrix`, `isPiecewiseScalableWith_iff_matrix_columns`, `isPiecewiseScalableWith_of_finTwo`,
  `isPiecewiseScalable_of_finTwo`, `canonicalProj`, `canonicalProjPrefix`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`):
- Section 1, Definition  (`lines 147–161, 179`) and 2D theorem (`lines 168–177`).
- Section 3, canonical projections $\Pi_J$ and $\Pi_{[k]}$ (`lines 424–426`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Frame Rescaling, Piecewise Scalable Predicates, and Projection-Range Bridge -/

section FrameInvariance

variable {𝕜 E ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [Fintype ι']

/-- Frame bounds `(A, B)` are preserved under index reparametrization along `σ : ι' ≃ ι`. -/
theorem hasBounds_comp_equiv_iff (σ : ι' ≃ ι) (A B : ℝ) (Φ : ι → E) :
    HasBounds 𝕜 A B (Φ ∘ σ) ↔ HasBounds 𝕜 A B Φ := by
  simp only [hasBounds_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Equiv.sum_comp σ fun i ↦ ‖⟪Φ i, x⟫_𝕜‖ ^ 2]

/-- Being a finite frame is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isFrame_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsFrame 𝕜 (Φ ∘ σ) ↔ IsFrame 𝕜 Φ := by
  simp_rw [isFrame_iff, hasBounds_comp_equiv_iff σ]

private lemma isFrame_smul_real_of_ne_zero {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) {Φ : ι → E}
    (hΦ : IsFrame 𝕜 Φ) : IsFrame 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := by
  obtain ⟨A, B, hA, hAB, hBds⟩ := hΦ
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with hempty | hne
  · refine ⟨A, B, hA, hAB, fun x ↦ ?_⟩
    simpa [hempty] using hBds x
  · let m : ℝ := Finset.univ.inf' hne fun i ↦ c i ^ 2
    let M : ℝ := Finset.univ.sup' hne fun i ↦ c i ^ 2
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ sq_pos_of_ne_zero (hc i)
    have hm_le_M : m ≤ M :=
      (Finset.inf'_le _ hne.choose_spec).trans (Finset.le_sup' (fun i ↦ c i ^ 2) hne.choose_spec)
    refine ⟨m * A, M * B, mul_pos hm_pos hA,
      mul_le_mul hm_le_M hAB hA.le (hm_pos.le.trans hm_le_M), fun x ↦ ?_⟩
    have hterm : ∀ i, ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 = c i ^ 2 * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
    simp_rw [hterm]
    refine ⟨?_, ?_⟩
    · calc m * A * ‖x‖ ^ 2 ≤ ∑ i, m * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
            rw [mul_assoc, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hBds x).1 hm_pos.le
        _ ≤ ∑ i, c i ^ 2 * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (sq_nonneg _)
    · calc ∑ i, c i ^ 2 * ‖⟪Φ i, x⟫_𝕜‖ ^ 2
          ≤ ∑ i, M * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ c j ^ 2) hi) (sq_nonneg _)
        _ ≤ M * B * ‖x‖ ^ 2 := by
            rw [← Finset.mul_sum, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hBds x).2 (hm_pos.le.trans hm_le_M)

/-- Being a finite frame is invariant under individual nonzero real rescaling
`i ↦ (c i : 𝕜) • Φ i`. -/
theorem isFrame_smul_real_iff {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (Φ : ι → E) :
    IsFrame 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) ↔ IsFrame 𝕜 Φ := by
  refine ⟨fun h ↦ ?_, isFrame_smul_real_of_ne_zero hc⟩
  convert isFrame_smul_real_of_ne_zero (fun i ↦ inv_ne_zero (hc i)) h using 1
  ext i
  rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ (hc i), RCLike.ofReal_one, one_smul]

end FrameInvariance

section ProjectionRange

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Canonical element `⟨P x, ⟨x, rfl⟩⟩` of `LinearMap.range (P : E →ₗ[𝕜] E)`. -/
def projToRange (P : E →L[𝕜] E) (x : E) : LinearMap.range (P : E →ₗ[𝕜] E) :=
  ⟨P x, ⟨x, rfl⟩⟩

/-- Definitional equation for `projToRange`. -/
theorem projToRange_def (P : E →L[𝕜] E) (x : E) :
    projToRange P x = ⟨P x, ⟨x, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem coe_projToRange (P : E →L[𝕜] E) (x : E) :
    (projToRange P x : E) = P x := by rfl

/-- Norm preservation for `projToRange`. -/
theorem norm_projToRange (P : E →L[𝕜] E) (x : E) :
    ‖projToRange P x‖ = ‖P x‖ := by rfl

/-- Inner-product preservation for `projToRange`. -/
theorem inner_projToRange (P : E →L[𝕜] E) (x y : E) :
    ⟪projToRange P x, projToRange P y⟫_𝕜 = ⟪P x, P y⟫_𝕜 := by rfl

section StarProjection

variable [CompleteSpace E] [Fintype ι]

/-- For an orthogonal projection `P`, `P x` is orthogonal to `(1 - P) y`. -/
theorem inner_proj_one_sub_eq_zero {P : E →L[𝕜] E} (hP : IsStarProjection P) (x y : E) :
    ⟪P x, (1 - P) y⟫_𝕜 = 0 := by
  have hsym : ⟪P x, (1 - P) y⟫_𝕜 = ⟪x, P ((1 - P) y)⟫_𝕜 :=
    hP.isSelfAdjoint.isSymmetric x ((1 - P) y)
  have hPP : P (P y) = P y := DFunLike.congr_fun hP.isIdempotentElem.eq y
  rw [hsym, sub_apply, one_apply_eq_self, map_sub, hPP, sub_self, inner_zero_right]

/-- For an orthogonal projection `P`, `(1 - P) x` is orthogonal to `P y`. -/
theorem inner_one_sub_proj_eq_zero {P : E →L[𝕜] E} (hP : IsStarProjection P) (x y : E) :
    ⟪(1 - P) x, P y⟫_𝕜 = 0 := by
  rw [← inner_conj_symm, inner_proj_one_sub_eq_zero hP y x, map_zero]

/-- Pythagorean norm decomposition `‖P x‖^2 + ‖(1 - P) x‖^2 = ‖x‖^2` for an orthogonal
projection `P`. -/
theorem norm_proj_sq_add_norm_one_sub_sq {P : E →L[𝕜] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : P x + (1 - P) x = x := by simp
  have horth : ⟪P x, (1 - P) x⟫_𝕜 = 0 := inner_proj_one_sub_eq_zero hP x x
  have hpyth := norm_add_sq (𝕜 := 𝕜) (P x) ((1 - P) x)
  rw [hsum, horth, map_zero, mul_zero, add_zero] at hpyth
  linarith

/-- For an orthogonal projection `P`, `fun i ↦ (a i : 𝕜) • projToRange P (Φ i)` is a Parseval
frame in `LinearMap.range P` if and only if `∑ i, ‖⟪(a i : 𝕜) • P (Φ i), x⟫_𝕜‖^2 = ‖P x‖^2` for
every ambient vector `x : E`. -/
theorem isParseval_smul_projToRange_iff {P : E →L[𝕜] E} (hP : IsStarProjection P)
    (a : ι → ℝ) (Φ : ι → E) :
    IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • projToRange P (Φ i)) ↔
      ∀ x : E, ∑ i, ‖⟪(a i : 𝕜) • P (Φ i), x⟫_𝕜‖ ^ 2 = ‖P x‖ ^ 2 := by
  have hterm : ∀ (i : ι) (x : E),
      ⟪(a i : 𝕜) • projToRange P (Φ i), projToRange P x⟫_𝕜 =
        ⟪(a i : 𝕜) • P (Φ i), x⟫_𝕜 := fun i x ↦ by
    have hsym : ⟪P ((a i : 𝕜) • P (Φ i)), x⟫_𝕜 = ⟪(a i : 𝕜) • P (Φ i), P x⟫_𝕜 :=
      hP.isSelfAdjoint.isSymmetric ((a i : 𝕜) • P (Φ i)) x
    have hPP : P (P (Φ i)) = P (Φ i) := DFunLike.congr_fun hP.isIdempotentElem.eq (Φ i)
    rw [Submodule.coe_inner, Submodule.coe_smul_of_tower, coe_projToRange, coe_projToRange,
      ← hsym, map_smul, hPP]
  rw [isParseval_iff]
  constructor
  · intro hp x
    have hx := hp (projToRange P x)
    simp_rw [hterm, norm_projToRange] at hx
    exact hx
  · intro hx y
    obtain ⟨x, hx0⟩ := LinearMap.mem_range.mp y.2
    have hyeq : y = projToRange P x := Subtype.ext hx0.symm
    rw [hyeq]
    simp_rw [hterm, norm_projToRange]
    exact hx x

end StarProjection

end ProjectionRange

section PiecewiseScalablePredicates

variable {𝕜 E ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι] [Fintype ι']

variable (𝕜) in
/-- A finite family `Φ : ι → E` is **piecewise scalable with respect to `P`** over `𝕜` if `Φ` is a
frame over `𝕜`, `P : E →L[𝕜] E` is an orthogonal projection (`IsStarProjection P`), and there exist
real scaling constants `a b : ι → ℝ` such that
`fun i ↦ (a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i)` is a Parseval frame over `𝕜`. -/
def IsPiecewiseScalableWith (P : E →L[𝕜] E) (Φ : ι → E) : Prop :=
  IsFrame 𝕜 Φ ∧ IsStarProjection P ∧
    ∃ a b : ι → ℝ,
      IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i))

variable (𝕜) in
/-- Definitional equation for `IsPiecewiseScalableWith`. -/
theorem isPiecewiseScalableWith_def (P : E →L[𝕜] E) (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 P Φ =
      (IsFrame 𝕜 Φ ∧ IsStarProjection P ∧
        ∃ a b : ι → ℝ,
          IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i))) := by rfl

@[simp, grind =]
theorem isPiecewiseScalableWith_iff {P : E →L[𝕜] E} {Φ : ι → E} :
    IsPiecewiseScalableWith 𝕜 P Φ ↔
      IsFrame 𝕜 Φ ∧ IsStarProjection P ∧
        ∃ a b : ι → ℝ,
          IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i)) := by rfl

variable (𝕜) in
/-- A finite family `Φ : ι → E` is **piecewise scalable** over `𝕜` if it is piecewise scalable
with respect to some orthogonal projection `P : E →L[𝕜] E`. -/
def IsPiecewiseScalable (Φ : ι → E) : Prop :=
  ∃ P : E →L[𝕜] E, IsPiecewiseScalableWith 𝕜 P Φ

variable (𝕜) in
/-- Definitional equation for `IsPiecewiseScalable`. -/
theorem isPiecewiseScalable_def (Φ : ι → E) :
    IsPiecewiseScalable 𝕜 Φ = ∃ P : E →L[𝕜] E, IsPiecewiseScalableWith 𝕜 P Φ := by rfl

@[simp, grind =]
theorem isPiecewiseScalable_iff {Φ : ι → E} :
    IsPiecewiseScalable 𝕜 Φ ↔ ∃ P : E →L[𝕜] E, IsPiecewiseScalableWith 𝕜 P Φ := by rfl

/-- Every `P`-piecewise scalable family is piecewise scalable. -/
theorem IsPiecewiseScalableWith.isPiecewiseScalable {P : E →L[𝕜] E} {Φ : ι → E}
    (h : IsPiecewiseScalableWith 𝕜 P Φ) : IsPiecewiseScalable 𝕜 Φ :=
  ⟨P, h⟩

/-- Every `P`-piecewise scalable family is a finite frame. -/
theorem IsPiecewiseScalableWith.isFrame {P : E →L[𝕜] E} {Φ : ι → E}
    (h : IsPiecewiseScalableWith 𝕜 P Φ) : IsFrame 𝕜 Φ := by
  rw [isPiecewiseScalableWith_iff] at h
  exact h.1

/-- Every piecewise scalable family is a finite frame. -/
theorem IsPiecewiseScalable.isFrame {Φ : ι → E} (h : IsPiecewiseScalable 𝕜 Φ) : IsFrame 𝕜 Φ := by
  rw [isPiecewiseScalable_iff] at h
  obtain ⟨_, hP⟩ := h
  exact hP.isFrame

/-- The operator witnessing `IsPiecewiseScalableWith 𝕜 P Φ` is an orthogonal projection. -/
theorem IsPiecewiseScalableWith.isStarProjection {P : E →L[𝕜] E} {Φ : ι → E}
    (h : IsPiecewiseScalableWith 𝕜 P Φ) : IsStarProjection P := by
  rw [isPiecewiseScalableWith_iff] at h
  exact h.2.1

/-- If `Φ` is piecewise scalable with respect to `P`, then it is piecewise scalable with respect
to the complementary orthogonal projection `1 - P` by swapping the scaling families `a` and `b`. -/
theorem IsPiecewiseScalableWith.one_sub {P : E →L[𝕜] E} {Φ : ι → E}
    (h : IsPiecewiseScalableWith 𝕜 P Φ) : IsPiecewiseScalableWith 𝕜 (1 - P) Φ := by
  rw [isPiecewiseScalableWith_iff] at h ⊢
  obtain ⟨hΦ, hP, a, b, hp⟩ := h
  refine ⟨hΦ, hP.one_sub, b, a, ?_⟩
  convert hp using 1
  ext i
  rw [sub_sub_cancel, add_comm]

/-- Piecewise scalability with respect to `1 - P` is equivalent to piecewise scalability with
respect to `P`. -/
theorem isPiecewiseScalableWith_one_sub_iff (P : E →L[𝕜] E) (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 (1 - P) Φ ↔ IsPiecewiseScalableWith 𝕜 P Φ :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.one_sub, IsPiecewiseScalableWith.one_sub⟩

/-- If `Φ` is piecewise scalable with respect to `P`, then `fun i ↦ projToRange P (Φ i)` is a
scalable frame in `LinearMap.range P`. -/
theorem IsPiecewiseScalableWith.isScalable_projToRange {P : E →L[𝕜] E} {Φ : ι → E}
    (h : IsPiecewiseScalableWith 𝕜 P Φ) :
    IsScalable 𝕜 (fun i ↦ projToRange P (Φ i)) := by
  rw [isPiecewiseScalableWith_iff] at h
  obtain ⟨_, hP, a, b, hp⟩ := h
  rw [isScalable_iff_exists_real]
  refine ⟨a, (isParseval_smul_projToRange_iff hP a Φ).mpr fun x ↦ ?_⟩
  have hpx := isParseval_iff.mp hp (P x)
  have hterm : ∀ i, ⟪(a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i), P x⟫_𝕜 =
      ⟪(a i : 𝕜) • P (Φ i), x⟫_𝕜 := fun i ↦ by
    have hsym : ⟪P ((a i : 𝕜) • P (Φ i)), x⟫_𝕜 = ⟪(a i : 𝕜) • P (Φ i), P x⟫_𝕜 :=
      hP.isSelfAdjoint.isSymmetric ((a i : 𝕜) • P (Φ i)) x
    have hPP : P (P (Φ i)) = P (Φ i) := DFunLike.congr_fun hP.isIdempotentElem.eq (Φ i)
    rw [inner_add_left, inner_smul_left (x := (1 - P) (Φ i)),
      inner_one_sub_proj_eq_zero hP (Φ i) x, mul_zero, add_zero, ← hsym, map_smul, hPP]
  simpa only [hterm] using hpx

/-- `P`-piecewise scalability is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isPiecewiseScalableWith_comp_equiv_iff (σ : ι' ≃ ι) (P : E →L[𝕜] E) (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 P (Φ ∘ σ) ↔ IsPiecewiseScalableWith 𝕜 P Φ := by
  rw [isPiecewiseScalableWith_iff, isPiecewiseScalableWith_iff, isFrame_comp_equiv_iff σ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, b, hp⟩
    refine ⟨a ∘ σ.symm, b ∘ σ.symm, ?_⟩
    rw [← isParseval_comp_equiv_iff σ]
    simpa [Function.comp_apply] using hp
  · rintro ⟨a, b, hp⟩
    refine ⟨a ∘ σ, b ∘ σ, ?_⟩
    rw [← isParseval_comp_equiv_iff σ] at hp
    simpa [Function.comp_apply] using hp

/-- Piecewise scalability is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isPiecewiseScalable_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsPiecewiseScalable 𝕜 (Φ ∘ σ) ↔ IsPiecewiseScalable 𝕜 Φ := by
  simp_rw [isPiecewiseScalable_iff, isPiecewiseScalableWith_comp_equiv_iff σ]

/-- Every scalable frame is piecewise scalable with respect to any orthogonal projection `P` (using
identical scaling constants `a = b = c`). -/
theorem isPiecewiseScalableWith_of_isScalable {Φ : ι → E} (hΦ : IsScalable 𝕜 Φ) {P : E →L[𝕜] E}
    (hP : IsStarProjection P) : IsPiecewiseScalableWith 𝕜 P Φ := by
  have hFrame : IsFrame 𝕜 Φ := hΦ.isFrame
  obtain ⟨c, _, hp⟩ := hΦ
  rw [isPiecewiseScalableWith_iff]
  refine ⟨hFrame, hP, c, c, ?_⟩
  convert hp using 1
  ext i
  rw [← smul_add, sub_apply, one_apply_eq_self, add_sub_cancel]

/-- Every scalable frame is piecewise scalable. -/
theorem isPiecewiseScalable_of_isScalable {Φ : ι → E} (hΦ : IsScalable 𝕜 Φ) :
    IsPiecewiseScalable 𝕜 Φ :=
  (isPiecewiseScalableWith_of_isScalable hΦ
    ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩).isPiecewiseScalable

/-- `P`-piecewise scalability is invariant under individual nonzero real rescaling
`i ↦ (c i : 𝕜) • Φ i`. -/
theorem isPiecewiseScalableWith_smul_real_iff {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (P : E →L[𝕜] E)
    (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 P (fun i ↦ (c i : 𝕜) • Φ i) ↔ IsPiecewiseScalableWith 𝕜 P Φ := by
  rw [isPiecewiseScalableWith_iff, isPiecewiseScalableWith_iff, isFrame_smul_real_iff hc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, b, hp⟩
    refine ⟨fun i ↦ a i * c i, fun i ↦ b i * c i, ?_⟩
    convert hp using 1
    ext i
    simp [map_smul, smul_smul]
  · rintro ⟨a, b, hp⟩
    refine ⟨fun i ↦ a i * (c i)⁻¹, fun i ↦ b i * (c i)⁻¹, ?_⟩
    convert hp using 1
    ext i
    have hci : (c i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hc i)
    simp [map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hci]

/-- Piecewise scalability is invariant under individual nonzero real rescaling
`i ↦ (c i : 𝕜) • Φ i`. -/
theorem isPiecewiseScalable_smul_real_iff {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (Φ : ι → E) :
    IsPiecewiseScalable 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) ↔ IsPiecewiseScalable 𝕜 Φ := by
  simp_rw [isPiecewiseScalable_iff, isPiecewiseScalableWith_smul_real_iff hc]

/-- `P`-piecewise scalability is invariant under arbitrary `±1` sign changes on the frame
vectors. -/
theorem isPiecewiseScalableWith_sign_smul_iff {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (P : E →L[𝕜] E) (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 P (fun i ↦ ((ε i : ℝ) : 𝕜) • Φ i) ↔
      IsPiecewiseScalableWith 𝕜 P Φ := by
  refine isPiecewiseScalableWith_smul_real_iff (fun i ↦ ?_) P Φ
  rcases hε i with h | h <;> rw [h] <;> norm_num

/-- Piecewise scalability is invariant under arbitrary `±1` sign changes on the frame vectors. -/
theorem isPiecewiseScalable_sign_smul_iff {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (Φ : ι → E) :
    IsPiecewiseScalable 𝕜 (fun i ↦ ((ε i : ℝ) : 𝕜) • Φ i) ↔ IsPiecewiseScalable 𝕜 Φ := by
  simp_rw [isPiecewiseScalable_iff, isPiecewiseScalableWith_sign_smul_iff hε]

/-- Replacing a single vector `Φ i₀` with `-Φ i₀` preserves `P`-piecewise scalability. -/
theorem isPiecewiseScalableWith_update_neg_iff [DecidableEq ι] (P : E →L[𝕜] E) (Φ : ι → E)
    (i₀ : ι) :
    IsPiecewiseScalableWith 𝕜 P (Function.update Φ i₀ (-Φ i₀)) ↔
      IsPiecewiseScalableWith 𝕜 P Φ := by
  let ε : ι → ℝ := fun i ↦ if i = i₀ then -1 else 1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by dsimp only [ε]; split_ifs <;> simp
  have hfun : Function.update Φ i₀ (-Φ i₀) = fun i ↦ ((ε i : ℝ) : 𝕜) • Φ i := by
    ext i
    dsimp only [ε]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  rw [hfun]
  exact isPiecewiseScalableWith_sign_smul_iff hε P Φ

/-- Replacing a single vector `Φ i₀` with `-Φ i₀` preserves piecewise scalability. -/
theorem isPiecewiseScalable_update_neg_iff [DecidableEq ι] (Φ : ι → E) (i₀ : ι) :
    IsPiecewiseScalable 𝕜 (Function.update Φ i₀ (-Φ i₀)) ↔ IsPiecewiseScalable 𝕜 Φ := by
  simp_rw [isPiecewiseScalable_iff, isPiecewiseScalableWith_update_neg_iff _ Φ i₀]

end PiecewiseScalablePredicates

/-! ### Matrix-Column Reformulation on `EuclideanSpace ℝ (Fin n)` -/

section MatrixColumns

/-- The `n × m` real synthesis matrix whose `i`-th column consists of the coordinates of
`Φ i : EuclideanSpace ℝ (Fin n)`. -/
def colMatrix {n m : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ Φ i j

/-- Definitional equation for `colMatrix`. -/
theorem colMatrix_def {n m : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    colMatrix Φ = Matrix.of fun j i ↦ Φ i j := by rfl

@[simp, grind =]
theorem colMatrix_apply {n m : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (i : Fin m) :
    colMatrix Φ j i = Φ i j := by rfl

private lemma toMatrix_basisFun_mul_colMatrix_apply {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin m) :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L * colMatrix Φ) j i = L (Φ i) j := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hrepr : ∀ v : EuclideanSpace ℝ (Fin n), ⇑(B.repr v) = fun k ↦ v k := fun v ↦ by
    ext k; simp [B]
  have hmv := congrFun (LinearMap.toMatrix_mulVec_repr B B L (Φ i)) j
  rw [hrepr (L (Φ i)), hrepr (Φ i)] at hmv
  simpa only [Matrix.mul_apply, colMatrix_apply, Matrix.mulVec, dotProduct] using hmv

private lemma matrix_columns_apply_eq {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ j i, (M * colMatrix Φ) j i = P (Φ i) j) (a b : Fin m → ℝ) :
    (fun i ↦ WithLp.toLp 2 fun j ↦
      (M * colMatrix Φ * Matrix.diagonal a +
        ((1 : Matrix (Fin n) (Fin n) ℝ) - M) * colMatrix Φ * Matrix.diagonal b) j i) =
      fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i) := by
  ext i j
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, colMatrix_apply, hM j i, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    sub_apply, one_apply_eq_self, PiLp.sub_apply]
  ring

/-- **Matrix-column reformulation of `IsPiecewiseScalableWith`.** On `EuclideanSpace ℝ (Fin n)`,
`Φ : Fin m → EuclideanSpace ℝ (Fin n)` is piecewise scalable with respect to `P` if and only if
`Φ` is a frame, `P` is an orthogonal projection, and there exist diagonal scaling vectors
`a b : Fin m → ℝ` such that the columns of
`P_mat * colMatrix Φ * Matrix.diagonal a + (1 - P_mat) * colMatrix Φ * Matrix.diagonal b` form a
Parseval frame, where `P_mat` is the standard-basis matrix of `P`. -/
theorem isPiecewiseScalableWith_iff_matrix_columns {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsPiecewiseScalableWith ℝ P Φ ↔
      IsFrame ℝ Φ ∧ IsStarProjection P ∧
        let P_mat : Matrix (Fin n) (Fin n) ℝ :=
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        ∃ a b : Fin m → ℝ,
          IsParseval ℝ (fun i ↦ WithLp.toLp 2 fun j ↦
            (P_mat * colMatrix Φ * Matrix.diagonal a +
              ((1 : Matrix (Fin n) (Fin n) ℝ) - P_mat) * colMatrix Φ * Matrix.diagonal b) j i) := by
  rw [isPiecewiseScalableWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun a ↦ exists_congr fun b ↦ ?_
  rw [matrix_columns_apply_eq P Φ _
    (fun j i ↦ toMatrix_basisFun_mul_colMatrix_apply (P : _ →ₗ[ℝ] _) Φ j i) a b]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

end MatrixColumns

/-! ### Two-Vector Frames in Two-Dimensional Real Hilbert Spaces -/

section TwoDimensional

private lemma clm_eq_zero_of_apply_finTwo_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Φ : Fin 2 → E}
    (hspan : Submodule.span ℝ (Set.range Φ) = ⊤) {T : E →L[ℝ] E}
    (h0 : T (Φ 0) = 0) (h1 : T (Φ 1) = 0) : T = 0 := by
  ext x
  rw [zero_apply]
  have hx : x ∈ Submodule.span ℝ (Set.range Φ) := by rw [hspan]; trivial
  refine Submodule.span_induction (p := fun y _ ↦ T y = 0) ?_ (map_zero T)
    (fun y z _ _ hy hz ↦ by rw [map_add, hy, hz, add_zero])
    (fun c y _ hy ↦ by rw [map_smul, hy, smul_zero]) hx
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h0
  · exact h1

private lemma ne_zero_of_span_finTwo_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : finrank ℝ E = 2) {Φ : Fin 2 → E}
    (hspan : Submodule.span ℝ (Set.range Φ) = ⊤) (i : Fin 2) : Φ i ≠ 0 := by
  intro hi
  let j : Fin 2 := if i = 0 then 1 else 0
  have hle : (⊤ : Submodule ℝ E) ≤ ℝ ∙ Φ j := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · rw [hki, hi]; exact Submodule.zero_mem _
    · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
      rw [hkj]; exact Submodule.mem_span_singleton_self (Φ j)
  have hfr : finrank ℝ (⊤ : Submodule ℝ E) ≤ finrank ℝ (ℝ ∙ Φ j) := Submodule.finrank_mono hle
  have hfr_top : finrank ℝ (⊤ : Submodule ℝ E) = 2 := by rw [finrank_top, hdim]
  have hfr_le : finrank ℝ (ℝ ∙ Φ j) ≤ 1 := by
    by_cases hj0 : Φ j = 0
    · rw [hj0, Submodule.span_zero_singleton, finrank_bot]; omega
    · rw [finrank_span_singleton (K := ℝ) hj0]
  omega

/-- Every `2`-vector frame `Φ : Fin 2 → E` in a `2`-dimensional real Hilbert space `E` is
piecewise scalable with respect to every non-trivial orthogonal projection `P` (`P ≠ 0`,
`P ≠ 1`). -/
theorem isPiecewiseScalableWith_of_finTwo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hdim : finrank ℝ E = 2) {Φ : Fin 2 → E}
    (hΦ : IsFrame ℝ Φ) {P : E →L[ℝ] E} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    IsPiecewiseScalableWith ℝ P Φ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span ℝ (Set.range Φ) = ⊤ := isFrame_iff_span_range_eq_top.mp hΦ
  have hΦ0 : Φ 0 ≠ 0 := ne_zero_of_span_finTwo_eq_top hdim hspan 0
  have hΦ1 : Φ 1 ≠ 0 := ne_zero_of_span_finTwo_eq_top hdim hspan 1
  have hQ0 : (1 : E →L[ℝ] E) - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hex : ∃ i j : Fin 2, i ≠ j ∧ P (Φ i) ≠ 0 ∧ (1 - P) (Φ j) ≠ 0 := by
    by_contra! hall
    have h01 := hall 0 1 (by decide)
    have h10 := hall 1 0 (by decide)
    by_cases hPΦ0 : P (Φ 0) = 0
    · by_cases hPΦ1 : P (Φ 1) = 0
      · exact hP0 (clm_eq_zero_of_apply_finTwo_eq_zero hspan hPΦ0 hPΦ1)
      · have hQΦ0 : (1 - P) (Φ 0) = 0 := h10 hPΦ1
        apply hΦ0
        have hsum : P (Φ 0) + (1 - P) (Φ 0) = Φ 0 := by simp
        rw [hPΦ0, hQΦ0, add_zero] at hsum; exact hsum.symm
    · have hQΦ1 : (1 - P) (Φ 1) = 0 := h01 hPΦ0
      by_cases hPΦ1 : P (Φ 1) = 0
      · apply hΦ1
        have hsum : P (Φ 1) + (1 - P) (Φ 1) = Φ 1 := by simp
        rw [hPΦ1, hQΦ1, add_zero] at hsum; exact hsum.symm
      · have hQΦ0 : (1 - P) (Φ 0) = 0 := h10 hPΦ1
        exact hQ0 (clm_eq_zero_of_apply_finTwo_eq_zero hspan hQΦ0 hQΦ1)
  obtain ⟨i, j, hij, hPi, hQj⟩ := hex
  let a : Fin 2 → ℝ := fun k ↦ if k = i then ‖P (Φ i)‖⁻¹ else 0
  let b : Fin 2 → ℝ := fun k ↦ if k = j then ‖(1 - P) (Φ j)‖⁻¹ else 0
  rw [isPiecewiseScalableWith_iff]
  refine ⟨hΦ, hP, a, b, ?_⟩
  let Ψ : Fin 2 → E := fun k ↦ (a k : ℝ) • P (Φ k) + (b k : ℝ) • (1 - P) (Φ k)
  let u : E := ‖P (Φ i)‖⁻¹ • P (Φ i)
  let v : E := ‖(1 - P) (Φ j)‖⁻¹ • (1 - P) (Φ j)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hPi)]
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQj)]
  have huv_inner : ⟪u, v⟫_ℝ = 0 := by
    dsimp only [u, v]
    rw [inner_smul_left, inner_smul_right, inner_proj_one_sub_eq_zero (𝕜 := ℝ) hP (Φ i) (Φ j)]
    simp
  have hvu_inner : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv_inner]
  have hΨi : Ψ i = u := by simp [Ψ, a, b, u, hij]
  have hΨj : Ψ j = v := by simp [Ψ, a, b, v, hij.symm]
  have hk_cases : ∀ k : Fin 2, k = i ∨ k = j := fun k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hΨ_orth : Orthonormal ℝ Ψ := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    rcases hk_cases k₁ with rfl | rfl <;> rcases hk_cases k₂ with rfl | rfl
    · simp [hΨi, hu]
    · simp [hij, hΨi, hΨj, huv_inner]
    · simp [hij.symm, hΨi, hΨj, hvu_inner]
    · simp [hΨj, hv]
  have hcard : Fintype.card (Fin 2) = finrank ℝ E := by simp [hdim]
  let bas : Module.Basis (Fin 2) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hΨ_orth.linearIndependent hcard
  let b_orth : OrthonormalBasis (Fin 2) ℝ E := bas.toOrthonormalBasis (by
    convert hΨ_orth using 1
    ext k; simp [bas, coe_basisOfLinearIndependentOfCardEqFinrank])
  have hcoe : ⇑b_orth = Ψ := by
    ext k; simp [b_orth, bas, coe_basisOfLinearIndependentOfCardEqFinrank]
  change IsParseval ℝ Ψ
  rw [← hcoe]
  exact isParseval_orthonormalBasis b_orth

/-- Every `2`-vector frame `Φ : Fin 2 → E` in a `2`-dimensional real Hilbert space `E` is
piecewise scalable. -/
theorem isPiecewiseScalable_of_finTwo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hdim : finrank ℝ E = 2) {Φ : Fin 2 → E}
    (hΦ : IsFrame ℝ Φ) : IsPiecewiseScalable ℝ Φ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let e : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let W : Submodule ℝ E := ℝ ∙ e 0
  let P : E →L[ℝ] E := W.starProjection
  have hP0 : P ≠ 0 := by
    intro h0
    have hPe0 : P (e 0) = e 0 :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self (e 0))
    rw [h0, zero_apply] at hPe0
    exact (e.orthonormal.ne_zero 0) hPe0.symm
  have hP1 : P ≠ 1 := by
    intro h1
    have horth : e 1 ∈ Wᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (e.orthonormal.2 (by decide))
    have hPe1 : P (e 1) = 0 := (Submodule.starProjection_apply_eq_zero_iff W).mpr horth
    rw [h1, one_apply_eq_self] at hPe1
    exact (e.orthonormal.ne_zero 1) hPe1
  exact (isPiecewiseScalableWith_of_finTwo hdim hΦ
    isStarProjection_starProjection hP0 hP1).isPiecewiseScalable

end TwoDimensional

/-! ### Canonical Coordinate Projections and Standard Piecewise Scalability -/

section CanonicalProjections

/-- The canonical coordinate projection `Π_J` on `EuclideanSpace 𝕜 (Fin n)` onto the coordinates
in `J : Finset (Fin n)`, keeping `x j` for `j ∈ J` and setting `x j` to `0` for `j ∉ J`. -/
def canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n)) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ if j ∈ J then x j else 0
      map_add' := fun x y ↦ by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    1
    fun x ↦ by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 fun j : Fin n ↦ if j ∈ J then x j else 0 :
          EuclideanSpace 𝕜 (Fin n))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only
        split_ifs
        · exact le_rfl
        · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional vector formula for `canonicalProj`. -/
theorem canonicalProj_def (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n))
    (x : EuclideanSpace 𝕜 (Fin n)) :
    canonicalProj 𝕜 J x = WithLp.toLp 2 fun j ↦ if j ∈ J then x j else 0 := by rfl

@[simp, grind =]
theorem canonicalProj_apply (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n))
    (x : EuclideanSpace 𝕜 (Fin n)) (j : Fin n) :
    canonicalProj 𝕜 J x j = if j ∈ J then x j else 0 := by rfl

/-- The complementary projection `1 - canonicalProj 𝕜 J` equals `canonicalProj 𝕜 Jᶜ`. -/
theorem one_sub_canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n)) :
    (1 : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) - canonicalProj 𝕜 J =
      canonicalProj 𝕜 Jᶜ := by
  ext x j
  simp only [sub_apply, one_apply_eq_self, PiLp.sub_apply, canonicalProj_apply, Finset.mem_compl]
  split_ifs <;> simp

/-- Coordinatewise evaluation of `1 - canonicalProj 𝕜 J`. -/
theorem one_sub_canonicalProj_apply (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n))
    (x : EuclideanSpace 𝕜 (Fin n)) (j : Fin n) :
    (1 - canonicalProj 𝕜 J) x j = if j ∈ J then 0 else x j := by
  rw [one_sub_canonicalProj, canonicalProj_apply]
  by_cases hj : j ∈ J <;> simp [hj]

/-- Every canonical coordinate projection `canonicalProj 𝕜 J` is an orthogonal projection. -/
theorem isStarProjection_canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n)) :
    IsStarProjection (canonicalProj 𝕜 J) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_⟩
  · ext x j
    simp only [mul_apply_eq_comp, canonicalProj_apply]
    split_ifs <;> rfl
  · simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, canonicalProj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp

/-- The range of `canonicalProj 𝕜 J` is the span of the standard basis vectors indexed by `J`. -/
theorem range_canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n)) :
    LinearMap.range
        (canonicalProj 𝕜 J : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      (EuclideanSpace.basisFun (Fin n) 𝕜).spanIndices (J : Set (Fin n)) := by
  ext y
  rw [LinearMap.mem_range, OrthonormalBasis.mem_spanIndices_iff]
  constructor
  · rintro ⟨x, rfl⟩ j hj
    rw [EuclideanSpace.basisFun_repr]
    simp [Finset.mem_coe.not.mp hj]
  · intro hy
    refine ⟨y, ?_⟩
    ext j
    simp only [ContinuousLinearMap.coe_coe, canonicalProj_apply]
    split_ifs with hj
    · rfl
    · have hj' := hy j (Finset.mem_coe.not.mpr hj)
      rw [EuclideanSpace.basisFun_repr] at hj'
      exact hj'.symm

/-- `canonicalProj 𝕜 J` coincides with `Submodule.starProjection` onto
`(EuclideanSpace.basisFun (Fin n) 𝕜).spanIndices (J : Set (Fin n))`. -/
theorem canonicalProj_eq_starProjection_spanIndices (𝕜 : Type*) {n : ℕ} [RCLike 𝕜]
    (J : Finset (Fin n)) :
    canonicalProj 𝕜 J =
      ((EuclideanSpace.basisFun (Fin n) 𝕜).spanIndices (J : Set (Fin n))).starProjection := by
  ext x j
  have hmem : canonicalProj 𝕜 J x ∈
      (EuclideanSpace.basisFun (Fin n) 𝕜).spanIndices (J : Set (Fin n)) := by
    rw [← range_canonicalProj]; exact ⟨x, rfl⟩
  have heq : ((EuclideanSpace.basisFun (Fin n) 𝕜).spanIndices (J : Set (Fin n))).starProjection x =
      canonicalProj 𝕜 J x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [PiLp.sub_apply, canonicalProj_apply]
    by_cases hk : k ∈ J
    · simp [hk]
    · have hu_k := (OrthonormalBasis.mem_spanIndices_iff _).mp hu k (Finset.mem_coe.not.mpr hk)
      rw [EuclideanSpace.basisFun_repr] at hu_k
      simp [hk, hu_k]
  rw [heq]

/-- The range of `1 - canonicalProj 𝕜 J` is the span of the standard basis vectors outside `J`. -/
theorem range_one_sub_canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n)) :
    LinearMap.range
        ((1 - canonicalProj 𝕜 J : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) :
          EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      (EuclideanSpace.basisFun (Fin n) 𝕜).spanIndices ((J : Set (Fin n))ᶜ) := by
  rw [one_sub_canonicalProj, range_canonicalProj, Finset.coe_compl]

/-- The range of `canonicalProj 𝕜 J` has `𝕜`-dimension `J.card`. -/
theorem finrank_range_canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (J : Finset (Fin n)) :
    finrank 𝕜 (LinearMap.range
      (canonicalProj 𝕜 J : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n))) = J.card := by
  rw [range_canonicalProj, OrthonormalBasis.finrank_spanIndices]

/-- The range of `1 - canonicalProj 𝕜 J` has `𝕜`-dimension `n - J.card`. -/
theorem finrank_range_one_sub_canonicalProj (𝕜 : Type*) {n : ℕ} [RCLike 𝕜]
    (J : Finset (Fin n)) :
    finrank 𝕜 (LinearMap.range
      ((1 - canonicalProj 𝕜 J : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) :
        EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n))) = n - J.card := by
  rw [one_sub_canonicalProj, finrank_range_canonicalProj, Finset.card_compl, Fintype.card_fin]

/-- The canonical prefix projection `Π_{[k]}` on `EuclideanSpace 𝕜 (Fin n)` keeping the first
`k` coordinates (`j.val < k`) and zeroing the remaining coordinates (`k ≤ j.val`). -/
def canonicalProjPrefix (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (k : ℕ) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  canonicalProj 𝕜 (Finset.univ.filter fun j : Fin n ↦ j.val < k)

/-- Definitional equation for `canonicalProjPrefix`. -/
theorem canonicalProjPrefix_def (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (k : ℕ) :
    canonicalProjPrefix 𝕜 (n := n) k =
      canonicalProj 𝕜 (Finset.univ.filter fun j : Fin n ↦ j.val < k) := by rfl

@[simp, grind =]
theorem canonicalProjPrefix_apply (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (k : ℕ)
    (x : EuclideanSpace 𝕜 (Fin n)) (j : Fin n) :
    canonicalProjPrefix 𝕜 k x j = if j.val < k then x j else 0 := by
  simp [canonicalProjPrefix_def]

/-- Below the cutoff `k`, `canonicalProjPrefix 𝕜 k` preserves `x j`. -/
theorem canonicalProjPrefix_apply_of_lt {𝕜 : Type*} {n k : ℕ} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin n)) {j : Fin n} (hj : j.val < k) :
    canonicalProjPrefix 𝕜 k x j = x j := by
  simp [hj]

/-- At or above the cutoff `k`, `canonicalProjPrefix 𝕜 k` vanishes at `j`. -/
theorem canonicalProjPrefix_apply_of_le {𝕜 : Type*} {n k : ℕ} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin n)) {j : Fin n} (hj : k ≤ j.val) :
    canonicalProjPrefix 𝕜 k x j = 0 := by
  simp [not_lt.mpr hj]

/-- Every canonical prefix projection `canonicalProjPrefix 𝕜 k` is an orthogonal projection. -/
theorem isStarProjection_canonicalProjPrefix (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (k : ℕ) :
    IsStarProjection (canonicalProjPrefix 𝕜 (n := n) k) :=
  isStarProjection_canonicalProj 𝕜 _

/-- The range of `canonicalProjPrefix 𝕜 k` on `EuclideanSpace 𝕜 (Fin n)` has `𝕜`-dimension
`min k n`. -/
theorem finrank_range_canonicalProjPrefix (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (k : ℕ) :
    finrank 𝕜 (LinearMap.range
      (canonicalProjPrefix 𝕜 (n := n) k :
        EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n))) = min k n := by
  rw [canonicalProjPrefix_def, finrank_range_canonicalProj, Fin.card_filter_val_lt, Nat.min_comm]

/-- The range of `1 - canonicalProjPrefix 𝕜 k` on `EuclideanSpace 𝕜 (Fin n)` has `𝕜`-dimension
`n - min k n`. -/
theorem finrank_range_one_sub_canonicalProjPrefix (𝕜 : Type*) {n : ℕ} [RCLike 𝕜] (k : ℕ) :
    finrank 𝕜 (LinearMap.range
      ((1 - canonicalProjPrefix 𝕜 k : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) :
        EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n))) = n - min k n := by
  rw [canonicalProjPrefix_def, finrank_range_one_sub_canonicalProj, Fin.card_filter_val_lt,
    Nat.min_comm]

end CanonicalProjections

end Papers.arxiv_2203_12678
