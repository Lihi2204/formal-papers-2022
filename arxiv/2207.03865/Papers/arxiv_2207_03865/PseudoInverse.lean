module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Claeys, "A new perspective on the
   fictitious space lemma", arXiv:2207.03865, https://arxiv.org/abs/2207.03865. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

/-!
# Moore–Penrose Pseudoinverse for Surjective Bounded Operators

Formalization of Section 1 of Xavier Claeys, *"A new perspective on the fictitious space lemma"*
(`arXiv:2207.03865`), establishing the construction, minimum-norm variational characterization,
injectivity, restriction equivalence onto `R.kerᗮ`, orthogonal projection property, and
self-adjointness of `R† ∘L R` for any surjective bounded linear operator `R : V →L[𝕜] H` between
complete Hilbert spaces.

## Main declarations

* `Papers.arxiv_2207_03865.pseudoInverse`: the Moore–Penrose pseudoinverse `R† : H →L[𝕜] V` of a
  surjective operator `R : V →L[𝕜] H`, with `pseudoInverse_def`, `comp_pseudoInverse_eq_one`, and
  `apply_pseudoInverse`.
* Variational characterization (`\eqref{DefPseudoInverse}`):
  `Papers.arxiv_2207_03865.pseudoInverse_min_norm`,
  `Papers.arxiv_2207_03865.sInf_norm_eq_norm_pseudoInverse`,
  `Papers.arxiv_2207_03865.eq_pseudoInverse_of_apply_eq_of_norm_le`,
  `Papers.arxiv_2207_03865.existsUnique_minNorm_preimage`.
* Restriction to `V_R := R.kerᗮ` and injectivity:
  `Papers.arxiv_2207_03865.pseudoInverse_injective`,
  `Papers.arxiv_2207_03865.restrictionEquiv`,
  `Papers.arxiv_2207_03865.pythagoras_of_mem_ker_orthogonal`,
  `Papers.arxiv_2207_03865.pseudoInverse_eq_restrictionEquiv_symm`.
* Projection and self-adjointness (`\eqref{SelfAdjointness}`):
  `Papers.arxiv_2207_03865.pseudoInverse_comp_idem`,
  `Papers.arxiv_2207_03865.ker_pseudoInverse_comp`,
  `Papers.arxiv_2207_03865.range_pseudoInverse_comp`,
  `Papers.arxiv_2207_03865.pseudoInverse_comp_eq_starProjection`,
  `Papers.arxiv_2207_03865.isSelfAdjoint_pseudoInverse_comp`,
  `Papers.arxiv_2207_03865.inner_pseudoInverse_comp`.
* Witness: `Papers.arxiv_2207_03865.witness_pseudoInverse_finTwo`.

## Source correspondence

* Section 1 (`\eqref{DefPseudoInverse}`, `V_R := ker(R)ᗮ`, `\eqref{SelfAdjointness}`).

## Formalization Notes

None for Section 1.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2207_03865

section SectionOne

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Moore–Penrose pseudoinverse `R† : H →L[𝕜] V` of a surjective bounded linear operator
`R : V →L[𝕜] H` between complete Hilbert spaces. -/
def pseudoInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R) : H →L[𝕜] V :=
  R.moorePenrose (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ)

/-- Identification of `pseudoInverse R hsurj` with `ContinuousLinearMap.moorePenrose`. -/
theorem pseudoInverse_def (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (hR : IsClosed (R.range : Set H)) :
    pseudoInverse R hsurj = R.moorePenrose hR := rfl

/-- `pseudoInverse R hsurj` is a right inverse of `R`: `R ∘L R† = 1`. -/
@[simp]
theorem comp_pseudoInverse_eq_one (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    R ∘L pseudoInverse R hsurj = 1 := by
  ext y
  exact R.apply_moorePenrose_of_mem_range (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ)
    (LinearMap.range_eq_top.mpr hsurj ▸ Submodule.mem_top)

/-- Pointwise right-inverse identity `R (R† y) = y`. -/
@[simp]
theorem apply_pseudoInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (y : H) :
    R (pseudoInverse R hsurj y) = y :=
  DFunLike.congr_fun (comp_pseudoInverse_eq_one R hsurj) y

/-- `pseudoInverse R hsurj` minimizes the norm over the fiber `R ⁻¹' {y}`:
if `R x = y`, then `‖R† y‖ ≤ ‖x‖`. -/
theorem pseudoInverse_min_norm (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {x : V} {y : H} (hx : R x = y) :
    ‖pseudoInverse R hsurj y‖ ≤ ‖x‖ := by
  refine R.norm_moorePenrose_le_of_isLeastSquares
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) fun z ↦ ?_
  rw [hx, sub_self, norm_zero]
  exact norm_nonneg _

/-- Variational norm characterization of the pseudoinverse:
`‖R† y‖ = inf {‖x‖ | R x = y}`. -/
theorem sInf_norm_eq_norm_pseudoInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (y : H) :
    sInf ((fun x : V ↦ ‖x‖) '' (R ⁻¹' {y})) = ‖pseudoInverse R hsurj y‖ := by
  have hmem : pseudoInverse R hsurj y ∈ R ⁻¹' {y} := apply_pseudoInverse R hsurj y
  refine le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x⟩ ⟨_, hmem, rfl⟩) ?_
  refine le_csInf ⟨_, _, hmem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact pseudoInverse_min_norm R hsurj hx

/-- Uniqueness of the minimum-norm preimage: if `R x = y` and `‖x‖ ≤ ‖x'‖` for every `x'` with
`R x' = y`, then `x = R† y`. -/
theorem eq_pseudoInverse_of_apply_eq_of_norm_le (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {x : V} {y : H} (hx : R x = y) (hmin : ∀ x' : V, R x' = y → ‖x‖ ≤ ‖x'‖) :
    x = pseudoInverse R hsurj y := by
  refine R.eq_moorePenrose_of_isLeastSquares_of_norm_le
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ)
    (fun z ↦ ?_) (hmin _ (apply_pseudoInverse R hsurj y))
  rw [hx, sub_self, norm_zero]
  exact norm_nonneg _

/-- Existence and uniqueness of the minimum-norm solution to `R x = y`. -/
theorem existsUnique_minNorm_preimage (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (y : H) :
    ∃! x : V, R x = y ∧ ∀ x' : V, R x' = y → ‖x‖ ≤ ‖x'‖ :=
  ⟨pseudoInverse R hsurj y,
    ⟨apply_pseudoInverse R hsurj y, fun _ hx' ↦ pseudoInverse_min_norm R hsurj hx'⟩,
    fun _ ⟨hx, hmin⟩ ↦ eq_pseudoInverse_of_apply_eq_of_norm_le R hsurj hx hmin⟩

/-- Because `R ∘L R† = 1`, the pseudoinverse `R†` is injective. -/
theorem pseudoInverse_injective (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    Function.Injective (pseudoInverse R hsurj) := by
  intro y₁ y₂ h
  have h1 := apply_pseudoInverse R hsurj y₁
  have h2 := apply_pseudoInverse R hsurj y₂
  rw [← h1, ← h2, h]

/-- The restriction of a surjective bounded operator `R : V →L[𝕜] H` to `V_R := R.kerᗮ` is a
continuous linear equivalence `R.kerᗮ ≃L[𝕜] H`. -/
def restrictionEquiv (R : V →L[𝕜] H) (hsurj : Function.Surjective R) : R.kerᗮ ≃L[𝕜] H :=
  let topEquiv : R.range ≃L[𝕜] H :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, LinearMap.range_eq_top.mpr hsurj ▸ Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  (R.orthogonalKerEquivRange (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ)).trans topEquiv

/-- Evaluation of `restrictionEquiv R hsurj` acts by `R`. -/
@[simp]
theorem restrictionEquiv_apply (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (x : R.kerᗮ) :
    restrictionEquiv R hsurj x = R (x : V) :=
  (R.orthogonalKerEquivRange_apply (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) x)

/-- Applying `R` to the inverse of `restrictionEquiv R hsurj` recovers the input. -/
@[simp]
theorem apply_restrictionEquiv_symm (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (y : H) :
    R ((restrictionEquiv R hsurj).symm y : V) = y := by
  calc R ((restrictionEquiv R hsurj).symm y : V)
      = restrictionEquiv R hsurj ((restrictionEquiv R hsurj).symm y) :=
          (restrictionEquiv_apply R hsurj _).symm
    _ = y := (restrictionEquiv R hsurj).apply_symm_apply y

omit [CompleteSpace V] [CompleteSpace H] in
/-- Pythagorean inequality on fibers: if `x ∈ R.kerᗮ` satisfies `R x = y` and `R x' = y`, then
`x - x' ∈ R.ker`, `⟪x, x - x'⟫ = 0`, and `‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖x - x'‖ ^ 2 = ‖x'‖ ^ 2`. -/
theorem pythagoras_of_mem_ker_orthogonal (R : V →L[𝕜] H) {x x' : V} {y : H}
    (hx_orth : x ∈ R.kerᗮ) (hx : R x = y) (hx' : R x' = y) :
    x - x' ∈ R.ker ∧ ⟪x, x - x'⟫_𝕜 = 0 ∧
      ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖x - x'‖ ^ 2 ∧ ‖x‖ ^ 2 + ‖x - x'‖ ^ 2 = ‖x'‖ ^ 2 := by
  have hker : x - x' ∈ R.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hx, hx', sub_self]
  have horth : ⟪x, x - x'⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' R.ker x).mp hx_orth (x - x') hker
  have hneg : ⟪x, x' - x⟫_𝕜 = 0 := by
    rw [show x' - x = -(x - x') from (neg_sub x x').symm, inner_neg_right, horth, neg_zero]
  have hpyth : ‖x + (x' - x)‖ ^ 2 = ‖x‖ ^ 2 + ‖x' - x‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (x' - x) hneg
  rw [add_sub_cancel, norm_sub_rev] at hpyth
  refine ⟨hker, horth, le_add_of_nonneg_right (sq_nonneg _), hpyth.symm⟩

/-- The Moore–Penrose pseudoinverse agrees with the inverse of the restriction `R|_{V_R}`:
`R† y = (R|_{V_R})⁻¹ y`. -/
theorem pseudoInverse_eq_restrictionEquiv_symm (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (y : H) :
    pseudoInverse R hsurj y = ((restrictionEquiv R hsurj).symm y : V) := by
  refine (eq_pseudoInverse_of_apply_eq_of_norm_le R hsurj
    (apply_restrictionEquiv_symm R hsurj y) fun x' hx' ↦ ?_).symm
  have hpyth := pythagoras_of_mem_ker_orthogonal R
    ((restrictionEquiv R hsurj).symm y).property (apply_restrictionEquiv_symm R hsurj y) hx'
  have hsq : ‖((restrictionEquiv R hsurj).symm y : V)‖ ^ 2 ≤ ‖x'‖ ^ 2 :=
    hpyth.2.2.1.trans hpyth.2.2.2.le
  nlinarith [norm_nonneg ((restrictionEquiv R hsurj).symm y : V), norm_nonneg x']

/-- `R† ∘L R` is an idempotent projector: `(R† ∘L R) ∘L (R† ∘L R) = R† ∘L R`. -/
@[simp]
theorem pseudoInverse_comp_idem (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    (pseudoInverse R hsurj ∘L R) ∘L (pseudoInverse R hsurj ∘L R) =
      pseudoInverse R hsurj ∘L R := by
  calc (pseudoInverse R hsurj ∘L R) ∘L (pseudoInverse R hsurj ∘L R)
      = pseudoInverse R hsurj ∘L (R ∘L pseudoInverse R hsurj) ∘L R := by
          simp only [comp_assoc]
    _ = pseudoInverse R hsurj ∘L R := by
          rw [comp_pseudoInverse_eq_one R hsurj, one_def, id_comp]

/-- The kernel of `R† ∘L R` coincides with `R.ker`. -/
theorem ker_pseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    (pseudoInverse R hsurj ∘L R).ker = R.ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, comp_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  simpa only [apply_pseudoInverse, map_zero] using congrArg R hx

/-- The range of `R† ∘L R` coincides with `V_R := R.kerᗮ`. -/
theorem range_pseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    (pseudoInverse R hsurj ∘L R).range = R.kerᗮ := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact R.moorePenrose_apply_mem_ker_orthogonal
      (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) (R x)
  · refine ⟨x, ?_⟩
    rw [coe_coe, comp_apply, pseudoInverse_eq_restrictionEquiv_symm R hsurj]
    have hsub : (restrictionEquiv R hsurj).symm (R x) = ⟨x, hx⟩ := by
      apply (restrictionEquiv R hsurj).injective
      simp
    exact congrArg Subtype.val hsub

/-- `R† ∘L R` is the orthogonal projection onto `V_R := R.kerᗮ`. -/
theorem pseudoInverse_comp_eq_starProjection (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    pseudoInverse R hsurj ∘L R = R.kerᗮ.starProjection :=
  R.moorePenrose_comp_eq_starProjection_ker_orthogonal
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ)

/-- `R† ∘L R` is self-adjoint on `V`. -/
theorem isSelfAdjoint_pseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R) :
    IsSelfAdjoint (pseudoInverse R hsurj ∘L R) := by
  rw [pseudoInverse_comp_eq_starProjection R hsurj]
  exact isSelfAdjoint_starProjection R.kerᗮ

/-- Self-adjointness of `R† ∘L R` in inner-product form:
`⟪(R† ∘L R) x, y⟫ = ⟪x, (R† ∘L R) y⟫` for all `x, y : V`. -/
theorem inner_pseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (x y : V) :
    ⟪pseudoInverse R hsurj (R x), y⟫_𝕜 = ⟪x, pseudoInverse R hsurj (R y)⟫_𝕜 := by
  have hadj : (pseudoInverse R hsurj ∘L R).adjoint = pseudoInverse R hsurj ∘L R :=
    (isSelfAdjoint_pseudoInverse_comp R hsurj).adjoint_eq
  calc ⟪pseudoInverse R hsurj (R x), y⟫_𝕜
      = ⟪(pseudoInverse R hsurj ∘L R) x, y⟫_𝕜 := rfl
    _ = ⟪x, (pseudoInverse R hsurj ∘L R).adjoint y⟫_𝕜 := (adjoint_inner_right _ _ _).symm
    _ = ⟪x, pseudoInverse R hsurj (R y)⟫_𝕜 := by rw [hadj, comp_apply]

end SectionOne

section Witness

private noncomputable def finTwoSum : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring }

/-- Concrete intended-domain witness for Section 1: for `R(x₀, x₁) = x₀ + x₁` on `ℝ²`, `R` is
surjective, `R†(y) = (y / 2, y / 2)`, `R (R† y) = y`, `‖R† 1‖ = √(1 / 2)`, and `R† ∘L R` is
self-adjoint and idempotent. -/
theorem witness_pseudoInverse_finTwo :
    ∃ (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hsurj : Function.Surjective R),
      pseudoInverse R hsurj 1 = WithLp.toLp 2 ![1 / 2, 1 / 2] ∧
      R (pseudoInverse R hsurj 1) = 1 ∧
      ‖pseudoInverse R hsurj 1‖ = Real.sqrt (1 / 2) ∧
      IsSelfAdjoint (pseudoInverse R hsurj ∘L R) := by
  let R := finTwoSum
  have hsurj : Function.Surjective R := fun y ↦ ⟨WithLp.toLp 2 ![y, 0], by
    change (WithLp.toLp 2 ![y, 0]) 0 + (WithLp.toLp 2 ![y, 0]) 1 = y
    simp⟩
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hval : pseudoInverse R hsurj 1 = u₀ := by
    refine (eq_pseudoInverse_of_apply_eq_of_norm_le R hsurj ?_ fun x' hx' ↦ ?_).symm
    · change (1 / 2 : ℝ) + 1 / 2 = 1
      norm_num
    · have hsum : x' 0 + x' 1 = 1 := hx'
      have hsq : ‖u₀‖ ^ 2 ≤ ‖x'‖ ^ 2 := by
        simp only [u₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (x' 0 - x' 1)]
      nlinarith [norm_nonneg u₀, norm_nonneg x']
  have hnorm : ‖pseudoInverse R hsurj 1‖ = Real.sqrt (1 / 2) := by
    rw [hval, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u₀, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨R, hsurj, hval, apply_pseudoInverse R hsurj 1, hnorm,
    isSelfAdjoint_pseudoInverse_comp R hsurj⟩

end Witness

end Papers.arxiv_2207_03865
