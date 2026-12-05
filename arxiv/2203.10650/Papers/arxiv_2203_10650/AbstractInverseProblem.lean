module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10650.Basic
public import Papers.arxiv_2203_10650.SpectralDefs

/-!
# The Abstract Inverse Problem for Self-Adjoint Hankel Operators

Solution of the abstract operator-theoretic inverse problem for self-adjoint Hankel operators on
$\ell^2(\mathbb{N}, \mathbb{C})$ from an asymptotically stable Douglas contraction $\Sigma^*$,
following Section 2 of Zhehui Liang and Sergei Treil, *A dynamical system approach to the inverse
spectral problem for Hankel operators: a model case* (`arXiv:2203.10650v1`), proved under standard
Lean axioms.

## Main declarations

* `norm_le_one_of_sq_sub_sq_eq_rankOne`, `hasSum_norm_inner_douglasSigmaAdj_pow_sq`,
  `tsum_norm_inner_douglasSigmaAdj_pow_sq`, `hankelObsIsometry`, `isCyclicVector_douglasSigma`,
  `constructedHankel`, `isHankel_constructedHankel`, `isSelfAdjoint_constructedHankel`,
  `ker_constructedHankel`, `orthogonal_ker_constructedHankel`.
* `IsHankelCoreUnitary`, `constructedHankelUnitary`, `isHankelCoreUnitary_constructedHankel`,
  `unitaryPhaseScale`, `exists_phase_hankelCoreUnitary`,
  `eq_constructedHankel_of_isHankelCoreUnitary`, `ker_constructedHankel_eq_bot_iff`,
  `ker_eq_bot_iff_of_isHankelCoreUnitary`, `existsUnique_hankel_of_isAsymptoticallyStable`,
  `hankelCoreUnitary_unique_up_to_phase`, `hankelCoreUnitary_unique_of_proj_eq`,
  `hankelCoreUnitary_unique_of_eval_zero_eq`.

## Source correspondence

* Section 2.1, Equations , , ,
  : `IsHankelCoreUnitary`, `IsHankelCoreUnitary.eq_subtypeL_conj`,
  `IsHankelCoreUnitary.comp_forwardShift_eq_subtypeL_conj`, `IsHankelCoreUnitary.isSelfAdjoint`.
* Section 2.1, Proposition  and Equations ,
  , : `hankelObsIsometry`, `constructedHankel`,
  `constructedHankelUnitary`, `exists_phase_hankelCoreUnitary`, `ker_constructedHankel_eq_bot_iff`,
  `ker_eq_bot_iff_of_isHankelCoreUnitary`, `existsUnique_hankel_of_isAsymptoticallyStable`.
* Section 2.1, Remark : `unitaryPhaseScale`,
  `IsHankelCoreUnitary.of_forall_eq_smul`, `hankelCoreUnitary_unique_up_to_phase`,
  `hankelCoreUnitary_unique_of_proj_eq`, `hankelCoreUnitary_unique_of_eval_zero_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open ContinuousLinearMap Filter
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Topology lp

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "kerOrth " Γ:arg => (LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²))ᗮ

section OperatorHelpers
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

private lemma adjoint_pow_clm [CompleteSpace E₁] (A : E₁ →L[ℂ] E₁) (k : ℕ) :
    (A ^ k)† = (A†) ^ k := by
  induction k with
  | zero => exact adjoint_one
  | succ k ih => rw [pow_succ, pow_succ', mul_def, mul_def, adjoint_comp, ih]
private lemma adjoint_coe_linearIsometryEquiv [CompleteSpace E₁] [CompleteSpace E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) : (U : E₁ →L[ℂ] E₂)† = (U.symm : E₂ →L[ℂ] E₁) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ; rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]
private lemma adjoint_comp_toContinuousLinearMap [CompleteSpace E₁] [CompleteSpace E₂]
    (W : E₁ →ₗᵢ[ℂ] E₂) : W.toContinuousLinearMap† ∘L W.toContinuousLinearMap = 1 := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, one_apply_eq_self, adjoint_inner_left]; exact W.inner_map_map x y
private lemma starProjection_orthogonal_ker_mem_ker [CompleteSpace E₁] (T : E₁ →L[ℂ] E₁) (x : E₁) :
    (LinearMap.ker (T : E₁ →ₗ[ℂ] E₁))ᗮᗮ.starProjection x ∈ LinearMap.ker (T : E₁ →ₗ[ℂ] E₁) := by
  let N := LinearMap.ker (T : E₁ →ₗ[ℂ] E₁)
  let : CompleteSpace N := T.isClosed_ker.completeSpace_coe
  exact (SetLike.ext_iff.mp N.orthogonal_orthogonal _).mp (Nᗮᗮ.orthogonalProjectionOnto x).2
private lemma eq_subtypeL_comp_restrict [CompleteSpace E₁] {T : E₁ →L[ℂ] E₁} {K : Submodule ℂ E₁}
    [CompleteSpace K] (hinv : ∀ x ∈ K, T x ∈ K) (hker : ∀ x : E₁, T (Kᗮ.starProjection x) = 0) :
    T = K.subtypeL ∘L T.restrict hinv ∘L K.subtypeL† := ContinuousLinearMap.ext fun x ↦ by
  have hsum := (Submodule.starProjection_add_starProjection_orthogonal (K := K) x).symm
  have hproj : K.starProjection x = ((K.subtypeL†) x : E₁) := by rw [K.adjoint_subtypeL]; rfl
  calc T x = T (K.starProjection x) + T (Kᗮ.starProjection x) := by rw [← map_add, ← hsum]
    _ = (K.subtypeL ∘L T.restrict hinv ∘L K.subtypeL†) x := by rw [hker x, add_zero, hproj]; rfl
private lemma exists_norm_eq_one_smul_of_rankOne_eq {u v : E₁}
    (h : InnerProductSpace.rankOne ℂ u u = InnerProductSpace.rankOne ℂ v v) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ u = α • v := by
  by_cases hv : v = 0
  · subst hv; have hu0 : ⟪u, u⟫_ℂ • u = 0 := by
      simpa [InnerProductSpace.rankOne_apply] using DFunLike.congr_fun h u
    exact ⟨1, norm_one, by simp [(smul_eq_zero.mp hu0).elim inner_self_eq_zero.mp id]⟩
  · have hvv := DFunLike.congr_fun h v
    simp only [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K] at hvv
    have hre := congrArg RCLike.re (congrArg (fun T : E₁ →L[ℂ] E₁ ↦ ⟪T v, v⟫_ℂ) h)
    have hquad (w : E₁) : RCLike.re ⟪InnerProductSpace.rankOne ℂ w w v, v⟫_ℂ = ‖⟪w, v⟫_ℂ‖ ^ 2 := by
      rw [InnerProductSpace.rankOne_apply, inner_smul_left, mul_comm, RCLike.mul_conj,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hquad u, hquad v, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg v)] at hre
    have huv_norm : ‖⟪u, v⟫_ℂ‖ = ‖v‖ ^ 2 := (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hre
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    have huv_ne : ⟪u, v⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (huv_norm.symm ▸ hv_sq_pos.ne')
    have hu_eq : u = (⟪u, v⟫_ℂ)⁻¹ • ((RCLike.ofReal ‖v‖ : ℂ) ^ 2 • v) := by
      simpa [inv_smul_smul₀ huv_ne] using congrArg ((⟪u, v⟫_ℂ)⁻¹ • ·) hvv
    refine ⟨(RCLike.ofReal ‖v‖ : ℂ) ^ 2 / ⟪u, v⟫_ℂ, ?_, by rw [div_eq_inv_mul, mul_smul, ← hu_eq]⟩
    rw [norm_div, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), huv_norm,
      div_self hv_sq_pos.ne']
end OperatorHelpers

/-! ### Core unitary equivalence predicate and phase scaling -/

section CoreUnitaryAndPhase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A unitary equivalence `V : H ≃ₗᵢ[ℂ] (ker Γ)ᗮ` realizes `(R, R₁)` as the core pair of `Γ`. -/
def IsHankelCoreUnitary (Γ : ℓ² →L[ℂ] ℓ²) (R R₁ : H →L[ℂ] H) (V : H ≃ₗᵢ[ℂ] kerOrth Γ) : Prop :=
  ∃ (hinv : ∀ x ∈ kerOrth Γ, Γ x ∈ kerOrth Γ)
    (hinv₁ : ∀ x ∈ kerOrth Γ, (Γ ∘L forwardShift) x ∈ kerOrth Γ),
    Γ.restrict hinv = (V : H →L[ℂ] _) ∘L R ∘L (V.symm : _ →L[ℂ] H) ∧
    (Γ ∘L forwardShift).restrict hinv₁ = (V : H →L[ℂ] _) ∘L R₁ ∘L (V.symm : _ →L[ℂ] H)
theorem isHankelCoreUnitary_def (Γ : ℓ² →L[ℂ] ℓ²) (R R₁ : H →L[ℂ] H) (V : H ≃ₗᵢ[ℂ] kerOrth Γ) :
    IsHankelCoreUnitary Γ R R₁ V = ∃ (hinv : ∀ x ∈ kerOrth Γ, Γ x ∈ kerOrth Γ)
      (hinv₁ : ∀ x ∈ kerOrth Γ, (Γ ∘L forwardShift) x ∈ kerOrth Γ),
      Γ.restrict hinv = (V : H →L[ℂ] _) ∘L R ∘L (V.symm : _ →L[ℂ] H) ∧
      (Γ ∘L forwardShift).restrict hinv₁ = (V : H →L[ℂ] _) ∘L R₁ ∘L (V.symm : _ →L[ℂ] H) := by rfl
@[simp, grind =] theorem isHankelCoreUnitary_iff {Γ : ℓ² →L[ℂ] ℓ²} {R R₁ : H →L[ℂ] H}
    {V : H ≃ₗᵢ[ℂ] kerOrth Γ} : IsHankelCoreUnitary Γ R R₁ V ↔
      ∃ (hinv : ∀ x ∈ kerOrth Γ, Γ x ∈ kerOrth Γ)
        (hinv₁ : ∀ x ∈ kerOrth Γ, (Γ ∘L forwardShift) x ∈ kerOrth Γ),
        Γ.restrict hinv = (V : H →L[ℂ] _) ∘L R ∘L (V.symm : _ →L[ℂ] H) ∧
        (Γ ∘L forwardShift).restrict hinv₁ = (V : H →L[ℂ] _) ∘L R₁ ∘L (V.symm : _ →L[ℂ] H) := by
  rfl

/-- Unitary equivalence obtained by multiplying `V` by a unimodular scalar `α` (`‖α‖ = 1`). -/
def unitaryPhaseScale {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (V : H ≃ₗᵢ[ℂ] H') {α : ℂ} (hα : ‖α‖ = 1) : H ≃ₗᵢ[ℂ] H' where
  toFun x := α • V x
  invFun y := α⁻¹ • V.symm y
  left_inv x := by
    dsimp only; rw [map_smul, inv_smul_smul₀ (norm_ne_zero_iff.mp (hα.symm ▸ one_ne_zero)),
      V.symm_apply_apply]
  right_inv y := by
    dsimp only; rw [map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mp (hα.symm ▸ one_ne_zero)),
      V.apply_symm_apply]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' c x := by rw [map_smul, smul_comm]; rfl
  norm_map' x := by change ‖α • V x‖ = ‖x‖; rw [norm_smul, hα, one_mul, V.norm_map]

section PhaseScaleSimps
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (V : H ≃ₗᵢ[ℂ] H')
  {α : ℂ} (hα : ‖α‖ = 1)
theorem unitaryPhaseScale_def (x : H) : unitaryPhaseScale V hα x = α • V x := by rfl
@[simp, grind =] theorem unitaryPhaseScale_apply (x : H) :
    unitaryPhaseScale V hα x = α • V x := by rfl
@[simp, grind =] theorem unitaryPhaseScale_symm_apply (y : H') :
    (unitaryPhaseScale V hα).symm y = α⁻¹ • V.symm y := by rfl
end PhaseScaleSimps

variable {Γ : ℓ² →L[ℂ] ℓ²} {R R₁ : H →L[ℂ] H} {p q : H} {V V' : H ≃ₗᵢ[ℂ] kerOrth Γ}

private lemma apply_coe_unitary_eq (hV : IsHankelCoreUnitary Γ R R₁ V) (x : H) :
    Γ (V x : ℓ²) = (V (R x) : ℓ²) := by
  rcases hV with ⟨_, _, hR_eq, _⟩; simpa using congrArg Subtype.val (DFunLike.congr_fun hR_eq (V x))
private lemma comp_forwardShift_apply_coe_unitary_eq (hV : IsHankelCoreUnitary Γ R R₁ V) (x : H) :
    (Γ ∘L forwardShift) (V x : ℓ²) = (V (R₁ x) : ℓ²) := by
  rcases hV with ⟨_, _, _, h1⟩; simpa using congrArg Subtype.val (DFunLike.congr_fun h1 (V x))

/-- Ambient factorization `Γ = ι ∘L V ∘L R ∘L V.symm ∘L ι†` along `ι = (ker Γ)ᗮ.subtypeL`. -/
theorem IsHankelCoreUnitary.eq_subtypeL_conj (hV : IsHankelCoreUnitary Γ R R₁ V) :
    Γ = (kerOrth Γ).subtypeL ∘L (V : H →L[ℂ] _) ∘L R ∘L (V.symm : _ →L[ℂ] H) ∘L
      (kerOrth Γ).subtypeL† := by
  rcases hV with ⟨hinv, _, hR_eq, _⟩
  exact (eq_subtypeL_comp_restrict hinv (starProjection_orthogonal_ker_mem_ker Γ)).trans
    (by rw [hR_eq]; simp only [comp_assoc])

/-- Ambient factorization `Γ ∘L forwardShift = ι ∘L V ∘L R₁ ∘L V.symm ∘L ι†`. -/
theorem IsHankelCoreUnitary.comp_forwardShift_eq_subtypeL_conj
    (hΓ : IsHankel Γ) (hV : IsHankelCoreUnitary Γ R R₁ V) :
    Γ ∘L forwardShift = (kerOrth Γ).subtypeL ∘L (V : H →L[ℂ] _) ∘L R₁ ∘L (V.symm : _ →L[ℂ] H) ∘L
      (kerOrth Γ).subtypeL† := by
  rcases hV with ⟨_, hinv₁, _, hR₁_eq⟩
  exact (eq_subtypeL_comp_restrict hinv₁
    (fun x ↦ hΓ.ker_le_ker_comp_forwardShift (starProjection_orthogonal_ker_mem_ker Γ x))).trans
    (by rw [hR₁_eq]; simp only [comp_assoc])

/-- Scaling a core unitary `V` by a unimodular scalar `α` preserves `IsHankelCoreUnitary`. -/
theorem IsHankelCoreUnitary.of_forall_eq_smul (hV : IsHankelCoreUnitary Γ R R₁ V) {α : ℂ}
    (hα : ‖α‖ = 1) (hV' : ∀ x : H, V' x = α • V x) : IsHankelCoreUnitary Γ R R₁ V' := by
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (hα.symm ▸ one_ne_zero)
  have hconj (A : H →L[ℂ] H) : (V : H →L[ℂ] kerOrth Γ) ∘L A ∘L (V.symm : kerOrth Γ →L[ℂ] H) =
      (V' : H →L[ℂ] kerOrth Γ) ∘L A ∘L (V'.symm : kerOrth Γ →L[ℂ] H) :=
    ContinuousLinearMap.ext fun y ↦ by
      have hs : V'.symm y = α⁻¹ • V.symm y := V'.injective <| by
        rw [V'.apply_symm_apply, hV', map_smul, smul_inv_smul₀ hα0, V.apply_symm_apply]
      change V (A (V.symm y)) = V' (A (V'.symm y))
      rw [hV', hs, map_smul, map_smul, smul_inv_smul₀ hα0]
  rcases hV with ⟨hinv, hinv₁, hR_eq, hR₁_eq⟩
  exact ⟨hinv, hinv₁, hR_eq.trans (hconj R), hR₁_eq.trans (hconj R₁)⟩

/-- Scaling `V` via `unitaryPhaseScale V hα` preserves `IsHankelCoreUnitary Γ R R₁`. -/
theorem IsHankelCoreUnitary.unitaryPhaseScale (hV : IsHankelCoreUnitary Γ R R₁ V) {α : ℂ}
    (hα : ‖α‖ = 1) :
    IsHankelCoreUnitary Γ R R₁ (Papers.arxiv_2203_10650.unitaryPhaseScale V hα) :=
  hV.of_forall_eq_smul hα fun _ ↦ unitaryPhaseScale_apply V hα _

variable [CompleteSpace H]

/-- If `R` is self-adjoint and `IsHankelCoreUnitary Γ R R₁ V` holds, then `Γ` is self-adjoint. -/
theorem IsHankelCoreUnitary.isSelfAdjoint (hR : IsSelfAdjoint R)
    (hV : IsHankelCoreUnitary Γ R R₁ V) : IsSelfAdjoint Γ := by
  rw [isSelfAdjoint_iff', hV.eq_subtypeL_conj]; simp only [adjoint_comp, adjoint_adjoint,
    adjoint_coe_linearIsometryEquiv, LinearIsometryEquiv.symm_symm, hR.adjoint_eq, comp_assoc]

private lemma restrict_backwardShift_eq_conj_douglasSigmaAdj (hR : IsSelfAdjoint R)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) (hΓ : IsHankel Γ)
    (hV : IsHankelCoreUnitary Γ R R₁ V) :
    backwardShift.restrict (fun _ hy ↦ hΓ.backwardShift_mem_orthogonal_ker hy) =
      (V : H →L[ℂ] _) ∘L douglasSigmaAdj R R₁ ∘L (V.symm : _ →L[ℂ] H) := by
  let hS : ∀ y ∈ kerOrth Γ, backwardShift y ∈ kerOrth Γ :=
    fun _ hy ↦ hΓ.backwardShift_mem_orthogonal_ker hy
  let T : H →L[ℂ] H := (V.symm : _ →L[ℂ] H) ∘L backwardShift.restrict hS ∘L (V : H →L[ℂ] _)
  have hTR : T ∘L R = R₁ := ContinuousLinearMap.ext fun x ↦ by
    change V.symm (backwardShift.restrict hS (V (R x))) = R₁ x
    have hval : (backwardShift.restrict hS (V (R x)) : ℓ²) = (V (R₁ x) : ℓ²) := by
      rw [coe_restrict_apply, ← apply_coe_unitary_eq hV x, ← comp_apply, ← hΓ.comp_forwardShift_eq,
        comp_forwardShift_apply_coe_unitary_eq hV x]
    rw [Subtype.ext hval, V.symm_apply_apply]
  refine ContinuousLinearMap.ext fun y ↦ ?_
  change backwardShift.restrict hS y = V (douglasSigmaAdj R R₁ (V.symm y))
  rw [← eq_douglasSigmaAdj_of_comp_eq hR hker hTR]
  change backwardShift.restrict hS y = V (V.symm (backwardShift.restrict hS (V (V.symm y))))
  rw [V.apply_symm_apply, V.apply_symm_apply]
private lemma backwardShift_pow_coe_unitary_eq (hR : IsSelfAdjoint R)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) (hΓ : IsHankel Γ)
    (hV : IsHankelCoreUnitary Γ R R₁ V) (k : ℕ) (x : H) :
    (backwardShift ^ k) (V x : ℓ²) = (V (((douglasSigmaAdj R R₁) ^ k) x) : ℓ²) := by
  have h1 := restrict_backwardShift_eq_conj_douglasSigmaAdj hR hker hΓ hV
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := congrArg Subtype.val (DFunLike.congr_fun h1 (V (((douglasSigmaAdj R R₁) ^ k) x)))
    rw [pow_succ' backwardShift k, mul_apply_eq_comp, ih, pow_succ' (douglasSigmaAdj R R₁) k,
      mul_apply_eq_comp]; simpa using hs
private lemma hankel_apply_forwardShift_pow (hΓ : IsHankel Γ) (k : ℕ) (x : ℓ²) :
    Γ ((forwardShift ^ k) x) = (backwardShift ^ k) (Γ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, hΓ.apply_forwardShift, pow_succ, mul_apply_eq_comp]

/-- **Unimodular phase adjustment for core unitaries.** -/
theorem exists_phase_hankelCoreUnitary (hR : IsSelfAdjoint R)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hΓ : IsHankel Γ) (hV : IsHankelCoreUnitary Γ R R₁ V) :
    ∃ (α : ℂ) (V' : H ≃ₗᵢ[ℂ] kerOrth Γ),
      ‖α‖ = 1 ∧ (∀ x : H, V' x = α • V x) ∧ IsHankelCoreUnitary Γ R R₁ V' ∧
      (kerOrth Γ).orthogonalProjectionOnto (stdBasisVec 0) = V' q ∧
      (kerOrth Γ).starProjection (stdBasisVec 0) = (V' q : ℓ²) ∧
      Γ (stdBasisVec 0) = (V' p : ℓ²) := by
  let K := kerOrth Γ; let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
  set q_tilde : H := V.symm (K.orthogonalProjectionOnto (stdBasisVec 0))
  set p_tilde : H := R q_tilde
  have hVq : V q_tilde = K.orthogonalProjectionOnto (stdBasisVec 0) := V.apply_symm_apply _
  have hΓe0 : Γ (stdBasisVec 0) = (V p_tilde : ℓ²) := by
    have hzero : Γ (Kᗮ.starProjection (stdBasisVec 0)) = 0 :=
      starProjection_orthogonal_ker_mem_ker Γ (stdBasisVec 0)
    rw [← Submodule.starProjection_add_starProjection_orthogonal (K := K) (stdBasisVec 0), map_add,
      hzero, add_zero, show K.starProjection (stdBasisVec 0) = _ from congrArg Subtype.val hVq.symm,
      apply_coe_unitary_eq hV q_tilde]
  have hsq_eq (A : ℓ² →L[ℂ] ℓ²) (B : H →L[ℂ] H) (hAB : ∀ u, A (V u) = V (B u)) (x : H) :
      (A ^ 2) (V x : ℓ²) = (V ((B ^ 2) x) : ℓ²) := by
    rw [sq, mul_apply_eq_comp, hAB, hAB, sq, mul_apply_eq_comp]
  have hrk_eq : InnerProductSpace.rankOne ℂ p_tilde p_tilde =
      InnerProductSpace.rankOne ℂ p p := by
    rw [← hdiff]; refine ContinuousLinearMap.ext fun x ↦ V.injective <| Subtype.ext ?_
    have hsq := DFunLike.congr_fun (hΓ.comp_forwardShift_sq (hV.isSelfAdjoint hR)) (V x : ℓ²)
    have hrk : InnerProductSpace.rankOne ℂ (Γ (stdBasisVec 0)) (Γ (stdBasisVec 0)) (V x : ℓ²) =
        (V (InnerProductSpace.rankOne ℂ p_tilde p_tilde x) : ℓ²) := by
      rw [hΓe0, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul,
        Submodule.coe_smul_of_tower, show ⟪(V p_tilde : ℓ²), (V x : ℓ²)⟫_ℂ = ⟪p_tilde, x⟫_ℂ from
          V.inner_map_map p_tilde x]
    rw [sub_apply, hsq_eq _ _ (comp_forwardShift_apply_coe_unitary_eq hV),
      hsq_eq _ _ (apply_coe_unitary_eq hV), hrk] at hsq
    simpa only [sub_apply, map_sub, Submodule.coe_sub] using
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsq.symm).symm
  obtain ⟨α, hα, hp_eq⟩ := exists_norm_eq_one_smul_of_rankOne_eq hrk_eq
  have hq_eq : q_tilde = α • q := (LinearMap.ker_eq_bot.mp hker) <| by
    change R q_tilde = R (α • q); rw [map_smul, ← hp]; exact hp_eq
  refine ⟨α, unitaryPhaseScale V hα, hα, fun x ↦ unitaryPhaseScale_apply V hα x,
    hV.unitaryPhaseScale hα, by rw [← hVq, hq_eq, map_smul, unitaryPhaseScale_apply], ?_, ?_⟩
  · change (K.orthogonalProjectionOnto (stdBasisVec 0) : ℓ²) = _
    rw [← hVq, hq_eq, map_smul, unitaryPhaseScale_apply]
  · rw [hΓe0, hp_eq, map_smul, Submodule.coe_smul_of_tower, unitaryPhaseScale_apply,
      Submodule.coe_smul_of_tower]
private lemma inner_stdBasisVec_zero_apply_of_isHankelCoreUnitary (hR : IsSelfAdjoint R)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hΓ : IsHankel Γ) (hV : IsHankelCoreUnitary Γ R R₁ V) (k : ℕ) :
    ⟪stdBasisVec 0, Γ (stdBasisVec k)⟫_ℂ = ⟪q, ((douglasSigmaAdj R R₁) ^ k) p⟫_ℂ := by
  let K := kerOrth Γ; let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
  obtain ⟨_, V', _, _, hV', _, hstar, hΓe0⟩ := exists_phase_hankelCoreUnitary hR hker hdiff hp hΓ hV
  have hΓek : Γ (stdBasisVec k) = (V' (((douglasSigmaAdj R R₁) ^ k) p) : ℓ²) := by
    rw [← forwardShift_pow_stdBasisVec_zero k, hankel_apply_forwardShift_pow hΓ k, hΓe0,
      backwardShift_pow_coe_unitary_eq hR hker hΓ hV' k p]
  have horth : ⟪Kᗮ.starProjection (stdBasisVec 0),
      (V' (((douglasSigmaAdj R R₁) ^ k) p) : ℓ²)⟫_ℂ = 0 := by
    rw [← inner_conj_symm]; change starRingEnd ℂ ⟪(V' (((douglasSigmaAdj R R₁) ^ k) p) : ℓ²),
      (Kᗮ.orthogonalProjectionOnto (stdBasisVec 0) : ℓ²)⟫_ℂ = 0
    rw [(Submodule.mem_orthogonal _ _).mp (Kᗮ.orthogonalProjectionOnto (stdBasisVec 0)).2 _
      (V' (((douglasSigmaAdj R R₁) ^ k) p)).2, map_zero]
  rw [hΓek, ← Submodule.starProjection_add_starProjection_orthogonal (K := K) (stdBasisVec 0),
    inner_add_left, horth, add_zero]; change ⟪(kerOrth Γ).starProjection _, _⟫_ℂ = _
  rw [hstar]; exact V'.inner_map_map q (((douglasSigmaAdj R R₁) ^ k) p)
end CoreUnitaryAndPhase

/-! ### Observability isometry, constructed Hankel operator, uniqueness, and phase rigidity -/

section ObservabilityAndMainTheorem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Parseval
variable {R R₁ : H →L[ℂ] H} {p q : H} (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
  (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
  (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
include hR hR₁ hker hdiff hp in
/-- Under `R ^ 2 - R₁ ^ 2 = p p†`, `ker R = ⊥`, and `p = R q`, the vector `q` has `‖q‖ ≤ 1`. -/
theorem norm_le_one_of_sq_sub_sq_eq_rankOne : ‖q‖ ≤ 1 :=
  norm_le_one_of_one_sub_douglasSigma_comp_douglasSigmaAdj
    (one_sub_douglasSigma_comp_douglasSigmaAdj hR hR₁ hker hdiff hp)
variable (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁))
include hR hR₁ hker hdiff hp hstab
/-- When `douglasSigmaAdj R R₁` is asymptotically stable, the squared moduli sum to `‖x‖ ^ 2`. -/
theorem hasSum_norm_inner_douglasSigmaAdj_pow_sq (x : H) :
    HasSum (fun k : ℕ ↦ ‖⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  set T : H →L[ℂ] H := douglasSigmaAdj R R₁
  have hstep (k : ℕ) : ‖(T ^ k) x‖ ^ 2 - ‖(T ^ (k + 1)) x‖ ^ 2 = ‖⟪q, (T ^ k) x⟫_ℂ‖ ^ 2 := by
    rw [pow_succ' T k, mul_apply_eq_comp]
    exact norm_sq_sub_norm_douglasSigmaAdj_sq hR hR₁ hker hdiff hp ((T ^ k) x)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr ?_
  have hpart (n : ℕ) :
      ∑ k ∈ Finset.range n, ‖⟪q, (T ^ k) x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 - ‖(T ^ n) x‖ ^ 2 := by
    simp_rw [← hstep]; simpa using Finset.sum_range_sub' (fun k : ℕ ↦ ‖(T ^ k) x‖ ^ 2) n
  simp_rw [hpart]
  simpa using tendsto_const_nhds.sub ((isAsymptoticallyStable_iff.mp hstab x).pow 2)
/-- Parseval identity `∑' k, ‖⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem tsum_norm_inner_douglasSigmaAdj_pow_sq (x : H) :
    (∑' k : ℕ, ‖⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 :=
  (hasSum_norm_inner_douglasSigmaAdj_pow_sq hR hR₁ hker hdiff hp hstab x).tsum_eq
private lemma memℓp_inner_douglasSigmaAdj_pow (x : H) :
    Memℓp (fun k : ℕ ↦ ⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact memℓp_gen (by simpa [h2, Real.rpow_two] using
    (hasSum_norm_inner_douglasSigmaAdj_pow_sq hR hR₁ hker hdiff hp hstab x).summable)
end Parseval

/-- The observability linear isometry `𝒱 : H →ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`. -/
def hankelObsIsometry (R R₁ : H →L[ℂ] H) {p : H} (q : H) (hR : IsSelfAdjoint R)
    (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁)) : H →ₗᵢ[ℂ] ℓ² where
  toFun x := ⟨fun k : ℕ ↦ ⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ,
    memℓp_inner_douglasSigmaAdj_pow hR hR₁ hker hdiff hp hstab x⟩
  map_add' x y := by
    ext k; rw [lp.coeFn_add, Pi.add_apply]; dsimp only; rw [map_add, inner_add_right]
  map_smul' c x := by
    ext k; rw [lp.coeFn_smul, Pi.smul_apply]; dsimp only; rw [map_smul, inner_smul_right]; rfl
  norm_map' x := by
    let y : ℓ² := ⟨fun k : ℕ ↦ ⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ,
      memℓp_inner_douglasSigmaAdj_pow hR hR₁ hker hdiff hp hstab x⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) y
    rw [h2, Real.rpow_two] at hn; simp_rw [Real.rpow_two] at hn
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp
      (hn.trans (tsum_norm_inner_douglasSigmaAdj_pow_sq hR hR₁ hker hdiff hp hstab x))
/-- The Hankel operator `Γ := 𝒱 ∘L R ∘L 𝒱†` constructed via `𝒱 = hankelObsIsometry`. -/
def constructedHankel (R R₁ : H →L[ℂ] H) {p : H} (q : H) (hR : IsSelfAdjoint R)
    (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁)) : ℓ² →L[ℂ] ℓ² :=
  (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap ∘L R ∘L
    (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap†
section ExplicitSimps
variable (R R₁ : H →L[ℂ] H) {p : H} (q : H) (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
  (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
  (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
  (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁))
theorem hankelObsIsometry_def (x : H) :
    (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab x : ℕ → ℂ) =
      fun k : ℕ ↦ ⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ := by rfl
@[simp, grind =] theorem hankelObsIsometry_apply (x : H) (k : ℕ) :
    hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab x k =
      ⟪q, ((douglasSigmaAdj R R₁) ^ k) x⟫_ℂ := by rfl
theorem constructedHankel_def :
    constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab =
      (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap ∘L R ∘L
        (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap† := by rfl
@[simp, grind =] theorem constructedHankel_apply (x : ℓ²) :
    constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab x =
      hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
        (R (((hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap†) x)) := by
  rfl
end ExplicitSimps

section ObsAndRange
variable {R R₁ : H →L[ℂ] H} {p q : H} (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
  (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
  (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
  (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁))

include hR hR₁ hker hdiff hp hstab in
/-- When `douglasSigmaAdj R R₁` is asymptotically stable, `q` is cyclic for `douglasSigma R R₁`. -/
theorem isCyclicVector_douglasSigma : IsCyclicVector (douglasSigma R R₁) q := by
  refine isCyclicVector_iff_forall_inner_eq_zero.mpr fun x hx ↦
    (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).injective ?_
  ext k; rw [hankelObsIsometry_apply, hankelObsIsometry_apply, map_zero, inner_zero_right,
    ← adjoint_inner_left, adjoint_pow_clm, adjoint_douglasSigmaAdj]; exact hx k
/-- The observability isometry intertwines `douglasSigmaAdj R R₁` with `backwardShift`. -/
theorem hankelObsIsometry_comp_douglasSigmaAdj :
    (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap ∘L
      douglasSigmaAdj R R₁ = backwardShift ∘L
        (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap := by
  ext x k; simp [pow_succ (douglasSigmaAdj R R₁) k, mul_apply_eq_comp]
/-- The adjoint of `hankelObsIsometry` intertwines `forwardShift` with `douglasSigma R R₁`. -/
theorem douglasSigma_comp_adjoint_hankelObsIsometry :
    douglasSigma R R₁ ∘L
      (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap† =
        (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap† ∘L
          forwardShift := by
  simpa only [adjoint_comp, adjoint_douglasSigmaAdj, adjoint_backwardShift] using
    congrArg ContinuousLinearMap.adjoint
      (hankelObsIsometry_comp_douglasSigmaAdj hR hR₁ hker hdiff hp hstab)
/-- Evaluating the adjoint of `hankelObsIsometry` at `stdBasisVec 0` recovers `q`. -/
@[simp, grind =] theorem adjoint_hankelObsIsometry_stdBasisVec_zero :
    ((hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap†)
      (stdBasisVec 0) = q := ext_inner_left ℂ fun x ↦ by
  rw [adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, inner_stdBasisVec_right,
    hankelObsIsometry_apply, pow_zero, one_apply_eq_self, inner_conj_symm]
/-- Right-composing `constructedHankel` with `forwardShift` yields `𝒱 ∘L R₁ ∘L 𝒱†`. -/
theorem constructedHankel_comp_forwardShift :
    constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab ∘L forwardShift =
      (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap ∘L R₁ ∘L
        (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap† := by
  let W := (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap
  rw [constructedHankel_def]; change (W ∘L R ∘L W†) ∘L forwardShift = W ∘L R₁ ∘L W†
  calc (W ∘L R ∘L W†) ∘L forwardShift = W ∘L R ∘L (W† ∘L forwardShift) := by simp only [comp_assoc]
    _ = W ∘L (R ∘L douglasSigma R R₁) ∘L W† := by
      rw [← douglasSigma_comp_adjoint_hankelObsIsometry hR hR₁ hker hdiff hp hstab]
      simp only [W, comp_assoc]
    _ = W ∘L R₁ ∘L W† := by rw [self_comp_douglasSigma hR hR₁ hdiff]
/-- The operator `constructedHankel` is a Hankel operator. -/
theorem isHankel_constructedHankel :
    IsHankel (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) := by
  let W := (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap
  rw [isHankel_iff, constructedHankel_comp_forwardShift hR hR₁ hker hdiff hp hstab,
    constructedHankel_def]; change W ∘L R₁ ∘L W† = backwardShift ∘L (W ∘L R ∘L W†)
  calc W ∘L R₁ ∘L W† = (W ∘L douglasSigmaAdj R R₁) ∘L R ∘L W† := by
        rw [show W ∘L R₁ ∘L W† = W ∘L (douglasSigmaAdj R R₁ ∘L R) ∘L W† by
          rw [douglasSigmaAdj_comp_self hR hR₁ hdiff]]; simp only [comp_assoc]
    _ = backwardShift ∘L (W ∘L R ∘L W†) := by
        rw [hankelObsIsometry_comp_douglasSigmaAdj hR hR₁ hker hdiff hp hstab]
        simp only [W, comp_assoc]
/-- The operator `constructedHankel` is self-adjoint. -/
theorem isSelfAdjoint_constructedHankel :
    IsSelfAdjoint (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) := by
  rw [isSelfAdjoint_iff', constructedHankel_def, adjoint_comp, adjoint_comp, adjoint_adjoint,
    hR.adjoint_eq, comp_assoc]
/-- Evaluating `constructedHankel` at `stdBasisVec 0` yields `hankelObsIsometry ... p`. -/
@[grind =] theorem constructedHankel_stdBasisVec_zero :
    constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab (stdBasisVec 0) =
      hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab p := by
  rw [constructedHankel_apply, adjoint_hankelObsIsometry_stdBasisVec_zero, ← hp]
/-- The kernel of `constructedHankel` equals `(range hankelObsIsometry)ᗮ`. -/
theorem ker_constructedHankel :
    LinearMap.ker ((constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) : ℓ² →ₗ[ℂ] ℓ²) =
      (LinearMap.range (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toLinearMap)ᗮ := by
  let W := hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
  have hinjR : Function.Injective R := LinearMap.ker_eq_bot.mp hker
  refine (Submodule.ext (q := (W.toContinuousLinearMap†).ker) fun y ↦ ?_).trans
    W.toContinuousLinearMap.orthogonal_range.symm
  simp only [LinearMap.mem_ker, coe_coe, constructedHankel_apply]
  exact ⟨fun hy ↦ hinjR ((W.injective (hy.trans (map_zero W).symm)).trans (map_zero R).symm),
    fun hy ↦ by rw [hy, map_zero, map_zero]⟩
/-- The orthogonal complement `(ker (constructedHankel ...))ᗮ` equals `range hankelObsIsometry`. -/
theorem orthogonal_ker_constructedHankel :
    kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) =
      LinearMap.range (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toLinearMap := by
  let W := hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
  let : CompleteSpace (LinearMap.range W.toLinearMap) :=
    W.isometry.isUniformInducing.isComplete_range.isClosed.completeSpace_coe
  rw [ker_constructedHankel hR hR₁ hker hdiff hp hstab, Submodule.orthogonal_orthogonal]
end ObsAndRange

/-- The canonical unitary equivalence `H ≃ₗᵢ[ℂ] (ker (constructedHankel ...))ᗮ`. -/
def constructedHankelUnitary (R R₁ : H →L[ℂ] H) {p : H} (q : H) (hR : IsSelfAdjoint R)
    (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁)) :
    H ≃ₗᵢ[ℂ] kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toLinearMap.codRestrict
        (kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab))
        (fun x ↦ (orthogonal_ker_constructedHankel hR hR₁ hker hdiff hp hstab).symm ▸ ⟨x, rfl⟩)
      norm_map' := fun x ↦ (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).norm_map x }
    (fun ⟨y, hy⟩ ↦ by
      rw [orthogonal_ker_constructedHankel hR hR₁ hker hdiff hp hstab] at hy
      obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩)

section UnitarySimps
variable (R R₁ : H →L[ℂ] H) {p : H} (q : H) (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
  (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
  (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
  (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁))
theorem constructedHankelUnitary_def (x : H) :
    (constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab x : ℓ²) =
      hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab x := by rfl
@[simp, grind =] theorem coe_constructedHankelUnitary_apply (x : H) :
    ((constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab x :
        kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab)) : ℓ²) =
      hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab x := by rfl
end UnitarySimps

section MainResults
variable {R R₁ : H →L[ℂ] H} {p q : H} {Γ : ℓ² →L[ℂ] ℓ²} {V V₁ V₂ : H ≃ₗᵢ[ℂ] kerOrth Γ}
  (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
  (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
  (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁))

private lemma adjoint_hankelObsIsometry_coe_unitary
    (y : kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab)) :
    ((hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap†) y.1 =
      (constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab).symm y := by
  let W := hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
  let U := constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab
  have hy : y.1 = W.toContinuousLinearMap (U.symm y) := by
    have h := (congrArg Subtype.val (U.apply_symm_apply y)).symm
    rwa [coe_constructedHankelUnitary_apply] at h
  rw [hy, ← comp_apply, adjoint_comp_toContinuousLinearMap, one_apply_eq_self]
/-- The pair `(constructedHankel, constructedHankelUnitary)` satisfies `IsHankelCoreUnitary`. -/
theorem isHankelCoreUnitary_constructedHankel :
    IsHankelCoreUnitary (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) R R₁
      (constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab) := by
  have hΓ := isHankel_constructedHankel hR hR₁ hker hdiff hp hstab
  have hsa := isSelfAdjoint_constructedHankel hR hR₁ hker hdiff hp hstab
  refine ⟨fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hsa x,
    fun x _ ↦ hΓ.comp_forwardShift_apply_mem_orthogonal_ker hsa x, ?_, ?_⟩ <;>
    refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
  · rw [coe_restrict_apply, constructedHankel_apply,
      adjoint_hankelObsIsometry_coe_unitary hR hR₁ hker hdiff hp hstab y]; simp
  · rw [coe_restrict_apply, constructedHankel_comp_forwardShift hR hR₁ hker hdiff hp hstab]
    change hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
      (R₁ (((hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).toContinuousLinearMap†) y.1)) = _
    rw [adjoint_hankelObsIsometry_coe_unitary hR hR₁ hker hdiff hp hstab y]; simp
/-- Orthogonal projection of `stdBasisVec 0` onto `(ker (constructedHankel ...))ᗮ` recovers `q`. -/
theorem orthogonalProjectionOnto_stdBasisVec_zero_constructedHankel :
    (kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab)).orthogonalProjectionOnto
        (stdBasisVec 0) = constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab q := by
  let W := hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
  let U := constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab
  let K := kerOrth (constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab)
  let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
  have hdiff_orth : stdBasisVec 0 - (U q : ℓ²) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have hz_eq : z = W.toContinuousLinearMap (U.symm ⟨z, hz⟩) := by
      have h := (congrArg Subtype.val (U.apply_symm_apply ⟨z, hz⟩)).symm
      rwa [coe_constructedHankelUnitary_apply] at h
    rw [hz_eq, ← adjoint_inner_right, map_sub,
      adjoint_hankelObsIsometry_stdBasisVec_zero hR hR₁ hker hdiff hp hstab,
      adjoint_hankelObsIsometry_coe_unitary hR hR₁ hker hdiff hp hstab (U q),
      U.symm_apply_apply, sub_self, inner_zero_right]
  refine Subtype.ext ?_; change K.starProjection (stdBasisVec 0) = (U q : ℓ²)
  rw [← add_sub_cancel (U q : ℓ²) (stdBasisVec 0), map_add,
    K.starProjection_eq_self_iff.mpr (U q).2,
    (Submodule.starProjection_apply_eq_zero_iff K).mpr hdiff_orth, add_zero]

/-- Any Hankel operator `Γ` admitting `IsHankelCoreUnitary Γ R R₁ V` equals `constructedHankel`. -/
theorem eq_constructedHankel_of_isHankelCoreUnitary
    (hΓ : IsHankel Γ) (hV : IsHankelCoreUnitary Γ R R₁ V) :
    Γ = constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab := by
  have hΓ₀ := isHankel_constructedHankel hR hR₁ hker hdiff hp hstab
  have hV₀ := isHankelCoreUnitary_constructedHankel hR hR₁ hker hdiff hp hstab
  refine ext_l2_of_stdBasisVec fun k ↦ ?_; ext j
  rw [← inner_stdBasisVec_left, ← inner_stdBasisVec_left, hΓ.inner_stdBasisVec_eq,
    hΓ₀.inner_stdBasisVec_eq,
    inner_stdBasisVec_zero_apply_of_isHankelCoreUnitary hR hker hdiff hp hΓ hV (j + k),
    inner_stdBasisVec_zero_apply_of_isHankelCoreUnitary hR hker hdiff hp hΓ₀ hV₀ (j + k)]

/-- **Trivial-kernel criterion for `constructedHankel`.** -/
theorem ker_constructedHankel_eq_bot_iff :
    LinearMap.ker ((constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab) : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ↔
      ‖q‖ = 1 ∧ q ∉ LinearMap.range (R : H →ₗ[ℂ] H) := by
  let W := hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab
  have hinjR : Function.Injective R := LinearMap.ker_eq_bot.mp hker
  constructor
  · intro hbot
    have hrange : LinearMap.range W.toLinearMap = ⊤ := by
      rw [← orthogonal_ker_constructedHankel hR hR₁ hker hdiff hp hstab, hbot,
        Submodule.bot_orthogonal_eq_top]
    have hker_adj : LinearMap.ker ((W.toContinuousLinearMap†) : ℓ² →ₗ[ℂ] H) = ⊥ := by
      rw [← W.toContinuousLinearMap.orthogonal_range]
      change (LinearMap.range W.toLinearMap)ᗮ = ⊥; rw [hrange, Submodule.top_orthogonal_eq_bot]
    obtain ⟨x₀, hx₀⟩ : stdBasisVec 0 ∈ LinearMap.range W.toLinearMap :=
      hrange.symm ▸ Submodule.mem_top
    have hx₀_eq : x₀ = q := by
      have h := congrArg (W.toContinuousLinearMap†) hx₀
      rwa [show W.toLinearMap x₀ = W.toContinuousLinearMap x₀ from rfl, ← comp_apply,
        adjoint_comp_toContinuousLinearMap, one_apply_eq_self,
        adjoint_hankelObsIsometry_stdBasisVec_zero hR hR₁ hker hdiff hp hstab] at h
    have hWq : W q = stdBasisVec 0 := hx₀_eq ▸ hx₀
    have hq_norm : ‖q‖ = 1 := by rw [← W.norm_map q, hWq, norm_stdBasisVec]
    have hsigma_q : douglasSigmaAdj R R₁ q = 0 := W.injective <| by
      simpa [W, hWq] using DFunLike.congr_fun
        (hankelObsIsometry_comp_douglasSigmaAdj hR hR₁ hker hdiff hp hstab) q
    refine ⟨hq_norm, fun ⟨f, hf⟩ ↦ ?_⟩; change R f = q at hf
    have hsigma_f : douglasSigma R R₁ f = 0 := hinjR <| by
      have h1 := DFunLike.congr_fun (self_comp_douglasSigma hR hR₁ hdiff) f
      have h2 := DFunLike.congr_fun (douglasSigmaAdj_comp_self hR hR₁ hdiff) f
      rw [comp_apply] at h1 h2; rw [h1, ← h2, hf, hsigma_q, map_zero]
    have hadj_S : (W.toContinuousLinearMap†) (forwardShift (W f)) = 0 := by
      have h := (DFunLike.congr_fun (douglasSigma_comp_adjoint_hankelObsIsometry hR hR₁ hker hdiff
        hp hstab) (W.toContinuousLinearMap f)).symm
      have hWf : (W.toContinuousLinearMap†) (W f) = f :=
        DFunLike.congr_fun (adjoint_comp_toContinuousLinearMap W) f
      simpa only [W, comp_apply, LinearIsometry.coe_toContinuousLinearMap, hWf, hsigma_f] using h
    have hS_Wf : forwardShift (W f) = 0 :=
      (LinearMap.ker_eq_bot.mp hker_adj) (hadj_S.trans (map_zero _).symm)
    have hf0 : f = 0 := W.injective <| (lp.ext (funext fun n ↦ by
      simpa using congrArg (fun y : ℓ² ↦ y (n + 1)) hS_Wf)).trans (map_zero W).symm
    rw [hf0, map_zero] at hf; rw [← hf, norm_zero] at hq_norm; exact zero_ne_one hq_norm
  · rintro ⟨hq_norm, hq_nmem⟩
    have hdef := one_sub_douglasSigma_comp_douglasSigmaAdj hR hR₁ hker hdiff hp
    have hinj_sigma : Function.Injective (douglasSigma R R₁) := by
      rw [injective_iff_map_eq_zero]; intro f hf
      have hR₁f : R₁ f = 0 := by
        simpa [comp_apply, hf] using
          (DFunLike.congr_fun (self_comp_douglasSigma hR hR₁ hdiff) f).symm
      have hdiff_f := DFunLike.congr_fun hdiff f
      have hp_smul : ⟪p, f⟫_ℂ • p = R (⟪p, f⟫_ℂ • q) := by rw [map_smul, ← hp]
      rw [sub_apply, sq, mul_apply_eq_comp, sq, mul_apply_eq_comp, hR₁f, map_zero, sub_zero,
        InnerProductSpace.rankOne_apply, hp_smul] at hdiff_f
      have hRf : R f = ⟪p, f⟫_ℂ • q := hinjR hdiff_f
      by_cases hc : ⟪p, f⟫_ℂ = 0
      · rw [hc, zero_smul] at hRf; exact hinjR (hRf.trans (map_zero R).symm)
      · exact False.elim <| hq_nmem ⟨(⟪p, f⟫_ℂ)⁻¹ • f, by
          change R ((⟪p, f⟫_ℂ)⁻¹ • f) = q; rw [map_smul, hRf, inv_smul_smul₀ hc]⟩
    have hsigma_adj_q : douglasSigmaAdj R R₁ q = 0 := hinj_sigma <| by
      have hq_def := DFunLike.congr_fun hdef q
      rw [sub_apply, one_apply_eq_self, comp_apply, InnerProductSpace.rankOne_apply,
        inner_self_eq_norm_sq_to_K, hq_norm, RCLike.ofReal_one, one_pow, one_smul] at hq_def
      exact (sub_eq_self.mp hq_def).trans (map_zero _).symm
    have hleft_inv (x : H) : douglasSigmaAdj R R₁ (douglasSigma R R₁ x) = x := by
      have hx := DFunLike.congr_fun hdef (douglasSigma R R₁ x)
      rw [sub_apply, one_apply_eq_self, comp_apply, InnerProductSpace.rankOne_apply,
        ← adjoint_inner_left, adjoint_douglasSigma, hsigma_adj_q, inner_zero_left, zero_smul,
        ← map_sub] at hx
      exact (sub_eq_zero.mp (hinj_sigma (hx.trans (map_zero _).symm))).symm
    have hW_sigma (y : H) : W (douglasSigma R R₁ y) = forwardShift (W y) := by
      ext k; cases k with
      | zero => simp [W, ← adjoint_inner_left, hsigma_adj_q]
      | succ m => simp [W, pow_succ (douglasSigmaAdj R R₁) m, mul_apply_eq_comp, hleft_inv]
    have hW_basis (n : ℕ) : W (((douglasSigma R R₁) ^ n) q) = stdBasisVec n := by
      induction n with
      | zero =>
        ext k; cases k with
        | zero => simp [W, inner_self_eq_norm_sq_to_K, hq_norm]
        | succ m => simp [W, pow_succ (douglasSigmaAdj R R₁) m, mul_apply_eq_comp, hsigma_adj_q,
            stdBasisVec_apply_of_ne 0 (Nat.succ_ne_zero m)]
      | succ n ih => rw [pow_succ' (douglasSigma R R₁) n, mul_apply_eq_comp, hW_sigma, ih,
          forwardShift_stdBasisVec]
    have hspan_le : Submodule.span ℂ (Set.range stdBasisVec) ≤ LinearMap.range W.toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact ⟨((douglasSigma R R₁) ^ n) q, hW_basis n⟩
    have htop : (⊤ : Submodule ℂ ℓ²) ≤ LinearMap.range W.toLinearMap := by
      rw [← topologicalClosure_span_stdBasisVec]
      exact Submodule.topologicalClosure_minimal _ hspan_le
        W.isometry.isUniformInducing.isComplete_range.isClosed
    rw [ker_constructedHankel hR hR₁ hker hdiff hp hstab, top_unique htop,
      Submodule.top_orthogonal_eq_bot]
include hR hR₁ hker hdiff hp hstab

/-- **Trivial-kernel criterion for any core-equivalent Hankel operator.** -/
theorem ker_eq_bot_iff_of_isHankelCoreUnitary (hΓ : IsHankel Γ)
    (hV : IsHankelCoreUnitary Γ R R₁ V) :
    LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ↔ ‖q‖ = 1 ∧ q ∉ LinearMap.range (R : H →ₗ[ℂ] H) := by
  rw [eq_constructedHankel_of_isHankelCoreUnitary hR hR₁ hker hdiff hp hstab hΓ hV]
  exact ker_constructedHankel_eq_bot_iff hR hR₁ hker hdiff hp hstab

/-- **Existence and uniqueness of the Hankel operator from an asymptotically stable `Σ*`.** -/
theorem existsUnique_hankel_of_isAsymptoticallyStable :
    ∃! Γ : ℓ² →L[ℂ] ℓ², IsHankel Γ ∧ ∃ V : H ≃ₗᵢ[ℂ] kerOrth Γ, IsHankelCoreUnitary Γ R R₁ V :=
  ⟨constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab,
    ⟨isHankel_constructedHankel hR hR₁ hker hdiff hp hstab,
      ⟨constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab,
        isHankelCoreUnitary_constructedHankel hR hR₁ hker hdiff hp hstab⟩⟩,
    fun _ ⟨hΓ, _, hV⟩ ↦
      eq_constructedHankel_of_isHankelCoreUnitary hR hR₁ hker hdiff hp hstab hΓ hV⟩

/-- Any two core unitaries `V₁, V₂` for `Γ` differ by multiplication by a unimodular scalar. -/
theorem hankelCoreUnitary_unique_up_to_phase (hΓ : IsHankel Γ)
    (hV₁ : IsHankelCoreUnitary Γ R R₁ V₁) (hV₂ : IsHankelCoreUnitary Γ R R₁ V₂) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ x : H, V₂ x = α • V₁ x := by
  let U : H ≃ₗᵢ[ℂ] H := V₂.trans V₁.symm
  have hS₁ := restrict_backwardShift_eq_conj_douglasSigmaAdj hR hker hΓ hV₁
  have hS₂ := restrict_backwardShift_eq_conj_douglasSigmaAdj hR hker hΓ hV₂
  have hcomm_adj :
      douglasSigmaAdj R R₁ ∘L (U : H →L[ℂ] H) = (U : H →L[ℂ] H) ∘L douglasSigmaAdj R R₁ :=
    ContinuousLinearMap.ext fun x ↦ V₁.injective <| by
      have e₁ := DFunLike.congr_fun hS₁ (V₂ x)
      have e₂ : backwardShift.restrict (fun _ hy ↦ hΓ.backwardShift_mem_orthogonal_ker hy) (V₂ x) =
          V₂ (douglasSigmaAdj R R₁ x) := by simpa using DFunLike.congr_fun hS₂ (V₂ x)
      change V₁ (douglasSigmaAdj R R₁ (V₁.symm (V₂ x))) = V₁ (V₁.symm (V₂ (douglasSigmaAdj R R₁ x)))
      rw [V₁.apply_symm_apply]; exact e₁.symm.trans e₂
  have hcomm_sigma :
      (U : H →L[ℂ] H) ∘L douglasSigma R R₁ = douglasSigma R R₁ ∘L (U : H →L[ℂ] H) := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomm_adj
    rw [adjoint_comp, adjoint_comp, adjoint_douglasSigmaAdj, adjoint_coe_linearIsometryEquiv]
      at hadj
    refine ContinuousLinearMap.ext fun x ↦ U.symm.injective ?_
    have hx : U.symm (douglasSigma R R₁ (U x)) = douglasSigma R R₁ x := by
      simpa using DFunLike.congr_fun hadj (U x)
    change U.symm (U (douglasSigma R R₁ x)) = U.symm (douglasSigma R R₁ (U x))
    rw [U.symm_apply_apply, hx]
  have hcomm_pow (k : ℕ) (x : H) :
      U (((douglasSigma R R₁) ^ k) x) = ((douglasSigma R R₁) ^ k) (U x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : U (douglasSigma R R₁ (((douglasSigma R R₁) ^ k) x)) =
          douglasSigma R R₁ (U (((douglasSigma R R₁) ^ k) x)) :=
        DFunLike.congr_fun hcomm_sigma (((douglasSigma R R₁) ^ k) x)
      rw [pow_succ' (douglasSigma R R₁) k, mul_apply_eq_comp, hstep, ih, mul_apply_eq_comp]
  obtain ⟨α₁, _, hα₁, hW₁, _, hproj₁, _, _⟩ :=
    exists_phase_hankelCoreUnitary hR hker hdiff hp hΓ hV₁
  obtain ⟨α₂, _, hα₂, hW₂, _, hproj₂, _, _⟩ :=
    exists_phase_hankelCoreUnitary hR hker hdiff hp hΓ hV₂
  set α : ℂ := α₂⁻¹ * α₁
  have hUq : U q = α • q := V₁.injective <| by
    change V₁ (V₁.symm (V₂ q)) = V₁ (α • q)
    rw [V₁.apply_symm_apply, map_smul, mul_smul, ← show α₂ • V₂ q = α₁ • V₁ q by
      rw [← hW₂ q, ← hW₁ q, ← hproj₂, hproj₁],
      inv_smul_smul₀ (norm_ne_zero_iff.mp (hα₂.symm ▸ one_ne_zero))]
  let L : H →L[ℂ] H := (U : H →L[ℂ] H) - α • 1
  have hspan_le :
      Submodule.span ℂ (Set.range fun k : ℕ ↦ ((douglasSigma R R₁) ^ k) q) ≤ L.ker := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    change U (((douglasSigma R R₁) ^ k) q) - α • ((douglasSigma R R₁) ^ k) q = 0
    rw [hcomm_pow, hUq, map_smul, sub_self]
  have htop : (⊤ : Submodule ℂ H) ≤ L.ker :=
    isCyclicVector_iff.mp (isCyclicVector_douglasSigma hR hR₁ hker hdiff hp hstab) ▸
      Submodule.topologicalClosure_minimal _ hspan_le L.isClosed_ker
  refine ⟨α, by rw [norm_mul, norm_inv, hα₁, hα₂, inv_one, mul_one], fun x ↦ ?_⟩
  have hUx : U x = α • x := sub_eq_zero.mp (htop Submodule.mem_top)
  rw [← V₁.apply_symm_apply (V₂ x), show V₁.symm (V₂ x) = U x from rfl, hUx, map_smul]
private lemma eq_of_coreUnitary_and_eq_on (hΓ : IsHankel Γ)
    (hV₁ : IsHankelCoreUnitary Γ R R₁ V₁) (hV₂ : IsHankelCoreUnitary Γ R R₁ V₂)
    (w : H) (hw : q ≠ 0 → w ≠ 0) (heq_w : V₁ w = V₂ w) : V₁ = V₂ := by
  by_cases hq : q = 0
  · refine LinearIsometryEquiv.ext fun x ↦ ?_
    have hx0 : x = 0 := (hankelObsIsometry R R₁ q hR hR₁ hker hdiff hp hstab).injective <|
      lp.ext (funext fun k ↦ by simp [hq])
    rw [hx0, map_zero, map_zero]
  · obtain ⟨α, _, hαV⟩ := hankelCoreUnitary_unique_up_to_phase hR hR₁ hker hdiff hp hstab hΓ hV₁ hV₂
    have hV₁w_ne : V₁ w ≠ 0 := fun h0 ↦ hw hq (V₁.injective (h0.trans (map_zero V₁).symm))
    have hα1 : α = 1 := (smul_left_injective ℂ hV₁w_ne
      ((one_smul ℂ (V₁ w)).trans (heq_w.trans (hαV w)))).symm
    exact LinearIsometryEquiv.ext fun x ↦ by rw [hαV x, hα1, one_smul]
/-- A core unitary `V` with `(ker Γ)ᗮ.orthogonalProjectionOnto (stdBasisVec 0) = V q` is unique. -/
theorem hankelCoreUnitary_unique_of_proj_eq (hΓ : IsHankel Γ)
    (hV₁ : IsHankelCoreUnitary Γ R R₁ V₁) (hV₂ : IsHankelCoreUnitary Γ R R₁ V₂)
    (hproj₁ : (kerOrth Γ).orthogonalProjectionOnto (stdBasisVec 0) = V₁ q)
    (hproj₂ : (kerOrth Γ).orthogonalProjectionOnto (stdBasisVec 0) = V₂ q) : V₁ = V₂ :=
  eq_of_coreUnitary_and_eq_on hR hR₁ hker hdiff hp hstab hΓ hV₁ hV₂ q id (hproj₁.symm.trans hproj₂)
/-- A core unitary `V` satisfying `Γ (stdBasisVec 0) = V p` is unique. -/
theorem hankelCoreUnitary_unique_of_eval_zero_eq (hΓ : IsHankel Γ)
    (hV₁ : IsHankelCoreUnitary Γ R R₁ V₁) (hV₂ : IsHankelCoreUnitary Γ R R₁ V₂)
    (heval₁ : Γ (stdBasisVec 0) = (V₁ p : ℓ²)) (heval₂ : Γ (stdBasisVec 0) = (V₂ p : ℓ²)) :
    V₁ = V₂ :=
  eq_of_coreUnitary_and_eq_on hR hR₁ hker hdiff hp hstab hΓ hV₁ hV₂ p
    (fun hq hp0 ↦ hq ((LinearMap.ker_eq_bot.mp hker) ((hp.symm.trans hp0).trans (map_zero R).symm)))
    (Subtype.ext (heval₁.symm.trans heval₂))
end MainResults
end ObservabilityAndMainTheorem

end Papers.arxiv_2203_10650

end
