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

public import PaperLib.Analysis.InnerProductSpace.WeightedMoorePenrose
public import Papers.arxiv_2207_03865.PseudoInverse
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

import Mathlib.Analysis.PSeries

/-!
# Weighted Moore–Penrose Pseudoinverse and Schur-Complement Inverse Formula

Formalization of Section 2 of Xavier Claeys,
*"A new perspective on the fictitious space lemma"* (`arXiv:2207.03865`), covering:

* The `B`-weighted Moore–Penrose pseudoinverse `weightedPseudoInverse` (`R†_B`), its variational
  minimization characterization (`\eqref{WeightedPseudoInverse}`), injectivity, projector
  identities, `B`-orthogonality of `ker(R)` and `ran(R†_B)`, and `B`-self-adjointness
  (`\eqref{WeightedAdjointness}`) for a strictly positive weight `B : V →L[𝕜] V`.
* The Schur-complement inverse identity (`formuleInverse`):
  `R ∘L Ring.inverse B ∘L R.adjoint = Ring.inverse ((R†_B).adjoint ∘L B ∘L R†_B)`, together with
  its un-strengthened `[FiniteDimensional 𝕜 V]` specialization under `IsSelfAdjoint B` and
  pointwise positive definiteness.
* The infinite-dimensional counterexample (`counterexample_section2_uncoercive_lp`) showing why
  strict positivity (uniform coercivity / bounded invertibility of `B`) is necessary when
  `dim V = ∞` (documented in `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2207_03865.weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.weightedPseudoInverse_def`,
  `Papers.arxiv_2207_03865.weightedPseudoInverse_one`,
  `Papers.arxiv_2207_03865.comp_weightedPseudoInverse_eq_one`,
  `Papers.arxiv_2207_03865.apply_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.weightedPseudoInverse_injective`.
* Variational characterization (`\eqref{WeightedPseudoInverse}`):
  `Papers.arxiv_2207_03865.weightedPseudoInverse_min_re_inner`,
  `Papers.arxiv_2207_03865.weightedPseudoInverse_min_norm`,
  `Papers.arxiv_2207_03865.sInf_re_inner_weighted_eq_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.sInf_weightedNorm_eq_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.eq_weightedPseudoInverse_of_apply_eq_of_re_inner_le`,
  `Papers.arxiv_2207_03865.existsUnique_minWeightedNorm_preimage`.
* Projection & `B`-self-adjointness (`\eqref{WeightedAdjointness}`):
  `Papers.arxiv_2207_03865.weightedPseudoInverse_comp_idem`,
  `Papers.arxiv_2207_03865.ker_weightedPseudoInverse_comp`,
  `Papers.arxiv_2207_03865.range_weightedPseudoInverse_comp`,
  `Papers.arxiv_2207_03865.range_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.b_orthogonal_of_mem_ker_of_mem_range_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.inner_weightedPseudoInverse_comp`,
  `Papers.arxiv_2207_03865.comp_weightedPseudoInverse_comp_eq_adjoint_comp`.
* Schur-complement inverse:
  `Papers.arxiv_2207_03865.schurComplement_comp_weightedGram_eq_one`,
  `Papers.arxiv_2207_03865.weightedGram_comp_schurComplement_eq_one`,
  `Papers.arxiv_2207_03865.isStrictlyPositive_schurComplement`,
  `Papers.arxiv_2207_03865.isStrictlyPositive_weightedGram`,
  `Papers.arxiv_2207_03865.formuleInverse`,
  `Papers.arxiv_2207_03865.formuleInverse_symm`,
  `Papers.arxiv_2207_03865.formuleInverse_finiteDimensional`.
* Counterexample & witness:
  `Papers.arxiv_2207_03865.counterexample_section2_uncoercive_lp`,
  `Papers.arxiv_2207_03865.witness_weightedPseudoInverse_finTwo`.

## Source correspondence

* Section 2 (`\eqref{WeightedPseudoInverse}`, `\eqref{WeightedAdjointness}`).

## Formalization Notes

* Section 2 and `\label{FormuleInverse}` require `IsStrictlyPositive B` (uniform coercivity /
  bounded invertibility of `B`) in infinite dimensions; see
  `counterexample_section2_uncoercive_lp` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct lp

namespace Papers.arxiv_2207_03865

section SectionTwo

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The `B`-weighted Moore–Penrose pseudoinverse `R†_B : H →L[𝕜] V` of a surjective bounded
linear operator `R : V →L[𝕜] H` with respect to a strictly positive operator `B : V →L[𝕜] V`. -/
def weightedPseudoInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) : H →L[𝕜] V :=
  R.weightedMoorePenrose (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB

/-- Identification of `weightedPseudoInverse` with `ContinuousLinearMap.weightedMoorePenrose`. -/
theorem weightedPseudoInverse_def (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (hR : IsClosed (R.range : Set H)) :
    weightedPseudoInverse R hsurj B hB = R.weightedMoorePenrose hR B hB := rfl

/-- When `B = 1`, `weightedPseudoInverse` coincides with the unweighted `pseudoInverse`. -/
@[simp]
theorem weightedPseudoInverse_one (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (h1 : IsStrictlyPositive (1 : V →L[𝕜] V)) :
    weightedPseudoInverse R hsurj 1 h1 = pseudoInverse R hsurj :=
  R.weightedMoorePenrose_one (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) h1

/-- `weightedPseudoInverse` is a right inverse of `R`: `R ∘L R†_B = 1`. -/
@[simp]
theorem comp_weightedPseudoInverse_eq_one (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    R ∘L weightedPseudoInverse R hsurj B hB = 1 :=
  R.comp_weightedMoorePenrose_eq_one_of_surjective
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- Pointwise right-inverse identity `R (R†_B y) = y`. -/
@[simp]
theorem apply_weightedPseudoInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) :
    R (weightedPseudoInverse R hsurj B hB y) = y :=
  DFunLike.congr_fun (comp_weightedPseudoInverse_eq_one R hsurj B hB) y

/-- Because `R ∘L R†_B = 1`, `weightedPseudoInverse R hsurj B hB` is injective. -/
theorem weightedPseudoInverse_injective (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    Function.Injective (weightedPseudoInverse R hsurj B hB) :=
  R.weightedMoorePenrose_injective_of_surjective
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- `R†_B y` minimizes the `B`-quadratic form `x ↦ Re ⟪B x, x⟫` over `R ⁻¹' {y}`. -/
theorem weightedPseudoInverse_min_re_inner (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) {x : V} {y : H} (hx : R x = y) :
    RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB y),
        weightedPseudoInverse R hsurj B hB y⟫_𝕜 ≤
      RCLike.re ⟪B x, x⟫_𝕜 :=
  R.weightedMoorePenrose_min_weightedNorm (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ)
    B hB hx

/-- Variational `B`-norm optimality over the fiber `R ⁻¹' {y}`:
if `R x = y`, then `‖R†_B y‖_B ≤ ‖x‖_B`. -/
theorem weightedPseudoInverse_min_norm (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) {x : V} {y : H} (hx : R x = y) :
    Real.sqrt (RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB y),
        weightedPseudoInverse R hsurj B hB y⟫_𝕜) ≤
      Real.sqrt (RCLike.re ⟪B x, x⟫_𝕜) :=
  Real.sqrt_le_sqrt (weightedPseudoInverse_min_re_inner R hsurj B hB hx)

/-- Exact `B`-quadratic-form infimum characterization over `R ⁻¹' {y}`. -/
theorem sInf_re_inner_weighted_eq_weightedPseudoInverse (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) :
    sInf ((fun x : V ↦ RCLike.re ⟪B x, x⟫_𝕜) '' (R ⁻¹' {y})) =
      RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB y),
        weightedPseudoInverse R hsurj B hB y⟫_𝕜 :=
  R.sInf_re_inner_weighted_eq_weightedMoorePenrose
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB
    (LinearMap.range_eq_top.mpr hsurj ▸ Submodule.mem_top)

/-- Exact `B`-norm infimum characterization `\eqref{WeightedPseudoInverse}`:
`‖R†_B y‖_B = inf {‖x‖_B | R x = y}`. -/
theorem sInf_weightedNorm_eq_weightedPseudoInverse (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) :
    sInf ((fun x : V ↦ Real.sqrt (RCLike.re ⟪B x, x⟫_𝕜)) '' (R ⁻¹' {y})) =
      Real.sqrt (RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB y),
        weightedPseudoInverse R hsurj B hB y⟫_𝕜) :=
  R.sInf_sqrt_re_inner_weighted_eq_weightedMoorePenrose
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB
    (LinearMap.range_eq_top.mpr hsurj ▸ Submodule.mem_top)

/-- Uniqueness of the `B`-norm minimizer on the fiber `R ⁻¹' {y}`: if `R x = y` and
`Re ⟪B x, x⟫ ≤ Re ⟪B x', x'⟫` for every `x'` with `R x' = y`, then `x = R†_B y`. -/
theorem eq_weightedPseudoInverse_of_apply_eq_of_re_inner_le (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {x : V} {y : H} (hx : R x = y)
    (hmin : ∀ x' : V, R x' = y → RCLike.re ⟪B x, x⟫_𝕜 ≤ RCLike.re ⟪B x', x'⟫_𝕜) :
    x = weightedPseudoInverse R hsurj B hB y := by
  refine R.eq_weightedMoorePenrose_of_isLeastSquares_of_re_inner_le
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB
    (fun z ↦ ?_) (hmin _ (apply_weightedPseudoInverse R hsurj B hB y))
  rw [hx, sub_self, norm_zero]
  exact norm_nonneg _

/-- Existence and uniqueness of the minimum `B`-norm solution to `R x = y`. -/
theorem existsUnique_minWeightedNorm_preimage (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) :
    ∃! x : V, R x = y ∧ ∀ x' : V, R x' = y → RCLike.re ⟪B x, x⟫_𝕜 ≤ RCLike.re ⟪B x', x'⟫_𝕜 :=
  ⟨weightedPseudoInverse R hsurj B hB y,
    ⟨apply_weightedPseudoInverse R hsurj B hB y,
      fun _ hx' ↦ weightedPseudoInverse_min_re_inner R hsurj B hB hx'⟩,
    fun _ ⟨hx, hmin⟩ ↦ eq_weightedPseudoInverse_of_apply_eq_of_re_inner_le R hsurj B hB hx hmin⟩

/-- `R†_B ∘L R` is idempotent: `(R†_B ∘L R) ∘L (R†_B ∘L R) = R†_B ∘L R`. -/
@[simp]
theorem weightedPseudoInverse_comp_idem (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedPseudoInverse R hsurj B hB ∘L R) ∘L (weightedPseudoInverse R hsurj B hB ∘L R) =
      weightedPseudoInverse R hsurj B hB ∘L R :=
  R.weightedMoorePenrose_comp_idem (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB

/-- The kernel of `R†_B ∘L R` equals `R.ker`. -/
theorem ker_weightedPseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedPseudoInverse R hsurj B hB ∘L R).ker = R.ker :=
  R.ker_weightedMoorePenrose_comp (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB

/-- The ranges of `R†_B ∘L R` and `R†_B` coincide. -/
theorem range_weightedPseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedPseudoInverse R hsurj B hB ∘L R).range =
      (weightedPseudoInverse R hsurj B hB).range :=
  R.range_weightedMoorePenrose_comp (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB

/-- The range of `R†_B` equals the `B`-preimage of `R.kerᗮ`. -/
theorem range_weightedPseudoInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedPseudoInverse R hsurj B hB).range = Submodule.comap (B : V →ₗ[𝕜] V) R.kerᗮ :=
  R.range_weightedMoorePenrose (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB

/-- `B`-orthogonality between `R.ker` and `(R†_B).range`: if `x ∈ R.ker` and `z ∈ (R†_B).range`,
then `⟪B z, x⟫ = 0`. -/
theorem b_orthogonal_of_mem_ker_of_mem_range_weightedPseudoInverse (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {x z : V} (hx : x ∈ R.ker) (hz : z ∈ (weightedPseudoInverse R hsurj B hB).range) :
    ⟪B z, x⟫_𝕜 = 0 := by
  have hmem : B z ∈ R.kerᗮ := by
    rwa [range_weightedPseudoInverse R hsurj B hB, Submodule.mem_comap] at hz
  exact (Submodule.mem_orthogonal' R.ker (B z)).mp hmem x hx

/-- `B`-inner-product symmetry of `R†_B ∘L R`:
`⟪B (R†_B (R x)), y⟫ = ⟪B x, R†_B (R y)⟫` for all `x, y : V`. -/
theorem inner_weightedPseudoInverse_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (x y : V) :
    ⟪B (weightedPseudoInverse R hsurj B hB (R x)), y⟫_𝕜 =
      ⟪B x, weightedPseudoInverse R hsurj B hB (R y)⟫_𝕜 :=
  R.inner_weightedMoorePenrose_comp (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB x y

/-- Weighted adjointness `\eqref{WeightedAdjointness}`:
`B ∘L (R†_B ∘L R) = (R†_B ∘L R).adjoint ∘L B`. -/
theorem comp_weightedPseudoInverse_comp_eq_adjoint_comp (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    B ∘L (weightedPseudoInverse R hsurj B hB ∘L R) =
      (weightedPseudoInverse R hsurj B hB ∘L R).adjoint ∘L B :=
  R.comp_weightedMoorePenrose_comp_eq_adjoint_comp
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) B hB

/-- Right-sided inverse product in the Schur-complement formula:
`(R ∘L Ring.inverse B ∘L R.adjoint) ∘L ((R†_B).adjoint ∘L B ∘L R†_B) = 1`. -/
theorem schurComplement_comp_weightedGram_eq_one (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (R ∘L Ring.inverse B ∘L R.adjoint) ∘L
        ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
          weightedPseudoInverse R hsurj B hB) = 1 :=
  R.comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- Left-sided inverse product in the Schur-complement formula:
`((R†_B).adjoint ∘L B ∘L R†_B) ∘L (R ∘L Ring.inverse B ∘L R.adjoint) = 1`. -/
theorem weightedGram_comp_schurComplement_eq_one (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
          weightedPseudoInverse R hsurj B hB) ∘L
        (R ∘L Ring.inverse B ∘L R.adjoint) = 1 :=
  R.weightedMoorePenrose_adjoint_comp_comp_ringInverse_comp_adjoint
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- `R ∘L Ring.inverse B ∘L R.adjoint` is strictly positive whenever `R` is surjective and `B` is
strictly positive. -/
theorem isStrictlyPositive_schurComplement (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (R ∘L Ring.inverse B ∘L R.adjoint) :=
  R.isStrictlyPositive_comp_ringInverse_comp_adjoint
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- `(R†_B).adjoint ∘L B ∘L R†_B` is strictly positive whenever `R` is surjective and `B` is
strictly positive. -/
theorem isStrictlyPositive_weightedGram (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
      weightedPseudoInverse R hsurj B hB) :=
  R.isStrictlyPositive_weightedMoorePenrose_adjoint_comp
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- **Weighted pseudoinverse inversion formula**: for surjective
`R : V →L[𝕜] H` and strictly positive `B : V →L[𝕜] V`,
`R ∘L Ring.inverse B ∘L R.adjoint = Ring.inverse ((R†_B).adjoint ∘L B ∘L R†_B)`. -/
theorem formuleInverse (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (B : V →L[𝕜] V)
    (hB : IsStrictlyPositive B) :
    R ∘L Ring.inverse B ∘L R.adjoint =
      Ring.inverse ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
        weightedPseudoInverse R hsurj B hB) :=
  R.comp_ringInverse_comp_adjoint_eq_ringInverse
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- Symmetric form of the weighted pseudoinverse inversion formula:
`(R†_B).adjoint ∘L B ∘L R†_B = Ring.inverse (R ∘L Ring.inverse B ∘L R.adjoint)`. -/
theorem formuleInverse_symm (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (B : V →L[𝕜] V)
    (hB : IsStrictlyPositive B) :
    (weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L weightedPseudoInverse R hsurj B hB =
      Ring.inverse (R ∘L Ring.inverse B ∘L R.adjoint) :=
  R.weightedMoorePenrose_adjoint_comp_eq_ringInverse
    (LinearMap.range_eq_top.mpr hsurj ▸ isClosed_univ) hsurj B hB

/-- Finite-dimensional specialization of the weighted pseudoinverse inversion formula under
only `IsSelfAdjoint B` and pointwise positive definiteness `∀ v ≠ 0, 0 < Re ⟪B v, v⟫`. -/
theorem formuleInverse_finiteDimensional [FiniteDimensional 𝕜 V]
    (R : V →L[𝕜] H) (hsurj : Function.Surjective R) (B : V →L[𝕜] V)
    (hB_sa : IsSelfAdjoint B) (hB_pos : ∀ v : V, v ≠ 0 → 0 < RCLike.re ⟪B v, v⟫_𝕜) :
    ∃ hB : IsStrictlyPositive B,
      R ∘L Ring.inverse B ∘L R.adjoint =
        Ring.inverse ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
          weightedPseudoInverse R hsurj B hB) :=
  have hB : IsStrictlyPositive B := isStrictlyPositive_of_isSelfAdjoint_of_forall_pos hB_sa hB_pos
  ⟨hB, formuleInverse R hsurj B hB⟩

end SectionTwo

section CounterexampleAndWitness

private lemma memℓp_invSucc_two : Memℓp (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_two, inv_pow]

/-- Infinite-dimensional counterexample for Section 2 and `\label{FormuleInverse}`: on
`V = ℓ²(ℕ, ℝ)` and `H = ℝ`, taking `R x = ∑' n, (n + 1)⁻¹ x_n` (bounded and surjective) and
`B x n = (n + 1)⁻³ x_n` (bounded, self-adjoint, and pointwise positive definite
`∀ v ≠ 0, 0 < ⟪B v, v⟫`),
(1) `B` is not a unit (`¬ IsUnit B`),
(2) `R.adjoint 1 ∉ Set.range B` (so `B⁻¹` fails to exist even algebraically on `ran R*`),
(3) the fiber `B`-norm infimum at `y = 1` is `0`, whereas every `x` with `R x = 1` has `‖x‖_B > 0`,
so no minimizer `R†_B 1 ∈ V` exists, and
(4) `R ∘L Ring.inverse B ∘L R.adjoint = 0` is not invertible. -/
theorem counterexample_section2_uncoercive_lp :
    ∃ (R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)
      (B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
      Function.Surjective R ∧
      IsSelfAdjoint B ∧
      (∀ v : lp (fun _ : ℕ ↦ ℝ) 2, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ) ∧
      ¬ IsUnit B ∧
      R.adjoint (1 : ℝ) ∉ Set.range B ∧
      sInf ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ Real.sqrt ⟪B x, x⟫_ℝ) '' (R ⁻¹' {1})) = 0 ∧
      (¬ ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, R x = 1 ∧
        Real.sqrt ⟪B x, x⟫_ℝ =
          sInf ((fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ Real.sqrt ⟪B z, z⟫_ℝ) '' (R ⁻¹' {1}))) ∧
      R ∘L Ring.inverse B ∘L R.adjoint = 0 ∧
      ¬ IsUnit (R ∘L Ring.inverse B ∘L R.adjoint) := by
  let r : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_invSucc_two⟩
  let R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ r
  let b : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun n : ℕ ↦ ((n + 1 : ℝ) ^ 3)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n + 1))⟩⟩
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) b
  have hReval (k : ℕ) (c : ℝ) : R (lp.single 2 k c) = (k + 1 : ℝ)⁻¹ * c := by
    change ⟪r, lp.single 2 k c⟫_ℝ = (k + 1 : ℝ)⁻¹ * c
    rw [lp.inner_single_right]
    simp only [r, RCLike.inner_apply, conj_trivial]
    ring
  have hsurj : Function.Surjective R := fun y ↦ ⟨y • lp.single 2 0 (1 : ℝ), by
    rw [map_smul, hReval 0 1]
    norm_num⟩
  have hBsa : IsSelfAdjoint B := (lp.isSelfAdjoint_diagonalCLM_iff b).mpr fun n ↦ by simp
  have hBnonneg : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, 0 ≤ ⟪B x, x⟫_ℝ := fun x ↦ by
    rw [lp.inner_eq_tsum]
    refine tsum_nonneg fun n ↦ ?_
    have hterm : ⟪B x n, x n⟫_ℝ = ((n + 1 : ℝ) ^ 3)⁻¹ * x n ^ 2 := by
      simp only [B, lp.diagonalCLM_apply, b, RCLike.inner_apply, conj_trivial]
      ring
    rw [hterm]
    positivity
  have hBpos : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ := by
    intro v hv
    have hne : ∃ k : ℕ, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (by ext n; exact h n)
    obtain ⟨k, hk⟩ := hne
    rw [lp.inner_eq_tsum]
    have hterm_pos : 0 < ⟪B v k, v k⟫_ℝ := by
      have hterm : ⟪B v k, v k⟫_ℝ = ((k + 1 : ℝ) ^ 3)⁻¹ * v k ^ 2 := by
        simp only [B, lp.diagonalCLM_apply, b, RCLike.inner_apply, conj_trivial]
        ring
      rw [hterm]
      exact mul_pos (by positivity) (sq_pos_of_ne_zero hk)
    have hle : ⟪B v k, v k⟫_ℝ ≤ ∑' n : ℕ, ⟪B v n, v n⟫_ℝ :=
      (lp.summable_inner (𝕜 := ℝ) (B v) v).le_tsum k fun n _ ↦ by
        have hterm : ⟪B v n, v n⟫_ℝ = ((n + 1 : ℝ) ^ 3)⁻¹ * v n ^ 2 := by
          simp only [B, lp.diagonalCLM_apply, b, RCLike.inner_apply, conj_trivial]
          ring
        rw [hterm]
        positivity
    exact hterm_pos.trans_le hle
  have hnotUnit : ¬ IsUnit B := by
    rintro ⟨u, hu⟩
    let C : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := ↑u⁻¹
    obtain ⟨k, hk⟩ := exists_nat_gt ‖C‖
    have hCB : C ∘L B = 1 := by
      calc C ∘L B = (↑u⁻¹ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) * ↑u := by
            rw [← mul_def, hu]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hBe : B (lp.single 2 k (1 : ℝ)) = ((k + 1 : ℝ) ^ 3)⁻¹ • lp.single 2 k (1 : ℝ) := by
      ext n
      by_cases hnk : n = k
      · subst hnk
        simp [B, b]
      · simp [B, lp.single_apply, hnk]
    have heq : lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) =
        ((k + 1 : ℝ) ^ 3)⁻¹ • C (lp.single 2 k (1 : ℝ)) := by
      calc lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
          = (C ∘L B) (lp.single 2 k (1 : ℝ)) := by rw [hCB, one_apply_eq_self]
        _ = C (B (lp.single 2 k (1 : ℝ))) := rfl
        _ = ((k + 1 : ℝ) ^ 3)⁻¹ • C (lp.single 2 k (1 : ℝ)) := by rw [hBe, map_smul]
    have hnorm : (1 : ℝ) ≤ ((k + 1 : ℝ) ^ 3)⁻¹ * ‖C‖ := by
      have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ = 1 := by
        rw [lp.norm_single (by norm_num)]
        simp
      calc (1 : ℝ) = ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ := h1.symm
        _ = ‖((k + 1 : ℝ) ^ 3)⁻¹ • C (lp.single 2 k (1 : ℝ))‖ := congrArg norm heq
        _ = ((k + 1 : ℝ) ^ 3)⁻¹ * ‖C (lp.single 2 k (1 : ℝ))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ ((k + 1 : ℝ) ^ 3)⁻¹ * (‖C‖ * ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖) := by
              gcongr
              exact C.le_opNorm _
        _ = ((k + 1 : ℝ) ^ 3)⁻¹ * ‖C‖ := by rw [h1, mul_one]
    have hcube_pos : (0 : ℝ) < (k + 1 : ℝ) ^ 3 := by positivity
    have hpow_ge : (k : ℝ) + 1 ≤ (k + 1 : ℝ) ^ 3 := by
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have hmul := mul_le_mul_of_nonneg_left hnorm hcube_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hcube_pos.ne', one_mul] at hmul
    linarith
  have hRadj : R.adjoint (1 : ℝ) = r := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [adjoint_inner_right, RCLike.inner_apply, conj_trivial, one_mul]
    exact real_inner_comm x r
  have hnotRange : R.adjoint (1 : ℝ) ∉ Set.range B := by
    rintro ⟨w, hw⟩
    rw [hRadj] at hw
    have hw_coord : ∀ n : ℕ, w n = (n + 1 : ℝ) ^ 2 := fun n ↦ by
      have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hw
      simp only [B, lp.diagonalCLM_apply, b, r] at hcoord
      have hne : ((n + 1 : ℝ) ^ 3) ≠ 0 := by positivity
      calc w n = (n + 1 : ℝ) ^ 3 * (((n + 1 : ℝ) ^ 3)⁻¹ * w n) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = (n + 1 : ℝ) ^ 3 * (n + 1 : ℝ)⁻¹ := by rw [hcoord]
        _ = (n + 1 : ℝ) ^ 2 := by
            have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [h1]
    have htend : Filter.Tendsto (fun n : ℕ ↦ ⟪w n, w n⟫_ℝ) Filter.atTop (nhds 0) :=
      (lp.summable_inner (𝕜 := ℝ) w w).tendsto_atTop_zero
    have hge : ∀ n : ℕ, 1 ≤ ⟪w n, w n⟫_ℝ := fun n ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hw_coord n]
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge)
    linarith
  have hsInf : sInf ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ Real.sqrt ⟪B x, x⟫_ℝ) '' (R ⁻¹' {1})) = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Real.sqrt_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sq_pos_of_pos hε)
    let xk : lp (fun _ : ℕ ↦ ℝ) 2 := (k + 1 : ℝ) • lp.single 2 k (1 : ℝ)
    have hRxk : xk ∈ R ⁻¹' {1} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, xk, map_smul, hReval k 1, smul_eq_mul,
        mul_one]
      exact mul_inv_cancel₀ (by positivity)
    have hB_xk : ⟪B xk, xk⟫_ℝ = ((k + 1 : ℝ)⁻¹) := by
      rw [lp.inner_eq_tsum]
      have hite : ∀ n : ℕ, ⟪B xk n, xk n⟫_ℝ = if n = k then (k + 1 : ℝ)⁻¹ else 0 := fun n ↦ by
        by_cases hnk : n = k
        · subst hnk
          simp only [↓reduceIte, B, lp.diagonalCLM_apply, b, xk, RCLike.inner_apply, conj_trivial]
          have hval : ((n + 1 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) n = n + 1 := by
            simp
          rw [hval]
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        · simp [B, xk, lp.single_apply, hnk]
      simp only [hite, tsum_ite_eq]
    have hsqrt_le : Real.sqrt ⟪B xk, xk⟫_ℝ ≤ ε := by
      rw [hB_xk]
      have hinv : (k + 1 : ℝ)⁻¹ < ε ^ 2 := by
        simpa only [one_div, Nat.cast_add, Nat.cast_one] using hk
      exact Real.sqrt_le_iff.mpr ⟨hε.le, hinv.le⟩
    have hbdd : BddBelow ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ Real.sqrt ⟪B x, x⟫_ℝ) '' (R ⁻¹' {1})) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hcs := csInf_le hbdd ⟨xk, hRxk, rfl⟩
    linarith
  have hnoMin : ¬ ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, R x = 1 ∧
      Real.sqrt ⟪B x, x⟫_ℝ =
        sInf ((fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ Real.sqrt ⟪B z, z⟫_ℝ) '' (R ⁻¹' {1})) := by
    rintro ⟨x, hRx, hxmin⟩
    rw [hsInf] at hxmin
    have hx0 : ⟪B x, x⟫_ℝ ≤ 0 := (Real.sqrt_eq_zero (hBnonneg x)).mp hxmin |>.le
    have hx_zero : x = 0 := by
      by_contra hne
      linarith [hBpos x hne]
    rw [hx_zero, map_zero] at hRx
    norm_num at hRx
  have hring0 : R ∘L Ring.inverse B ∘L R.adjoint = 0 := by
    rw [Ring.inverse_non_unit B hnotUnit, zero_comp, comp_zero]
  have hnotUnit_M : ¬ IsUnit (R ∘L Ring.inverse B ∘L R.adjoint) := by
    rw [hring0]
    exact not_isUnit_zero
  exact ⟨R, B, hsurj, hBsa, hBpos, hnotUnit, hnotRange, hsInf, hnoMin, hring0, hnotUnit_M⟩

/-- Concrete finite-dimensional witness for Section 2: for `R(x₀, x₁) = x₀ + x₁` and
`B = diag(1, 4)` on `ℝ²`, `R†_B(1) = (4/5, 1/5)`, `R (R†_B 1) = 1`, and
`R B⁻¹ R* = 5/4 = ((R†_B)* B R†_B)⁻¹`. -/
theorem witness_weightedPseudoInverse_finTwo :
    ∃ (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hsurj : Function.Surjective R)
      (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hB : IsStrictlyPositive B),
      weightedPseudoInverse R hsurj B hB 1 = WithLp.toLp 2 ![4 / 5, 1 / 5] ∧
      (R ∘L Ring.inverse B ∘L R.adjoint) 1 = 5 / 4 ∧
      Ring.inverse ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
        weightedPseudoInverse R hsurj B hB) 1 = 5 / 4 := by
  obtain ⟨R, hR, B, hB, hR_apply, -, -, hW1, -, hM, hS⟩ := witness_weightedMoorePenrose_finTwo
  have hsurj : Function.Surjective R := fun y ↦ ⟨WithLp.toLp 2 ![y, 0], by
    rw [hR_apply]
    simp⟩
  exact ⟨R, hsurj, B, hB, hW1, hM, hS⟩

end CounterexampleAndWitness

end Papers.arxiv_2207_03865
